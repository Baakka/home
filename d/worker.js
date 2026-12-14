/* Direct link worker. File slicing, AES-GCM and disk writes run here so a 1 GB transfer never blocks the page.
   Served from the same origin as the page (d/worker.js). The page sends the session key in once, as a
   non-extractable CryptoKey; the worker never sees the link secret. It makes no network requests and loads
   no other code. */
"use strict";

var protocol = "", key = null, broken = "", jobs = Object.create(null), memoryUsed = 0;
var ROOT = "direct-link";
var MEMORY_LIMIT = 256 * 1024 * 1024;     // total kept in memory when the browser offers no disk-backed storage
var MARGIN = 64 * 1024 * 1024;            // never fill the storage quota to the last byte
var PROGRESS_EVERY = 16;
var HEADER = 24;                          // 8-byte file tag | 4-byte chunk index (big endian) | 12-byte IV

self.onmessageerror = function () { broken = "this browser could not hand the key to the worker"; };
self.onmessage = function (e) {
  var m = e.data || {};
  if (m.t === "init") { protocol = m.protocol; key = m.key; return; }
  if (m.t === "sweep") { sweep(m.keep).catch(function () {}); return; }
  if (m.t === "send") { start(newJob(m, "send"), function () {}); return; }
  if (m.t === "recv") {
    var r = newJob(m, "recv");
    start(r, function () {
      return openSink(r, m.tab).then(function (sink) {
        if (r.dead) { sink.discard(); return; }
        r.sink = sink; post(r, { t:"ready", storage:sink.kind });
      });
    });
    return;
  }
  var job = jobs[m.job];
  if (!job) return;
  if (m.t === "pull") { queue(job, function () { return produce(job, m.n); }); return; }
  if (m.t === "frame") { queue(job, function () { return consume(job, m.frame); }); return; }
  if (m.t === "cancel") { cancel(job); return; }
};

function post(job, msg, transfer) { msg.job = job.id; self.postMessage(msg, transfer || []); }
function start(job, first) {
  jobs[job.id] = job;
  if (broken || !key || !self.crypto || !crypto.subtle) { fail(job, new Error(broken || "encryption is unavailable in the worker")); return; }
  queue(job, first);
}
function queue(job, step) { job.chain = job.chain.then(function () { if (!job.dead) return step(); }).catch(function (err) { fail(job, err); }); }
// The page recognises a few reasons by name; anything else becomes a generic failure there.
function reason(err) {
  var name = err && err.name, msg = (err && err.message) || String(err);
  if (name === "QuotaExceededError" || msg === "not enough storage") return "not enough storage";
  if (msg === "too large for this browser") return msg;
  if (name === "NotReadableError" || name === "NotFoundError" || msg === "the file changed") return "the file could not be read";
  return "failed";
}
function fail(job, err) {
  if (job.dead) return;
  post(job, { t:"error", why:reason(err) });
  cancel(job);
}
function newJob(m, dir) {
  return { id:m.job, dir:dir, file:m.file, fid:m.fid, tag:hexBytes(m.fid).subarray(0, 8), sid:m.sid, role:m.role, size:m.size, chunk:m.chunk, chunks:m.chunks,
    next:0, chain:Promise.resolve(), dead:false, sink:null };
}
function hexBytes(h) { var b = new Uint8Array(h.length / 2); for (var i = 0; i < b.length; i++) b[i] = parseInt(h.substr(i * 2, 2), 16); return b; }
// Binds the sender's role, session, file, position, chunk size, count and total size: a frame cannot be
// replayed into another file, another position, the other direction or another session.
function aad(job, index) { return new TextEncoder().encode(protocol + "|file|" + job.role + "|" + job.sid + "|" + job.fid + "|" + index + "|" + job.chunk + "|" + job.chunks + "|" + job.size); }
function expectedLength(job, index) { return index === job.chunks - 1 ? job.size - (job.chunks - 1) * job.chunk : job.chunk; }

function produce(job, n) {
  var p = Promise.resolve();
  for (var k = 0; k < n; k++) {
    p = p.then(function () {
      if (job.dead || job.next >= job.chunks) return;
      var index = job.next++, start = index * job.chunk;
      return job.file.slice(start, start + expectedLength(job, index)).arrayBuffer().then(function (plain) {
        if (job.dead) return;
        if (plain.byteLength !== expectedLength(job, index)) throw new Error("the file changed");
        var iv = crypto.getRandomValues(new Uint8Array(12));
        return crypto.subtle.encrypt({ name:"AES-GCM", iv:iv, additionalData:aad(job, index) }, key, plain).then(function (ct) {
          if (job.dead) return;
          var frame = new Uint8Array(HEADER + ct.byteLength);
          frame.set(job.tag, 0); new DataView(frame.buffer).setUint32(8, index); frame.set(iv, 12); frame.set(new Uint8Array(ct), HEADER);
          post(job, { t:"frame", index:index, frame:frame.buffer }, [frame.buffer]);
        });
      });
    });
  }
  return p;
}

function consume(job, buf) {
  var frame = new Uint8Array(buf);
  if (frame.length <= HEADER + 16) throw new Error("bad frame");
  var index = new DataView(buf).getUint32(8);
  if (index !== job.next) throw new Error("chunk out of order");
  return crypto.subtle.decrypt({ name:"AES-GCM", iv:frame.subarray(12, HEADER), additionalData:aad(job, index) }, key, frame.subarray(HEADER)).then(function (plain) {
    if (job.dead) return;
    if (plain.byteLength !== expectedLength(job, index)) throw new Error("bad chunk length");
    job.next++;
    return job.sink.write(plain, index * job.chunk).then(function () {
      if (job.dead) return;
      if (job.next === job.chunks) {
        return job.sink.finish().then(function (file) {
          if (job.dead) return;
          job.dead = true; delete jobs[job.id];
          post(job, { t:"progress", written:job.next });
          post(job, { t:"done", file:file });
        });
      }
      if (job.next % PROGRESS_EVERY === 0) post(job, { t:"progress", written:job.next });
    });
  });
}

// Receive sinks, best first: a sync access handle on the Origin Private File System, then an async writable,
// then memory with a hard total cap. Early Safari (15.2 to 16.3) returned promises from flush, close,
// truncate and getSize, so every call is awaited, which is correct for both behaviours.
function openSink(job, tab) {
  if (!navigator.storage || !navigator.storage.getDirectory) return memorySink(job);
  var fileHandle, dirHandle;
  return Promise.resolve().then(function () {
    return navigator.storage.estimate ? navigator.storage.estimate() : null;
  }).then(function (est) {
    if (est && est.quota && est.quota - est.usage < job.size + MARGIN) throw new Error("not enough storage");
    return navigator.storage.getDirectory();
  }).then(function (root) { return root.getDirectoryHandle(ROOT, { create:true }); })
    .then(function (d) { return d.getDirectoryHandle(tab, { create:true }); })
    .then(function (d) { dirHandle = d; return d.getFileHandle(job.fid, { create:true }); })
    .then(function (fh) {
      fileHandle = fh;
      var remove = function () { return dirHandle.removeEntry(job.fid).catch(function () {}); };
      if (fh.createSyncAccessHandle) {
        return Promise.resolve(fh.createSyncAccessHandle()).then(function (h) {
          var closed = false;
          function close() { if (closed) return Promise.resolve(); closed = true; return Promise.resolve().then(function () { return h.close(); }).catch(function () {}); }
          // Reserving the full size up front turns a full disk or quota into an immediate refusal, before any
          // data crosses the network; browsers without estimate() have no other way to find out.
          return Promise.resolve().then(function () { return h.truncate(job.size); }).then(function () {
            return {
              kind:"disk",
              write:function (plain, at) {
                var bytes = new Uint8Array(plain), done = 0, n;
                while (done < bytes.length) {
                  try { n = h.write(done ? bytes.subarray(done) : bytes, { at:at + done }); }
                  catch (err) { if (err && (err.name === "InvalidStateError" || err.name === "QuotaExceededError")) throw new Error("not enough storage"); throw err; }
                  if (typeof n !== "number") break;            // very early implementations returned nothing
                  if (n <= 0) throw new Error("not enough storage");
                  done += n;
                }
                return Promise.resolve();
              },
              finish:function () { return Promise.resolve().then(function () { return h.flush(); }).then(close).then(function () { return fileHandle.getFile(); }); },
              discard:function () { close().then(remove); }
            };
          }, function (err) {
            return close().then(remove).then(function () {
              if (err && (err.name === "QuotaExceededError" || err.name === "InvalidStateError")) throw new Error("not enough storage");
              throw err;
            });
          });
        });
      }
      if (fh.createWritable) {
        return fh.createWritable().then(function (w) {
          return {
            kind:"disk",
            write:function (plain, at) { return w.write({ type:"write", position:at, data:plain }); },
            finish:function () { return w.close().then(function () { return fileHandle.getFile(); }); },
            discard:function () { w.abort().catch(function () {}).then(remove); }
          };
        });
      }
      return remove().then(function () { return memorySink(job); });
    }).catch(function (err) {
      if (err && err.message === "not enough storage") throw err;
      return memorySink(job);
    });
}
function memorySink(job) {
  if (memoryUsed + job.size > MEMORY_LIMIT) return Promise.reject(new Error("too large for this browser"));
  memoryUsed += job.size;
  var parts = [], released = false;
  return Promise.resolve({
    kind:"memory",
    write:function (plain) { parts.push(plain); return Promise.resolve(); },
    // A finished file stays counted: the page keeps it for the life of this tab.
    finish:function () { var f = new File(parts, job.fid); parts = []; return Promise.resolve(f); },
    discard:function () { parts = []; if (!released) { released = true; memoryUsed -= job.size; } }
  });
}

function cancel(job) {
  if (job.dead) return;
  job.dead = true; delete jobs[job.id];
  if (job.sink) job.sink.discard();
}

// Files received by tabs that have since closed. Each tab holds a Web Lock named after its folder while it is
// open; any folder whose lock nobody holds is left over and is removed. Without Web Locks nothing is removed,
// because another open tab's files could not be told apart.
function sweep(keep) {
  if (!navigator.storage || !navigator.storage.getDirectory || !navigator.locks || !navigator.locks.query) return Promise.resolve();
  return Promise.all([
    navigator.locks.query().then(function (s) { return (s.held || []).map(function (l) { return l.name; }); }),
    navigator.storage.getDirectory().then(function (r) { return r.getDirectoryHandle(ROOT, { create:true }); })
  ]).then(function (r) {
    var names = r[0], dir = r[1], stale = [], it = dir.keys();
    function step() {
      return it.next().then(function (n) {
        if (n.done) return Promise.all(stale.map(function (s) { return dir.removeEntry(s, { recursive:true }).catch(function () {}); }));
        if (n.value !== keep && names.indexOf("direct-link-tab-" + n.value) < 0) stale.push(n.value);
        return step();
      });
    }
    return step();
  });
}

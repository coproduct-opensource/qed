// QED's only script. Every page reads in full without it. (1) Copy buttons
// for preformatted text. (2) On /verify, the acceptance rule run in this
// tab, downloaded only when asked for. (3) On the ledger page, the live list
// of board posts, from the site's market index, checked against a public RPC endpoint on request. (4) One
// visit beacon per page label per UTC day to this site's /analytics/beacon:
// the page's label and whether this browser sent one earlier that UTC day
// (the date and today's labels, kept in this browser's storage). No cookie,
// no identifier. (5) On /visits, the published weeks (and earlier days)
// from /analytics/published. (6) On /visits, the acceptance rule run on the
// analytics claim, downloaded only when asked for. (7) On /post/wallet and
// /desk, a buyer's own wallet (EIP-1193) posts and signs through the inbox
// on this origin; the tab keeps a non-extractable P-256 key for DPoP.
"use strict";
(function () {
  document.querySelectorAll("button[data-copy]").forEach(function (button) {
    var target = document.getElementById(button.getAttribute("data-copy"));
    if (!target || !navigator.clipboard) return;
    button.hidden = false;
    var label = button.textContent;
    button.addEventListener("click", function () {
      navigator.clipboard.writeText(target.textContent).then(
        function () { button.textContent = "Copied"; setTimeout(function () { button.textContent = label; }, 1500); },
        function () { button.textContent = "Copy failed: select the text instead"; }
      );
    });
  });

  (function checker() {
    var box = document.getElementById("checker");
    if (!box || !window.WebAssembly || !window.crypto || !crypto.subtle) return;
    box.hidden = false;
    var select = document.getElementById("checker-order");
    var run = document.getElementById("checker-run");
    var status = document.getElementById("checker-status");
    var out = document.getElementById("checker-verdict");
    var want = new URLSearchParams(location.search).get("order");
    if (want) {
      Array.prototype.forEach.call(select.options, function (o) {
        if (o.getAttribute("data-id") === want) select.value = o.value;
      });
      document.getElementById("checker-box").open = true;
    }
    function hex(buffer) {
      return Array.prototype.map.call(new Uint8Array(buffer), function (b) { return b.toString(16).padStart(2, "0"); }).join("");
    }
    async function fetchBytes(url) {
      if (!/^\/[^\/\\]/.test(url)) throw new Error(url + ": not a path on this site");
      var response = await fetch(url, { credentials: "omit" });
      if (!response.ok) throw new Error(url + ": HTTP " + response.status);
      return new Uint8Array(await response.arrayBuffer());
    }
    function row(term, text, cls) {
      var dt = document.createElement("dt"); dt.textContent = term;
      var dd = document.createElement("dd"); dd.textContent = text;
      if (cls) dd.className = cls;
      out.appendChild(dt); out.appendChild(dd);
    }
    var compiled = null;
    run.addEventListener("click", async function () {
      run.disabled = true;
      out.hidden = true;
      out.textContent = "";
      status.className = "";
      try {
        if (!compiled) {
          status.textContent = "Downloading the checker (" + box.getAttribute("data-bytes") + " bytes)…";
          var wasm = await fetchBytes(box.getAttribute("data-wasm"));
          var got = hex(await crypto.subtle.digest("SHA-256", wasm));
          if (got !== box.getAttribute("data-sha256")) throw new Error("the checker's SHA-256 is " + got + ", not the one this page names");
          compiled = await WebAssembly.compile(wasm);
        }
        status.textContent = "Fetching the receipt, statement and artifact…";
        var receipt = JSON.parse(new TextDecoder().decode(await fetchBytes(select.value)));
        var acceptance = receipt.acceptance;
        if (!acceptance) throw new Error("this receipt has no statement to check against");
        var statement = await fetchBytes(acceptance.statement.url);
        var artifact = await fetchBytes(receipt.artifact.url);
        status.textContent = "Checking in this tab…";
        await new Promise(function (resolve) { setTimeout(resolve, 30); });
        var started = performance.now();
        var verdict;
        try {
          var e = (await WebAssembly.instantiate(compiled, {})).exports;
          var put = function (bytes) {
            var p = e.qed_alloc(bytes.length);
            new Uint8Array(e.memory.buffer, p, bytes.length).set(bytes);
            return [p, bytes.length];
          };
          var pl = put(new TextEncoder().encode(JSON.stringify(acceptance.policy)));
          var st = put(statement);
          var ar = put(artifact);
          var packed = e.qed_check(pl[0], pl[1], st[0], st[1], ar[0], ar[1]);
          var ptr = Number(packed >> 32n), len = Number(packed & 0xffffffffn);
          verdict = JSON.parse(new TextDecoder().decode(new Uint8Array(e.memory.buffer, ptr, len)));
        } catch (trap) {
          if (trap instanceof WebAssembly.RuntimeError && /unreachable/i.test(trap.message)) {
            verdict = { verdict: "refused", refusal: "KernelRefused", detail: "the checker aborted, as the proof program does on a kernel refusal" };
          } else {
            throw new Error("the browser could not finish the check (" + trap.message + "). This is not a verdict");
          }
        }
        var seconds = ((performance.now() - started) / 1000).toFixed(1);
        row("Verdict", verdict.verdict === "accepted" ? "Accepted: " + verdict.proof + " proves the claim (" + verdict.declarations + " declarations checked)" : "Refused: " + verdict.refusal + (verdict.detail ? " — " + verdict.detail : ""), verdict.verdict === "accepted" ? "ok" : "bad");
        if (verdict.policyHash) row("Policy hash", verdict.policyHash === receipt.order.policyHash ? "equals the order's on-chain policyHash" : "DIFFERS from the order's policyHash " + receipt.order.policyHash, verdict.policyHash === receipt.order.policyHash ? "ok" : "bad");
        if (verdict.artifactKeccak256) row("Artifact Keccak-256", verdict.artifactKeccak256 === receipt.artifact.recordedByVault ? "equals the vault's artifactOf record" : "DIFFERS from the vault's record " + receipt.artifact.recordedByVault, verdict.artifactKeccak256 === receipt.artifact.recordedByVault ? "ok" : "bad");
        row("Time", seconds + " s in this tab");
        out.hidden = false;
        status.textContent = "";
      } catch (error) {
        status.className = "bad";
        status.textContent = "No verdict: " + error.message + ".";
      } finally {
        run.disabled = false;
      }
    });
  })();

  // The status page: re-read the balances at the latest block, and say
  // which values are shown (the page's own reading, or a live read).
  (function status() {
    var form = document.getElementById("status-form");
    var node = document.getElementById("site-data");
    if (!form || !node) return;
    var s = JSON.parse(node.textContent).status;
    if (!s) return;
    var source = document.getElementById("status-source");
    var own = source.textContent;
    function call(url, method, params) {
      return fetch(url, {
        method: "POST",
        headers: { "content-type": "application/json" },
        body: JSON.stringify({ jsonrpc: "2.0", id: 1, method: method, params: params })
      }).then(function (r) {
        if (!r.ok) throw new Error("HTTP " + r.status);
        return r.json();
      }).then(function (b) {
        if (b.error) throw new Error(b.error.message || "RPC error");
        return b.result;
      });
    }
    function pad(address) { return address.replace(/^0x/, "").padStart(64, "0"); }
    function scaled(hex, decimals, symbol) {
      var s2 = BigInt(hex === "0x" ? "0x0" : hex).toString(10).padStart(decimals + 1, "0");
      var whole = s2.slice(0, -decimals), frac = s2.slice(-decimals).replace(/0+$/, "");
      return (frac ? whole + "." + frac : whole) + " " + symbol;
    }
    function put(id, text) {
      var cell = document.querySelector('[data-read="' + id + '"]');
      if (cell) cell.textContent = text;
    }
    form.hidden = false;
    form.addEventListener("submit", async function (event) {
      event.preventDefault();
      var url = document.getElementById("status-rpc").value.trim();
      source.textContent = "Reading from " + url + "…";
      try {
        var chain = Number(await call(url, "eth_chainId", []));
        if (chain !== s.chainId) throw new Error("the endpoint is chain " + chain + ", not " + s.chainId);
        var block = await call(url, "eth_blockNumber", []);
        var balanceOf = function (who) {
          return call(url, "eth_call", [{ to: s.token, data: "0x70a08231" + pad(who) }, block]);
        };
        put("vault0-usdc", scaled(await balanceOf(s.vault), s.decimals, "USDC"));
        if (s.buyer) put("buyer-usdc", scaled(await balanceOf(s.buyer), s.decimals, "USDC"));
        if (s.relayer) put("relayer-eth", scaled(await call(url, "eth_getBalance", [s.relayer, block]), 18, "ETH"));
        source.textContent = "Showing live values: block " + Number(block) + ", read from " + url + " at " +
          new Date().toISOString().replace(/\.\d+Z$/, "Z") + ". The rest of the page is still: " + own;
      } catch (error) {
        source.textContent = "Live read failed (" + error.message + "); still showing: " + own;
      }
    });
  })();

  var dataNode = document.getElementById("site-data");
  if (!dataNode || !document.getElementById("live")) return;
  var site = JSON.parse(dataNode.textContent);
  var POSTED = site.topics.posted, WITHDRAWN = site.topics.withdrawn;
  // Blocks per eth_getLogs: what the page's default endpoint allows, or
  // 5,000,000 (the Arbitrum Sepolia endpoint allows 10,000,000).
  var CHUNK = site.network.logRange || 5000000;

  function word(data, index) { return data.substr(2 + 64 * index, 64); }
  function addressOf(w) { return "0x" + w.substr(24); }
  function decimal(w) { return BigInt("0x" + w).toString(10); }
  function utf8(hex) {
    var bytes = new Uint8Array(hex.length / 2);
    for (var i = 0; i < bytes.length; i++) bytes[i] = parseInt(hex.substr(2 * i, 2), 16);
    return new TextDecoder("utf-8", { fatal: true }).decode(bytes);
  }

  // Posted(bytes32 indexed id, address indexed poster, address vault, Task task).
  // Data: vault, offset of the task tuple; the tuple is twelve static words,
  // then the offset of the string within the tuple, then length and bytes.
  function decodeLog(log) {
    var topics = log.topics, data = log.data;
    if (topics[0] === WITHDRAWN) {
      if (topics.length !== 2) throw new Error("malformed Withdrawn log");
      return { kind: "withdrawn", id: topics[1] };
    }
    if (topics[0] !== POSTED) throw new Error("not a board event");
    if (topics.length !== 3) throw new Error("malformed Posted log");
    var words = (data.length - 2) / 64;
    if (data.length < 2 + 64 * 2 || (data.length - 2) % 64 !== 0) throw new Error("malformed Posted data");
    var base = Number(BigInt("0x" + word(data, 1))) / 32;
    if (!Number.isInteger(base) || base + 13 > words) throw new Error("task offset out of range");
    var t = function (i) { return word(data, base + i); };
    var text = Number(BigInt("0x" + t(12))) / 32;
    if (!Number.isInteger(text) || base + text + 1 > words) throw new Error("string offset out of range");
    var length = Number(BigInt("0x" + word(data, base + text)));
    var start = 2 + 64 * (base + text + 1);
    if (length > 128 || start + 2 * length > data.length) throw new Error("string length out of range");
    return {
      kind: "posted",
      id: topics[1],
      poster: addressOf(topics[2].substr(2)),
      vault: addressOf(word(data, 0)),
      statementSha256: "0x" + t(0),
      statementBlake3: "0x" + t(1),
      policyHash: "0x" + t(2),
      asset: addressOf(t(3)),
      maximumAmount: decimal(t(4)),
      verifier: addressOf(t(5)),
      program: "0x" + t(6),
      fundBy: decimal(t(7)),
      deliverBy: decimal(t(8)),
      buyerNode: "0x" + t(9),
      buyerKeyBinding: "0x" + t(10),
      salt: "0x" + t(11),
      buyerAddress: utf8(data.substr(start, 2 * length))
    };
  }

  // Compare the decoder with logs the Rust reference encoded.
  function selfTest() {
    var failures = [];
    site.vectors.forEach(function (vector, index) {
      try {
        var got = decodeLog({ topics: vector.topics, data: vector.data });
        Object.keys(vector.expect).forEach(function (key) {
          if (got[key] !== vector.expect[key]) failures.push("vector " + index + ": " + key + " is " + got[key] + ", expected " + vector.expect[key]);
        });
        Object.keys(got).forEach(function (key) {
          if (!(key in vector.expect)) failures.push("vector " + index + ": unexpected " + key);
        });
      } catch (error) { failures.push("vector " + index + ": " + error.message); }
    });
    return failures;
  }

  function el(tag, text, attrs) {
    var node = document.createElement(tag);
    if (text !== undefined && text !== null) node.textContent = text;
    if (attrs) Object.keys(attrs).forEach(function (k) { node.setAttribute(k, attrs[k]); });
    return node;
  }
  function short(hex) { return hex.length > 22 ? hex.substr(0, 12) + "…" + hex.substr(-8) : hex; }
  function mono(hex) { var c = el("code", short(hex)); c.title = hex; return c; }
  function units(amount) {
    var d = site.token.decimals, s = amount.padStart(d + 1, "0");
    var whole = s.slice(0, -d), frac = s.slice(-d).replace(/0+$/, "");
    return (frac ? whole + "." + frac : whole) + " " + site.token.name;
  }
  function when(seconds) {
    var n = Number(seconds);
    return Number.isSafeInteger(n) ? new Date(n * 1000).toISOString().replace(".000Z", "Z") : seconds;
  }

  async function rpc(url, method, params) {
    var response = await fetch(url, {
      method: "POST",
      headers: { "content-type": "application/json" },
      body: JSON.stringify({ jsonrpc: "2.0", id: 1, method: method, params: params })
    });
    if (!response.ok) throw new Error("HTTP " + response.status);
    var body = await response.json();
    if (body.error) throw new Error(body.error.message || "RPC error");
    return body.result;
  }

  // The listing: the site's market index (/market/market.json, rewritten
  // by the host's reader every 10 minutes), not a scan of the chain from
  // the board's deploy block, which outgrew one page's queries. The check
  // below re-reads each listed post's Posted log, and the blocks after the
  // index, from the endpoint in the form.
  var listing = null;
  function row(post) {
    var tr = el("tr");
    var first = el("td");
    var link = el("a", null, { href: site.network.explorer + "/tx/" + post.transaction, rel: "noopener" });
    link.appendChild(mono(post.id));
    first.appendChild(link);
    tr.appendChild(first);
    var state = post.state + (post.taken && post.state !== "settled" && post.state !== "claimed" ? ", statement taken" : "");
    tr.appendChild(el("td", state, { class: post.state === "listed" ? "ok" : "muted" }));
    tr.appendChild(el("td", units(post.maximumAmount)));
    tr.appendChild(el("td", when(post.fundBy)));
    tr.appendChild(el("td", when(post.deliverBy)));
    var statement = el("td"); statement.appendChild(mono(post.statementSha256)); tr.appendChild(statement);
    var program = el("td"); program.appendChild(mono(post.program));
    if (site.programs.indexOf(post.program.substr(2)) < 0) program.appendChild(el("span", " (not a program listed here)", { class: "muted" }));
    tr.appendChild(program);
    var node = el("td"); node.appendChild(mono(post.buyerNode)); tr.appendChild(node);
    var poster = el("td");
    if (post.posterRole === "bounty buyer" || post.posterRole === "ladder buyer") poster.appendChild(el("span", "the " + post.posterRole));
    else if (post.poster === "elided") poster.appendChild(el("span", "elided", { class: "muted" }));
    else poster.appendChild(mono(post.poster));
    tr.appendChild(poster);
    return tr;
  }

  async function load() {
    var status = document.getElementById("tasks-status");
    var table = document.getElementById("tasks-table");
    var rows = document.getElementById("tasks-rows");
    status.className = "";
    status.textContent = "Reading the site's market index …";
    try {
      var response = await fetch("/market/market.json", { credentials: "omit" });
      if (!response.ok) throw new Error("HTTP " + response.status);
      listing = await response.json();
      if (listing.chainId !== site.network.chainId || String(listing.board).toLowerCase() !== site.board.address) {
        throw new Error("the index is for another board");
      }
      rows.textContent = "";
      listing.posts.forEach(function (post) { rows.appendChild(row(post)); });
      var listed = listing.posts.filter(function (p) { return p.state === "listed"; }).length;
      status.textContent = listing.posts.length + " post" + (listing.posts.length === 1 ? "" : "s") + " in the site's index at block " + listing.block + " (" + when(listing.blockTimestamp) + "), " + listed + " listed. States and joined orders: /market. Check them against the chain with the form below.";
      table.hidden = listing.posts.length === 0;
    } catch (error) {
      status.className = "bad";
      status.textContent = "Could not read the site's market index: " + error.message + ". The form below reads the board from the chain instead.";
    }
  }

  // Each listed post's Posted log, read at its block, against the index;
  // then the board's logs after the index's block (at most 40 queries).
  async function check() {
    var status = document.getElementById("tasks-status");
    var url = document.getElementById("rpc-url").value.trim();
    status.className = "";
    status.textContent = "Checking against " + url + " …";
    try {
      var chain = Number(BigInt(await rpc(url, "eth_chainId", [])));
      if (chain !== site.network.chainId) throw new Error("that endpoint serves chain " + chain + ", not " + site.network.chainId);
      var head = Number(BigInt(await rpc(url, "eth_blockNumber", [])));
      var posts = listing ? listing.posts : [];
      var differ = [];
      for (var i = 0; i < posts.length; i++) {
        var post = posts[i], at = "0x" + post.block.toString(16);
        var logs = await rpc(url, "eth_getLogs", [{ address: site.board.address, fromBlock: at, toBlock: at, topics: [POSTED, post.id] }]);
        var found = logs.filter(function (l) { return String(l.address).toLowerCase() === site.board.address; });
        if (found.length !== 1) { differ.push(short(post.id) + ": " + found.length + " Posted logs at its block"); continue; }
        var read = decodeLog(found[0]);
        Object.keys(read).forEach(function (key) {
          if (key === "kind" || (key === "poster" && post.poster === "elided") || (key === "buyerAddress" && post.buyerAddress === "elided")) return;
          if (String(read[key]) !== String(post[key])) differ.push(short(post.id) + ": " + key);
        });
      }
      var newer = 0, queries = 0, from = (listing ? listing.block : site.board.deployBlock - 1) + 1;
      for (; from <= head; from += CHUNK) {
        if (++queries > 40) throw new Error(differ.length + " differences in the listed posts; the blocks after the index are more than 40 queries");
        var to = Math.min(head, from + CHUNK - 1);
        var later = await rpc(url, "eth_getLogs", [{ address: site.board.address, fromBlock: "0x" + from.toString(16), toBlock: "0x" + to.toString(16), topics: [POSTED] }]);
        newer += later.length;
      }
      status.className = differ.length ? "bad" : "ok";
      status.textContent = (differ.length ? "Differs from the chain: " + differ.join("; ") + "." : "All " + posts.length + " listed posts match their Posted logs on chain.") +
        " " + newer + " post" + (newer === 1 ? "" : "s") + " after the index's block " + (listing ? listing.block : "") + ", read at block " + head + ".";
    } catch (error) {
      status.className = "bad";
      status.textContent = "Could not check against " + url + ": " + error.message + ". Try another endpoint for chain " + site.network.chainId + ".";
    }
  }

  document.getElementById("live").hidden = false;
  document.getElementById("rpc-form").addEventListener("submit", function (event) { event.preventDefault(); check(); });
  if (new URLSearchParams(location.search).get("selftest") === "1") {
    var failures = selfTest();
    var box = document.getElementById("selftest");
    box.hidden = false;
    box.className = failures.length ? "bad" : "ok";
    box.textContent = failures.length
      ? "Decoder self-test FAILED: " + failures.join("; ")
      : "Decoder self-test passed: " + site.vectors.length + " logs encoded by the Rust reference decode to the same values here.";
  }
  load();
})();

(function beacon() {
  var meta = document.querySelector('meta[name="qed-beacon"]');
  if (!meta || !window.fetch) return;
  var label = meta.getAttribute("content");
  var today = new Date().toISOString().slice(0, 10);
  // One stored value: today's UTC date and the labels this browser sent a
  // beacon for today, "2026-11-18 / /status". At most one beacon per label
  // per UTC day (a convention of this script; the collector cannot tell
  // browsers apart). Without storage, no beacon at all.
  var first;
  try {
    var stored = String(localStorage.getItem("qed-beacon-day") || "").split(" ");
    first = stored[0] !== today;
    var sent = first ? [] : stored.slice(1);
    if (sent.indexOf(label) >= 0) return;
    sent.push(label);
    localStorage.setItem("qed-beacon-day", today + " " + sent.join(" "));
  } catch (error) { return; /* no storage: nothing is sent */ }
  fetch("/analytics/beacon", {
    method: "POST",
    body: label + "\n" + (first ? "1" : "0"),
    credentials: "omit",
    keepalive: true,
    cache: "no-store",
    referrerPolicy: "no-referrer"
  }).catch(function () { /* a lost beacon is a lost count */ });
})();

(function visits() {
  var box = document.getElementById("visits");
  if (!box || !window.fetch) return;
  var status = document.getElementById("visits-status");
  function cell(value) {
    return value === null ? "suppressed" : String(value);
  }
  // Newest first. A week line ("qed-visits-week/1") since 2026-11-18; a day
  // line ("qed-visits/1") before it, kept as history.
  function caption(line) {
    if (line.record === "qed-visits-week/1") {
      var span = "The week " + line.from + " to " + line.to + " (UTC)";
      if (line.days < 7) span += ", counted from " + line.from + " only (" + line.days + " days): its earlier days were published day by day before 2026-11-18";
      return span + ". Each value is the count plus noise; suppressed: count plus noise under " + line.k + ".";
    }
    var rule = line.suppressed === "count plus noise under k"
      ? "suppressed: count plus noise under " + line.k
      : "suppressed: true count under " + line.k + " (the rule before 2026-11-15)";
    return "The day " + line.date + " (UTC), published day by day as until 2026-11-18. Each value is the count plus noise; " + rule + ".";
  }
  fetch("/analytics/published", { credentials: "omit", cache: "no-store" })
    .then(function (response) {
      if (!response.ok) throw new Error("HTTP " + response.status);
      return response.json();
    })
    .then(function (view) {
      var lines = (view.lines || []).slice().reverse();
      var counting = view.counting ? "Counting the week " + view.counting.from + " to " + view.counting.to + " (UTC); it is published after it ends." : "";
      if (!lines.length) {
        status.textContent = "Nothing published yet. " + counting;
        return;
      }
      lines.forEach(function (line) {
        var table = document.createElement("table");
        var c = document.createElement("caption");
        c.textContent = caption(line);
        table.appendChild(c);
        var head = document.createElement("tr");
        ["Path", "Returning", "First visit that day"].forEach(function (name) {
          var th = document.createElement("th"); th.textContent = name; head.appendChild(th);
        });
        table.appendChild(head);
        line.paths.concat([["malformed", line.malformed, null], ["rate-limited", line.limited, null]]).forEach(function (row, n) {
          var tr = document.createElement("tr");
          var path = document.createElement("td"); path.textContent = row[0]; tr.appendChild(path);
          var a = document.createElement("td"); a.textContent = cell(row[1]); tr.appendChild(a);
          var b = document.createElement("td"); b.textContent = n < line.paths.length ? cell(row[2]) : ""; tr.appendChild(b);
          table.appendChild(tr);
        });
        box.insertBefore(table, status);
      });
      status.textContent = counting;
    })
    .catch(function (error) {
      status.className = "bad";
      status.textContent = "Could not read /analytics/published: " + error.message + ".";
    });
})();

// On /visits: the acceptance rule (the module /verify runs) on the
// analytics claim, downloaded only when asked for.
(function visitsCheck() {
  var box = document.getElementById("visits-check");
  if (!box || !window.WebAssembly || !window.crypto || !crypto.subtle) return;
  box.hidden = false;
  var run = document.getElementById("visits-check-run");
  var status = document.getElementById("visits-check-status");
  var out = document.getElementById("visits-check-verdict");
  function hex(buffer) {
    return Array.prototype.map.call(new Uint8Array(buffer), function (b) { return b.toString(16).padStart(2, "0"); }).join("");
  }
  async function fetchBytes(url) {
    if (!/^\/[^\/\\]/.test(url)) throw new Error(url + ": not a path on this site");
    var response = await fetch(url, { credentials: "omit" });
    if (!response.ok) throw new Error(url + ": HTTP " + response.status);
    return new Uint8Array(await response.arrayBuffer());
  }
  function row(term, text, cls) {
    var dt = document.createElement("dt"); dt.textContent = term;
    var dd = document.createElement("dd"); dd.textContent = text;
    if (cls) dd.className = cls;
    out.appendChild(dt); out.appendChild(dd);
  }
  var compiled = null;
  run.addEventListener("click", async function () {
    run.disabled = true;
    out.hidden = true;
    out.textContent = "";
    status.className = "";
    try {
      if (!compiled) {
        status.textContent = "Downloading the checker (" + box.getAttribute("data-bytes") + " bytes)…";
        var wasm = await fetchBytes(box.getAttribute("data-wasm"));
        var got = hex(await crypto.subtle.digest("SHA-256", wasm));
        if (got !== box.getAttribute("data-sha256")) throw new Error("the checker's SHA-256 is " + got + ", not the one this page names");
        compiled = await WebAssembly.compile(wasm);
      }
      status.textContent = "Fetching the statement, proof and policy…";
      var policy = await fetchBytes(box.getAttribute("data-policy"));
      var statement = await fetchBytes(box.getAttribute("data-statement"));
      var artifact = await fetchBytes(box.getAttribute("data-artifact"));
      status.textContent = "Checking in this tab…";
      await new Promise(function (resolve) { setTimeout(resolve, 30); });
      var started = performance.now();
      var verdict;
      try {
        var e = (await WebAssembly.instantiate(compiled, {})).exports;
        var put = function (bytes) {
          var p = e.qed_alloc(bytes.length);
          new Uint8Array(e.memory.buffer, p, bytes.length).set(bytes);
          return [p, bytes.length];
        };
        var pl = put(policy);
        var st = put(statement);
        var ar = put(artifact);
        var packed = e.qed_check(pl[0], pl[1], st[0], st[1], ar[0], ar[1]);
        var ptr = Number(packed >> 32n), len = Number(packed & 0xffffffffn);
        verdict = JSON.parse(new TextDecoder().decode(new Uint8Array(e.memory.buffer, ptr, len)));
      } catch (trap) {
        if (trap instanceof WebAssembly.RuntimeError && /unreachable/i.test(trap.message)) {
          verdict = { verdict: "refused", refusal: "KernelRefused", detail: "the checker aborted on a kernel refusal" };
        } else {
          throw new Error("the browser could not finish the check (" + trap.message + "). This is not a verdict");
        }
      }
      var seconds = ((performance.now() - started) / 1000).toFixed(1);
      var ok = verdict.verdict === "accepted";
      row("Verdict", ok ? "Accepted: " + verdict.proof + " proves QedVisits.claim (" + verdict.declarations + " declarations checked)" : "Refused: " + verdict.refusal + (verdict.detail ? " — " + verdict.detail : ""), ok ? "ok" : "bad");
      var want = box.getAttribute("data-policy-hash");
      if (verdict.policyHash) row("Policy hash", verdict.policyHash === want ? "equals the one this page names" : "DIFFERS from the one this page names, " + want, verdict.policyHash === want ? "ok" : "bad");
      row("What this covers", "The four clauses of QedVisits.claim above: the pointwise ratio, post-processing, and finite sets of noisy values. Not the Mathlib proofs in the table below.");
      row("Time", seconds + " s in this tab");
      out.hidden = false;
      status.textContent = "";
    } catch (error) {
      status.className = "bad";
      status.textContent = "No verdict: " + error.message + ".";
    } finally {
      run.disabled = false;
    }
  });
})();

// (7) /post/wallet and /desk. The wallet is the buyer's (window.ethereum):
// it sends the board's post call and signs the winning order's token
// authorization. The inbox on this origin (/inbox/*) holds offers and makes
// the post call and the typed data from its Rust definitions; this script
// encodes neither. Every call carries a DPoP proof from a P-256 key made in
// this tab, which cannot be exported; it is kept in this browser's
// IndexedDB so a reload keeps the session.
(function inbox() {
  var postBox = document.getElementById("inbox-post");
  var deskBox = document.getElementById("inbox-desk");
  if (!postBox && !deskBox) return;
  var box = postBox || deskBox;
  var status = document.getElementById("inbox-status");
  function say(text, cls) { status.className = cls || ""; status.textContent = text; }
  var cfgEl = document.getElementById("inbox-config");
  var cfg = cfgEl ? JSON.parse(cfgEl.textContent) : { open: false };
  if (!cfg.open) return;
  box.hidden = false;
  if (!window.ethereum) { say("No wallet in this browser (window.ethereum is absent).", "bad"); return; }
  if (!window.crypto || !crypto.subtle || !window.indexedDB) { say("This browser lacks WebCrypto or IndexedDB.", "bad"); return; }

  function b64url(bytes) {
    var s = ""; bytes = new Uint8Array(bytes);
    for (var i = 0; i < bytes.length; i++) s += String.fromCharCode(bytes[i]);
    return btoa(s).replace(/\+/g, "-").replace(/\//g, "_").replace(/=+$/, "");
  }
  function utf8(text) { return new TextEncoder().encode(text); }
  function hexOf(bytes) {
    return "0x" + Array.prototype.map.call(new Uint8Array(bytes), function (b) { return ("0" + b.toString(16)).slice(-2); }).join("");
  }
  function store(mode, act) {
    return new Promise(function (resolve, reject) {
      var open = indexedDB.open("qed-inbox", 1);
      open.onupgradeneeded = function () { open.result.createObjectStore("keys"); };
      open.onerror = function () { reject(open.error); };
      open.onsuccess = function () {
        var tx = open.result.transaction("keys", mode);
        var req = act(tx.objectStore("keys"));
        req.onsuccess = function () { resolve(req.result); };
        req.onerror = function () { reject(req.error); };
      };
    });
  }
  var keyPair = null, jwk = null;
  function key() {
    if (keyPair) return Promise.resolve(keyPair);
    return store("readonly", function (s) { return s.get("dpop"); }).then(function (found) {
      if (found) return found;
      return crypto.subtle.generateKey({ name: "ECDSA", namedCurve: "P-256" }, false, ["sign", "verify"]).then(function (pair) {
        return store("readwrite", function (s) { return s.put(pair, "dpop"); }).then(function () { return pair; });
      });
    }).then(function (pair) {
      keyPair = pair;
      return crypto.subtle.exportKey("jwk", pair.publicKey);
    }).then(function (pub) { jwk = { kty: "EC", crv: "P-256", x: pub.x, y: pub.y }; return keyPair; });
  }
  function proof(method, path) {
    return key().then(function (pair) {
      var jti = new Uint8Array(32); crypto.getRandomValues(jti);
      var header = b64url(utf8(JSON.stringify({ typ: "dpop+jwt", alg: "ES256", jwk: jwk })));
      var claims = b64url(utf8(JSON.stringify({ jti: hexOf(jti).slice(2), htm: method, htu: location.origin + path, iat: Math.floor(Date.now() / 1000) })));
      var input = header + "." + claims;
      return crypto.subtle.sign({ name: "ECDSA", hash: "SHA-256" }, pair.privateKey, utf8(input)).then(function (sig) { return input + "." + b64url(sig); });
    });
  }
  function api(method, path, body) {
    if (path.indexOf("/inbox/") !== 0) return Promise.reject(new Error("not an inbox path: " + path));
    return proof(method, path).then(function (dpop) {
      var init = { method: method, credentials: "omit", headers: { "DPoP": dpop } };
      if (body !== undefined) { init.headers["Content-Type"] = "application/json"; init.body = JSON.stringify(body); }
      return fetch(path, init);
    }).then(function (r) {
      return r.json().catch(function () { return {}; }).then(function (v) {
        if (!r.ok) { var e = new Error(v.refused || ("HTTP " + r.status)); e.status = r.status; throw e; }
        return v;
      });
    });
  }
  function eth(method, params) { return window.ethereum.request({ method: method, params: params || [] }); }
  var account = null;
  function signIn() {
    return eth("eth_requestAccounts").then(function (accounts) {
      account = accounts[0];
      return eth("eth_chainId");
    }).then(function (chain) {
      if (parseInt(chain, 16) !== cfg.chainId) throw new Error("the wallet is on chain " + parseInt(chain, 16) + "; switch it to chain " + cfg.chainId);
      return api("POST", "/inbox/challenge");
    }).then(function (c) {
      return eth("personal_sign", [hexOf(utf8(c.message)), account]).then(function (sig) {
        return api("POST", "/inbox/session", { nonce: c.nonce, signature: sig });
      });
    }).then(function (s) { say("Signed in as " + s.wallet + "."); return s; });
  }
  function units(text, decimals) {
    var m = /^\s*(\d+)(?:\.(\d+))?\s*$/.exec(text || "");
    if (!m) return null;
    var frac = (m[2] || "").slice(0, decimals);
    while (frac.length < decimals) frac += "0";
    return BigInt(m[1] + frac);
  }
  var connect = document.getElementById("inbox-connect");

  if (postBox) {
    var send = document.getElementById("inbox-send");
    var row = document.getElementById("inbox-row");
    (cfg.catalogue || []).forEach(function (r, i) {
      var o = document.createElement("option"); o.value = String(i); o.textContent = r.name + " (cap " + r.cap + " USDC)"; row.appendChild(o);
    });
    function val(id) { return document.getElementById(id).value; }
    function set(id, v) { document.getElementById(id).value = v; }
    row.addEventListener("change", function () {
      var r = cfg.catalogue[Number(row.value)];
      if (!r) return;
      set("inbox-sha256", r.policy.statementSha256); set("inbox-blake3", r.statementBlake3);
      set("inbox-claim", r.policy.claim); set("inbox-axioms", (r.policy.permittedAxioms || []).join(","));
      set("inbox-bytes", r.policy.maximumArtifactBytes); set("inbox-cap", r.cap);
    });
    connect.addEventListener("click", function () {
      signIn().then(function () { send.disabled = false; }, function (e) { say("Not signed in: " + e.message + ".", "bad"); });
    });
    send.addEventListener("click", function () {
      var cap = units(val("inbox-cap"), cfg.decimals);
      if (cap === null || cap <= 0n) { say("The cap is not an amount of USDC.", "bad"); return; }
      var now = Math.floor(Date.now() / 1000);
      var fundBy = now + Math.round(Number(val("inbox-fund")) * 3600);
      var deliverBy = fundBy + Math.round(Number(val("inbox-deliver")) * 3600);
      var policy = {
        statementSha256: val("inbox-sha256").trim(), claim: val("inbox-claim").trim(),
        permittedAxioms: val("inbox-axioms").split(",").map(function (s) { return s.trim(); }).filter(Boolean),
        maximumArtifactBytes: Number(val("inbox-bytes")),
      };
      send.disabled = true;
      var balanceCall = { to: cfg.asset, data: "0x70a08231" + account.slice(2).toLowerCase().padStart(64, "0") };
      eth("eth_call", [balanceCall, "latest"]).then(function (bal) {
        if (BigInt(bal) < cap) throw new Error("the wallet holds " + BigInt(bal) + " USDC units, less than the cap of " + cap);
        return eth("eth_getBalance", [account, "latest"]);
      }).then(function (wei) {
        if (BigInt(wei) === 0n) throw new Error("the wallet holds no ETH for the post's gas");
        return api("POST", "/inbox/draft", { policy: policy, statementBlake3: val("inbox-blake3").trim(), cap: cap.toString(), fundBy: fundBy, deliverBy: deliverBy });
      }).then(function (draft) {
        say("The wallet is asked to send the post call to the board " + draft.to + ".");
        return eth("eth_sendTransaction", [{ from: account, to: draft.to, data: draft.data }]).then(function (hash) {
          say("Sent " + hash + "; waiting for it to be included.");
          return new Promise(function (resolve, reject) {
            var tries = 0;
            (function poll() {
              eth("eth_getTransactionReceipt", [hash]).then(function (r) {
                if (r) return r.status === "0x1" ? resolve(r) : reject(new Error("the post reverted"));
                if (++tries > 100) return reject(new Error("not included after 5 minutes"));
                setTimeout(poll, 3000);
              }, reject);
            })();
          });
        }).then(function (receipt) {
          return api("POST", "/inbox/posts", { id: draft.id, block: parseInt(receipt.blockNumber, 16), policy: draft.policy });
        });
      }).then(function (posted) {
        say("Posted. The desk for it is /desk#" + posted.id + ".", "ok");
        location.assign("/desk#" + posted.id);
      }).catch(function (e) {
        send.disabled = false;
        say("Not posted: " + e.message + ".", "bad");
      });
    });
  }

  if (deskBox) {
    var id = location.hash.slice(1);
    var sign = document.getElementById("desk-sign");
    var winner = null;
    function show(elId, text) { document.getElementById(elId).textContent = text; }
    show("desk-id", id || "(none: open this page as /desk#<post ID>)");
    function refresh() {
      if (!id || !account) return;
      api("GET", "/inbox/posts/" + id).then(function (v) {
        show("desk-phase", v.phase);
        show("desk-closes", v.closesAt ? new Date(v.closesAt * 1000).toISOString() : "—");
        show("desk-offers", String(v.offers));
        winner = v.winner || null;
        show("desk-winner", winner
          ? "order " + winner.ticket + " from " + winner.seller + " for " + winner.amount + " USDC units, fund by " + new Date(winner.fundBy * 1000).toISOString() + ", deliver by " + new Date(winner.deliverBy * 1000).toISOString() + "; review: " + winner.review
          : "none yet");
        sign.disabled = !(winner && winner.typedData && v.phase === "awaiting");
      }, function (e) { say("Could not read the post: " + e.message + ".", "bad"); });
    }
    connect.addEventListener("click", function () {
      signIn().then(function () { refresh(); setInterval(refresh, 15000); }, function (e) { say("Not signed in: " + e.message + ".", "bad"); });
    });
    sign.addEventListener("click", function () {
      if (!winner || !winner.typedData) return;
      sign.disabled = true;
      eth("eth_signTypedData_v4", [account, JSON.stringify(winner.typedData)]).then(function (sig) {
        return api("POST", "/inbox/posts/" + id + "/signature", { ticket: winner.ticket, signature: sig });
      }).then(function () {
        say("Signed. The inbox passed the signature to the winning seller, who funds the order.", "ok");
        refresh();
      }).catch(function (e) {
        say("Not passed on: " + e.message + ".", "bad");
        refresh();
      });
    });
  }
})();

// This code runs only when the user opens a live HTML copy in their browser.
(() => {
  "use strict";
  const ns = "http://www.w3.org/2000/svg";
  const button = document.createElement("button");
  button.type = "button";
  button.id = "svgtocanva-save-styled-svg";
  button.textContent = "Save styled SVG";
  button.style.cssText = "position:fixed;bottom:16px;left:16px;z-index:2147483647;cursor:pointer;background:#152636;color:#fff;padding:11px 18px;border:1px solid #ffffff52;border-radius:8px;font:600 14px system-ui;box-shadow:0 3px 12px #0003";
  document.body.appendChild(button);
  function mainDrawing() {
    const preferred = document.getElementById(button.dataset.svgId || "");
    if (preferred?.localName === "svg") return preferred;
    const choices = [...document.querySelectorAll("svg")].filter(el =>
      !el.parentElement?.closest("svg,button,nav") && el.getClientRects().length && getComputedStyle(el).visibility !== "hidden");
    function score(el) {
      const rect = el.getBoundingClientRect();
      return rect.width*rect.height*(1+Math.log1p(el.querySelectorAll("*").length));
    }
    return choices.sort((a,b)=>score(b)-score(a))[0];
  }
  function localRefs(s) {
    return s.replace(/url\(\s*["']?([^'")]*?)["']?\s*\)/g, (token, raw) => {
      if (raw.startsWith("#")) return "url("+raw+")";
      if (raw.includes("#") && raw.split("#")[0] === location.href.split("#")[0])
        return "url(#"+raw.split("#")[1]+")";
      return token;
    });
  }
  function capture(source) {
    const out = source.cloneNode(true);
    const box = source.viewBox.baseVal;
    const rect = source.getBoundingClientRect();
    const w = box.width || rect.width, h = box.height || rect.height;
    if (!(w>0 && h>0)) throw Error("The drawing is hidden or has no dimensions.");
    out.setAttribute("width", String(w));
    out.setAttribute("height", String(h));
    if (!box.width) out.setAttribute("viewBox", "0 0 "+w+" "+h);
    out.style.removeProperty("width");
    out.style.removeProperty("height");
    const props = ("color fill fill-opacity fill-rule stroke stroke-width stroke-opacity stroke-dasharray "+
      "stroke-dashoffset stroke-miterlimit stroke-linecap stroke-linejoin paint-order vector-effect "+
      "font-family font-size font-style font-weight font-stretch font-variant letter-spacing word-spacing text-anchor "+
      "dominant-baseline alignment-baseline white-space text-decoration text-transform visibility opacity "+
      "clip-path clip-rule mask filter mix-blend-mode isolation marker-start marker-end marker-mid "+
      "stop-color stop-opacity flood-color flood-opacity lighting-color color-interpolation-filters").split(" ");
    const originals = [source,...source.querySelectorAll("*")];
    const copies = [out,...out.querySelectorAll("*")];
    // Compare to the same SVG isolated from the page's CSS, so attributes that
    // already produce the correct appearance stay editable as attributes.
    const host = document.createElement("div");
    host.style.cssText = "all:initial;position:fixed;left:-100000px;top:0;opacity:0;pointer-events:none";
    const isolated = host.attachShadow({mode:"closed"});
    const baseline = out.cloneNode(true);
    const peers = [baseline,...baseline.querySelectorAll("*")];
    for (const el of [...copies,...peers]) {
      for (const a of [...el.attributes]) {
        if (/^on/i.test(a.name) || /^\s*javascript:/i.test(a.value)) el.removeAttribute(a.name);
      }
      if (el.localName === "script") el.remove();
    }
    isolated.appendChild(baseline);
    document.body.appendChild(host);
    try {
      originals.forEach((el,i) => {
        if (el.namespaceURI !== ns || ["style","script","title","desc"].includes(el.localName)) return;
        const live = getComputedStyle(el), detached = getComputedStyle(peers[i]);
        const dest = copies[i];
        for (const k of props) {
          const v = localRefs(live.getPropertyValue(k));
          if (v && (v !== localRefs(detached.getPropertyValue(k)) || dest.style.getPropertyValue(k).includes("var(")))
            dest.style.setProperty(k,v);
        }
        if (live.display === "none" && detached.display !== "none") dest.style.display = "none";
        if (live.transform !== detached.transform) {
          dest.style.transform = live.transform;
          dest.style.transformOrigin = live.transformOrigin;
        }
      });
    } finally {
      host.remove();
    }
    // Copy externally defined SVG symbols or paint servers referenced by ID.
    const ids = new Set(copies.map(el=>el.id).filter(Boolean));
    const defs = document.createElementNS(ns,"defs");
    const queue = [...copies];
    for (const el of queue) {
      for (const a of [...el.attributes]) {
        const refs = [...a.value.matchAll(/url\(\s*['"]?#([^'")\s]+)/g)].map(m=>m[1]);
        if (a.localName==="href" && a.value.startsWith("#")) refs.push(a.value.slice(1));
        for (const key of refs) {
          if (ids.has(key)) continue;
          ids.add(key);
          const ext = document.getElementById(key);
          if (!ext || ext.namespaceURI!==ns || ext.contains(source)) continue;
          const included=ext.cloneNode(true);
          defs.appendChild(included);
          queue.push(included,...included.querySelectorAll("*"));
        }
      }
    }
    if (defs.children.length) out.prepend(defs);
    out.querySelectorAll("script").forEach(el=>el.remove());
    for (const el of defs.querySelectorAll("*")) for (const a of [...el.attributes])
      if (/^on/i.test(a.name) || /^\s*javascript:/i.test(a.value)) el.removeAttribute(a.name);
    const fontCSS = new Set();
    for (const link of document.querySelectorAll('link[rel~="stylesheet"]')) {
      if (link.href.startsWith("https://fonts.googleapis.com/")) fontCSS.add('@import url("'+link.href+'");');
    }
    for (const sheet of document.styleSheets) {
      try {
        for (const rule of sheet.cssRules) {
          if (rule.type===CSSRule.FONT_FACE_RULE) fontCSS.add(rule.cssText);
          if (rule.type===CSSRule.IMPORT_RULE && rule.href.startsWith("https://fonts.googleapis.com/")) fontCSS.add(rule.cssText);
        }
      } catch { /* A cross-origin stylesheet may be inaccessible. */ }
    }
    if (fontCSS.size) {
      const style = document.createElementNS(ns,"style");
      style.textContent = [...fontCSS].join("\n");
      out.prepend(style);
    }
    return '<?xml version="1.0" encoding="UTF-8"?>\n'+new XMLSerializer().serializeToString(out);
  }
  button.dataset.svgId = document.currentScript?.dataset.svgId || "";
  button.addEventListener("click",async () => {
    button.disabled = true;
    try {
      const svg = mainDrawing();
      if (!svg) throw Error("No visible inline SVG found. Open the design first.");
      if (document.fonts) await document.fonts.ready;
      const xml = capture(svg);
      const file = URL.createObjectURL(new Blob([xml],{type:"image/svg+xml;charset=utf-8"}));
      const a = document.createElement("a");
      a.href=file;
      a.download=(document.title || svg.id || "Design").replace(/[^a-z0-9_-]+/ig,"-").slice(0,80)+".svg";
      a.click();
      setTimeout(()=>URL.revokeObjectURL(file),30000);
    } catch (err) {
      alert("Could not save styled SVG. "+err.message);
    } finally {
      button.disabled = false;
    }
  });
})();

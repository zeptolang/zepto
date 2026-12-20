(function(){
  const D = JSON.parse(DATA), bad = [], seen = {pages:0, links:0};
  const U = ['href','src','action','formaction','poster','xlink:href','to','values'];
  const parse = h => new DOMParser().parseFromString(h, 'text/html');
  // the structure of a page: elements, names of attributes, where comments and texts stand
  const shape = d => { const o=[]; const w=n=>{ if(n.nodeType==1){ o.push('<'+n.namespaceURI.slice(-4)+n.nodeName+' '+[...n.attributes].map(a=>a.name).join(',')); for(const c of n.childNodes) w(c); o.push('>'); } else if(n.nodeType==8) o.push('#c') }; w(d.documentElement); return o.join(' ') };
  const run = v => { let u; try { u = new URL(v, 'https://base.test/d/') } catch(e) { return false } return ['javascript:','vbscript:','data:'].includes(u.protocol) };
  for (const c of D.cases) {
    const a = shape(parse(c.base));
    c.atk.forEach((h, i) => {
      const d = parse(h); seen.pages++;
      if (shape(d) != a) bad.push(['structure', c.t, D.atk[i], h]);
      for (const e of d.querySelectorAll('*')) for (const at of e.attributes) if (U.includes(at.name)) {
        seen.links++;
        for (const v of at.name=='values' ? at.value.split(';') : [at.value]) if (run(v)) {
          // the template itself may say javascript: without any value in it
          const own = [...parse(c.base).querySelectorAll('*')].some(x => [...x.attributes].some(y => y.name==at.name && y.value==at.value));
          if (!own) bad.push(['address', c.t, D.atk[i], h]);
        }
      }
    });
  }
  return JSON.stringify({seen, n: bad.length, bad: bad.slice(0, 12)});
})()

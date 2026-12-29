// Runtime consumes transition data emitted by Lean. No physical update rule.
export function createEngine([outer, extended]) {
  const build = (rows, key) => {
    const m = new Map(rows.map(r => [r[key], r]));
    if (m.size !== rows.length) throw Error('noninjective table');
    return m;
  };
  const o = build(outer,0), ov = build(outer,2), e = build(extended,0), ev = build(extended,2);
  const get = (map,id) => { const r=map.get(id); if(!r) throw Error('outside source domain'); return r; };
  return Object.freeze({
    outer: Object.freeze({states:()=>[...o.keys()], step:id=>get(o,id)[1], encode:id=>get(o,id)[2],
      decode:id=>get(ov,id)[4], translatedStep:id=>get(ov,id)[3]}),
    extended: Object.freeze({states:()=>[...e.keys()], step:id=>get(e,id)[1], encode:id=>get(e,id)[2],
      decode:id=>get(ev,id)[5], translatedStep:id=>get(ev,id)[3], observe:id=>get(e,id)[6]}),
    // Alternative is exposed only for falsification, not native evolution.
    externalSwapStep:id=>get(ev,id)[4]
  });
}

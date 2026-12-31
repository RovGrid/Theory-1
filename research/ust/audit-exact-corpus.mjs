// ROVGRID full-corpus JS structural audit; Lean kernels remain authoritative.
// No source theorem is replaced by a finite test or an assumed truth value.
import { createReadStream, readFileSync, writeFileSync } from 'node:fs';
import { createHash } from 'node:crypto';
import { createInterface } from 'node:readline';
import { join } from 'node:path';
import { strict as assert } from 'node:assert';
const SOURCE='158d5fa7fea6e1a24f0ccd83ed8b0da7e72f2d07';
const RAW='c1f5b209e1393e4b34adae0d6a8e35731ec36d791488ca0953b096923cdfc9bf';
const ROOTS='510ae14132914ea5e4754fcccbbbfe9c19b39771741c872637fe94da4950e078';
const key=x=>JSON.stringify(x);
const read=(dir,f)=>readFileSync(join(dir,f),'utf8');
const requireThat=(p,msg)=>{if(!p)throw Error(msg)};
const bound=32_000_000;
function index(i){requireThat(Number.isSafeInteger(i)&&i>=0&&i<bound,'bad reference index');return i}
function ledger(cap=bound){
  const seen=new Uint8Array(cap),needed=new Uint8Array(cap);
  const slot=i=>{index(i);requireThat(i<cap,'reference outside ledger');return i};
  return {
    add(i){i=slot(i);requireThat(!seen[i],'duplicate expression');seen[i]=1},
    ref(i){needed[slot(i)]=1},
    finish(){for(let i=0;i<cap;i++)requireThat(!needed[i]||seen[i],'missing expression '+i)},
    has(i){return seen[slot(i)]===1}
  };
}
function verifyRoots(roots,decls){
  return roots.map((r,i)=>{
    requireThat(r.identity_verified===true,'unverified root');
    const d=decls.get(key(r.name));
    requireThat(d,'missing root '+r.display);
    if(r.audited)requireThat(d.kind==='thm'||d.kind==='axiom','bad audited declaration '+r.display);
    if(d.kind==='thm')requireThat(d.body!==null,'missing theorem body');
    return {occurrence:i,module:r.module,name:r.name,display:r.display,audited:r.audited,kind:d.kind,type:d.type,body:d.body,structural_status:'CHECKED',mathematical_js_status:'NOT_INDIVIDUALLY_REPLAYED'};
  });
}
function selfTest(){
  assert.deepEqual(moduleNames({M:{path:'M.lean',sha256:'a'.repeat(64)}}),['M']);
  assert.throws(()=>moduleNames(['M']),/invalid scope manifest/);
  assert.throws(()=>moduleNames({M:{path:'M.lean',sha256:'bad'}}),/invalid module metadata/);
  const l=ledger(8);l.add(0);l.ref(0);l.finish();
  assert.throws(()=>l.add(0),/duplicate/);
  l.ref(1);assert.throws(()=>l.finish(),/missing expression/);
  l.add(1);l.finish();
  const root={name:['t'],display:'t',module:'M',audited:true,identity_verified:true};
  const d=new Map([[key(root.name),{kind:'thm',type:0,body:1}]]);
  assert.equal(verifyRoots([root],d).length,1);
  assert.throws(()=>verifyRoots([root],new Map()),/missing root/);
  assert.throws(()=>verifyRoots([{...root,identity_verified:false}],d),/unverified root/);
  assert.throws(()=>verifyRoots([root],new Map([[key(root.name),{kind:'thm',type:0,body:null}]])),/missing theorem body/);
  console.log('JS_FULL_CORPUS_NEGATIVE_CONTROLS_PASS');
}
selfTest();
if(process.argv[2]==='--self-test')process.exit(0);
const dir=process.argv[2];requireThat(dir,'usage: node audit.mjs EXPORT_DIR');
requireThat(read(dir,'commit.txt').trim()===SOURCE,'wrong source commit');
const rawHash=createHash('sha256');
for await(const chunk of createReadStream(join(dir,'export.ndjson')))rawHash.update(chunk);
requireThat(rawHash.digest('hex')===RAW,'wrong export bytes');
// scope.json is a map from module name to pinned source metadata.
function moduleNames(scope){
  requireThat(scope!==null&&typeof scope==='object'&&!Array.isArray(scope),'invalid scope manifest');
  for(const [name,v] of Object.entries(scope)){
    requireThat(name.length>0&&typeof v.path==='string'&&/^[a-f0-9]{64}$/.test(v.sha256),'invalid module metadata '+name);
  }
  return Object.keys(scope);
}
const manifest=moduleNames(JSON.parse(read(dir,'scope.json')));
const modules=[],roots=[],rootHash=createHash('sha256');
for(const line of read(dir,'export.log').split(/\r?\n/)){
  if(line.startsWith('MODULE|'))modules.push(line.slice(7).trim());
  if(line.startsWith('ROOT|')){
    const r=JSON.parse(line.slice(5));roots.push(r);
    rootHash.update('ROOT|'+JSON.stringify({audited:r.audited,display:r.display,identity_verified:r.identity_verified,module:r.module,name:r.name})+'\n');
  }
}
requireThat(rootHash.digest('hex')===ROOTS,'wrong ordered root ledger');
const modSet=new Set(modules),rootSet=new Set(roots.map(r=>key(r.name)));
requireThat(modules.length===226&&modSet.size===226&&manifest.length===226&&manifest.every(m=>modSet.has(m)),'module mismatch: log='+modules.length+' unique='+modSet.size+' scope='+manifest.length+' missing='+manifest.filter(m=>!modSet.has(m)).slice(0,8).join(','));
requireThat(roots.length===9975&&rootSet.size===9971&&roots.every(r=>modSet.has(r.module)),'root mismatch');
const names=new Map([[0,[]]]),decls=new Map(),axioms=new Set(),expressions=ledger();
let expressionCount=0,declarationCount=0,records=0;
function declaration(v,kind){
  requireThat(names.has(v.name),'unknown declaration name');
  const name=key(names.get(v.name));
  requireThat(!decls.has(name),'duplicate declaration '+name);
  expressions.ref(v.type);
  const body=v.value??null;
  if(body!==null)expressions.ref(body);
  if(kind==='thm')requireThat(body!==null,'missing theorem body');
  decls.set(name,{kind,type:v.type,body});
  if(kind==='axiom')axioms.add(name);
  declarationCount++;
}
for await(const line of createInterface({input:createReadStream(join(dir,'export.ndjson')),crlfDelay:Infinity})){
  const o=JSON.parse(line);records++;
  if('in' in o){
    const v=o.str??o.num;
    requireThat(v&&names.has(v.pre)&&!names.has(o.in),'invalid name record');
    names.set(o.in,[...names.get(v.pre),v.str??v.i]);
  }else if('ie' in o){
    expressions.add(o.ie);expressionCount++;
    const k=['bvar','sort','const','app','lam','forallE','letE','proj','natVal','strVal','mdata'].find(k=>Object.hasOwn(o,k));
    requireThat(k,'unknown expression constructor');
    const v=o[k];
    if(k==='app'){expressions.ref(v.fn);expressions.ref(v.arg)}
    else if(k==='lam'||k==='forallE'){expressions.ref(v.type);expressions.ref(v.body)}
    else if(k==='letE'){expressions.ref(v.type);expressions.ref(v.value);expressions.ref(v.body)}
    else if(k==='proj'){requireThat(names.has(v.typeName),'unknown projection name');expressions.ref(v.struct)}
    else if(k==='mdata')expressions.ref(v.expr);
    else if(k==='const')requireThat(names.has(v.name),'unknown constant name');
    // Numeric literals are not evaluated here; exact bytes are digest-pinned.
  }else if('inductive' in o){
    for(const k of ['types','ctors','recs'])for(const v of o.inductive[k])declaration(v,k);
  }else if('il' in o||'meta' in o){
    // Universe semantics remain the responsibility of the formal kernels.
  }else{
    const k=['axiom','def','opaque','thm','quot'].find(k=>Object.hasOwn(o,k));
    requireThat(k,'unknown export record');declaration(o[k],k);
  }
}
expressions.finish();
requireThat(declarationCount===69855,'declaration count mismatch');
const allowed=new Set([key(['Classical','choice']),key(['Quot','sound']),key(['propext'])]);
requireThat([...axioms].every(a=>allowed.has(a)),'unexpected axiom');
const rows=verifyRoots(roots,decls);
const audited=rows.filter(r=>r.audited).length;
requireThat(audited===8245&&rows.length-audited===1730,'audited partition mismatch');
const receipt={source_commit:SOURCE,export_sha256:RAW,root_sha256:ROOTS,modules:modules.length,root_occurrences:rows.length,audited_rows:audited,nonproof_rows:rows.length-audited,exported_declarations:declarationCount,expression_records:expressionCount,records,structural_js_coverage:1,individual_mathematical_js_coverage:0,semantic_proof_replay:false,axioms:[...axioms].map(JSON.parse),status:'STRUCTURAL_PASS'};
writeFileSync(join(dir,'js-corpus-rows.json'),JSON.stringify(rows,null,2)+'\n');
writeFileSync(join(dir,'js-corpus-summary.json'),JSON.stringify(receipt,null,2)+'\n');
console.log(JSON.stringify(receipt,null,2));

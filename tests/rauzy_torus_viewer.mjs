// Presentation-only conformance replay. No npm packages or network needed.
import assert from "node:assert/strict";
import {createHash} from "node:crypto";
import {readFileSync} from "node:fs";
import {fileURLToPath} from "node:url";
import vm from "node:vm";

const repo = fileURLToPath(new URL("../", import.meta.url));
const read = path => readFileSync(repo + path);
const html = read("docs/rauzy-torus-leaf.html").toString("utf8");
const bytes = read("evidence/rauzy-torus-2026-10-21/named.jsonl");
const rows = bytes.toString("utf8").trim().split("\n").map(JSON.parse);
const data = JSON.parse(html.match(/<script id="psc-named-evidence" type="application\/json">\s*([\s\S]*?)<\/script>/)[1]);
assert.equal(data.schema, "psc-rauzy-torus/v1");
assert.equal(data.source_sha256,createHash("sha256").update(bytes).digest("hex"));
assert.equal(data.source_git_blob,createHash("sha1").update("blob "+bytes.length+"\0").update(bytes).digest("hex"));
const project = r => r.status==="diagnostic"
  ? {name:r.name,sigma:r.sigma,status:r.status,scale_bits:r.scale_bits,freq_floor:r.freq_floor,points:r.points,letter:r.letter.join("")}
  : {name:r.name,sigma:r.sigma,status:r.status,reason:r.reason};
assert.deepEqual(data.records,rows.map(project));
assert.equal(rows.filter(r=>r.status==="refused").length,1);
assert.equal(rows.find(r=>r.status==="refused").name,"nonunit_control");
assert(!html.includes('<option value="nonunit'));

const S=1n<<40n;
const floorDiv=(x,d)=>x>=0n?x/d:(x-d+1n)/d;
let matched=0, grids=0;
for(const row of rows.filter(r=>r.status==="diagnostic")){
  assert.equal(row.points,8192);
  const p=[0n,0n],g=BigInt(row.grid),cell=S/g,seen=new Set();
  const lifts=Array(row.grid**2).fill(0);let undecided=0;
  for(let n=0;n<row.points;n++){
    const hi=p.map((v,i)=>S*v-BigInt(n)*BigInt(row.freq_floor[i]));
    const lo=hi.map(x=>x-BigInt(n));
    assert.equal(hi[0]>>24n, BigInt(row.x[n]));assert.equal(hi[1]>>24n, BigInt(row.y[n]));
    const ci=hi.map(x=>floorDiv(x,cell));
    if(ci.some((x,i)=>x!==floorDiv(lo[i],cell)))undecided++;
    else{
      const q=ci.map(x=>Number((x%g+g)%g)),lift=ci.map(x=>floorDiv(x,g));
      const i=q[0]*row.grid+q[1],key=i+":"+lift.join(",");
      if(!seen.has(key)){seen.add(key);lifts[i]++;}
    }
    if(row.letter[n]!==2)p[row.letter[n]]++;
    matched++;
  }
  assert.deepEqual(lifts,row.lifts);assert.equal(undecided,row.undecided);grids+=lifts.length;
}
assert.equal(matched,24576);assert.equal(grids,12288);

// A deterministic DOM/canvas adapter exercises actual viewer source in its
// offline path. The mock records numeric drawing inputs; it is not a WebGL test.
let src=html.match(/<script type="module">([\s\S]*?)<\/script>/)[1];
for (const url of ["https://cdn.jsdelivr.net/npm/three@0.170.0/+esm","https://cdn.jsdelivr.net/npm/d3@7.9.0/+esm"]){
  const needle='await import("'+url+'")';
  assert(src.includes(needle));
  src=src.replace(needle,'(()=>{throw Error("offline control")})()');
}
const hook="loadThree();loadD3();";
assert(src.includes(hook));
src=src.replace(hook,hook+"globalThis.test={pieces,torus,position,trace,samples,models,get key(){return key},get form(){return form},get time(){return time}};");
class El{
  constructor(id=""){this.id=id;this.attrs={};this.children=[];this.dataset={};this.events={};this.value="";this.checked=false;this.hidden=false;this.disabled=false;this.textContent="";}
  addEventListener(k,f){(this.events[k]??=[]).push(f);}
  trigger(k,extras={}){for(const f of this.events[k]??[])f({target:this,...extras});}
  setAttribute(k,v){this.attrs[k]=String(v);}
  append(...els){this.children.push(...els);}
  replaceChildren(...els){this.children=els;}
}
const ids=Object.fromEntries([...html.matchAll(/id="(psc-[^"]+)"/g)].map(m=>[m[1],new El(m[1])]));
const el=n=>ids["psc-"+n],root=el("leaf-viewer");
root.querySelector=s=>ids[s.slice(1)];
el("named-evidence").textContent=JSON.stringify(data);
el("model").value="tri";el("form").value="torus";el("opacity").value="29";el("time").value="20";el("angle").value="42";
el("stage").clientWidth=560;el("stage").clientHeight=430;
let strokes=0;
const ctx=new Proxy({},{
  get(target,p){
    if(p in target)return target[p];
    return (...args)=>{assert(args.every(x=>typeof x!=="number"||Number.isFinite(x)));if(p==="stroke"||p==="fill")strokes++;};
  }
});
el("preview").getContext=()=>ctx;
const document=new El();document.getElementById=s=>ids[s];document.createElementNS=(_,tag)=>new El(tag);
const window=new El();
const sandbox={document,window,console,devicePixelRatio:1,requestAnimationFrame:()=>1,cancelAnimationFrame:()=>{},ResizeObserver:class{observe(){} disconnect(){}}};
vm.runInNewContext(src,sandbox,{timeout:25000});
const t=sandbox.test;
assert(t);assert.equal(t.key,"tri");assert.equal(t.samples().length,21);assert(strokes>0);
assert(el("engine").textContent.includes("Canvas 3D fallback"));
assert(el("flat-trace").attrs.d.length>0);
for(const k of Object.keys(t.models)){
  el("model").value=k;el("model").trigger("change");
  for(const time of [0,.1,1,20,192]){
    el("time").value=String(time);el("time").trigger("input");
    assert.equal(t.time,time);const d=t.models[k].d;
    for(const dims of [2,d.length])for(const seg of t.pieces(d.slice(0,dims),time)){
      assert(seg[0].every(x=>x>=0&&x<=1));assert(seg[1].every(x=>x>=0&&x<=1));
      const ds=seg[1].map((x,i)=>(x-seg[0][i])/d[i]);
      assert(ds.every(z=>z>=-1e-9&&Math.abs(z-ds[0])<1e-8));
    }
  }
  if(k!=="fib"){
    el("form").value="cube";el("form").trigger("change");assert.equal(t.form,"cube");assert.equal(el("flat-trace").attrs.d,"");
    el("cloud").checked=true;el("cloud").trigger("change");assert.equal(t.samples().length,8192);
    el("cloud").checked=false;el("form").value="torus";el("form").trigger("change");
  }else assert(el("form").disabled);
}
el("model").value="tri";el("model").trigger("change");
el("left").trigger("click");el("reset-view").trigger("click");assert.equal(el("angle").value,42);
el("play").trigger("click");assert.equal(el("play").attrs["aria-pressed"],"true");
el("zero").trigger("click");assert.equal(t.time,0);assert.equal(el("play").attrs["aria-pressed"],"false");

// Check GIF structure (global/local color tables, image data subblocks,
// frame delays, and trailer) without relying on a third-party decoder.
const gif=read("docs/rauzy-torus-hero.gif");
assert.equal(gif.subarray(0,6).toString(),"GIF89a");
assert.equal(gif.readUInt16LE(6),960);assert.equal(gif.readUInt16LE(8),420);
let i=13,frames=0,trailer=false;
if(gif[10]&128)i+=3*(2**((gif[10]&7)+1));
function blocks(){while(true){assert(i<gif.length);const n=gif[i++];if(!n)return;i+=n;assert(i<=gif.length);}}
while(i<gif.length){
  const b=gif[i++];
  if(b===0x3b){trailer=true;break;}
  if(b===0x21){i++;blocks();continue;}
  assert.equal(b,0x2c);assert(i+9<=gif.length);const packed=gif[i+8];i+=9;
  if(packed&128)i+=3*(2**((packed&7)+1));
  assert(i<gif.length);i++;blocks();frames++;
}
assert(trailer);assert.equal(i,gif.length);assert.equal(frames,60);
const readme=read("README.md").toString("utf8");
assert(readme.includes("](docs/rauzy-torus-hero.gif)"));assert(readme.includes("](docs/rauzy-torus-leaf.html)"));
console.log("PSC_RAUZY_VIEWER_OK records="+matched+" grid_cells="+grids+" frames="+frames+" offline_controls=pass");

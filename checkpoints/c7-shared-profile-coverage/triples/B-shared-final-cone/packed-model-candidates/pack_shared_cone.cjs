const fs=require('fs');
const convert=(s)=>{
 const lines=s.split("\n");const cut=lines.findIndex(l=>/^\s*have b\d+\s*:\s*Sat/.test(l));const end=lines.findIndex((l,i)=>i>cut&&l==="  constructor");if(cut<0||end<0)throw Error("no replay");
 const init=[],ix={},words=[],ops=[];
 for(const l of lines.slice(0,cut)){let m=l.match(/^\s*have (v\d+)\s*:\s*Sat\s+(0x[0-9a-f]+)\s*:=/);if(m){ix[m[1]]=init.length;init.push({name:m[1],mask:m[2]});words.push(BigInt(m[2]))}}
 for(const l of lines.slice(cut,end)){let m=l.match(/^\s*have (b\d+)\s*:\s*Sat\s+(0x[0-9a-f]+)\s*:=\s*q7_clause_resolve_shift\s+(\w+)\s+(\w+)\s+(\d+)$/);if(m){let a=ix[m[3]],b=ix[m[4]],k=+m[5];if(a===undefined||b===undefined)throw Error(l);const v=(words[a]^(1n<<BigInt(2*k)))|(words[b]^(1n<<BigInt(2*k+1)));if(v!==BigInt(m[2]))throw Error("mask mismatch");ops.push([a,b,k]);ix[m[1]]=words.length;words.push(v);continue}let q=l.match(/^\s*have (v\d+)\s*:\s*Sat\s+(0x[0-9a-f]+)\s*:=\s*(\w+)$/);if(q){if(ix[q[3]]===undefined||words[ix[q[3]]]!==BigInt(q[2]))throw Error(l);ix[q[1]]=ix[q[3]];continue}throw Error("unknown "+l)}
 const initTree=(xs)=>xs.length===1?`(q7_array_single_sound (f:=f) ${xs[0].name})`:`(q7_array_append_sound ${initTree(xs.slice(0,xs.length>>1))} ${initTree(xs.slice(xs.length>>1))})`;
 const out=lines.slice(0,cut).concat([`  let initial : Array Nat := #[${init.map(x=>x.mask).join(",")}]`,`  have initialGood : ∀ x ∈ initial, Sat x := ${initTree(init)}`,`  let prog : List (Nat × Nat × Nat) := [${ops.map(x=>`(${x.join(",")})`).join(",")}]`,`  let final := prog.foldl (fun acc op => acc.push ((acc.getD op.1 ${init[0].mask} ^^^ (1 <<< (2*op.2.2))) ||| (acc.getD op.2.1 ${init[0].mask} ^^^ (1 <<< (2*op.2.2+1))))) initial`,`  have finalGood : ∀ x ∈ final, Sat x := q7_array_replay_sound ${init[0].name} prog initial initialGood`,`  have v349261 : Sat 0x400000000000000000 := q7_array_getD_sound ${init[0].name} finalGood ${ix.v349261}`,`  have v349258 : Sat 0x40000000000000000000000000000000000000000000000000 := q7_array_getD_sound ${init[0].name} finalGood ${ix.v349258}`],lines.slice(end)).join("\n");
 return {out,ops:ops.length,initial:init.length,indices:[ix.v349261,ix.v349258],size:out.length}
};
const optimize=s=>{
 let up=0,lo=0;
 const lines=s.split("\n"),out=[];
 for(let i=0;i<lines.length;i++){
  let l=lines[i],head=l.match(/^(\s*have v\d+\s*:\s*Sat\s+)(0x[0-9a-f]+)\s*:=\s*by$/);
  if(head&&lines[i+1]?.includes("rcases q7_root_upper")){
   const m=lines[i+1].match(/\(i\s*:=\s*(\d+)\)\s*\(a\s*:=\s*(\d+)\)\s*\(b\s*:=\s*(\d+)\)\s*\(c\s*:=\s*(\d+)\)/);if(!m)throw Error(lines[i+1]);const [a,b,c,d]=m.slice(1).map(Number),mword=[a,b,c,d].reduce((x,k)=>x|(1n<<BigInt(2*k+1)),0n);if(mword!==BigInt(head[2]))throw Error("upper mask");out.push(`${head[1]}${head[2]} := q7_B_upper f ⟨${a-1},by decide⟩ ${b} ${c} ${d} hs0 (by decide) (by decide) (by decide)`);i+=5;up++;continue
  }
  if(head&&lines[i+1]?.includes("rcases q7_root_lower")){
   const m=lines[i+1].match(/\(i\s*:=\s*(\d+)\)\s*\(omitted\s*:=\s*(\d+)\).*?\(rest\s*:=\s*(\[[^\]]+\])\)/);if(!m)throw Error(lines[i+1]);const a=+m[1],omit=+m[2],rest=JSON.parse(m[3]);let word=(1n<<BigInt(2*a+1));for(const k of rest)word|=1n<<BigInt(2*k);const parity=((a-1)%64).toString(2).split("").filter(x=>x==="1").length%2;if(!parity)word|=1n<<BigInt(2*(129+a-1));if(word!==BigInt(head[2]))throw Error("lower mask");out.push(`${head[1]}${head[2]} := q7_B_lower f ⟨${a-1},by decide⟩ ${omit} ${m[3]} hs0 (by decide) (by decide) (by decide) (by decide) (by decide)`);i+=5;lo++;continue
  }
  const prog=l.match(/^  let prog : List \(Nat × Nat × Nat\) := \[(.*)\]$/);
  if(prog){const ops=Array.from(prog[1].matchAll(/\((\d+),(\d+),(\d+)\)/g)).map(m=>m.slice(1).map(Number));if(!ops.length)throw Error("no ops");const w=Math.ceil(Math.log2(1+Math.max(...ops.flatMap(x=>x.slice(0,2))))),pw=Math.ceil(Math.log2(1+Math.max(...ops.map(x=>x[2])))),stride=2*w+pw,im=(1n<<BigInt(w))-1n,pm=(1n<<BigInt(pw))-1n,wm=(1n<<BigInt(stride))-1n,blocks=[];
   for(let start=0;start<ops.length;start+=64){const a=ops.slice(start,start+64);let word=0n;for(let j=0;j<a.length;j++){const [x,y,k]=a[j].map(BigInt);word|=(x|(y<<BigInt(w))|(k<<BigInt(2*w)))<<BigInt(stride*j)}
    for(let j=0;j<a.length;j++){let t=(word>>BigInt(stride*j))&wm;const decoded=[Number(t&im),Number((t>>BigInt(w))&im),Number((t>>BigInt(2*w))&pm)];if(decoded.some((v,k)=>v!==a[j][k]))throw Error("packed decode mismatch")};blocks.push(`(${a.length},0x${word.toString(16)})`)}
   out.push(`  let packed : List (Nat × Nat) := [${blocks.join(",")}]`,`  let prog : List (Nat × Nat × Nat) := packed.flatMap (fun b => (List.range b.1).map (fun j => let u := (b.2 >>> (${stride}*j)) &&& ${wm}; (u &&& ${im}, (u >>> ${w}) &&& ${im}, (u >>> ${2*w}) &&& ${pm})))`);continue
  }
  out.push(l)
 }
 return {out:out.join("\n"),up,lo}
};
const x=optimize(convert(fs.readFileSync(process.argv[2],'utf8')).out);
fs.writeFileSync(process.argv[3],x.out);
console.log(JSON.stringify({upper:x.up,lower:x.lo,bytes:Buffer.byteLength(x.out)}));

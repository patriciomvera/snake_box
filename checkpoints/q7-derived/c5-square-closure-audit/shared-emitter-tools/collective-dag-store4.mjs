// Deterministic collective exact resolution-DAG union and Store4 multi-output encoder.
// No SAT search. Input graphs must be extracted from exact source proofs and share
// the identical physical/link signature. Each root term must still be kernel checked.
// Each output is an exact clause mask. The resulting collective theorem must prove
// validity of every member via Good4 at the final state; membership alone proves nothing.
function mergeExactGraphs(graphs) {
  if (!graphs.length) throw Error("empty graph group");
  const signature=graphs[0].signature,rootBank=[],nodes=[],members=[],byMask=new Map();
  let originalOps=0;
  const lim=((1n<<1024n)-1n)/3n;
  const res=(x,y)=>{let m=(x&(y>>1n))&lim;if(m){let p=m&-m;return(x^p)|(y^(2n*p))}m=((x>>1n)&y)&lim;if(m){let p=m&-m;return(y^p)|(x^(2n*p))}return x|y};
  const mask=id=>BigInt("0x"+(id[0]==="r"?rootBank[+id.slice(1)].mask:nodes[+id.slice(1)].mask));
  function decodeLeaf(s) { let m=s.match(/^\(leaf (\d+)\)$/);if(!m)throw Error("root encoding");let n=BigInt(m[1]),v=0n;for(let i=0;i<40&&n;i++){v|=1n<<(n%8192n);n/=8192n}if(n)throw Error("root digits");return v; }
  for(const g of graphs) {
    if(g.signature!==signature)throw Error("different physical root signature");
    const local=new Map(),roots=new Map(g.roots.map(r=>[r.id,r]));
    if(roots.size!==g.roots.length)throw Error("duplicate root ID");
    function take(id) {
      if(local.has(id)) return local.get(id);
      const r=roots.get(id);if(!r)throw Error("undefined or forward proof reference "+id);
      if(decodeLeaf(r.encodedLeaf).toString(16)!==r.mask||typeof r.term!=="string"||!r.term)throw Error("exact root mismatch");
      let k=byMask.get(r.mask);
      if(k===undefined){k="r"+rootBank.length;rootBank.push({mask:r.mask,encodedLeaf:r.encodedLeaf,term:r.term,source:g.key});byMask.set(r.mask,k)}
      local.set(id,k);return k;
    }
    for(const n of g.nodes) {
      if(local.has(n.id)||roots.has(n.id))throw Error("duplicate resolution ID");
      let a=take(n.a),b=take(n.b);
      if(res(mask(a),mask(b)).toString(16)!==n.mask)throw Error("exact resolution mismatch "+g.key+" "+n.id);
      let k=byMask.get(n.mask);
      if(k===undefined){k="n"+nodes.length;nodes.push({a,b,mask:n.mask});byMask.set(n.mask,k)}
      local.set(n.id,k);originalOps++;
    }
    const final=take(g.final.id);if(mask(final).toString(16)!==g.final.mask)throw Error("exact final mask mismatch "+g.key);
    members.push({key:g.key,final,mask:g.final.mask,oldOps:g.nodes.length});
  }
  const used=new Set(),stack=members.map(m=>m.final);
  while(stack.length){const id=stack.pop();if(used.has(id))continue;used.add(id);if(id[0]==="n"){const n=nodes[+id.slice(1)];stack.push(n.a,n.b)}}
  return {signature,roots:rootBank,nodes,members,used:[...used],originalOps};
}
function encodeCollective(u) {
  const used=new Set(u.used),rootIds=u.roots.map((x,i)=>["r"+i,x]).filter(([id])=>used.has(id)),nodeIds=u.nodes.map((x,i)=>["n"+i,x]).filter(([id])=>used.has(id));
  if(!rootIds.length||rootIds.length>=16384)throw Error("root bank bound");
  const rootById=Object.fromEntries(rootIds.map(([id,r])=>[id,{s:r.encodedLeaf,p:r.term,mask:r.mask}])),rootSlots={},initial=new Map();
  function tree(ids,path=0,depth=0){if(ids.length===1){let [id]=ids[0],r=rootById[id],k=2*path;rootSlots[id]=k;initial.set(k,BigInt("0x"+r.mask));return {s:r.s,p:r.p}}let n=ids.length>>1,l=tree(ids.slice(0,n),path,depth+1),r=tree(ids.slice(n),path+2**depth,depth+1);return {s:"(.fork "+l.s+" "+r.s+")",p:"⟨"+l.p+", "+r.p+"⟩"}}
  let bt=tree(rootIds),first=rootById[rootIds[0][0]],bankTree={s:"(.fork "+bt.s+" "+first.s+")",p:"⟨"+bt.p+", "+first.p+"⟩"};
  // Root slots are even. Mutable replay slots are odd and reused only after last use.
  let last=new Map();nodeIds.forEach(([id,n],i)=>{last.set(n.a,i);last.set(n.b,i)});for(let m of u.members)last.set(m.final,nodeIds.length);
  let live=new Map(Object.entries(rootSlots)),free=[],next=1,maxSlot=Math.max(...Object.values(rootSlots)),maxLive=0,tokens=[],acc=initial.get(0),stores=0,loads=0,omitted=0,limit=((1n<<1024n)-1n)/3n;
  const mask=id=>BigInt("0x"+(id[0]==="r"?u.roots[+id.slice(1)].mask:u.nodes[+id.slice(1)].mask));
  function res(x,y){let m=(x&(y>>1n))&limit;if(m){let b=m&-m;return(x^b)|(y^(2n*b))}m=((x>>1n)&y)&limit;if(m){let b=m&-m;return(y^b)|(x^(2n*b))}return x|y}
  const vals=new Map(initial);
  function use(id,tag){let k=live.get(id);if(k===undefined||vals.get(k)!==mask(id))throw Error("missing slot "+id);tokens.push(4*k+tag);if(tag===1){acc=vals.get(k);loads++}else acc=res(acc,vals.get(k))}
  for(let i=0;i<nodeIds.length;i++){let [id,n]=nodeIds[i],A=mask(n.a),B=mask(n.b),Z=mask(id);
    if(acc===A&&live.has(n.b)&&res(acc,B)===Z)use(n.b,2);else if(acc===B&&live.has(n.a)&&res(acc,A)===Z)use(n.a,2);else{use(n.a,1);use(n.b,2)}
    if(acc!==Z)throw Error("result "+id);
    for(let x of new Set([n.a,n.b]))if(x[0]==="n"&&last.get(x)===i&&live.has(x)){let k=live.get(x);live.delete(x);free.push(k)}
    let usage=last.get(id),nn=nodeIds[i+1]?.[1],onlyNext=usage===i+1&&i+1<nodeIds.length&&((nn.a===id&&nn.b!==id&&res(Z,mask(nn.b))===mask(nodeIds[i+1][0]))||(nn.b===id&&nn.a!==id&&res(Z,mask(nn.a))===mask(nodeIds[i+1][0])));
    if(usage===undefined||onlyNext){omitted++}else{let k=free.length?free.pop():next;if(k===next)next+=2;live.set(id,k);vals.set(k,Z);tokens.push(4*k+3);stores++;maxSlot=Math.max(maxSlot,k);maxLive=Math.max(maxLive,live.size-rootIds.length)}
  }
  let outputs=u.members.map(m=>{let k=live.get(m.final);if(k===undefined||vals.get(k)?.toString(16)!==m.mask)throw Error("output "+m.key);return {...m,slot:k}});
  if(maxSlot>=32768||tokens.some(t=>t>=131072))throw Error("slot bound");
  let len=tokens.length;while(tokens.length%16)tokens.push(0);let words=[];for(let i=0;i<tokens.length;i+=4){let w=0n;for(let j=0;j<4;j++)w|=BigInt(tokens[i+j])<<BigInt(17*j);words.push(w)}
  let groups=[],decoded=[];for(let i=0;i<words.length;){let leaves=Math.min(64,2**Math.floor(Math.log2((words.length-i)/4))),n=leaves*4,z=0n;for(let h=0;h<n;h++)z|=words[i+h]<<BigInt(68*h);groups.push("(ReplayFast.packedGroup "+Math.log2(leaves)+" 0x"+z.toString(16)+")");for(let h=0;h<n;h++){decoded.push(z&((1n<<68n)-1n));z>>=68n}if(z)throw Error("packed group decode");i+=n}
  if(decoded.length!==words.length||decoded.some((w,i)=>w!==words[i]))throw Error("word roundtrip");
  let vf=new Map(initial),va=initial.get(0),nres=0;
  for(let v of decoded)for(let i=0;i<4;i++){let t=Number(v&131071n),tag=t%4,k=Math.floor(t/4);v>>=17n;if(tag===1){if(!vf.has(k))throw Error("load");va=vf.get(k)}else if(tag===2){if(!vf.has(k))throw Error("res");va=res(va,vf.get(k));if(va!==mask(nodeIds[nres++][0]))throw Error("independent replay")}else if(tag===3)vf.set(k,va)}
  if(nres!==nodeIds.length||outputs.some(x=>vf.get(x.slot)?.toString(16)!==x.mask))throw Error("independent final output");
  const join=a=>a.length===0?"(ReplayFast.w4 0 0 0 0)":a.length===1?a[0]:"(ReplayFast.Prog.seq "+join(a.slice(0,a.length>>1))+" "+join(a.slice(a.length>>1))+")";
  return {bankTree,expr:join(groups),outputs,audit:{originalResolutionOps:u.originalOps,uniqueResolutionOps:nres,commonPredecessorsOmitted:u.originalOps-nres,rootClauses:rootIds.length,stores,loads,omittedStores:omitted,maxLive,maxSlot,tokens:len,groups:groups.length,exactAllMasks:true,independentReplay:true}};
}

export { mergeExactGraphs, encodeCollective };

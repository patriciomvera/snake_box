import OddList
import EndPorts
namespace Census
open SnakeCut SnakeForestOrbit SnakePairPacking SnakeCross45Parallel SnakeJointNormal
  Q7.Orbit012347 Batch SnakeOneCrossing SnakeAllCrossings
set_option maxHeartbeats 0
set_option maxRecDepth 32000

theorem evenAdmissible (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (bd : (b+d)%2=0) (pw : (Ports p a b c d e len).Pairwise IndependentPorts)
    (v x y : Nat) (eq : Ports p a b c d e len = [0,v,x,y]) : keep [0,v,x,y] := by
  let i : Fin 52 := ⟨a,by omega⟩
  let j : Fin 52 := ⟨a+1+b+1,by omega⟩
  let k : Fin 52 := ⟨a+1+b+1+c,by omega⟩
  let l : Fin 52 := ⟨a+1+b+1+c+1+d+1,by omega⟩
  have s := sides p a b c d e len sh
  have si : (p i).1 = (p 0).1 := by rw [s,side,if_pos (by simp [i])]
  have sj : (p j).1 = (p 0).1 := by rw [s,side,if_pos (by simp only [j];omega)]
  have sk : (p k).1 = (p 0).1 := by rw [s,side,if_pos (by simp only [k];omega)]
  have sl : (p l).1 = (p 0).1 := by rw [s,side,if_pos (by simp only [l];omega)]
  have par : (odd6 (col p i) != odd6 (col p j)) = (odd6 (col p k) != odd6 (col p l)) := by
    rw [pairParity p ord i j (si.trans sj.symm),pairParity p ord k l (sk.trans sl.symm)]
    simp only [i,j,k,l]; congr 1; apply propext; omega
  have sep : (Ports p a b c d e len).Pairwise (fun u v => apart u v = true) := by
    apply pw.imp_of_mem
    intro u v hu hv h
    have hit (z : Nat) (hz : z ∈ Ports p a b c d e len) : ∃ w : Word 6, z = pack w := by
      simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl|rfl|rfl|rfl <;> exact ⟨_,rfl⟩
    obtain ⟨w,rfl⟩ := hit u hu
    obtain ⟨z,rfl⟩ := hit v hv
    exact apart_of w z h
  rw [eq] at sep
  simp only [List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,
    forall_eq,List.Pairwise.nil,and_true] at sep
  have ee := eq
  change [col p i,col p j,col p k,col p l] = _ at ee
  simp only [List.cons.injEq,and_true] at ee
  rw [ee.1,ee.2.1,ee.2.2.1,ee.2.2.2] at par
  simp only [keep,Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true,decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨sep.1.1,sep.1.2.1⟩,sep.1.2.2⟩,sep.2.1.1⟩,sep.2.1.2⟩,sep.2.2.1⟩,par⟩,?_⟩
  by_cases ev : odd6 v = true ∨ odd6 x = true ∨ odd6 y = true
  · exact Or.inl (by simp only [or_assoc]; exact ev)
  right
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,s⟩
  have bounds : ∀ z ∈ walk (cutsOf a b c d e len hb hc hd) p, z < 64 := by
    intro z hz
    obtain ⟨t,rfl⟩ := (h.mem z).mp hz
    exact pack_lt _
  apply capacity _ _ _ _ (balanceBoth _ bounds h.nd List.length_ofFn h.pairs true)
  · intro z hz
    rw [←eq] at hz
    have dbl := port_double h z hz
    obtain ⟨r,_,_,hr,_⟩ := port_double h z hz
    exact ⟨hr ▸ (show col p r < 64 from pack_lt _),h.degree z dbl⟩
  · simp at ev
    simp [ev.1,ev.2.1,ev.2.2,show odd6 0 = false by decide]

theorem evenCover (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (bd : (b+d)%2=0) (pw : (Ports p a b c d e len).Pairwise IndependentPorts) :
    ∃ f : Word 6 → Word 6, Isometry f ∧ Good (mapped f p) ∧ Shape (mapped f p) a b c d e ∧
      Ports (mapped f p) a b c d e len ∈ retained := by
  let i : Fin 52 := ⟨a,by omega⟩
  let j : Fin 52 := ⟨a+1+b+1,by omega⟩
  let k : Fin 52 := ⟨a+1+b+1+c,by omega⟩
  let l : Fin 52 := ⟨a+1+b+1+c+1+d+1,by omega⟩
  obtain ⟨f,iso,m⟩ := normal (p i).2 (p j).2 (p k).2 (p l).2
  have good : Good (mapped f p) := by
    constructor
    · intro r s rs
      have eq := congrArg Prod.fst rs
      have eq2 := congrArg Prod.snd rs
      exact ord.1 (Prod.ext eq (iso.1 eq2))
    intro r s
    rw [←ord.2]
    simp only [productAdj,mapped,iso.2,iso.1.eq_iff]
  have pp : (Ports (mapped f p) a b c d e len).Pairwise IndependentPorts := by
    have eq : Ports (mapped f p) a b c d e len = (Ports p a b c d e len).map (act f) := by
      simp only [Ports,col,packedVertex,List.map_cons,List.map_nil,act,decode_packed,mapped]
    rw [eq,List.pairwise_map]
    apply pw.imp_of_mem
    intro u v hu hv h
    have hit (z : Nat) (hz : z ∈ Ports p a b c d e len) : ∃ w : Word 6, z = pack w := by
      simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl|rfl|rfl|rfl <;> exact ⟨_,rfl⟩
    obtain ⟨w,rfl⟩ := hit u hu
    obtain ⟨z,rfl⟩ := hit v hv
    simp only [act,decode_packed]
    exact independent f iso w z h
  refine ⟨f,iso,good,sh,?_⟩
  rw [←checked,List.mem_filter]
  refine ⟨m,?_⟩
  change Ports (mapped f p) a b c d e len ∈ _ at m
  obtain ⟨r,_,eq⟩ := List.mem_map.mp m
  rw [←eq]
  exact evenAdmissible _ _ _ _ _ _ len good sh hb hc hd bd pp _ _ _ eq.symm

theorem tripleBound (w : List Nat) (i j k : Nat) (b : Bool)
    (bal : missing w (columns b) = 8) (d : w.countP (adjacent i) ≤ 2)
    (e : w.countP (adjacent j) ≤ 2) (f : w.countP (adjacent k) ≤ 2) :
    (columns b).countP (hits i j k) ≤ 14 := by
  have cover (l : List Nat) :
      l.countP (hits i j k) ≤ missing w l +
      (l.filter w.contains).countP (adjacent i) + (l.filter w.contains).countP (adjacent j) +
      (l.filter w.contains).countP (adjacent k) := by
    unfold missing
    induction l with
    | nil => simp
    | cons z l ih =>
      cases hz : w.contains z <;> cases a : adjacent i z <;> cases c : adjacent j z <;>
        cases t : adjacent k z <;> simp only [List.filter_cons,List.countP_cons,List.length_cons,hits,hz,a,c,t,Bool.not_true,Bool.not_false,ite_true,ite_false,Bool.false_eq_true,Bool.true_or,Bool.false_or] at * <;> omega
  have sub (p : Nat → Bool) : ((columns b).filter w.contains).countP p ≤ w.countP p := by
    have nd : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
    simp only [List.countP_eq_length_filter]
    apply List.Nodup.length_le_of_subset ((nd.sublist List.filter_sublist).sublist List.filter_sublist)
    intro x hx
    obtain ⟨mem,ok⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨List.contains_iff_mem.mp (List.mem_filter.mp mem).2,ok⟩
  have a := cover (columns b)
  have x := sub (adjacent i)
  have y := sub (adjacent j)
  have z := sub (adjacent k)
  omega

theorem oddAdmissible (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (bd : (b+d)%2=1) (pw : (Ports p a b c d e len).Pairwise IndependentPorts)
    (v x y : Nat) (eq : Ports p a b c d e len = [0,v,x,y]) : oddTest [0,v,x,y] ∧ trim [0,v,x,y] := by
  let i : Fin 52 := ⟨a,by omega⟩
  let j : Fin 52 := ⟨a+1+b+1,by omega⟩
  let k : Fin 52 := ⟨a+1+b+1+c,by omega⟩
  let l : Fin 52 := ⟨a+1+b+1+c+1+d+1,by omega⟩
  have s := sides p a b c d e len sh
  have si : (p i).1 = (p 0).1 := by rw [s,side,if_pos (by simp [i])]
  have sj : (p j).1 = (p 0).1 := by rw [s,side,if_pos (by simp only [j];omega)]
  have sk : (p k).1 = (p 0).1 := by rw [s,side,if_pos (by simp only [k];omega)]
  have sl : (p l).1 = (p 0).1 := by rw [s,side,if_pos (by simp only [l];omega)]
  have par : (odd6 (col p i) != odd6 (col p j)) ≠ (odd6 (col p k) != odd6 (col p l)) := by
    rw [pairParity p ord i j (si.trans sj.symm),pairParity p ord k l (sk.trans sl.symm)]
    simp only [i,j,k,l]; simp only [ne_eq,decide_eq_decide]; omega
  have sep : (Ports p a b c d e len).Pairwise (fun u v => apart u v = true) := by
    apply pw.imp_of_mem
    intro u v hu hv h
    have hit (z : Nat) (hz : z ∈ Ports p a b c d e len) : ∃ w : Word 6, z = pack w := by
      simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl|rfl|rfl|rfl <;> exact ⟨_,rfl⟩
    obtain ⟨w,rfl⟩ := hit u hu
    obtain ⟨z,rfl⟩ := hit v hv
    exact apart_of w z h
  rw [eq] at sep
  simp only [List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,
    forall_eq,List.Pairwise.nil,and_true] at sep
  have ee := eq
  change [col p i,col p j,col p k,col p l] = _ at ee
  simp only [List.cons.injEq,and_true] at ee
  rw [ee.1,ee.2.1,ee.2.2.1,ee.2.2.2] at par
  constructor
  · simp only [oddTest,Bool.and_eq_true,bne_iff_ne]
    exact ⟨⟨⟨⟨⟨⟨sep.1.1,sep.1.2.1⟩,sep.1.2.2⟩,sep.2.1.1⟩,sep.2.1.2⟩,sep.2.2.1⟩,par⟩
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,s⟩
  have bounds : ∀ z ∈ walk (cutsOf a b c d e len hb hc hd) p, z < 64 := by
    intro z hz
    obtain ⟨t,rfl⟩ := (h.mem z).mp hz
    exact pack_lt _
  have deg (z : Nat) (hz : z ∈ [0,v,x,y]) := h.degree z (port_double h z (by rw [eq];exact hz))
  have bound (colr : Bool) (i j k : Nat) (hi : i ∈ [0,v,x,y]) (hj : j ∈ [0,v,x,y])
      (hk : k ∈ [0,v,x,y]) := tripleBound _ i j k colr (balanceBoth _ bounds h.nd List.length_ofFn h.pairs colr)
        (deg i hi) (deg j hj) (deg k hk)
  simp only [trim]
  repeat' first | split | (apply decide_eq_true; apply bound <;> simp)
theorem oddCover (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (bd : (b+d)%2=1) (pw : (Ports p a b c d e len).Pairwise IndependentPorts) :
    ∃ f : Word 6 → Word 6, Isometry f ∧ Good (mapped f p) ∧ Shape (mapped f p) a b c d e ∧
      Ports (mapped f p) a b c d e len ∈ oddRows := by
  let i : Fin 52 := ⟨a,by omega⟩
  let j : Fin 52 := ⟨a+1+b+1,by omega⟩
  let k : Fin 52 := ⟨a+1+b+1+c,by omega⟩
  let l : Fin 52 := ⟨a+1+b+1+c+1+d+1,by omega⟩
  obtain ⟨f,iso,m⟩ := normal (p i).2 (p j).2 (p k).2 (p l).2
  have good : Good (mapped f p) := by
    constructor
    · intro r s rs
      have eq := congrArg Prod.fst rs
      have eq2 := congrArg Prod.snd rs
      exact ord.1 (Prod.ext eq (iso.1 eq2))
    intro r s
    rw [←ord.2]
    simp only [productAdj,mapped,iso.2,iso.1.eq_iff]
  have pp : (Ports (mapped f p) a b c d e len).Pairwise IndependentPorts := by
    have eq : Ports (mapped f p) a b c d e len = (Ports p a b c d e len).map (act f) := by
      simp only [Ports,col,packedVertex,List.map_cons,List.map_nil,act,decode_packed,mapped]
    rw [eq,List.pairwise_map]
    apply pw.imp_of_mem
    intro u v hu hv h
    have hit (z : Nat) (hz : z ∈ Ports p a b c d e len) : ∃ w : Word 6, z = pack w := by
      simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl|rfl|rfl|rfl <;> exact ⟨_,rfl⟩
    obtain ⟨w,rfl⟩ := hit u hu
    obtain ⟨z,rfl⟩ := hit v hv
    simp only [act,decode_packed]
    exact independent f iso w z h
  refine ⟨f,iso,good,sh,?_⟩
  rw [←checkedOdd,←checkedRaw,List.mem_filter,List.mem_filter,and_assoc]
  refine ⟨m,?_⟩
  change Ports (mapped f p) a b c d e len ∈ _ at m
  obtain ⟨r,_,eq⟩ := List.mem_map.mp m
  rw [←eq]
  exact oddAdmissible _ _ _ _ _ _ len good sh hb hc hd bd pp _ _ _ eq.symm


#print axioms evenCover
#print axioms oddCover

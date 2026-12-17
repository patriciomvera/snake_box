import Normal
namespace Census
open SnakeCut SnakeForestOrbit SnakePairPacking SnakeCross45Parallel SnakeJointNormal
  Q7.Orbit012347 Batch SnakeOneCrossing
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096
def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t
theorem parity (p : Path) (ord : Good p) : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
  have col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  exact parity

theorem pairParity (p : Path) (ord : Good p) (i j : Fin 52) (eq : (p i).1 = (p j).1) :
    (odd6 (col p i) != odd6 (col p j)) = decide (i.val%2 ≠ j.val%2) := by
  have a := parity p ord i.val i.isLt
  have b := parity p ord j.val j.isLt
  change color p i = _ at a
  change color p j = _ at b
  have t : (color p i != color p j) = decide (i.val%2 ≠ j.val%2) := by
    rw [a,b]
    split <;> split <;> simp <;> omega
  rw [←t]
  unfold color
  rw [eq]
  cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide

def surplus (v x y z : Nat) :=
  (adjacent 0 z).toNat + (adjacent v z).toNat + (adjacent x z).toNat + (adjacent y z).toNat - 1

def extra (v x y : Nat) (l : List Nat) := (l.map (surplus v x y)).sum

theorem incidence (v x y : Nat) (l : List Nat) :
    l.countP (adjacent 0) + l.countP (adjacent v) + l.countP (adjacent x) +
      l.countP (adjacent y) ≤ l.length + extra v x y l := by
  unfold extra
  induction l with
  | nil => simp
  | cons z l ih =>
    simp only [List.countP_cons,List.length_cons,List.map_cons,List.sum_cons,surplus]
    cases adjacent 0 z <;> cases adjacent v z <;> cases adjacent x z <;> cases adjacent y z <;>
      simp only [Bool.toNat_true,Bool.toNat_false,ite_true,Bool.false_eq_true,ite_false] <;> omega

theorem mono (v x y : Nat) (l : List Nat) (f : Nat → Bool) :
    extra v x y (l.filter f) ≤ extra v x y l := by
  unfold extra
  induction l with
  | nil => exact Nat.le_refl _
  | cons z l ih => cases e : f z <;> simp [e] <;> omega

def ns (x : Nat) := (columns true).filter (adjacent x)
theorem nsOK : ∀ x : Fin 64, odd6 x = false →
    (ns x).Nodup ∧ (ns x).length = 6 ∧ ∀ y ∈ ns x, adjacent x y := by decide +kernel

theorem capacity (w : List Nat) (v x y : Nat) (bal : missing w (columns true) = 8)
    (deg : ∀ z ∈ [0,v,x,y], z < 64 ∧ w.countP (adjacent z) ≤ 2)
    (ev : ∀ z ∈ [0,v,x,y], odd6 z = false) : 8 ≤ extra v x y (columns true) := by
  let h := (columns true).filter (fun z => !w.contains z)
  have need (z : Nat) (hz : z ∈ [0,v,x,y]) : 4 ≤ h.countP (adjacent z) := by
    have m := demand w (ns z) z (nsOK ⟨z,(deg z hz).1⟩ (ev z hz)) (deg z hz).2
    unfold missing ns at m
    rw [List.countP_eq_length_filter]
    unfold h
    rw [List.filter_filter] at m ⊢
    simpa only [Bool.and_comm] using m
  have a := need 0 (by simp)
  have b := need v (by simp)
  have c := need x (by simp)
  have d := need y (by simp)
  have e := incidence v x y h
  have f : extra v x y h ≤ extra v x y (columns true) := mono _ _ _ _ _
  change h.length = 8 at bal
  omega

def apart (i j : Nat) := i != j && !adjacent i j
def keep : List Nat → Bool
  | [0,v,x,y] =>
    apart 0 v && apart 0 x && apart 0 y && apart v x && apart v y && apart x y &&
    ((odd6 0 != odd6 v) == (odd6 x != odd6 y)) &&
    (odd6 v || odd6 x || odd6 y || decide (8 ≤ extra v x y (columns true)))
  | _ => false

theorem apart_of (u v : Word 6) (h : IndependentPorts (pack u) (pack v)) :
    apart (pack u) (pack v) := by
  simp only [apart,Bool.and_eq_true,bne_iff_ne,Bool.not_eq_true']
  refine ⟨h.1,?_⟩
  rw [Bool.eq_false_iff,ne_eq,adj_pack,←packAdj,h.2]
  decide

theorem admissible (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (bd : b+d=22 ∨ b+d=24) (pw : (Ports p a b c d e len).Pairwise IndependentPorts)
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

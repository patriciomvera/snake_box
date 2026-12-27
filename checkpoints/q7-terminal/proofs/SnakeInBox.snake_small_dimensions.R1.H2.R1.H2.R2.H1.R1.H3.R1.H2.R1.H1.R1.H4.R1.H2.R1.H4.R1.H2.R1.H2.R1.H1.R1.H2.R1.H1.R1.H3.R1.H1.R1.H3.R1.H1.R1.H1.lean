import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1
import Mathlib
namespace Q7.Orbit001256
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem partition (s w : List Nat) (p : Nat → Bool) :
    (s.filter w.contains).countP p + (s.filter (fun x => !w.contains x)).countP p =
      s.countP p := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    cases e : w.contains x <;> simp only [List.filter_cons, e, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.countP_cons] <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem subsetCount (s w : List Nat) (p : Nat → Bool) (ns : s.Nodup) :
    (s.filter w.contains).countP p ≤ w.countP p := by
  simp only [List.countP_eq_length_filter]
  apply List.Nodup.length_le_of_subset
    ((ns.sublist List.filter_sublist).sublist List.filter_sublist)
  intro x hx
  simp only [List.mem_filter, List.contains_iff_mem] at hx ⊢
  exact ⟨hx.1.2,hx.2⟩


def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 20 z).toNat +
  (adjacent 40 z).toNat + (adjacent 48 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 20) +
      (l.filter w.contains).countP (adjacent 40) +
      (l.filter w.contains).countP (adjacent 48) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,mult] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;> rcases Bool.eq_false_or_eq_true (adjacent 20 z) with b|b <;> rcases Bool.eq_false_or_eq_true (adjacent 40 z) with c|c <;> rcases Bool.eq_false_or_eq_true (adjacent 48 z) with d|d <;>
      simp only [a,b,c,d,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) := ∀ z ∈ columns true, ¬bad w z = true
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,20,40,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) = 16 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0,20,40,48]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 20 (by decide)
  have h2 := bound 40 (by decide)
  have h3 := bound 48 (by decide)
  exact List.countP_eq_zero.mp (show (columns true).countP (bad w) = 0 by omega)
end Q7.Orbit001256
namespace Q7.Orbit001256
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridge (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : Ports p a b c d e len = [0,20,40,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit001256
namespace Cert001256
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert001256
namespace Replay
def Sat (f : Nat → Bool) (m : Nat) := ∃ i, m.testBit i = true ∧ f (i/2) = (i%2 == 0)
def merge (x y k : Nat) := (x ^^^ 2^(2*k)) ||| (y ^^^ 2^(2*k+1))
theorem correct {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) : Sat f (merge x y k) := by
  obtain ⟨i,h,e⟩ := a
  obtain ⟨j,g,d⟩ := b
  by_cases u : 2*k=i
  · by_cases v : 2*k+1=j
    · subst i j
      rw [show 2*k/2=k by omega,show 2*k%2=0 by omega] at e
      rw [show (2*k+1)/2=k by omega,show (2*k+1)%2=1 by omega] at d
      simp_all
    · exact ⟨j,by simp [merge,Nat.testBit_or,Nat.testBit_xor,v,g],d⟩
  · exact ⟨i,by simp [merge,Nat.testBit_or,Nat.testBit_xor,u,h],e⟩
def pivot (x y : Nat) := ((x &&& (y >>> 1)) &&& ((2^7130-1)/3)).log2 / 2
def combine (x y : Nat) := merge x y (pivot x y)
theorem sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) : Sat f (combine x y) :=
  correct a b _
theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i,a,_⟩ := h
  simp at a
end Replay
namespace Replay
inductive Store where
 | tip : Nat → Store
 | fork : Store → Store → Store
def get : Store → Nat → Nat
 | .tip v, _ => v
 | .fork a b, i => if i%2 = 0 then get a (i/2) else get b (i/2)
def put : Nat → Store → Nat → Nat → Store
 | 0,_,_,x => .tip x
 | n+1,.tip v,i,x => if i%2 = 0 then .fork (put n (.tip v) (i/2) x) (.tip v) else .fork (.tip v) (put n (.tip v) (i/2) x)
 | n+1,.fork a b,i,x => if i%2 = 0 then .fork (put n a (i/2) x) b else .fork a (put n b (i/2) x)
def Good (f : Nat → Bool) (s : Store) := ∀ i, Sat f (get s i)
theorem insert {f : Nat → Bool} (n : Nat) {s : Store} (h : Good f s) (i : Nat) {x : Nat} (a : Sat f x) :
    Good f (put n s i x) := by
  induction n generalizing s i with
  | zero => intro; exact a
  | succ n ih =>
    cases s with
    | tip v =>
      have t := ih h (i/2)
      intro k
      simp only [put]
      split <;> rw [get] <;> split <;> first | exact t (k/2) | exact h 0
    | fork l r =>
      have L : Good f l := by
        intro j
        simpa [get] using h (2*j)
      have R : Good f r := by
        intro j
        have e := h (2*j+1)
        simpa [get,show (2*j+1)%2=1 by omega, show (2*j+1)/2=j by omega] using e
      intro k
      simp only [put]
      split <;> rw [get] <;> split <;> first | exact ih L (i/2) (k/2) | exact ih R (i/2) (k/2) | exact L (k/2) | exact R (k/2)
def run : Nat → Store → Nat → Nat → Store
 | 0,s,_,_ => s
 | n+1,s,i,code => run n (put 15 s i (combine (get s (code%32768)) (get s ((code/32768)%32768)))) (i+1) (code/1073741824)
theorem safe {f : Nat → Bool} (n : Nat) {s : Store} (h : Good f s) (i code : Nat) :
    Good f (run n s i code) := by
  induction n generalizing s i code with
  | zero => exact h
  | succ n ih => exact ih (insert 15 h i (sound (h _) (h _))) _ _
end Replay
namespace Replay
def Claims (f : Nat → Bool) : Store → Prop
 | .tip n => Sat f n
 | .fork a b => Claims f a ∧ Claims f b
theorem init {s : Store} {f : Nat → Bool} (h : Claims f s) : Good f s := by
  induction s with
  | tip m => exact fun _ => h
  | fork a b left right =>
    rw [Claims] at h
    intro i
    rw [get]
    split
    · exact left h.1 _
    · exact right h.2 _
theorem finish {s : Store} {f : Nat → Bool} (h : Good f s) {i : Nat} (e : get s i = 0) : False := by
  have v := h i
  rw [e] at v
  exact refute v
end Replay
namespace Replay
def readBits : Nat → Nat → Nat
 | 0,_ => 0
 | n+1,v => if v=0 then 0 else (2^(v%8192)) ||| readBits n (v/8192)
def val (a : Nat) := readBits 7128 (a/32768)
def fits (s : Store) (a : List Nat) := a.all fun n => get s (n%32768) == val n
def carry (s : Store) : List Nat → Store
 | [] => s
 | n::a => put 15 (carry s a) (n%32768) (val n)
theorem splice {f : Nat → Bool} {s : Store} (h : Good f s) {idx code n : Nat} {a : List Nat}
    (ok : fits (run n s idx code) a = true) : Good f (carry s a) := by
  have r := safe n h idx code
  unfold fits at ok
  induction a with
  | nil => exact h
  | cons b t ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨p,q⟩ := ok
    apply insert 15 (ih q)
    rw [←eq_of_beq p]
    exact r _
end Replay
namespace Replay.Compact
def word (i c : Nat) : Nat :=
  if c%4 = 0 then i-1 + 32768*((c/4)%32768)
  else if c%4 = 1 then (c/4)%32768 + 32768*(i-1)
  else (c/4)%1073741824
def tailCode (c : Nat) := if c%4 < 2 then c/131072 else c/4294967296
def unpack : Nat → Nat → Nat → Nat
 | 0,_,_ => 0
 | n+1,i,c => word i c + 1073741824 * unpack n (i+1) (tailCode c)
theorem sound {s : Store} {f : Nat → Bool} (h : Good f s) (n i c : Nat) :
    Good f (run n s i (unpack n i c)) := safe n h i _
def pack (i a b t : Nat) : Nat :=
  if a=i-1 then 4*b+131072*t else if b=i-1 then 1+4*a+131072*t
  else 2+4*(a+32768*b)+4294967296*t
theorem round (i a b t : Nat) (ha : a < 32768) (hb : b < 32768) :
    word i (pack i a b t) = a+32768*b ∧ tailCode (pack i a b t) = t := by
  unfold pack
  split
  · unfold word tailCode
    constructor <;> (repeat' split) <;> omega
  · split <;> unfold word tailCode <;> constructor <;> (repeat' split) <;> omega
end Replay.Compact
namespace Cert001256
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 40 v)
def trieLLLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 9060786307) (leaf 58638879653990817760051331)) (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387))))) (.fork (.fork (.fork (leaf 20341569134595) (leaf 37933755179011)) (.fork (leaf 11545744547843) (leaf 20341837570051))) (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741))))))
def RootsLLLLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLLLL
def trieLLLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 77524764762243) (leaf 81922811273347)) (.fork (leaf 90718904295555) (leaf 108311090339971))) (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339))))) (.fork (.fork (.fork (leaf 108312969388163) (leaf 7231862348606289805445)) (.fork (leaf 1105927) (leaf 8246941245443))) (.fork (.fork (leaf 12644987756547) (leaf 21441080778755)) (.fork (leaf 39033266823171) (.fork (leaf 12645390409731) (leaf 21441483431939))))))
def RootsLLLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLLLR
def trieLLLLLL : Replay.Store := .fork trieLLLLLLL trieLLLLLLR
def RootsLLLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLLL
def trieLLLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 39033669476355) (leaf 21442020302851)) (.fork (leaf 39034206347267) (leaf 39035280089091))) (.fork (.fork (leaf 79187223900077411688054791) (leaf 78624276406403)) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131))))) (.fork (.fork (.fork (leaf 83022725570691) (leaf 91818818592899)) (.fork (leaf 109411004637315) (leaf 91819355463811))) (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 7305658333200028598407) (.fork (leaf 1122313) (leaf 13745036271623))))))
def RootsLLLLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLLRL
def trieLLLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 22541129293831) (leaf 40133315338247)) (.fork (leaf 22541666164743) (leaf 40133852209159))) (.fork (.fork (leaf 40134925950983) (leaf 13745036271621)) (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 22541666164741))))) (.fork (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 22541666230281) (.fork (leaf 40133852274697) (leaf 40134926016521)))) (.fork (.fork (leaf 40134926082057) (leaf 79790579942186610048679940)) (.fork (leaf 79791760533807327459983364) (.fork (leaf 79791760605864921497911300) (leaf 79791760605869319544422404))))))
def RootsLLLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLLRR
def trieLLLLLR : Replay.Store := .fork trieLLLLLRL trieLLLLLRR
def RootsLLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLLR
def trieLLLLL : Replay.Store := .fork trieLLLLLL trieLLLLLR
def RootsLLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLL
def trieLLLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 79791760605869320014209030) (leaf 79791760605869320014209028)) (.fork (leaf 84122371432583) (leaf 92918464454791))) (.fork (.fork (leaf 110510650499207) (leaf 92919001325703)) (.fork (leaf 110511187370119) (.fork (leaf 110512261111943) (leaf 84122371432581))))) (.fork (.fork (.fork (leaf 92918464454789) (leaf 110510650499205)) (.fork (leaf 92919001325701) (leaf 110511187370117))) (.fork (.fork (leaf 110512261111941) (leaf 92919001391241)) (.fork (leaf 110511187435657) (.fork (leaf 7379454317793767399558) (leaf 7379454317793767399556))))))
def RootsLLLLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLRLL
def trieLLLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1155085) (leaf 15944059559941)) (.fork (leaf 24740152582149) (leaf 42332338626565))) (.fork (.fork (leaf 24740957921293) (leaf 42333143965709)) (.fork (leaf 42334217707533) (.fork (leaf 42333143932933) (leaf 42334217674757))))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 80999653353768227677749252)) (.fork (leaf 81000833945388945089052676) (.fork (leaf 81000834017446539126980612) (leaf 81000834017453136398098442)))) (.fork (.fork (leaf 81000834017453136196747268) (leaf 86321394720901)) (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253))))))
def RootsLLLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLRLR
def trieLLLLRL : Replay.Store := .fork trieLLLLRLL trieLLLLRLR
def RootsLLLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLRL
def trieLLLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 112710479126669) (leaf 112711552868493)) (.fork (leaf 95118293049477) (leaf 112710479093893))) (.fork (.fork (leaf 112711552835717) (leaf 112711552966797)) (.fork (leaf 6346382602072256233604) (.fork (leaf 7526974222789667537028) (leaf 7527046280383705464964))))) (.fork (.fork (.fork (leaf 7527046286980976582794) (leaf 7527046286980775231620)) (.fork (leaf 1171471) (leaf 17043571204103))) (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43433863553039))))))
def RootsLLLLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLRRL
def trieLLLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 25840603750407) (leaf 43432789794823)) (.fork (leaf 43433863536647) (leaf 43433863667727))) (.fork (.fork (leaf 81604190059559036492267526) (leaf 81605370651179753903570950)) (.fork (leaf 81605370723237347941498886) (.fork (leaf 81605370723245044522893318) (leaf 87420906365063))))) (.fork (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 96217938927759) (.fork (leaf 113810124972175) (leaf 113811198713999)))) (.fork (.fork (leaf 96217938911367) (leaf 113810124955783)) (.fork (leaf 113811198697607) (.fork (leaf 113811198828687) (leaf 6420178585566483398790))))))
def RootsLLLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLRRR
def trieLLLLRR : Replay.Store := .fork trieLLLLRRL trieLLLLRRR
def RootsLLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLRR
def trieLLLLR : Replay.Store := .fork trieLLLLRL trieLLLLRR
def RootsLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLR
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def RootsLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLL
def trieLLLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7600770206283894702214) (leaf 7600842263877932630150)) (.fork (leaf 7600842271574581174410) (leaf 7600842271574514024582))) (.fork (.fork (leaf 1187857) (leaf 9346855575561)) (.fork (leaf 18143082831885) (.fork (leaf 26939175854093) (leaf 44531361898509))))) (.fork (.fork (.fork (leaf 18143082831881) (leaf 26939175854089)) (.fork (leaf 44531361898505) (leaf 26940249612303))) (.fork (.fork (leaf 44533509398543) (leaf 18143082815497)) (.fork (leaf 26939175837705) (.fork (leaf 44531361882121) (leaf 26940249612301))))))
def RootsLLLRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRLLL
def trieLLLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 26940249612297) (leaf 44533509398537)) (.fork (leaf 82208726765350394861289480) (leaf 82209907356971112272592904))) (.fork (.fork (leaf 82209907429028706310520840) (leaf 82209907429036952849072140)) (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 79724190736521))))) (.fork (.fork (.fork (leaf 88520417992845) (leaf 97316511015053)) (.fork (leaf 114908697059469) (leaf 88520417992841))) (.fork (.fork (leaf 97316511015049) (leaf 114908697059465)) (.fork (leaf 97317584773263) (.fork (leaf 114909770817679) (leaf 114910844559503))))))
def RootsLLLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRLLR
def trieLLLRLL : Replay.Store := .fork trieLLLRLLL trieLLLRLLR
def RootsLLLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRLL
def trieLLLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 88520417976457) (leaf 97316510998665)) (.fork (leaf 114908697043081) (leaf 97317584773261))) (.fork (.fork (leaf 114909770817677) (leaf 114910844559501)) (.fork (leaf 97317584773257) (.fork (leaf 114910844559497) (leaf 114910844690577))))) (.fork (.fork (.fork (leaf 6493974569610265067656) (leaf 7674566190327676371080)) (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850316))) (.fork (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928)) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941))))))
def RootsLLLRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRLRL
def trieLLLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 46731190542357) (leaf 29138736029701)) (.fork (leaf 46730922074117) (leaf 46732801155093))) (.fork (.fork (leaf 29139004465157) (leaf 46731190509573)) (.fork (leaf 46732801187861) (.fork (leaf 46732801122309) (leaf 83417800140907063963435012))))) (.fork (.fork (.fork (leaf 83418980732527781374738436) (leaf 83418980840614172431630340)) (.fork (leaf 83418980840616371454885892) (.fork (leaf 86321931657349) (leaf 99516339658901)))) (.fork (.fork (leaf 117108525703317) (leaf 99516071190661)) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 99516339626117))))))
def RootsLLLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRLRR
def trieLLLRLR : Replay.Store := .fork trieLLLRLRL trieLLLRLRR
def RootsLLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRLR
def trieLLLRL : Replay.Store := .fork trieLLLRLL trieLLLRLR
def RootsLLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRL
def trieLLLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 117108525670533) (leaf 117110136348821)) (.fork (leaf 117110136283269) (leaf 6641530511650192507012))) (.fork (.fork (leaf 7822122132367603810436) (leaf 7822230220957885309074)) (.fork (leaf 7822230218758660702340) (.fork (leaf 7822230220957683957892) (leaf 1237015))))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 30238650343447)) (.fork (leaf 47830836387863) (leaf 30238247673863))) (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 30238650327047) (.fork (leaf 47830836371463) (leaf 47832447049751))))))
def RootsLLLRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRRLL
def trieLLLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 47832446984199) (leaf 84022336846697872777953286)) (.fork (leaf 84023517438318590189256710) (leaf 84023517546404981246148614))) (.fork (.fork (leaf 84023517546408279781031942) (leaf 87421443301511)) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823))))) (.fork (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 100615985488007) (.fork (leaf 118208171532423) (leaf 118209782210711)))) (.fork (.fork (leaf 118209782145159) (leaf 6715326495144419672198)) (.fork (leaf 7895918115861830975622) (.fork (leaf 7896026205551489900690) (leaf 7896026202252887867526))))))
def RootsLLLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRRLR
def trieLLLRRL : Replay.Store := .fork trieLLLRRLL trieLLLRRLR
def RootsLLLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRRL
def trieLLLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7896026205551422750854) (leaf 1253401)) (.fork (leaf 13745439023113) (leaf 31337759301653))) (.fork (.fork (leaf 48929945346069) (leaf 18143619768329)) (.fork (leaf 48930482233367) (.fork (leaf 31337759301641) (leaf 48929945346057))))) (.fork (.fork (.fork (leaf 48932092846103) (leaf 18143619751945)) (.fork (leaf 48930482233365) (leaf 31337759285257))) (.fork (.fork (leaf 48929945329673) (leaf 48932092846101)) (.fork (leaf 31338296188937) (.fork (leaf 48930482233353) (leaf 48932092846089))))))
def RootsLLLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRRRL
def trieLLLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)) (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568))) (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 88520954929301) (.fork (leaf 84122774184073) (leaf 101715094462613))))) (.fork (.fork (.fork (leaf 119307280507029) (leaf 88520954929289)) (.fork (leaf 101715631349911) (.fork (leaf 119307817394327) (leaf 101715094462601)))) (.fork (.fork (leaf 119307280507017) (leaf 119309428007063)) (.fork (leaf 88520954912905) (.fork (leaf 101715631349909) (leaf 119307817394325))))))
def RootsLLLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRRRR
def trieLLLRRR : Replay.Store := .fork trieLLLRRRL trieLLLRRRR
def RootsLLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRRR
def trieLLLRR : Replay.Store := .fork trieLLLRRL trieLLLRRR
def RootsLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRR
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def RootsLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def RootsLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLL
def trieLLRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 101715094446217) (leaf 119307280490633)) (.fork (leaf 119309428007061) (leaf 101715631349897))) (.fork (.fork (leaf 119307817394313) (leaf 119309428072601)) (.fork (leaf 6789122479188201341064) (.fork (leaf 7969714099905612644488) (leaf 7969822190145161576596))))) (.fork (.fork (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584)) (.fork (leaf 7969822190145161560200) (leaf 1269787))) (.fork (.fork (leaf 32437673631771) (leaf 50029859676187)) (.fork (leaf 50031738724379) (.fork (leaf 50031738740763) (leaf 85231410240267290920763402))))))
def RootsLLRLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLLLL
def trieLLRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 85232590831888008332066826) (leaf 85232590957988797898440714)) (.fork (leaf 85232590957989897410068490) (leaf 102815008792731))) (.fork (.fork (leaf 120407194837147) (leaf 120409073885339)) (.fork (leaf 120409073901723) (.fork (leaf 6862900449933387776138) (leaf 8043492070650799079562))))) (.fork (.fork (.fork (leaf 8043618171440365453450) (leaf 8043618172539877081226)) (.fork (leaf 1286173) (leaf 33537319477275))) (.fork (.fork (leaf 15944730714125) (leaf 33537051025429)) (.fork (leaf 51129237069845) (.fork (leaf 33537051025421) (leaf 51129237069837))))))
def RootsLLRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLLLR
def trieLLRLLL : Replay.Store := .fork trieLLRLLLL trieLLRLLLR
def RootsLLRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLLL
def trieLLRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 51131384569883) (leaf 18143888187405)) (.fork (leaf 51129505521685) (leaf 33537319477261))) (.fork (.fork (leaf 51129505521677) (leaf 51131384602653)) (.fork (leaf 33537050976269) (.fork (leaf 51129237020685) (leaf 51131384569877))))) (.fork (.fork (.fork (leaf 51131384569869) (leaf 85835946946058649289785356)) (.fork (leaf 85837127537679366701088780) (leaf 85837127663781805736280084))) (.fork (.fork (leaf 85837127663781805736280076) (leaf 85837127663780156267462668)) (.fork (leaf 85837127663781805736230924) (.fork (leaf 88521223397525) (leaf 88521223397517))))))
def RootsLLRLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLLRL
def trieLLRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 103914654638235) (leaf 121506840682651)) (.fork (leaf 86322065875085) (leaf 103914386186389))) (.fork (.fork (leaf 121506572230805) (leaf 103914386186381)) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 88521223348365))))) (.fork (.fork (.fork (leaf 103914654638229) (leaf 121506840682645)) (.fork (leaf 103914654638221) (.fork (leaf 121506840682637) (leaf 121508719763613)))) (.fork (.fork (leaf 103914386137229) (leaf 121506572181645)) (.fork (leaf 121508719730837) (.fork (leaf 121508719730829) (leaf 6936696433977169445004))))))
def RootsLLRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLLRR
def trieLLRLLR : Replay.Store := .fork trieLLRLLRL trieLLRLLRR
def RootsLLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLLR
def trieLLRLL : Replay.Store := .fork trieLLRLLL trieLLRLLR
def RootsLLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLL
def trieLLRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8117288054694580748428) (leaf 8117414157133615939732)) (.fork (leaf 8117414157133615939724) (leaf 8117414155484147122316))) (.fork (.fork (leaf 8117414157133615890572) (leaf 1302559)) (.fork (leaf 18144022454287) (.fork (leaf 52229017165851) (leaf 18144022421519))))) (.fork (.fork (.fork (leaf 52229017165847) (leaf 34636831121423)) (.fork (leaf 52229017165839) (leaf 52231030448159))) (.fork (.fork (leaf 17044242358287) (leaf 34636696870935)) (.fork (leaf 52228882915351) (.fork (leaf 34636696870927) (leaf 52228882915343))))))
def RootsLLRLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLRLL
def trieLLRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 52231030431771) (leaf 34636696838159)) (.fork (leaf 52228882882575) (leaf 52231030431767))) (.fork (.fork (leaf 52231030431759) (leaf 86440483642843358226989070)) (.fork (leaf 86441664234464075638292494) (.fork (leaf 86441664369572614550798358) (leaf 86441664369572614550798350))))) (.fork (.fork (.fork (leaf 86441664369572614550765582) (leaf 86441664369572064459407374)) (.fork (leaf 88521357615255) (.fork (leaf 88521357615247) (leaf 105014166282395)))) (.fork (.fork (leaf 122606352326811) (leaf 88521357582479)) (.fork (leaf 105014166282391) (.fork (leaf 122606352326807) (leaf 105014166282383))))))
def RootsLLRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLRLR
def trieLLRLRL : Replay.Store := .fork trieLLRLRLL trieLLRLRLR
def RootsLLRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLRL
def trieLLRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 122606352326799) (leaf 122608365609119)) (.fork (leaf 87421577519247) (leaf 105014032031895))) (.fork (.fork (leaf 122606218076311) (leaf 105014032031887)) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 105014031999119))))) (.fork (.fork (.fork (leaf 122606218043535) (leaf 122608365592727)) (.fork (leaf 122608365592719) (leaf 7010483411371519295630))) (.fork (.fork (leaf 8191075032088930599054) (leaf 8191210140627843104918)) (.fork (leaf 8191210140627843104910) (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934))))))
def RootsLLRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLRRL
def trieLLRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1318945) (leaf 18144022470681)) (.fork (leaf 18144022470673) (leaf 35736342749213))) (.fork (.fork (leaf 53328528793629) (leaf 18144022437905)) (.fork (leaf 35736342749209) (.fork (leaf 53328528793625) (leaf 35736342749201))))) (.fork (.fork (.fork (leaf 53328528793617) (leaf 53330676293663)) (.fork (leaf 18143888220177) (.fork (leaf 35736342732825) (leaf 53328528777241)))) (.fork (.fork (leaf 35736342732817) (leaf 53328528777233)) (.fork (leaf 53330676293661) (.fork (leaf 35736342700049) (leaf 53328528744465))))))
def RootsLLRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLRRR
def trieLLRLRR : Replay.Store := .fork trieLLRLRRL trieLLRLRRR
def RootsLLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLRR
def trieLLRLR : Replay.Store := .fork trieLLRLRL trieLLRLRR
def RootsLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLR
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def RootsLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRL
def trieLLRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 87045020344130017658339344) (leaf 87046200935750735069642768))) (.fork (.fork (leaf 87046201075363972919820312) (leaf 87046201075363972919820304)) (.fork (leaf 87046201075363972919787536) (.fork (leaf 87046201075363972785569808) (leaf 88521357631641))))) (.fork (.fork (.fork (leaf 88521357631633) (leaf 106113677910173)) (.fork (leaf 123705863954589) (leaf 88521357598865))) (.fork (.fork (leaf 106113677910169) (leaf 123705863954585)) (.fork (leaf 106113677910161) (.fork (leaf 123705863954577) (leaf 123708011454623))))))
def RootsLLRRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRLLL
def trieLLRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 88521223381137) (leaf 106113677893785)) (.fork (leaf 123705863938201) (leaf 106113677893777))) (.fork (.fork (leaf 123705863938193) (leaf 123708011454621)) (.fork (leaf 106113677861009) (.fork (leaf 123705863905425) (leaf 123708011454617))))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 7084274890716363292816)) (.fork (leaf 8264866511433774596240) (leaf 8265006124671624773784))) (.fork (.fork (leaf 8265006124671624773776) (leaf 8265006124671624741008)) (.fork (leaf 8265006124671490523280) (.fork (leaf 1351717) (leaf 29140078370853))))))
def RootsLLRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRLLR
def trieLLRRLL : Replay.Store := .fork trieLLRRLLL trieLLRRLLR
def RootsLLRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRLL
def trieLLRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29139809902597) (leaf 55528894308389))) (.fork (.fork (leaf 55528088969221) (leaf 29140078338053)) (.fork (leaf 55528894341157) (.fork (leaf 55528357404677) (leaf 55528894275589))))) (.fork (.fork (.fork (leaf 88253503491431971867082756) (leaf 88255274414894044227608610)) (.fork (leaf 88255274378863047984037892) (leaf 88255274414891845003001860))) (.fork (.fork (leaf 88255274414894044026257412) (leaf 99517413531813)) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557))))))
def RootsLLRRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRLRL
def trieLLRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 125906229469349) (leaf 125905424130181)) (.fork (leaf 99517413499013) (leaf 125906229502117))) (.fork (.fork (leaf 125905692565637) (leaf 125906229436549)) (.fork (leaf 6641602578041397330052) (.fork (leaf 8412526040113757855906) (leaf 8412490009117514285188))))) (.fork (.fork (.fork (leaf 8412526037914533249156) (leaf 8412526040113556504708)) (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655)))) (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 30239724199943))))))
def RootsLLRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRLRR
def trieLLRRLR : Replay.Store := .fork trieLLRRLRL trieLLRRLRR
def RootsLLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRLR
def trieLLRRL : Replay.Store := .fork trieLLRRLL trieLLRRLR
def RootsLLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRL
def trieLLRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 56628540203047) (leaf 56628540137479)) (.fork (leaf 88858040197222780681601030) (leaf 88859811120685952419553314))) (.fork (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134)) (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059377319) (leaf 96218610196615))))) (.fork (.fork (.fork (leaf 127005338443943) (leaf 100616656707719)) (.fork (leaf 127005875314855) (leaf 127004935774343))) (.fork (.fork (leaf 100617059360903) (leaf 127005875364007)) (.fork (leaf 127005338427527) (.fork (leaf 127005875298439) (leaf 6715398561535624495238))))))
def RootsLLRRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRRLL
def trieLLRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8486322024707362447522) (leaf 8486285992611741450374)) (.fork (leaf 8486322021408760414342) (leaf 8486322024707295297670))) (.fork (.fork (leaf 1384489) (leaf 26940786663461)) (.fork (leaf 22542605918217) (.fork (leaf 57727112241189) (leaf 31339370061863))))) (.fork (.fork (.fork (leaf 26940786663433) (leaf 57727649128487)) (.fork (leaf 31338833174537) (.fork (leaf 57728185999399) (leaf 57727112241161)))) (.fork (.fork (leaf 31339370061861) (leaf 26940786647049)) (.fork (leaf 57727649128485) (.fork (leaf 31338833158153) (leaf 57728185999397))))))
def RootsLLRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRRLR
def trieLLRRRL : Replay.Store := .fork trieLLRRRLL trieLLRRRLR
def RootsLLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRRL
def trieLLRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 57727112224777) (leaf 31339370061833)) (.fork (leaf 57728186064937) (leaf 57727649128457))) (.fork (.fork (leaf 57728185999369) (leaf 89462576903014139050622984)) (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 89464347826474012186542088))))) (.fork (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 97318121824421) (leaf 101716168335525))) (.fork (.fork (leaf 128104447402149) (leaf 101716705222823)) (.fork (leaf 97318121824393) (.fork (leaf 128104984289447) (leaf 101716168335497))))))
def RootsLLRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRRRL
def trieLLRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 128105521160359) (leaf 128104447402121)) (.fork (leaf 101716705222821) (leaf 97318121808009))) (.fork (.fork (leaf 128104984289445) (leaf 101716168319113)) (.fork (leaf 128104447385737) (.fork (leaf 101716705222793) (leaf 128105521225897))))) (.fork (.fork (.fork (leaf 128104984289417) (leaf 6789194545579406164104)) (.fork (leaf 8560118009301034123428) (.fork (leaf 8560081976655523119240) (leaf 8560118005452542083208)))) (.fork (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016)) (.fork (leaf 42) (.fork (leaf 170) (leaf 3154485291))))))
def RootsLLRRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRRRR
def trieLLRRRR : Replay.Store := .fork trieLLRRRRL trieLLRRRRR
def RootsLLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRRR
def trieLLRRR : Replay.Store := .fork trieLLRRRL trieLLRRRR
def RootsLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRR
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def RootsLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def RootsLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def RootsLL (f : Nat → Bool) : Prop := Replay.Claims f trieLL
def trieLRLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3959791659) (leaf 3959808043)) (.fork (leaf 737844302088335933838316552202) (leaf 11745468587))) (.fork (.fork (leaf 12550774955) (leaf 12550791339)) (.fork (leaf 70729023419972131312910474) (.fork (leaf 1417261) (leaf 26941055131685))))) (.fork (.fork (.fork (leaf 33538393350187) (leaf 26941055131661)) (.fork (leaf 59926672416811) (leaf 33538124898341))) (.fork (.fork (leaf 24741897609229) (leaf 59926403964965)) (.fork (leaf 33538124898317) (.fork (leaf 59927477723179) (leaf 59926403964941))))))
def RootsLRLLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLLLL
def trieLRLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 90673421238059478307602444) (leaf 97318390292645)) (.fork (leaf 103915728511147) (leaf 97318390292621))) (.fork (.fork (leaf 130304007577771) (leaf 103915460059301)) (.fork (leaf 95119232770189) (.fork (leaf 130303739125925) (leaf 103915460059277))))) (.fork (.fork (.fork (leaf 130304812884139) (leaf 130303739125901)) (.fork (leaf 8707709976289488437388) (leaf 1433647))) (.fork (.fork (leaf 26941189349415) (leaf 34637904994347)) (.fork (leaf 26941189349391) (.fork (leaf 61026184060971) (leaf 34637770743847))))))
def RootsLRLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLLLR
def trieLRLLLL : Replay.Store := .fork trieLRLLLLL trieLRLLLLR
def RootsLRLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLLL
def trieLRLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 25841409253391) (leaf 61026049810471)) (.fork (leaf 34637770743823) (leaf 61027123585067))) (.fork (.fork (leaf 61026049810447) (leaf 91277957943850287122137102)) (.fork (leaf 97318524510375) (.fork (leaf 105015240155307) (leaf 97318524510351))))) (.fork (.fork (.fork (leaf 131403519221931) (leaf 105015105904807)) (.fork (leaf 96218744414351) (leaf 131403384971431))) (.fork (.fork (leaf 105015105904783) (leaf 131404458746027)) (.fork (leaf 131403384971407) (.fork (leaf 8781505959783715618958) (leaf 1450033))))))
def RootsLRLLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLLRL
def trieLRLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 35737416622121) (leaf 26941189333009)) (.fork (leaf 62125695688745) (leaf 35737416622097))) (.fork (.fork (leaf 62126769446959) (leaf 62125695688721)) (.fork (leaf 35737416605737) (.fork (leaf 26941055115281) (leaf 62125695672361))))) (.fork (.fork (.fork (leaf 35737416605713) (leaf 62126769446957)) (.fork (leaf 62125695672337) (.fork (leaf 35737416572945) (leaf 62126769446953)))) (.fork (.fork (leaf 62125695639569) (leaf 62126769446929)) (.fork (leaf 91880723694654925561987088) (.fork (leaf 91882494649641645491191848) (leaf 91882494582086001678942224))))))
def RootsLRLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLLRR
def trieLRLLLR : Replay.Store := .fork trieLRLLLRL trieLRLLLRR
def RootsLRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLLR
def trieLRLLL : Replay.Store := .fork trieLRLLLL trieLRLLLR
def RootsLRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLL
def trieLRLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 91882494649641645491191824) (leaf 91882494649641645491159056)) (.fork (leaf 106114751783081) (leaf 97318524493969))) (.fork (.fork (leaf 132503030849705) (leaf 106114751783057)) (.fork (leaf 132504104607919) (.fork (leaf 132503030849681) (leaf 106114751766697))))) (.fork (.fork (.fork (leaf 97318390276241) (leaf 132503030833321)) (.fork (leaf 106114751766673) (leaf 132504104607917))) (.fork (.fork (leaf 132503030833297) (leaf 106114751733905)) (.fork (leaf 132504104607913) (.fork (leaf 132503030800529) (leaf 132504104607889))))))
def RootsLRLLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLRLL
def trieLRLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7084346957107568115856) (leaf 8855301943827497320616)) (.fork (leaf 8855234388183685070992) (leaf 8855301943827497320592))) (.fork (.fork (leaf 8855301943827497287824) (leaf 8855301943827363070096)) (.fork (leaf 1466419) (.fork (leaf 32439284441139) (leaf 92487031301390908245950482))))) (.fork (.fork (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)) (.fork (leaf 102816619602099) (.fork (leaf 8929043885775664726162) (leaf 8929061900174174208146)))) (.fork (.fork (leaf 8929061901273685835922) (leaf 1482805)) (.fork (leaf 33538661834789) (.fork (leaf 33538661834773) (leaf 64325524299827))))))
def RootsLRLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLRLR
def trieLRLLRL : Replay.Store := .fork trieLRLLRLL trieLRLLRLR
def RootsLRLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLRL
def trieLRLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 29140480991253) (leaf 64324987412517)) (.fork (leaf 64324987412501) (leaf 64325524332597))) (.fork (.fork (leaf 31339638464533) (leaf 64325255864357)) (.fork (leaf 64325255864341) (.fork (leaf 33538661720085) (leaf 64325524299813))))) (.fork (.fork (.fork (leaf 64325524299797) (leaf 64324987297813)) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))) (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025196665124454420) (.fork (leaf 93091568025198314593222676) (leaf 103916265447603))))))
def RootsLRLLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLRRL
def trieLRLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 101716973740197) (leaf 101716973740181)) (.fork (leaf 134702591025331) (leaf 103915996995749))) (.fork (.fork (leaf 103915996995733) (leaf 134702859460787)) (.fork (leaf 99517816152213) (.fork (leaf 134702322573477) (leaf 134702322573461))))) (.fork (.fork (.fork (leaf 103916265447589) (leaf 103916265447573)) (.fork (leaf 134702859493557) (.fork (leaf 101716973625493) (leaf 134702591025317)))) (.fork (.fork (leaf 134702591025301) (leaf 103915996881045)) (.fork (leaf 134702859460773) (.fork (leaf 134702859460757) (leaf 134702322458773))))))
def RootsLRLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLRRR
def trieLRLLRR : Replay.Store := .fork trieLRLLRRL trieLRLLRRR
def RootsLRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLRR
def trieLRLLR : Replay.Store := .fork trieLRLLRL trieLRLLRR
def RootsLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLR
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def RootsLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLL
def trieLRLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972)) (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028))) (.fork (.fork (leaf 9002857884217955877012) (leaf 9002857885867424645268)) (.fork (leaf 1499191) (.fork (leaf 34638441930775) (leaf 65425170178103))))) (.fork (.fork (.fork (leaf 31339772698647) (leaf 65424767508503)) (.fork (leaf 34638307680295) (leaf 34638307680279))) (.fork (.fork (leaf 65425170161715) (leaf 30239992635415)) (.fork (leaf 65424633258023) (.fork (leaf 65424633258007) (leaf 34638307581975))))))
def RootsLRLRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRLLL
def trieLRLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 65425170161703) (leaf 65425170161687)) (.fork (leaf 65424633159703) (leaf 93694038668630720082395158))) (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)) (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126))))) (.fork (.fork (.fork (leaf 105015777091763) (leaf 101717107957927)) (.fork (leaf 101717107957911) (leaf 135802102669491))) (.fork (.fork (leaf 105015777091751) (leaf 105015777091735)) (.fork (leaf 135802505339063) (.fork (leaf 101717107859607) (leaf 135802102669479))))))
def RootsLRLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRLLR
def trieLRLRLL : Replay.Store := .fork trieLRLRLLL trieLRLRLLR
def RootsLRLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRLL
def trieLRLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 135802102669463) (leaf 105015642841255)) (.fork (leaf 105015642841239) (leaf 135802505322675))) (.fork (.fork (leaf 100617327796375) (leaf 135801968418983)) (.fork (leaf 135801968418967) (.fork (leaf 105015642742935) (leaf 135802505322663))))) (.fork (.fork (.fork (leaf 135802505322647) (leaf 135801968320663)) (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158))) (.fork (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654)) (.fork (leaf 9076653869361651826838) (.fork (leaf 9076653868811560468630) (leaf 1515577))))))
def RootsLRLRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRLRL
def trieLRLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 35737953558581) (leaf 31339772813353)) (.fork (leaf 31339772813337) (leaf 66524279136309))) (.fork (.fork (leaf 35737953558569) (leaf 35737953558553)) (.fork (leaf 66524816023607) (.fork (leaf 31339772715033) (leaf 66524279136297))))) (.fork (.fork (.fork (leaf 66524279136281) (leaf 35737953542185)) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 31339638497305)))) (.fork (.fork (leaf 66524279119913) (leaf 66524279119897)) (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577))))))
def RootsLRLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRLRR
def trieLRLRLR : Replay.Store := .fork trieLRLRLRL trieLRLRLRR
def RootsLRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRLR
def trieLRLRL : Replay.Store := .fork trieLRLRLL trieLRLRLR
def RootsLRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRL
def trieLRLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66524279021593) (leaf 94298575369917379513745432)) (.fork (leaf 94300641436780481776877608) (leaf 94300641405253634983526424))) (.fork (.fork (leaf 94300641436780481776779288) (leaf 94300641436780481642561560)) (.fork (leaf 106115288719541) (.fork (leaf 101717107974313) (leaf 101717107974297))))) (.fork (.fork (.fork (leaf 136901614297269) (leaf 106115288719529)) (.fork (leaf 106115288719513) (leaf 136902151184567))) (.fork (.fork (leaf 101717107875993) (leaf 136901614297257)) (.fork (leaf 136901614297241) (.fork (leaf 106115288703145) (leaf 106115288703129))))))
def RootsLRLRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRRLL
def trieLRLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 101716973658265)) (.fork (leaf 136901614280873) (leaf 136901614280857))) (.fork (.fork (leaf 106115288604825) (leaf 136902151184553)) (.fork (leaf 136902151184537) (.fork (leaf 136901614182553) (leaf 7084382990303170461848))))) (.fork (.fork (.fork (leaf 9150449853405433594024) (leaf 9150449853405433594008)) (.fork (leaf 9150418326558640242840) (.fork (leaf 9150449853405433495704) (leaf 9150449853405299277976)))) (.fork (.fork (leaf 1531963) (leaf 34638710399019)) (.fork (leaf 33539064487979) (.fork (leaf 33539064422427) (leaf 67624059232299))))))
def RootsLRLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRRLR
def trieLRLRRL : Replay.Store := .fork trieLRLRRLL trieLRLRRLR
def RootsLRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRRL
def trieLRLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 34638576115755) (leaf 34638576050203)) (.fork (leaf 67624193450027) (leaf 32439015923739))) (.fork (.fork (leaf 67623924949035) (leaf 67623924883483)) (.fork (leaf 94905178124558541550665754) (.fork (leaf 105016045559979) (leaf 103916399648939))))) (.fork (.fork (.fork (leaf 103916399583387) (leaf 138001394393259)) (.fork (leaf 105015911276715) (leaf 105015911211163))) (.fork (.fork (leaf 138001528610987) (leaf 102816351084699)) (.fork (leaf 138001260109995) (.fork (leaf 138001260044443) (leaf 9224227824150620029082))))))
def RootsLRLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRRRL
def trieLRLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1548349) (leaf 35738222026805)) (.fork (leaf 35738222026781) (leaf 68723839311931))) (.fork (.fork (leaf 33539064504349) (leaf 68723570860085)) (.fork (leaf 68723570860061) (.fork (leaf 35738221977645) (leaf 35738221977629))))) (.fork (.fork (.fork (leaf 68723839311925) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 33538661785629)))) (.fork (.fork (leaf 68723570810925) (leaf 68723570810909)) (.fork (leaf 68723570745373) (.fork (leaf 95507501207548606221221916) (leaf 95509714830349899919687724))))))
def RootsLRLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRRRR
def trieLRLRRR : Replay.Store := .fork trieLRLRRRL trieLRLRRRR
def RootsLRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRRR
def trieLRLRR : Replay.Store := .fork trieLRLRRL trieLRLRRR
def RootsLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRR
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def RootsLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def RootsLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRL
def trieLRRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 95509714830349899919622172) (leaf 95509714816837451367415836)) (.fork (leaf 106115557187765) (leaf 106115557187741))) (.fork (.fork (leaf 139101174472891) (leaf 103916399665309)) (.fork (leaf 139100906021045) (.fork (leaf 139100906021021) (leaf 106115557138605))))) (.fork (.fork (.fork (leaf 106115557138589) (leaf 139101174472885)) (.fork (leaf 106115557073053) (leaf 139101174472877))) (.fork (.fork (leaf 139101174472861) (leaf 103915996946589)) (.fork (leaf 139100905971885) (.fork (leaf 139100905971869) (leaf 139100905906333))))))
def RootsLRRLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLLLL
def trieLRRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7084401006900703232156) (leaf 9298023808194401697964)) (.fork (leaf 9298023808194401697948) (leaf 9298023808194401632412))) (.fork (.fork (leaf 9298010295745849426076) (leaf 9298023808193998979228)) (.fork (leaf 1564735) (.fork (leaf 35738356244535) (leaf 35738356244511))))) (.fork (.fork (.fork (leaf 69823350956091) (leaf 35738356211759)) (.fork (leaf 35738356211743) (leaf 69823350956087))) (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (.fork (leaf 34638576148511) (leaf 69823216705591))))))
def RootsLRRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLLLR
def trieLRRLLL : Replay.Store := .fork trieLRRLLLL trieLRRLLLR
def RootsLRRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLLL
def trieLRRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 69823216705567) (leaf 34638307647519)) (.fork (leaf 69823216672815) (leaf 69823216672799))) (.fork (.fork (leaf 69823216607263) (leaf 96111964126363120197550110)) (.fork (leaf 96114251527134608856891438) (.fork (leaf 96114251527134608856825886) (leaf 96114251522628260181950494))))) (.fork (.fork (.fork (leaf 106115691405495) (leaf 106115691405471)) (.fork (leaf 140200686117051) (leaf 106115691372719))) (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023))))))
def RootsLRRLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLLRL
def trieLRRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 105015911309471) (leaf 140200551866551)) (.fork (leaf 140200551866527) (leaf 105015642808479))) (.fork (.fork (leaf 140200551833775) (leaf 140200551833759)) (.fork (leaf 140200551768223) (.fork (leaf 7084410014100092207262) (leaf 9371810785588751548590))))) (.fork (.fork (.fork (leaf 9371810785588751548574) (leaf 9371810785588751483038)) (.fork (leaf 9371810785588483047582) (.fork (leaf 9371806279240076607646) (leaf 1581121)))) (.fork (.fork (leaf 35738356260921) (leaf 35738356260913)) (.fork (leaf 35738356260897) (.fork (leaf 70922862583869) (leaf 35738356162593))))))
def RootsLRRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLLRR
def trieLRRLLR : Replay.Store := .fork trieLRRLLRL trieLRRLLRR
def RootsLRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLLR
def trieLRRLL : Replay.Store := .fork trieLRRLLL trieLRRLLR
def RootsLRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLL
def trieLRRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70922862583857) (leaf 70922862567481)) (.fork (leaf 35738221944865) (leaf 70922862567473))) (.fork (.fork (leaf 35737953509409) (leaf 70922862469153)) (.fork (leaf 96716463925156082222497824) (.fork (leaf 96718788228421268288241712) (leaf 96718788228421268288241696))))) (.fork (.fork (.fork (leaf 96718788228421268288176160) (leaf 96718788228421268019740704)) (.fork (leaf 96718788228420168508112928) (leaf 106115691421881))) (.fork (.fork (leaf 106115691421873) (leaf 106115691421857)) (.fork (leaf 141300197744829) (.fork (leaf 106115691389105) (leaf 106115691389089))))))
def RootsLRRLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLRLL
def trieLRRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141300197744825) (leaf 106115691323553)) (.fork (leaf 141300197744817) (leaf 141300197744801))) (.fork (.fork (leaf 106115557171377) (leaf 106115557171361)) (.fork (leaf 141300197728441) (.fork (leaf 106115557105825) (leaf 141300197728433))))) (.fork (.fork (.fork (leaf 141300197728417) (leaf 106115288670369)) (.fork (leaf 141300197695665) (.fork (leaf 141300197695649) (leaf 141300197630113)))) (.fork (.fork (leaf 7121298999747529801888) (leaf 9445602264933595545776)) (.fork (leaf 9445602264933595545760) (.fork (leaf 9445602264933595480224) (leaf 9445602264933327044768))))))
def RootsLRRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLRLR
def trieLRRLRL : Replay.Store := .fork trieLRRLRLL trieLRRLRLR
def RootsLRRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLRL
def trieLRRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9445602263833815416992) (leaf 1613893)) (.fork (leaf 46734412161093) (leaf 55530505183301))) (.fork (.fork (leaf 42336097181701) (leaf 55531042054213)) (.fork (leaf 46734143692805) (.fork (leaf 55530236715013) (leaf 55531042086981))))) (.fork (.fork (.fork (leaf 46734412128261) (leaf 55530505150469)) (.fork (leaf 55531042021381) (leaf 97926681115943860034904130))) (.fork (.fork (leaf 97926090784102505085681668) (leaf 97926681079912863791333380)) (.fork (leaf 97926681115941660810297348) (.fork (leaf 97926681115943859833552900) (leaf 117111747322053))))))
def RootsLRRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLRRL
def trieLRRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 125908377215173) (leaf 117111478853765))) (.fork (.fork (leaf 125907571875973) (leaf 125908377247941)) (.fork (leaf 117111747289221) (.fork (leaf 125907840311429) (leaf 125908377182341))))) (.fork (.fork (.fork (leaf 8412670172896167502018) (leaf 7822338331541218279556)) (.fork (leaf 8412634141899923931268) (.fork (leaf 8412670170696942895236) (leaf 8412670172895966150788)))) (.fork (.fork (leaf 1630279) (leaf 47834058006599)) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687899719))))))
def RootsLRRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLRRR
def trieLRRLRR : Replay.Store := .fork trieLRRLRRL trieLRRLRRR
def RootsLRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLRR
def trieLRRLR : Replay.Store := .fork trieLRRLRL trieLRRLRR
def RootsLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLR
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def RootsLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRL
def trieLRRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 47833655336967) (leaf 56629748359175)) (.fork (leaf 56630687948871) (leaf 47834057990151))) (.fork (.fork (leaf 56630151012359) (leaf 56630687883271)) (.fork (leaf 98531217821735768226848834) (.fork (leaf 98530627489893313900199942) (leaf 98531217785703672605851654))))) (.fork (.fork (.fork (leaf 98531217821732469624815622) (leaf 98531217821735768159698950)) (.fork (leaf 118211393167559) (leaf 127007486189767))) (.fork (.fork (leaf 113812943986823) (leaf 127008023060679)) (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 127008023109831))))))
def RootsLRRRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRLLL
def trieLRRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 118211393151111) (leaf 127007486173319)) (.fork (leaf 127008023044231) (leaf 8486466157489772093634))) (.fork (.fork (leaf 7896134315035445444742) (leaf 8486430125394151096454)) (.fork (leaf 8486466154191170060422) (.fork (leaf 8486466157489704943750) (leaf 1646665))))) (.fork (.fork (.fork (leaf 44535120453701) (leaf 48933166964805)) (.fork (leaf 57729259987013) (leaf 40136939708425))) (.fork (.fork (leaf 48933703852103) (leaf 57729796874311)) (.fork (leaf 44535120453641) (.fork (leaf 57730333745223) (leaf 48933166964745))))))
def RootsLRRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRLLR
def trieLRRRLL : Replay.Store := .fork trieLRRRLLL trieLRRRLLR
def RootsLRRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRLL
def trieLRRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 57729259986953) (leaf 48933703852101)) (.fork (leaf 57729796874309) (leaf 44535120437257))) (.fork (.fork (leaf 57730333745221) (leaf 48933166948361)) (.fork (leaf 57729259970569) (.fork (leaf 57730333810761) (leaf 48933703852041))))) (.fork (.fork (.fork (leaf 57729796874249) (leaf 57730333745161)) (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896))) (.fork (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576)) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 114912455614661))))))
def RootsLRRRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRLRL
def trieLRRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 119310502125765) (leaf 110514274869385)) (.fork (leaf 119311039013063) (leaf 128107132035271))) (.fork (.fork (leaf 114912455614601) (leaf 128107668906183)) (.fork (leaf 119310502125705) (.fork (leaf 119311039013061) (leaf 128107132035269))))) (.fork (.fork (.fork (leaf 114912455598217) (leaf 128107668906181)) (.fork (leaf 119310502109321) (.fork (leaf 128107668971721) (leaf 119311039013001)))) (.fork (.fork (leaf 128107668906121) (leaf 8560262142083443769540)) (.fork (leaf 7969930299079227113608) (.fork (leaf 8560226109437932765320) (leaf 8560262138234951729288))))))
def RootsLRRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRLRR
def trieLRRRLR : Replay.Store := .fork trieLRRRLRL trieLRRRLRR
def RootsLRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRLR
def trieLRRRL : Replay.Store := .fork trieLRRRLL trieLRRRLR
def RootsLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRL
def trieLRRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8560262142083443769480) (leaf 8560262142083443753096)) (.fork (leaf 1663051) (leaf 50033081294923))) (.fork (.fork (leaf 99740291179273090748661770) (leaf 99740291233316286277107722)) (.fork (leaf 99740291233317385788735498) (.fork (leaf 120410416455883) (leaf 8634004080183119200394))))) (.fork (.fork (.fork (leaf 8634058123378647646346) (leaf 8634058124478159274122)) (.fork (leaf 1679437) (leaf 51132458688581))) (.fork (.fork (leaf 59928551710789) (leaf 42336231399437)) (.fork (leaf 59929625469003) (.fork (leaf 51132458688525) (leaf 59928551710733))))))
def RootsLRRRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRRLL
def trieLRRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 51132727140421) (leaf 59928820162629)) (.fork (leaf 59929625501773) (leaf 59928820162573))) (.fork (.fork (leaf 59929625468997) (leaf 51132458639373)) (.fork (leaf 59928551661581) (.fork (leaf 59929625468941) (leaf 100344827939109294114947140))))) (.fork (.fork (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724)) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939107644646129676) (leaf 100344827939109294114897932)))) (.fork (.fork (leaf 114912724082885) (leaf 121510062301387)) (.fork (leaf 130306155323595) (.fork (leaf 114912724082829) (leaf 121509793849541))))))
def RootsLRRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRRLR
def trieLRRRRL : Replay.Store := .fork trieLRRRRLL trieLRRRRLR
def RootsLRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRRL
def trieLRRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 130305886871749) (leaf 112713566560397)) (.fork (leaf 130306960629963) (leaf 121509793849485))) (.fork (.fork (leaf 130305886871693) (leaf 121510062301381)) (.fork (leaf 130306155323589) (.fork (leaf 114912724033677) (leaf 130306960662733))))) (.fork (.fork (.fork (leaf 121510062301325) (leaf 130306155323533)) (.fork (leaf 130306960629957) (leaf 121509793800333))) (.fork (.fork (leaf 130305886822541) (leaf 130306960629901)) (.fork (leaf 8707854109071898132676) (.fork (leaf 8117504253868195217548) (leaf 8707800064226900869260))))))
def RootsLRRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRRRL
def trieLRRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8707854109071898132620) (leaf 8707854107422429315212)) (.fork (leaf 8707854109071898083468) (leaf 1695823))) (.fork (.fork (leaf 44535523106831) (leaf 52232238784527)) (.fork (leaf 61028331806735) (.fork (leaf 52232104534087) (leaf 61028197556295))))) (.fork (.fork (.fork (leaf 43435743043599) (leaf 61029271330891)) (.fork (leaf 52232104534031) (.fork (leaf 61028197556239) (leaf 61029271330887)))) (.fork (.fork (leaf 52232104501263) (leaf 61028197523471)) (.fork (leaf 61029271330831) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726))))))
def RootsLRRRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRRRR
def trieLRRRRR : Replay.Store := .fork trieLRRRRRL trieLRRRRRR
def RootsLRRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRRR
def trieLRRRR : Replay.Store := .fork trieLRRRRL trieLRRRRR
def RootsLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRR
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def RootsLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def RootsLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def RootsLR (f : Nat → Bool) : Prop := Replay.Claims f trieLR
def trieL : Replay.Store := .fork trieLL trieLR
def RootsL (f : Nat → Bool) : Prop := Replay.Claims f trieL
def trieRLLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)) (.fork (leaf 100949364644900102929432590) (leaf 100949364644899552838074382))) (.fork (.fork (leaf 114912858300615) (leaf 122609573945547)) (.fork (leaf 131405666967755) (.fork (leaf 114912858300559) (leaf 122609573945543))))) (.fork (.fork (.fork (leaf 131405666967751) (leaf 114912858267791)) (.fork (leaf 131406606508239) (leaf 122609573945487))) (.fork (.fork (leaf 131405666967695) (leaf 122609439695047)) (.fork (leaf 131405532717255) (.fork (leaf 113813078204559) (leaf 131406606491851))))))
def RootsRLLLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLLLL
def trieRLLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 122609439694991) (leaf 131405532717199)) (.fork (leaf 131406606491847) (leaf 122609439662223))) (.fork (.fork (leaf 131405532684431) (leaf 131406606491791)) (.fork (leaf 8781650092566125297862) (.fork (leaf 8191291231262545068174) (leaf 8781587041621250719886))))) (.fork (.fork (.fork (leaf 8781650092566125297806) (leaf 8781650092566125265038)) (.fork (leaf 8781650092016033906830) (leaf 1712209))) (.fork (.fork (leaf 44535523156041) (leaf 53331750412365)) (.fork (leaf 62127843434573) (.fork (leaf 44535523155985) (leaf 53331750412361))))))
def RootsRLLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLLLR
def trieRLLLLL : Replay.Store := .fork trieRLLLLLL trieRLLLLLR
def RootsRLLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLLL
def trieRLLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 62127843434569) (leaf 44535523123217)) (.fork (leaf 62128917192783) (leaf 53331750412305))) (.fork (.fork (leaf 62127843434513) (leaf 53331750395977)) (.fork (leaf 62127843418185) (.fork (leaf 44535388905489) (leaf 62128917192781))))) (.fork (.fork (.fork (leaf 53331750395921) (leaf 62127843418129)) (.fork (leaf 62128917192777) (leaf 53331750363153))) (.fork (.fork (leaf 62127843385361) (leaf 62128917192721)) (.fork (leaf 101553901350691461298487368) (.fork (leaf 101553310987325458780586000) (leaf 101553901283135817486237712))))))
def RootsRLLLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLLRL
def trieRLLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 101553901350691461298487312) (leaf 101553901350691461298454544)) (.fork (leaf 101553901350691461164236816) (leaf 114912858317001))) (.fork (.fork (leaf 123709085573325) (leaf 132505178595533)) (.fork (leaf 114912858316945) (.fork (leaf 123709085573321) (leaf 132505178595529))))) (.fork (.fork (.fork (leaf 114912858284177) (leaf 132506252353743)) (.fork (leaf 123709085573265) (.fork (leaf 132505178595473) (leaf 123709085556937)))) (.fork (.fork (leaf 132505178579145) (leaf 114912724066449)) (.fork (leaf 132506252353741) (.fork (leaf 123709085556881) (leaf 132505178579089))))))
def RootsRLLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLLRR
def trieRLLLLR : Replay.Store := .fork trieRLLLLRL trieRLLLLRR
def RootsRLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLLR
def trieRLLLL : Replay.Store := .fork trieRLLLLL trieRLLLLR
def RootsRLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLL
def trieRLLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 132506252353737) (leaf 123709085524113)) (.fork (leaf 132505178546321) (leaf 132506252353681))) (.fork (.fork (leaf 8855446076609906966728) (leaf 8265082710607389065360)) (.fork (leaf 8855378520966094717072) (.fork (leaf 8855446076609906966672) (leaf 8855446076609906933904))))) (.fork (.fork (.fork (leaf 8855446076609772716176) (leaf 82)) (.fork (leaf 210) (leaf 5839167571))) (.fork (.fork (leaf 6107603027) (leaf 6107619411)) (.fork (leaf 836881924263577371784019197970) (.fork (leaf 14430150867) (leaf 14698586323))))))
def RootsRLLLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLRLL
def trieRLLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 14698602707) (leaf 73148055830988085085618322)) (.fork (leaf 1744981) (leaf 51133264076883))) (.fork (.fork (leaf 48933972369477) (leaf 64327403610195)) (.fork (leaf 48933972369429) (.fork (leaf 51132995625029) (leaf 64327672045651))))) (.fork (.fork (.fork (leaf 51132995624981) (leaf 64327135158341)) (.fork (leaf 46734814781461) (.fork (leaf 64327135158293) (leaf 102762974726248130400518164)))) (.fork (.fork (leaf 121510599237843) (leaf 119311307530437)) (.fork (leaf 134704738771155) (.fork (leaf 119311307530389) (leaf 121510330785989))))))
def RootsRLLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLRLR
def trieRLLLRL : Replay.Store := .fork trieRLLLRLL trieRLLLRLR
def RootsRLLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLRL
def trieRLLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 134705007206611) (leaf 121510330785941)) (.fork (leaf 134704470319301) (leaf 117112149942421))) (.fork (.fork (leaf 134704470319253) (leaf 9003002018649834291348)) (.fork (leaf 1761367) (.fork (leaf 52232775721043) (leaf 48934106587207))))) (.fork (.fork (.fork (leaf 65426915254355) (leaf 48934106587159)) (.fork (leaf 52232641470535) (leaf 65427317907539))) (.fork (.fork (leaf 52232641470487) (leaf 65426781003847)) (.fork (leaf 47834326425623) (.fork (leaf 65426781003799) (leaf 103367511432038939215052822))))))
def RootsRLLLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLRRL
def trieRLLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 122610110882003) (leaf 119311441748167)) (.fork (leaf 135804250415315) (leaf 119311441748119))) (.fork (.fork (leaf 122609976631495) (leaf 135804653068499)) (.fork (leaf 122609976631447) (.fork (leaf 135804116164807) (leaf 118211661586583))))) (.fork (.fork (.fork (leaf 135804116164759) (leaf 9076798002144061472918)) (.fork (leaf 1777753) (.fork (leaf 53332287348809) (leaf 66526963769431)))) (.fork (.fork (leaf 53332287348761) (leaf 66526426882121)) (.fork (leaf 48934106505241) (.fork (leaf 66526426882073) (leaf 53332287332425))))))
def RootsRLLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLRRR
def trieRLLLRR : Replay.Store := .fork trieRLLLRRL trieRLLLRRR
def RootsRLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLRR
def trieRLLLR : Replay.Store := .fork trieRLLLRL trieRLLLRR
def RootsRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLR
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def RootsRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLL
def trieRLLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66526963769429) (leaf 53332287332377)) (.fork (leaf 66526426865737) (leaf 48933972287513))) (.fork (.fork (leaf 66526426865689) (leaf 66526963769417)) (.fork (leaf 53332287234073) (.fork (leaf 66526963769369) (leaf 66526426767385))))) (.fork (.fork (.fork (leaf 103972048137830297584173128) (leaf 103971162662587912732344344)) (.fork (leaf 103972048137830297584173080) (leaf 103972048106303450790821912))) (.fork (.fork (leaf 123709622509769) (leaf 136904298930391)) (.fork (leaf 123709622509721) (.fork (leaf 136903762043081) (leaf 119311441666201))))))
def RootsRLLRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRLLL
def trieRLLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 123709622493385)) (.fork (leaf 136904298930389) (leaf 123709622493337))) (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136903762026649) (.fork (leaf 136904298930377) (leaf 123709622395033))))) (.fork (.fork (.fork (leaf 136904298930329) (leaf 136903761928345)) (.fork (leaf 9150593986187843240136) (leaf 8265118743802991411352))) (.fork (.fork (leaf 9150593986187843240088) (leaf 9150562459341049888920)) (.fork (leaf 9150593986187843141784) (.fork (leaf 9150593986187708924056) (leaf 1794139))))))
def RootsRLLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRLLR
def trieRLLRLL : Replay.Store := .fork trieRLLRLLL trieRLLRLLR
def RootsRLLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRLL
def trieRLLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 52233044189267) (leaf 51133398278219)) (.fork (leaf 67626206978131) (leaf 51133398278171))) (.fork (.fork (leaf 52232909905995) (leaf 67626341195859)) (.fork (leaf 52232909905947) (.fork (leaf 67626072694859) (leaf 50033349713947))))) (.fork (.fork (.fork (leaf 67626072694811) (leaf 104576584825608357357895706)) (.fork (leaf 122610379350227) (leaf 121510733439179))) (.fork (.fork (leaf 138003542139091) (leaf 121510733439131)) (.fork (leaf 122610245066955) (.fork (leaf 138003676356819) (leaf 122610245066907))))))
def RootsRLLRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRLRL
def trieRLLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 138003407855819) (leaf 120410684874907)) (.fork (leaf 138003407855771) (leaf 9224371956933029609626))) (.fork (.fork (leaf 1810525) (leaf 53332555817037)) (.fork (leaf 68725987057755) (.fork (leaf 53332555816989) (leaf 68725718605901))))) (.fork (.fork (.fork (leaf 51133398229021) (leaf 68725718605853)) (.fork (leaf 53332555767885) (.fork (leaf 68725987057749) (leaf 53332555767837)))) (.fork (.fork (leaf 68725987057741) (leaf 53332555702301)) (.fork (leaf 68725987057693) (.fork (leaf 68725718556749) (leaf 51132995575837))))))
def RootsRLLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRLRR
def trieRLLRLR : Replay.Store := .fork trieRLLRLRL trieRLLRLRR
def RootsRLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRLR
def trieRLLRL : Replay.Store := .fork trieRLLRLL trieRLLRLR
def RootsRLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRL
def trieRLLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68725718556701) (leaf 68725718491165)) (.fork (leaf 105181121531399715726983244) (leaf 105180088500219139439820828))) (.fork (.fork (leaf 105181121531399715726983196) (leaf 105181121517887267174711324)) (.fork (leaf 105181121531399715324264476) (.fork (leaf 123709890977997) (leaf 139103322218715))))) (.fork (.fork (.fork (leaf 123709890977949) (leaf 139103053766861)) (.fork (leaf 121510733389981) (leaf 139103053766813))) (.fork (.fork (leaf 123709890928845) (leaf 139103322218709)) (.fork (leaf 123709890928797) (.fork (leaf 139103322218701) (leaf 123709890863261))))))
def RootsRLLRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRRLL
def trieRLLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139103322218653) (leaf 139103053717709)) (.fork (leaf 121510330736797) (leaf 139103053717661))) (.fork (.fork (leaf 139103053652125) (leaf 9298167940976811344076)) (.fork (leaf 8265136760400524181660) (.fork (leaf 9298167940976811344028) (leaf 9298167940976811278492))))) (.fork (.fork (.fork (leaf 9298154428528259072156) (leaf 9298167940976408625308)) (.fork (leaf 1826911) (.fork (leaf 53332690034767) (leaf 69825498701915)))) (.fork (.fork (leaf 53332690034719) (leaf 53332690001999)) (.fork (leaf 69825498701911) (.fork (leaf 53332690001951) (leaf 69825498701903))))))
def RootsRLLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRRLR
def trieRLLRRL : Replay.Store := .fork trieRLLRRLL trieRLLRRLR
def RootsRLLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRRL
def trieRLLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 53332689936415) (leaf 69825498701855)) (.fork (leaf 69825364451407) (leaf 52232909873183))) (.fork (.fork (leaf 69825364451359) (leaf 69825364418639)) (.fork (leaf 52232641437727) (.fork (leaf 69825364418591) (leaf 69825364353055))))) (.fork (.fork (.fork (leaf 105785658228184424664186958) (leaf 105784551419033653416149022)) (.fork (leaf 105785658228184424664186910) (leaf 105785658223678075989245982))) (.fork (.fork (leaf 123710025195727) (leaf 140202833862875)) (.fork (leaf 123710025195679) (.fork (leaf 123710025162959) (leaf 140202833862871))))))
def RootsRLLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRRRL
def trieRLLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123710025162911) (leaf 140202833862863)) (.fork (leaf 123710025097375) (leaf 140202833862815))) (.fork (.fork (leaf 140202699612367) (leaf 122610245034143)) (.fork (leaf 140202699612319) (.fork (leaf 140202699579599) (leaf 122609976598687))))) (.fork (.fork (.fork (leaf 140202699579551) (leaf 140202699514015)) (.fork (leaf 9371954918371161194702) (.fork (leaf 8265145767599913156766) (leaf 9371954918371161194654)))) (.fork (.fork (leaf 9371954918371161129118) (leaf 9371954918370892693662)) (.fork (leaf 9371950412022486253726) (.fork (leaf 1843297) (leaf 53332690051161))))))
def RootsRLLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRRRR
def trieRLLRRR : Replay.Store := .fork trieRLLRRRL trieRLLRRRR
def RootsRLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRRR
def trieRLLRR : Replay.Store := .fork trieRLLRRL trieRLLRRR
def RootsRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRR
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def RootsRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def RootsRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLL
def trieRLRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 53332690051153) (leaf 70925010329693)) (.fork (leaf 53332690051105) (leaf 70925010329689))) (.fork (.fork (leaf 53332690018337) (leaf 70925010313305)) (.fork (leaf 53332555800609) (.fork (leaf 53332287299617) (leaf 106390194929471084095537232))))) (.fork (.fork (.fork (leaf 106389051217826615441096736) (leaf 106390194929471084095537184)) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192))) (.fork (.fork (leaf 106390194929469984315408416) (leaf 123710025212121)) (.fork (leaf 123710025212113) (.fork (leaf 141302345490653) (leaf 123710025212065))))))
def RootsRLRLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLLLL
def trieRLRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123710025179345) (leaf 141302345490649)) (.fork (leaf 123710025179297) (leaf 141302345490641))) (.fork (.fork (leaf 123710025113761) (leaf 141302345490593)) (.fork (leaf 123709890961617) (.fork (leaf 141302345474265) (leaf 123709890961569))))) (.fork (.fork (.fork (leaf 141302345474257) (leaf 123709890896033)) (.fork (leaf 141302345474209) (leaf 141302345441489))) (.fork (.fork (leaf 123709622460577) (leaf 141302345441441)) (.fork (leaf 141302345375905) (.fork (leaf 9445746397716005191888) (leaf 8302034753247350751392))))))
def RootsRLRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLLLR
def trieRLRLLL : Replay.Store := .fork trieRLRLLLL trieRLRLLLR
def RootsRLRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLLL
def trieRLRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9445746397716005191840) (leaf 9445746397716005126304)) (.fork (leaf 9445746397715736690848) (leaf 9445746396616225063072))) (.fork (.fork (leaf 98) (leaf 226)) (.fork (leaf 6913040483) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779))))) (.fork (.fork (.fork (leaf 73148646198864834995962018) (leaf 1876069)) (.fork (leaf 59930430972003) (leaf 64328477483107))) (.fork (.fork (leaf 57731139264581) (leaf 57731139264549)) (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 59930162520101))))))
def RootsRLRLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLLRL
def trieRLRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 64328209031237) (leaf 64328209031205)) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852))) (.fork (.fork (leaf 130307766132963) (leaf 134705812644067)) (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523))))) (.fork (.fork (.fork (leaf 130307497681093) (leaf 130307497681061)) (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 125909316706469)))) (.fork (.fork (leaf 9003074085041038983332) (leaf 1892455)) (.fork (leaf 61029942616163) (.fork (leaf 65427989127267) (leaf 57731273482311))))))
def RootsRLRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLLRR
def trieRLRLLR : Replay.Store := .fork trieRLRLLRL trieRLRLLRR
def RootsRLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLLR
def trieRLRLL : Replay.Store := .fork trieRLRLLL trieRLRLLR
def RootsRLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLL
def trieRLRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 57731273482279) (leaf 65428391780451)) (.fork (leaf 61029808365639) (leaf 61029808365607))) (.fork (.fork (leaf 65427854876743) (leaf 65427854876711)) (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123))))) (.fork (.fork (.fork (leaf 135805324288227) (leaf 128108608643271)) (.fork (leaf 128108608643239) (leaf 135805726941411))) (.fork (.fork (leaf 131407143526599) (leaf 131407143526567)) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631))))))
def RootsRLRLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLRLL
def trieRLRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9076870068535266164902) (leaf 1908841)) (.fork (leaf 66528037642343) (leaf 62129454243913))) (.fork (.fork (leaf 62129454243881) (leaf 66527500755017)) (.fork (leaf 66527500754985) (.fork (leaf 57731273269289) (leaf 66528037642341))))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 62129454227497)) (.fork (leaf 66527500738633) (.fork (leaf 66527500738601) (leaf 57731139051561)))) (.fork (.fork (leaf 66528037642313) (leaf 66528037642281)) (.fork (leaf 62129453998121) (.fork (leaf 66527500509225) (leaf 108807751488355205487820872))))))
def RootsRLRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLRLR
def trieRLRLRL : Replay.Store := .fork trieRLRLRLL trieRLRLRLR
def RootsRLRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLRL
def trieRLRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 108807751488355205487820840) (leaf 108807456308923179341512744)) (.fork (leaf 108807751456828358694338600) (leaf 108807751488355205487591464))) (.fork (.fork (leaf 108807751488355205353373736) (leaf 136905372803303)) (.fork (leaf 132506789404873) (.fork (leaf 132506789404841) (leaf 136904835915977))))) (.fork (.fork (.fork (leaf 136904835915945) (leaf 128108608430249)) (.fork (leaf 136905372803301) (leaf 132506789388489))) (.fork (.fork (leaf 132506789388457) (leaf 136904835899593)) (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 132506789159081))))))
def RootsRLRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLRRL
def trieRLRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9150666052579047833768) (leaf 9150666052578913616040)) (.fork (leaf 1941613) (leaf 68727060930661))) (.fork (.fork (leaf 62129722662989) (leaf 62129722662957)) (.fork (leaf 68727060930637) (.fork (leaf 68727060930605) (leaf 62129722466349))))) (.fork (.fork (.fork (leaf 68726792429645) (leaf 59930162339885)) (.fork (leaf 68726792233005) (.fork (leaf 110016824881924623630630988) (leaf 110016824881924623630630956)))) (.fork (.fork (leaf 110016382146554406048989228) (leaf 110016824868412175078228012)) (.fork (leaf 139104396091621) (.fork (leaf 132507057823949) (leaf 132507057823917))))))
def RootsRLRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLRRR
def trieRLRLRR : Replay.Store := .fork trieRLRLRRL trieRLRLRRR
def RootsRLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLRR
def trieRLRLR : Replay.Store := .fork trieRLRLRL trieRLRLRR
def RootsRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLR
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def RootsRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRL
def trieRLRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139104396091597) (leaf 139104396091565)) (.fork (leaf 132507057627309) (leaf 139104127590605))) (.fork (.fork (leaf 139104127590573) (leaf 130307497500845)) (.fork (leaf 139104127393965) (.fork (leaf 9298240007368016167116) (leaf 9298240007368016167084))))) (.fork (.fork (.fork (leaf 8855504637150434525356) (leaf 9298240007368015970476)) (.fork (leaf 9298226494919463764140) (leaf 1957999))) (.fork (.fork (leaf 69826572574823) (leaf 62129856897103)) (.fork (leaf 62129856897071) (.fork (leaf 69826572574799) (leaf 69826572574767))))))
def RootsRLRRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRLLL
def trieRLRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 62129856700463) (leaf 69826438291535)) (.fork (leaf 69826438291503) (leaf 61029808201775))) (.fork (.fork (leaf 69826438094895) (leaf 110621361578709332567834670)) (.fork (leaf 110620845065368920025317422) (.fork (leaf 110621361574202983892762670) (leaf 140203907735783))))) (.fork (.fork (.fork (leaf 132507192058063) (leaf 132507192058031)) (.fork (leaf 140203907735759) (leaf 140203907735727))) (.fork (.fork (leaf 132507191861423) (leaf 140203773452495)) (.fork (leaf 140203773452463) (.fork (leaf 131407143362735) (leaf 140203773255855))))))
def RootsRLRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRLLR
def trieRLRRLL : Replay.Store := .fork trieRLRRLLL trieRLRRLLR
def RootsRLRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRLL
def trieRLRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9372026984762366017742) (leaf 9372026984762366017710)) (.fork (leaf 8855513644349823500462) (leaf 9372026984762365821102))) (.fork (.fork (leaf 9372022478413690945710) (leaf 1974385)) (.fork (leaf 62129856946281) (.fork (leaf 62129856946257) (leaf 62129856946225))))) (.fork (.fork (.fork (leaf 70926084202601) (leaf 62129856913489)) (.fork (leaf 62129856913457) (leaf 70926084202545))) (.fork (.fork (leaf 62129722695761) (leaf 62129722695729)) (.fork (leaf 70926084186161) (.fork (leaf 62129722499121) (leaf 70926084153393))))))
def RootsRLRRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRLRL
def trieRLRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 62129454063665) (leaf 70926083956785)) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944))) (.fork (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336)) (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 141303419363565))))) (.fork (.fork (.fork (leaf 132507192107217) (leaf 132507192107185)) (.fork (leaf 141303419363561) (.fork (leaf 132507192074449) (leaf 132507192074417)))) (.fork (.fork (leaf 141303419363537) (leaf 141303419363505)) (.fork (leaf 132507191877809) (.fork (leaf 141303419347177) (leaf 132507057856721))))))
def RootsRLRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRLRR
def trieRLRRLR : Replay.Store := .fork trieRLRRLRL trieRLRRLRR
def RootsRLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRLR
def trieRLRRL : Replay.Store := .fork trieRLRRLL trieRLRRLR
def RootsRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRL
def trieRLRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 132507057856689) (leaf 141303419347153)) (.fork (leaf 141303419347121) (leaf 132507057660081))) (.fork (.fork (leaf 141303419314385) (leaf 141303419314353)) (.fork (leaf 132506789224625) (.fork (leaf 141303419117745) (leaf 9445818464107210014928))))) (.fork (.fork (.fork (leaf 9445818464107210014896) (leaf 8892402629997261095088)) (.fork (leaf 9445818464107209818288) (leaf 9445818464106941382832))) (.fork (.fork (leaf 9445818463007429755056) (leaf 2007157)) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061))))))
def RootsRLRRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRRLL
def trieRLRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66528306045013) (leaf 66528306044981)) (.fork (leaf 66528305913909) (leaf 68727329300533))) (.fork (.fork (leaf 68727329169461) (leaf 64328208916533)) (.fork (leaf 112434676557187077582389332) (.fork (leaf 112434676557187077582389300) (leaf 112434676557187077582258228))))) (.fork (.fork (.fork (leaf 112434528969722038816768052) (leaf 112434676543674628493180980)) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021)))) (.fork (.fork (leaf 136905641205973) (leaf 136905641205941)) (.fork (leaf 136905641074869) (.fork (leaf 139104664461525) (leaf 139104664461493))))))
def RootsRLRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRRLR
def trieRLRRRL : Replay.Store := .fork trieRLRRRLL trieRLRRRLR
def RootsRLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRRL
def trieRLRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139104664330421) (leaf 134705544077493)) (.fork (leaf 9298276040563618513108) (leaf 9298276040563618513076))) (.fork (.fork (leaf 9298276040563618382004) (leaf 9150688575524852891828)) (.fork (leaf 9298262528114529304756) (.fork (leaf 2023543) (leaf 69827109511271))))) (.fork (.fork (.fork (leaf 69827109511255) (leaf 69827109511223)) (.fork (leaf 66528440279127) (leaf 66528440279095))) (.fork (.fork (leaf 66528440148023) (leaf 69826975162455)) (.fork (leaf 69826975162423) (.fork (leaf 69826975031351) (leaf 65427854778423))))))
def RootsRLRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRRRL
def trieRLRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 113039213253971786519593046) (leaf 113039213253971786519593014)) (.fork (leaf 113038991888536552793096246) (leaf 113039213249465437307715638))) (.fork (.fork (leaf 140204444672231) (leaf 140204444672215)) (.fork (leaf 140204444672183) (.fork (leaf 136905775440087) (leaf 136905775440055))))) (.fork (.fork (.fork (leaf 136905775308983) (leaf 140204310323415)) (.fork (leaf 140204310323383) (.fork (leaf 140204310192311) (leaf 135805189939383)))) (.fork (.fork (leaf 9372063017957968363734) (leaf 9372063017957968363702)) (.fork (leaf 9372063017957968232630) (.fork (leaf 9150697582724241866934) (leaf 9372058511608756486326))))))
def RootsRLRRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRRRR
def trieRLRRRR : Replay.Store := .fork trieRLRRRRL trieRLRRRRR
def RootsRLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRRR
def trieRLRRR : Replay.Store := .fork trieRLRRRL trieRLRRRR
def RootsRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRR
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def RootsRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def RootsRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def RootsRL (f : Nat → Bool) : Prop := Replay.Claims f trieRL
def trieRRLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2039929) (leaf 70926621139061)) (.fork (leaf 66528440393833) (leaf 66528440393817))) (.fork (.fork (leaf 66528440393785) (leaf 70926621139049)) (.fork (leaf 70926621139033) (.fork (leaf 66528440295513) (leaf 66528440295481))))) (.fork (.fork (.fork (leaf 66528440164409) (leaf 70926621122665)) (.fork (leaf 70926621122649) (leaf 66528306077785))) (.fork (.fork (leaf 66528306077753) (leaf 66528305946681)) (.fork (leaf 70926621024345) (.fork (leaf 70926621024313) (leaf 70926620893241))))))
def RootsRRLLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLLLL
def trieRRLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66527500640313) (leaf 113643749955258445950943320)) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216))) (.fork (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 141303956300021) (leaf 136905775554777))))) (.fork (.fork (.fork (leaf 136905775554745) (leaf 141303956300009)) (.fork (leaf 141303956299993) (leaf 141303956299961))) (.fork (.fork (leaf 136905775456441) (leaf 136905775325369)) (.fork (leaf 141303956283625) (.fork (leaf 141303956283609) (leaf 141303956283577))))))
def RootsRRLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLLLR
def trieRRLLLL : Replay.Store := .fork trieRRLLLLL trieRRLLLLR
def RootsRRLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLLL
def trieRRLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136905641238745) (leaf 136905641238713)) (.fork (leaf 136905641107641) (leaf 141303956185305))) (.fork (.fork (leaf 141303956185273) (leaf 141303956054201)) (.fork (leaf 136904835801273) (.fork (leaf 9445854497302812360920) (leaf 9445854497302812360888))))) (.fork (.fork (.fork (leaf 9445854497302812229816) (leaf 9187586568371679461560)) (.fork (leaf 9445854497302006923448) (leaf 9445854496202495295672))) (.fork (.fork (leaf 2056315) (leaf 69827377979483)) (.fork (leaf 69827377979451) (.fork (leaf 68727731871803) (leaf 69827243499579))))))
def RootsRRLLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLLRL
def trieRRLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 114248139091603013227069530) (leaf 114248139091603013227069498)) (.fork (leaf 114248065300118170422165562) (leaf 114248139087094465260372026))) (.fork (.fork (leaf 140204713140443) (leaf 140204713140411)) (.fork (leaf 139105067032763) (.fork (leaf 140204578660539) (leaf 9372081034555501134042))))) (.fork (.fork (.fork (leaf 9372081034555501134010) (leaf 9298289549712696230074)) (.fork (leaf 9372076526007534436538) (.fork (leaf 2072701) (leaf 70926889607285)))) (.fork (.fork (leaf 70926889607277) (leaf 70926889607229)) (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732084797))))))
def RootsRRLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLLRR
def trieRRLLLR : Replay.Store := .fork trieRRLLLRL trieRRLLLRR
def RootsRRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLLR
def trieRRLLL : Replay.Store := .fork trieRRLLLL trieRRLLLR
def RootsRRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLL
def trieRRLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 68727732019261)) (.fork (leaf 68727731888189) (leaf 70926889558125))) (.fork (.fork (leaf 70926889558109) (leaf 70926889492573)) (.fork (leaf 70926889492541) (.fork (leaf 68727329366109) (leaf 68727329366077))))) (.fork (.fork (.fork (leaf 68727329235005) (leaf 68726792364093)) (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772))) (.fork (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788)) (.fork (leaf 114852565098911132447113276) (.fork (leaf 114852675792886373586534460) (leaf 141304224768245))))))
def RootsRRLLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLRLL
def trieRRLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141304224768237) (leaf 141304224768221)) (.fork (leaf 141304224768189) (leaf 139105067245805))) (.fork (.fork (leaf 139105067245789) (leaf 139105067245757)) (.fork (leaf 139105067180253) (.fork (leaf 139105067180221) (leaf 139105067049149))))) (.fork (.fork (.fork (leaf 141304224719085) (leaf 141304224719069)) (.fork (leaf 141304224719037) (.fork (leaf 141304224653533) (leaf 141304224653501)))) (.fork (.fork (leaf 141304224522429) (leaf 139104664527069)) (.fork (leaf 139104664527037) (.fork (leaf 139104664395965) (leaf 139104127525053))))))
def RootsRRLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLRLR
def trieRRLLRL : Replay.Store := .fork trieRRLLRLL trieRRLLRLR
def RootsRRLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLRL
def trieRRLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9445872513900345131228) (leaf 9445872513900345131196)) (.fork (leaf 9445872513900345000124) (leaf 9445872513899808129212))) (.fork (.fork (leaf 9335178535360133824700) (leaf 9445872510601273245884)) (.fork (leaf 2089087) (.fork (leaf 70927023792239) (leaf 70927023792223))))) (.fork (.fork (.fork (leaf 70927023792191) (leaf 70927023726687)) (.fork (leaf 70927023726655) (leaf 69827243729007))) (.fork (.fork (leaf 69827243728991) (leaf 69827243728959)) (.fork (leaf 69827243663455) (.fork (leaf 69827243663423) (leaf 69827243532351))))))
def RootsRRLLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLRRL
def trieRRLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 69826975227999) (leaf 69826975227967)) (.fork (leaf 69826975096895) (leaf 69826438225983))) (.fork (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966)) (.fork (leaf 115457138711704186634616894) (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430))))) (.fork (.fork (.fork (leaf 115457101795695841518534718) (leaf 141304358985975)) (.fork (leaf 141304358985967) (.fork (leaf 141304358985951) (leaf 141304358985919)))) (.fork (.fork (leaf 141304358953199) (leaf 141304358953183)) (.fork (leaf 141304358953151) (.fork (leaf 141304358887647) (leaf 141304358887615))))))
def RootsRRLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLRRR
def trieRRLLRR : Replay.Store := .fork trieRRLLRRL trieRRLLRRR
def RootsRRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLRR
def trieRRLLR : Replay.Store := .fork trieRRLLRL trieRRLLRR
def RootsRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLR
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def RootsRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLL
def trieRRLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141304358756543) (leaf 140204578889967)) (.fork (leaf 140204578889951) (leaf 140204578889919))) (.fork (.fork (leaf 140204578824415) (leaf 140204578824383)) (.fork (leaf 140204578693311) (.fork (leaf 140204310388959) (leaf 140204310388927))))) (.fork (.fork (.fork (leaf 140204310257855) (leaf 140203773386943)) (.fork (leaf 9445881521099734106334) (leaf 9445881521099734106302))) (.fork (.fork (leaf 9445881521099733975230) (leaf 9445881521099197104318)) (.fork (leaf 9445881518900173848766) (.fork (leaf 9408965512754617893054) (leaf 2105473))))))
def RootsRRLRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRLLL
def trieRRLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70927023841401) (leaf 70927023841393)) (.fork (leaf 70927023841377) (leaf 70927023841345))) (.fork (.fork (leaf 70927023808625) (leaf 70927023808609)) (.fork (leaf 70927023808577) (.fork (leaf 70927023743073) (leaf 70927023743041))))) (.fork (.fork (.fork (leaf 70927023611969) (leaf 70926889590897)) (.fork (leaf 70926889590881) (leaf 70926889590849))) (.fork (.fork (leaf 70926889525345) (leaf 70926889525313)) (.fork (leaf 70926889394241) (.fork (leaf 70926621089889) (leaf 70926621089857))))))
def RootsRRLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRLLR
def trieRRLRLL : Replay.Store := .fork trieRRLRLLL trieRRLRLLR
def RootsRRLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRLL
def trieRRLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70926620958785) (leaf 70926084087873)) (.fork (leaf 116061638510497148659695712) (leaf 116061638510497148659695680))) (.fork (.fork (leaf 116061638510497148659564608) (leaf 116061638510497148122693696)) (.fork (leaf 116061638510494949099438144) (.fork (leaf 116061638501487749844697152) (leaf 141304359002361))))) (.fork (.fork (.fork (leaf 141304359002353) (leaf 141304359002337)) (.fork (leaf 141304359002305) (leaf 141304358969585))) (.fork (.fork (leaf 141304358969569) (leaf 141304358969537)) (.fork (leaf 141304358904033) (.fork (leaf 141304358904001) (leaf 141304358772929))))))
def RootsRRLRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRLRL
def trieRRLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141304224751857) (leaf 141304224751841)) (.fork (leaf 141304224751809) (leaf 141304224686305))) (.fork (.fork (leaf 141304224686273) (leaf 141304224555201)) (.fork (leaf 141303956250849) (.fork (leaf 141303956250817) (leaf 141303956119745))))) (.fork (.fork (.fork (leaf 141303419248833) (leaf 9482770506747171700960)) (.fork (leaf 9482770506747171700928) (.fork (leaf 9482770506747171569856) (leaf 9482770506746634698944)))) (.fork (.fork (leaf 9482770504547611443392) (leaf 9482761497348356702400)) (.fork (leaf 3162371) (.fork (leaf 3187075) (leaf 3195139))))))
def RootsRRLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRLRR
def trieRRLRLR : Replay.Store := .fork trieRRLRLRL trieRRLRLRR
def RootsRRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRLR
def trieRRLRL : Replay.Store := .fork trieRRLRLL trieRRLRLR
def RootsRRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRL
def trieRRLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3219847) (leaf 3227907)) (.fork (leaf 3252619) (leaf 3260675))) (.fork (.fork (leaf 3285391) (leaf 3293443)) (.fork (leaf 3318163) (.fork (leaf 3326211) (leaf 3350935))))) (.fork (.fork (.fork (leaf 3391749) (leaf 3416479)) (.fork (leaf 3424517) (leaf 3449251))) (.fork (.fork (leaf 3457285) (leaf 3482023)) (.fork (leaf 3490053) (.fork (leaf 3514795) (leaf 3522821))))))
def RootsRRLRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRRLL
def trieRRLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3547567) (leaf 3358983)) (.fork (leaf 3383707) (leaf 3408135))) (.fork (.fork (leaf 3424519) (leaf 3457287)) (.fork (leaf 3490055) (.fork (leaf 3522823) (leaf 3178761))))) (.fork (.fork (.fork (leaf 3211529) (leaf 3227913)) (.fork (leaf 3260681) (.fork (leaf 3326217) (leaf 3178765)))) (.fork (.fork (leaf 3244301) (leaf 3260685)) (.fork (leaf 3293453) (.fork (leaf 3326221) (leaf 3162383))))))
def RootsRRLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRRLR
def trieRRLRRL : Replay.Store := .fork trieRRLRRLL trieRRLRRLR
def RootsRRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRRL
def trieRRLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3211535) (leaf 3244303)) (.fork (leaf 3260687) (leaf 3293455))) (.fork (.fork (leaf 3326223) (leaf 3375377)) (.fork (leaf 3408145) (.fork (leaf 3440913) (leaf 3457297))))) (.fork (.fork (.fork (leaf 3490065) (leaf 3522833)) (.fork (leaf 3178773) (leaf 3195157))) (.fork (.fork (leaf 3227925) (leaf 3277077)) (.fork (leaf 3293461) (.fork (leaf 3326229) (leaf 3162391))))))
def RootsRRLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRRRL
def trieRRLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3211543) (leaf 3227927)) (.fork (leaf 3277079) (leaf 3293463))) (.fork (.fork (leaf 3326231) (leaf 3375385)) (.fork (leaf 3408153) (.fork (leaf 3424537) (leaf 3473689))))) (.fork (.fork (.fork (leaf 3490073) (leaf 3522841)) (.fork (leaf 3162395) (.fork (leaf 3195163) (leaf 3244315)))) (.fork (.fork (leaf 3277083) (leaf 3293467)) (.fork (leaf 3326235) (.fork (leaf 3375389) (leaf 3391773))))))
def RootsRRLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRRRR
def trieRRLRRR : Replay.Store := .fork trieRRLRRRL trieRRLRRRR
def RootsRRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRRR
def trieRRLRR : Replay.Store := .fork trieRRLRRL trieRRLRRR
def RootsRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRR
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def RootsRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def RootsRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRL
def trieRRRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3440925) (leaf 3473693)) (.fork (leaf 3490077) (leaf 3522845))) (.fork (.fork (leaf 3359007) (leaf 3408159)) (.fork (leaf 3440927) (.fork (leaf 3473695) (leaf 3490079))))) (.fork (.fork (.fork (leaf 3522847) (leaf 3178785)) (.fork (leaf 3244321) (leaf 3277089))) (.fork (.fork (leaf 3293473) (leaf 3326241)) (.fork (leaf 3178789) (.fork (leaf 3227941) (leaf 3260709))))))
def RootsRRRLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLLLL
def trieRRRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3309861) (leaf 3326245)) (.fork (leaf 3162407) (leaf 3211559))) (.fork (.fork (leaf 3227943) (leaf 3260711)) (.fork (leaf 3309863) (.fork (leaf 3326247) (leaf 3375401))))) (.fork (.fork (.fork (leaf 3408169) (leaf 3424553)) (.fork (leaf 3457321) (leaf 3506473))) (.fork (.fork (leaf 3522857) (leaf 3162411)) (.fork (leaf 3195179) (.fork (leaf 3244331) (leaf 3260715))))))
def RootsRRRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLLLR
def trieRRRLLL : Replay.Store := .fork trieRRRLLLL trieRRRLLLR
def RootsRRRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLLL
def trieRRRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3309867) (leaf 3326251)) (.fork (leaf 3391789) (leaf 3440941))) (.fork (.fork (leaf 3457325) (leaf 3506477)) (.fork (leaf 3522861) (.fork (leaf 3359023) (leaf 3440943))))) (.fork (.fork (.fork (leaf 3457327) (leaf 3506479)) (.fork (leaf 3522863) (leaf 3178801))) (.fork (.fork (leaf 3244337) (leaf 3309873)) (.fork (leaf 3326257) (.fork (leaf 3162419) (leaf 3195187))))))
def RootsRRRLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLLRL
def trieRRRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3227955) (leaf 3277107)) (.fork (leaf 3309875) (leaf 3326259))) (.fork (.fork (leaf 3375413) (leaf 3391797)) (.fork (leaf 3424565) (.fork (leaf 3473717) (leaf 3506485))))) (.fork (.fork (.fork (leaf 3522869) (leaf 3359031)) (.fork (leaf 3408183) (.fork (leaf 3424567) (leaf 3473719)))) (.fork (.fork (leaf 3506487) (leaf 3522871)) (.fork (leaf 3178809) (.fork (leaf 3227961) (leaf 3277113))))))
def RootsRRRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLLRR
def trieRRRLLR : Replay.Store := .fork trieRRRLLRL trieRRRLLRR
def RootsRRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLLR
def trieRRRLL : Replay.Store := .fork trieRRRLLL trieRRRLLR
def RootsRRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLL
def trieRRRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3309881) (leaf 3326265)) (.fork (leaf 3359035) (leaf 3391803))) (.fork (.fork (leaf 3440955) (leaf 3473723)) (.fork (leaf 3506491) (.fork (leaf 3522875) (leaf 3178813))))) (.fork (.fork (.fork (leaf 3277117) (leaf 3309885)) (.fork (leaf 3326269) (leaf 3211583))) (.fork (.fork (leaf 3277119) (leaf 3309887)) (.fork (leaf 3326271) (.fork (leaf 3350935) (leaf 3375425))))))
def RootsRRRLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLRLL
def trieRRRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3408193) (leaf 3440961)) (.fork (leaf 3473729) (leaf 3506497))) (.fork (.fork (leaf 3522881) (leaf 3547567)) (.fork (leaf 3178821) (.fork (leaf 3227973) (leaf 3260741))))) (.fork (.fork (.fork (leaf 3293509) (leaf 3342661)) (.fork (leaf 3211591) (.fork (leaf 3227975) (leaf 3260743)))) (.fork (.fork (leaf 3293511) (leaf 3342663)) (.fork (leaf 3375433) (.fork (leaf 3408201) (leaf 3424585))))))
def RootsRRRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLRLR
def trieRRRLRL : Replay.Store := .fork trieRRRLRLL trieRRRLRLR
def RootsRRRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLRL
def trieRRRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3457353) (leaf 3490121)) (.fork (leaf 3539273) (leaf 3162443))) (.fork (.fork (leaf 3195211) (leaf 3244363)) (.fork (leaf 3260747) (.fork (leaf 3293515) (leaf 3342667))))) (.fork (.fork (.fork (leaf 3375437) (leaf 3391821)) (.fork (leaf 3440973) (leaf 3457357))) (.fork (.fork (leaf 3490125) (leaf 3539277)) (.fork (leaf 3359055) (.fork (leaf 3408207) (leaf 3440975))))))
def RootsRRRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLRRL
def trieRRRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3457359) (leaf 3490127)) (.fork (leaf 3539279) (leaf 3178833))) (.fork (.fork (leaf 3342673) (leaf 3162451)) (.fork (leaf 3195219) (.fork (leaf 3227987) (leaf 3277139))))) (.fork (.fork (.fork (leaf 3293523) (leaf 3342675)) (.fork (leaf 3391829) (.fork (leaf 3424597) (leaf 3473749)))) (.fork (.fork (leaf 3490133) (leaf 3539285)) (.fork (leaf 3359063) (.fork (leaf 3408215) (leaf 3424599))))))
def RootsRRRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLRRR
def trieRRRLRR : Replay.Store := .fork trieRRRLRRL trieRRRLRRR
def RootsRRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLRR
def trieRRRLR : Replay.Store := .fork trieRRRLRL trieRRRLRR
def RootsRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLR
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def RootsRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRL
def trieRRRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3473751) (leaf 3490135)) (.fork (leaf 3539287) (leaf 3178841))) (.fork (.fork (leaf 3277145) (leaf 3293529)) (.fork (leaf 3342681) (.fork (leaf 3359067) (leaf 3391835))))) (.fork (.fork (.fork (leaf 3440987) (leaf 3473755)) (.fork (leaf 3490139) (leaf 3539291))) (.fork (.fork (leaf 3178845) (leaf 3244381)) (.fork (leaf 3277149) (.fork (leaf 3293533) (leaf 3342685))))))
def RootsRRRRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRLLL
def trieRRRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3211615) (leaf 3244383)) (.fork (leaf 3277151) (leaf 3293535))) (.fork (.fork (leaf 3318163) (leaf 3342687)) (.fork (leaf 3375457) (.fork (leaf 3408225) (leaf 3440993))))) (.fork (.fork (.fork (leaf 3473761) (leaf 3490145)) (.fork (leaf 3514795) (.fork (leaf 3539297) (leaf 3162467)))) (.fork (.fork (leaf 3195235) (leaf 3228003)) (.fork (leaf 3260771) (.fork (leaf 3309923) (leaf 3342691))))))
def RootsRRRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRLLR
def trieRRRRLL : Replay.Store := .fork trieRRRRLLL trieRRRRLLR
def RootsRRRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRLL
def trieRRRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3375461) (leaf 3391845)) (.fork (leaf 3424613) (leaf 3457381))) (.fork (.fork (leaf 3506533) (leaf 3539301)) (.fork (leaf 3359079) (.fork (leaf 3408231) (leaf 3424615))))) (.fork (.fork (.fork (leaf 3457383) (leaf 3506535)) (.fork (leaf 3539303) (leaf 3178857))) (.fork (.fork (leaf 3309929) (leaf 3342697)) (.fork (leaf 3178861) (.fork (leaf 3195245) (leaf 3244397))))))
def RootsRRRRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRLRL
def trieRRRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3260781) (leaf 3309933)) (.fork (leaf 3342701) (leaf 3211631))) (.fork (.fork (leaf 3244399) (leaf 3260783)) (.fork (leaf 3285391) (.fork (leaf 3309935) (leaf 3342703))))) (.fork (.fork (.fork (leaf 3375473) (leaf 3408241)) (.fork (leaf 3441009) (.fork (leaf 3457393) (leaf 3482023)))) (.fork (.fork (leaf 3506545) (leaf 3539313)) (.fork (leaf 3178869) (.fork (leaf 3228021) (leaf 3277173))))))
def RootsRRRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRLRR
def trieRRRRLR : Replay.Store := .fork trieRRRRLRL trieRRRRLRR
def RootsRRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRLR
def trieRRRRL : Replay.Store := .fork trieRRRRLL trieRRRRLR
def RootsRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRL
def trieRRRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3309941) (leaf 3342709)) (.fork (leaf 3211639) (leaf 3228023))) (.fork (.fork (leaf 3252619) (leaf 3277175)) (.fork (leaf 3309943) (.fork (leaf 3342711) (leaf 3375481))))) (.fork (.fork (.fork (leaf 3408249) (leaf 3424633)) (.fork (leaf 3449251) (leaf 3473785))) (.fork (.fork (leaf 3506553) (leaf 3539321)) (.fork (leaf 3162491) (.fork (leaf 3187075) (leaf 3195259))))))
def RootsRRRRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRRLL
def trieRRRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3219847) (leaf 3244411)) (.fork (leaf 3277179) (leaf 3309947))) (.fork (.fork (leaf 3342715) (leaf 3375485)) (.fork (leaf 3391869) (.fork (leaf 3416479) (leaf 3441021))))) (.fork (.fork (.fork (leaf 3473789) (leaf 3506557)) (.fork (leaf 3539325) (.fork (leaf 3359103) (leaf 3383707)))) (.fork (.fork (leaf 3408255) (leaf 3441023)) (.fork (leaf 3473791) (.fork (leaf 3506559) (leaf 3539327))))))
def RootsRRRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRRLR
def trieRRRRRL : Replay.Store := .fork trieRRRRRLL trieRRRRRLR
def RootsRRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRRL
def trieRRRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3178881) (leaf 3211649)) (.fork (leaf 3244417) (leaf 3277185))) (.fork (.fork (leaf 3309953) (leaf 3342721)) (.fork (leaf 11) (.fork (leaf 139) (leaf 1179664))))) (.fork (.fork (.fork (leaf 19) (leaf 147)) (.fork (leaf 1245208) (leaf 1277980))) (.fork (.fork (leaf 1294366) (leaf 35)) (.fork (leaf 163) (.fork (leaf 1376296) (leaf 1474612))))))
def RootsRRRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRRRL
def trieRRRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1490998) (leaf 1572928)) (.fork (leaf 67) (leaf 195))) (.fork (.fork (leaf 1638472) (leaf 1671244)) (.fork (leaf 1687630) (.fork (leaf 1835104) (leaf 107))))) (.fork (.fork (.fork (leaf 235) (leaf 1966192)) (.fork (leaf 115) (.fork (leaf 243) (leaf 2031736)))) (.fork (.fork (leaf 2064508) (leaf 2080894)) (.fork (leaf 631424684781510927709598064791) (.fork (leaf 132505178349713) (leaf 136903761797273))))))
def RootsRRRRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRRRR
def trieRRRRRR : Replay.Store := .fork trieRRRRRRL trieRRRRRRR
def RootsRRRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRRR
def trieRRRRR : Replay.Store := .fork trieRRRRRL trieRRRRRR
def RootsRRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRR
def trieRRRR : Replay.Store := .fork trieRRRRL trieRRRRR
def RootsRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRR
def trieRRR : Replay.Store := .fork trieRRRL trieRRRR
def RootsRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRR
def trieRR : Replay.Store := .fork trieRRL trieRRR
def RootsRR (f : Nat → Bool) : Prop := Replay.Claims f trieRR
def trieR : Replay.Store := .fork trieRL trieRR
def RootsR (f : Nat → Bool) : Prop := Replay.Claims f trieR
def trie : Replay.Store := .fork trieL trieR
def Roots (f : Nat → Bool) : Prop := Replay.Claims f trie
end Cert001256
namespace Cert001256
open Q7.Orbit001256
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,20,40,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

def project (x : Nat) := (x-1)%64
def sheet (x : Nat) := (x-1)/64
def near (x y : Nat) : Bool :=
  if sheet x = sheet y then adjacent (project x) (project y) else project x == project y
def cycleOK (xs : List Nat) := xs ≠ [] ∧ xs.Nodup ∧
    ∀ x ∈ xs, 1 ≤ x ∧ x ≤ 128 ∧ 2 ≤ (xs.filter (near x)).length
instance (xs) : Decidable (cycleOK xs) := by unfold cycleOK; infer_instance

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  forest : ∀ xs, cycleOK xs → (∀ x ∈ xs, f x = true) → False
  forced : ∀ x, x ∈ columns true → 2 ≤ mult x → ¬present f x
  filled : ∀ x, x ∈ columns true → mult x = 0 → present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cycleC (xs : List Nat) (h : cycleOK xs) : Valid f (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply m.forest xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem forcedC (x s : Nat) (h : x ∈ columns true ∧ 2 ≤ mult x ∧ s < 2) :
    Valid f (neg (slot x s)) := by
  apply negOk
  intro yes
  apply m.forced x h.1 h.2.1
  have := h.2.2
  rcases (show s = 0 ∨ s = 1 by omega) with rfl|rfl
  · exact Or.inl yes
  · exact Or.inr yes
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem filledC (x : Nat) (h : x ∈ columns true ∧ mult x = 0) :
    Valid f (both x) := by
  exact (m.filled x h.1 h.2).elim (fun a => left (posOk a)) (fun a => right (posOk a))
end Model
end Cert001256
namespace Q7.Orbit001256
open Cert001256
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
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
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit001256
namespace Q7.Orbit001256
open Cert001256
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit001256
namespace Q7.Orbit001256
open Cert001256
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 20 40 48 = [0, 0, 1, 2, 5, 6] := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.forest (h : Physical t p) (xs : List Nat) (ok : cycleOK xs)
    (all : ∀ x ∈ xs, assign p x = true) : False := by
  have slotEq (x : Nat) (hx : x ∈ xs) : slot (project x) (sheet x) = x := by
    have := ok.2.2 x hx
    unfold slot project sheet
    omega
  have seen (x : Nat) (hx : x ∈ xs) : Seen p (project x) (sheet x) := by
    have := ok.2.2 x hx
    apply (cell (by unfold project; omega) (by unfold sheet; omega)).mp
    rw [slotEq x hx]; exact all x hx
  have earlier (n : Nat) : ∀ i : Fin 52, i.val < n → ∀ x ∈ xs,
      col p i = project x → layer p i = sheet x → False := by
    induction n with
    | zero => intros; omega
    | succ n ih =>
      intro i hi x hx ci li
      let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
      have sub : xs.filter (near x) ⊆ [slot (col p r) (layer p r)] := by
        intro y hy
        obtain ⟨mem,edge⟩ := List.mem_filter.mp hy
        obtain ⟨j,cj,lj⟩ := seen y mem
        have close : i.val+1=j.val ∨ j.val+1=i.val := by
          apply (h.ord.2 i j).mp
          unfold near at edge
          rw [← ci,← cj,← li,← lj] at edge
          split at edge
          · rename_i eq
            exact Or.inl ⟨(layer_eq p i j).mp eq,(adj_pack _ _).mp edge⟩
          · rename_i ne
            exact Or.inr ⟨mt (layer_eq p i j).mpr ne,pack_injective (beq_iff_eq.mp edge)⟩
        rcases close with f|f
        · have jr : j = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
          subst j
          rw [cj,lj,slotEq y mem]
          exact List.mem_cons_self
        · exact (ih j (by omega) y mem cj lj).elim
      have b := List.Nodup.length_le_of_subset (ok.2.1.sublist List.filter_sublist) sub
      have a := (ok.2.2 x hx).2.2
      simp only [List.length_cons,List.length_nil] at b
      omega
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil xs ok.1
  obtain ⟨i,ci,li⟩ := seen x hx
  exact earlier 52 i i.isLt x hx ci li

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.forest,?_,?_⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
  · intro x hx h2 yes
    have bx := List.mem_range.mp (List.mem_filter.mp hx).1
    have mem := (h.present_iff bx).mp yes
    apply cut true x hx
    simp [bad,mem,h2]
  · intro x hx h0
    have bx := List.mem_range.mp (List.mem_filter.mp hx).1
    apply (h.present_iff bx).mpr
    apply Classical.byContradiction
    intro no
    apply cut true x hx
    simp [bad,no,h0]
end Q7.Orbit001256
namespace Cert001256
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLLLL {f : Assignment} (m : Model f) : RootsLLLLLLL f :=
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)), (m.pinC 0 1 (by decide))⟩, ⟨(m.upC 0 0 [1, 2] (by decide)), (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩, ⟨⟨(m.upC 0 1 [1, 2] (by decide)), (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩, ⟨(m.sepC 1 (by decide)), ⟨(m.upC 1 0 [0, 3, 5] (by decide)), (m.upC 1 0 [0, 3, 9] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 1 0 [0, 3, 17] (by decide)), (m.upC 1 0 [0, 3, 33] (by decide))⟩, ⟨(m.upC 1 0 [0, 5, 9] (by decide)), (m.upC 1 0 [0, 5, 17] (by decide))⟩⟩, ⟨⟨(m.upC 1 0 [0, 5, 33] (by decide)), (m.upC 1 0 [0, 9, 17] (by decide))⟩, ⟨(m.upC 1 0 [0, 9, 33] (by decide)), ⟨(m.upC 1 0 [0, 17, 33] (by decide)), (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLLLR {f : Assignment} (m : Model f) : RootsLLLLLLR f :=
  ⟨⟨⟨⟨(m.upC 1 1 [0, 3, 5] (by decide)), (m.upC 1 1 [0, 3, 9] (by decide))⟩, ⟨(m.upC 1 1 [0, 3, 17] (by decide)), (m.upC 1 1 [0, 3, 33] (by decide))⟩⟩, ⟨⟨(m.upC 1 1 [0, 5, 9] (by decide)), (m.upC 1 1 [0, 5, 17] (by decide))⟩, ⟨(m.upC 1 1 [0, 5, 33] (by decide)), ⟨(m.upC 1 1 [0, 9, 17] (by decide)), (m.upC 1 1 [0, 9, 33] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 1 1 [0, 17, 33] (by decide)), (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))⟩, ⟨(m.sepC 2 (by decide)), (m.upC 2 0 [3, 0, 6] (by decide))⟩⟩, ⟨⟨(m.upC 2 0 [3, 0, 10] (by decide)), (m.upC 2 0 [3, 0, 18] (by decide))⟩, ⟨(m.upC 2 0 [3, 0, 34] (by decide)), ⟨(m.upC 2 0 [0, 6, 10] (by decide)), (m.upC 2 0 [0, 6, 18] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLLL {f : Assignment} (m : Model f) : RootsLLLLLL f :=
  ⟨linkRootsLLLLLLL m, linkRootsLLLLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLLRL {f : Assignment} (m : Model f) : RootsLLLLLRL f :=
  ⟨⟨⟨⟨(m.upC 2 0 [0, 6, 34] (by decide)), (m.upC 2 0 [0, 10, 18] (by decide))⟩, ⟨(m.upC 2 0 [0, 10, 34] (by decide)), (m.upC 2 0 [0, 18, 34] (by decide))⟩⟩, ⟨⟨(m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)), (m.upC 2 1 [3, 0, 6] (by decide))⟩, ⟨(m.upC 2 1 [3, 0, 10] (by decide)), ⟨(m.upC 2 1 [3, 0, 18] (by decide)), (m.upC 2 1 [3, 0, 34] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 2 1 [0, 6, 10] (by decide)), (m.upC 2 1 [0, 6, 18] (by decide))⟩, ⟨(m.upC 2 1 [0, 6, 34] (by decide)), (m.upC 2 1 [0, 10, 18] (by decide))⟩⟩, ⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)), (m.upC 2 1 [0, 18, 34] (by decide))⟩, ⟨(m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)), ⟨(m.sepC 3 (by decide)), (m.upC 3 0 [2, 7, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLLRR {f : Assignment} (m : Model f) : RootsLLLLLRR f :=
  ⟨⟨⟨⟨(m.upC 3 0 [2, 7, 19] (by decide)), (m.upC 3 0 [2, 7, 35] (by decide))⟩, ⟨(m.upC 3 0 [2, 11, 19] (by decide)), (m.upC 3 0 [2, 11, 35] (by decide))⟩⟩, ⟨⟨(m.upC 3 0 [2, 19, 35] (by decide)), (m.upC 3 0 [1, 7, 11] (by decide))⟩, ⟨(m.upC 3 0 [1, 7, 19] (by decide)), ⟨(m.upC 3 0 [1, 7, 35] (by decide)), (m.upC 3 0 [1, 11, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 3 0 [1, 11, 35] (by decide)), (m.upC 3 0 [1, 19, 35] (by decide))⟩, ⟨(m.upC 3 0 [7, 11, 19] (by decide)), ⟨(m.upC 3 0 [7, 11, 35] (by decide)), (m.upC 3 0 [7, 19, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 0 [11, 19, 35] (by decide)), (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))⟩, ⟨(m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)), ⟨(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)), (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLLR {f : Assignment} (m : Model f) : RootsLLLLLR f :=
  ⟨linkRootsLLLLLRL m, linkRootsLLLLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLL {f : Assignment} (m : Model f) : RootsLLLLL f :=
  ⟨linkRootsLLLLLL m, linkRootsLLLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLRLL {f : Assignment} (m : Model f) : RootsLLLLRLL f :=
  ⟨⟨⟨⟨(m.lowC 3 0 [2, 7, 11, 19, 35] (by decide)), (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))⟩, ⟨(m.upC 3 1 [2, 7, 11] (by decide)), (m.upC 3 1 [2, 7, 19] (by decide))⟩⟩, ⟨⟨(m.upC 3 1 [2, 7, 35] (by decide)), (m.upC 3 1 [2, 11, 19] (by decide))⟩, ⟨(m.upC 3 1 [2, 11, 35] (by decide)), ⟨(m.upC 3 1 [2, 19, 35] (by decide)), (m.upC 3 1 [1, 7, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 3 1 [1, 7, 19] (by decide)), (m.upC 3 1 [1, 7, 35] (by decide))⟩, ⟨(m.upC 3 1 [1, 11, 19] (by decide)), (m.upC 3 1 [1, 11, 35] (by decide))⟩⟩, ⟨⟨(m.upC 3 1 [1, 19, 35] (by decide)), (m.upC 3 1 [7, 11, 19] (by decide))⟩, ⟨(m.upC 3 1 [7, 11, 35] (by decide)), ⟨(m.lowC 3 1 [2, 7, 11, 19, 35] (by decide)), (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLRLR {f : Assignment} (m : Model f) : RootsLLLLRLR f :=
  ⟨⟨⟨⟨(m.sepC 5 (by decide)), (m.upC 5 0 [7, 1, 13] (by decide))⟩, ⟨(m.upC 5 0 [7, 1, 21] (by decide)), (m.upC 5 0 [7, 1, 37] (by decide))⟩⟩, ⟨⟨(m.upC 5 0 [7, 13, 21] (by decide)), (m.upC 5 0 [7, 13, 37] (by decide))⟩, ⟨(m.upC 5 0 [7, 21, 37] (by decide)), ⟨(m.upC 5 0 [1, 13, 37] (by decide)), (m.upC 5 0 [1, 21, 37] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 5 0 [13, 21, 37] (by decide)), (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))⟩, ⟨(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)), ⟨(m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)), (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)), (m.upC 5 1 [7, 1, 13] (by decide))⟩, ⟨(m.upC 5 1 [7, 1, 21] (by decide)), ⟨(m.upC 5 1 [7, 1, 37] (by decide)), (m.upC 5 1 [7, 13, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLRL {f : Assignment} (m : Model f) : RootsLLLLRL f :=
  ⟨linkRootsLLLLRLL m, linkRootsLLLLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLRRL {f : Assignment} (m : Model f) : RootsLLLLRRL f :=
  ⟨⟨⟨⟨(m.upC 5 1 [7, 13, 37] (by decide)), (m.upC 5 1 [7, 21, 37] (by decide))⟩, ⟨(m.upC 5 1 [1, 13, 21] (by decide)), (m.upC 5 1 [1, 13, 37] (by decide))⟩⟩, ⟨⟨(m.upC 5 1 [1, 21, 37] (by decide)), (m.upC 5 1 [13, 21, 37] (by decide))⟩, ⟨(m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)), ⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)), (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 5 1 [4, 7, 13, 21, 37] (by decide)), (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩, ⟨(m.sepC 6 (by decide)), (m.upC 6 0 [7, 2, 14] (by decide))⟩⟩, ⟨⟨(m.upC 6 0 [7, 2, 22] (by decide)), (m.upC 6 0 [7, 2, 38] (by decide))⟩, ⟨(m.upC 6 0 [7, 14, 22] (by decide)), ⟨(m.upC 6 0 [7, 14, 38] (by decide)), (m.upC 6 0 [7, 22, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLRRR {f : Assignment} (m : Model f) : RootsLLLLRRR f :=
  ⟨⟨⟨⟨(m.upC 6 0 [2, 14, 22] (by decide)), (m.upC 6 0 [2, 14, 38] (by decide))⟩, ⟨(m.upC 6 0 [2, 22, 38] (by decide)), (m.upC 6 0 [14, 22, 38] (by decide))⟩⟩, ⟨⟨(m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)), (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))⟩, ⟨(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)), ⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)), (m.upC 6 1 [7, 2, 14] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 6 1 [7, 2, 22] (by decide)), (m.upC 6 1 [7, 2, 38] (by decide))⟩, ⟨(m.upC 6 1 [7, 14, 22] (by decide)), ⟨(m.upC 6 1 [7, 14, 38] (by decide)), (m.upC 6 1 [7, 22, 38] (by decide))⟩⟩⟩, ⟨⟨(m.upC 6 1 [2, 14, 22] (by decide)), (m.upC 6 1 [2, 14, 38] (by decide))⟩, ⟨(m.upC 6 1 [2, 22, 38] (by decide)), ⟨(m.upC 6 1 [14, 22, 38] (by decide)), (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLRR {f : Assignment} (m : Model f) : RootsLLLLRR f :=
  ⟨linkRootsLLLLRRL m, linkRootsLLLLRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : RootsLLLLR f :=
  ⟨linkRootsLLLLRL m, linkRootsLLLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : RootsLLLL f :=
  ⟨linkRootsLLLLL m, linkRootsLLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRLLL {f : Assignment} (m : Model f) : RootsLLLRLLL f :=
  ⟨⟨⟨⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)), (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩, ⟨(m.lowC 6 1 [7, 4, 14, 22, 38] (by decide)), (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩, ⟨⟨(m.sepC 7 (by decide)), (m.upC 7 0 [6, 5, 3] (by decide))⟩, ⟨(m.upC 7 0 [6, 5, 15] (by decide)), ⟨(m.upC 7 0 [6, 5, 23] (by decide)), (m.upC 7 0 [6, 5, 39] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 7 0 [6, 3, 15] (by decide)), (m.upC 7 0 [6, 3, 23] (by decide))⟩, ⟨(m.upC 7 0 [6, 3, 39] (by decide)), (m.upC 7 0 [6, 15, 23] (by decide))⟩⟩, ⟨⟨(m.upC 7 0 [6, 23, 39] (by decide)), (m.upC 7 0 [5, 3, 15] (by decide))⟩, ⟨(m.upC 7 0 [5, 3, 23] (by decide)), ⟨(m.upC 7 0 [5, 3, 39] (by decide)), (m.upC 7 0 [5, 15, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRLLR {f : Assignment} (m : Model f) : RootsLLLRLLR f :=
  ⟨⟨⟨⟨(m.upC 7 0 [3, 15, 23] (by decide)), (m.upC 7 0 [3, 23, 39] (by decide))⟩, ⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)), (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))⟩⟩, ⟨⟨(m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)), (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩, ⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)), ⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)), (m.upC 7 1 [6, 5, 3] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 7 1 [6, 5, 15] (by decide)), (m.upC 7 1 [6, 5, 23] (by decide))⟩, ⟨(m.upC 7 1 [6, 5, 39] (by decide)), (m.upC 7 1 [6, 3, 15] (by decide))⟩⟩, ⟨⟨(m.upC 7 1 [6, 3, 23] (by decide)), (m.upC 7 1 [6, 3, 39] (by decide))⟩, ⟨(m.upC 7 1 [6, 15, 23] (by decide)), ⟨(m.upC 7 1 [6, 15, 39] (by decide)), (m.upC 7 1 [6, 23, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRLL {f : Assignment} (m : Model f) : RootsLLLRLL f :=
  ⟨linkRootsLLLRLLL m, linkRootsLLLRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRLRL {f : Assignment} (m : Model f) : RootsLLLRLRL f :=
  ⟨⟨⟨⟨(m.upC 7 1 [5, 3, 15] (by decide)), (m.upC 7 1 [5, 3, 23] (by decide))⟩, ⟨(m.upC 7 1 [5, 3, 39] (by decide)), (m.upC 7 1 [5, 15, 23] (by decide))⟩⟩, ⟨⟨(m.upC 7 1 [5, 15, 39] (by decide)), (m.upC 7 1 [5, 23, 39] (by decide))⟩, ⟨(m.upC 7 1 [3, 15, 23] (by decide)), ⟨(m.upC 7 1 [3, 23, 39] (by decide)), (m.upC 7 1 [15, 23, 39] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)), (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩, ⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)), (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩, ⟨⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)), (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩, ⟨(m.sepC 9 (by decide)), ⟨(m.upC 9 0 [11, 13, 1] (by decide)), (m.upC 9 0 [11, 13, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRLRR {f : Assignment} (m : Model f) : RootsLLLRLRR f :=
  ⟨⟨⟨⟨(m.upC 9 0 [11, 13, 41] (by decide)), (m.upC 9 0 [11, 1, 25] (by decide))⟩, ⟨(m.upC 9 0 [11, 1, 41] (by decide)), (m.upC 9 0 [11, 25, 41] (by decide))⟩⟩, ⟨⟨(m.upC 9 0 [13, 1, 25] (by decide)), (m.upC 9 0 [13, 1, 41] (by decide))⟩, ⟨(m.upC 9 0 [13, 25, 41] (by decide)), ⟨(m.upC 9 0 [1, 25, 41] (by decide)), (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)), (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))⟩, ⟨(m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)), ⟨(m.upC 9 1 [11, 13, 1] (by decide)), (m.upC 9 1 [11, 13, 25] (by decide))⟩⟩⟩, ⟨⟨(m.upC 9 1 [11, 13, 41] (by decide)), (m.upC 9 1 [11, 1, 25] (by decide))⟩, ⟨(m.upC 9 1 [11, 1, 41] (by decide)), ⟨(m.upC 9 1 [11, 25, 41] (by decide)), (m.upC 9 1 [13, 1, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRLR {f : Assignment} (m : Model f) : RootsLLLRLR f :=
  ⟨linkRootsLLLRLRL m, linkRootsLLLRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : RootsLLLRL f :=
  ⟨linkRootsLLLRLL m, linkRootsLLLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRRLL {f : Assignment} (m : Model f) : RootsLLLRRLL f :=
  ⟨⟨⟨⟨(m.upC 9 1 [13, 1, 41] (by decide)), (m.upC 9 1 [13, 25, 41] (by decide))⟩, ⟨(m.upC 9 1 [1, 25, 41] (by decide)), (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))⟩⟩, ⟨⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)), (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))⟩, ⟨(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)), ⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)), (m.sepC 10 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 10 0 [11, 14, 2] (by decide)), (m.upC 10 0 [11, 14, 26] (by decide))⟩, ⟨(m.upC 10 0 [11, 14, 42] (by decide)), (m.upC 10 0 [11, 2, 26] (by decide))⟩⟩, ⟨⟨(m.upC 10 0 [11, 2, 42] (by decide)), (m.upC 10 0 [11, 26, 42] (by decide))⟩, ⟨(m.upC 10 0 [14, 2, 26] (by decide)), ⟨(m.upC 10 0 [14, 2, 42] (by decide)), (m.upC 10 0 [14, 26, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRRLR {f : Assignment} (m : Model f) : RootsLLLRRLR f :=
  ⟨⟨⟨⟨(m.upC 10 0 [2, 26, 42] (by decide)), (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))⟩, ⟨(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)), (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))⟩⟩, ⟨⟨(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)), (m.upC 10 1 [11, 14, 2] (by decide))⟩, ⟨(m.upC 10 1 [11, 14, 26] (by decide)), ⟨(m.upC 10 1 [11, 14, 42] (by decide)), (m.upC 10 1 [11, 2, 26] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 10 1 [11, 2, 42] (by decide)), (m.upC 10 1 [11, 26, 42] (by decide))⟩, ⟨(m.upC 10 1 [14, 2, 26] (by decide)), ⟨(m.upC 10 1 [14, 2, 42] (by decide)), (m.upC 10 1 [14, 26, 42] (by decide))⟩⟩⟩, ⟨⟨(m.upC 10 1 [2, 26, 42] (by decide)), (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))⟩, ⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)), ⟨(m.lowC 10 1 [11, 8, 14, 26, 42] (by decide)), (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRRL {f : Assignment} (m : Model f) : RootsLLLRRL f :=
  ⟨linkRootsLLLRRLL m, linkRootsLLLRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRRRL {f : Assignment} (m : Model f) : RootsLLLRRRL f :=
  ⟨⟨⟨⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)), (m.sepC 11 (by decide))⟩, ⟨(m.upC 11 0 [10, 9, 3] (by decide)), (m.upC 11 0 [10, 9, 27] (by decide))⟩⟩, ⟨⟨(m.upC 11 0 [10, 9, 43] (by decide)), (m.upC 11 0 [10, 15, 3] (by decide))⟩, ⟨(m.upC 11 0 [10, 15, 43] (by decide)), ⟨(m.upC 11 0 [10, 3, 27] (by decide)), (m.upC 11 0 [10, 3, 43] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 11 0 [10, 27, 43] (by decide)), (m.upC 11 0 [9, 15, 3] (by decide))⟩, ⟨(m.upC 11 0 [9, 15, 43] (by decide)), (m.upC 11 0 [9, 3, 27] (by decide))⟩⟩, ⟨⟨(m.upC 11 0 [9, 3, 43] (by decide)), (m.upC 11 0 [9, 27, 43] (by decide))⟩, ⟨(m.upC 11 0 [15, 3, 27] (by decide)), ⟨(m.upC 11 0 [15, 3, 43] (by decide)), (m.upC 11 0 [3, 27, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRRRR {f : Assignment} (m : Model f) : RootsLLLRRRR f :=
  ⟨⟨⟨⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)), (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))⟩, ⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)), (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))⟩⟩, ⟨⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)), (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩, ⟨(m.upC 11 1 [10, 9, 15] (by decide)), ⟨(m.upC 11 1 [10, 9, 3] (by decide)), (m.upC 11 1 [10, 9, 27] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 11 1 [10, 9, 43] (by decide)), (m.upC 11 1 [10, 15, 3] (by decide))⟩, ⟨(m.upC 11 1 [10, 15, 27] (by decide)), ⟨(m.upC 11 1 [10, 15, 43] (by decide)), (m.upC 11 1 [10, 3, 27] (by decide))⟩⟩⟩, ⟨⟨(m.upC 11 1 [10, 3, 43] (by decide)), (m.upC 11 1 [10, 27, 43] (by decide))⟩, ⟨(m.upC 11 1 [9, 15, 3] (by decide)), ⟨(m.upC 11 1 [9, 15, 27] (by decide)), (m.upC 11 1 [9, 15, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRRR {f : Assignment} (m : Model f) : RootsLLLRRR f :=
  ⟨linkRootsLLLRRRL m, linkRootsLLLRRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : RootsLLLRR f :=
  ⟨linkRootsLLLRRL m, linkRootsLLLRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : RootsLLLR f :=
  ⟨linkRootsLLLRL m, linkRootsLLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : RootsLLL f :=
  ⟨linkRootsLLLL m, linkRootsLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLLLL {f : Assignment} (m : Model f) : RootsLLRLLLL f :=
  ⟨⟨⟨⟨(m.upC 11 1 [9, 3, 27] (by decide)), (m.upC 11 1 [9, 3, 43] (by decide))⟩, ⟨(m.upC 11 1 [9, 27, 43] (by decide)), (m.upC 11 1 [15, 3, 27] (by decide))⟩⟩, ⟨⟨(m.upC 11 1 [15, 3, 43] (by decide)), (m.upC 11 1 [15, 27, 43] (by decide))⟩, ⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)), ⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)), (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)), (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩, ⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)), (m.sepC 12 (by decide))⟩⟩, ⟨⟨(m.upC 12 0 [13, 14, 28] (by decide)), (m.upC 12 0 [13, 14, 44] (by decide))⟩, ⟨(m.upC 12 0 [13, 28, 44] (by decide)), ⟨(m.upC 12 0 [14, 28, 44] (by decide)), (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLLLR {f : Assignment} (m : Model f) : RootsLLRLLLR f :=
  ⟨⟨⟨⟨(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide)), (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))⟩, ⟨(m.lowC 12 0 [14, 8, 4, 28, 44] (by decide)), (m.upC 12 1 [13, 14, 28] (by decide))⟩⟩, ⟨⟨(m.upC 12 1 [13, 14, 44] (by decide)), (m.upC 12 1 [13, 28, 44] (by decide))⟩, ⟨(m.upC 12 1 [14, 28, 44] (by decide)), ⟨(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide)), (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide)), (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))⟩, ⟨(m.sepC 13 (by decide)), (m.upC 13 0 [12, 15, 29] (by decide))⟩⟩, ⟨⟨(m.upC 13 0 [12, 9, 5] (by decide)), (m.upC 13 0 [12, 9, 29] (by decide))⟩, ⟨(m.upC 13 0 [12, 9, 45] (by decide)), ⟨(m.upC 13 0 [12, 5, 29] (by decide)), (m.upC 13 0 [12, 5, 45] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLLL {f : Assignment} (m : Model f) : RootsLLRLLL f :=
  ⟨linkRootsLLRLLLL m, linkRootsLLRLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLLRL {f : Assignment} (m : Model f) : RootsLLRLLRL f :=
  ⟨⟨⟨⟨(m.upC 13 0 [12, 29, 45] (by decide)), (m.upC 13 0 [15, 9, 5] (by decide))⟩, ⟨(m.upC 13 0 [15, 9, 45] (by decide)), (m.upC 13 0 [15, 5, 29] (by decide))⟩⟩, ⟨⟨(m.upC 13 0 [15, 5, 45] (by decide)), (m.upC 13 0 [15, 29, 45] (by decide))⟩, ⟨(m.upC 13 0 [9, 5, 29] (by decide)), ⟨(m.upC 13 0 [9, 5, 45] (by decide)), (m.upC 13 0 [9, 29, 45] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 13 0 [5, 29, 45] (by decide)), (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))⟩, ⟨(m.lowC 13 0 [12, 15, 9, 5, 45] (by decide)), (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))⟩⟩, ⟨⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)), (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))⟩, ⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)), ⟨(m.upC 13 1 [12, 15, 9] (by decide)), (m.upC 13 1 [12, 15, 5] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLLRR {f : Assignment} (m : Model f) : RootsLLRLLRR f :=
  ⟨⟨⟨⟨(m.upC 13 1 [12, 15, 29] (by decide)), (m.upC 13 1 [12, 15, 45] (by decide))⟩, ⟨(m.upC 13 1 [12, 9, 5] (by decide)), (m.upC 13 1 [12, 9, 29] (by decide))⟩⟩, ⟨⟨(m.upC 13 1 [12, 9, 45] (by decide)), (m.upC 13 1 [12, 5, 29] (by decide))⟩, ⟨(m.upC 13 1 [12, 5, 45] (by decide)), ⟨(m.upC 13 1 [12, 29, 45] (by decide)), (m.upC 13 1 [15, 9, 5] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 13 1 [15, 9, 29] (by decide)), (m.upC 13 1 [15, 9, 45] (by decide))⟩, ⟨(m.upC 13 1 [15, 5, 29] (by decide)), ⟨(m.upC 13 1 [15, 5, 45] (by decide)), (m.upC 13 1 [15, 29, 45] (by decide))⟩⟩⟩, ⟨⟨(m.upC 13 1 [9, 5, 29] (by decide)), (m.upC 13 1 [9, 5, 45] (by decide))⟩, ⟨(m.upC 13 1 [9, 29, 45] (by decide)), ⟨(m.upC 13 1 [5, 29, 45] (by decide)), (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLLR {f : Assignment} (m : Model f) : RootsLLRLLR f :=
  ⟨linkRootsLLRLLRL m, linkRootsLLRLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : RootsLLRLL f :=
  ⟨linkRootsLLRLLL m, linkRootsLLRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLRLL {f : Assignment} (m : Model f) : RootsLLRLRLL f :=
  ⟨⟨⟨⟨(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide)), (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))⟩, ⟨(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide)), (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))⟩⟩, ⟨⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)), (m.sepC 14 (by decide))⟩, ⟨(m.upC 14 0 [15, 12, 6] (by decide)), ⟨(m.upC 14 0 [15, 12, 46] (by decide)), (m.upC 14 0 [15, 10, 6] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 14 0 [15, 10, 46] (by decide)), (m.upC 14 0 [15, 6, 30] (by decide))⟩, ⟨(m.upC 14 0 [15, 6, 46] (by decide)), (m.upC 14 0 [15, 30, 46] (by decide))⟩⟩, ⟨⟨(m.upC 14 0 [12, 10, 6] (by decide)), (m.upC 14 0 [12, 10, 30] (by decide))⟩, ⟨(m.upC 14 0 [12, 10, 46] (by decide)), ⟨(m.upC 14 0 [12, 6, 30] (by decide)), (m.upC 14 0 [12, 6, 46] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLRLR {f : Assignment} (m : Model f) : RootsLLRLRLR f :=
  ⟨⟨⟨⟨(m.upC 14 0 [12, 30, 46] (by decide)), (m.upC 14 0 [10, 6, 30] (by decide))⟩, ⟨(m.upC 14 0 [10, 6, 46] (by decide)), (m.upC 14 0 [10, 30, 46] (by decide))⟩⟩, ⟨⟨(m.upC 14 0 [6, 30, 46] (by decide)), (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩, ⟨(m.lowC 14 0 [15, 12, 10, 6, 46] (by decide)), ⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)), (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)), (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))⟩, ⟨(m.upC 14 1 [15, 12, 10] (by decide)), ⟨(m.upC 14 1 [15, 12, 6] (by decide)), (m.upC 14 1 [15, 12, 30] (by decide))⟩⟩⟩, ⟨⟨(m.upC 14 1 [15, 12, 46] (by decide)), (m.upC 14 1 [15, 10, 6] (by decide))⟩, ⟨(m.upC 14 1 [15, 10, 30] (by decide)), ⟨(m.upC 14 1 [15, 10, 46] (by decide)), (m.upC 14 1 [15, 6, 30] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLRL {f : Assignment} (m : Model f) : RootsLLRLRL f :=
  ⟨linkRootsLLRLRLL m, linkRootsLLRLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLRRL {f : Assignment} (m : Model f) : RootsLLRLRRL f :=
  ⟨⟨⟨⟨(m.upC 14 1 [15, 6, 46] (by decide)), (m.upC 14 1 [15, 30, 46] (by decide))⟩, ⟨(m.upC 14 1 [12, 10, 6] (by decide)), (m.upC 14 1 [12, 10, 30] (by decide))⟩⟩, ⟨⟨(m.upC 14 1 [12, 10, 46] (by decide)), (m.upC 14 1 [12, 6, 30] (by decide))⟩, ⟨(m.upC 14 1 [12, 6, 46] (by decide)), ⟨(m.upC 14 1 [12, 30, 46] (by decide)), (m.upC 14 1 [10, 6, 30] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 14 1 [10, 6, 46] (by decide)), (m.upC 14 1 [10, 30, 46] (by decide))⟩, ⟨(m.upC 14 1 [6, 30, 46] (by decide)), (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩⟩, ⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)), (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩, ⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)), ⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)), (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLRRR {f : Assignment} (m : Model f) : RootsLLRLRRR f :=
  ⟨⟨⟨⟨(m.sepC 15 (by decide)), (m.upC 15 0 [14, 13, 11] (by decide))⟩, ⟨(m.upC 15 0 [14, 13, 7] (by decide)), (m.upC 15 0 [14, 13, 31] (by decide))⟩⟩, ⟨⟨(m.upC 15 0 [14, 13, 47] (by decide)), (m.upC 15 0 [14, 11, 7] (by decide))⟩, ⟨(m.upC 15 0 [14, 11, 31] (by decide)), ⟨(m.upC 15 0 [14, 11, 47] (by decide)), (m.upC 15 0 [14, 7, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 15 0 [14, 7, 47] (by decide)), (m.upC 15 0 [14, 31, 47] (by decide))⟩, ⟨(m.upC 15 0 [13, 11, 7] (by decide)), ⟨(m.upC 15 0 [13, 11, 31] (by decide)), (m.upC 15 0 [13, 11, 47] (by decide))⟩⟩⟩, ⟨⟨(m.upC 15 0 [13, 7, 31] (by decide)), (m.upC 15 0 [13, 7, 47] (by decide))⟩, ⟨(m.upC 15 0 [13, 31, 47] (by decide)), ⟨(m.upC 15 0 [11, 7, 31] (by decide)), (m.upC 15 0 [11, 7, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLRR {f : Assignment} (m : Model f) : RootsLLRLRR f :=
  ⟨linkRootsLLRLRRL m, linkRootsLLRLRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : RootsLLRLR f :=
  ⟨linkRootsLLRLRL m, linkRootsLLRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : RootsLLRL f :=
  ⟨linkRootsLLRLL m, linkRootsLLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRLLL {f : Assignment} (m : Model f) : RootsLLRRLLL f :=
  ⟨⟨⟨⟨(m.upC 15 0 [11, 31, 47] (by decide)), (m.upC 15 0 [7, 31, 47] (by decide))⟩, ⟨(m.lowC 15 0 [14, 13, 11, 7, 31] (by decide)), (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))⟩⟩, ⟨⟨(m.lowC 15 0 [14, 13, 11, 31, 47] (by decide)), (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))⟩, ⟨(m.lowC 15 0 [14, 11, 7, 31, 47] (by decide)), ⟨(m.lowC 15 0 [13, 11, 7, 31, 47] (by decide)), (m.upC 15 1 [14, 13, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 15 1 [14, 13, 7] (by decide)), (m.upC 15 1 [14, 13, 31] (by decide))⟩, ⟨(m.upC 15 1 [14, 13, 47] (by decide)), (m.upC 15 1 [14, 11, 7] (by decide))⟩⟩, ⟨⟨(m.upC 15 1 [14, 11, 31] (by decide)), (m.upC 15 1 [14, 11, 47] (by decide))⟩, ⟨(m.upC 15 1 [14, 7, 31] (by decide)), ⟨(m.upC 15 1 [14, 7, 47] (by decide)), (m.upC 15 1 [14, 31, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRLLR {f : Assignment} (m : Model f) : RootsLLRRLLR f :=
  ⟨⟨⟨⟨(m.upC 15 1 [13, 11, 7] (by decide)), (m.upC 15 1 [13, 11, 31] (by decide))⟩, ⟨(m.upC 15 1 [13, 11, 47] (by decide)), (m.upC 15 1 [13, 7, 31] (by decide))⟩⟩, ⟨⟨(m.upC 15 1 [13, 7, 47] (by decide)), (m.upC 15 1 [13, 31, 47] (by decide))⟩, ⟨(m.upC 15 1 [11, 7, 31] (by decide)), ⟨(m.upC 15 1 [11, 7, 47] (by decide)), (m.upC 15 1 [11, 31, 47] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 15 1 [7, 31, 47] (by decide)), (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))⟩, ⟨(m.lowC 15 1 [14, 13, 11, 7, 47] (by decide)), (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))⟩⟩, ⟨⟨(m.lowC 15 1 [14, 13, 7, 31, 47] (by decide)), (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))⟩, ⟨(m.lowC 15 1 [13, 11, 7, 31, 47] (by decide)), ⟨(m.sepC 17 (by decide)), (m.upC 17 0 [19, 21, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRLL {f : Assignment} (m : Model f) : RootsLLRRLL f :=
  ⟨linkRootsLLRRLLL m, linkRootsLLRRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRLRL {f : Assignment} (m : Model f) : RootsLLRRLRL f :=
  ⟨⟨⟨⟨(m.upC 17 0 [19, 21, 1] (by decide)), (m.upC 17 0 [19, 21, 49] (by decide))⟩, ⟨(m.upC 17 0 [19, 25, 1] (by decide)), (m.upC 17 0 [19, 25, 49] (by decide))⟩⟩, ⟨⟨(m.upC 17 0 [19, 1, 49] (by decide)), (m.upC 17 0 [21, 25, 1] (by decide))⟩, ⟨(m.upC 17 0 [21, 25, 49] (by decide)), ⟨(m.upC 17 0 [21, 1, 49] (by decide)), (m.upC 17 0 [25, 1, 49] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 17 0 [16, 19, 21, 25, 1] (by decide)), (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))⟩, ⟨(m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)), (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))⟩⟩, ⟨⟨(m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)), (m.upC 17 1 [19, 21, 25] (by decide))⟩, ⟨(m.upC 17 1 [19, 21, 1] (by decide)), ⟨(m.upC 17 1 [19, 21, 49] (by decide)), (m.upC 17 1 [19, 25, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRLRR {f : Assignment} (m : Model f) : RootsLLRRLRR f :=
  ⟨⟨⟨⟨(m.upC 17 1 [19, 25, 49] (by decide)), (m.upC 17 1 [19, 1, 49] (by decide))⟩, ⟨(m.upC 17 1 [21, 25, 1] (by decide)), (m.upC 17 1 [21, 25, 49] (by decide))⟩⟩, ⟨⟨(m.upC 17 1 [21, 1, 49] (by decide)), (m.upC 17 1 [25, 1, 49] (by decide))⟩, ⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)), ⟨(m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)), (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)), (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))⟩, ⟨(m.sepC 18 (by decide)), ⟨(m.upC 18 0 [19, 22, 26] (by decide)), (m.upC 18 0 [19, 22, 2] (by decide))⟩⟩⟩, ⟨⟨(m.upC 18 0 [19, 22, 50] (by decide)), (m.upC 18 0 [19, 26, 2] (by decide))⟩, ⟨(m.upC 18 0 [19, 26, 50] (by decide)), ⟨(m.upC 18 0 [19, 2, 50] (by decide)), (m.upC 18 0 [22, 26, 2] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRLR {f : Assignment} (m : Model f) : RootsLLRRLR f :=
  ⟨linkRootsLLRRLRL m, linkRootsLLRRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : RootsLLRRL f :=
  ⟨linkRootsLLRRLL m, linkRootsLLRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRRLL {f : Assignment} (m : Model f) : RootsLLRRRLL f :=
  ⟨⟨⟨⟨(m.upC 18 0 [22, 26, 50] (by decide)), (m.upC 18 0 [26, 2, 50] (by decide))⟩, ⟨(m.lowC 18 0 [19, 16, 22, 26, 2] (by decide)), (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))⟩⟩, ⟨⟨(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)), (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))⟩, ⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)), ⟨(m.upC 18 1 [19, 22, 26] (by decide)), (m.upC 18 1 [19, 22, 2] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 18 1 [19, 22, 50] (by decide)), (m.upC 18 1 [19, 26, 2] (by decide))⟩, ⟨(m.upC 18 1 [19, 26, 50] (by decide)), (m.upC 18 1 [19, 2, 50] (by decide))⟩⟩, ⟨⟨(m.upC 18 1 [22, 26, 2] (by decide)), (m.upC 18 1 [22, 26, 50] (by decide))⟩, ⟨(m.upC 18 1 [22, 2, 50] (by decide)), ⟨(m.upC 18 1 [26, 2, 50] (by decide)), (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRRLR {f : Assignment} (m : Model f) : RootsLLRRRLR f :=
  ⟨⟨⟨⟨(m.lowC 18 1 [19, 16, 22, 26, 50] (by decide)), (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩, ⟨(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)), (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))⟩⟩, ⟨⟨(m.sepC 19 (by decide)), (m.upC 19 0 [18, 17, 23] (by decide))⟩, ⟨(m.upC 19 0 [18, 17, 3] (by decide)), ⟨(m.upC 19 0 [18, 17, 51] (by decide)), (m.upC 19 0 [18, 23, 27] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 19 0 [18, 23, 3] (by decide)), (m.upC 19 0 [18, 23, 51] (by decide))⟩, ⟨(m.upC 19 0 [18, 27, 3] (by decide)), ⟨(m.upC 19 0 [18, 27, 51] (by decide)), (m.upC 19 0 [18, 3, 51] (by decide))⟩⟩⟩, ⟨⟨(m.upC 19 0 [17, 23, 27] (by decide)), (m.upC 19 0 [17, 23, 3] (by decide))⟩, ⟨(m.upC 19 0 [17, 23, 51] (by decide)), ⟨(m.upC 19 0 [17, 27, 3] (by decide)), (m.upC 19 0 [17, 27, 51] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRRL {f : Assignment} (m : Model f) : RootsLLRRRL f :=
  ⟨linkRootsLLRRRLL m, linkRootsLLRRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRRRL {f : Assignment} (m : Model f) : RootsLLRRRRL f :=
  ⟨⟨⟨⟨(m.upC 19 0 [17, 3, 51] (by decide)), (m.upC 19 0 [23, 27, 3] (by decide))⟩, ⟨(m.upC 19 0 [23, 27, 51] (by decide)), (m.upC 19 0 [23, 3, 51] (by decide))⟩⟩, ⟨⟨(m.upC 19 0 [27, 3, 51] (by decide)), (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩, ⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)), ⟨(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)), (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)), (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩, ⟨(m.upC 19 1 [18, 17, 23] (by decide)), (m.upC 19 1 [18, 17, 27] (by decide))⟩⟩, ⟨⟨(m.upC 19 1 [18, 17, 51] (by decide)), (m.upC 19 1 [18, 23, 27] (by decide))⟩, ⟨(m.upC 19 1 [18, 23, 3] (by decide)), ⟨(m.upC 19 1 [18, 23, 51] (by decide)), (m.upC 19 1 [18, 27, 3] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRRRR {f : Assignment} (m : Model f) : RootsLLRRRRR f :=
  ⟨⟨⟨⟨(m.upC 19 1 [18, 27, 51] (by decide)), (m.upC 19 1 [18, 3, 51] (by decide))⟩, ⟨(m.upC 19 1 [17, 23, 27] (by decide)), (m.upC 19 1 [17, 23, 3] (by decide))⟩⟩, ⟨⟨(m.upC 19 1 [17, 23, 51] (by decide)), (m.upC 19 1 [17, 27, 3] (by decide))⟩, ⟨(m.upC 19 1 [17, 3, 51] (by decide)), ⟨(m.upC 19 1 [23, 27, 3] (by decide)), (m.upC 19 1 [23, 27, 51] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 19 1 [23, 3, 51] (by decide)), (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩, ⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)), ⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)), (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)), (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩, ⟨(m.pinC 20 0 (by decide)), ⟨(m.pinC 20 1 (by decide)), (m.upC 20 0 [21, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRRR {f : Assignment} (m : Model f) : RootsLLRRRR f :=
  ⟨linkRootsLLRRRRL m, linkRootsLLRRRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : RootsLLRRR f :=
  ⟨linkRootsLLRRRL m, linkRootsLLRRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRR {f : Assignment} (m : Model f) : RootsLLRR f :=
  ⟨linkRootsLLRRL m, linkRootsLLRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLR {f : Assignment} (m : Model f) : RootsLLR f :=
  ⟨linkRootsLLRL m, linkRootsLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLL {f : Assignment} (m : Model f) : RootsLL f :=
  ⟨linkRootsLLL m, linkRootsLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLLLL {f : Assignment} (m : Model f) : RootsLRLLLLL f :=
  ⟨⟨⟨⟨(m.upC 20 0 [21, 28] (by decide)), (m.upC 20 0 [22, 28] (by decide))⟩, ⟨(m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide)), (m.upC 20 1 [21, 22] (by decide))⟩⟩, ⟨⟨(m.upC 20 1 [21, 28] (by decide)), (m.upC 20 1 [22, 28] (by decide))⟩, ⟨(m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide)), ⟨(m.sepC 21 (by decide)), (m.upC 21 0 [20, 23, 17] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 21 0 [20, 23, 29] (by decide)), (m.upC 21 0 [20, 23, 5] (by decide))⟩, ⟨(m.upC 21 0 [20, 23, 53] (by decide)), (m.upC 21 0 [20, 17, 29] (by decide))⟩⟩, ⟨⟨(m.upC 21 0 [20, 17, 5] (by decide)), (m.upC 21 0 [20, 17, 53] (by decide))⟩, ⟨(m.upC 21 0 [20, 29, 5] (by decide)), ⟨(m.upC 21 0 [20, 29, 53] (by decide)), (m.upC 21 0 [20, 5, 53] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLLLR {f : Assignment} (m : Model f) : RootsLRLLLLR f :=
  ⟨⟨⟨⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)), (m.upC 21 1 [20, 23, 17] (by decide))⟩, ⟨(m.upC 21 1 [20, 23, 29] (by decide)), (m.upC 21 1 [20, 23, 5] (by decide))⟩⟩, ⟨⟨(m.upC 21 1 [20, 23, 53] (by decide)), (m.upC 21 1 [20, 17, 29] (by decide))⟩, ⟨(m.upC 21 1 [20, 17, 5] (by decide)), ⟨(m.upC 21 1 [20, 17, 53] (by decide)), (m.upC 21 1 [20, 29, 5] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 21 1 [20, 29, 53] (by decide)), (m.upC 21 1 [20, 5, 53] (by decide))⟩, ⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)), (m.sepC 22 (by decide))⟩⟩, ⟨⟨(m.upC 22 0 [23, 20, 18] (by decide)), (m.upC 22 0 [23, 20, 30] (by decide))⟩, ⟨(m.upC 22 0 [23, 20, 6] (by decide)), ⟨(m.upC 22 0 [23, 20, 54] (by decide)), (m.upC 22 0 [20, 18, 30] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLLL {f : Assignment} (m : Model f) : RootsLRLLLL f :=
  ⟨linkRootsLRLLLLL m, linkRootsLRLLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLLRL {f : Assignment} (m : Model f) : RootsLRLLLRL f :=
  ⟨⟨⟨⟨(m.upC 22 0 [20, 18, 6] (by decide)), (m.upC 22 0 [20, 18, 54] (by decide))⟩, ⟨(m.upC 22 0 [20, 30, 6] (by decide)), (m.upC 22 0 [20, 30, 54] (by decide))⟩⟩, ⟨⟨(m.upC 22 0 [20, 6, 54] (by decide)), (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩, ⟨(m.upC 22 1 [23, 20, 18] (by decide)), ⟨(m.upC 22 1 [23, 20, 30] (by decide)), (m.upC 22 1 [23, 20, 6] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 22 1 [23, 20, 54] (by decide)), (m.upC 22 1 [20, 18, 30] (by decide))⟩, ⟨(m.upC 22 1 [20, 18, 6] (by decide)), (m.upC 22 1 [20, 18, 54] (by decide))⟩⟩, ⟨⟨(m.upC 22 1 [20, 30, 6] (by decide)), (m.upC 22 1 [20, 30, 54] (by decide))⟩, ⟨(m.upC 22 1 [20, 6, 54] (by decide)), ⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)), (m.sepC 23 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLLRR {f : Assignment} (m : Model f) : RootsLRLLLRR f :=
  ⟨⟨⟨⟨(m.upC 23 0 [22, 19, 31] (by decide)), (m.upC 23 0 [22, 19, 7] (by decide))⟩, ⟨(m.upC 23 0 [22, 19, 55] (by decide)), (m.upC 23 0 [22, 31, 7] (by decide))⟩⟩, ⟨⟨(m.upC 23 0 [22, 31, 55] (by decide)), (m.upC 23 0 [22, 7, 55] (by decide))⟩, ⟨(m.upC 23 0 [21, 19, 31] (by decide)), ⟨(m.upC 23 0 [21, 19, 7] (by decide)), (m.upC 23 0 [21, 19, 55] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 23 0 [21, 31, 7] (by decide)), (m.upC 23 0 [21, 31, 55] (by decide))⟩, ⟨(m.upC 23 0 [21, 7, 55] (by decide)), ⟨(m.upC 23 0 [19, 31, 7] (by decide)), (m.upC 23 0 [19, 31, 55] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 0 [19, 7, 55] (by decide)), (m.upC 23 0 [31, 7, 55] (by decide))⟩, ⟨(m.lowC 23 0 [22, 21, 19, 31, 7] (by decide)), ⟨(m.lowC 23 0 [22, 21, 19, 31, 55] (by decide)), (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLLR {f : Assignment} (m : Model f) : RootsLRLLLR f :=
  ⟨linkRootsLRLLLRL m, linkRootsLRLLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLL {f : Assignment} (m : Model f) : RootsLRLLL f :=
  ⟨linkRootsLRLLLL m, linkRootsLRLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLRLL {f : Assignment} (m : Model f) : RootsLRLLRLL f :=
  ⟨⟨⟨⟨(m.lowC 23 0 [22, 21, 31, 7, 55] (by decide)), (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))⟩, ⟨(m.upC 23 1 [22, 19, 31] (by decide)), (m.upC 23 1 [22, 19, 7] (by decide))⟩⟩, ⟨⟨(m.upC 23 1 [22, 19, 55] (by decide)), (m.upC 23 1 [22, 31, 7] (by decide))⟩, ⟨(m.upC 23 1 [22, 31, 55] (by decide)), ⟨(m.upC 23 1 [22, 7, 55] (by decide)), (m.upC 23 1 [21, 19, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 23 1 [21, 19, 7] (by decide)), (m.upC 23 1 [21, 19, 55] (by decide))⟩, ⟨(m.upC 23 1 [21, 31, 7] (by decide)), (m.upC 23 1 [21, 31, 55] (by decide))⟩⟩, ⟨⟨(m.upC 23 1 [21, 7, 55] (by decide)), (m.upC 23 1 [19, 31, 7] (by decide))⟩, ⟨(m.upC 23 1 [19, 31, 55] (by decide)), ⟨(m.upC 23 1 [19, 7, 55] (by decide)), (m.upC 23 1 [31, 7, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLRLR {f : Assignment} (m : Model f) : RootsLRLLRLR f :=
  ⟨⟨⟨⟨(m.lowC 23 1 [22, 21, 19, 31, 7] (by decide)), (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))⟩, ⟨(m.lowC 23 1 [22, 21, 19, 7, 55] (by decide)), (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))⟩⟩, ⟨⟨(m.lowC 23 1 [22, 19, 31, 7, 55] (by decide)), (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))⟩, ⟨(m.sepC 24 (by decide)), ⟨(m.upC 24 0 [25, 26, 28] (by decide)), (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)), (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))⟩, ⟨(m.upC 24 1 [25, 26, 28] (by decide)), ⟨(m.lowC 24 1 [25, 26, 16, 8, 56] (by decide)), (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)), (m.sepC 25 (by decide))⟩, ⟨(m.upC 25 0 [24, 29, 17] (by decide)), ⟨(m.upC 25 0 [24, 29, 9] (by decide)), (m.upC 25 0 [24, 29, 57] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLRL {f : Assignment} (m : Model f) : RootsLRLLRL f :=
  ⟨linkRootsLRLLRLL m, linkRootsLRLLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLRRL {f : Assignment} (m : Model f) : RootsLRLLRRL f :=
  ⟨⟨⟨⟨(m.upC 25 0 [24, 17, 9] (by decide)), (m.upC 25 0 [24, 17, 57] (by decide))⟩, ⟨(m.upC 25 0 [24, 9, 57] (by decide)), (m.upC 25 0 [27, 29, 57] (by decide))⟩⟩, ⟨⟨(m.upC 25 0 [27, 17, 9] (by decide)), (m.upC 25 0 [27, 17, 57] (by decide))⟩, ⟨(m.upC 25 0 [27, 9, 57] (by decide)), ⟨(m.upC 25 0 [29, 17, 9] (by decide)), (m.upC 25 0 [29, 17, 57] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 25 0 [29, 9, 57] (by decide)), (m.upC 25 0 [17, 9, 57] (by decide))⟩, ⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)), (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩⟩, ⟨⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)), (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))⟩, ⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)), ⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)), (m.upC 25 1 [24, 27, 29] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLRRR {f : Assignment} (m : Model f) : RootsLRLLRRR f :=
  ⟨⟨⟨⟨(m.upC 25 1 [24, 27, 17] (by decide)), (m.upC 25 1 [24, 27, 9] (by decide))⟩, ⟨(m.upC 25 1 [24, 27, 57] (by decide)), (m.upC 25 1 [24, 29, 17] (by decide))⟩⟩, ⟨⟨(m.upC 25 1 [24, 29, 9] (by decide)), (m.upC 25 1 [24, 29, 57] (by decide))⟩, ⟨(m.upC 25 1 [24, 17, 9] (by decide)), ⟨(m.upC 25 1 [24, 17, 57] (by decide)), (m.upC 25 1 [24, 9, 57] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 25 1 [27, 29, 17] (by decide)), (m.upC 25 1 [27, 29, 9] (by decide))⟩, ⟨(m.upC 25 1 [27, 29, 57] (by decide)), ⟨(m.upC 25 1 [27, 17, 9] (by decide)), (m.upC 25 1 [27, 17, 57] (by decide))⟩⟩⟩, ⟨⟨(m.upC 25 1 [27, 9, 57] (by decide)), (m.upC 25 1 [29, 17, 9] (by decide))⟩, ⟨(m.upC 25 1 [29, 17, 57] (by decide)), ⟨(m.upC 25 1 [29, 9, 57] (by decide)), (m.upC 25 1 [17, 9, 57] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLRR {f : Assignment} (m : Model f) : RootsLRLLRR f :=
  ⟨linkRootsLRLLRRL m, linkRootsLRLLRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : RootsLRLLR f :=
  ⟨linkRootsLRLLRL m, linkRootsLRLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : RootsLRLL f :=
  ⟨linkRootsLRLLL m, linkRootsLRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRLLL {f : Assignment} (m : Model f) : RootsLRLRLLL f :=
  ⟨⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)), (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩, ⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)), (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩⟩, ⟨⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)), (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩, ⟨(m.sepC 26 (by decide)), ⟨(m.upC 26 0 [27, 30, 10] (by decide)), (m.upC 26 0 [27, 30, 58] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 26 0 [27, 18, 10] (by decide)), (m.upC 26 0 [27, 10, 58] (by decide))⟩, ⟨(m.upC 26 0 [24, 30, 18] (by decide)), (m.upC 26 0 [24, 30, 10] (by decide))⟩⟩, ⟨⟨(m.upC 26 0 [24, 30, 58] (by decide)), (m.upC 26 0 [24, 18, 10] (by decide))⟩, ⟨(m.upC 26 0 [24, 18, 58] (by decide)), ⟨(m.upC 26 0 [24, 10, 58] (by decide)), (m.upC 26 0 [30, 18, 10] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRLLR {f : Assignment} (m : Model f) : RootsLRLRLLR f :=
  ⟨⟨⟨⟨(m.upC 26 0 [30, 18, 58] (by decide)), (m.upC 26 0 [30, 10, 58] (by decide))⟩, ⟨(m.upC 26 0 [18, 10, 58] (by decide)), (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩⟩, ⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)), (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩, ⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)), ⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)), (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 26 1 [27, 24, 30] (by decide)), (m.upC 26 1 [27, 24, 18] (by decide))⟩, ⟨(m.upC 26 1 [27, 24, 10] (by decide)), (m.upC 26 1 [27, 24, 58] (by decide))⟩⟩, ⟨⟨(m.upC 26 1 [27, 30, 18] (by decide)), (m.upC 26 1 [27, 30, 10] (by decide))⟩, ⟨(m.upC 26 1 [27, 30, 58] (by decide)), ⟨(m.upC 26 1 [27, 18, 10] (by decide)), (m.upC 26 1 [27, 18, 58] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRLL {f : Assignment} (m : Model f) : RootsLRLRLL f :=
  ⟨linkRootsLRLRLLL m, linkRootsLRLRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRLRL {f : Assignment} (m : Model f) : RootsLRLRLRL f :=
  ⟨⟨⟨⟨(m.upC 26 1 [27, 10, 58] (by decide)), (m.upC 26 1 [24, 30, 18] (by decide))⟩, ⟨(m.upC 26 1 [24, 30, 10] (by decide)), (m.upC 26 1 [24, 30, 58] (by decide))⟩⟩, ⟨⟨(m.upC 26 1 [24, 18, 10] (by decide)), (m.upC 26 1 [24, 18, 58] (by decide))⟩, ⟨(m.upC 26 1 [24, 10, 58] (by decide)), ⟨(m.upC 26 1 [30, 18, 10] (by decide)), (m.upC 26 1 [30, 18, 58] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 26 1 [30, 10, 58] (by decide)), (m.upC 26 1 [18, 10, 58] (by decide))⟩, ⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)), (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩⟩, ⟨⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)), (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩, ⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)), ⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)), (m.sepC 27 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRLRR {f : Assignment} (m : Model f) : RootsLRLRLRR f :=
  ⟨⟨⟨⟨(m.upC 27 0 [26, 25, 31] (by decide)), (m.upC 27 0 [26, 25, 19] (by decide))⟩, ⟨(m.upC 27 0 [26, 25, 11] (by decide)), (m.upC 27 0 [26, 25, 59] (by decide))⟩⟩, ⟨⟨(m.upC 27 0 [26, 31, 19] (by decide)), (m.upC 27 0 [26, 31, 11] (by decide))⟩, ⟨(m.upC 27 0 [26, 31, 59] (by decide)), ⟨(m.upC 27 0 [26, 19, 11] (by decide)), (m.upC 27 0 [26, 19, 59] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 27 0 [26, 11, 59] (by decide)), (m.upC 27 0 [25, 31, 19] (by decide))⟩, ⟨(m.upC 27 0 [25, 31, 11] (by decide)), ⟨(m.upC 27 0 [25, 31, 59] (by decide)), (m.upC 27 0 [25, 19, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 0 [25, 19, 59] (by decide)), (m.upC 27 0 [25, 11, 59] (by decide))⟩, ⟨(m.upC 27 0 [31, 19, 11] (by decide)), ⟨(m.upC 27 0 [31, 19, 59] (by decide)), (m.upC 27 0 [31, 11, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRLR {f : Assignment} (m : Model f) : RootsLRLRLR f :=
  ⟨linkRootsLRLRLRL m, linkRootsLRLRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : RootsLRLRL f :=
  ⟨linkRootsLRLRLL m, linkRootsLRLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRRLL {f : Assignment} (m : Model f) : RootsLRLRRLL f :=
  ⟨⟨⟨⟨(m.upC 27 0 [19, 11, 59] (by decide)), (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))⟩, ⟨(m.lowC 27 0 [26, 25, 31, 19, 59] (by decide)), (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))⟩⟩, ⟨⟨(m.lowC 27 0 [26, 31, 19, 11, 59] (by decide)), (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))⟩, ⟨(m.upC 27 1 [26, 25, 31] (by decide)), ⟨(m.upC 27 1 [26, 25, 19] (by decide)), (m.upC 27 1 [26, 25, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 27 1 [26, 25, 59] (by decide)), (m.upC 27 1 [26, 31, 19] (by decide))⟩, ⟨(m.upC 27 1 [26, 31, 11] (by decide)), (m.upC 27 1 [26, 31, 59] (by decide))⟩⟩, ⟨⟨(m.upC 27 1 [26, 19, 11] (by decide)), (m.upC 27 1 [26, 19, 59] (by decide))⟩, ⟨(m.upC 27 1 [26, 11, 59] (by decide)), ⟨(m.upC 27 1 [25, 31, 19] (by decide)), (m.upC 27 1 [25, 31, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRRLR {f : Assignment} (m : Model f) : RootsLRLRRLR f :=
  ⟨⟨⟨⟨(m.upC 27 1 [25, 31, 59] (by decide)), (m.upC 27 1 [25, 19, 11] (by decide))⟩, ⟨(m.upC 27 1 [25, 19, 59] (by decide)), (m.upC 27 1 [25, 11, 59] (by decide))⟩⟩, ⟨⟨(m.upC 27 1 [31, 19, 11] (by decide)), (m.upC 27 1 [31, 19, 59] (by decide))⟩, ⟨(m.upC 27 1 [31, 11, 59] (by decide)), ⟨(m.upC 27 1 [19, 11, 59] (by decide)), (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 27 1 [26, 25, 31, 19, 59] (by decide)), (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))⟩, ⟨(m.lowC 27 1 [26, 25, 19, 11, 59] (by decide)), ⟨(m.lowC 27 1 [26, 31, 19, 11, 59] (by decide)), (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 28 (by decide)), (m.upC 28 0 [29, 30, 20] (by decide))⟩, ⟨(m.upC 28 0 [29, 24, 20] (by decide)), ⟨(m.upC 28 0 [29, 20, 12] (by decide)), (m.upC 28 0 [29, 20, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRRL {f : Assignment} (m : Model f) : RootsLRLRRL f :=
  ⟨linkRootsLRLRRLL m, linkRootsLRLRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRRRL {f : Assignment} (m : Model f) : RootsLRLRRRL f :=
  ⟨⟨⟨⟨(m.upC 28 0 [30, 24, 20] (by decide)), (m.upC 28 0 [30, 20, 12] (by decide))⟩, ⟨(m.upC 28 0 [30, 20, 60] (by decide)), (m.upC 28 0 [24, 20, 12] (by decide))⟩⟩, ⟨⟨(m.upC 28 0 [24, 20, 60] (by decide)), (m.upC 28 0 [20, 12, 60] (by decide))⟩, ⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)), ⟨(m.upC 28 1 [29, 30, 20] (by decide)), (m.upC 28 1 [29, 24, 20] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 28 1 [29, 20, 12] (by decide)), (m.upC 28 1 [29, 20, 60] (by decide))⟩, ⟨(m.upC 28 1 [30, 24, 20] (by decide)), (m.upC 28 1 [30, 20, 12] (by decide))⟩⟩, ⟨⟨(m.upC 28 1 [30, 20, 60] (by decide)), (m.upC 28 1 [24, 20, 12] (by decide))⟩, ⟨(m.upC 28 1 [24, 20, 60] (by decide)), ⟨(m.upC 28 1 [20, 12, 60] (by decide)), (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRRRR {f : Assignment} (m : Model f) : RootsLRLRRRR f :=
  ⟨⟨⟨⟨(m.sepC 29 (by decide)), (m.upC 29 0 [28, 31, 25] (by decide))⟩, ⟨(m.upC 29 0 [28, 31, 13] (by decide)), (m.upC 29 0 [28, 31, 61] (by decide))⟩⟩, ⟨⟨(m.upC 29 0 [28, 25, 13] (by decide)), (m.upC 29 0 [28, 25, 61] (by decide))⟩, ⟨(m.upC 29 0 [28, 13, 61] (by decide)), ⟨(m.upC 29 0 [31, 25, 21] (by decide)), (m.upC 29 0 [31, 25, 13] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 29 0 [31, 25, 61] (by decide)), (m.upC 29 0 [31, 21, 13] (by decide))⟩, ⟨(m.upC 29 0 [31, 21, 61] (by decide)), ⟨(m.upC 29 0 [31, 13, 61] (by decide)), (m.upC 29 0 [25, 21, 13] (by decide))⟩⟩⟩, ⟨⟨(m.upC 29 0 [25, 21, 61] (by decide)), (m.upC 29 0 [25, 13, 61] (by decide))⟩, ⟨(m.upC 29 0 [21, 13, 61] (by decide)), ⟨(m.lowC 29 0 [28, 31, 25, 21, 13] (by decide)), (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRRR {f : Assignment} (m : Model f) : RootsLRLRRR f :=
  ⟨linkRootsLRLRRRL m, linkRootsLRLRRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : RootsLRLRR f :=
  ⟨linkRootsLRLRRL m, linkRootsLRLRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : RootsLRLR f :=
  ⟨linkRootsLRLRL m, linkRootsLRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : RootsLRL f :=
  ⟨linkRootsLRLL m, linkRootsLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLLLL {f : Assignment} (m : Model f) : RootsLRRLLLL f :=
  ⟨⟨⟨⟨(m.lowC 29 0 [28, 31, 21, 13, 61] (by decide)), (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))⟩, ⟨(m.upC 29 1 [28, 31, 25] (by decide)), (m.upC 29 1 [28, 31, 13] (by decide))⟩⟩, ⟨⟨(m.upC 29 1 [28, 31, 61] (by decide)), (m.upC 29 1 [28, 25, 13] (by decide))⟩, ⟨(m.upC 29 1 [28, 25, 61] (by decide)), ⟨(m.upC 29 1 [28, 13, 61] (by decide)), (m.upC 29 1 [31, 25, 21] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 29 1 [31, 25, 13] (by decide)), (m.upC 29 1 [31, 25, 61] (by decide))⟩, ⟨(m.upC 29 1 [31, 21, 13] (by decide)), (m.upC 29 1 [31, 21, 61] (by decide))⟩⟩, ⟨⟨(m.upC 29 1 [31, 13, 61] (by decide)), (m.upC 29 1 [25, 21, 13] (by decide))⟩, ⟨(m.upC 29 1 [25, 21, 61] (by decide)), ⟨(m.upC 29 1 [25, 13, 61] (by decide)), (m.upC 29 1 [21, 13, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLLLR {f : Assignment} (m : Model f) : RootsLRRLLLR f :=
  ⟨⟨⟨⟨(m.lowC 29 1 [28, 31, 25, 21, 13] (by decide)), (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))⟩, ⟨(m.lowC 29 1 [28, 31, 25, 13, 61] (by decide)), (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))⟩⟩, ⟨⟨(m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)), (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))⟩, ⟨(m.sepC 30 (by decide)), ⟨(m.upC 30 0 [31, 28, 26] (by decide)), (m.upC 30 0 [31, 28, 14] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 30 0 [31, 28, 62] (by decide)), (m.upC 30 0 [31, 26, 22] (by decide))⟩, ⟨(m.upC 30 0 [31, 26, 14] (by decide)), (m.upC 30 0 [31, 26, 62] (by decide))⟩⟩, ⟨⟨(m.upC 30 0 [31, 22, 14] (by decide)), (m.upC 30 0 [31, 22, 62] (by decide))⟩, ⟨(m.upC 30 0 [31, 14, 62] (by decide)), ⟨(m.upC 30 0 [28, 26, 14] (by decide)), (m.upC 30 0 [28, 26, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLLL {f : Assignment} (m : Model f) : RootsLRRLLL f :=
  ⟨linkRootsLRRLLLL m, linkRootsLRRLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLLRL {f : Assignment} (m : Model f) : RootsLRRLLRL f :=
  ⟨⟨⟨⟨(m.upC 30 0 [28, 14, 62] (by decide)), (m.upC 30 0 [26, 22, 14] (by decide))⟩, ⟨(m.upC 30 0 [26, 22, 62] (by decide)), (m.upC 30 0 [26, 14, 62] (by decide))⟩⟩, ⟨⟨(m.upC 30 0 [22, 14, 62] (by decide)), (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))⟩, ⟨(m.lowC 30 0 [31, 28, 26, 22, 62] (by decide)), ⟨(m.lowC 30 0 [31, 28, 22, 14, 62] (by decide)), (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 30 1 [31, 28, 26] (by decide)), (m.upC 30 1 [31, 28, 14] (by decide))⟩, ⟨(m.upC 30 1 [31, 28, 62] (by decide)), (m.upC 30 1 [31, 26, 22] (by decide))⟩⟩, ⟨⟨(m.upC 30 1 [31, 26, 14] (by decide)), (m.upC 30 1 [31, 26, 62] (by decide))⟩, ⟨(m.upC 30 1 [31, 22, 14] (by decide)), ⟨(m.upC 30 1 [31, 22, 62] (by decide)), (m.upC 30 1 [31, 14, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLLRR {f : Assignment} (m : Model f) : RootsLRRLLRR f :=
  ⟨⟨⟨⟨(m.upC 30 1 [28, 26, 14] (by decide)), (m.upC 30 1 [28, 26, 62] (by decide))⟩, ⟨(m.upC 30 1 [28, 14, 62] (by decide)), (m.upC 30 1 [26, 22, 14] (by decide))⟩⟩, ⟨⟨(m.upC 30 1 [26, 22, 62] (by decide)), (m.upC 30 1 [26, 14, 62] (by decide))⟩, ⟨(m.upC 30 1 [22, 14, 62] (by decide)), ⟨(m.lowC 30 1 [31, 28, 26, 22, 14] (by decide)), (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 30 1 [31, 28, 26, 14, 62] (by decide)), (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))⟩, ⟨(m.lowC 30 1 [31, 26, 22, 14, 62] (by decide)), ⟨(m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)), (m.sepC 31 (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 0 [30, 29, 27] (by decide)), (m.upC 31 0 [30, 29, 23] (by decide))⟩, ⟨(m.upC 31 0 [30, 29, 15] (by decide)), ⟨(m.upC 31 0 [30, 29, 63] (by decide)), (m.upC 31 0 [30, 23, 15] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLLR {f : Assignment} (m : Model f) : RootsLRRLLR f :=
  ⟨linkRootsLRRLLRL m, linkRootsLRRLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : RootsLRRLL f :=
  ⟨linkRootsLRRLLL m, linkRootsLRRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLRLL {f : Assignment} (m : Model f) : RootsLRRLRLL f :=
  ⟨⟨⟨⟨(m.upC 31 0 [30, 23, 63] (by decide)), (m.upC 31 0 [29, 27, 63] (by decide))⟩, ⟨(m.upC 31 0 [29, 23, 15] (by decide)), (m.upC 31 0 [29, 23, 63] (by decide))⟩⟩, ⟨⟨(m.upC 31 0 [27, 23, 15] (by decide)), (m.upC 31 0 [23, 15, 63] (by decide))⟩, ⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)), ⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)), (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)), (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))⟩, ⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)), (m.upC 31 1 [30, 29, 27] (by decide))⟩⟩, ⟨⟨(m.upC 31 1 [30, 29, 23] (by decide)), (m.upC 31 1 [30, 29, 15] (by decide))⟩, ⟨(m.upC 31 1 [30, 29, 63] (by decide)), ⟨(m.upC 31 1 [30, 27, 23] (by decide)), (m.upC 31 1 [30, 27, 15] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLRLR {f : Assignment} (m : Model f) : RootsLRRLRLR f :=
  ⟨⟨⟨⟨(m.upC 31 1 [30, 27, 63] (by decide)), (m.upC 31 1 [30, 23, 15] (by decide))⟩, ⟨(m.upC 31 1 [30, 23, 63] (by decide)), (m.upC 31 1 [30, 15, 63] (by decide))⟩⟩, ⟨⟨(m.upC 31 1 [29, 27, 23] (by decide)), (m.upC 31 1 [29, 27, 15] (by decide))⟩, ⟨(m.upC 31 1 [29, 27, 63] (by decide)), ⟨(m.upC 31 1 [29, 23, 15] (by decide)), (m.upC 31 1 [29, 23, 63] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 1 [29, 15, 63] (by decide)), (m.upC 31 1 [27, 23, 15] (by decide))⟩, ⟨(m.upC 31 1 [27, 23, 63] (by decide)), ⟨(m.upC 31 1 [27, 15, 63] (by decide)), (m.upC 31 1 [23, 15, 63] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide)), (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))⟩, ⟨(m.lowC 31 1 [30, 29, 27, 15, 63] (by decide)), ⟨(m.lowC 31 1 [30, 29, 23, 15, 63] (by decide)), (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLRL {f : Assignment} (m : Model f) : RootsLRRLRL f :=
  ⟨linkRootsLRRLRLL m, linkRootsLRRLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLRRL {f : Assignment} (m : Model f) : RootsLRRLRRL f :=
  ⟨⟨⟨⟨(m.lowC 31 1 [29, 27, 23, 15, 63] (by decide)), (m.sepC 33 (by decide))⟩, ⟨(m.upC 33 0 [35, 37, 41] (by decide)), (m.upC 33 0 [35, 37, 49] (by decide))⟩⟩, ⟨⟨(m.upC 33 0 [35, 37, 1] (by decide)), (m.upC 33 0 [35, 41, 49] (by decide))⟩, ⟨(m.upC 33 0 [35, 41, 1] (by decide)), ⟨(m.upC 33 0 [35, 49, 1] (by decide)), (m.upC 33 0 [37, 41, 49] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 33 0 [37, 41, 1] (by decide)), (m.upC 33 0 [37, 49, 1] (by decide))⟩, ⟨(m.upC 33 0 [41, 49, 1] (by decide)), (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))⟩⟩, ⟨⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)), (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩, ⟨(m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)), ⟨(m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)), (m.upC 33 1 [35, 37, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLRRR {f : Assignment} (m : Model f) : RootsLRRLRRR f :=
  ⟨⟨⟨⟨(m.upC 33 1 [35, 37, 49] (by decide)), (m.upC 33 1 [35, 37, 1] (by decide))⟩, ⟨(m.upC 33 1 [35, 41, 49] (by decide)), (m.upC 33 1 [35, 41, 1] (by decide))⟩⟩, ⟨⟨(m.upC 33 1 [35, 49, 1] (by decide)), (m.upC 33 1 [37, 41, 49] (by decide))⟩, ⟨(m.upC 33 1 [37, 41, 1] (by decide)), ⟨(m.upC 33 1 [37, 49, 1] (by decide)), (m.upC 33 1 [41, 49, 1] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 33 1 [32, 35, 37, 41, 49] (by decide)), (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩, ⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)), ⟨(m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)), (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 34 (by decide)), (m.upC 34 0 [35, 38, 42] (by decide))⟩, ⟨(m.upC 34 0 [35, 38, 50] (by decide)), ⟨(m.upC 34 0 [35, 38, 2] (by decide)), (m.upC 34 0 [35, 42, 50] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLRR {f : Assignment} (m : Model f) : RootsLRRLRR f :=
  ⟨linkRootsLRRLRRL m, linkRootsLRRLRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : RootsLRRLR f :=
  ⟨linkRootsLRRLRL m, linkRootsLRRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : RootsLRRL f :=
  ⟨linkRootsLRRLL m, linkRootsLRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRLLL {f : Assignment} (m : Model f) : RootsLRRRLLL f :=
  ⟨⟨⟨⟨(m.upC 34 0 [35, 42, 2] (by decide)), (m.upC 34 0 [35, 50, 2] (by decide))⟩, ⟨(m.upC 34 0 [38, 42, 50] (by decide)), (m.upC 34 0 [38, 42, 2] (by decide))⟩⟩, ⟨⟨(m.upC 34 0 [38, 50, 2] (by decide)), (m.upC 34 0 [42, 50, 2] (by decide))⟩, ⟨(m.lowC 34 0 [35, 32, 38, 42, 50] (by decide)), ⟨(m.lowC 34 0 [35, 32, 38, 42, 2] (by decide)), (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)), (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))⟩, ⟨(m.upC 34 1 [35, 38, 42] (by decide)), (m.upC 34 1 [35, 38, 50] (by decide))⟩⟩, ⟨⟨(m.upC 34 1 [35, 38, 2] (by decide)), (m.upC 34 1 [35, 42, 50] (by decide))⟩, ⟨(m.upC 34 1 [35, 42, 2] (by decide)), ⟨(m.upC 34 1 [35, 50, 2] (by decide)), (m.upC 34 1 [38, 42, 50] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRLLR {f : Assignment} (m : Model f) : RootsLRRRLLR f :=
  ⟨⟨⟨⟨(m.upC 34 1 [38, 42, 2] (by decide)), (m.upC 34 1 [38, 50, 2] (by decide))⟩, ⟨(m.upC 34 1 [42, 50, 2] (by decide)), (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))⟩⟩, ⟨⟨(m.lowC 34 1 [35, 32, 38, 42, 2] (by decide)), (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))⟩, ⟨(m.lowC 34 1 [35, 32, 42, 50, 2] (by decide)), ⟨(m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)), (m.sepC 35 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 35 0 [34, 33, 39] (by decide)), (m.upC 35 0 [34, 33, 43] (by decide))⟩, ⟨(m.upC 35 0 [34, 33, 51] (by decide)), (m.upC 35 0 [34, 33, 3] (by decide))⟩⟩, ⟨⟨(m.upC 35 0 [34, 39, 43] (by decide)), (m.upC 35 0 [34, 39, 51] (by decide))⟩, ⟨(m.upC 35 0 [34, 39, 3] (by decide)), ⟨(m.upC 35 0 [34, 43, 51] (by decide)), (m.upC 35 0 [34, 43, 3] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRLL {f : Assignment} (m : Model f) : RootsLRRRLL f :=
  ⟨linkRootsLRRRLLL m, linkRootsLRRRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRLRL {f : Assignment} (m : Model f) : RootsLRRRLRL f :=
  ⟨⟨⟨⟨(m.upC 35 0 [34, 51, 3] (by decide)), (m.upC 35 0 [33, 39, 43] (by decide))⟩, ⟨(m.upC 35 0 [33, 39, 51] (by decide)), (m.upC 35 0 [33, 39, 3] (by decide))⟩⟩, ⟨⟨(m.upC 35 0 [33, 43, 51] (by decide)), (m.upC 35 0 [33, 43, 3] (by decide))⟩, ⟨(m.upC 35 0 [33, 51, 3] (by decide)), ⟨(m.upC 35 0 [39, 43, 51] (by decide)), (m.upC 35 0 [39, 43, 3] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 35 0 [39, 51, 3] (by decide)), (m.upC 35 0 [43, 51, 3] (by decide))⟩, ⟨(m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)), (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))⟩⟩, ⟨⟨(m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)), (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))⟩, ⟨(m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)), ⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)), (m.upC 35 1 [34, 33, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRLRR {f : Assignment} (m : Model f) : RootsLRRRLRR f :=
  ⟨⟨⟨⟨(m.upC 35 1 [34, 33, 43] (by decide)), (m.upC 35 1 [34, 33, 3] (by decide))⟩, ⟨(m.upC 35 1 [34, 39, 43] (by decide)), (m.upC 35 1 [34, 39, 51] (by decide))⟩⟩, ⟨⟨(m.upC 35 1 [34, 39, 3] (by decide)), (m.upC 35 1 [34, 43, 51] (by decide))⟩, ⟨(m.upC 35 1 [34, 43, 3] (by decide)), ⟨(m.upC 35 1 [33, 39, 43] (by decide)), (m.upC 35 1 [33, 39, 51] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 35 1 [33, 39, 3] (by decide)), (m.upC 35 1 [33, 43, 51] (by decide))⟩, ⟨(m.upC 35 1 [33, 43, 3] (by decide)), ⟨(m.upC 35 1 [39, 43, 51] (by decide)), (m.upC 35 1 [39, 43, 3] (by decide))⟩⟩⟩, ⟨⟨(m.upC 35 1 [43, 51, 3] (by decide)), (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))⟩, ⟨(m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)), ⟨(m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)), (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRLR {f : Assignment} (m : Model f) : RootsLRRRLR f :=
  ⟨linkRootsLRRRLRL m, linkRootsLRRRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : RootsLRRRL f :=
  ⟨linkRootsLRRRLL m, linkRootsLRRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRRLL {f : Assignment} (m : Model f) : RootsLRRRRLL f :=
  ⟨⟨⟨⟨(m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)), (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩, ⟨(m.sepC 36 (by decide)), (m.upC 36 0 [37, 38, 44] (by decide))⟩⟩, ⟨⟨(m.lowC 36 0 [37, 38, 32, 52, 4] (by decide)), (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))⟩, ⟨(m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)), ⟨(m.upC 36 1 [37, 38, 44] (by decide)), (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)), (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))⟩, ⟨(m.sepC 37 (by decide)), (m.upC 37 0 [36, 33, 45] (by decide))⟩⟩, ⟨⟨(m.upC 37 0 [36, 33, 53] (by decide)), (m.upC 37 0 [36, 33, 5] (by decide))⟩, ⟨(m.upC 37 0 [36, 45, 53] (by decide)), ⟨(m.upC 37 0 [36, 45, 5] (by decide)), (m.upC 37 0 [36, 53, 5] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRRLR {f : Assignment} (m : Model f) : RootsLRRRRLR f :=
  ⟨⟨⟨⟨(m.upC 37 0 [39, 33, 45] (by decide)), (m.upC 37 0 [39, 33, 53] (by decide))⟩, ⟨(m.upC 37 0 [39, 45, 53] (by decide)), (m.upC 37 0 [39, 53, 5] (by decide))⟩⟩, ⟨⟨(m.upC 37 0 [33, 45, 53] (by decide)), (m.upC 37 0 [33, 45, 5] (by decide))⟩, ⟨(m.upC 37 0 [33, 53, 5] (by decide)), ⟨(m.upC 37 0 [45, 53, 5] (by decide)), (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)), (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))⟩, ⟨(m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)), ⟨(m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)), (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))⟩⟩⟩, ⟨⟨(m.upC 37 1 [36, 39, 33] (by decide)), (m.upC 37 1 [36, 39, 45] (by decide))⟩, ⟨(m.upC 37 1 [36, 39, 53] (by decide)), ⟨(m.upC 37 1 [36, 39, 5] (by decide)), (m.upC 37 1 [36, 33, 45] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRRL {f : Assignment} (m : Model f) : RootsLRRRRL f :=
  ⟨linkRootsLRRRRLL m, linkRootsLRRRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRRRL {f : Assignment} (m : Model f) : RootsLRRRRRL f :=
  ⟨⟨⟨⟨(m.upC 37 1 [36, 33, 53] (by decide)), (m.upC 37 1 [36, 33, 5] (by decide))⟩, ⟨(m.upC 37 1 [36, 45, 53] (by decide)), (m.upC 37 1 [36, 45, 5] (by decide))⟩⟩, ⟨⟨(m.upC 37 1 [36, 53, 5] (by decide)), (m.upC 37 1 [39, 33, 45] (by decide))⟩, ⟨(m.upC 37 1 [39, 33, 53] (by decide)), ⟨(m.upC 37 1 [39, 33, 5] (by decide)), (m.upC 37 1 [39, 45, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 37 1 [39, 45, 5] (by decide)), (m.upC 37 1 [39, 53, 5] (by decide))⟩, ⟨(m.upC 37 1 [33, 45, 53] (by decide)), (m.upC 37 1 [33, 45, 5] (by decide))⟩⟩, ⟨⟨(m.upC 37 1 [33, 53, 5] (by decide)), (m.upC 37 1 [45, 53, 5] (by decide))⟩, ⟨(m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)), ⟨(m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)), (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRRRR {f : Assignment} (m : Model f) : RootsLRRRRRR f :=
  ⟨⟨⟨⟨(m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)), (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))⟩, ⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)), (m.sepC 38 (by decide))⟩⟩, ⟨⟨(m.upC 38 0 [39, 34, 6] (by decide)), (m.upC 38 0 [39, 46, 6] (by decide))⟩, ⟨(m.upC 38 0 [39, 54, 6] (by decide)), ⟨(m.upC 38 0 [36, 34, 46] (by decide)), (m.upC 38 0 [36, 34, 54] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 38 0 [36, 34, 6] (by decide)), (m.upC 38 0 [36, 46, 54] (by decide))⟩, ⟨(m.upC 38 0 [36, 46, 6] (by decide)), ⟨(m.upC 38 0 [36, 54, 6] (by decide)), (m.upC 38 0 [34, 46, 54] (by decide))⟩⟩⟩, ⟨⟨(m.upC 38 0 [34, 46, 6] (by decide)), (m.upC 38 0 [34, 54, 6] (by decide))⟩, ⟨(m.upC 38 0 [46, 54, 6] (by decide)), ⟨(m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)), (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRRR {f : Assignment} (m : Model f) : RootsLRRRRR f :=
  ⟨linkRootsLRRRRRL m, linkRootsLRRRRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : RootsLRRRR f :=
  ⟨linkRootsLRRRRL m, linkRootsLRRRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRR {f : Assignment} (m : Model f) : RootsLRRR f :=
  ⟨linkRootsLRRRL m, linkRootsLRRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRR {f : Assignment} (m : Model f) : RootsLRR f :=
  ⟨linkRootsLRRL m, linkRootsLRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLR {f : Assignment} (m : Model f) : RootsLR f :=
  ⟨linkRootsLRL m, linkRootsLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsL {f : Assignment} (m : Model f) : RootsL f :=
  ⟨linkRootsLL m, linkRootsLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLLLL {f : Assignment} (m : Model f) : RootsRLLLLLL f :=
  ⟨⟨⟨⟨(m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)), (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))⟩, ⟨(m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)), (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))⟩⟩, ⟨⟨(m.upC 38 1 [39, 36, 34] (by decide)), (m.upC 38 1 [39, 36, 46] (by decide))⟩, ⟨(m.upC 38 1 [39, 36, 54] (by decide)), ⟨(m.upC 38 1 [39, 36, 6] (by decide)), (m.upC 38 1 [39, 34, 46] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 38 1 [39, 34, 54] (by decide)), (m.upC 38 1 [39, 34, 6] (by decide))⟩, ⟨(m.upC 38 1 [39, 46, 54] (by decide)), (m.upC 38 1 [39, 46, 6] (by decide))⟩⟩, ⟨⟨(m.upC 38 1 [39, 54, 6] (by decide)), (m.upC 38 1 [36, 34, 46] (by decide))⟩, ⟨(m.upC 38 1 [36, 34, 54] (by decide)), ⟨(m.upC 38 1 [36, 34, 6] (by decide)), (m.upC 38 1 [36, 46, 54] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLLLR {f : Assignment} (m : Model f) : RootsRLLLLLR f :=
  ⟨⟨⟨⟨(m.upC 38 1 [36, 46, 6] (by decide)), (m.upC 38 1 [36, 54, 6] (by decide))⟩, ⟨(m.upC 38 1 [34, 46, 54] (by decide)), (m.upC 38 1 [34, 46, 6] (by decide))⟩⟩, ⟨⟨(m.upC 38 1 [34, 54, 6] (by decide)), (m.upC 38 1 [46, 54, 6] (by decide))⟩, ⟨(m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)), ⟨(m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)), (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)), (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))⟩, ⟨(m.lowC 38 1 [36, 34, 46, 54, 6] (by decide)), (m.sepC 39 (by decide))⟩⟩, ⟨⟨(m.upC 39 0 [38, 37, 35] (by decide)), (m.upC 39 0 [38, 37, 47] (by decide))⟩, ⟨(m.upC 39 0 [38, 37, 55] (by decide)), ⟨(m.upC 39 0 [38, 37, 7] (by decide)), (m.upC 39 0 [38, 35, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLLL {f : Assignment} (m : Model f) : RootsRLLLLL f :=
  ⟨linkRootsRLLLLLL m, linkRootsRLLLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLLRL {f : Assignment} (m : Model f) : RootsRLLLLRL f :=
  ⟨⟨⟨⟨(m.upC 39 0 [38, 35, 55] (by decide)), (m.upC 39 0 [38, 35, 7] (by decide))⟩, ⟨(m.upC 39 0 [38, 47, 55] (by decide)), (m.upC 39 0 [38, 47, 7] (by decide))⟩⟩, ⟨⟨(m.upC 39 0 [38, 55, 7] (by decide)), (m.upC 39 0 [37, 35, 47] (by decide))⟩, ⟨(m.upC 39 0 [37, 35, 55] (by decide)), ⟨(m.upC 39 0 [37, 35, 7] (by decide)), (m.upC 39 0 [37, 47, 55] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 39 0 [37, 47, 7] (by decide)), (m.upC 39 0 [37, 55, 7] (by decide))⟩, ⟨(m.upC 39 0 [35, 47, 55] (by decide)), (m.upC 39 0 [35, 47, 7] (by decide))⟩⟩, ⟨⟨(m.upC 39 0 [35, 55, 7] (by decide)), (m.upC 39 0 [47, 55, 7] (by decide))⟩, ⟨(m.lowC 39 0 [38, 37, 35, 47, 55] (by decide)), ⟨(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)), (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLLRR {f : Assignment} (m : Model f) : RootsRLLLLRR f :=
  ⟨⟨⟨⟨(m.lowC 39 0 [38, 37, 47, 55, 7] (by decide)), (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))⟩, ⟨(m.lowC 39 0 [37, 35, 47, 55, 7] (by decide)), (m.upC 39 1 [38, 37, 35] (by decide))⟩⟩, ⟨⟨(m.upC 39 1 [38, 37, 47] (by decide)), (m.upC 39 1 [38, 37, 55] (by decide))⟩, ⟨(m.upC 39 1 [38, 37, 7] (by decide)), ⟨(m.upC 39 1 [38, 35, 47] (by decide)), (m.upC 39 1 [38, 35, 55] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 39 1 [38, 35, 7] (by decide)), (m.upC 39 1 [38, 47, 55] (by decide))⟩, ⟨(m.upC 39 1 [38, 47, 7] (by decide)), ⟨(m.upC 39 1 [38, 55, 7] (by decide)), (m.upC 39 1 [37, 35, 47] (by decide))⟩⟩⟩, ⟨⟨(m.upC 39 1 [37, 35, 55] (by decide)), (m.upC 39 1 [37, 35, 7] (by decide))⟩, ⟨(m.upC 39 1 [37, 47, 55] (by decide)), ⟨(m.upC 39 1 [37, 47, 7] (by decide)), (m.upC 39 1 [37, 55, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLLR {f : Assignment} (m : Model f) : RootsRLLLLR f :=
  ⟨linkRootsRLLLLRL m, linkRootsRLLLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLL {f : Assignment} (m : Model f) : RootsRLLLL f :=
  ⟨linkRootsRLLLLL m, linkRootsRLLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLRLL {f : Assignment} (m : Model f) : RootsRLLLRLL f :=
  ⟨⟨⟨⟨(m.upC 39 1 [35, 47, 55] (by decide)), (m.upC 39 1 [35, 47, 7] (by decide))⟩, ⟨(m.upC 39 1 [35, 55, 7] (by decide)), (m.upC 39 1 [47, 55, 7] (by decide))⟩⟩, ⟨⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)), (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))⟩, ⟨(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)), ⟨(m.lowC 39 1 [38, 37, 47, 55, 7] (by decide)), (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 39 1 [37, 35, 47, 55, 7] (by decide)), (m.pinC 40 0 (by decide))⟩, ⟨(m.pinC 40 1 (by decide)), (m.upC 40 0 [41, 42] (by decide))⟩⟩, ⟨⟨(m.upC 40 0 [41, 44] (by decide)), (m.upC 40 0 [42, 44] (by decide))⟩, ⟨(m.lowC 40 0 [41, 42, 44, 32, 56, 8] (by decide)), ⟨(m.upC 40 1 [41, 42] (by decide)), (m.upC 40 1 [41, 44] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLRLR {f : Assignment} (m : Model f) : RootsRLLLRLR f :=
  ⟨⟨⟨⟨(m.upC 40 1 [42, 44] (by decide)), (m.lowC 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩, ⟨(m.sepC 41 (by decide)), (m.upC 41 0 [40, 43, 45] (by decide))⟩⟩, ⟨⟨(m.upC 41 0 [40, 43, 33] (by decide)), (m.upC 41 0 [40, 43, 57] (by decide))⟩, ⟨(m.upC 41 0 [40, 43, 9] (by decide)), ⟨(m.upC 41 0 [40, 45, 33] (by decide)), (m.upC 41 0 [40, 45, 57] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 41 0 [40, 45, 9] (by decide)), (m.upC 41 0 [40, 33, 57] (by decide))⟩, ⟨(m.upC 41 0 [40, 33, 9] (by decide)), ⟨(m.upC 41 0 [40, 57, 9] (by decide)), (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩⟩⟩, ⟨⟨(m.upC 41 1 [40, 43, 45] (by decide)), (m.upC 41 1 [40, 43, 33] (by decide))⟩, ⟨(m.upC 41 1 [40, 43, 57] (by decide)), ⟨(m.upC 41 1 [40, 43, 9] (by decide)), (m.upC 41 1 [40, 45, 33] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLRL {f : Assignment} (m : Model f) : RootsRLLLRL f :=
  ⟨linkRootsRLLLRLL m, linkRootsRLLLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLRRL {f : Assignment} (m : Model f) : RootsRLLLRRL f :=
  ⟨⟨⟨⟨(m.upC 41 1 [40, 45, 57] (by decide)), (m.upC 41 1 [40, 45, 9] (by decide))⟩, ⟨(m.upC 41 1 [40, 33, 57] (by decide)), (m.upC 41 1 [40, 33, 9] (by decide))⟩⟩, ⟨⟨(m.upC 41 1 [40, 57, 9] (by decide)), (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩, ⟨(m.sepC 42 (by decide)), ⟨(m.upC 42 0 [43, 40, 46] (by decide)), (m.upC 42 0 [43, 40, 34] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 42 0 [43, 40, 58] (by decide)), (m.upC 42 0 [43, 40, 10] (by decide))⟩, ⟨(m.upC 42 0 [40, 46, 34] (by decide)), (m.upC 42 0 [40, 46, 58] (by decide))⟩⟩, ⟨⟨(m.upC 42 0 [40, 46, 10] (by decide)), (m.upC 42 0 [40, 34, 58] (by decide))⟩, ⟨(m.upC 42 0 [40, 34, 10] (by decide)), ⟨(m.upC 42 0 [40, 58, 10] (by decide)), (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLRRR {f : Assignment} (m : Model f) : RootsRLLLRRR f :=
  ⟨⟨⟨⟨(m.upC 42 1 [43, 40, 46] (by decide)), (m.upC 42 1 [43, 40, 34] (by decide))⟩, ⟨(m.upC 42 1 [43, 40, 58] (by decide)), (m.upC 42 1 [43, 40, 10] (by decide))⟩⟩, ⟨⟨(m.upC 42 1 [40, 46, 34] (by decide)), (m.upC 42 1 [40, 46, 58] (by decide))⟩, ⟨(m.upC 42 1 [40, 46, 10] (by decide)), ⟨(m.upC 42 1 [40, 34, 58] (by decide)), (m.upC 42 1 [40, 34, 10] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 42 1 [40, 58, 10] (by decide)), (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))⟩, ⟨(m.sepC 43 (by decide)), ⟨(m.upC 43 0 [42, 47, 35] (by decide)), (m.upC 43 0 [42, 47, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 0 [42, 47, 11] (by decide)), (m.upC 43 0 [42, 35, 59] (by decide))⟩, ⟨(m.upC 43 0 [42, 35, 11] (by decide)), ⟨(m.upC 43 0 [42, 59, 11] (by decide)), (m.upC 43 0 [41, 47, 35] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLRR {f : Assignment} (m : Model f) : RootsRLLLRR f :=
  ⟨linkRootsRLLLRRL m, linkRootsRLLLRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : RootsRLLLR f :=
  ⟨linkRootsRLLLRL m, linkRootsRLLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : RootsRLLL f :=
  ⟨linkRootsRLLLL m, linkRootsRLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRLLL {f : Assignment} (m : Model f) : RootsRLLRLLL f :=
  ⟨⟨⟨⟨(m.upC 43 0 [41, 47, 59] (by decide)), (m.upC 43 0 [41, 47, 11] (by decide))⟩, ⟨(m.upC 43 0 [41, 35, 59] (by decide)), (m.upC 43 0 [41, 35, 11] (by decide))⟩⟩, ⟨⟨(m.upC 43 0 [41, 59, 11] (by decide)), (m.upC 43 0 [47, 35, 59] (by decide))⟩, ⟨(m.upC 43 0 [47, 35, 11] (by decide)), ⟨(m.upC 43 0 [47, 59, 11] (by decide)), (m.upC 43 0 [35, 59, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 43 0 [42, 41, 47, 35, 59] (by decide)), (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))⟩, ⟨(m.lowC 43 0 [42, 41, 47, 59, 11] (by decide)), (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))⟩⟩, ⟨⟨(m.upC 43 1 [42, 47, 35] (by decide)), (m.upC 43 1 [42, 47, 59] (by decide))⟩, ⟨(m.upC 43 1 [42, 47, 11] (by decide)), ⟨(m.upC 43 1 [42, 35, 59] (by decide)), (m.upC 43 1 [42, 35, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRLLR {f : Assignment} (m : Model f) : RootsRLLRLLR f :=
  ⟨⟨⟨⟨(m.upC 43 1 [42, 59, 11] (by decide)), (m.upC 43 1 [41, 47, 35] (by decide))⟩, ⟨(m.upC 43 1 [41, 47, 59] (by decide)), (m.upC 43 1 [41, 47, 11] (by decide))⟩⟩, ⟨⟨(m.upC 43 1 [41, 35, 59] (by decide)), (m.upC 43 1 [41, 35, 11] (by decide))⟩, ⟨(m.upC 43 1 [41, 59, 11] (by decide)), ⟨(m.upC 43 1 [47, 35, 59] (by decide)), (m.upC 43 1 [47, 35, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 43 1 [47, 59, 11] (by decide)), (m.upC 43 1 [35, 59, 11] (by decide))⟩, ⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)), (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))⟩⟩, ⟨⟨(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)), (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))⟩, ⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)), ⟨(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide)), (m.sepC 44 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRLL {f : Assignment} (m : Model f) : RootsRLLRLL f :=
  ⟨linkRootsRLLRLLL m, linkRootsRLLRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRLRL {f : Assignment} (m : Model f) : RootsRLLRLRL f :=
  ⟨⟨⟨⟨(m.upC 44 0 [45, 46, 40] (by decide)), (m.upC 44 0 [45, 40, 36] (by decide))⟩, ⟨(m.upC 44 0 [45, 40, 60] (by decide)), (m.upC 44 0 [45, 40, 12] (by decide))⟩⟩, ⟨⟨(m.upC 44 0 [46, 40, 36] (by decide)), (m.upC 44 0 [46, 40, 60] (by decide))⟩, ⟨(m.upC 44 0 [46, 40, 12] (by decide)), ⟨(m.upC 44 0 [40, 36, 60] (by decide)), (m.upC 44 0 [40, 36, 12] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 44 0 [40, 60, 12] (by decide)), (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))⟩, ⟨(m.upC 44 1 [45, 46, 40] (by decide)), (m.upC 44 1 [45, 40, 36] (by decide))⟩⟩, ⟨⟨(m.upC 44 1 [45, 40, 60] (by decide)), (m.upC 44 1 [45, 40, 12] (by decide))⟩, ⟨(m.upC 44 1 [46, 40, 36] (by decide)), ⟨(m.upC 44 1 [46, 40, 60] (by decide)), (m.upC 44 1 [46, 40, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRLRR {f : Assignment} (m : Model f) : RootsRLLRLRR f :=
  ⟨⟨⟨⟨(m.upC 44 1 [40, 36, 60] (by decide)), (m.upC 44 1 [40, 36, 12] (by decide))⟩, ⟨(m.upC 44 1 [40, 60, 12] (by decide)), (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))⟩⟩, ⟨⟨(m.sepC 45 (by decide)), (m.upC 45 0 [44, 47, 37] (by decide))⟩, ⟨(m.upC 45 0 [44, 47, 61] (by decide)), ⟨(m.upC 45 0 [44, 47, 13] (by decide)), (m.upC 45 0 [44, 37, 61] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 45 0 [44, 37, 13] (by decide)), (m.upC 45 0 [44, 61, 13] (by decide))⟩, ⟨(m.upC 45 0 [47, 41, 37] (by decide)), ⟨(m.upC 45 0 [47, 41, 61] (by decide)), (m.upC 45 0 [47, 41, 13] (by decide))⟩⟩⟩, ⟨⟨(m.upC 45 0 [47, 37, 61] (by decide)), (m.upC 45 0 [47, 37, 13] (by decide))⟩, ⟨(m.upC 45 0 [47, 61, 13] (by decide)), ⟨(m.upC 45 0 [41, 37, 61] (by decide)), (m.upC 45 0 [41, 37, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRLR {f : Assignment} (m : Model f) : RootsRLLRLR f :=
  ⟨linkRootsRLLRLRL m, linkRootsRLLRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : RootsRLLRL f :=
  ⟨linkRootsRLLRLL m, linkRootsRLLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRRLL {f : Assignment} (m : Model f) : RootsRLLRRLL f :=
  ⟨⟨⟨⟨(m.upC 45 0 [41, 61, 13] (by decide)), (m.upC 45 0 [37, 61, 13] (by decide))⟩, ⟨(m.lowC 45 0 [44, 47, 41, 37, 61] (by decide)), (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))⟩⟩, ⟨⟨(m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)), (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))⟩, ⟨(m.lowC 45 0 [47, 41, 37, 61, 13] (by decide)), ⟨(m.upC 45 1 [44, 47, 37] (by decide)), (m.upC 45 1 [44, 47, 61] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 45 1 [44, 47, 13] (by decide)), (m.upC 45 1 [44, 37, 61] (by decide))⟩, ⟨(m.upC 45 1 [44, 37, 13] (by decide)), (m.upC 45 1 [44, 61, 13] (by decide))⟩⟩, ⟨⟨(m.upC 45 1 [47, 41, 37] (by decide)), (m.upC 45 1 [47, 41, 61] (by decide))⟩, ⟨(m.upC 45 1 [47, 41, 13] (by decide)), ⟨(m.upC 45 1 [47, 37, 61] (by decide)), (m.upC 45 1 [47, 37, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRRLR {f : Assignment} (m : Model f) : RootsRLLRRLR f :=
  ⟨⟨⟨⟨(m.upC 45 1 [47, 61, 13] (by decide)), (m.upC 45 1 [41, 37, 61] (by decide))⟩, ⟨(m.upC 45 1 [41, 37, 13] (by decide)), (m.upC 45 1 [41, 61, 13] (by decide))⟩⟩, ⟨⟨(m.upC 45 1 [37, 61, 13] (by decide)), (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))⟩, ⟨(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide)), ⟨(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)), (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)), (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))⟩, ⟨(m.sepC 46 (by decide)), ⟨(m.upC 46 0 [47, 44, 38] (by decide)), (m.upC 46 0 [47, 44, 62] (by decide))⟩⟩⟩, ⟨⟨(m.upC 46 0 [47, 44, 14] (by decide)), (m.upC 46 0 [47, 42, 38] (by decide))⟩, ⟨(m.upC 46 0 [47, 42, 62] (by decide)), ⟨(m.upC 46 0 [47, 42, 14] (by decide)), (m.upC 46 0 [47, 38, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRRL {f : Assignment} (m : Model f) : RootsRLLRRL f :=
  ⟨linkRootsRLLRRLL m, linkRootsRLLRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRRRL {f : Assignment} (m : Model f) : RootsRLLRRRL f :=
  ⟨⟨⟨⟨(m.upC 46 0 [47, 38, 14] (by decide)), (m.upC 46 0 [47, 62, 14] (by decide))⟩, ⟨(m.upC 46 0 [44, 38, 62] (by decide)), (m.upC 46 0 [44, 38, 14] (by decide))⟩⟩, ⟨⟨(m.upC 46 0 [44, 62, 14] (by decide)), (m.upC 46 0 [42, 38, 62] (by decide))⟩, ⟨(m.upC 46 0 [42, 38, 14] (by decide)), ⟨(m.upC 46 0 [42, 62, 14] (by decide)), (m.upC 46 0 [38, 62, 14] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 46 0 [47, 44, 42, 38, 62] (by decide)), (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩, ⟨(m.lowC 46 0 [47, 44, 42, 62, 14] (by decide)), (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))⟩⟩, ⟨⟨(m.upC 46 1 [47, 44, 38] (by decide)), (m.upC 46 1 [47, 44, 62] (by decide))⟩, ⟨(m.upC 46 1 [47, 44, 14] (by decide)), ⟨(m.upC 46 1 [47, 42, 38] (by decide)), (m.upC 46 1 [47, 42, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRRRR {f : Assignment} (m : Model f) : RootsRLLRRRR f :=
  ⟨⟨⟨⟨(m.upC 46 1 [47, 42, 14] (by decide)), (m.upC 46 1 [47, 38, 62] (by decide))⟩, ⟨(m.upC 46 1 [47, 38, 14] (by decide)), (m.upC 46 1 [47, 62, 14] (by decide))⟩⟩, ⟨⟨(m.upC 46 1 [44, 38, 62] (by decide)), (m.upC 46 1 [44, 38, 14] (by decide))⟩, ⟨(m.upC 46 1 [44, 62, 14] (by decide)), ⟨(m.upC 46 1 [42, 38, 62] (by decide)), (m.upC 46 1 [42, 38, 14] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 46 1 [42, 62, 14] (by decide)), (m.upC 46 1 [38, 62, 14] (by decide))⟩, ⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)), ⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)), (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)), (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))⟩, ⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)), ⟨(m.sepC 47 (by decide)), (m.upC 47 0 [46, 45, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRRR {f : Assignment} (m : Model f) : RootsRLLRRR f :=
  ⟨linkRootsRLLRRRL m, linkRootsRLLRRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : RootsRLLRR f :=
  ⟨linkRootsRLLRRL m, linkRootsRLLRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : RootsRLLR f :=
  ⟨linkRootsRLLRL m, linkRootsRLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : RootsRLL f :=
  ⟨linkRootsRLLL m, linkRootsRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLLLL {f : Assignment} (m : Model f) : RootsRLRLLLL f :=
  ⟨⟨⟨⟨(m.upC 47 0 [46, 45, 39] (by decide)), (m.upC 47 0 [46, 45, 63] (by decide))⟩, ⟨(m.upC 47 0 [46, 45, 15] (by decide)), (m.upC 47 0 [46, 43, 63] (by decide))⟩⟩, ⟨⟨(m.upC 47 0 [46, 43, 15] (by decide)), (m.upC 47 0 [45, 43, 63] (by decide))⟩, ⟨(m.upC 47 0 [45, 43, 15] (by decide)), ⟨(m.upC 47 0 [43, 39, 15] (by decide)), (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 47 0 [46, 45, 43, 39, 15] (by decide)), (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩, ⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)), (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩⟩, ⟨⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)), (m.upC 47 1 [46, 45, 43] (by decide))⟩, ⟨(m.upC 47 1 [46, 45, 39] (by decide)), ⟨(m.upC 47 1 [46, 45, 63] (by decide)), (m.upC 47 1 [46, 45, 15] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLLLR {f : Assignment} (m : Model f) : RootsRLRLLLR f :=
  ⟨⟨⟨⟨(m.upC 47 1 [46, 43, 39] (by decide)), (m.upC 47 1 [46, 43, 63] (by decide))⟩, ⟨(m.upC 47 1 [46, 43, 15] (by decide)), (m.upC 47 1 [46, 39, 63] (by decide))⟩⟩, ⟨⟨(m.upC 47 1 [46, 39, 15] (by decide)), (m.upC 47 1 [46, 63, 15] (by decide))⟩, ⟨(m.upC 47 1 [45, 43, 39] (by decide)), ⟨(m.upC 47 1 [45, 43, 63] (by decide)), (m.upC 47 1 [45, 43, 15] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 47 1 [45, 39, 63] (by decide)), (m.upC 47 1 [45, 39, 15] (by decide))⟩, ⟨(m.upC 47 1 [45, 63, 15] (by decide)), (m.upC 47 1 [43, 39, 63] (by decide))⟩⟩, ⟨⟨(m.upC 47 1 [43, 39, 15] (by decide)), (m.upC 47 1 [43, 63, 15] (by decide))⟩, ⟨(m.upC 47 1 [39, 63, 15] (by decide)), ⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)), (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLLL {f : Assignment} (m : Model f) : RootsRLRLLL f :=
  ⟨linkRootsRLRLLLL m, linkRootsRLRLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLLRL {f : Assignment} (m : Model f) : RootsRLRLLRL f :=
  ⟨⟨⟨⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)), (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩, ⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)), (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩⟩, ⟨⟨(m.pinC 48 0 (by decide)), (m.pinC 48 1 (by decide))⟩, ⟨(m.upC 48 0 [49, 50] (by decide)), ⟨(m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)), (m.upC 48 1 [49, 50] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)), (m.sepC 49 (by decide))⟩, ⟨(m.upC 49 0 [48, 51, 53] (by decide)), (m.upC 49 0 [48, 51, 57] (by decide))⟩⟩, ⟨⟨(m.upC 49 0 [48, 51, 33] (by decide)), (m.upC 49 0 [48, 51, 17] (by decide))⟩, ⟨(m.upC 49 0 [48, 53, 57] (by decide)), ⟨(m.upC 49 0 [48, 53, 33] (by decide)), (m.upC 49 0 [48, 53, 17] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLLRR {f : Assignment} (m : Model f) : RootsRLRLLRR f :=
  ⟨⟨⟨⟨(m.upC 49 0 [48, 57, 33] (by decide)), (m.upC 49 0 [48, 57, 17] (by decide))⟩, ⟨(m.upC 49 0 [48, 33, 17] (by decide)), (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩, ⟨⟨(m.upC 49 1 [48, 51, 53] (by decide)), (m.upC 49 1 [48, 51, 57] (by decide))⟩, ⟨(m.upC 49 1 [48, 51, 33] (by decide)), ⟨(m.upC 49 1 [48, 51, 17] (by decide)), (m.upC 49 1 [48, 53, 57] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 49 1 [48, 53, 33] (by decide)), (m.upC 49 1 [48, 53, 17] (by decide))⟩, ⟨(m.upC 49 1 [48, 57, 33] (by decide)), ⟨(m.upC 49 1 [48, 57, 17] (by decide)), (m.upC 49 1 [48, 33, 17] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)), (m.sepC 50 (by decide))⟩, ⟨(m.upC 50 0 [51, 48, 54] (by decide)), ⟨(m.upC 50 0 [51, 48, 58] (by decide)), (m.upC 50 0 [51, 48, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLLR {f : Assignment} (m : Model f) : RootsRLRLLR f :=
  ⟨linkRootsRLRLLRL m, linkRootsRLRLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : RootsRLRLL f :=
  ⟨linkRootsRLRLLL m, linkRootsRLRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLRLL {f : Assignment} (m : Model f) : RootsRLRLRLL f :=
  ⟨⟨⟨⟨(m.upC 50 0 [51, 48, 18] (by decide)), (m.upC 50 0 [48, 54, 58] (by decide))⟩, ⟨(m.upC 50 0 [48, 54, 34] (by decide)), (m.upC 50 0 [48, 54, 18] (by decide))⟩⟩, ⟨⟨(m.upC 50 0 [48, 58, 34] (by decide)), (m.upC 50 0 [48, 58, 18] (by decide))⟩, ⟨(m.upC 50 0 [48, 34, 18] (by decide)), ⟨(m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)), (m.upC 50 1 [51, 48, 54] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 50 1 [51, 48, 58] (by decide)), (m.upC 50 1 [51, 48, 34] (by decide))⟩, ⟨(m.upC 50 1 [51, 48, 18] (by decide)), (m.upC 50 1 [48, 54, 58] (by decide))⟩⟩, ⟨⟨(m.upC 50 1 [48, 54, 34] (by decide)), (m.upC 50 1 [48, 54, 18] (by decide))⟩, ⟨(m.upC 50 1 [48, 58, 34] (by decide)), ⟨(m.upC 50 1 [48, 58, 18] (by decide)), (m.upC 50 1 [48, 34, 18] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLRLR {f : Assignment} (m : Model f) : RootsRLRLRLR f :=
  ⟨⟨⟨⟨(m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)), (m.sepC 51 (by decide))⟩, ⟨(m.upC 51 0 [50, 55, 59] (by decide)), (m.upC 51 0 [50, 55, 35] (by decide))⟩⟩, ⟨⟨(m.upC 51 0 [50, 55, 19] (by decide)), (m.upC 51 0 [50, 59, 35] (by decide))⟩, ⟨(m.upC 51 0 [50, 59, 19] (by decide)), ⟨(m.upC 51 0 [50, 35, 19] (by decide)), (m.upC 51 0 [49, 55, 59] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 51 0 [49, 55, 35] (by decide)), (m.upC 51 0 [49, 55, 19] (by decide))⟩, ⟨(m.upC 51 0 [49, 59, 35] (by decide)), ⟨(m.upC 51 0 [49, 59, 19] (by decide)), (m.upC 51 0 [49, 35, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 0 [55, 59, 35] (by decide)), (m.upC 51 0 [55, 59, 19] (by decide))⟩, ⟨(m.upC 51 0 [55, 35, 19] (by decide)), ⟨(m.upC 51 0 [59, 35, 19] (by decide)), (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLRL {f : Assignment} (m : Model f) : RootsRLRLRL f :=
  ⟨linkRootsRLRLRLL m, linkRootsRLRLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLRRL {f : Assignment} (m : Model f) : RootsRLRLRRL f :=
  ⟨⟨⟨⟨(m.lowC 51 0 [50, 49, 55, 59, 19] (by decide)), (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))⟩, ⟨(m.lowC 51 0 [50, 49, 59, 35, 19] (by decide)), (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))⟩⟩, ⟨⟨(m.lowC 51 0 [49, 55, 59, 35, 19] (by decide)), (m.upC 51 1 [50, 55, 59] (by decide))⟩, ⟨(m.upC 51 1 [50, 55, 35] (by decide)), ⟨(m.upC 51 1 [50, 55, 19] (by decide)), (m.upC 51 1 [50, 59, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 51 1 [50, 59, 19] (by decide)), (m.upC 51 1 [50, 35, 19] (by decide))⟩, ⟨(m.upC 51 1 [49, 55, 59] (by decide)), (m.upC 51 1 [49, 55, 35] (by decide))⟩⟩, ⟨⟨(m.upC 51 1 [49, 55, 19] (by decide)), (m.upC 51 1 [49, 59, 35] (by decide))⟩, ⟨(m.upC 51 1 [49, 59, 19] (by decide)), ⟨(m.upC 51 1 [49, 35, 19] (by decide)), (m.upC 51 1 [55, 35, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLRRR {f : Assignment} (m : Model f) : RootsRLRLRRR f :=
  ⟨⟨⟨⟨(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)), (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))⟩, ⟨(m.sepC 53 (by decide)), (m.upC 53 0 [55, 49, 61] (by decide))⟩⟩, ⟨⟨(m.upC 53 0 [55, 49, 37] (by decide)), (m.upC 53 0 [55, 49, 21] (by decide))⟩, ⟨(m.upC 53 0 [55, 61, 37] (by decide)), ⟨(m.upC 53 0 [55, 61, 21] (by decide)), (m.upC 53 0 [55, 37, 21] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 53 0 [49, 61, 37] (by decide)), (m.upC 53 0 [49, 37, 21] (by decide))⟩, ⟨(m.upC 53 0 [61, 37, 21] (by decide)), ⟨(m.lowC 53 0 [52, 55, 49, 61, 37] (by decide)), (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide)), (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))⟩, ⟨(m.upC 53 1 [55, 49, 61] (by decide)), ⟨(m.upC 53 1 [55, 49, 37] (by decide)), (m.upC 53 1 [55, 49, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLRR {f : Assignment} (m : Model f) : RootsRLRLRR f :=
  ⟨linkRootsRLRLRRL m, linkRootsRLRLRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : RootsRLRLR f :=
  ⟨linkRootsRLRLRL m, linkRootsRLRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : RootsRLRL f :=
  ⟨linkRootsRLRLL m, linkRootsRLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRLLL {f : Assignment} (m : Model f) : RootsRLRRLLL f :=
  ⟨⟨⟨⟨(m.upC 53 1 [55, 61, 37] (by decide)), (m.upC 53 1 [55, 61, 21] (by decide))⟩, ⟨(m.upC 53 1 [55, 37, 21] (by decide)), (m.upC 53 1 [49, 61, 37] (by decide))⟩⟩, ⟨⟨(m.upC 53 1 [49, 61, 21] (by decide)), (m.upC 53 1 [49, 37, 21] (by decide))⟩, ⟨(m.upC 53 1 [61, 37, 21] (by decide)), ⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)), (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)), (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩, ⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)), (m.sepC 54 (by decide))⟩⟩, ⟨⟨(m.upC 54 0 [55, 50, 62] (by decide)), (m.upC 54 0 [55, 50, 38] (by decide))⟩, ⟨(m.upC 54 0 [55, 50, 22] (by decide)), ⟨(m.upC 54 0 [55, 62, 38] (by decide)), (m.upC 54 0 [55, 62, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRLLR {f : Assignment} (m : Model f) : RootsRLRRLLR f :=
  ⟨⟨⟨⟨(m.upC 54 0 [55, 38, 22] (by decide)), (m.upC 54 0 [50, 62, 38] (by decide))⟩, ⟨(m.upC 54 0 [50, 62, 22] (by decide)), (m.upC 54 0 [50, 38, 22] (by decide))⟩⟩, ⟨⟨(m.upC 54 0 [62, 38, 22] (by decide)), (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))⟩, ⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)), ⟨(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)), (m.upC 54 1 [55, 50, 62] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 54 1 [55, 50, 38] (by decide)), (m.upC 54 1 [55, 50, 22] (by decide))⟩, ⟨(m.upC 54 1 [55, 62, 38] (by decide)), (m.upC 54 1 [55, 62, 22] (by decide))⟩⟩, ⟨⟨(m.upC 54 1 [55, 38, 22] (by decide)), (m.upC 54 1 [50, 62, 38] (by decide))⟩, ⟨(m.upC 54 1 [50, 62, 22] (by decide)), ⟨(m.upC 54 1 [50, 38, 22] (by decide)), (m.upC 54 1 [62, 38, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRLL {f : Assignment} (m : Model f) : RootsRLRRLL f :=
  ⟨linkRootsRLRRLLL m, linkRootsRLRRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRLRL {f : Assignment} (m : Model f) : RootsRLRRLRL f :=
  ⟨⟨⟨⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)), (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))⟩, ⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)), (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))⟩⟩, ⟨⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)), (m.sepC 55 (by decide))⟩, ⟨(m.upC 55 0 [54, 53, 51] (by decide)), ⟨(m.upC 55 0 [54, 53, 39] (by decide)), (m.upC 55 0 [54, 53, 23] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 55 0 [54, 51, 63] (by decide)), (m.upC 55 0 [54, 51, 39] (by decide))⟩, ⟨(m.upC 55 0 [54, 51, 23] (by decide)), (m.upC 55 0 [54, 63, 23] (by decide))⟩⟩, ⟨⟨(m.upC 55 0 [53, 51, 39] (by decide)), (m.upC 55 0 [53, 51, 23] (by decide))⟩, ⟨(m.upC 55 0 [53, 63, 23] (by decide)), ⟨(m.upC 55 0 [53, 39, 23] (by decide)), (m.upC 55 0 [51, 63, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRLRR {f : Assignment} (m : Model f) : RootsRLRRLRR f :=
  ⟨⟨⟨⟨(m.upC 55 0 [51, 39, 23] (by decide)), (m.upC 55 0 [63, 39, 23] (by decide))⟩, ⟨(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)), (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩⟩, ⟨⟨(m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)), (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩, ⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)), ⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)), (m.upC 55 1 [54, 53, 63] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 55 1 [54, 53, 39] (by decide)), (m.upC 55 1 [54, 53, 23] (by decide))⟩, ⟨(m.upC 55 1 [54, 51, 63] (by decide)), ⟨(m.upC 55 1 [54, 51, 39] (by decide)), (m.upC 55 1 [54, 51, 23] (by decide))⟩⟩⟩, ⟨⟨(m.upC 55 1 [54, 63, 39] (by decide)), (m.upC 55 1 [54, 63, 23] (by decide))⟩, ⟨(m.upC 55 1 [54, 39, 23] (by decide)), ⟨(m.upC 55 1 [53, 51, 63] (by decide)), (m.upC 55 1 [53, 51, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRLR {f : Assignment} (m : Model f) : RootsRLRRLR f :=
  ⟨linkRootsRLRRLRL m, linkRootsRLRRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : RootsRLRRL f :=
  ⟨linkRootsRLRRLL m, linkRootsRLRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRRLL {f : Assignment} (m : Model f) : RootsRLRRRLL f :=
  ⟨⟨⟨⟨(m.upC 55 1 [53, 51, 23] (by decide)), (m.upC 55 1 [53, 63, 39] (by decide))⟩, ⟨(m.upC 55 1 [53, 63, 23] (by decide)), (m.upC 55 1 [53, 39, 23] (by decide))⟩⟩, ⟨⟨(m.upC 55 1 [51, 63, 39] (by decide)), (m.upC 55 1 [51, 63, 23] (by decide))⟩, ⟨(m.upC 55 1 [51, 39, 23] (by decide)), ⟨(m.upC 55 1 [63, 39, 23] (by decide)), (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)), (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩, ⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)), (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩⟩, ⟨⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)), (m.sepC 57 (by decide))⟩, ⟨(m.upC 57 0 [59, 61, 49] (by decide)), ⟨(m.upC 57 0 [59, 61, 41] (by decide)), (m.upC 57 0 [59, 61, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRRLR {f : Assignment} (m : Model f) : RootsRLRRRLR f :=
  ⟨⟨⟨⟨(m.upC 57 0 [59, 49, 41] (by decide)), (m.upC 57 0 [59, 49, 25] (by decide))⟩, ⟨(m.upC 57 0 [59, 41, 25] (by decide)), (m.upC 57 0 [61, 49, 25] (by decide))⟩⟩, ⟨⟨(m.upC 57 0 [61, 41, 25] (by decide)), (m.upC 57 0 [49, 41, 25] (by decide))⟩, ⟨(m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)), ⟨(m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)), (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 57 0 [56, 59, 49, 41, 25] (by decide)), (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))⟩, ⟨(m.upC 57 1 [59, 61, 49] (by decide)), ⟨(m.upC 57 1 [59, 61, 41] (by decide)), (m.upC 57 1 [59, 61, 25] (by decide))⟩⟩⟩, ⟨⟨(m.upC 57 1 [59, 49, 41] (by decide)), (m.upC 57 1 [59, 49, 25] (by decide))⟩, ⟨(m.upC 57 1 [59, 41, 25] (by decide)), ⟨(m.upC 57 1 [61, 49, 41] (by decide)), (m.upC 57 1 [61, 49, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRRL {f : Assignment} (m : Model f) : RootsRLRRRL f :=
  ⟨linkRootsRLRRRLL m, linkRootsRLRRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRRRL {f : Assignment} (m : Model f) : RootsRLRRRRL f :=
  ⟨⟨⟨⟨(m.upC 57 1 [61, 41, 25] (by decide)), (m.upC 57 1 [49, 41, 25] (by decide))⟩, ⟨(m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)), (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))⟩⟩, ⟨⟨(m.lowC 57 1 [56, 59, 61, 41, 25] (by decide)), (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))⟩, ⟨(m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)), ⟨(m.sepC 58 (by decide)), (m.upC 58 0 [59, 62, 50] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 58 0 [59, 62, 42] (by decide)), (m.upC 58 0 [59, 62, 26] (by decide))⟩, ⟨(m.upC 58 0 [59, 50, 42] (by decide)), (m.upC 58 0 [59, 50, 26] (by decide))⟩⟩, ⟨⟨(m.upC 58 0 [59, 42, 26] (by decide)), (m.upC 58 0 [62, 50, 42] (by decide))⟩, ⟨(m.upC 58 0 [62, 50, 26] (by decide)), ⟨(m.upC 58 0 [62, 42, 26] (by decide)), (m.upC 58 0 [50, 42, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRRRR {f : Assignment} (m : Model f) : RootsRLRRRRR f :=
  ⟨⟨⟨⟨(m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)), (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))⟩, ⟨(m.lowC 58 0 [59, 56, 50, 42, 26] (by decide)), (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))⟩⟩, ⟨⟨(m.upC 58 1 [59, 62, 50] (by decide)), (m.upC 58 1 [59, 62, 42] (by decide))⟩, ⟨(m.upC 58 1 [59, 62, 26] (by decide)), ⟨(m.upC 58 1 [59, 50, 42] (by decide)), (m.upC 58 1 [59, 50, 26] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 58 1 [59, 42, 26] (by decide)), (m.upC 58 1 [62, 50, 42] (by decide))⟩, ⟨(m.upC 58 1 [62, 50, 26] (by decide)), ⟨(m.upC 58 1 [62, 42, 26] (by decide)), (m.upC 58 1 [50, 42, 26] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)), (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))⟩, ⟨(m.lowC 58 1 [59, 56, 62, 42, 26] (by decide)), ⟨(m.lowC 58 1 [59, 56, 50, 42, 26] (by decide)), (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRRR {f : Assignment} (m : Model f) : RootsRLRRRR f :=
  ⟨linkRootsRLRRRRL m, linkRootsRLRRRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : RootsRLRRR f :=
  ⟨linkRootsRLRRRL m, linkRootsRLRRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRR {f : Assignment} (m : Model f) : RootsRLRR f :=
  ⟨linkRootsRLRRL m, linkRootsRLRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLR {f : Assignment} (m : Model f) : RootsRLR f :=
  ⟨linkRootsRLRL m, linkRootsRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRL {f : Assignment} (m : Model f) : RootsRL f :=
  ⟨linkRootsRLL m, linkRootsRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLLLL {f : Assignment} (m : Model f) : RootsRRLLLLL f :=
  ⟨⟨⟨⟨(m.sepC 59 (by decide)), (m.upC 59 0 [58, 57, 63] (by decide))⟩, ⟨(m.upC 59 0 [58, 57, 51] (by decide)), (m.upC 59 0 [58, 57, 43] (by decide))⟩⟩, ⟨⟨(m.upC 59 0 [58, 57, 27] (by decide)), (m.upC 59 0 [58, 63, 51] (by decide))⟩, ⟨(m.upC 59 0 [58, 63, 43] (by decide)), ⟨(m.upC 59 0 [58, 51, 43] (by decide)), (m.upC 59 0 [58, 51, 27] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 59 0 [58, 43, 27] (by decide)), (m.upC 59 0 [57, 63, 51] (by decide))⟩, ⟨(m.upC 59 0 [57, 63, 43] (by decide)), (m.upC 59 0 [57, 51, 43] (by decide))⟩⟩, ⟨⟨(m.upC 59 0 [57, 51, 27] (by decide)), (m.upC 59 0 [57, 43, 27] (by decide))⟩, ⟨(m.upC 59 0 [63, 51, 43] (by decide)), ⟨(m.upC 59 0 [63, 51, 27] (by decide)), (m.upC 59 0 [63, 43, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLLLR {f : Assignment} (m : Model f) : RootsRRLLLLR f :=
  ⟨⟨⟨⟨(m.upC 59 0 [51, 43, 27] (by decide)), (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩, ⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)), (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩⟩, ⟨⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)), (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩, ⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)), ⟨(m.upC 59 1 [58, 57, 63] (by decide)), (m.upC 59 1 [58, 57, 43] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 59 1 [58, 57, 27] (by decide)), (m.upC 59 1 [58, 63, 51] (by decide))⟩, ⟨(m.upC 59 1 [58, 63, 43] (by decide)), (m.upC 59 1 [58, 63, 27] (by decide))⟩⟩, ⟨⟨(m.upC 59 1 [58, 51, 27] (by decide)), (m.upC 59 1 [58, 43, 27] (by decide))⟩, ⟨(m.upC 59 1 [57, 63, 51] (by decide)), ⟨(m.upC 59 1 [57, 63, 43] (by decide)), (m.upC 59 1 [57, 63, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLLL {f : Assignment} (m : Model f) : RootsRRLLLL f :=
  ⟨linkRootsRRLLLLL m, linkRootsRRLLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLLRL {f : Assignment} (m : Model f) : RootsRRLLLRL f :=
  ⟨⟨⟨⟨(m.upC 59 1 [57, 51, 43] (by decide)), (m.upC 59 1 [57, 51, 27] (by decide))⟩, ⟨(m.upC 59 1 [57, 43, 27] (by decide)), (m.upC 59 1 [63, 51, 43] (by decide))⟩⟩, ⟨⟨(m.upC 59 1 [63, 51, 27] (by decide)), (m.upC 59 1 [63, 43, 27] (by decide))⟩, ⟨(m.upC 59 1 [51, 43, 27] (by decide)), ⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)), (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)), (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩, ⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)), (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩⟩, ⟨⟨(m.sepC 60 (by decide)), (m.upC 60 0 [61, 62, 44] (by decide))⟩, ⟨(m.upC 60 0 [61, 62, 28] (by decide)), ⟨(m.upC 60 0 [61, 44, 28] (by decide)), (m.upC 60 0 [62, 44, 28] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLLRR {f : Assignment} (m : Model f) : RootsRRLLLRR f :=
  ⟨⟨⟨⟨(m.lowC 60 0 [61, 62, 56, 52, 44] (by decide)), (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))⟩, ⟨(m.lowC 60 0 [61, 56, 52, 44, 28] (by decide)), (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))⟩⟩, ⟨⟨(m.upC 60 1 [61, 62, 44] (by decide)), (m.upC 60 1 [61, 62, 28] (by decide))⟩, ⟨(m.upC 60 1 [61, 44, 28] (by decide)), ⟨(m.upC 60 1 [62, 44, 28] (by decide)), (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 60 1 [61, 62, 56, 52, 28] (by decide)), (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))⟩, ⟨(m.lowC 60 1 [62, 56, 52, 44, 28] (by decide)), ⟨(m.sepC 61 (by decide)), (m.upC 61 0 [60, 63, 57] (by decide))⟩⟩⟩, ⟨⟨(m.upC 61 0 [60, 63, 53] (by decide)), (m.upC 61 0 [60, 63, 29] (by decide))⟩, ⟨(m.upC 61 0 [60, 57, 53] (by decide)), ⟨(m.upC 61 0 [60, 57, 45] (by decide)), (m.upC 61 0 [60, 57, 29] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLLR {f : Assignment} (m : Model f) : RootsRRLLLR f :=
  ⟨linkRootsRRLLLRL m, linkRootsRRLLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLL {f : Assignment} (m : Model f) : RootsRRLLL f :=
  ⟨linkRootsRRLLLL m, linkRootsRRLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLRLL {f : Assignment} (m : Model f) : RootsRRLLRLL f :=
  ⟨⟨⟨⟨(m.upC 61 0 [60, 53, 45] (by decide)), (m.upC 61 0 [60, 53, 29] (by decide))⟩, ⟨(m.upC 61 0 [60, 45, 29] (by decide)), (m.upC 61 0 [63, 57, 53] (by decide))⟩⟩, ⟨⟨(m.upC 61 0 [63, 57, 45] (by decide)), (m.upC 61 0 [63, 53, 45] (by decide))⟩, ⟨(m.upC 61 0 [63, 53, 29] (by decide)), ⟨(m.upC 61 0 [57, 53, 45] (by decide)), (m.upC 61 0 [57, 53, 29] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 61 0 [57, 45, 29] (by decide)), (m.upC 61 0 [53, 45, 29] (by decide))⟩, ⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)), (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩⟩, ⟨⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)), (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩, ⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)), ⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)), (m.upC 61 1 [60, 63, 57] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLRLR {f : Assignment} (m : Model f) : RootsRRLLRLR f :=
  ⟨⟨⟨⟨(m.upC 61 1 [60, 63, 53] (by decide)), (m.upC 61 1 [60, 63, 45] (by decide))⟩, ⟨(m.upC 61 1 [60, 63, 29] (by decide)), (m.upC 61 1 [60, 57, 53] (by decide))⟩⟩, ⟨⟨(m.upC 61 1 [60, 57, 45] (by decide)), (m.upC 61 1 [60, 57, 29] (by decide))⟩, ⟨(m.upC 61 1 [60, 53, 45] (by decide)), ⟨(m.upC 61 1 [60, 53, 29] (by decide)), (m.upC 61 1 [60, 45, 29] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 61 1 [63, 57, 53] (by decide)), (m.upC 61 1 [63, 57, 45] (by decide))⟩, ⟨(m.upC 61 1 [63, 57, 29] (by decide)), ⟨(m.upC 61 1 [63, 53, 45] (by decide)), (m.upC 61 1 [63, 53, 29] (by decide))⟩⟩⟩, ⟨⟨(m.upC 61 1 [63, 45, 29] (by decide)), (m.upC 61 1 [57, 53, 45] (by decide))⟩, ⟨(m.upC 61 1 [57, 53, 29] (by decide)), ⟨(m.upC 61 1 [57, 45, 29] (by decide)), (m.upC 61 1 [53, 45, 29] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLRL {f : Assignment} (m : Model f) : RootsRRLLRL f :=
  ⟨linkRootsRRLLRLL m, linkRootsRRLLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLRRL {f : Assignment} (m : Model f) : RootsRRLLRRL f :=
  ⟨⟨⟨⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)), (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))⟩, ⟨(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide)), (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))⟩⟩, ⟨⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)), (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩, ⟨(m.sepC 62 (by decide)), ⟨(m.upC 62 0 [63, 58, 54] (by decide)), (m.upC 62 0 [63, 58, 46] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 62 0 [63, 58, 30] (by decide)), (m.upC 62 0 [63, 54, 46] (by decide))⟩, ⟨(m.upC 62 0 [63, 54, 30] (by decide)), (m.upC 62 0 [60, 58, 54] (by decide))⟩⟩, ⟨⟨(m.upC 62 0 [60, 58, 46] (by decide)), (m.upC 62 0 [60, 58, 30] (by decide))⟩, ⟨(m.upC 62 0 [60, 54, 46] (by decide)), ⟨(m.upC 62 0 [60, 54, 30] (by decide)), (m.upC 62 0 [60, 46, 30] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLRRR {f : Assignment} (m : Model f) : RootsRRLLRRR f :=
  ⟨⟨⟨⟨(m.upC 62 0 [58, 54, 46] (by decide)), (m.upC 62 0 [58, 54, 30] (by decide))⟩, ⟨(m.upC 62 0 [58, 46, 30] (by decide)), (m.upC 62 0 [54, 46, 30] (by decide))⟩⟩, ⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)), (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩, ⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)), ⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)), (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide)), (m.upC 62 1 [63, 60, 58] (by decide))⟩, ⟨(m.upC 62 1 [63, 60, 54] (by decide)), ⟨(m.upC 62 1 [63, 60, 46] (by decide)), (m.upC 62 1 [63, 60, 30] (by decide))⟩⟩⟩, ⟨⟨(m.upC 62 1 [63, 58, 54] (by decide)), (m.upC 62 1 [63, 58, 46] (by decide))⟩, ⟨(m.upC 62 1 [63, 58, 30] (by decide)), ⟨(m.upC 62 1 [63, 54, 46] (by decide)), (m.upC 62 1 [63, 54, 30] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLRR {f : Assignment} (m : Model f) : RootsRRLLRR f :=
  ⟨linkRootsRRLLRRL m, linkRootsRRLLRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : RootsRRLLR f :=
  ⟨linkRootsRRLLRL m, linkRootsRRLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : RootsRRLL f :=
  ⟨linkRootsRRLLL m, linkRootsRRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRLLL {f : Assignment} (m : Model f) : RootsRRLRLLL f :=
  ⟨⟨⟨⟨(m.upC 62 1 [63, 46, 30] (by decide)), (m.upC 62 1 [60, 58, 54] (by decide))⟩, ⟨(m.upC 62 1 [60, 58, 46] (by decide)), (m.upC 62 1 [60, 58, 30] (by decide))⟩⟩, ⟨⟨(m.upC 62 1 [60, 54, 46] (by decide)), (m.upC 62 1 [60, 54, 30] (by decide))⟩, ⟨(m.upC 62 1 [60, 46, 30] (by decide)), ⟨(m.upC 62 1 [58, 54, 46] (by decide)), (m.upC 62 1 [58, 54, 30] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 62 1 [58, 46, 30] (by decide)), (m.upC 62 1 [54, 46, 30] (by decide))⟩, ⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)), (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩⟩, ⟨⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)), (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))⟩, ⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)), ⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)), (m.sepC 63 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRLLR {f : Assignment} (m : Model f) : RootsRRLRLLR f :=
  ⟨⟨⟨⟨(m.upC 63 0 [62, 61, 59] (by decide)), (m.upC 63 0 [62, 61, 55] (by decide))⟩, ⟨(m.upC 63 0 [62, 61, 47] (by decide)), (m.upC 63 0 [62, 61, 31] (by decide))⟩⟩, ⟨⟨(m.upC 63 0 [62, 59, 55] (by decide)), (m.upC 63 0 [62, 59, 47] (by decide))⟩, ⟨(m.upC 63 0 [62, 59, 31] (by decide)), ⟨(m.upC 63 0 [62, 55, 47] (by decide)), (m.upC 63 0 [62, 55, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 63 0 [62, 47, 31] (by decide)), (m.upC 63 0 [61, 59, 55] (by decide))⟩, ⟨(m.upC 63 0 [61, 59, 47] (by decide)), (m.upC 63 0 [61, 59, 31] (by decide))⟩⟩, ⟨⟨(m.upC 63 0 [61, 55, 47] (by decide)), (m.upC 63 0 [61, 55, 31] (by decide))⟩, ⟨(m.upC 63 0 [61, 47, 31] (by decide)), ⟨(m.upC 63 0 [59, 55, 47] (by decide)), (m.upC 63 0 [59, 55, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRLL {f : Assignment} (m : Model f) : RootsRRLRLL f :=
  ⟨linkRootsRRLRLLL m, linkRootsRRLRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRLRL {f : Assignment} (m : Model f) : RootsRRLRLRL f :=
  ⟨⟨⟨⟨(m.upC 63 0 [59, 47, 31] (by decide)), (m.upC 63 0 [55, 47, 31] (by decide))⟩, ⟨(m.lowC 63 0 [62, 61, 59, 55, 47] (by decide)), (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))⟩⟩, ⟨⟨(m.lowC 63 0 [62, 61, 59, 47, 31] (by decide)), (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))⟩, ⟨(m.lowC 63 0 [62, 59, 55, 47, 31] (by decide)), ⟨(m.lowC 63 0 [61, 59, 55, 47, 31] (by decide)), (m.upC 63 1 [62, 61, 59] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 63 1 [62, 61, 55] (by decide)), (m.upC 63 1 [62, 61, 47] (by decide))⟩, ⟨(m.upC 63 1 [62, 61, 31] (by decide)), (m.upC 63 1 [62, 59, 55] (by decide))⟩⟩, ⟨⟨(m.upC 63 1 [62, 59, 47] (by decide)), (m.upC 63 1 [62, 59, 31] (by decide))⟩, ⟨(m.upC 63 1 [62, 55, 47] (by decide)), ⟨(m.upC 63 1 [62, 55, 31] (by decide)), (m.upC 63 1 [62, 47, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRLRR {f : Assignment} (m : Model f) : RootsRRLRLRR f :=
  ⟨⟨⟨⟨(m.upC 63 1 [61, 59, 55] (by decide)), (m.upC 63 1 [61, 59, 47] (by decide))⟩, ⟨(m.upC 63 1 [61, 59, 31] (by decide)), (m.upC 63 1 [61, 55, 47] (by decide))⟩⟩, ⟨⟨(m.upC 63 1 [61, 55, 31] (by decide)), (m.upC 63 1 [61, 47, 31] (by decide))⟩, ⟨(m.upC 63 1 [59, 55, 47] (by decide)), ⟨(m.upC 63 1 [59, 55, 31] (by decide)), (m.upC 63 1 [59, 47, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 63 1 [55, 47, 31] (by decide)), (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))⟩, ⟨(m.lowC 63 1 [62, 61, 59, 55, 31] (by decide)), ⟨(m.lowC 63 1 [62, 61, 59, 47, 31] (by decide)), (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 63 1 [62, 59, 55, 47, 31] (by decide)), (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))⟩, ⟨(m.bitC 0 0 (by decide)), ⟨(m.conC 0 (by decide)), (m.bitC 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRLR {f : Assignment} (m : Model f) : RootsRRLRLR f :=
  ⟨linkRootsRRLRLRL m, linkRootsRRLRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : RootsRRLRL f :=
  ⟨linkRootsRRLRLL m, linkRootsRRLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRRLL {f : Assignment} (m : Model f) : RootsRRLRRLL f :=
  ⟨⟨⟨⟨(m.conC 1 (by decide)), (m.bitC 0 2 (by decide))⟩, ⟨(m.conC 2 (by decide)), (m.bitC 0 3 (by decide))⟩⟩, ⟨⟨(m.conC 3 (by decide)), (m.bitC 0 4 (by decide))⟩, ⟨(m.conC 4 (by decide)), ⟨(m.bitC 0 5 (by decide)), (m.conC 5 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 1 1 (by decide)), (m.conC 7 (by decide))⟩, ⟨(m.bitC 1 2 (by decide)), (m.conC 8 (by decide))⟩⟩, ⟨⟨(m.bitC 1 3 (by decide)), (m.conC 9 (by decide))⟩, ⟨(m.bitC 1 4 (by decide)), ⟨(m.conC 10 (by decide)), (m.bitC 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRRLR {f : Assignment} (m : Model f) : RootsRRLRRLR f :=
  ⟨⟨⟨⟨(m.conC 11 (by decide)), (m.bitC 2 0 (by decide))⟩, ⟨(m.conC 6 (by decide)), (m.bitC 2 1 (by decide))⟩⟩, ⟨⟨(m.bitC 2 2 (by decide)), (m.bitC 2 3 (by decide))⟩, ⟨(m.bitC 2 4 (by decide)), ⟨(m.bitC 2 5 (by decide)), (m.bitC 3 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 3 1 (by decide)), (m.bitC 3 2 (by decide))⟩, ⟨(m.bitC 3 3 (by decide)), ⟨(m.bitC 3 5 (by decide)), (m.bitC 5 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 5 2 (by decide)), (m.bitC 5 3 (by decide))⟩, ⟨(m.bitC 5 4 (by decide)), ⟨(m.bitC 5 5 (by decide)), (m.bitC 6 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRRL {f : Assignment} (m : Model f) : RootsRRLRRL f :=
  ⟨linkRootsRRLRRLL m, linkRootsRRLRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRRRL {f : Assignment} (m : Model f) : RootsRRLRRRL f :=
  ⟨⟨⟨⟨(m.bitC 6 1 (by decide)), (m.bitC 6 2 (by decide))⟩, ⟨(m.bitC 6 3 (by decide)), (m.bitC 6 4 (by decide))⟩⟩, ⟨⟨(m.bitC 6 5 (by decide)), (m.bitC 7 0 (by decide))⟩, ⟨(m.bitC 7 1 (by decide)), ⟨(m.bitC 7 2 (by decide)), (m.bitC 7 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 7 4 (by decide)), (m.bitC 7 5 (by decide))⟩, ⟨(m.bitC 9 0 (by decide)), (m.bitC 9 1 (by decide))⟩⟩, ⟨⟨(m.bitC 9 2 (by decide)), (m.bitC 9 3 (by decide))⟩, ⟨(m.bitC 9 4 (by decide)), ⟨(m.bitC 9 5 (by decide)), (m.bitC 10 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRRRR {f : Assignment} (m : Model f) : RootsRRLRRRR f :=
  ⟨⟨⟨⟨(m.bitC 10 1 (by decide)), (m.bitC 10 2 (by decide))⟩, ⟨(m.bitC 10 3 (by decide)), (m.bitC 10 4 (by decide))⟩⟩, ⟨⟨(m.bitC 10 5 (by decide)), (m.bitC 11 0 (by decide))⟩, ⟨(m.bitC 11 1 (by decide)), ⟨(m.bitC 11 2 (by decide)), (m.bitC 11 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 11 4 (by decide)), (m.bitC 11 5 (by decide))⟩, ⟨(m.bitC 12 0 (by decide)), ⟨(m.bitC 12 1 (by decide)), (m.bitC 12 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 12 3 (by decide)), (m.bitC 12 4 (by decide))⟩, ⟨(m.bitC 12 5 (by decide)), ⟨(m.bitC 13 0 (by decide)), (m.bitC 13 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRRR {f : Assignment} (m : Model f) : RootsRRLRRR f :=
  ⟨linkRootsRRLRRRL m, linkRootsRRLRRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : RootsRRLRR f :=
  ⟨linkRootsRRLRRL m, linkRootsRRLRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : RootsRRLR f :=
  ⟨linkRootsRRLRL m, linkRootsRRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : RootsRRL f :=
  ⟨linkRootsRRLL m, linkRootsRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLLLL {f : Assignment} (m : Model f) : RootsRRRLLLL f :=
  ⟨⟨⟨⟨(m.bitC 13 2 (by decide)), (m.bitC 13 3 (by decide))⟩, ⟨(m.bitC 13 4 (by decide)), (m.bitC 13 5 (by decide))⟩⟩, ⟨⟨(m.bitC 14 0 (by decide)), (m.bitC 14 1 (by decide))⟩, ⟨(m.bitC 14 2 (by decide)), ⟨(m.bitC 14 3 (by decide)), (m.bitC 14 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 14 5 (by decide)), (m.bitC 15 0 (by decide))⟩, ⟨(m.bitC 15 2 (by decide)), (m.bitC 15 3 (by decide))⟩⟩, ⟨⟨(m.bitC 15 4 (by decide)), (m.bitC 15 5 (by decide))⟩, ⟨(m.bitC 17 0 (by decide)), ⟨(m.bitC 17 2 (by decide)), (m.bitC 17 3 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLLLR {f : Assignment} (m : Model f) : RootsRRRLLLR f :=
  ⟨⟨⟨⟨(m.bitC 17 4 (by decide)), (m.bitC 17 5 (by decide))⟩, ⟨(m.bitC 18 0 (by decide)), (m.bitC 18 1 (by decide))⟩⟩, ⟨⟨(m.bitC 18 2 (by decide)), (m.bitC 18 3 (by decide))⟩, ⟨(m.bitC 18 4 (by decide)), ⟨(m.bitC 18 5 (by decide)), (m.bitC 19 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 19 1 (by decide)), (m.bitC 19 2 (by decide))⟩, ⟨(m.bitC 19 3 (by decide)), (m.bitC 19 4 (by decide))⟩⟩, ⟨⟨(m.bitC 19 5 (by decide)), (m.bitC 20 0 (by decide))⟩, ⟨(m.bitC 20 1 (by decide)), ⟨(m.bitC 20 2 (by decide)), (m.bitC 20 3 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLLL {f : Assignment} (m : Model f) : RootsRRRLLL f :=
  ⟨linkRootsRRRLLLL m, linkRootsRRRLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLLRL {f : Assignment} (m : Model f) : RootsRRRLLRL f :=
  ⟨⟨⟨⟨(m.bitC 20 4 (by decide)), (m.bitC 20 5 (by decide))⟩, ⟨(m.bitC 21 1 (by decide)), (m.bitC 21 2 (by decide))⟩⟩, ⟨⟨(m.bitC 21 3 (by decide)), (m.bitC 21 4 (by decide))⟩, ⟨(m.bitC 21 5 (by decide)), ⟨(m.bitC 22 0 (by decide)), (m.bitC 22 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 22 3 (by decide)), (m.bitC 22 4 (by decide))⟩, ⟨(m.bitC 22 5 (by decide)), (m.bitC 23 0 (by decide))⟩⟩, ⟨⟨(m.bitC 23 2 (by decide)), (m.bitC 23 4 (by decide))⟩, ⟨(m.bitC 23 5 (by decide)), ⟨(m.bitC 24 0 (by decide)), (m.bitC 24 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLLRR {f : Assignment} (m : Model f) : RootsRRRLLRR f :=
  ⟨⟨⟨⟨(m.bitC 24 2 (by decide)), (m.bitC 24 3 (by decide))⟩, ⟨(m.bitC 24 4 (by decide)), (m.bitC 24 5 (by decide))⟩⟩, ⟨⟨(m.bitC 25 0 (by decide)), (m.bitC 25 1 (by decide))⟩, ⟨(m.bitC 25 2 (by decide)), ⟨(m.bitC 25 3 (by decide)), (m.bitC 25 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 25 5 (by decide)), (m.bitC 26 0 (by decide))⟩, ⟨(m.bitC 26 1 (by decide)), ⟨(m.bitC 26 2 (by decide)), (m.bitC 26 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 26 4 (by decide)), (m.bitC 26 5 (by decide))⟩, ⟨(m.bitC 27 0 (by decide)), ⟨(m.bitC 27 2 (by decide)), (m.bitC 27 3 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLLR {f : Assignment} (m : Model f) : RootsRRRLLR f :=
  ⟨linkRootsRRRLLRL m, linkRootsRRRLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : RootsRRRLL f :=
  ⟨linkRootsRRRLLL m, linkRootsRRRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLRLL {f : Assignment} (m : Model f) : RootsRRRLRLL f :=
  ⟨⟨⟨⟨(m.bitC 27 4 (by decide)), (m.bitC 27 5 (by decide))⟩, ⟨(m.bitC 28 0 (by decide)), (m.bitC 28 1 (by decide))⟩⟩, ⟨⟨(m.bitC 28 2 (by decide)), (m.bitC 28 3 (by decide))⟩, ⟨(m.bitC 28 4 (by decide)), ⟨(m.bitC 28 5 (by decide)), (m.bitC 29 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 29 3 (by decide)), (m.bitC 29 4 (by decide))⟩, ⟨(m.bitC 29 5 (by decide)), (m.bitC 30 1 (by decide))⟩⟩, ⟨⟨(m.bitC 30 3 (by decide)), (m.bitC 30 4 (by decide))⟩, ⟨(m.bitC 30 5 (by decide)), ⟨(m.conC 5 (by decide)), (m.bitC 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLRLR {f : Assignment} (m : Model f) : RootsRRRLRLR f :=
  ⟨⟨⟨⟨(m.bitC 31 1 (by decide)), (m.bitC 31 2 (by decide))⟩, ⟨(m.bitC 31 3 (by decide)), (m.bitC 31 4 (by decide))⟩⟩, ⟨⟨(m.bitC 31 5 (by decide)), (m.conC 11 (by decide))⟩, ⟨(m.bitC 33 0 (by decide)), ⟨(m.bitC 33 2 (by decide)), (m.bitC 33 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 33 4 (by decide)), (m.bitC 33 5 (by decide))⟩, ⟨(m.bitC 34 1 (by decide)), ⟨(m.bitC 34 2 (by decide)), (m.bitC 34 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 34 4 (by decide)), (m.bitC 34 5 (by decide))⟩, ⟨(m.bitC 35 0 (by decide)), ⟨(m.bitC 35 1 (by decide)), (m.bitC 35 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLRL {f : Assignment} (m : Model f) : RootsRRRLRL f :=
  ⟨linkRootsRRRLRLL m, linkRootsRRRLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLRRL {f : Assignment} (m : Model f) : RootsRRRLRRL f :=
  ⟨⟨⟨⟨(m.bitC 35 3 (by decide)), (m.bitC 35 4 (by decide))⟩, ⟨(m.bitC 35 5 (by decide)), (m.bitC 36 0 (by decide))⟩⟩, ⟨⟨(m.bitC 36 1 (by decide)), (m.bitC 36 2 (by decide))⟩, ⟨(m.bitC 36 3 (by decide)), ⟨(m.bitC 36 4 (by decide)), (m.bitC 36 5 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 37 0 (by decide)), (m.bitC 37 1 (by decide))⟩, ⟨(m.bitC 37 2 (by decide)), (m.bitC 37 3 (by decide))⟩⟩, ⟨⟨(m.bitC 37 4 (by decide)), (m.bitC 37 5 (by decide))⟩, ⟨(m.bitC 38 0 (by decide)), ⟨(m.bitC 38 1 (by decide)), (m.bitC 38 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLRRR {f : Assignment} (m : Model f) : RootsRRRLRRR f :=
  ⟨⟨⟨⟨(m.bitC 38 3 (by decide)), (m.bitC 38 4 (by decide))⟩, ⟨(m.bitC 38 5 (by decide)), (m.bitC 39 0 (by decide))⟩⟩, ⟨⟨(m.bitC 39 5 (by decide)), (m.bitC 40 0 (by decide))⟩, ⟨(m.bitC 40 1 (by decide)), ⟨(m.bitC 40 2 (by decide)), (m.bitC 40 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 40 4 (by decide)), (m.bitC 40 5 (by decide))⟩, ⟨(m.bitC 41 1 (by decide)), ⟨(m.bitC 41 2 (by decide)), (m.bitC 41 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 41 4 (by decide)), (m.bitC 41 5 (by decide))⟩, ⟨(m.bitC 42 0 (by decide)), ⟨(m.bitC 42 1 (by decide)), (m.bitC 42 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLRR {f : Assignment} (m : Model f) : RootsRRRLRR f :=
  ⟨linkRootsRRRLRRL m, linkRootsRRRLRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : RootsRRRLR f :=
  ⟨linkRootsRRRLRL m, linkRootsRRRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : RootsRRRL f :=
  ⟨linkRootsRRRLL m, linkRootsRRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRLLL {f : Assignment} (m : Model f) : RootsRRRRLLL f :=
  ⟨⟨⟨⟨(m.bitC 42 3 (by decide)), (m.bitC 42 4 (by decide))⟩, ⟨(m.bitC 42 5 (by decide)), (m.bitC 43 0 (by decide))⟩⟩, ⟨⟨(m.bitC 43 3 (by decide)), (m.bitC 43 4 (by decide))⟩, ⟨(m.bitC 43 5 (by decide)), ⟨(m.bitC 44 0 (by decide)), (m.bitC 44 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 44 2 (by decide)), (m.bitC 44 3 (by decide))⟩, ⟨(m.bitC 44 4 (by decide)), (m.bitC 44 5 (by decide))⟩⟩, ⟨⟨(m.bitC 45 0 (by decide)), (m.bitC 45 2 (by decide))⟩, ⟨(m.bitC 45 3 (by decide)), ⟨(m.bitC 45 4 (by decide)), (m.bitC 45 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRLLR {f : Assignment} (m : Model f) : RootsRRRRLLR f :=
  ⟨⟨⟨⟨(m.bitC 46 1 (by decide)), (m.bitC 46 2 (by decide))⟩, ⟨(m.bitC 46 3 (by decide)), (m.bitC 46 4 (by decide))⟩⟩, ⟨⟨(m.conC 4 (by decide)), (m.bitC 46 5 (by decide))⟩, ⟨(m.bitC 47 0 (by decide)), ⟨(m.bitC 47 1 (by decide)), (m.bitC 47 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 47 3 (by decide)), (m.bitC 47 4 (by decide))⟩, ⟨(m.conC 10 (by decide)), ⟨(m.bitC 47 5 (by decide)), (m.bitC 48 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 48 1 (by decide)), (m.bitC 48 2 (by decide))⟩, ⟨(m.bitC 48 3 (by decide)), ⟨(m.bitC 48 4 (by decide)), (m.bitC 48 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRLL {f : Assignment} (m : Model f) : RootsRRRRLL f :=
  ⟨linkRootsRRRRLLL m, linkRootsRRRRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRLRL {f : Assignment} (m : Model f) : RootsRRRRLRL f :=
  ⟨⟨⟨⟨(m.bitC 49 0 (by decide)), (m.bitC 49 1 (by decide))⟩, ⟨(m.bitC 49 2 (by decide)), (m.bitC 49 3 (by decide))⟩⟩, ⟨⟨(m.bitC 49 4 (by decide)), (m.bitC 49 5 (by decide))⟩, ⟨(m.bitC 50 0 (by decide)), ⟨(m.bitC 50 1 (by decide)), (m.bitC 50 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 50 3 (by decide)), (m.bitC 50 4 (by decide))⟩, ⟨(m.bitC 50 5 (by decide)), (m.bitC 51 0 (by decide))⟩⟩, ⟨⟨(m.bitC 51 4 (by decide)), (m.bitC 51 5 (by decide))⟩, ⟨(m.bitC 53 0 (by decide)), ⟨(m.bitC 53 1 (by decide)), (m.bitC 53 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRLRR {f : Assignment} (m : Model f) : RootsRRRRLRR f :=
  ⟨⟨⟨⟨(m.bitC 53 3 (by decide)), (m.bitC 53 4 (by decide))⟩, ⟨(m.bitC 53 5 (by decide)), (m.bitC 54 1 (by decide))⟩⟩, ⟨⟨(m.bitC 54 2 (by decide)), (m.bitC 54 3 (by decide))⟩, ⟨(m.conC 3 (by decide)), ⟨(m.bitC 54 4 (by decide)), (m.bitC 54 5 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 55 0 (by decide)), (m.bitC 55 1 (by decide))⟩, ⟨(m.bitC 55 2 (by decide)), ⟨(m.bitC 55 3 (by decide)), (m.conC 9 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 55 4 (by decide)), (m.bitC 55 5 (by decide))⟩, ⟨(m.bitC 57 0 (by decide)), ⟨(m.bitC 57 2 (by decide)), (m.bitC 57 3 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRLR {f : Assignment} (m : Model f) : RootsRRRRLR f :=
  ⟨linkRootsRRRRLRL m, linkRootsRRRRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : RootsRRRRL f :=
  ⟨linkRootsRRRRLL m, linkRootsRRRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRRLL {f : Assignment} (m : Model f) : RootsRRRRRLL f :=
  ⟨⟨⟨⟨(m.bitC 57 4 (by decide)), (m.bitC 57 5 (by decide))⟩, ⟨(m.bitC 58 1 (by decide)), (m.bitC 58 2 (by decide))⟩⟩, ⟨⟨(m.conC 2 (by decide)), (m.bitC 58 3 (by decide))⟩, ⟨(m.bitC 58 4 (by decide)), ⟨(m.bitC 58 5 (by decide)), (m.bitC 59 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 59 1 (by decide)), (m.bitC 59 2 (by decide))⟩, ⟨(m.conC 8 (by decide)), (m.bitC 59 3 (by decide))⟩⟩, ⟨⟨(m.bitC 59 4 (by decide)), (m.bitC 59 5 (by decide))⟩, ⟨(m.bitC 60 0 (by decide)), ⟨(m.conC 0 (by decide)), (m.bitC 60 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRRLR {f : Assignment} (m : Model f) : RootsRRRRRLR f :=
  ⟨⟨⟨⟨(m.conC 1 (by decide)), (m.bitC 60 2 (by decide))⟩, ⟨(m.bitC 60 3 (by decide)), (m.bitC 60 4 (by decide))⟩⟩, ⟨⟨(m.bitC 60 5 (by decide)), (m.bitC 61 0 (by decide))⟩, ⟨(m.bitC 61 1 (by decide)), ⟨(m.conC 7 (by decide)), (m.bitC 61 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 61 3 (by decide)), (m.bitC 61 4 (by decide))⟩, ⟨(m.bitC 61 5 (by decide)), ⟨(m.bitC 62 0 (by decide)), (m.conC 6 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 62 1 (by decide)), (m.bitC 62 2 (by decide))⟩, ⟨(m.bitC 62 3 (by decide)), ⟨(m.bitC 62 4 (by decide)), (m.bitC 62 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRRL {f : Assignment} (m : Model f) : RootsRRRRRL f :=
  ⟨linkRootsRRRRRLL m, linkRootsRRRRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRRRL {f : Assignment} (m : Model f) : RootsRRRRRRL f :=
  ⟨⟨⟨⟨(m.bitC 63 0 (by decide)), (m.bitC 63 1 (by decide))⟩, ⟨(m.bitC 63 2 (by decide)), (m.bitC 63 3 (by decide))⟩⟩, ⟨⟨(m.bitC 63 4 (by decide)), (m.bitC 63 5 (by decide))⟩, ⟨(m.forcedC 4 0 (by decide)), ⟨(m.forcedC 4 1 (by decide)), (m.filledC 7 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.forcedC 8 0 (by decide)), (m.forcedC 8 1 (by decide))⟩, ⟨(m.filledC 11 (by decide)), (m.filledC 13 (by decide))⟩⟩, ⟨⟨(m.filledC 14 (by decide)), (m.forcedC 16 0 (by decide))⟩, ⟨(m.forcedC 16 1 (by decide)), ⟨(m.filledC 19 (by decide)), (m.filledC 25 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRRRR {f : Assignment} (m : Model f) : RootsRRRRRRR f :=
  ⟨⟨⟨⟨(m.filledC 26 (by decide)), (m.filledC 31 (by decide))⟩, ⟨(m.forcedC 32 0 (by decide)), (m.forcedC 32 1 (by decide))⟩⟩, ⟨⟨(m.filledC 35 (by decide)), (m.filledC 37 (by decide))⟩, ⟨(m.filledC 38 (by decide)), ⟨(m.filledC 47 (by decide)), (m.forcedC 52 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.forcedC 52 1 (by decide)), (m.filledC 55 (by decide))⟩, ⟨(m.forcedC 56 0 (by decide)), ⟨(m.forcedC 56 1 (by decide)), (m.filledC 59 (by decide))⟩⟩⟩, ⟨⟨(m.filledC 61 (by decide)), (m.filledC 62 (by decide))⟩, ⟨(m.cycleC [75, 76, 79, 92, 111, 123, 124, 127] (by decide)), ⟨(m.cycleC [72, 88, 104, 120] (by decide)), (m.cycleC [76, 92, 108, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRRR {f : Assignment} (m : Model f) : RootsRRRRRR f :=
  ⟨linkRootsRRRRRRL m, linkRootsRRRRRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : RootsRRRRR f :=
  ⟨linkRootsRRRRRL m, linkRootsRRRRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRR {f : Assignment} (m : Model f) : RootsRRRR f :=
  ⟨linkRootsRRRRL m, linkRootsRRRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRR {f : Assignment} (m : Model f) : RootsRRR f :=
  ⟨linkRootsRRRL m, linkRootsRRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRR {f : Assignment} (m : Model f) : RootsRR f :=
  ⟨linkRootsRRL m, linkRootsRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsR {f : Assignment} (m : Model f) : RootsR f :=
  ⟨linkRootsRL m, linkRootsRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRoots {f : Assignment} (m : Model f) : Roots f :=
  ⟨linkRootsL m, linkRootsR m⟩
end Cert001256
namespace Q7.Orbit001256
open Cert001256
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 20, 40, 48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit001256
namespace Packed001256
open Replay
def s0 := Cert001256.trie
theorem start {f : Nat → Bool} (c : Cert001256.Roots f) : Good f s0 := init c
end Packed001256
namespace Packed001256
open Replay
def a0 : List Nat := [36243148800,28589718409218,81366276542467,81367350284292,327691245096965,433244361363462,327692318838791,362876690927624,433245435105289,362878838411274,433247582588939,433251877556236,314497105629197,437642407940110,332090902286351,367275274375184,437644018552849,367277421858834,437646166036499,437650461003796,15839170581,15839236118,46981877784,50203103257,50203168794,239705615667228,389273560977437,415662914048030,389273560191007,521216030314528,415661840044065,380475319685154,521214956310563,415661839257636,521219251540005,521214955524134,107764756484135,103364562489384,244104199114793,138551082061866,244108494344235,244104198328364,389274097913901,420060960624686,389274097127471,525614076891184,420060423491633,384873903132722,420060422705203,525617834987572,525613538971701,129756063174710,270495699800119,270495699013688,420064182243385,415665597812795,552005577576508,420063645110333,420063644323902,552006114447423,552005040443456,552005039657025,23356674114,57720606788,58794348613,58794414150,204533056311368,257309614444617,486042396954698,477245229666379,538818955087948,477245228093517,486041322688590,538820028829775,486041321115728,538817880821841,468444840104018,538817879248979,208931102888020,261707661021269,195736424386646,208930563919959,261707122053208,490440443531353,477245766602842,543217001664603,477245765029980,490439906136157,543218612277342,490439904563295,543216464269408,472843423551585,543216462696546,208932176760931,270504827916388,204533591281765,208931637792870,490441517404263,486042933497960,552014168559721,486042931925098,490440980009067,552014705430636,490440978436205,481640590446702,552013629591663,62016098419,239721723891831,257314983678072,239720648052857,521231064535162,538823250579579,512433896722556,512433895673981,538824324321406,521229989744767,521229988696192,538822175789185,538822174740610,503629212717187,244119770468484,261711956512901,261713567125638,244119231500423,525629111111816,543221297156233,512434433659018,512434432610443,543222907768972,525628573192333,525628572143758,543220759236751,543220758188176,508027796164753,2436534410725430125772654481555,3486308773701554495076325920923,2297893588805952629207409528988,2297893588805952629211972931741,2297877872327575781263672512671,212700657225621310894988234755262091431,25962752079892577304352679485509801,28559821554690191024149109396213931,49881743569902033473712,2357306248506169578171998113970,2466253432968172721482796110004,547619342684349,442042602000579,2416724951802250741773715148997,336489485734091,3927616117072990412,567349610680529,35974680789,323998613415072910710804694,25385530408289024741591,30108185121534821667032,30108185147923100733657,326416760238236145968943322,326421482892949391765868763,326421482892980178091446492,30403369055511730393309,30403369086298324701406,30403369086298055971039,31288920883830735376608,336094069753274360756637921,31584104822205690613987,41616899531380513149157,41617476053705467728103,41617476053706004599017,3927486362622464235,3927547935273619693,3927547935810490607,26566410312165588340976,33650104160455031427313,33650104151658132017394,33650104160454225039603,26861594246142497067252,33945288098829449793781,33945288098829180276982,5368418311523930361,409065038942460,400270556762367,409067186655490,33650680691584670011651,31289353326164871090436,33650536567599693697285,33650680691583862575366,33945864629959088378119,31584537260141779816712,33945864616764678279433,33945864629958817812746,5944949441162481933,453053558133008,479441837199635,479442374070550,6089064631386116377,479444521849116,778481616163102,61747630368,35422018535401155072289,37192960029464009773346,442485446296803133034533155,37488107939048388497700,35422054568596757483813,37488107939041946046758,37488089904852227264807,449738706228748306570940712,452156853015887142856626474,36602790304504392388907,37488234020042450866476,55785224165821783019822,55785224165821781971248,55785188134816881381682,4540180437751632180,4576209234770596150,442044749484344,3927616117074071866,38075394856613518184763,442049044451645,280504588513333330295165253,38075394909390076318022,2387028893689015834501347283271,2387028893689015838901541572937,2387028900330726487929758716234,4053699316060524875,19311132020761791871055607166669134,4053719109958668624,43979073641707224994130,2297896006953010001630434955608,371673857823066,115707253085,3179184777706134175465432158559,114094018913,696962762476675882245448349781580252057956,110876397925,4341995662913507686,58440906648929115672935,115167760744,114632462697,94768238954,696962762638935159077171010893705173274988,95303078254,780654866469231,10883956150533045668958887890451825964532076922,500948818095706527394396294813466606440828,4630230413755814270,371671706636673,106041807234,4665856769654133124,8560118009291302113669,70124486461922560908136839,873013843202440,595936913002889,110337495434,102821302667,3793203032468739777816115024268,268409573888073368427499917,229719520333741153487622542,2466271571725965886513528738192,696982701302260848059084577031786800845202,264782796429249274263835028,4017696909206098325,22068054025910383940439480696312214,114095853975,115708236184,2060124467157618645375054483866,251482546378110312668205467,111946928540,94767059357,296220476486251540264096159,3477194576317845921,308312981975993114133729700,4594091680336908709,164844312776090016863052362226432971175,3405130384136409512,2535590162212542693958233362859,1393966071681135048841261553443993367253428,31584104809011551048117,4305850309610443190,33207904783977671004602,552014167577021,3477194574438240703,2198831785457429241946085822912,4522135252916670914,6377345590172619204,2297893583640287757452250976710,133602343212679440582643708109284053449,1094476377124340144684494106118458412503499,111947715020,86177911245,3179102564699129641795142160846,353934872533978300488418363833534709895631,12053408612589953968261713939649364110277403749018961268871655,181848429690522175514901350300397061634328383480077984375547087614478446629365,1911605513251928095719755813367,34236490294541267788097447554915918949107790060854778960138481949785395711]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 4784818982511691040508214094311464769587990174248559892230609729202226001430307325953851774266048478307334309652522781020321878929518939302398398461835338846960742669053486246083004199519501745627479980217705732549342538019133368219834813304706568714019904902274346290777892738046076841401364860727182059054880924748279693612875390915596233765649833022233986228403223312213246192707583634891335131823133399899958859849807707043202076583901497408852188571520989628935596695928065752857399506938664964932550463320571182191028375064087209034320120329219438934042302447299197570739438266600756815172819993219445833773826419150027776224719452445799524450975561782937763463864076564551181969803638042585623436975951267393117029482180013817995558398444236992854232279337378350872212564652648484019565178771576161376612020293359418022385736252336876283807108148708185926213385649133642628130011713897295060545412346199623720450839374766489677322349127806679742890630694131775080910182671870956336908370856680805398159352556795285749740712398031647532901356389480988123489455554081920273378602971282121004811408042876714979268873221392169894430643704547115943594571003704390375851312545664906865445991053567011961224982992441209761439126419495888456686550246908353471984267000090607465229829404919817634789243264655614310180859772884937742568670644889320554127212897754637119292384878010687278856006711472453029532685570035350888663672449462017441935376473908523490690192694734076371783503559315401645466668474699480677192657641937445017554337667012028197023980423810708577240604208150343278773413537840933877376475308293326513409002481968655313088364816976010726154462193434681802064574662576564785627972807006398150200668722783991939326804517702627353289996072074093471919820226644877404126054819717839914619362419539272087719431414768621828022931465019928789389879730576480716508072305069672887548559752980213343648992078722144154013914898951463105245534969568574839296164871174823812833333629415454846058125182071909314205607679967723864131162189933801621187140931211362062688021904658417677594867181316299315824760039888778564814598613021806770020716520318776905141544160550420735867912344436481456181055830639602988762332168968079391141251531664061005275407031970094857497092584382205270726880499273302777152119452974823218077530204365813768996011180414800179787025770838448481259007704784177895317055116724027370587209724788396935572126684538721521458651104528176301837407939702044472448797003270783934795730863422631381659754672433128983553086431690705542216956326806134533275553832760052795880142589188076519344444483624196037777420335949438481188635667300191745118827233279917989771684068402483031780328520338532973151901250898569540134370966964874217409083256173105428216283582628598196597388349740001116025561373217537926186129344578793406578552247067601096268147569112701614848890252133351605314355559535968113398054915774528000407070317874863715036338857871026918921680063034707178770444374561424229763345417718503726756629179482109248553939285523274549640029652238884217386625762087143995564487511974077573520196539445694147213714127941724162079920699080394873009172726253559570646444535521697138872111475165565147597326764038648714108104769896159854848137625420951006527469357428330502437170656090373919122294893648616839295542316945043734604545040648210261441348701488722012761327342519936582327925466078831069484268941942501226838639857985714820246268544453785961313723381595421194518411070006926259024861028319740224346880337782825193555525498187286894858778803506700347940502448589444826179791912428004508961619602337189351682749848858851598269095263759823157143346371258290147824159269791610593813483266881610662046291456004719269823435281484538426260172660046432007481605013792971885935890547662614077632711679413455512592092933153773684373574256415785494168671481018378375636726096789583366938057648287021463308735107567618)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [694495721889570773169530338220396813423934170554143247,133602099714832726417626925769450295845,1306841156055124362690075454389205250478723,2416686262191220078164317442692,37634799043159018935002,17688380770749217584264499580637947,4594162044787692284,2297893585411445419903467918078,1792741508963406521789499839235,115805783919791745844256626731779461389322085908553235543420387466856494175088,309521022045592442388616049,2297893587477859120108072604531,133602830030124009922587909410726876022,22198456404574042106203170005923119154183876025030037518286148171049866120,86177125257,353934872533978294441132592318209526731659,12203641524952803184700838419825695427918381122751700336380318804496185310775215526834,2505856630793136678133263897528,4017683700299797433,1377625206260208423933908326392263401214909,2287956211631825748207247528895,115170382784,696962762638935159077171010884909080253377,3909566521306518466,360268011767427209803207619,688505757696595369418362529135758502302859995315049422,10348792700313680875252837158079998177816351699,3496053896840207399805593719766,115805783919791745844256626731779461389324079750546912917229743177446914692072,25622383210015423253652727459089608608317595383395965758206024956212417522,5492847186197804268877028886062661725100564826281772585983]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 5447064510991089410695813817988573758982492457418848034008602855230591076971782779903589240474383910095945506993805396561866450242967626539448036949718843371523093516086580946836572168501850543720668639133478531291867577772176260747104461267286459360805795322642044382243772235222840870377582756926077976261578153983614954637305700622370829641311332710821027737909148889153580428788060814380335405398846635673340134341948059249678219736807387377885146959928367987836846790286004328792979830518822253244227055993095286318041456669451565532773897850961049814873704039883385772254167241081010727001333186777649040486958461838099406010679429052236564951142163068578278378971275979363196722565950832706195472065261303465831979936773523147570563282796930771031196870753530816144240879706584796766868085130287142406495954910988531740025397420035375635441536952346270540970101329317016543894957656186243592604903810585382789694713240122708798153380047375472834747534617224005073462492527619975402045184334660409724100250965829586408889301171942575987684140439289432003395557709774657632497486477443204511863881358058994508127371294918530406557089910386288205485375712565184128019091683075983624103105358043173116031720185642299009262638853516548259287604797217119756686507278200779299003485705521031672352473801539618883381190866467196108690559780845789512378443707733520642148010994904922183855542257886392174656960132068666160422012384239422553427862798819946324993592321625560104854434469349432949271582966331102407978121084882676393771010820305868795528555429551744944910053678951515774484195184677488042086746875505618274426352183854206577705441505388071251510097477249756280002107490293271462916037919638225331058198602572862448676357633001185350015823555449773799675718329010284115137507975135732940195088932464512290210318470696373019210404025297335951585357147081636945546919658991247463725928090008617541152400084526710709390434816610764623434469176611136787402247292096981235663770930480976786180189980138797513014812687252646016125933734716286623919430967659557820537432951895791914331223245288561362408024580772201916930349285146804496556093980559349371438617049351058269167122429958582823388634379831347819963119441820483764287302190197204575359341521094622425324009389844032858610856338875560165198746533906538649033742070921245884062411873444797742427294985214633549123324130996434390759318477211250514911015986494347898394266490649288167902995564366813847102997107549714432384360726452475241013070279156480888791107019982435538603480832886622471473134829223669492755433056087938908747492897021175539153369444015312896305888172423879475045588411283479631317238944154070084966993693271843609503916774421111058175253401056206560795016053059882400167356321462848314434417750800200749831452559384364328517221815096596785197842905456406549533895966700)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [1808408302399925216997880189060321234708251325707529264297515065949312127200531519,376865543188716688065150202437502136275049816334076533324507780177,8965983141198415801987883427760902011215615074,696959437215908855178366088571338705212519,873039616152681,2822658046391908618701372396650,15054344801933123523694,30108275193527369077880,2258258954776977436591433847939,2297893588805952629215194256524,154209028337650597384787243925669942413,111948502159,4129898548622791936488379913360,10214917454378510694796970062386003876953986202,1725640653368707684341916840251974186142088349789106508247386736989621,3793203032468739769020022003126,696982703006201149137700630222940100629943,2297850060539840127940866348473,113558721982,99063207359,696973397761134109362889677149202493216193,1489702334588857379564756194042529797572212885051885981009644132263856114975806920,16308879761315557936569172119786954,697488877242829928797280034497655727422149034957346263,1990830049136289521016113993176,113021064665,86177519066,133601612917186735668233370831490913764,381803061368633391983725246399266719228438463813815698622238987758,114094806511,843943474904422259786439672499181772477936,10393394190711228978600604706369543475814471157,33650536560989739030006,154208947208012177022162898000879425023]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 14100475017822408331090076788589611230064972641410387846522938386833583831516971392059101256204738631180099132172702890173048619188598570011490587504614055454786752618102861565772770211125599892187888007876557185223396473053090272575672591045286343638765653429674315942194334852325984022391431528499162380945198542017183231421189304827118215766466344723996854958658301613462153067681055939135850300016521002784419879972147828864333655260007438852142450598804148988857962320030429121893976505890932989610657995603017074040054263568963402158525346972959005917055153498662040655920838647668522964712963138836553225371272177808767964143494878940697067145264788787693794745911283224165434452242517877000987846994812854052852628511018014811520538037143435239407477809766152241889897773579721721084485648377260105788538340618701254287065786192678469969070134228434645031373611845961228268439968331278635583430222715860754996909270842151183804601663671410781380962284802391170573685231853453604330104922232430779470031645134812535196516006557910975269161892463197483653349154405607990694997768832170621411003461837594929151534538955272195575034845478854884194107220148474564139052512458891373668075470333798522808851330413353933030595234542877331711819134710380682297583229533656789335872186270586618215006753646364396547303037280752940134895948991493737070348452609404626805284112388286962233423529217846421321034458782070894810931671912597393391766025401096726866038482079532395449066930403159300792930005243397775493551034474352245384812941227269632632125828529751452072891277339494953793875488310912505912028102232510699503060514653633575050970985572835619425832969695766069147024387013845505729871574347414057638120738854711856577190999338625119873479179753833689901835367029729138426391253096195910052202048280479484956038652788554350963560649601389826797928313380094619063897187898506875046635813011854089958899463214785814794351648934301752483899342641429461602474801361355123106703793566097326456002720468159596652096269639936913213637592794359208355905295072494198888060728362543548043660989642309430276512554586068713662309475711799520125488779231832106751150721357332835019987961968119867451509228433380942392375921815074697245472163783832943209870000007376104798888290525448093334733363800839582530097496542466579310983323345600689083727790081885305078438489883174224685561194885216301892417632616306504899381769909900444783874708139579985075618231505783391953511631118480494810063085571365169105938237224193488297097106613031753051127235573850500924195174466388993189404548321328814604438391661726749157050161575449472618500841805926461509820385812437432146470900117562687407379215284619614971185203381463476979608226738026403158174619829648446902107089238632489460286125757090000734108472418361392723534691872339059959348687822702204265144285153120586692277073757928)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [114634036755,6204290323040741425359510395955099546723854783681852086101,104967149398,181846662331170684794935637020722924711119809252175347071635982063593570080631,3179141250915274771734955693944,62617328521742261460118421490080817423286185061659380624432481874820456319630882900858561993549977497,114097166234,3179184780067605673664686069659,696973397761134109362889641120405474252700,696975387951878086046353748763849001670558,2387020436521787598816470243232,696962762638974773158428107024908833265572,3179184780067605682460779091877,30992789678531565786300503344224169,253903075479486199746137144158096136108,115392894694467836226245795177195349021344666104111588200894170950243064000118630472718278,381803061098848316044332340025405697884827839957735437807758219215,134472959026228290407142131165809772950466570098641,1719488121926409475466465177263004236941298238991377259541908597738612190597224414,107654256607,3654553757219443221461431424993,2476149701350653378426719246306,1990840929468666052678686349286,3138889132251627399580768307638216070448172701993679591409,757359658752687995024465617278862947445808241434236916,2535573240645701392648641353719,849429865890963174928506160541362345613308,1281174263518321171313523923451595535173184573988542463]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 4945938508525157272444701415302828863501196416427619711587138242942229864096424237110752208831681444355220814221769336971516002657105709345955840687450250181536491889922890295330275333510269913525794655511656875638980446032362419916950392567507532831780933901869689406513481623441015298990248634901612013537326197582975443537989634279382596824193066935351578602733172551162185388282711407477049147005362021075558502517056661571948046718712085329735646814892147240478263026751926845001502671784423097766493469824897939748061387135627879065509863068010874702226474601756784835026328811947396949804171728046176236473023356718339531378064550711425203850711723275340299275626311422135888413844744410722815131977920887871655775209933261974139614941543811001414018788214235410135750475574862521842270481203758237303095105834477738980941112241501066553832267032997897491095248599158196739904165320359821909551001360232018149617689833593137047090330951122721932994557744536474786892884467233834356272120895094192643590901610865764503266967053357518178757183340894707380918522664132955832078501047934379490214465239702562600129046766399542775984614079662808020130062952847833526207319939342773082458103592806827698019582669689554077812570874909480884546805380112074102733632127775548125972545746223803653640811262851501931700929119615307012531056801751844953568099617464504748427396878127118561822463137015167852180658688099151193676858894182139208641186562881948605037692185042823285649162290461118139371104352172806343041251438599702531164360449365041564923839712752642343996321454161891091658158415940080990017069841328543245795250486003863272759502617380653202814978024647346877077706127988036284261733961172137534217898447857647219202476093700754021740962639433119054842884306411232357200056814604747801993145866586330487228127364872923157884765852837167351809326608008367729789691571817742727283263757969869394570284174020956150725594151367605491180985479381437783782503034658664944099344082382229828400659423549885548526381683908883427303458382576306325866217151275800497318779596915725900585134006216865694668662241171828391939606413934794657813396472614245874495458450731903266385242691131526130566167947848460335593494234114883727044555251643555009847102055996462240756673169680725650631284958965081578620731554752360853066481488464627659786565180697541053583246240244429233870503601166289668268091967722993460318992940857459961487030676378093894716867144704035809254690368225765400474174809957257774738099779655175684035718161558971864454707708026093697961077659709194654419263120145657915042808957286341051306135799436288588294458100782924627536109598354124756655730011859298767434760751018870235305607403636860462583657494650820931865518813458049662849924158762874208239274885891810592268000175108247727334857281846599814504093747730281992227758119687811253122)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [128983228986161854932219006498307873983903874553860,305894244658812746778712150,290170534239461217347541082,653409943229911475933587820449901881071711,519683397547208228623294426143661877700558384754418040553693716897181600525657215986523309047810769262710,159524236360659167466021636427089188986,103893211329,4630124862252128451,2139393733149839963348201642182,3909566521305733326,2466257053989616840056364079311,2525703575124848489069705795793,99063601365,165508683404889987938864171556597962969,159526021480147700235214536407207319773,5709518951537507756335049142279815063033747791,113021524306,15054344731553640618325,1697230706524437330812651291924353623603922084311764147425391821728486561551653245,151550247678916264908143794389994936706,7368016546076432772,2466257059745631569768366741893,18824334366307085874446214998661515,2258249281598632262990443977100,287755044179836332462283155,510716762299584046073311899553923010386693663842002523766897610850882169239590573211386719950712063826431]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 866747069438234291285723404824266701273145744215642869531789072632467850056337129164097395322532161947581989278066633569821861220912607205546582904900383163344607713754246429088093594144459456108880642774981343275923090056778953077774365357841720041495321913979266887421580037749834623258880732697586840906799800766911783631479769357869628907438786341024775525595020619366426264902477483413952639563154275925692288220900494600975124506346504207748829001955517329545488176198935114173661205076686536642272426991661344210472080131481518723960400250277157605967451661628212748606799729297160031278342729760048001011053060810975503865352754494245436284812595393859456695975916446500771351077845646649719385633254539575651590343420120725913457086709274223676801766796913915732315814345152834830736410594528560165571366518819230785252942061358807068086460006893443843897732089751675492154485661808077798872493828083035326852778920286195603512291343837267186082117568008956474171987501529182094503988724320669416264185763347539378283794408962712089022853676714225427526492034396752378488309167326809562443957551850498070990244249913354876273225738466099691502725324306258491002825463910622329223750788215962549276481355049142888954266917047218162083795558858820147985772652350124893735622088986184105237159463514870842010428088425886581540493817849240407541012050068273399073798530090652068866673909861993977579740179547722786292552339943835997736503205168781502480421868650875834076573766198856658362958184773943411128189730605195168006472447411556240478941803085493734773086514853208646225493484933136363967802787101126140619874318107581644646224519490825824526208626919922999156423999900033398209767905507852475434803155792853883140920438907863171305376477049515884567782965921610030943898266437948754584954583107095466393030770767429799103749373778550242215676925495341553203129165468327296920922911416976905460439727475385040395457781753565016565781894647196685555292726885111176438259582832286703764625619894208920870246182575394321718398633607559395780738078501103207004851610235142318848861850242191041358145969063685481119662462488284397236277189089293355349807413360825447012061491748669869744158783280701065903432912723693768783701769197246870224774278625418670071594756305992003417236548720025725583372295544817973342620067158754477566165446136439885362268866315424537705324165816624930932745001662710255857926857483186491357563343999924504931296964895313521610250568977845023933760662089543191927031903080158585715043565601545936576676112011209338148244233430656527287142938140735964545278648831613359199682789246247949048305298818576079179396094228408370613285153201570396115092262201973790112103397048472955025528966336066192480278709354315373839120840688573438830093743065846515278551438155805611988787184261149807367014685265488721608183688766689317163822042004956918583609588587349441733214188)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [2525703575272458474847198976523,287755044179849541635742222,18824364058728975476304015641516559,4594096082683042326,18824334327616293693719925999409716,2386999880797222384549843180086,4197858482991667767,280497946748621297888270904,2287952586920456283770721638970,265991427100934532141816444,2505867515110748608025777314432,268412230975930273119017608,116243077779,4288379048182891878979671693972,3496097423040248503044232190613,3621331742275082902,3351067395250231960,50825521842340060089015404388705753364926136643488957760248479,104432507552,2466257062844324237807165119140,154209028337659060308246404090869029544,2535581705044791921949191707306,18580826608819051260669910273202863,302267467199971058545203888,309519841453954130643524273,114095987378,110874827443,94768700084,3496075666655464374577389574837,3909566512447363767,696973397761173744000165855818933655837370,86177192635,22197741891931821848074519693104851898511792467791740134135942911340223164,18256327833180982554855119660489409,295012731384345215335537346,2198847505773485527942927555267,302267762383909433500441284,11107034389894061279037972067742032858466982606,83681005183337479733620254106037007593073799207645,2535609509748563515426315705054,2228552013379598682492070468319,207173421099368406144982118901478198753255113065278840975327129373735905303284,1312281018382183444654118525666880047422203,276871169469932398631459645,113898192669823568531064374378578921396592453949007834512880232246682527862743484214713288,5709518947549823788794599249259415556752120777,696962762638935159077171010893707320761293,33945918673154616826830,7296029331521412048,34424222081612872275671465951315979062052306330374046611127195248896504899110811068468672692707840199052189113343]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 72604837605721967600164527275806776850361774221057493348169965048403610581371360770517014230269300976734071706084495157175012982684781636587670692770375710000627793233399725606545109900057957499316777395062187954660390091450247672564631079133783571914903069798996054736019117818624366647962410390664929356290860014136012140293884761994166490927095834933419768020653120144598623575108127680657248690725966267649478126542944931963163768873794501732055418273574881536767194203387748649893955697111561280231543735882442848921746590668525260015232766667226858630156714294110956800567699191609223163292233563617707836052198656740829033779981417425387156337756259423883278849941108613998050084608512873988431526518352578595423070461179084466413095139394955128366755007292752920887568519540075456356332621956708321412337159936415901283241008288941913496870093565446690630099828096345247979425100461880212701271557913762110147252110638087175321094095025934751157801384119739972235920239860690609778580205081489020676931160921296602318319699714119290404153282421292511551767262103753954199382616287146799628382401540128123861150408803442779796430739434993571315246311358643452197579770577629481860802243961766856978416795566298898722893082401398463565330615346248933463284614755411232048203528775449122881562101711904504473393275153168422630962786102368385208395245198344144450568443240749356939429278641041015844534097681336634603252069491352439258294623925118485515459037408046425751986656170087078079996426109474312805720188892994774640939631942973424073669688825142292601238180291055041465070623855168324903505778063705611033656334028429178280959584676872460465994883756776990933192604892585218426033686782364008087949852245065211680097148396729041007491523676444583785361520522631805119707050271466659543189162579812030043366966731936913931579172394479184382640952324283614703591226959760503845280511023151683006903221650486463151466459516589512769422645045479329488180527486876987141916066990071336411435413342083293907940194074036051505597773060676053544424855275584516500482313408180420907533851291171933370659451089045943935471884808912919910834886490808462299497134373900005680141566134337944585873288502474776368236209191420929174552453133221842042077798887053990203886975448046862291678766664576748915077209716164168677012816949541731820180525208349374959772430316787880123366362429771889099095446854032667853640284252478145152593207139499471384413853267945486460879108237812732540426307401217835593611640945483697614330596272993473674513366547059679097882786691099362647068482299987361438153911559334601678705184259949788836158179639025549342955993996115821077895953143047056710268065740857515720675173383222724741563661402496013778938660730955006189619367255330350300300237119389627949960625575293552720488412496449624235663264081481445184314143563095001694962819772517743422818790248364949864351081595505521428420752162178314920484343805273588)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [144238439076262066626137293196282502150,7224022320118275102,94768504012,696962762152078096799500787274409170050264,1246944147505850345570004283505060270447844,1246922877829567902337918225497428056087787,25401446427333073531555270747922592094257985494875622136846578721734008060,1263279692282533306140159954869094214409506,2387027684763196224272366869795,113022115148,166471007033761441113798787391712247310422091176711453296971878346147267517794,7205957338974002535,2387020428994507071883145649513,27499793019365394910393271922575525275446090058775228910284847757302701556,225279077504642987661036685205218494096105028723392531563910308617354821803519]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 757654556629176935500716981161803210562217266205980791040260575548905802445275016668507346022501601740793679688858924763613736488224414917615803546523971738372475355361394837182870791626880804430609189946630645745784392419974286310636750497506797348178850063342266408523298950165329305961762855290448518858841079476151031565847188071598832197535809111220587000134655843844186876688747032005690208259365186265058355462018495615674384410769286146512760884231600198040152163451648164855962025134698122322664387126261695744732503157939524535844701534334974371035364209980387941059854479632168035497059769865037483469204357176400582317205884722613452911384861842260736104658561187773051538978192059740702591034377934862890558458862107859549394730969700362482208682621553342865584575975831508384914052003796853045967749473895211918084490683933209454108832790216221298476528149788003570504401164373481064440815356321960201782259108351176781888769601573713513908407189457747182987145624889265649409685023284431558069073054031025612288115557979674305533099550168889602906401932008015273883264537686980745551247380128292927567421697621190588699961238973205094052521069690862850354876933525172461140155084604727202835607659920597583103156646344146396659435071783645788449993441224048182297004690291692389519949068073147464287721074410129697993514976270136347101130921296451750132336806322840211680341268831083241156221445181371821666569688008410904803671751537327674554150880914095316610327702201351832207644898820087160840451218376132602991395865221448133263355028530966772093353207828017097866949401028994116096604400371011758415143877675527500370701951513995650820071217611339886180984909755575700790101071551000209106800846660722674175644618397640021221403824707871040857422279431425753928383271879327966526020235551976545993944553410926331712403481947653274154383499950093277903071444182216515338155625133427094318521832668658847012335650873392843336088712302291504006445527235105008748026679661999528697716424545946548838424456375272959564422723201697740864621304890840250506207460797391090383738174835220643940678246801994276797787193249192792508422297489808665557972900378536178604753101552841484167235864570904701935855481829570235176488438656606505328089425285376767687738251215260371874303146591927421788737683509592513028675039338345005997342906768316389026024317616010703698130786909152772481941191016831013024165463451329298556727706890893036585565861159991370843788839751648760589792736532954215234879536355793285626025612669728177437933277886785770432839731948550115135445955773198788571294503266956764053390286659993487264854170741230724208348328725774011163319730240423241754581222210656894932461666022124399893222427186581871705700094083665786787219260595485915454928389101580948074040487719178616456)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [6106201628593666295199568291018434260590495069911317257732,1725640653368707684344840021938043429026013291776972733265007601688076,86176734737,2703815797897605127108792688146,696951461847953952723757231786985519455763,154209028337650595318607792474071211591,5709518940237852699035452875738876407596850807,37930811762621257064057,110873255546,20528215269238129474915125757288061,168165110878133179377579019500530048641,2198846292567751008456303910548,309521022117658833593441941,696951461847934145683128665702587133468311,2297821045877411490272208756376,295012731384345206474022593,1941326809528665487540774212244653892318894175436077587368118631702349,2297877871589705897364448059214,18824215515596848235089192433196879,115392894672222181399886775884119838373176207480044809018395943975512804726475859156967259,4630230415368396637,696960766443924447134867558467195954995039,46606500189780085679845414080513540172988222036387804104564586,209897016887787560838114398491721100798114649078840760207030983087414676168600,721432659370141505893860683566636347356302435292159900,5709518951537507756342307124866482275775061921,1600898026291409958508306162466451188755583303113548505377827378615271472227164073,5709518940237852679223575363302712775100735403,152877284986326119371625554912179625908,17769252868069546728704124511461303,19879029541408746163170840785493946,977892661535225549926167715092857856892893894529513221542841444191920419488270401527636959201,113900257059386240083700073094760328358363976218974251962778023637085258176095938373099492,2169094623128908082671959941095,2421144959675659449325053233888208323917989500080452593426960350023219352686123529441825601619183088099030538005305630700,20577707474548574259175198122789305266815738700224236222180745064662049701479282898722236256545983383327498185672264767643647]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 3478472146577725356076319894754685991794207384005826931041576929181695849507926803815240231067491793278098211308894502308648775669735437849997651272939112425054011390960735903126948717107587598281662193428616998306151857449781288501050501734259430220897718892017019173470429296548856605790927561423443380518209782211783376923833002932974221371758096845755363623813346544016070097768430563902396241340394830526629264454625827065256652083765817716948969137104418228804721959665938530443490359661796263004672653688133555529082648967742089505084600844020472731142989053367354521911168198568941670801548898084934669270113545602332481575667473383619088736928171343585148389318734319667381704201101877980322031242156365309909708225260212861807938758187625607430422939156514890996259834341769167675392683218075538821094844930350000501482152404850412109525727635399324823075544356990197230612078595154603636882454613100312400718742241364827317415769862333350896983232149861555557550818937683243104783282872094625432024131910571778626480119401975447318107066473964322439965970373948699388876566119684275339077732862716392728428774314510342589618633685426711232751529209352682687202185421255447836898762868469311184173429037009313691853173067036488336829459988976914348200663267401799710261899150611136804956863260752742466186005448249370013731023978371340017506097282891507381066965937055707089495242700346979528572748330550356507738844930437285947274732019971045080353599944611022137391296812107543873064538416205918425583656068019858934031505525840884157635702277270383877681470635657267904308713065769330057769051554912628196949536684643725709436342825960494130269627349646523473714710465444520257550125116064451517275383341238889875942738047892166367992303800497642625541721936763429074311129476243613441089789177907234830295277680761593107260248364790414747628123648196444692789659008210542689467195876236591977901076035652653116700559615776447024567107287929193450682488029719965122056926998472264283656555670343937134104456364746450370726212467353698119979596820788914614390944746290075461553326426235009439290854810813545267209613180585938778381387401794440213891033543800570886243201622684469959725002492291383320590677887130229327494452980043413817147655225569383386776609663750698921256889949876459757396893036919278110296527409145058129870004751387650579695034500186937087294595069230809070624280755071296592307014844965755141703102222769273987701501883671878072167982808075748030127657798410776549732096867639210701672651743247751926745108458493047323905646445903071428023132743725746034123437594515826334878631553376471857255188858122059108521922263061893482930882188463383274791738806384073004323636161158333407335225125377560273916140561511623475240192881351521391087944563178100090774097823011934402688893865251716443184688497887020143581212448531795231224509357331657409228285952560)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [1188531254173361584019180626124,128617853729296900314513444952852845113887450472659,25962752021862809779247376313065691,6958529464702813923660025885168254450630271326,1252378030660084130047924690936283323933023,2525695111020401354020384252258,109264871779,207181482730033853858966222158734573193838145057588396902513650100145699856764,2525703574386546343166452048268,3496097430124626995241842909589,181846662331170684794935637023646106397189052136199329098495979986305287365065,4268572016704991837811397042634,181850969357896998268874678583239925459270182952287530983218360194926475649523,83314871532340430010439117981173431757476258914815]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 331614587303852037630294932860247515163508469215045860037527307159993192640169825737198169951039995531749420101590787749021328415920034941702646150583384926118210251432105576292135223889606995640743482945744211530014182523258260292820818052747347784675864093997517653787729819085620148420003168815414915414677295113274744881827678145108337875082081553761482224134358503409913850858824496573774667889995581081082485221062315860502541979938539166965552199593854248405961014415203784135065727053354748001099719462606241871840079735757379334848208999757890867446917422301418450312252585543345267391329751301638334022619957616136140562931876754495818901419560969246899214599791364065712166288202327342073890185546555529895139653285678148144373731777888006704195443614133202558351495950187083004575097655415971723044949162728123151554071403478127046172361748347343622190891348417982643781131982259661761956281323203858135208141809512831962854857530745387020647005190626267203639416104748077986638223929217202917131215035436257823345792340923488761604215296305999660494990120119220653682773927481964411858309083766200366043580668077753725694217357634528526893956515355289600189543815960121702921285865915296658142600075136060213246073644602644866681863417553679773881450598197855512802273176613199385792407399857178295896608057076064291653976795857139955330127702310856716639454174491554482341614831566940620617274763831898789868805175851368135643177563627606658072675282559433120182516191478119725538484540181449897336536058345303058033349296803613881760165995829936662635533795097219459150559269150443361450410492213238515526719252532159748519689883799121385549939232942595783940708575099684888707842118999765526417164866403842261541078771707750530225567892956813248717122019857088056856524877110676902962403433240142440831209549794972746038415412313585047185555170204984904419401370412129569192468619471966890684048728932675805172661714095951892934526045109035096485776903612521358702757310762693562536697179437781372881290901528343195961851612898648182258968070591986962173324550264251691843273160226375731338483675612983565161628719353052442502352395073166084329046681694317353633534080486275554561454767010105029437348694692117825351717064115393166345491152593053735695097993525122466261067882711429773990395804477435116713698806778792568595170609822689770429045448887361280680403266029266581775462459157631243937163668602946989147480365507815434518337799425334072286159531809828879751887691085684351670833665710332493251815310912487720487100664491814815690815136918885697711742791824319762204592153587819851347829443652679576774317608643778645848487128576649065134083467135896967736477216503653771495485729853356625867399492892109305014790990437569635418755688978103225810849771256474190724490506915813568483761268029133982630991164124707837)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [4053730105610936858,2505891698054990032833519493659,3477185777001832988,2709685289542458721688784142224713366517552791478483903079571523805727,2535609509748563515424168223264,30992789678531565732224317902529057,2535598631334684396218769941027,309521317193497621741445668,268409131166235392758719024,25962752021863400093087526690988681,4558194827937653463,408631243378674059595653848,151546272009728555187592467741438780293,4486062457981248414,12142755250042602016113700333358791911251974199431933627742966487059871877929772426239]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 5628693235839853152384812747675120457379559734665441178252568032224457765123106459421729582230808565809096650870399668640866798402118148492168348938730682758143039518580650690547665538297728922522255438537435601552418133918131360492591185717709279701841673917054860745946636561125801378641911701490074177884538200524642354036098145740244390135477896745729481665587831055519581106761168935742301608257294052652436492788948221966462365843465442168350714022337283977807404543753180149772038521469934596257139035449046027079921500802015395922248136995040514089323983671937563001960190308992626705336633194927659966442421192014470693378300706053268433714678303199377913600283544436751981734845177802167918402429150847778064853258306657749932842375102504650489062133739005401810274768675423572222218807156712687113715072727878132167084745618928184759244363203251083371446457136087668645039514625186064082923943379811501069830607637802552889886190016136860485356094985705761531198328104669063223113367160880682726790478726769851465802582044953536672771712079245472798633714147072717663474069754376070632770334983497574868321733109986297973781210858509729523797357767932189556812257450824129941444080125993306029218609251154504407480418731261778993617050913348187142127726772904903473488006319427462934454452439216003694845348327964220943768094099860594845425972337350094577109648798408951674006319175593889532886639796828752134339396081107239473040998787992532513621895819098185753428975456405409016234952004774889226149170059463616053587811592543483890788873690045922697828578409440472423147974344493142041057261281922598915926464959036447292748921183064651252208973876524788212136218587010411800242066822760289359613189260937935373009215866341909876328990192539417804852924217638087157855916155086112492689369277846506938594146761300407194811023387803866251776970595052911161834968748655988490881116109367137448412371222859196937522029024142917128679272273329282449704152677631188638275850658411640171157964492877568293236612686295456975930724050553603807270845473727276155030522095416081856758917961319715500691284542671492053122601156204662526110439723590398572050587549925133807537176214862323110813701385423502184559654791972571608234328776768086990285654194069361183082466141163859233570973719131739838262099141533366545214249683122500390607527841140120108013342238007906241332909509793509900870442629219589096502353735411293644203175573599440787255611296732533619207368640532228631104800408354997911684944077577327882515622990744606809739554363981914070577965973426432239346745656762063882079101986961109265555154869573828792224040943619172575053452259526856155422833047182329963137042573391993868097776185490319884041831691705114838792604954244274077000697192852856991763627769580009879227405699578304261990756371277477726258043622395050475394150045345)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [210649493819422324749125979240483817019777013156368728658693760005,2535609509748545494415703974922,116241966091,17769272708964230692995013687256078,19473460614978174432408318884717587,204710766926724447042561641839732597780,1416366628672050859461282079768,79734285339,566283032220008169602302832807207791502365,512426377749534,525629111018527,4197856283972641824,4161697735453582369,1725640653368707684344840021938043429026092529611483940417379764479013,170161873994442466179797893304043381800,114096055338,308312391481975981499982892,899402122273838,4305949251963659312,2466271570397674159642733454386,136624114196563489768809524,2387028895017451634786293785653,2466273989577605115771878155319,4341995669355963448,696962762152078096797729899843332247856186,483584644230818661539488829,4341929690601628734,37634799049756088706111,36454621823983316837440,1837688551903470659,233350872999499270508749893,1725640653368707690331881836097789146196783697790708383135163287282758,1941288268605760148672509813832,2386999877845869433544270586954,4125660133211776075,265987294922175630145365068,5709426383434050183961513325409491333341979725,38223545452491609252944,15496580163169585144914,90989494749745488686139972893687323162422713787482,309521317301597208548680795,268414002115584923433706588,2387028900625261846389479187550,35568673641508608713823,2466253432968172626920232625248,170161387038330474272429762144750543971,165508440015974743823581124602083091560,280497946928765282983093353,20527967600221025729235321494873198,145086595456465986609489010,94303002872225142986122355,14136448232403685429576539853322772919866394043232484827193161285950973046,165507709839290426558683318435694421117,165507709829402628183751960344133837953,18824354183020596827151089210172548,2297850062753575552757534991494,2297896003263084653559863846024,547619341640842,1611625811265484401656843336525623905756303,24015373314535170297297300772627601,29856974740725743914823576639251603,15053498017437882459285,111410455702,123318993718694878373946530,301285513897124,49881743576498296497317,3644650234838872626030714561703,180795939665834246753675198585660187817,2505891696283976492164765721771,267204928253599370121389228,543221297063085,530027151369392,2535602257226825638558922712242,309518217906306064357270708,301055737168986063921521847,280503998181478780065326265,4341964877123036346,309521907597407567254332603,20771485330147296397661151242790078,3981661515116881087,43978208935183190893761,3945564532533765314,4522029688794064068,2535607094701117617936524584134,22068054023492532301205824300590279,265991426992848141084927176,17769302419521188667083925724996810,301272628995276,6827584590791976141,70130347928383406217074928558654804710390595718862117570523245139518763511433125003732176,196746675852932890249005413443678971091,25151356598887265412911173146453204,25151356595260045214190716010341589,3477198971946869974,18824334375979673022966373621572828,2525698731156419771452791727326,745470494385375,261158675986180504375534816,101748155618,287757110125100595384100067,2297892380175551157742910842084,309521907705489559727776997,890606029251817,59768765940072509023467,332090902193388,2139382853850607218196996170991,20527977556935994590756864205923570,2535609509748545476823517930739,437644018459892,18012958767296393408820292639663350,2337458098201017983711630763255,136924764105629008151792267788193834234,143574068516793991600354333629519996155,4629973128034919678,4629977519638979841,4629946733313402116,4629964325499446535,4629977526081430794,4629977523933947149,4629964329794413838,309505967592638138383541619,4630243625345492340,309513052259431098070607221,309513052259448694551618934,309513052259448690256651639,309512757039468324679853432,252682173903670529875289469,3981641709677192574,3981659314748138879,30844685631837276972417,4630160060314035586,3333052994590614915,4630120477893862788,4630089687273317765,4629977527157007752,4629977527155172745,4629977527156221324,4629977527156745613,3333017807532860814,3909478559836284303,4017564950893372816,3441082206209910161,4629973128035968404,4629973125888484759,4629973121592468890,194651372802360576362194335,25680444102081852188066,267204781075763407004542373,268409573888082164520527270,268409573888082166668010919,268405146561409287078225320,214005254827404767355512236,214005551038265018326492591,214005551038265018327279026,228514431760966088202823093,214005549975309946708338105,25680444102081851729340,25680443983321711027647,35274300348855475545538,35274300348855474431429,35273309453579601814984,268409573779986977370613193,3981454775249937868,4017696907860125133,3981663689977636303,3981663682459215313,3981650488319682003,3981522959197939156,3981522957050455509,3981650495838102999,3981650495835874777,3981663689975408091,4522025277055706588,4522095662174447069,4522095662174512606,4522093462882854367,4630252431102322144,4630252438081709537,4630252431639258594,4522157244489344483,4522157235899409892,4522139652303300069,4522104459341276646,4522152837315962343,4522135253719852520,252682173903670529877124589,4522157248784311790,4305931682057758191,543222907676144,4305900887143359985,309517775130387494726542834,309517775202462680950515187,309517479982482315373716980,309517775202462693835417077,3405132568928986615,3441161366483707385,3945564532533831162,3369033377931732476,3441161349840709118,309521317409670403855230463]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 119047006875023387359296045675325000448644269390905904856163259972413819002203979150354607379732664479802001722216207783765189231790174840847797691252335029924078968290034898149065800551389336941526051955007540733115600356661912396817404856519140814643633290835161216165149353483063944086824819805288141903594714126121313140656211795547083499137159355540266584548729827032927956778894902567791340643494641838040272769130986414015163164487623216077167203505245591158302805774734131485544969450564275701638301333661096548579090119392851152900086460608923632468807659396383369146695515132435088006558888092132041860384856060445039502303870936481718677960280374587890928681550547662177115497258889766180140966658128840880296920377304294349714125856345171200050324836911001530960360019755046757070407351160425686425020761235869537501646894733074895390383561188788810341677677151813365277826646812641274405806875920098199400828600975969113461723303877579972746321844121069116871664112873907929572152493448924725619064002652087867049384400023035447363414576816952949384128120459030839877804710033488083731791505215911366462166695190261536889152641167511837241705685084762255129162512104663627462032609618485974703854192922650030768551965111206435006615950283214159584400678417533316048159395960409182082929353776677122619610124843351096993717388897065282699587208080449134336639443929131734247946932838435902888073703060456203525825361178492846530390219963033215610571993881291280767300346953435269203574015183079445108493478352263267153253467347781922656906466899052335712459493603366439599970687151676877063200948770316197638862262587802793272952960015694923476154761142194453507204684290524816169801495719063935296314451183131882502499215006125849693834914981900066940420621107117409766242913563203654935839874816934155805677382646736429411312745644363150462471223115702438148314206375282378895608214674677098660332907420918285931849980088722527321056136805258766312942749790534808726292559899174227983507123082484631871384459481404381025531264850208790035670422692478203453290226410908757824716242632053135560798486302453043314097555431377469621215891390180156839705255057294562807246862154133032048269420993940624991895016847566266655038126024986650372660332803136794327064306297464569184372340649497048028324196343248241496007265762018294228995976468839463043973329755828075989586428683859932528948328497273662137090950047965992127416032377041036279445662083379157894909995649986142320545340183865753007373243186409216151177815683405713079437220062557187696399618609757286048837535483129907489723974555680059492528530198723076091040886087442046939330836779629969076119516914610315398400444509467829636149872150922264889173342012244922579057244211943878689065868357892938946472914435802493029211074726578640676129255373306236777646031427715495998650750884088131217025229061189670904875683221280391981773955456274237582941006355024271934893681599162197376160414090295711699340527112262010117762863990346384624637333927293199562904765727372596244467171728068845810657403354074373536917822924143171346425415186755401614494613556155238635142396169092828036414365756197074576006037072273295683671032659112670344617111595327256911908361155456043920725997843753911243348896007353133809211285609953322851508589591933347790905992326247922711287570044084195850822558971633269292598758804194320668029903858687430290217475452154704715718048478800206868408830937940206636871874205572831616014766919912713204797733797575772259353863466041105857093174236666943725842646832000)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [309521907741522755330188800,309521907741557948292212225,3909597292329707011,4017683691439859205,4017683691440449031,4017683691438286344,4107755703583057418,3873533306106816012,4017683678553384462,3873427740104074768,3909597285885683218,3909597298770585108,3909597292328134166,3909597298772944408,4017683683385222682,4017683683386795548,269622632751021462909855263,3927547935001060896,3927547935001126433,3927616088884127267,3927479731994142245,252682173903666130755036714,479441564640811,301285514159661,3909388378676405808,2416724951802160397067651655219,2900458903957939766,3909335602118272568,2416739454630982141209595356732,2900529274312992319,2900529283439797826,2900458905568814661,3909388385118856775,280504588513333295662769737,3332927624225498700,2720464454055372367,3909456569066858064,3927616082441676370,3909531328072918612,3332995816763434581,3909592900724074071,261155133526670053709981272,3332804472480736859,3909592894281623133,2436534410725429974018302944864,3873427767484491362,2297893588805898443058186036836,2297877872327521595109885617766,214005551038159458767775337,214005551038265011884041836,222465965343991384744142445,261155133526670056931206766,261155133346521670568650351,261151591571659518334740080,265991427100947728428836465,227301668694507496554767986,261155133526665655663470195,3188794843963336310,3765255600024856185,3765255598414243451,3765220414042154622,3765220415652767360,3765255604856694403,3188794837520885382,301276923963016,2540322667446675082,3116801011936142988,2900458905031681679,2900379739120739986,2900529273775859349,2900384138240992920,3765180831623554715,3765398545663272605,3188689284404618912,3765398553447900833,3765398558816609954,251482546053851139497535139,212794558642941571084330660,251480184870609704674928293,251482546378114710714721958,2900529283439535785,2900529272702117548,2900529274312730287,2900458905568552626,2900384137167251125,2060101495058054344292986005177,3765398552374159034,3188933382428436156,3188933395313338046,3188933375985985216,3188928997266826946,3188928984381925060,3188928977939474118,3116801040121865927,3765323786657212104,3765363369075812041,3116801040122259146,3405062204747032267,25385260165905920206541,3188863034353788622,2792559461285111503,3981509762910922448,3405049010607498961,25385260165905919813331,409066377291476,393639928440534,230930511702116338045527770,230932283436360483549980381,230932283436360486235121376,36454892057533815170787,230932283436224144108136166,31583546320850542110441,33798290661958259877612,33798020300830587266801,25680876447639637632756,2684437855522793206,252679812396165522761754363,35274300348851716335358,252682173579406957584361219,446422929811205,31584411011985441072904,33798290661958260074251,269622040887958433879271183,61206669072,4107720486730082067,4107720501225596694,543219953936151,501430726403864,525627767891737,4107755703582861083,525627766843164,4107650132480370462,302265105187860565846402850,4305942654895007524,4450057842971125543,4305942651135797034,4305942668048344876,4305942654893893421,4305942668048803631,4450057866861881137,4197856262227502900,543219952887605,4450057866862077751,4107667734061655865,512433628358458,297430878405757004621752123,2297892380175551157725460440892,280502669691635288582137661,239391812262298537112512318,280502669871783671723468607,280502669871783687829595968,309521317409705596817254209,287759176700890805498816322,309520136673969680592414531,309520136673969689182349124,309521907705524752689801029,309521907705524744099866438,309521907561374371651921735,309520136601859309996353352,280501489100014571170834249,280502669871779273676957514,34979134424875807450956,33649960029864125441869,33650410317244331763535,296220476486242743630178128,33649833856485584840530,33649960029842918647636,33650680676158485604182,33650680676173249685335,280496766157000580476970840,4629977526082479963,4629977523934996318,3765363369612683103,2900458905031944034,3333017806995990371,3909478559299413860,3441139385647507301,2900384138241255272,2900458905568946027,3981536154948085612,2900529273776121711,2900529274313123698,309513052187373504032679795,297431763849446150641559412,309521317409705588227319669,229723652944902799149246326,4630239228372854647,3405062206894516088,3405101766496102266,3404994014356580221,3405132568927807359,3765255604858529665,4629964329795463044,4629977526083004295,4629973128036493194,3765255600026691469,3765255604858726288,4269872090124396433,3188794843964123028,4629973125887436695,4305962468384450456,4305826106662463386,4305718350763730844,512402485684125,3188928997267613599,3188933395314911137,3188933395314124707,3188928997268400037,4269916056362428327,4269792911060117417,287757110233195782534014890,309517775202445088764471211,19311122117241477588002379567245230,287757110233195797566400431,280497946928769681029605296,269622632751087438440933299,269622631183768792584923063,230932282589547414162483131,264782796429229480903387068,2576349265979254719,3152834207538489281,2576230518723454916,3152834234919364550,2576349278864615369,4017487970315478988,3441027209422120911,4414031268329301968,3909592900725647314,3909592894283196372,3909592900726433750,4413996060066457560,3837394572687583193,3837394544501729243,3837394572687452124,4017551754606356445,4017630922664781790,3441091004450416607,2792563859868559328,4017551756753840097,3945494130235156451,4125677733987756004,3188928984382711782,3405101782603409384,3116853816680785897,3405101782602229739,4269916069516158956,3441134978204641261,3188933382429222895,3152834220423849969,3152834234918905843,3441134978205755381,3441134961561642999,265991427100947726281353208,309521907741557939702278137,3765220415654602748,3909584125839026173,3909388385120430078,512426378012671]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 18521589129307365480445325654385714075330707112615334227758692105832792490664821034791011090333351248013309063883850523466278536305888138580981715537538270409218022527514260758154976124843204402787913091502045269300844021923330776406847339907306980455313313421712610124324290041877633401156891839575995153336531381152798948763496306442714938662239606934911843190411821948782588806664062607726108348887731761356665972474287744376054783832142275059051740487852324274073850591151121359203984611442035344467894718700383419526150202870551301159575369571158388300355582859176003710407062191108594864270016026385316092016456465529981227059467939552875395640365186261191693128288608605130749067673116390771225843499389391569424237478064973728133653233225879283267215907174441332379391221452166301696767580900289151914712879092891513150898819159377777826912693036670855782107350705279298688205537454115908950681672798242812175333375936249076086256526099601675852641506951622905539834226200876512374797372188594644901893229661455216965687635543772921092925650943597323154743566795077602289884849936779123042275826687312845744518626662496370766892719787862325135022451862002325072461720382561412094980576285143250613967627226167135979455067879020440485501433927286973386867974291160423720633618657386190040223316837674117804188451862870433096867228294422789589501309759096639034801085503113165289583813475071520702310035679250128560162988951515045382490162490502209100029212492630258034630064681142671467788502492969505133391604887113555705138602654514565049944092892912147178141640204202461353355807248066120682499573433811270032461828151654348464679460566940063129230687328735616712416886214556825497639682215922431793863930701039620559955984271150987421978782522296470761535337276745094297552491633189662137267418850308229038629459771387588538481845393106747502128578982730664745859059328953729560333634668860086168966444316709755671902412944511493219405905033794636172593270088010163942599698382041709708190136679561375745203821002663405272483237652573420437925542934823330327053418772053061111642060477965703448812794173415915260835176532323919714941963270093872893869946309862507679992955701380346234985873245453130491808773006289882720131094638171929993715258294322001943825319771031305130848567570535653735975000785064020549959873290403159115282366968034183285346676380007524437521660681556166594441572377778100383424862397857797285310450075621360792265848371689867163298477687742960721003220270425793074525374089597313599030668955856017233664051474700022699217395612403373435519193720145718203622757867811861887974000157808528903009065822880173573902994133389128446800917379466796412730736625839494598245032498416322035142826757503063558596909284027128044746548331939807656564272402182373712548710876094114733383031360036556620334620307008859463271456510459070365300835882157039914782964401943862072415780687395957687078278168130214321787000993255976792331662978136576382828448028090435424774104498682013685023878557160618350984680236923152659577405580907348645780406667813155746723658259923102993394647746652731584759568420899757311993982082914302120734148518894684481912841018295075186903974946125065815906913069292469128429654310246207281924789796660460792372160923450976570044474378220033390255453866726413814938617143101282563834271493054053551286108851998296963831472051426580964979000711359139593885006859057259265762091256831785647577158401664912437035599660995299831571266431705467876565378499709726509779479315031813722193949499941155237624995909260823129360870158773752839356542947033877265396497013235079256353737752145390859739077822080177058859678195534769330575111293719985293501022973738990728085528011859912360190985321363516605647041270203183377986339303797412980987902)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [512404633167872,4125765703508961281,3837500125805291522,3927616095328151555,2357306248504818227780569212935,4414031244438546441,4630252437544773642,4522152850200864779,4414048854073026572,4414031268329433101,4522152845905897486,4414013669700937743,4414048862662961168,4522095645799884818,4017692487533471763,4017487970317051926,4017692487531309080,4017688111767103513,4017487965483640859,4017692487532881949,4017692479479818271,4017692474646407201,269622632751087433607522340,4017692479478245414,4017421994785974313,4450029255668803628,512404632119342,301285514684464,4197858448363497521,512402484635698,4197856249340241972,3332927624226023478,3332927617783048249,3333052995663571002,301276924225595,3765455728591448124,3765446932498425917,2576349278864156736,367275274283073,314497105537090,3332991415495698499,31288362384674610128965,4450095250794096710,4450095242204162119,4450068853925095496,367277421766729,437646165944394,4107667734064670796,3873533320602331214,4107755703584827472,3152887011477825618,3585155595396982868,31289227075809509156950,25385692511463705716824,4305900893047826521,3873533320602527835,33797570015628197406814,33797570015649135831137,3765446946993743970,437650460911715,437642407848036,4414040056906131557,512433627310182,4125730501957003367,3188915817355159656,33798344705139292809323,2535562360018068763859588491372,17688083615570288263451235578554480,2268164891171651819644321146995,2198811229291168951014592620662,138253261795981427921604482421783799930,2060103912909333360347936467070,26123129928854301878400,2297817418804300265453525936258,2297893584083081606820726581380,2416744295648706349200928680070,144238438878159017867300909798227060873,18580826608815361191197846940166284,2129450318431083584368109627534,3351067360617834640,3405103965519358098,18824334366297049602509476897499285,19797969269954055955730466092886167,151546271742305698307154429344836233371,268409131166215599398267036,2198846292567751008453884061853,17769252868068218292892819480520863,19229863704042366152765728429975714,145564583799131371315399235901510428838,2535565987089810747016990304425,18824215486577610887796250217293996,2416724952687460116190661191855,37930811760418203609265,154209028337630042398362065739267188916,1246933512789299564385219461471410936359097,230930955270648633970600124,2535567196015017806108428085442,264785452039681386505578694,2297893588805646221700730202313,222466851039882109361858764,3351067379945973967,154209028317853218569318023383730366677,2297839180797218930679503661271,28189813871430196996313,297430878171479644713199835,2436546495259548225607981344991,2297892375157298020988570839266,18824344279500281282951445469210854,36454621808572435507432,90257895941971835465669024668901852739062386403562,2297839179469053311192927578349,1941288265506346599003325999344,17769114218784408734183412611295474,2416739454630982106018782128374,280502669655386572055914745,2060141393151948773325040789755,287755044017583583394179325,20771485326518009316701189696137473,2297868198706238467936451569924,280501489063765854644873481,309517332408529725697304842,2268157628613750237583406541069,170161468306615757050550117569463363856,2535581705044882011532850899218,2535596213187861140621582280979,2476177509448409477745232324886,18824334375979671852001866019252504,1862087915369969726475074545947,3441128381135989020,17769272708964230692995011267406109,2139382853850354979203594332447,17850679627809764824306679188171042,2535565985909219126299579001125,18012958767296393408820288072591654,19148694439457835105177112855619882,116986181899659200952708370648818788654,143574068516769809541754613398512609586,433245972113716,486038634408245,446443330906422,525629110004023,543221296048440,512425843665209,78930634289173819243356973868100029645467532667195,3981652687342938429,17039163253214665286048025959300621792519924031,309521316905196859665426754,31583834590809112422723,170161468049074655983421979827118713158,261158675986013361426409800,512404634478923,309520136169443361992223052,1687998604473078727803331337630765634529613,4017677086317029712,18094088334376849759065330410203473,15497622992459378887449708069792083,7350072527049861461,18012364477489683332847107039603032,309521021757150927789500762,3351067379946760540,2535528505667036179848013752672,2535562359131760216423640476003,123318993844806664131357029,2476109802223759500156074862950,24015492193046716318271363348703592,2178967920002462746757592263017,224883816839087837061589355,2060145019929407390690621008241,25150801998122445363827561202395508,2179031993956454124032967059830,18824334327616736109313106875001209,4522093464225032570,2139417912699249666743641581948,2476148492572930164688172231037,115169601918,7278065515646724479,2198842661361938591794544388480,2198774960631064857754510829953,147561833594148892574213374202165602695,24015095995413450630851536298912137,2357318339239943043799251167626,2436541665165809574269790857611,1251176939958848186525554165064281836862230863676647830,4017677081483618712,32174941154674531903897,17525586625236949595584543513651611,2446445185332446406166096783773,107651115422,13283205156062256834975,163514354633365198870747718323588573601,7133829365453171106,1743231160946602716378310388131,1733309503793474187024256215460,1881881654272096656244790405542,36454693894751898053031,120900699267531452079810984,32912919032599661193655,9634869378224498478520644338788662174577863098,9634869378223768222709724511959687037637372364,2139417918306753822699708754381,158196712384442183514391034913785948622,170161468068884114758811227460225968593,696982702600245922547482199499812283656658,3981652694861359572,170158709522492461382470101876393912792,20771604173598960740253411202312666,3441128364491876827,2535562359131760216436525443548,1010225570799287431665204505053,3351067367060285919,116242295264,20771396180328070934007425956522468,170158709284807970444755550816267151855,2198848714698548452060713396720,31435972403438526671345,147561995922750363989575823342781245939,17526131376888578471317603370150393,20771386238117260482927595959036412,1881880445346817499950052289022,1743213024402905286134869797375]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 13660670793632309222021586765449683978483775383958931600357244015674158205649967658618534638573214568545045853970606720631584349045195654233402085130191052511434581890682248614554117959063578254708686650360123311505423202916120362304552236534468018401532978222939993785183383067820763093756426688171750637693052854938034492166718208700419878471001976803292681359299576372464433552148019824885517591560019520107144864772538612022130115629427084111217119083589522358634640053667525028517315921570393500236491473248265051607822037315264566410803210067296502339911749736699274966196852314234513251917285231339234663365949487178218133496568557928853442893565014549393770564771450254091122981281415593782119921613602190568084537312820529809846029242476086094293737605177624989709696707251467380138283973054111784675631013048064807397765265213720096272296029053421702100752641864935993187618210977161099514025152486543385724876958219183731162650664627340995691857355508795809718279847161913678139493222662857704561974163700297166637226641401091121215128662689925090575148868305889350971078652087453953147162049124340286684136810222139489578460337286958312354546110127171430531145211141992159730818342935193016460340239055900737361196503705384741826793007279665323448966667916987012491790258508411043023220741849749673176018432719389952118914962890324969123254546526972004311422956427393394558124098642197513765840364781932654535742317082957944454678827373018696882825974036848650734451455852120948047659029497671465311716613401407828648745376702434957783391037754250271247154124583746606055414306996710950362887158787976873644004290835433233278948327852741843990536150620745374513696105015575709948933696135972336071588277178873626643468853517169800544168343508300966573769510092956938713727489171565973766148314904915327831585873323116842861914080567246918759190683780388828792306382927182364642368193749476473765072978432072998066508714592512197473853799613069138710406044501009699264406942487956613674653764209927665898522205451574791522993829433733942371869465230600180697019628954195828507246292445840673254786456206335296660112578955128711315816719966987017802159550540822552315441563077421631698220036373102409002777361591149384203543857123881642335409379069109292863860001331686493749040172711418816951459834466233353626865305846092657183665710577140780537713970587392160602599760006667798598056826786690221865354919661175912769213836147758331018568999675288893373223114501625948932150272648764727414489698692149840108030275847216089042769731904148098019597126734935137411274867422152061262394340766613599357170343604918614247882126754115622524225709639409357387498081343749726454038120918421306322521124406485246186956248717242590482101072426186392969898848094276051812929568946125342158827529997915585905209603884493820210662217012970791705393372538834416962353923263604483123607646277835789202411877357548870067929635420377485324166648552189381122852233130532838020642592786839020677399603877039036514469017902808641171324341397661320071581322879446464843390935221211414219540504447255633506477972906983260703749623864679807802179446688340682029200364169900807151170043199647322659202221070779351407256653910643690264844876866365358161918504428570443569275727801532228762876198927071726548761906355804378761547745221213719507695737857544696132477633017223263404693324623210844873498062311664352188610053897118042641852713297099987562422641060309189825898207940367633028566102194736933951427369497355745561852538868196251023787283014705535747598783389539518100829945562666267584115729779886719695951156587014108889489346624605265889854973)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [2337511298758914878794939247104,2297893585853806881937013778945,5923038072524373760306327108921859,18580410573913156322811114636978694,1881891325678581498091963689480,1361277022214808978816332750224015239948813,1743228743094999515916443068942,17363327370170320455441873851918864,261151591571659501154871825,4522023085813967378,228513103631527124539058708,1611646417706863883684205525842885911652885,3927616095326579223,1393963410709758211952468378280476298455582,730409566418890087893854662224528829734150446363388516,196734181868789448009712799072901081701,13202656457175300755614615019673262685658753639,170160494651923198763845927932567792234,2535569613868134216042944146027,2535569613866404833786033875564,17970635934069865203995627346817237773341353579115979260065581162270422348476048419441,7209754856348364977044844979333514955035228150408504448287318854464554015379273951127519912733345,25151356602513600131845503830403746,1393963413062993148157313152419612077632178,27720392761580606543664198233353334394594834212096237837176461629854001902,2198811228404356035635086633722,2535596212154843496669681036094,166837911370952253904303206487331187521,1860281353543534799493835046652675754066839354535768349923702950412504498228636542,10884010597707948059514991766148868309657594756,15603919822041430890506511776335419528296910623622834152320057729869246834442959530984,951979287005245685553186641432116250838492387342520960679617796800198962386863148007836507597300127968255]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 787003711462118937772203385178697343189668031841534420912074658110094273962877270535184163614883685894908441040197871965706599858016328848936903935626166805508015420415490701332637752620006267123029638081359715165573338492428541326456781583849320305316000162532538125091803251191548124040348206275373462122931479529096965626558975853066270515405275233662139873843332220491397718219960509384630847079548419972081340063791317543505186414880299497332488721528011289769030776826299180635937620861916836898027811529899440934835611802803244822173744593751296743384497367362105548741144092636851393167175257558380283986164218199755102963179025670441856506814653751973228812010685088075089524381315713144580931218380508052490106619338845084478529436180224429054501540616885464372580460901856306295702997408458753882114856192243018569174260157896881340437043089748725808857820126783685315654259010805969051127027388941553754316086129657044721445672341560521161133955648466200267521074655905419864159893921077346006642137290797115760455858511481502291668735521039881103630897257336932423128786770457629810263447773894402805046149008241185979150958286440103686021812961430557497217081112009263265049017230480342348871829214666897150376260735796711602428958845514081916116733708793243799264455674873470520860037240037753740598776421939599209446521391106261026479804298812964877621878954387799313026542092254564684388389787704105148991694039195726105278470119836727311114478772941575757023028745491958839429848670084965151267132140319472702326467791630800340001749460646863685255302355048697836101492961164052387203560030898542481259061157153461192738564589091489639276840263000989136975669973372222586184945303404753966649381959396238505706942557601895453768872767735874720478117305363715745361560288072542228871410494356842132386188480845253965051177816149702578960239910965101807295614024929680934053482710367757939658522555789835005028392355616635017952396824025076598423614487328463691918285098506827360503959200123475604345377340955519174460917241392415923271847314663401863179454498034805827142747322790038960724019580053351335508456271589279514846198439043282908829175289270816247715726854533753671426901788896551077438411873977551547114707236116321860342070478048470649700563794401925970076627703266448099985486081150717669939395476537767310338873786810266021955920957384747268400525495694424848022225572573770721256722143072856338696039149707198855652456132983835828770605752980417397356391528343425879151767896289200883288673133064352798046423873286963175470576582431614447787349176378062821109798462605511805441230979795417834458306054083476040069310191313998080101752827631591658337668812847450389798732426771813564551251849452975868501327795058910186174182074794551873668088758553430258770230162232412207986040608162982266774)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [2199791259690144886347484170050506706627623,17970635934069865203998922975976846124835290000991937303414124883376085034303389641768,7277944553529027795,309521021757150921346526421,309521316905056100699352279,2297892379880042806245169835224,7181362680153204672520265406040659450567339239,3568538502845886793703099071786162175196015850,170160981390135984568207736486223392021,3179126742034551938718852459816,435604634599296103630390143554670028926249,2297877872327269378150477344102,27720352315061312906352194970464026719771237037400490946301243509560257996,2535569614458574141600463334861,2297741406247796721393042659832807479782863,127329988138437083213687459644377902878962745878646503070164430323420569499430840824966655]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 22603464252327108723146313551419527526478658942964447181026056811094619693369625585569350359017341601637064828349486377839397563357059081748179299936533929440485876048140875510070985402020282603527753494309020366118153373996531773126560184604444944560592149826547123087807779612315418080742834397758203129377132797931046950136249517340215823528299456260438669943748850547259566869088493118218144943352678021692377513659158099805745748952389348510888228260674944380422379436575807984810797211343780547106735436018757153574919232440681481741900637549112393715198397885028442625787008121121028954390615459052793345361377667880872213783295054394590126864440274924431666022289742689411612976909569276713273856297218868962508594926448059980321849919451334881545072342380225185369902484436207814490234141284786005552313869807709013689804072785467088935978953380077906489761997450764577706940433600450555315203487855263052538517987427531334455090813184965450252321667688818732941169696177946575485014874548699170273034782633599264800842380037815211610673207392907820711179214185781906403241837101571034969584515807025624258543132280631941970640258095866679751675914839210584025153874943825239918434708867035109024448642015919084313582818575616843642865887857155176967817364122169573458395705128133657880761814060440687533279946743121895695535395243665506198918410056245190405095007874847938953479335213801805369217294196031397475106619741988372359909888204897725710525874584026995808745920854681980814718143333632742316667511127252548304316851759168094441217735115721180210482381855770089264206680457538599126182604585322332593260042079032828393592255089914297375308935847767192669249284465528214722793445335005379241027060550214153431442887304501179785972436627869574902708385195020490120576202601027970075314931075949261768679664674277546116689149875188601068913611509707454574722118504759739007990558197420341171094994476909341044346188772391062523694044117758976601243629135694810744792060613829064454520584389843201467728394843765261704748058630491876751591028594980701356063722087855434152280199219999864111184171795411930297065115526453693756813124650238600626135628802334018999980887437838393600481357447801194302650877456583054704415123789092397581969566806664047453518256728162750666154021977732622482213750284293715110243380078924524612721323189843851003251430728325457193021318207091124901067710393390862369691640015112703980392520407618226470620034689673316502460822157004355180285475043501608103847773050156707478293066026087089595802874674661437110738088261346384207556350049640247658573565666718695270143073254245068245128997571985136047083066706860325633487494588864272709447841830068062130189904575626908434386611952812114872818841343076279953826148030504563626320003932046368512487344503514275439362006190429)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [3383832069709632923138695675105472011285137026303540230980901229768198,1611652397042344678611991183124662703042055,2179001770810963758303599668744,2198841456863877788879525785098,51427461499021948879105679643053930998892551183869883389324813,3568549391881465964841810503458429385868324367,30992789678531565786307100413996560,36455180290108186963561,2535562360164129418984276373099,2535598630449366774856296443500,2535562360165480507690056953455,573443287200153407342879816022880623788858038007379934053315010448074319685243794305363287266979932745336,1285031179043338011570185862825488840961663,3383832052434950855651602017518928686806394252481433182545742773038887,196734019322310529682141183726347038504,17525745110580626851283667375370076,58735748271944774135645,170160494612304287854057567343219584866,27720541041281651589028162435971916135240345147281734099846867924786818974,23204037323562286331234169861484448,13202607435910050992050693046213746897392381857,24989077512599571844205938400702370,1860290400243067571368343618798448109598828679772657838148318825544593304000344027,1022700488121424444643556129028400282887240225923984974556120983109087500966355797583444783091,68633169203679082411403609732793600723289301474959773152114650264932248871548745423919147287474024447]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 26028248727295960628616126997739144014919948194733441298158708411876048824952868015270870608367619414026485308085392920744210126122563499606861566692108882109912744130999244012408690330310249030851227178463152922014157106899860984751701560121115222670260747949816470435618841348788912230146591872833215719248177125966328468887401102006698340529764559590810209749394162714779667259912494045170172866415837188871432191858497844046110394142458389377270695327513442707462910408592379889509073780873361086775365526457488298553100353323142994990836229299216682482103407909076351432195508556453803537958340851641739012456507874919963767607954033193771972636626210847066709011423432219710578474155024306511408321336943021389850520560339006468674843534294144905572488987069478725682989007030907634301731250173048608233740316670333624023764201892208011075449127519601888743869523953475382074273605110151877933120218942755825181192676559694000425964328973626462091416135921649276010249469491338665481921455160193880592671102704792826634240912531975654889449233702512801761345425160375343681450513451712650251238508010872404544792728257030640074004783553406655483042314190984976073087282273617582008666709356257339842741404368719425270942386507832231724032188059664204094837253059853697977472666737566258384193727911705789556584962583003283127797326765545020581599575879793734528391162479535604125110158313691882552597211702381971411870780126298525270146056963139555639171025358719104689669829204080732270314706095963125557320948391622106158631158708294666772067160186104502823860244203740408402160969916591434524102049314041204625181882954332520571022551606670655091008708979415871396581551369780716025352937325092963124110137661360242157580271029845623544851692899114433318917143995267616731733786227999090867978727297186118609424949299412126876726126193009543837437628152848794925081270554850967769593946641627906964686802881918747570580657351500227771385155957268251159545782561859775201298493586767210586682699171962472631013885506162575945601224700411095334278468741002916739064149279975728676128506589263591524846307389641591081962676924897038854588439993712605916453940424656512297900322224367490019780233301493861137433468481651580494152111699417143282066160263580786323429809484786236099790649947799767514750881058972389456101020063189582535808394977881034540593488650097780379228719586606230554872057717452657945007558537179933771966095390824350909654039061782175240205626181681159884672422225868557746483006509862383164385989770001525876317095930888358065441950367983352472180370888252764448935538849545354470529394339751967559902223027357643272853330360097535318695797393112306417622294597924927764112024191101255035917656320177775805270004230748677318756796386085468292608188001114846330792211604118654606191017107296)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [1611646415516363646490563115992889025572968,60211920251179382386836,35000150560356618229765202043957652587642453966621046221277257504602630212656704581945730388470149341,3383832064085349768232229710708604688091067917475829752741126306214374,227085567930811522959275032089766466762110678433740917824200197947205731168767]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 12643636229018357507471558617109864232162949321110952017682974243085946543062930093460062874464543093169183488046296172236825360935878454150100317530131019541903957912260790283700219183869703434745437397876234907833190824769456363413877978562525836672511875578954250728794292409290399473149780245603479167411209860623737762814957418108900008786870692814625399129719795466243818930381600022019786253178388651306819661285397872858110801564972889929900007160454700200904008539250067626955885954366137960489862693283654304666309388693546707797331303410991802936460754446199626546959295902436279447955521837079264590552769127785557381230714671338526188172672548703614529817438067556356011084824660837802681159834367171094317020248179647166666318277683412511956997096815701613399369207841546738075377553491252072381989269510924897418106428398032839533738129465196002816058742145648157780457071815358159650545655831286562772373695112500953634285783111674335580545398528938182049644944187886220535937352182119951929761164232704567356477371810434570107693491928394805430450994134789669539781680585821154237242806366816769761229686115659824081480466746752192284957649128869278883639845593949731495846749388820728356690142685031711222442165724603651057382450076224960144328898921297070415099435269356352177941414625497063695560113568146568038252384208044806698983270259887120579142227915717432580061019009223609506093074280203145676888866284508089600755695715673762317245863645019857671281238119633425396704980421623854668153811904295482493820405640468444990118989595511514349859321365187327308500759381380885581855648488680412851286397206048774046056656691691723883794286617141495800839741021953399175558978078618029487637670911292375336806643434995863963849858396474633878356558010269658400629902860060910336993465356625655376724562446876940725095883945956854353147492365052743797233603415258308321054524873673839256641483205933360598766603525777043055382851007122905438067972921015396375610197119299343416109215049062065161146191621568003403310361011333212087362932870084554167786211562936341462012952972194046972688720628664825729147141120060906517085327162647921997018383627795040119390376119493262003455196605727529139190916492565084482796933407950707701805140762215640542832963685761017285201401677488375467967678569129444906498709330343634041659988168070635038425988336548116018235323452439897432274179163040109581929994365364763478160028352232325580408045483870084593486663284848058283198252415262372717088266858198567782968549332160996305467568631106597066101063262654633577642579110557644704459244636419498001087906949687058189574942298778463948573651695576757682430337467578630919094657407442995664594778970997697733972080412645991654066994224384485531566)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [2535530924108250537962446271008,2193681144295637842280002360327811490301241040937133286326785260984339808766833214,1611646417869142968762973365078052334416603,413065436088250836871533438513800480921132819365789629285065241517,2179001769925141513897446749102,222468179205455416449577905,268414000385956350146655155,2198774960630740479834084619189,200938075855559924646936366558188173967458599347587771221795235891998714177883180552631258,2297893588806078593641962812381,4090296559280619463336900375519,27894611923054779970528,2535596210826659908964621104098,2060145019929407496243737277413,2535596213187861230768919294952,2297880289441255039226347795436,20365955986362368552000748737410029,3927616088885703662,26122625378351814587376,2535567196459216985318495368177,138252693710241905872506366166068376564,18824344281917247478462971300295672,18824344269816920515179958766154748,696982703006201131003813227899514942108670,27451944108478056379391]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 34846444080364452175103434952342992612935121052303592682385159345445548507224936168543401826229794866820180181110354118963980841109394546975309810979502672574965346130156116913861302266714129625906449636125470043987817929156881334406303276342704143937675430256086392173974134111109721524218350385460752128548912866285587419720044262508135154246652926009976199979354804585368686571898584460605468394080667010247451510721709928921417324250460432560453167804424907641061297971352473192191369817605486768276948743379177690369747453859833582466156035892702917419269521208921956658715116215983017883982750216133799120064356665218199605034881617652778739966339300014737158863672148276230694509984183722151130112509067317592216185932404320863737081024084365941519261625669259956488565610280601383775466500327354011956262007040471014764727516844076737611490705950983320789539233314768011028429959728247923819937067853151326506032521200375149954056128486237247088045123601156030807272747456962885267144676117707363369050524135810786822665995181374198579635457621372720030274164655058675156765054591467527140222642196694120656022369510556688127198614564192779824118154024309890330441886762804745519227085787652017998469248931361428636692916612507025695803691419035407345006226416110049465727008344250840827210832231866034053504344388243685552846338535284870476825700931931684089851357309883206304508323465459631648971192385520640505162918478684601314860050255283876709140535502179097324253675948437393363928996696191261403914229930009230456756315602487376529714555844012176496949654136696858953345380717204586462082616840811697340051184809392537211924400359004080071177738631315052703179204911114181841143706185538707050949768743122329643597230646560584663190827608406270194767513819304874439783118616940227272186158702403814451845641336473310252146483686463796919053242122351067104163581375016464192017855445766174417067543332559013604400226916006942721850323107345539055594656147911880128179994304110696411604474993030846260888551021374834436067531019333604133197878647236469364447616570119458220128202300784349819587314650712273670327377520976566248623491066050830428573165256570610409114879082588111712303279027898271954603153393387763040054629001589340095953882912205483813197148718827843841647874351847713103554546749616191243620154182130243552686700984613401674443837888888677677117753477837131145659535833824307597260300975314688677992229964927967532368894018911728976134032611163940157293690021549492845897262265560044151961619564136961331031308504347267434847172443092696266603699480022691685989208377086739317924629240380846082682882644553159205632986090268819748387575116128958949162637390527177910339399092383456026600548716405216752761320549723666988579686902381463191120749187014909612260250551274767079766903704829024994687256552812136217267951825309570034665392980269575485465)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [2337511295658600778551918015489,2297893587624910485793096610818,309516889542310443088753668,2198846292567264597671683175429,17850382527036039863597444331254792,2535562359131760216436525380619,2297893587624009765867621921804,115168228367,881835709182992,3496097423040248511842472702993,149924954849867552266204179,631635859755516906531218174412509161993239,154208947128753782063879926682866955292,18499617684203897657284326775338016,2297892380175406884196972770337,309521907435273584501470254,17688360914141154404113054084019276,25962752021862809653144387723441238,4209126706414113260082641122420,2179038038585444126181752190069,25962752096817538778942090742051958,2208751016051766908730324431992,2198848710418723665352751723642,280502669871783673602520189,170160494612280103285962040764497704064,888432778949761,149924511965860402219988111,18824344281917248577350076471719056,309521317301597207743378583,2535588958452387882903489229976,881809936233625,32912919032599662769310,3351067379945190559,236973665168668606029378720,261151591571659488269710497,143573824612859419529076184762859140258,285337191981989188450923684,149924512254099575806899365,3927616095328941223,298638327476898666365858985,149924511965860389334856874,149924511965864801608676523,149924512542329951958611116,1228181606746766966444832371885,1228181606746766970857106191534,1228181602024364454778168194223,512391747220656,551996445602993,4449994073174422706,20957771293069658764467,28189813633912599950516,29221804551702628021429,34241084350805555295414,1916555371151719363969917019742998698407095,1916552712370981455885738516531253154165944,1916555371151719363970212167648178051232953,1916555371151719363970212239705772089160891,297422907394449414950761661,280502226717422004498085054,297428516916059655077901503,222466555387520980153021632,251477233211172003428971713,251477527998863979382846658,276874710470067637581526211,251482545945522826891506884,295005055755220156601349317,295005055755184965788120262,275662243632230788681184458,261159412990882858328929483,309516741806289863638791372,309516740455201157858211021,275664309505415469482915022,297430877594884751455433935,261150114859171358335317202,2268167310646406386597693240531,2297892378698298134264671909076,2159189890936947955105211888853,2268116524692927152296712484054,2297892379880331027809120564439,2159226162253635462529299526875,2119539541461856821783172756700,2169098248725540931716552340704,20771485327727672411656388434736353,2535576867865395525214792004834,46773583632804748163225243357317768268240128521443,17526131347870817674273274819523812,20771326846004871656469514645419237,14280529863433350536740922158757094,20771485326519042640787829428073703,383169197119936500941717894202443986708026512213030120,3138922062806519783041464238915289270907336292106471486697,383169197119827591308225417142763795986552176482137322,166163722996113785054973795786318951659,3040830360588405943663587571391326067293781256462817047788,371195112287246080417458223273888740478414541725906157,876631186542139238623936281874065290704110,152213563572912544480545383120309335279,1747775317158933886092378434419615056278770,4159611522989485187922961839347,897228871972084,4238846945848077957488509596917,4278461027105210126285281572086,4278463445251997265121567257847,4090286880789503892528610882809,4090301387899555467252321826043,4090301392622498481249457091837,46050177266440010297449035953134251862182825115236349322852601407283049727,4129898543899848922489097172225,4129915473879630650046229067011,46491889032634606379844860328319981491139696089455254062383002957606204677,4169522303648096662094158640391,4209138803052015969727216301321,47375312565023798544636509078691440749053438037893063541443806058252514571,116241511692,47817024331218394627032333453877170378010309012111968280974207608575669518,855447430116624,864243523138836,7079856549407634710,107653477655,108725187864,108725646617,108727219482,109799257371,109799388444,24500230755135368475934,30698949253459690140960,259946206553870008415171874,233962059077260531341827667823269262627,2268167307104631524445459330341,2535523660517871746117360432423,2258215422081268179905557312809,2535576866242027990325796812079,2268164881725711774842800846129,2258196079417169542672468948280,2535565982809553601575895708986,2179031993956075597363895874876,196734911748333090650877814571666715965,1393962746907353845517359227390474683069763,2335783247198315550956204042031237973161371,149088867429352572541805494495663217114163761132964,70708412878439307230998185308302984173547864055405770173068726,23041778061239887655312964473992638,280504588477018625620325824,108427151164921711371182664591114130072954663274861832318289378220832073737712033385887197,948680981871419316947331806707079003215742033116502121567569627701325861348390368,489629273292863010929292769,16415341244740042831715561330138498152428680674,27451889997118444156387,14136448232396453399198776001313088685644051973063648563454135069659248101,115805783919850986017409635149272712131574102978671292965754794305933719844335,2159180217167550326837510419961,136624705014923359799424507,899436213646844,24352242497778185319933,494460253664329726147573246,1010279974232273713628848731647]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 183488899557987800152204744609687991743890369779909649579864093743159592957218873012423898683311880245585736183968732376193362105205551948136994660229122115506479947723489030223212020554915875572899767544529658427753477294623259121550523569255737715210395772882374538708099992981334339306821864573672486046276228527637296004039950641847010243073852132381956305519246904938656018134332274206943179683019365169969905212426186526482118254022247740050850267465069299741396053455751259131060859249890363838340123004603435306434936663907681417302485408704304101204287022362005532477991040729117382822249226773239882885619030391110534149564417527390010734356015582637696787090835535189146469958626615432429095145342133317096745787974012801933749377321044705168489635712295941278594216808683398174583041685470493497021836441633198500215112783450639109901418600683884490227670294695419382132618051804178886307653849143147902421157948889566937077498691582575343045036451312958672528779515344249739762560968073888586690171913408814399483856652659632792139557614394087126735502487346120428444582804365166478348223370208652712706555946544057433666948397820601753401010199757190570910410179084742827817253136704499324274557202383072995721785691394807813330313188071963130134195956010326484203684125324603346015990154762465191392852426384185202959131656252952811132540553827109399940341942104504219140366901114431656425713151437774848056211739071797360100170780403934315286460809275652593668817915135934648020249930337959688624059986804447634229318220967000172834359711046087045623217326032290098203358060790058137449591256351141141145779891456398162994259306864732808083240852694527878854977910817959383403564904746350954848627864611989081892501800901279381881896526830696463203632448405512847013209759866898472815690476887077628499294044113456813177383056335044826889920918762514008337343693825000826025032065801538086839106881293510416661418281627446891151394281626287640467391176196616158980453004650055682097768944856001140341550127268062793825249314267764725556877452828725476617740565653573605369686823945541766223090898466140088988021208930858456681735659232189587069572284116111395557929835106697186389604793790684748119123506146709648935295212552866245072955111881929438208580098382285199176559565221445630504773153139590546825966817968572808551938531890045006618893350282289744198164474839430267250357986665230229288204903466583772556061614189389668491516233860894310177719736548626647507268138152596139775960140018068853449368445165989770777882642429252915241438528955111654331755065498076006755793496471534351290874710332140893848957483538476748569737365999094695643236539112611066383789081193743468747021010273929001398618325293195690244755941740083398318980812773436108351147905041821382994386888764737437526260186885969451306543176092826668355469817553727605003990162790092212254018662981639266934832737020157509650617594449634569317601060971662521304340832931312240943165386307552413556546632797512022374418014114781709108115207582861850684227991861019053100260585850798482372559992183125920521516971433637359439260102483808375573278563290785185005228473795316295904802053870489295119064024692750413596461622159102163926595052145125214923242539135512501313532472973232708291211584280648401033226039879078688631082173143101239089704684423775158312558434402562971706463545389362432478602145202571907592984969072425865832128956109720718183282935575709376080381279237844872079113889621988777234)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [2416739461125965468206112716292,149088867429352572541805489660255158618419916191296,673037077993911774943133997958344110910133766042810478651653699137,17688083615570287614787753970775622,671391573436590578767319429903753672787409213799975299259677554248,642526224725002531737284984939945615636046,25962752079892577376412472009832018,2535569614311000329764383766116,2436553754424059568037016909425,2416724952687460116190663030391,28189976001016782337691,59769198393410353149689,59621912616212924774143,2139382854588530986927174465325,2972685837014054708,1304397898953049476237120984764029669826953251956776888211823206141822256000743275,1916555371151719363970211969390837595125612,2297892379880258979012788107117,280502668574483079068399471,264786633351944031102318450,154872587630445086990535644708579063668,25962752079892577304335083272910709,7278065515645679479,18824334355425720029849077750708089,7350123109683607419,2179039255776485918980942346123,948680981871419277454619657577068689163425243148901435422761493782405550784591762,263564425228064768018626457,152341035817869301327017902,36159545993970054870965,280502964587184952880150458,2159228583647229838663002896336,263563538270941838775433172,29856974740725743896811377153030102,1615647034822955409535679792467382766136542970738018724349885191955092748472891352,488422708944744374469081049,20771633864803512014380695655561180,7771594603490666950072728825443586139640187500913225648265839317701718974399286294526,9635087193502663481839371359952077280953251839]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 81114354959014545253170456529461002424219838579358967119790031209901887808091395534430579029247422198579137246306023738069791936566854429861931177462800558466822116115722517148434634679917928154778769848966038745709221357608571221395216561349206067054543198724002927792639633527456353605374715938577011033091006821690427361303791408711760555899903517570346078015163386567638563102342284270573183737732196566412704672765800124097258384291502172315911354875402063393683028708298404043416441180048304913061109761259514705642889123750956118008597749096665862905715215792582528068927286617335403597159204203451170845043434574050664746150366894395124418222486815080050181403101251418391187383701057806728019708278988568933234352596930457812843602395718846142744920766862614256520951454999247464265445042654321889990031054725531472695481719954503883126654102367065841490999660403959050839392063039586332717133929430048413811870989971243684442152995088900006834633004252047103146397714686649818950533289834825684175693803415905110736024576391759563742648750506966087736012047024804157905226195855993380800991231432423798048257528926104023141358788807140334634977653567682969077346101053221018499319488531520383587852770909015464679273125303334125349899255168252534074799811904311914857333204988241310717255517920470572984685105550153729285112174427149066389163289714379421052939195115400930068159207616547584473499863216641484630585405718477065210780996802168328639445628629381218067317738061046777011029458380887365606209343716327657116963737261885387271175199820725796699786530972998460680247282323541710348446277743715159705687407903661746085198649999979001928882435667126798050724153398458349382300391377598481908037645389761342612552127917660837848817022391387529448454487339806719122604041926497128830341619261019167367474006118170215140365444427333829707020917370579295275239104404721197847769685516871724182191478847045759800138952602828225809051165655575274704807293354345286935489118099276038665415164476474953652597649330803074115287244749762293796910573718878659391173256202129700384109446802712491888096813612836761114650222576255540592847668020314301422071266337519247861374702143623547719444673536298052281540452316919654818836770742386519082458009356558867049430301336995616345294598225183464002886966430262878111037525719454825263305275608739871784898219166521856198519407236272257761115876898057506809384524702842357086888352809745627449786690556225891430708908385982628540660323080250370508516618193923635970779329087192991330219349778692878954427685057606628709174473071348056996738508209614635881606123488528712897192110006183411696360490087026938373602889635401516958836391240106514347451759259588323316106211123405305338601317397772482916163271506470470475452534869091192174539631221184490391403236780043227657907142015165873997686117000019735252012253873006435722731716770072298134781492530411287837516229451602506818598720954461923657942962760890295890243647967892)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [115805783919850986017409626169075767720144683001574871372979876688763736504397,27599517931312745068623,32174977179073772795984,261158675301479426166896724,36455072113554222463061,264786634216635159557453912,264785452760323313691015258,2535598631334684303856571988059,152342954603503342586443871,60358269064121313081440,666455059764626950774514121228114708890202822580276159198259263585,25150831708683388212954158781380706,1188557848770253429213498194032,20771604173598960668006699552225393,15700421600474885029636723194290613515333679218,2535530923518675409106363103349,280502669871783670918166647,170160981390135984272519399351586109560,280502669871662724370675836,2535598630449366774875892234365,1862074615562712575449151060094,4017677094368524415,598961439829800800020629538996465592187009,2535562359131760282412054886532,34978846249480337406085,280502669871779272603220103,2337507665930563710554114766985,2139420330550852963963606153354,2535603467923532602876460808331,108811883883325922932013197,18824334375979671852001867363268750,32617771131817817946255,2139382853850228645317562874002,2139420330550853104701094508691,1263280360141627570847616209840357260408982,18824344277081544200006649061324952,2169081321550168807686808549543,2416720116098882105702490192040,2268167311383339268870375225515,2535581701944874050501709936814,280502669871675918778644656,18824334375979673149038560045971633,280504440939380705986361522,960753913279552555348337506483,93095848228276366005713080,494460253664336325633259705,18012958767296392309862784629094586,2198846294337539482023873099963,210649493819482195164189948640334142465726926358899180087984732357,3138931043735107064725671534197397769125881022581889054955,7847191354263153177734000223924313203416161925472486373616,1725645590686903107847080294342431444318341912543836490443400279177462,3496097423040212474247213234424,84777265281157009233853843412322180385081335003394,2436553749701116624415068010755,269622632805064658438306066,154208947208020642010288139588409506088,2693930413683973338828353452330,259948420667759946201577800,2416744295499457053150747179337,2337458098201018016666910996825,383169197119936500942042412756102413362752074195679578,2076162747580486652755567317752540509021658489368352855205904566991199,5100528329198798138787281797102602742224201536941157267822,2357267556681259363546629618031,493256050751706898454985072,2169098246511643337728463747442,14136488678907110259456342276635411418114853370658781970638038031537420678,2535598631334684292848299227551,25962752096817538851023880478276006,2436553753979662366807482644919,19960317700226171206725755173026233,13842464538090191036126621552496762779861733638695866023941693936498945360760219580908,28189633641664136657389,25962752021863400147132927416744431,115805783919796683764244614282752209634070054826321572803130390373335283448307,381803061196928021525096313921081657525767662516923972334056651260,766336932560036619679254357328826796048651111667350015]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 168912866296006607254405328850276663738434715334511427204224796613098456707509922044408757896335003609638686718766313068842130777369336364887630089937611457621265775585372128405944166091404637350150165240507370428071586514373600484188440589560554428831145091763987841834689205068520860502449924424189406047696808326602317022892302601838541559590764447571955149037241697217995383495453021832225983361495784522987952751705283045424660923775028099942881866566217532024889118468774124436753623297836324166231369172203887521353745551045364461784694814272837283310053277670510029976671480767621312332078767561908082944414279147194476162984560368733303109290415326971279059931754767308199179549570479829344175121708166010777901167177477307892893440246333846954240543576639004156484312857984585698410084699672522337171190474552316871151711220333208644868066976722520997231863874915001502899774949587800697758448005268114487974137258232520893642950663117446597174117818070589641666591485893936135536249675814665621432443826105677682522777872966799861026713282253237545596082808399646491551806329916081741099488053263782898656010056313724142560713822575127671346115298985627005320161341011665846951967765413088603087801596998749490576736377476040694620539143287676538016419518654528936997772540158284368122728434048995019451606704911476492640882628322769777095994152714042856004061134094651115540572843325155979870951690530756828566338005419877279011886323488496559067103157132101890361058438006980478622095323213222781208806016113143790707310951982166150885058094413454253730049391523923069790828978563211969027910386723456829198131985169811773285740281919258110236169775266641394880092348560730924278872371365317455406392374155047798420287352735679568643828114863957581642556114660542354584908320747884935553818093534431569106727268832415082198581947983179440667669619677710836061619669093319934119785333277437437759062773683119998557268326455844141032427380588633178336960467177973250296288595068091647797131206886051983725721284759585729028993403046932569937312104399195424449132544719046313148235283620180120974105035727171108984655000643262592399239170993860706594179650683833149155367401408464148046169001994932410584974091443538769013621042400449318308586776031576012802083524235136151873430802817237658146048610372663027228594985783515785029182118072974326982550669845438673683993412678071995702034843714592434931919511974763345676919049637075604090944195956571779176788076491443417976918938483812021692397695013380692674994525317806741389421475517433209964425523006780790065872010160887362443049859562963280374914282709216387913797202717403697897609937597726665734785931440421599696223942826551640120405969637548281986263255106187198118543637826710172084640755685319213376209723196022553828088542347973041804538230077910242986117660956710991818011275879240868618013829030516394707349371298850182262690741421513618701676045703340712372362623100128005186349979205745639857713774571833373798519249438137660432683316992765808265972106600992682826214476010480649489559021537791194472676)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [22068054023492532301179433605315147,1916555371151719363970212221691373579680332,276876482348299440700799573,2297893588805646221700731779671,383170293424695686612020431130281715652800122519829094,280501487694631985505647210,1747775317158933886092083214456841665526379,115805783919849343927669229752898708406998697628825659846319694642867089914478,2297892378699090875561968417392,2297893589101226498826147478142,14136448232403483949322791864022852036313125153345172738467980354858990217,3138931043735107064725671534197397769716194862732266977932,268409573779986947305355920,1611646414299419070270724894687917953464979,196734181433034554476406847487762184852,230930512530915008923548310,2535567196459216985310440143513,35274300355452544203431,5709682277768952587818817657428947053540817576,282471253737114418612813674617482033837,642526224725002531736399397078429933517491,696951461847953952723757231786985519332033,1214272387983128154638759668982710325230278,2535603465562223320026236598984,226095398701583517203970766,2297893584083135735797489351377,2357267556681259288755142867666,20771188097585749859658853314738902,3169357414995507803311850928855,17931720104314854900554550446144218,2535562353081318285018697317135,233961733657481688021427477892265949969,2535581701945162346862520843068,20284747100435496822867385610943323,1304397898953049474591616476503633753737826497744542118492432369881129159057685361,268528070531771061811149365676595231606,261155132914123325490871169,948680981871405797481687988413724087037054736521667805040138944243606182902840284,298640837170960157395139549,117646738890686314750626437530959526889,152342364163507415249861611,42990104871672181150587868668761373647101734318593761455160305,231599860967977889694970174530394505350100108370121402767496381820935611038719]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 261209741989076233424759881698924443832276208440472591233337968270372451473032572313844576629173411829962503102702508789819757857887274121007437689802464425295957024769725659376684650504035305258428093395435056789577550654059830594462217637768409754358234061463865924355597487774925632481517529069340830801265408562692279330361636970800487095624244335133792493056302037330535656146938547653342343409328525559246098455996640086774189570876401694772304556605111340812574884158607864337831936718282323468765557077857440005074261433766619060849087098916857993804698277118217154898693475916384889775201982992322808094342785141425418458143999020520335549483947489539431052536017005954863665507551012129647333700344255396967144427653997270431156502108577322225295362436838445311043480280227135474508486970362648515582084261885863689041689379436197043219403448354456946433612367028750556681578054871337146217755546783757979442444247908338752990427768967818949291325562607022451532618783643478557213553758400750623510662667679535142330183967316882328080823615585591020885838252682552543288540123297575632665860348908949836430049763542348013546778185798852935545962367457788135821657834178685877805681323637736631584125679708517390049798931637807528783265020586173584684911703119082876943129211684057376598796754117184096303975556725090974386072046001755116913258780810889305540410194335096195345235252120038616727236768636602564572338330376862375470844318370755473693503507788686821179549573933438011420239128633118196002774169766407256659797647817307219176777083227056910685248752978319345053572812746837564368969814686992481245885403664609463325854956073837957572604577592899700633577612935775042143741244604933693944517870720331491749322393573020478227376703679110184048875219018989297331436518775056142745488179184341644155121883777261100644139218912149180787186145916468133659369860592590842612395944192605806585571092005241313030114860801029862368218062704379722285172299741092171977936114294511313316577182423677611597195700551602175521914107685799229577460976330970789042261782576514209610862918526537737092310522305057412100666587737139841890538825230580489243784951511183875901151509325985379003180621157506299202069351569110622127712689428676031307345212036659295162003396047051572016695961213749393203771349483276617553773141604177483248017647327554348810450741837195954750414606426007885429914117421775410395488195956199470728782127842314950098985695002409780036131406530905907625336428993599760030052046208159160378084873832664956752507386749553120151055431319353396723599196615771399714015452906614042378721747361145850184571931373074001955625593124765115329566239929590643424797220695304120793191461187907420463605478474510376170077560281168744996653268577520082265270519940477292165614028370998855536513073760198999552573460691253293192002844336777144042770776602705321626685333690373141309523323456740109235880468237354885872852983651462490859917081533377652177824480271595784687886372)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [117279087761794098475973647,115805783919824659953459302293899956174979834274194207332027668507088467999760,20771485273313171468969200352771091,115805783919849340512901365773159678593390470766805151982143615995666793446475,60212064388353394785356,696951461847934145683128665702587133344845,59621768577994689133646,2179039247511263740810658462799,2198847505773485450960738073681,2436553753979662366807484808274,2832589371556780384488813706323,3405103981625490517,1725640653369320772359135799856298102212117037673144603947429932514390,60358917683633999723607,2297868195459431375785308470360,2535596210826083311872335821914,34978377824539409661020,20771604173600434858289926452821141,2535603465709184582953863756950,32912576585292528794817,170160007675954599383557646827228249323,1881862310573683023905181678828,63664902991798258747077730612111056722688487671024412061234186424765220149454685142695159,948682791564619789188267685130271616677388547716655973318116521965002371069328732,20770930647161056799879397255167326,17525745081562569861402293193948516,34481354197818772744836051713178989,25290533060276831696828731923008171333400574684372730517685077924190043505,413059209203329333284215713410692658916048045829188720962828451186,1304397898953049474595031244373601630351194147953014186681143336562061628965862899,521544377521383809367392484675947590333317284759717257170741288417169361210820360931931012607]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 4430269081739373426466714010493293595862533141594818155493711270977636400664174230391231012420075656814574044655376318677311312358088620158787758680542401559096630106273251023232480892068205543747162435026218086839921063644036061356783036540269400165805880985705487659506162665486108235101865579961254439123271210911645263048157846777828062769252665173395624894383875884916106810436666056740745611313174674457275381975355998621086263307793241071031967069345768901065876192900175801954707982462661930548093467502784567391524569948454156912216401213484640603252450948870673289714125532122476189677213245474818578536337807649355235672756930382582916915090685097748299071349097577388500046878573280647590338823601987890641585449693199418521419082826694622503244636670496693364223378653224659924017316611532352239635195690512852008275840908102845902652971616641794523885228375715510071999108000503879995168311096102753725220080822841531915411239772294890184365450193615689476690362785629758234481142767676950953748166642216826118210821436618720217037814368497352536014895738915332715947955858915229922933671833252418173299429105137165849052897811592376780144286971648687862553600131181399683158440210319221121660453548358664379644893737253333388779336657982686665125256186760947121815357491611827966874909840697008986679544849278658378232178080678381272844035416883730707627052055847863090369502339130696579638103358525885466894952578419227536055736279074167495934626414055020062098831980564943784272315385233408882227350437769961155508924761581070627785032862517289446453111120866971238944949377708405619115643110152942939383926049831622882780607909190366150888445229541066340941711176834812059170691566546241176320534966719190498063358921225021824243530994327619361738177218864150285341429898778488144050782938205175291765408362635850744876594709815818181604397576126450286675270835005694730703704902821597223135062247613376939029094692670403872504972363323864217762511105940770625863810411743791017260024432353562663953892397170774157930708586723102133613124437610636840994472226590629072164942929981456666007731752864226918721723525221080240409986594969290525205791649662039247400367547011894355347262388677937127442053389000271563143272262146094680020445574601601213581093077157372598996629797502526748822476912827014113002862042683301598004922903170373193259219582251564154973019646646336142502340979182042524819414592454083043214680696347091784022949664888396250800939174371598531618013409215118514353105687731518055692890711130419741112258279964138177800053029829721842817319087950337989018083441446833631053211481772796158549139673997392048304687343659196420587529624414557628501847230950799355974881224372777633364648190911490301788432092600223094060881815672225945244168399222718422156431032908418010450664160502779341303127856907036757616560532814870180018808459813557809339916000808)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [269622632805130633969384976,2941442254491758925938220613151,1247958420835731862951499349540,494459220340333252008132136,2199781951443340663279073203112771408051781,413047357986213065923225147972794537973044550706309920955792834150,81956979179271310572444884915568633748244318855140322661121689,17970635934069865109619361376721941514883248696034664770525748106067361940740421926556,26173147790975000227784128944304712297137542765045194294568902813408247539,14136448232403484366170560272481429240941607732447520420991562208258506524,309515706933037509659868962,990418528399617723609861275427,2297868195459395320595714883366,1725640653369565911782567276999851908113530339083571189166375432306474,115805783919836179891406828515816302291466731879105215624865174490971187134257,280501488703543869114433330,2436541660442920478123320950579,251485496992374203538489140,1584713173616931104166351748924,766326700799428642019045949415117733924332080229531468,2535562359131760332989589831502,251475167031865695418203983,213347584477023365336193609712383082328,383153118773090507558933010079571154968618793947053918,280502965019552500897038175,170160575741942701427883726789561302881,1611646414867395865025130611241779862912867,2297868188080697655921077927780,116986019511614846988894348359062011749,2535523668783166127002182696811,766328893408751006728620416884211835849202050775170931,3405103981626670964,2535523668783166131416336449406,1236319316677969692905402642438699635161650032383278977,2535581701943721076218397474690,34241084597096160182147,18824215485364109212669879029088132,146165864154690766705398119994822592579108051107720,3351067367061077898,20771663582627454856447592990490509,16414045448822031710208092478447038866152538000,2003667657326799209678870634708671380537235,280502669871647316712374164,280502668574522663099449237,2535523668783292317977473466267,11419321047247877657169244535457256336100966349,170160007804746309733950298845922181093,1725640653369565902800543500148696432957801650614126419325160266088430,2139382854883768964110349516788,17525655984938590082741193407217653,46053412466623493826884267722633573025398191511760378589516683684010409983]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 1996805212197314987684104055779097050932176718182613043143170741611932302238416293168624997998961093344161531666986317543185504586899163066536064790664492995340497718259058078764921619166328524140302452105623241958456359553677667058383910089523206558233556969294850542795367537258873271853322570338705919988850801015573587829868770152672769771121224333032899270642820909902692039674259591392167029357868219022851452864944257218200403660403117412608045005220665411777753952583314314718070333567868909887965734535922547821025981327539027901255645583988668009448139112248939989133071102888277145325820218992143973965861381457248772442441334894581790173589430316479802723406855774272103485431439629755415205555656952847965050789831030667612026457783792332018249083665463541332895855133474371137209476146287056216597635740675134392952972247701603903969912062007765469169352921984587268611346747125222101486204432983093753307385269782435010928245960227844063708580012355991228209324620661909421019612073595594839977472733994808930144867361847112594099527844010144600550451017797229339688534552208312204090884496720660495008481708381569793584618834774619745408834441464268021059442832870115168301833396586504156448627110433248171544749221213421310963990463254921524797130012960144148933406941553037488483142213021647465471820449392223359978120401772305655070955513119645630154468907691445002200890988856946225673892027796620755418376871132080623464477588765073203862338015607821040200363540649662599898293640537651050748447557893542329430846820438702185369082176867111526080524934705566197507777666807126481574402536446985143529184193764341369954092785821480239084465101626495435869441431866332991174587750607228071377031526872100407657112720655698432404900027640543556118424184741123553988404058745456131770005277689770931731736878238719069026238897521129073364374416882505761078243981718199565761080822125335261076603827923669779518994382204163762916439216084056631456176972780941055114845760487106709993898233794166385677249648656388452658940615204524331917259645522973217497772481035790144379770130627374848740771006115935754067621645574666214389743300945695254028517159463002121735331206687562713995284006985472838335133793205732306138122652377066569747050923834881614168613856864926145348922979176989282404714222431035226043400119940152880209141290696703441532847496076153110417884789354485590008775127618383898489918611241138093643061644748764393908985958648880469052568029281245227322749081616277165693831596695255358786927281470771663396413663966080848877775616769897527855199727150622310437371748578055582302523970811877014560450071301133282732667790629594444379359322365975868000068503463867267697115979538658307688705019252635285781026943117044307889742512136852544627041938036888708498740127628857066533984770735390857567752272736048136016948285718128766133827436402253484760374958125548394786274022208614624966798199796601790977901932163359268120079962991956825495797961341314968271046188927834664373256800066064352046885224603965980399719926375521048)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [30992789678530237440583206598066189,16513634264900568077248823301663689881321430042017384555192736236367185202034602360910,16513634264900568077248823301663689881321430042017384555192736236367185202034602360911,154207973474067284493222021660926558325,144236166980873851218538396358454034551,2159189892855481396365043188019,36158717223893187871029,222468326707328422930039095,309521907417263582159520071,210649493819422324749126001021213837100879351597010353018523304279,2003667656758891745615278674422440425439577,20771485312007357094035523580739931,2268128614394079486478650720609,31879288795743271534946,2226988590628993588842963567373172275888486,280490862370085112834703719,2535596212597511370632916124008,164179536538728979562266101030691291497,23041778044314926180703755565580651,123325191518406087121518957,2139324819506199657273210192238,2060125674164814610383950594415,180784175868264131293586503204413292912,1916555371395147921101025971941777414570353,1143513962796676691887895157523157208465279315532857716,264768922135545932574900602,17688232168377068544367702385115563,172802834774219427305922330853905885109111597374395905266690973431913097937342,64481527956935719913273072894181088111203939154209392758112713,7771616839191076029426589687118688622402791320608872920459649448177571545925040685548,4209121874843481996410426245613,25976006309829151572464,1725640653369565902800543500126915702937720548276276145592945388765691,2372748486179821160650550631117961225821277458923686161086744990269951]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 2743042552014373260332149359819025111855924436639262179446909298548647164977701494766363551283289670810756753738879720013781677760452561150727390015586482999792430644575546485012551869166985264947588579741162536782610378042745214374855412365995693337479837793206525794884736158236501155775218400073189289775092245425585531435933021075597640839114067234815620674855326116367413535244767436278287233409645229349725735131184054516893894325183434135571234575165748118959673455729221110482681126788715455302288896694863005138131859858021206374107828078090607303405184823038008775181597822375560592432367551266729546890558022215212945747514579650815966083880646394227728243678538794783369609743164699938397595217268958067747081010588607463115814784329276098588833934470538303556004707773569219299900173201200414692733352813998139257983097417420908906985476543002552493368083745874990837940099259841397889677888594811111294651851444801872847797153710892055063718302484396190273128162810531624910203476080559336951818596371866402011276008967438759175614178015912299472934225089057630634600478184939846275163624375557566793207639934006167293856147453992315395234072849128454795813352436254662822337602005312914136478120516064633259160949100984186620550079637650467636929531664732611942346424556484175826584314493880905724718176357115253673119389090123744716499156988305790502255902846477615259650787426088350047813442909653876222072188539203773253579535567931380429999761257190213372555655798884573951504181258185342436628945707427108827973059750066328039372844593795945869697193776539702255877800672617383748688097851828104035440369484550773549766903892608416647256650039103085572245978934020865183849171725105191179232829617870930865034048097654356933535931763791963700894550323115281447971018188913252035850035852751381901885495413470535328872800111460004594734909542814697488694569986358470624810366133912878906840027975056752839185155046759988442843992535596797669844714037673289611951223146762980042983985724496681087211378684508534939271562036784988299708583353802591841624156779186426310910169737541081305463576651709928161897374136696220499901178947037364588374928164089713875452624784076735278732576681972917501093958914200429984204052471243410782293558266540959394904037061948149756704713694910356376477078877906626210724857215462233546047211064137575054204740269651728005055421975948250161440059562606634453617629730229101760706033409408511924784529172909976511340627285704341171095189014289084595633366265970227364321564236902831572549668466603263738045942642602328531773965832101960523250344439642076466890768705630933874098963853106264728638214419101225162974044715275533591288269658337813595858620299386369969029959852470997818822621770515353623129991106827880776678088546515611479078903052941515982570784788272315146588036367986375352021159141396747042662582809792687440350732547494327724060613087948972831124670796503565067973118934347671933269204584)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [488422708944746573492339219,183022722615640675389695381175851336783357647612667959565483915973546854121121464096866842,1611652399395272553689853583634559307825779,210650096519397357877630188551285679374078043061675594584852480634,1747837126585296080225888821336516894409339,2169132100419125493993984377506,25975970281032132608677,28189813633909915140822,2198847505330006926880047907663,3654553748068777178231320101728,17850233953678701024757182666130275,46773092929286794253661484472039040023747373515637,24910482415717370064569678144589568927930471070294608860955514,3441165778225152891,244588337076025294150252763025960878973,2060068843581678920363030365056,139579116047405584716261452710971210051099661452197,2574885556206705522715449066789615213149367069366666628537768713864175,696973397598874832533676313757624482939888,2015824495227120180919541116657408175677444037742472513670249864344613382334366705,152342364289698384099099636,1842265155163649341431315186678,7350118710294856695,271186526612516104798614253740178555898,12132220688311012958147723073840784934135088124,264784566704113803028481021,1725640653369590422729197354348649436490154973775543274677955002057727]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 5291204969363771548257853191709014492241493097143661487924019534448982032428795294091347810558197425407002921649604177435315103663570662897353448765040404244934318333105573566383596104471461230012500202070798134995443289697747344424318617548766941812117404137100540786604277525566327297021042971444699785636290937402599375536247223857751417872238538639055397442555464682409671131107859051597985546139287171531006271457212010536926694254449815325195890642861792915950483371263831116480764384919798344557642485037999090233855244857791468119232273226073504035513500280022626219961693645746331882596441272606069192172429189560119432043710124740981221280269839913019689157084420393301973171124309820263308608992037124780003808006681884439051697641317963921221172738273155802608853296974390510961456450188488112255569401067491965804763689932487045527461258476963840327121086196941980013256259311217051399794475605526882213867219629224158210920581787691176982047910601624405523720619353546904193352065707622132033173067079448516440109976587748306430840691918510622257850324864976419813803870436588210964225717082105454568556465296436475445112314109683460182000523226599538304491177358225142334671737694043043917417975667957138599697624031195448710899705396116396886387942920419247416291757522266296721416814853877201387889233500571739303113046762307521332942275284983476530633910821119805710557080069242535506975336176025015082122872376337876612805787208299728914712199143140351218751567941377614754876038910323997200517198496453899194869927047315408514899779003544893694610902638454193327845069807020834750629010983823830042827143661866861108232986854936845169673528839124923897009956115360660729211694151018916065834531309006362433397809119070604716552923603310844327285608708721946233200589335429442282117918473195376024805930216219987223119733435108923234288783540503534697385809555328194696009737342146390467284383328478145251077749646191342631589083051806195180085050584008598427903529637381568174362283246483450878192454049783340603529158514237259305788355386449458565897996030862349474585922022608596944547897202823493008997721426140510211418792441289670107890680900632363288955536317452650541490747777348864756029185218495189429240533561897212369404025745489353755213722454088242914193325155734482875868497545486130774663356642460643844088789399355547801331348518168191691708168753645141024230790085704152225357459421161113997469061677947331955621519155711784033566758543722155341819939145803639154595873494402857538644477547227060635456151474683069358680851892841275970779044767563873259624167454585485370329896319358113601895205484615347032665844874083720011072341873387073354458431742959106632959195303920548126828722987639217772760451268729051102989184520473725448543649347015401548276480401361734317799534301276668140458121617347987192466482192804373559147721026360529524616)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [259942665715848937919497382,14136448232403685429636411729799111327634968228744056528632933726908794241,105442240412018688346915424746816693966984239963068398249465785453316334730552928234587531,1725640653368707684344840021938043429026013299031708404727278586775007,1586024163731350932999269840669143843029900877859009581079632070008271876839917026,145658873692044180741419285745232670746943622185194389844638636277664453969380,17526121487871389527038796692473331,261145687640624462958183925,892329192082377248872411274172391451631283960290611035334355791925937633609308011131509622271]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 50834356111994020471615721766140486843482045409148002726921647004910587218276790440544262948891841028494996251786006747831255158154452234498280700148434568223477563628325403956892722490309058814178951664587289716482181826042853242588960102683530884057244858928294472942125896195443936480499344648163528357783635854631026737483730101262913671050108318510300389579951942721630530587566341243518358913427891704243488520729228433318488147599050522100504630893511883048253819138724294694368286404536774029344901343675415012837924218416097328643054223990401659504909068887844659833981881743628586211849402881065868854867429351734105679407336976041623687258786550926140866489339139135766863448534145402310643916553137588150573194596939099704682967911265578856759689652660595078810394604894554307476462585298395301571978481081025717721610807106561952178105206663523593441632070217438177574917351973980099659885186604332987104814021779234524835604408436676448481884604737293703266689679699147292012170875450448201235302934632092880781789012585224086127767387268429839239397747814663312081729269859074619375395548821283023704775221375615192886769473430861997259891012064758437221530928480819526372808215506509756263321713414043108957216983079227406956570977298482316620451048871944944492690877582195025146769288553235592839512673478056159984193545154122821675844314947872820875108191951183695044979310426191839963401967804088385770004762499439909360651282519705587952122696317312627441743981271763081597435967398442229853403799249547392823341908430131634766593029079667258420232601739533353176966777673726224094260559979645173164817986270043858991646168322151183907734167339008597629078752360559924814083323538453931099423277029609234239911626886348896998595938363653823595541338167908580378542568057098177328653587710151119530537022471081096447341096318260620346326578020382282368753811521079278391918369133295898174399549020445595382537593510867746496103298118152284258030113092071844839336262750069513268617429030606137523496751694185793604201552905891142301812600317493666319514100174488062732381902226192080504709104240470214412442621706080370932549202241899633032023254113936826124572263100809407613009014324014170695368839307091891763809438521419660486608551327247379878234638035622894836480666874759795363493110689627070169770106028676026893525015825720465025190162157668587785291447871190171250981064115147368129556787531727118036893390007746234669774765611889808405057089136882636825454835036866369212588630865229878065081062190062461599747013160519691252220970748978007523300075049694056220012469377153398288927935472836705476572612067771920994390827895895979457981685724847778354078812250577793754272207942242399763048428440965572748353798768299574561273479904516285029134315707266415061817770783780649412355415922807264048228890475771747973462620697522)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [5709682299703242907810907244670504708357473798,673037077993911774943133997958344110910133766042810478651653703266,2198842669332445249914404882020,33798362752554826483303,269190737200433895585316000263957595759,7350114312785151616,5709426384763278140131139015361519365721966216,2314191267959234614994281113046311430801105,22068054023492532301205824300402386,211370147068762813583081888004559327868113011773720190780238159822337581759091647940085462,32912972882273091667686,2535562359131760278014010017512,2535565987089810742618943866604,6670186922376381511668136138201244931684336769689285347075,2535562359131760337401865586443,210649493819479197258644125078659791648362505088235655925791409950,17688400557238106838472456219150111,2139420334092844139634905335586,14280549670473979084806523451885349,20041160013229276589337020874377000,170159683157352583333750468155447461678,170159764287086503670585629604699195186,23854161015161557157064848141865519533547249472611311315710079003005241340,2297877857420372507183911815165,261153952214301846335670270,14136488678907110651829078265635389798072307355396916932992800512887506943]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 2971366015413168586048474405023230669982704908166383875165975654334725199697234511778676243158515086505719383536201371236567475873167666305106572320934517785165276823086223265136793567127609210974218910497943638493873434576013444357470955535572875396314883685884492530696735156437429989703116779745586324185315454450923106957886432075767914310422702216260620511043600396196974429892879001153605454725586071625274715687249899586773198380594849062988822657422994608314359552744085300505906254292266961539287612015583795375765283512096831353687859750810821408145803571902266716120214122638072643331825956767563721848579071280336948339550986620903996861265739206704931813360316044727232694496775773031248753303007556690457000323922442768045687379565266647574957207112749800449500495286742801532035060084292611608301047777639532946047131101968672983164764468683501981640502901909040148173789743726831694722642317623161897173864160746301279635959353161168031096569952270773562825894550550495539095646667870988491036850208436655539651852282738925254016764809492476598554302727021068393853039564582178867977032677626552882011643762207438127291641450465709495939892786271888101434755956552647304613283347975613560949517623164602023568445769928367197000678853874773932897210071369986729777894835610059794888775947107417709161830556988814491187014029739951693122663937229011120266851951205610511731410279965435798936018112999645766095496660855759152239696469427203269361353703386118457840083599145276076225387383335353850492928910707330149804554854539258760933453716465548783859559963902360645653827045744745823949349604940367373633290829578635947706000144006530752838029753454492646907395095973408312980054748639049690079655797610346693876525559715781042725037437607866848728216926444197093689891897831739933036814286510362351329489042665431427145185742380536972148644083391759654117520102818432969774026967009581656551568786315691522621550502584610495964869510597136002244952164758081931996502763345084860080156842873810915277343121309575860089980315481917853951576089817308761200686380619996184838558413868829692482052522859289235507477969222664574433483131119451683038876025250377185807271119433110391915393828269580532028904200249916344499532455923671693856664296609363250888523812536881033591190513702965730956897370056331677945161977945913558699297753575720844429401811745134526320292596348631355029624997397004895136796968397654526842795061504320287307279938047318173589451858634313302282390082911528976729746786776825146474029012576470452224492752852391785600355910987209315223545253575628159833767472824904800641905213866537228796785758840570642878283730120150277954804482894345285269464143230556622398160581072340141320610564731184624038910754269987967809043421067371466564586485890112064660348578882851397698832703021101246017342802359961996008770880969572131185032382753349267843095460500799267964653858948962325574196976866598126313215949)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [46050177266440010297449035953134251862182825164753951632209650537854060607,170161468049074656721291742775500785851,309521907741423795257166013,957899239696008679033249757145089479871421024067143978,309521907309078231029598508,210649493819422325479966044445530901635349571303481587223025109293,268530017900632898903945438645149747504,9168728747889561832845443982608690,2129486587090971588391244417332,280488501042688905905457461,25975177541944599136567,3149660633370258122571590085625935456358660375095391386096770268820787519469865278,115806115257607043227949584828595647538779111065506713747934653168677944510784,14185951195434006894801252824080348611188299008764205827600009857289147565530886759654418515446095,1208828534726688161469227515232404353468754,115805783919791746246236373004583877970867139458768063064905751464003942697304,3464642781244995284381832554074320170106096410842698289634792962214241,115805783919795038259736338923251874331033280694297477016288674976510440065392,948683696190316957362531447802779645902990850939783767175903209409838756258859406,609245570089688995039486178996912353395821029160474209930301093277318515183693790963767895706468022962579,26044853520097370673971398719800603121820669676893685240549275140791590884840808073642,1731683495536362969768845275532819982259093259877958065472965562419368803411978199969588005311,24831930459904395325546467463551870542337820261995867671857453975862967700569347803588,25802019905854835642466050179082192337260112724860472151542796998840310222750019176907,170158709284807971035483717745590946259,948683696190316957364942026529622257493320099461652551851332388398697520361064929,315253029521347032038648111091583020000432203960552648614543982437517403747827940976970713006648311258435512678173179,1043084775485452969616677779431770606590533739734784952987854752253159346853470072030093330943]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 1200038081022189524223924808815484248658271432889069189523384025291244311833332728448532133538597147553672627848479984748834611867545472460507372960434873701435118079027762484092444689932273472120098768676253405624618825155773140175165579459665631129922083154221314511322311805869372023605257922608669570770891681053022255499391248267809322964583734237077654157965915296286287185476683509938115328532590753617863220752160754777677855053638158589815530129491253950901328955658710243838718971031834236306323233688979706189822811027014271271656006096728066560930954438168221663541405226426482837026172925795935729374877935476630548593279290584748442064206499447104730215480918195038761034006936559640054454233668613656785961284617669739778270404574046187002450962144339867765136554761699268374992948482617708132499636717634181173332981387440174212689624473739669368211994725645442182503383033769609525365376612946634335641389773079544886901451399787587736115132076417065008461114673505391180201230601975339225799258352818086866965787539490552973277846932093782558950085065056533460722886278143704056199066484132313954045433023480026801961689322061489387154470217302419139359280140335573994213729845972029321790941960362903586595046051977579153593732396540361511535539188753297882947692645357915103125388055991031949582010674679354889917534684008136918579972287155628753911836559873980395008031005102111457538457769627820296267273293908424538259372665042379277989380484704775507486004262199284841241310349534980520968472058082013782155170807298672684712269559091579223297450718974651823616010284174348501219354137440443893576405543496439386406491247991253970236447001901911555521686810925690155036951909774588891785213564508786611828642411573572796619787882489567435519928746497210085982401693231390274660237662114028679542287120835436758128513920515921158238239687549286026962660775977626830633682674089746608581931433577695508345691964396608486618029415195606623862200599890742931435028670555537705025426403310316315699366836619945092853129564843473177018546968096352330577128236908819312288742039143175622450353261560366641326949001881556824644501229578722215893807087141399210300381638383766358866876042716068161916062613555640178542247205993445968816751074791526406632822294827244204671102995346378801496182659777448762777623613989522966075350525516609504891306792211674017135061689486884334314056936178288117370207534003928866601665702854435219707301997900091857660544161874166776712035335140916386734401830520863079690797223703929537798505015958364909356842341037888225610864694332891875035509334756629350168906417928728267925153387926920576785649335753407826421556250119912635284100703759334441370292512610621466865996860670859927678610417948715110084299950463505460821063420687310739190289359812223998362763806385987494215752825)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [8631864989050593730805079590409645122391378448629264435855,15700421600474885029640349971749457402320931473,2535603466742941052527793949361,3138931043735107064728329990188967600871688636702449748729,2703772275829688746173692005115,143573987109818319025330379279100037886,15700421600474885029636724374882234232744987391,289634516138070767121115392297628543723352546234725812979045190422,948683696190316957362531447802779645902990850939783767165022729405311308481645338,20771356515466616103215033063852827,20771485314429932144582765125323585,210649493819527087744296184105483489992960952250223741523359648586,210649493819422325479966044445530901635349571303571668012739283855,210649493819422325479966044448189682155379002741135384325596072865,20762178655091198218330517718350967897752249190915664926854157383776816076,28272100962064090660935168394920405652691035253688427547610697351953599487]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 2075942443586114276116206456364542404419974534677932729680514223603406905504753808574330420728909092894657494874084281701832362870476877491070984707244351964663001554028592982157444300656715202911395874458215788785606972269756763902718148455260418732891423908875880725997273040353477983859936956086194743413304419749314887564450061437358856908586597489402420701061570821644403401745525549078223378634309407203492315198186154955078057727490402046164281397134204483121289161857675445017924728148312070446581222499083594057539450538413805897625618451194227484302151165018993589064636578938915096755564787947404603924412302967778397503801169697395775744156351277298120714636395754448574581785137168600354623893335668416787395387874822090518984990427803849883748240505411569848474577543455041520260656272505317996101514115825137377837486314022351886941483489069039346131464548758337455448206412210122579054824527070938902853716929356185829284166983037335825254273103688849167300874408887819491543451247714136873149641261973914360625422223957361917827079372370759769515882428260548234280180782100323892385014388610118415856706952524516776529301635485418534629103662292389202044798721989768420185884058722754647421960736091777152938492281749434664729543377482680472074139272999561150016392817933419992459695596998898170828813071192990359865982455033232015146078158894673201955060971410745098637550197547650634879365589248700195788207186290816288214522014121401613745939038022500336524859549180057830171860213277711037192422224509388874432733692921669055540156893161716695101611642467551398720244574684167165035478081415717227935440659091087081088402385022761123408216427583059309947276719317059922241766720565318738214061447935719294173009338823447633354337404106966469232752973523332918074485988796705318014338421649225341864564340664523466637871473344929876595333078371246813689853472295314161365283364115101337562805671545659147854494171309295654270397872001057083833536756247420505624691080954603449137517482053376291789132270325463991555554388863598211617367024364454413988180846407073292544043144560802467755646101738594663708123211168969136526867490470173031035435633269316603915669715075984289702507252897822785547619049614456358969953556354162821577842204565516320073214712829259727167172123639980938364000400738990617787177080437775225046102222009313372114705973450924722377755084518695298297232595815925349631179623580535825233945776083608915968103832622835673757260457812249406479952096960099568081183271463576896865943531345142005698701313550072639150828614114031738998014432558238160995229231703912656653244966687339766059641116479040844134396124019983586939976365959510663030883064877759706430573605759458899901381600202345429676321664312222762037154196440661589764906951905342041051829059351282664863787214319017891256131604810405759194938937395281941056994538295600696)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [25714049538503701840816167534854846391033883215757029690002444,60211920257775646985229,69999933965340901724199732317088742365206453779482282697989798269424334586046566285730644614795447383,121361198586556230125256319678238980078406978205307070655615475566270324896248582841257052,14136448232403484366161578248704556304736431922667594048746440385957678459,14136475198933777051929385882428388022692135258419686323344413059862187445,521542885308826158852624112034007982751014406656934837247682807436283055418023617193536802241,14136448232403483875742052353218121178790311121832132553057437118254763504,8560118009291302129137,3179303407883673253295409417196669925987716358201228243107815460072164535333768692,25962128096456822802563102191668725,2535598632220308038014189981174,691506279363201237810811508017035469639165,766323776814834055265501920889089934466952088372399615]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 1012002333491137542344050743347753247673805550878747583773118094238714212561721085320372512523044425578968907499790712039855841669239981513859299446553836409397570011206220203762896122315136837451758940637260764785711702326608772673741239311003346334287416797294092961462157062304892182132126052675094683829043511381210785573889468798809264493238756531737307042009890023095202612734804969670081679631092061658883394595923268004633641605109043464419917872619030539301791960439651372222340677379164055770050342791489488991108155711437716865903279624862418809172176522859881679735449725948656120649778551847553246169433120614594807879667489531162687667203140045567614729991039580141277726852350755177533826909023958038564450427283717666254832976385687977898825252255281247181867494077704912190461290252189730869579564567264498571894869408187306029581075856048147547234422076879854459286275843237154865137841105289320281129029871030418633829500906333059378476894525280222686360791237070491391470408950829095921015843494023430856025400024488752429945736173116254216657338208262506430260046499045886116727422795385789567055623882273142626656041055474840608007354859989724296054761604576469747750852064846295450341810753948514208708986307120387516920613091494968829367727468538650743813924010666610447125020429158768609626636065387591551434694902294723806880485207626154714158375173642823017613221037128894467404856028040649473617802949925654831744907657047985554335216332091509819755751492706768741786737204284542928568817510140027841900954896881523969260613682400444375886185961826434097790709446771614656326728681720809790523941231430804672421453858804461743162354526743498647202008093005070208032570019438696406639143841611558262379983960674408670069438657929747383316363630966339974842099428990829910176580667994119875912038627317832271425862606434607934993874199111895845189800657659443893924842406551818798880761637732404915406890786412827267783816639787610408119329611111689321936832477780136884643960353340949867460464622942722379358255837107975255736279123797217221778097646297105022513777296652544043855264786529139875085927881299364908476060902322079749595793576166924472687576198716952760934755634403398624016858911992309178711280200123021648916829713149815777544436208780434897037509615439392691351873544959602408758463839569312633491330268253459252630610952100790934177768241852117483855135771354120802672577847037279750768082183736443426476492207136679962911780599769338803437856567112529928155144840448943057531725322958341698807897808812284251740010181539889470248021953327959465715294860367133059915748075483976543703776208882250850926394198671588558265886177038218302048898648991111412825731252625365017017280198022338209962763090932154464814101625746947569865068742138725219657805824115175921309037402055018095545849376)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [267783342809526103793945600625953774091393934570499317023032145859761079012995,1480991282711982096626890155780219043335817,2535567194835038674953224081036,309516888965902470027693722,170160006784570065347948156450287406809,209892598785992111615193658135469555319507392466881729218533601293513527611104,1719440169254847378351666447502636548889224653441836909968883266657314468090040035,2535603465709761043706167185126,14280163389658030996531090855579405,383169197119936499612489898417528113804237044118736654,3008719032616472336,210649493819527087744206970230336389518764715365810408624354447151,9168728747886609849339904451923761,115805783919824659752297786663765348197931119277303095988789888832643830861630,290398985238689423213102261088625175830070894535043871227001268260254381199197,1743213021746285757411938291597,115805783919836180895963776552815072571532969844781756628488332495270319443881,1304397898953049461431999538914413409131826420973640176178863054906357220399861716,63664902991787402576090192656460647611928362763586711437326087085922231624565316340895716,7771594603489673166026633439320711868275811388351490822727004245504736403436165353457,26606639198005917201455257482808777583825691797147273515905061864778657887488450572748956804097592579767931195391]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 77155411694742061399205739394155571716935391875831835327365986129227647006250397868185730987888759204836360785567153856786554643809209476389300153276626686529682974664796113863193235892768181073653543563357872263244022767085281955693429596531181655763168030346006071658772030055447285920833607329422987952934381160844333059275456154410730577132772415779979064828188712930542501324422410203012831974129864242599398696516389337511518803010497104876515844334326776205112440435505350535954379630708120265350080567101456063026044975987978237124036296682753501028539059073869347173991569390763799845017583389133427643744523733159725991599796168195538199955758503484455758699940690495024232735918567906259491031102825937718828257907889280400478554161309167820585902883712324109411509794722795061163505021793875429150504503968284032788922787332844328084548603914762605301147629523851629277624282114799338353371061390923251636493282953607993043017956806179336477609951825020615077769238879847004632871407361749065319938008815471560815310735810451941889508726791756806919875978936001900176796141190627981813059277383840575676723177422342734850483549558218959811030956826385772523766743891880844095241364802799811247914279717273106915087710210754781947767566792183405055004104684988914604942273037576321728382932268052544627725991568097905625699267034759121588607578793908084272960241412142444897153571464160159613603867798982057125283540867680134276022390104682083283377517346415666279507705606009025785517802901488874052649058660431174038295841831891815270751272558340240729171991447137337998069796630078356312785203653330973586643842651064841425237718651440447361167572986419315534307018195928256352970853406030891093243819660695330126201809584417846915914669074350770310645951042426439861581182069415027422538386860060050347204733025816585770399924524740402143372054135207495182817646015407489587364412556484854719564672623119040459365371711987022549113640927758857329916240708842788183402847138579685414460979767382649408458434211436851601100351075292884500850939388489618048016355693791536638916424372799625536944251409727523804708321117298320101796924241557708432781724288466115461241552955175955705552061444404066769694969814144254152067956550130533315810520315799923272050708605454502285379403408483480726992734570292555162017350222093045186147062219017743888682218839647923135630207215024549966687910396081906528899506737593554363202827713158903241112604863407606185622102359467596113492801095028745377895443514726256946823751137368855828256223713061769106626022498687786933718639409707783616298451737711568080557586897180150578974732731747665962813933167174134372143010343416955589079067272643743224889273538238965295185743472072091507577668116737315609768661577171858145312311327663728711826240181880245152256940250835952723784371099374670783243627404732160010020292331070616784337603435184)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [38872361065777824448966349863280657018344840771290317214790944124269973555,14136448232401877550776828192482308663517208233005583017163293333056081985,44727737969105759867006686975848786193547798336190111920508505043885051972,36222090468610248126260835742678368272503293432185546819023760416494014534,17780624229985861906863642322356839151155722677054946275115588339672240200,200699396966109185407996126,210649493819479197258554911203512691174166268203696213440053072169,14929576874268747151698191035421098,2911884889546088627904937189622039625623476899752695136513577376240096,2911884889546088520148786755399141326589912476984798102567505776300524,7209608165389230309965278050596643024930606831271347732282828370011371952272928854540772039676415]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 44779170536606644241645547568326739137699808474853600394258301644060465176095672490571170227683786980118182143790506280120919841027458599263024002456291577427061887795174421934159782124679099515393492510729840795154299003916294713661060231585408471832506580611959983263518377638613844175704898409756290320131088079753719409349399525680982029502535800154302321905860884981826326317718999123375833137553061588573974906878401824837332743843634929788685828469329305807433839913226180373637470146023975932492929267910483768596825133591037368342520176405351540888915752662736728509729586726468506284320110737424473695484279960409397397450559883023490046429469396975462043089015146678678503681738677349956310312895261345666204547389055928271230793467902387817586780844908317949556738883132916853504321276949674542558425229213487866454506693494592063184072828053970342137866919932271981180726099276107802632769518864132552204315959687054918976594571389828436509645028954058904292455690159917603522306762544921915380068627557798708756334342600063164252161034670085664531032905924044517207631968434171585926129415567778107655338957630815640999408718874460569883111452099337850970464880621553167616205992635561882684841932263515643844045290287584275549587831952678989922047612746158350337830968468071781086844679479715500902243894800896028410212002960377735195222964362111234864712152969579513598963207560430556886377461700439896166159173856570826492896928515607743500294019260975520030852372376449314123452139909536152503166200222898265456561640785789832969439273907631261891611277604730312082628586712914765207813610753136308897326340034862584929442833103373666506404214406059954444188690993422310525088359352544378223814461024727193658928008068967816464023693294685338631653134766367887389770812624123050015305696522102492197610606609952086978238058031832294615271455721582715081085887859770704946230035065876955632269099771139177583862829031194321745328472918667189050523486847512475395924028437114982110624091891297514415404070973158194307076601761515023573607432297148227411337937405060963150258556580338299486131425861797479114792159998515330240270930890005604437886890170508486945637723155235028122789615275327342407341183522063199331096828006525966067767105198685569226655733887474853068825849207147781344821321908446215503736756307191819143576816776670055323814224925215403204261324910075752408548464963817739118052653537577891425659615213538679913060943868035618073942255474800549184817422992282471131372504440573690043784721281580240928832731447718680947254153160875102361192406005239756112123109158110928778056094861084906469569636523997587215309360301560325713568751592647581664970353121918086643565086040111093938749941749351711426910116640152253416472300342699799213758879162848566144343332300808920653162354312890)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [355454698430919008807224945724775463448465743975529565027251212970,383169197119936496953141361979264850422603415907226462,23964588956710206668077344185728107818382715722343420062988209059717665791]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 817853089170383578894243953165969075827257072409434836307397966497807185687751634533334975960536369530780733551265440126129273262086568098138972141051296110492804605826646978153379391401330514129238169610511063867401594233007134444294183612750606257971055798351349015724906284544315337151418585806790085663833948211726129231421352954858984667548341130797885762421375782379276921827971277039497182915597439834006351045569397233157045490932079021177307716654122629353489186456459125468067894004668550659710089309831728640243232935494138028660637126328091427332593240824827838314351462460110936615869295074829444517886074792059537747568434882012182683958319681796365830191136855426501665015988352049633674587902875648344312939771313428221716324469634451663591159476467459715449993331791308671236668062844343885764325361422613825215897654526559703820573462382926361605046703776193875988793242792169220452867016010122283185160729880955932683356565206129666893915557663814053366088487762147309185119088039616925135974867677011081965441775471757742788653422338864566290149049603333410428420267255145061064237858791223247942219839558280804862803710412708087124886786813044909608797000342866213733529196117083390463895290751180198657970943248689381304830674265930876494576979911595533666388775513816279867962496185847759376375290300735547831718637904225626078908889387373409772322682781438111482941856623904664751052188748872829375125989170648139073934468624100709349688908693186157949081075430088596556908477451607675584874351804529099124531057546126519535156017693508227604990654526718408052181471402348768321704208670000725976553519496078006803600192148197343728062126403682888331024417269737599113080948344981107587288027727392123349659655531511908508811408519657373901786371188448235825491702991808878365613381270215601691908329328912012832456710967267711123245672080203989361316410821554664500824182397242683117172656801595090965417357933164274047805988984231416624545084166267984470777113810578449938770827155585007070390465203196562588993986084143722288673572755634627057279397978500316554288819431097118825791342152588128437062505725068219549325083473110721508709261512255578738163262227296624367717577716592753356047943251853025750905473595767104735645862110554871592943960206458492511853656506280148791055026893028475871649256273178432720336766738113299431809421849199998294695275727897363817605391675743370276485751468492664104934871271031546836241445674576425093969665765085536350448063882444124536795417035530560924969259534296722990712976832734230352745966881348984489081505696819740645008682273757448184910245788912062262919879445035454798045837784861572603039303072960000737051469960158482562000505938724009161175904963945097680177531186717049820459359474701487365279459098992489037509851548810353)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [25714049538503701751602292387754372194796998676314543951664130,1247988644866107429685209879559,25179296317037159042288760739368198982273874317541826762301962656483071015,135709537068320478041629984167215257355422161225724836714362213780010708456549,267783342809526103793945600625953551062163213005021153115472213994406322328779,1725640653369590506540104962563815053694628179105527933006977695962415,36222090468610247733891093640005507816766274990570545703014204190075606320,1725640653369590506548874284609127603610555899694564587353721759028529,1725640653369198139794080958453037431400446082765531069974221458462002,1725640653369198139794811709271702882859547925181889211484049424733491,36222090468610248126233898440937534395224558471724138894883653112756917556,36222090468610248126209952101673055556503113941049696709411419469077763381,1725640653368707684344840021938043429026102433131798223461777980740918,14136448232403685429576539853322772919866394043221603314152944714859631928,5446119876258248768613867431484528361779499880894590196801009065612601,2727251091832528641666403769856334769262837930195079445469137976275817370677892410,22341640944292074632531174459869224359491851182231402686623023318057006131736651978044,948683696190316957362531398756934931228007535751344213678364591387411649237570877,25714049538504432814642284971620179648807424083750472716080634,20771049489404237756460241326462459,170156518546842767191474113752368698879]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 706103297811813047578589479406218617356554900475892782273285174752455561500658101141614221938906215593521985050303726260042484901895204245184233012656825259336676874994063486244736531968712212851175571158402045633682161977540668688200756770747746377812448586781512776659031693769945783345175829923732175640967721549526164729093218136061458257538967409425421664617571703045478717054458124960470369764026860837252728960389869832452810178206640268460789479867292129913565069897673818373967211039220638371183747872814665482703823269935418067503148943674213629320172612530122770181546988999732078377004385876071103453542947030302809493627330345225503133554787864922152548160257191999602510054260894559367713658301583262302327295235947437728142971990857876319035797966857749473107376360604152320357950660034586618496653361560408748396821929006444130321049142590590612694280785315226250148550597188886549535112927247209951591045042507651004622595255735216308566289451487253325350906292952947841112940578495352331512253443625629173603124602378616993919365709997697318272991190242725397656935541903324894156935617827964207897554883959287132605027485865663810810265354890644853150861685678139823582501191433510428919311536466722879456340765591053702108575030894388176315833918258847048297245587895457765791296456570867886143677911037496639885111822855938544230069507524536770047838551650968937722203473729270639039030132942402733415751774898993129104377812250634185419382269487856597334858598854748735534722416692567574045519691072420313052519666609616983343163475780755352044806423825710791178472372081892938241500872561761968251672198800960289852577977706958611606038597502971624510587869147094933891698221922920458752294470047466349212367913386181202690509951016980418710357667086519313998356702413511257518903973789988351539874398118279708990860584840164036797004076530323771132845222285065378005778640437189947282826781813387962680923236559090095746754060178479690031549394840594420638464609347500221233905068157297164519329718155606823552395675845099073691863065405578639747009608786384312627079279979738989035298571853607714447883402225798588504361704049285713610104678358838877707695074432245906581910566747154807586911376260566697744996755061898555863496959768780279749553014886864472433370505342106900762403893688181200363233126064572987489101051954863291098966395733496885640097262840813065742498262960085978706395911582804582757632619467334390215681421820006254189117591057651830329974968590430269268891847141361991414524032000241419080200756932925329749216451522934366335731183722787047432210991806967612027026794584268184122396078498808074821403936883617587811846669234959380390924497206210150877074685875881962079806424289750511271596643012879272896752610114078363601621186109828712115863926890953910470902340544158614202400675515949610559059547418015471345768749828026424941511105048663941221695369332732513971765403920192234455254181)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [3138922062805627655224889207489547387060180502479802423109]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 326 s35 22016 (Replay.Compact.unpack 326 22016 131786173716592418492471506948367872358837406132237022678218404128252088093037240267164288974066893284212025200407181630415449040683542412685585455248225274137692423867075166597177752683279902392666928912673303270408080631510207484462453399089521581662492570705362069409259539942355867588720304287878307893556920159117821926032255397443028794716817505340267152056391052156854560873508685474667062700897410615069999353501044304808134890653003336932447211944410437909997330377847980595016617400472134076662776849506320243337560696222942563072400190641036491402891860831481934098812657707706098623939840674057654493009715323689507051617053189624564284347127076492942889032169769326810651146206201711527183070382864074136469713370094787253252849100243943701941270098568209423593977671755122144569407139299484291530019110008362863999825013531216123791032659634503584354885765389317224599699591840402649241941758151824080107939070436675433262773515928197072918230941247337462374236853197692743310376314550701249284677411194391381593299179455681123216340399572558272247603918421665930348010976634380666895015551437597090446355341347190550290668247733880815113390798546374314966704230826369917889908829205467107200963260568431241473302226257113666039094810142842395502711750559367515989434534498651429226570246748954608197165510742990649477936175382430595619707721468409999375344524914817491945238336057266148289320086355343452831613980136735089674680810655993387521853458786900534699954086061533902273751776873384118547904362155666209537825136043181669700270196981654382287131434978146206003871211460699512616981272628119286280004756769370730867580149140133151378473394534488815736598199835444773694143339711689912591595687013934671021151162371655077802936972739316139183025554829116093137227943296496507130190797076)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert001256.Roots f) : Sat f 362879242849282185895476320281176309824 := by
  have h := step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))) 22341
  rw [show get s36 22341 = 362879242849282185895476320281176309824 by decide +kernel] at h
  exact h
end Packed001256
open Q7.Orbit001256
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  have ord : Good z := ⟨inj,adj⟩
  have h := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  obtain ⟨i,hit,ok⟩ := Packed001256.last (assign z) (Cert001256.linkRoots (h.model cut))
  have bit0 : assign z 34 = false := by
    have eq : assign z 34 = true ↔ Seen z 33 0 := cell (x:=33) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h0.mp (eq.mp u))
  have bit1 : assign z 38 = true := by
    have eq : assign z 38 = true ↔ Seen z 37 0 := cell (x:=37) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h1.mpr trivial)
  have bit2 : assign z 35 = false := by
    have eq : assign z 35 = true ↔ Seen z 34 0 := cell (x:=34) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h2.mp (eq.mp u))
  have bit3 : assign z 3 = false := by
    have eq : assign z 3 = true ↔ Seen z 2 0 := cell (x:=2) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have bit4 : assign z 27 = true := by
    have eq : assign z 27 = true ↔ Seen z 26 0 := cell (x:=26) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
  have bit5 : assign z 62 = false := by
    have eq : assign z 62 = true ↔ Seen z 61 0 := cell (x:=61) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 60 = false := by
    have eq : assign z 60 = true ↔ Seen z 59 0 := cell (x:=59) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 64 = false := by
    have eq : assign z 64 = true ↔ Seen z 63 0 := cell (x:=63) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have bit8 : assign z 26 = true := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 30 = false := by
    have eq : assign z 30 = true ↔ Seen z 29 0 := cell (x:=29) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have bit10 : assign z 10 = false := by
    have eq : assign z 10 = true ↔ Seen z 9 0 := cell (x:=9) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h10.mp (eq.mp u))
  have bit11 : assign z 28 = false := by
    have eq : assign z 28 = true ↔ Seen z 27 0 := cell (x:=27) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have bit12 : assign z 12 = false := by
    have eq : assign z 12 = true ↔ Seen z 11 0 := cell (x:=11) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h12.mp (eq.mp u))
  have bit13 : assign z 16 = false := by
    have eq : assign z 16 = true ↔ Seen z 15 0 := cell (x:=15) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h13.mp (eq.mp u))
  have choices : ∀ i : Nat, (362879242849282185895476320281176309824 : Nat).testBit i → i=6 ∨ i=20 ∨ i=24 ∨ i=32 ∨ i=53 ∨ i=55 ∨ i=56 ∨ i=60 ∨ i=68 ∨ i=70 ∨ i=77 ∨ i=120 ∨ i=124 ∨ i=128 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (362879242849282185895476320281176309824 : Nat) < 2^k := lt_of_lt_of_le (show (362879242849282185895476320281176309824 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (362879242849282185895476320281176309824 : Nat).testBit i.val → i.val=6 ∨ i.val=20 ∨ i.val=24 ∨ i.val=32 ∨ i.val=53 ∨ i.val=55 ∨ i.val=56 ∨ i.val=60 ∨ i.val=68 ∨ i.val=70 ∨ i.val=77 ∨ i.val=120 ∨ i.val=124 ∨ i.val=128 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11,bit12,bit13] at ok

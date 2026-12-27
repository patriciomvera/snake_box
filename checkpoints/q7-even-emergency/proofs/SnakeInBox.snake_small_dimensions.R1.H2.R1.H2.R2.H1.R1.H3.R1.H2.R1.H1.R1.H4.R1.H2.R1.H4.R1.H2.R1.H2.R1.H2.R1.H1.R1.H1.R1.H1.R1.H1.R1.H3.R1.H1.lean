import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
import Mathlib
namespace Q7.Orbit000356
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 24 z).toNat +
  (adjacent 40 z).toNat + (adjacent 48 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 24) +
      (l.filter w.contains).countP (adjacent 40) +
      (l.filter w.contains).countP (adjacent 48) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,mult] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;> rcases Bool.eq_false_or_eq_true (adjacent 24 z) with b|b <;> rcases Bool.eq_false_or_eq_true (adjacent 40 z) with c|c <;> rcases Bool.eq_false_or_eq_true (adjacent 48 z) with d|d <;>
      simp only [a,b,c,d,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) := ∀ z ∈ columns true, ¬bad w z = true
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,24,40,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) = 16 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0,24,40,48]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 24 (by decide)
  have h2 := bound 40 (by decide)
  have h3 := bound 48 (by decide)
  exact List.countP_eq_zero.mp (show (columns true).countP (bad w) = 0 by omega)
end Q7.Orbit000356
namespace Q7.Orbit000356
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
    (ports : Ports p a b c d e len = [0,24,40,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit000356
namespace Cert000356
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
end Cert000356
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
namespace Cert000356
open Q7.Orbit000356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,24,40,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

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
end Cert000356
namespace Q7.Orbit000356
open Cert000356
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
end Q7.Orbit000356
namespace Q7.Orbit000356
open Cert000356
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
end Q7.Orbit000356
namespace Q7.Orbit000356
open Cert000356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 24 40 48 = [0, 0, 0, 3, 5, 6] := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,?_,?_⟩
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
end Q7.Orbit000356
namespace Q7.Orbit000356
open Cert000356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 24, 40, 48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit000356
namespace Cert000356
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 40 v)
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 738238467) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (leaf 9329221763) (.fork (leaf 9329238147) (leaf 58638879653990817760051331))) (.fork (leaf 20341569134595) (.fork (leaf 78582687194285503361908741) (leaf 77524764762243))))) (.fork (.fork (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971))) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311895646339)))) (.fork (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 78624276406403))) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131))))))
def RootsLLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLLLL {f : Assignment} (m : Model f) : RootsLLLLL f :=
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)), (m.pinC 0 1 (by decide))⟩, ⟨(m.upC 0 0 [1, 4] (by decide)), ⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)), (m.upC 0 1 [1, 2] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 1 [1, 4] (by decide)), ⟨(m.upC 0 1 [2, 4] (by decide)), (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩, ⟨(m.upC 1 0 [0, 3, 17] (by decide)), ⟨(m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)), (m.upC 1 1 [0, 3, 5] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 1 1 [0, 3, 9] (by decide)), ⟨(m.upC 1 1 [0, 3, 17] (by decide)), (m.upC 1 1 [0, 3, 33] (by decide))⟩⟩, ⟨(m.upC 1 1 [0, 5, 9] (by decide)), ⟨(m.upC 1 1 [0, 5, 17] (by decide)), (m.upC 1 1 [0, 9, 33] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 2 (by decide)), ⟨(m.upC 2 0 [3, 0, 6] (by decide)), (m.upC 2 1 [3, 0, 6] (by decide))⟩⟩, ⟨(m.upC 2 1 [3, 0, 10] (by decide)), ⟨(m.upC 2 1 [3, 0, 18] (by decide)), (m.upC 2 1 [3, 0, 34] (by decide))⟩⟩⟩⟩⟩
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 83022725570691) (.fork (leaf 1122313) (leaf 22541129293831))) (.fork (leaf 40133315338247) (.fork (leaf 40134925950983) (leaf 22541129293829)))) (.fork (.fork (leaf 40133315338245) (.fork (leaf 40134925950981) (leaf 40134926016521))) (.fork (leaf 84122371432583) (.fork (leaf 92919001325703) (leaf 110511187370119))))) (.fork (.fork (.fork (leaf 110512261111943) (.fork (leaf 84122371432581) (leaf 92919001325701))) (.fork (leaf 110511187370117) (.fork (leaf 92919001391241) (leaf 110511187435657)))) (.fork (.fork (leaf 110512261177481) (.fork (leaf 110512261243017) (leaf 7379454313395251101828))) (.fork (leaf 1138699) (.fork (leaf 23640506720259) (leaf 78624544874627))))))
def RootsLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLLLR {f : Assignment} (m : Model f) : RootsLLLLR f :=
  ⟨⟨⟨⟨(m.upC 2 1 [0, 6, 10] (by decide)), ⟨(m.sepC 3 (by decide)), (m.upC 3 0 [2, 7, 19] (by decide))⟩⟩, ⟨(m.upC 3 0 [2, 7, 35] (by decide)), ⟨(m.upC 3 0 [2, 19, 35] (by decide)), (m.upC 3 0 [1, 7, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 0 [1, 7, 35] (by decide)), ⟨(m.upC 3 0 [1, 19, 35] (by decide)), (m.upC 3 0 [7, 19, 35] (by decide))⟩⟩, ⟨(m.upC 3 1 [2, 7, 11] (by decide)), ⟨(m.upC 3 1 [2, 11, 19] (by decide)), (m.upC 3 1 [2, 11, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 3 1 [2, 19, 35] (by decide)), ⟨(m.upC 3 1 [1, 7, 11] (by decide)), (m.upC 3 1 [1, 11, 19] (by decide))⟩⟩, ⟨(m.upC 3 1 [1, 11, 35] (by decide)), ⟨(m.upC 3 1 [7, 11, 19] (by decide)), (m.upC 3 1 [7, 11, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 1 [7, 19, 35] (by decide)), ⟨(m.upC 3 1 [11, 19, 35] (by decide)), (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩⟩, ⟨(m.sepC 4 (by decide)), ⟨(m.upC 4 0 [6, 0, 20] (by decide)), (m.upC 4 1 [5, 6, 0] (by decide))⟩⟩⟩⟩⟩
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def RootsLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLLL {f : Assignment} (m : Model f) : RootsLLLL f :=
  ⟨linkLLLLL m, linkLLLLR m⟩
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 94017707663491) (.fork (leaf 111609893707907) (leaf 94018647187587))) (.fork (leaf 1155085) (.fork (leaf 24740152582155) (leaf 42332338626571)))) (.fork (.fork (leaf 42334217674763) (.fork (leaf 24740152582149) (leaf 42332338626565))) (.fork (leaf 42334217707533) (.fork (leaf 42334217674757) (leaf 86321394720907))))) (.fork (.fork (.fork (leaf 95117487743115) (.fork (leaf 112709673787531) (leaf 95118293049483))) (.fork (leaf 112710479093899) (.fork (leaf 86321394720901) (leaf 112709673787525)))) (.fork (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 95118293049477))) (.fork (leaf 112710479093893) (.fork (leaf 112711552966797) (leaf 7527046280383705464964))))))
def RootsLLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLLRL {f : Assignment} (m : Model f) : RootsLLLRL f :=
  ⟨⟨⟨⟨(m.upC 4 1 [5, 0, 20] (by decide)), ⟨(m.upC 4 1 [5, 0, 36] (by decide)), (m.upC 4 1 [0, 12, 20] (by decide))⟩⟩, ⟨(m.sepC 5 (by decide)), ⟨(m.upC 5 0 [4, 7, 21] (by decide)), (m.upC 5 0 [4, 7, 37] (by decide))⟩⟩⟩, ⟨⟨(m.upC 5 0 [4, 21, 37] (by decide)), ⟨(m.upC 5 0 [7, 1, 21] (by decide)), (m.upC 5 0 [7, 1, 37] (by decide))⟩⟩, ⟨(m.upC 5 0 [7, 21, 37] (by decide)), ⟨(m.upC 5 0 [1, 21, 37] (by decide)), (m.upC 5 1 [4, 7, 13] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 5 1 [4, 7, 21] (by decide)), ⟨(m.upC 5 1 [4, 7, 37] (by decide)), (m.upC 5 1 [4, 13, 21] (by decide))⟩⟩, ⟨(m.upC 5 1 [4, 13, 37] (by decide)), ⟨(m.upC 5 1 [7, 1, 13] (by decide)), (m.upC 5 1 [7, 1, 37] (by decide))⟩⟩⟩, ⟨⟨(m.upC 5 1 [7, 13, 21] (by decide)), ⟨(m.upC 5 1 [7, 13, 37] (by decide)), (m.upC 5 1 [1, 13, 21] (by decide))⟩⟩, ⟨(m.upC 5 1 [1, 13, 37] (by decide)), ⟨(m.upC 5 1 [13, 21, 37] (by decide)), (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))⟩⟩⟩⟩⟩
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1171471) (.fork (leaf 25839664226315) (leaf 43431850270731))) (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 43433863553039)))) (.fork (.fork (leaf 43433863536651) (.fork (leaf 43433863536647) (leaf 87420906365067))) (.fork (leaf 87420906365063) (.fork (leaf 96217938927759) (leaf 113810124972175))))) (.fork (.fork (.fork (leaf 96217938911371) (.fork (leaf 113810124955787) (leaf 96217938911367))) (.fork (leaf 113810124955783) (.fork (leaf 113811198828687) (leaf 1187857)))) (.fork (.fork (leaf 82209907429028706310520840) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136))) (.fork (leaf 82209907429036952849055752) (.fork (leaf 97316511015049) (leaf 114910844559501))))))
def RootsLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLLRR {f : Assignment} (m : Model f) : RootsLLLRR f :=
  ⟨⟨⟨⟨(m.sepC 6 (by decide)), ⟨(m.upC 6 0 [7, 4, 22] (by decide)), (m.upC 6 0 [7, 4, 38] (by decide))⟩⟩, ⟨(m.upC 6 0 [7, 2, 22] (by decide)), ⟨(m.upC 6 0 [7, 2, 38] (by decide)), (m.upC 6 0 [7, 22, 38] (by decide))⟩⟩⟩, ⟨⟨(m.upC 6 0 [4, 22, 38] (by decide)), ⟨(m.upC 6 0 [2, 22, 38] (by decide)), (m.upC 6 1 [7, 4, 14] (by decide))⟩⟩, ⟨(m.upC 6 1 [7, 2, 14] (by decide)), ⟨(m.upC 6 1 [7, 14, 22] (by decide)), (m.upC 6 1 [7, 14, 38] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 6 1 [4, 14, 22] (by decide)), ⟨(m.upC 6 1 [4, 14, 38] (by decide)), (m.upC 6 1 [2, 14, 22] (by decide))⟩⟩, ⟨(m.upC 6 1 [2, 14, 38] (by decide)), ⟨(m.upC 6 1 [14, 22, 38] (by decide)), (m.sepC 7 (by decide))⟩⟩⟩, ⟨⟨(m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)), ⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)), (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))⟩⟩, ⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)), ⟨(m.upC 7 1 [6, 3, 23] (by decide)), (m.upC 7 1 [5, 23, 39] (by decide))⟩⟩⟩⟩⟩
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def RootsLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLLR {f : Assignment} (m : Model f) : RootsLLLR f :=
  ⟨linkLLLRL m, linkLLLRR m⟩
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def RootsLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLL {f : Assignment} (m : Model f) : RootsLLL f :=
  ⟨linkLLLL m, linkLLLR m⟩
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 6493974569610265067656) (leaf 7674566190327676371080)) (.fork (leaf 7674638256168252850316) (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928)))) (.fork (.fork (leaf 83418980840616371656237074) (.fork (leaf 86321931657349) (leaf 99516339658901))) (.fork (leaf 117108525703317) (.fork (leaf 87421443301511) (leaf 100615985504407))))) (.fork (.fork (.fork (leaf 118208171548823) (.fork (leaf 118207768879239) (leaf 118209782161559))) (.fork (leaf 100615985488007) (.fork (leaf 84122774184073) (leaf 101715094462613)))) (.fork (.fork (leaf 101715094462601) (.fork (leaf 119307280490633) (leaf 119309428007061))) (.fork (leaf 6789122479188201341064) (.fork (leaf 7969714099905612644488) (leaf 7969822190145161576596))))))
def RootsLLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLRLL {f : Assignment} (m : Model f) : RootsLLRLL f :=
  ⟨⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)), (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩, ⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)), ⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)), (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 9 0 [8, 11, 13, 25, 41] (by decide)), ⟨(m.upC 9 1 [11, 13, 1] (by decide)), (m.upC 9 1 [11, 13, 25] (by decide))⟩⟩, ⟨(m.upC 9 1 [11, 13, 41] (by decide)), ⟨(m.upC 10 1 [11, 14, 2] (by decide)), (m.upC 10 1 [11, 14, 26] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 10 1 [11, 14, 42] (by decide)), ⟨(m.upC 10 1 [11, 2, 42] (by decide)), (m.upC 10 1 [11, 26, 42] (by decide))⟩⟩, ⟨(m.upC 10 1 [14, 2, 26] (by decide)), ⟨(m.upC 11 1 [10, 9, 3] (by decide)), (m.upC 11 1 [10, 9, 27] (by decide))⟩⟩⟩, ⟨⟨(m.upC 11 1 [10, 3, 27] (by decide)), ⟨(m.upC 11 1 [9, 3, 43] (by decide)), (m.upC 11 1 [9, 27, 43] (by decide))⟩⟩, ⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)), ⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)), (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩⟩⟩
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7969822190145161576584) (.fork (leaf 7969822190145161560200) (leaf 87421711769739))) (.fork (leaf 102815008792731) (.fork (leaf 102815008776331) (leaf 86322065875085)))) (.fork (.fork (leaf 121506572230805) (.fork (leaf 6936696433977169445004) (leaf 8117288054694580748428))) (.fork (leaf 8117414157133615939732) (.fork (leaf 8117414157133615939724) (leaf 8117414157133615890572))))) (.fork (.fork (.fork (leaf 122606218076311) (.fork (leaf 7010483411371519295630) (leaf 8191075032088930599054))) (.fork (leaf 8191210140627843104918) (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142)))) (.fork (.fork (leaf 53330676293649) (.fork (leaf 1351717) (leaf 29140078370853))) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 95119098552453))))))
def RootsLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLRLR {f : Assignment} (m : Model f) : RootsLLRLR f :=
  ⟨⟨⟨⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)), ⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)), (m.upC 12 1 [13, 14, 4] (by decide))⟩⟩, ⟨(m.upC 12 1 [13, 14, 28] (by decide)), ⟨(m.upC 12 1 [14, 4, 28] (by decide)), (m.upC 13 1 [12, 9, 5] (by decide))⟩⟩⟩, ⟨⟨(m.upC 13 1 [12, 9, 45] (by decide)), ⟨(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide)), (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))⟩⟩, ⟨(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide)), ⟨(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide)), (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 14 1 [12, 10, 46] (by decide)), ⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)), (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))⟩⟩, ⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)), ⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)), (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩, ⟨⟨(m.upC 15 0 [7, 31, 47] (by decide)), ⟨(m.sepC 17 (by decide)), (m.upC 17 0 [19, 21, 25] (by decide))⟩⟩, ⟨(m.upC 17 0 [19, 21, 1] (by decide)), ⟨(m.upC 17 0 [19, 21, 49] (by decide)), (m.upC 17 1 [19, 21, 1] (by decide))⟩⟩⟩⟩⟩
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def RootsLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLRL {f : Assignment} (m : Model f) : RootsLLRL f :=
  ⟨linkLLRLL m, linkLLRLR m⟩
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 125905692598437) (.fork (leaf 8412526037914533249156) (leaf 8412526040113556504708))) (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655)))) (.fork (.fork (leaf 56628003282983) (.fork (leaf 127004935774343) (leaf 127005875364007))) (.fork (leaf 8486322024707295297670) (.fork (leaf 1384489) (leaf 31338833174565))))) (.fork (.fork (.fork (leaf 22542605918217) (.fork (leaf 57727112241189) (leaf 31338833174537))) (.fork (leaf 57728185999399) (.fork (leaf 57727112241161) (leaf 31339370061833)))) (.fork (.fork (leaf 57728185999369) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308))) (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))))))
def RootsLLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLRRL {f : Assignment} (m : Model f) : RootsLLRRL f :=
  ⟨⟨⟨⟨(m.upC 17 1 [19, 21, 49] (by decide)), ⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)), (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))⟩⟩, ⟨(m.sepC 18 (by decide)), ⟨(m.upC 18 0 [19, 22, 26] (by decide)), (m.upC 18 0 [19, 22, 2] (by decide))⟩⟩⟩, ⟨⟨(m.upC 18 0 [19, 22, 50] (by decide)), ⟨(m.upC 18 1 [19, 2, 50] (by decide)), (m.upC 18 1 [22, 26, 50] (by decide))⟩⟩, ⟨(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)), ⟨(m.sepC 19 (by decide)), (m.upC 19 0 [18, 17, 27] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 19 0 [18, 17, 3] (by decide)), ⟨(m.upC 19 0 [18, 17, 51] (by decide)), (m.upC 19 0 [18, 27, 3] (by decide))⟩⟩, ⟨(m.upC 19 0 [18, 27, 51] (by decide)), ⟨(m.upC 19 0 [18, 3, 51] (by decide)), (m.upC 19 0 [23, 27, 3] (by decide))⟩⟩⟩, ⟨⟨(m.upC 19 0 [27, 3, 51] (by decide)), ⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)), (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩⟩, ⟨(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)), ⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)), (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩⟩⟩⟩⟩
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 92919941079177) (.fork (leaf 101716705222821) (leaf 8560118009301034123428))) (.fork (leaf 8560081976655523119240) (.fork (leaf 8560118005452542083208) (leaf 8560118009301034123400)))) (.fork (.fork (leaf 8560118009301034107016) (.fork (leaf 1400875) (leaf 32438747504683))) (.fork (leaf 25841543503883) (.fork (leaf 58827026571307) (leaf 90068884532266470469812234))))) (.fork (.fork (.fork (leaf 102816082665643) (.fork (leaf 129204361732267) (leaf 8633913991695749628042))) (.fork (leaf 1417261) (.fork (leaf 33538124898341) (leaf 33538124898317)))) (.fork (.fork (leaf 59927477723179) (.fork (leaf 33538124849165) (leaf 90671650296583557193433100))) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596))))))
def RootsLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLRRR {f : Assignment} (m : Model f) : RootsLLRRR f :=
  ⟨⟨⟨⟨(m.upC 19 1 [18, 17, 3] (by decide)), ⟨(m.upC 19 1 [17, 23, 27] (by decide)), (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩⟩, ⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)), ⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)), (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)), ⟨(m.sepC 20 (by decide)), (m.upC 20 0 [21, 22, 28] (by decide))⟩⟩, ⟨(m.upC 20 0 [21, 22, 4] (by decide)), ⟨(m.upC 20 0 [21, 22, 52] (by decide)), (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 20 1 [21, 22, 28] (by decide)), ⟨(m.upC 20 1 [21, 22, 52] (by decide)), (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩⟩, ⟨(m.sepC 21 (by decide)), ⟨(m.upC 21 0 [20, 17, 29] (by decide)), (m.upC 21 0 [20, 29, 5] (by decide))⟩⟩⟩, ⟨⟨(m.upC 21 0 [20, 29, 53] (by decide)), ⟨(m.upC 21 0 [17, 29, 5] (by decide)), (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩⟩, ⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)), ⟨(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)), (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩⟩⟩⟩⟩
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def RootsLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLRR {f : Assignment} (m : Model f) : RootsLLRR f :=
  ⟨linkLLRRL m, linkLLRRR m⟩
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def RootsLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLR {f : Assignment} (m : Model f) : RootsLLR f :=
  ⟨linkLLRL m, linkLLRR m⟩
def trieLL : Replay.Store := .fork trieLLL trieLLR
def RootsLL (f : Nat → Bool) : Prop := Replay.Claims f trieLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLL {f : Assignment} (m : Model f) : RootsLL f :=
  ⟨linkLLL m, linkLLR m⟩
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 90673421238059478307602444) (leaf 6936768500368374268044)) (.fork (leaf 8707709976289488486564) (.fork (leaf 8707709976289488486540) (leaf 8707709974640019669132)))) (.fork (.fork (leaf 8707709976289488437388) (.fork (leaf 1433647) (leaf 91276186993368266130636814))) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))))) (.fork (.fork (.fork (leaf 131403384971431) (.fork (leaf 131404458746023) (leaf 1450033))) (.fork (leaf 26941189365801) (.fork (leaf 35737416622125) (leaf 26941189365777)))) (.fork (.fork (leaf 62125695688749) (.fork (leaf 35737416622121) (leaf 26941189333009))) (.fork (leaf 62125695688745) (.fork (leaf 35737416622097) (leaf 62125695688721))))))
def RootsLRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRLLL {f : Assignment} (m : Model f) : RootsLRLLL f :=
  ⟨⟨⟨⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)), (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩, ⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)), ⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)), (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)), ⟨(m.sepC 22 (by decide)), (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩⟩, ⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)), ⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)), (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 22 1 [20, 18, 54] (by decide)), ⟨(m.upC 22 1 [18, 30, 54] (by decide)), (m.sepC 23 (by decide))⟩⟩, ⟨(m.upC 23 0 [22, 21, 19] (by decide)), ⟨(m.upC 23 0 [22, 21, 31] (by decide)), (m.upC 23 0 [22, 21, 7] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 0 [22, 21, 55] (by decide)), ⟨(m.upC 23 0 [22, 19, 31] (by decide)), (m.upC 23 0 [22, 19, 7] (by decide))⟩⟩, ⟨(m.upC 23 0 [22, 19, 55] (by decide)), ⟨(m.upC 23 0 [22, 31, 7] (by decide)), (m.upC 23 0 [22, 7, 55] (by decide))⟩⟩⟩⟩⟩
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 35737416605737) (.fork (leaf 26941055115281) (leaf 62125695672361))) (.fork (leaf 35737416605713) (.fork (leaf 62126769446957) (leaf 35737416572945)))) (.fork (.fork (leaf 62126769446953) (.fork (leaf 62125695639569) (leaf 62126769446929))) (.fork (leaf 97318524526761) (.fork (leaf 132503030849709) (leaf 106114751783081))))) (.fork (.fork (.fork (leaf 132503030849705) (.fork (leaf 106114751783057) (leaf 132504104607919))) (.fork (leaf 132503030849681) (.fork (leaf 97318390276241) (leaf 132503030833321)))) (.fork (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 132503030833297))) (.fork (leaf 132504104607913) (.fork (leaf 132504104607889) (leaf 7084346957107568115856))))))
def RootsLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRLLR {f : Assignment} (m : Model f) : RootsLRLLR f :=
  ⟨⟨⟨⟨(m.upC 23 0 [21, 19, 31] (by decide)), ⟨(m.upC 23 0 [21, 19, 7] (by decide)), (m.upC 23 0 [21, 19, 55] (by decide))⟩⟩, ⟨(m.upC 23 0 [21, 31, 7] (by decide)), ⟨(m.upC 23 0 [21, 31, 55] (by decide)), (m.upC 23 0 [19, 31, 7] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 0 [19, 31, 55] (by decide)), ⟨(m.upC 23 0 [19, 7, 55] (by decide)), (m.upC 23 0 [31, 7, 55] (by decide))⟩⟩, ⟨(m.upC 23 1 [22, 21, 19] (by decide)), ⟨(m.upC 23 1 [22, 21, 55] (by decide)), (m.upC 23 1 [22, 19, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 23 1 [22, 19, 55] (by decide)), ⟨(m.upC 23 1 [22, 31, 7] (by decide)), (m.upC 23 1 [22, 31, 55] (by decide))⟩⟩, ⟨(m.upC 23 1 [22, 7, 55] (by decide)), ⟨(m.upC 23 1 [21, 19, 7] (by decide)), (m.upC 23 1 [21, 19, 55] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 1 [21, 31, 7] (by decide)), ⟨(m.upC 23 1 [21, 31, 55] (by decide)), (m.upC 23 1 [21, 7, 55] (by decide))⟩⟩, ⟨(m.upC 23 1 [19, 31, 55] (by decide)), ⟨(m.upC 23 1 [31, 7, 55] (by decide)), (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))⟩⟩⟩⟩⟩
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def RootsLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRLL {f : Assignment} (m : Model f) : RootsLRLL f :=
  ⟨linkLRLLL m, linkLRLLR m⟩
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8855301943827497320616) (.fork (leaf 8855301943827497287824) (leaf 50))) (.fork (leaf 178) (.fork (leaf 3959857203) (leaf 3959873587)))) (.fork (.fork (leaf 757653760568577280690654298130) (.fork (leaf 12282405043) (leaf 12550840499))) (.fork (leaf 12550856883) (.fork (leaf 73146875095234585264668818) (leaf 1482805))))) (.fork (.fork (.fork (leaf 31339638579237) (.fork (leaf 33538661834789) (leaf 134702591025331))) (.fork (leaf 134702322573477) (.fork (leaf 9002857885867424645268) (leaf 1499191)))) (.fork (.fork (leaf 31339772796967) (.fork (leaf 65424767508531) (leaf 65424633258023))) (.fork (leaf 135802102669491) (.fork (leaf 135802505322675) (leaf 135801968418983))))))
def RootsLRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRLRL {f : Assignment} (m : Model f) : RootsLRLRL f :=
  ⟨⟨⟨⟨(m.lowC 23 1 [22, 21, 19, 31, 55] (by decide)), ⟨(m.lowC 23 1 [22, 19, 31, 7, 55] (by decide)), (m.pinC 24 0 (by decide))⟩⟩, ⟨(m.pinC 24 1 (by decide)), ⟨(m.upC 24 0 [25, 28] (by decide)), (m.upC 24 0 [26, 28] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 24 0 [25, 26, 28, 16, 8, 56] (by decide)), ⟨(m.upC 24 1 [25, 26] (by decide)), (m.upC 24 1 [25, 28] (by decide))⟩⟩, ⟨(m.upC 24 1 [26, 28] (by decide)), ⟨(m.lowC 24 1 [25, 26, 28, 16, 8, 56] (by decide)), (m.sepC 25 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 25 0 [24, 27, 17] (by decide)), ⟨(m.upC 25 0 [24, 29, 17] (by decide)), (m.upC 25 1 [24, 27, 57] (by decide))⟩⟩, ⟨(m.upC 25 1 [24, 17, 57] (by decide)), ⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)), (m.sepC 26 (by decide))⟩⟩⟩, ⟨⟨(m.upC 26 0 [27, 24, 18] (by decide)), ⟨(m.upC 26 0 [27, 24, 58] (by decide)), (m.upC 26 0 [24, 18, 58] (by decide))⟩⟩, ⟨(m.upC 26 1 [27, 24, 58] (by decide)), ⟨(m.upC 26 1 [24, 30, 58] (by decide)), (m.upC 26 1 [24, 18, 58] (by decide))⟩⟩⟩⟩⟩
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9076653869361651826838) (.fork (leaf 1515577) (leaf 35737953558569))) (.fork (leaf 35737953542185) (.fork (leaf 94300641405253634983526424) (leaf 106115288719529)))) (.fork (.fork (leaf 106115288719513) (.fork (leaf 136901614297257) (leaf 136901614297241))) (.fork (leaf 106115288703145) (.fork (leaf 106115288703129) (leaf 136902151184565))))) (.fork (.fork (.fork (leaf 136901614280873) (.fork (leaf 136901614280857) (leaf 136902151184553))) (.fork (leaf 136902151184537) (.fork (leaf 136901614182553) (leaf 1531963)))) (.fork (.fork (leaf 34638710399027) (.fork (leaf 33539064487979) (leaf 67624059232307))) (.fork (leaf 67623924949035) (.fork (leaf 105015911276715) (leaf 105015911276699))))))
def RootsLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRLRR {f : Assignment} (m : Model f) : RootsLRLRR f :=
  ⟨⟨⟨⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)), ⟨(m.sepC 27 (by decide)), (m.upC 27 0 [26, 31, 19] (by decide))⟩⟩, ⟨(m.upC 27 0 [25, 31, 19] (by decide)), ⟨(m.lowC 27 0 [26, 25, 19, 11, 59] (by decide)), (m.upC 27 1 [26, 31, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 1 [26, 31, 11] (by decide)), ⟨(m.upC 27 1 [26, 19, 59] (by decide)), (m.upC 27 1 [26, 11, 59] (by decide))⟩⟩, ⟨(m.upC 27 1 [25, 31, 19] (by decide)), ⟨(m.upC 27 1 [25, 31, 11] (by decide)), (m.upC 27 1 [25, 31, 59] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 27 1 [25, 19, 59] (by decide)), ⟨(m.upC 27 1 [25, 11, 59] (by decide)), (m.upC 27 1 [31, 19, 59] (by decide))⟩⟩, ⟨(m.upC 27 1 [31, 11, 59] (by decide)), ⟨(m.upC 27 1 [19, 11, 59] (by decide)), (m.sepC 28 (by decide))⟩⟩⟩, ⟨⟨(m.upC 28 0 [29, 30, 24] (by decide)), ⟨(m.upC 28 0 [29, 24, 20] (by decide)), (m.upC 28 0 [29, 24, 60] (by decide))⟩⟩, ⟨(m.upC 28 0 [24, 20, 60] (by decide)), ⟨(m.upC 28 1 [30, 24, 20] (by decide)), (m.upC 28 1 [30, 24, 12] (by decide))⟩⟩⟩⟩⟩
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def RootsLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRLR {f : Assignment} (m : Model f) : RootsLRLR f :=
  ⟨linkLRLRL m, linkLRLRR m⟩
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def RootsLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRL {f : Assignment} (m : Model f) : RootsLRL f :=
  ⟨linkLRLL m, linkLRLR m⟩
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 138001528610995) (leaf 138001260109995)) (.fork (leaf 35738222026797) (.fork (leaf 35738221977645) (leaf 95509714816837451367415836)))) (.fork (.fork (leaf 1564735) (.fork (leaf 69823350956091) (leaf 35738356211759))) (.fork (leaf 69823350956087) (.fork (leaf 69823350956079) (leaf 106115691405487))))) (.fork (.fork (.fork (leaf 106115691405471) (.fork (leaf 140200686117051) (leaf 106115691372719))) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167)))) (.fork (.fork (leaf 105015911243935) (.fork (leaf 140200551866543) (leaf 140200551866527))) (.fork (leaf 105015642808479) (.fork (leaf 140200551833775) (leaf 140200551833759))))))
def RootsLRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRRLL {f : Assignment} (m : Model f) : RootsLRRLL f :=
  ⟨⟨⟨⟨(m.upC 28 1 [30, 24, 60] (by decide)), (m.upC 28 1 [24, 20, 60] (by decide))⟩, ⟨(m.upC 29 0 [28, 31, 21] (by decide)), ⟨(m.upC 29 0 [31, 25, 21] (by decide)), (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 30 (by decide)), ⟨(m.upC 30 0 [31, 28, 62] (by decide)), (m.upC 30 0 [31, 26, 22] (by decide))⟩⟩, ⟨(m.upC 30 0 [31, 26, 62] (by decide)), ⟨(m.upC 30 0 [31, 22, 62] (by decide)), (m.upC 30 1 [31, 28, 22] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 30 1 [31, 28, 14] (by decide)), ⟨(m.upC 30 1 [31, 28, 62] (by decide)), (m.upC 30 1 [31, 26, 22] (by decide))⟩⟩, ⟨(m.upC 30 1 [31, 26, 14] (by decide)), ⟨(m.upC 30 1 [31, 26, 62] (by decide)), (m.upC 30 1 [31, 22, 14] (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 1 [28, 22, 14] (by decide)), ⟨(m.upC 30 1 [28, 22, 62] (by decide)), (m.upC 30 1 [28, 14, 62] (by decide))⟩⟩, ⟨(m.upC 30 1 [26, 22, 14] (by decide)), ⟨(m.upC 30 1 [26, 22, 62] (by decide)), (m.upC 30 1 [26, 14, 62] (by decide))⟩⟩⟩⟩⟩
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140200551768223) (.fork (leaf 9371810785588751548590) (leaf 1581121))) (.fork (leaf 35738356260921) (.fork (leaf 35738222010401) (leaf 96718788228421268288241712)))) (.fork (.fork (leaf 96718788228421268288176160) (.fork (leaf 96718788228421268019740704) (leaf 96718788228420168508112928))) (.fork (leaf 9445602264933595545776) (.fork (leaf 9445602264933595545760) (leaf 9445602264933595480224))))) (.fork (.fork (.fork (leaf 9445602263833815416992) (.fork (leaf 46734412161093) (leaf 55530505183301))) (.fork (leaf 42336097181701) (.fork (leaf 117111747322053) (leaf 125907840344261)))) (.fork (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111747289221))) (.fork (leaf 8412670170696942895236) (.fork (leaf 8412670172895966150788) (leaf 1630279))))))
def RootsLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRRLR {f : Assignment} (m : Model f) : RootsLRRLR f :=
  ⟨⟨⟨⟨(m.upC 30 1 [22, 14, 62] (by decide)), ⟨(m.lowC 30 1 [31, 28, 26, 22, 62] (by decide)), (m.sepC 31 (by decide))⟩⟩, ⟨(m.upC 31 0 [30, 29, 27] (by decide)), ⟨(m.upC 31 0 [29, 27, 15] (by decide)), (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)), ⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)), (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩⟩, ⟨(m.lowC 31 1 [30, 29, 27, 23, 63] (by decide)), ⟨(m.lowC 31 1 [30, 29, 27, 15, 63] (by decide)), (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 31 1 [29, 27, 23, 15, 63] (by decide)), ⟨(m.upC 33 0 [35, 37, 41] (by decide)), (m.upC 33 0 [35, 37, 49] (by decide))⟩⟩, ⟨(m.upC 33 0 [35, 37, 1] (by decide)), ⟨(m.upC 33 1 [35, 37, 41] (by decide)), (m.upC 33 1 [35, 37, 49] (by decide))⟩⟩⟩, ⟨⟨(m.upC 33 1 [35, 37, 1] (by decide)), ⟨(m.upC 33 1 [35, 41, 49] (by decide)), (m.upC 33 1 [37, 41, 1] (by decide))⟩⟩, ⟨(m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)), ⟨(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)), (m.sepC 34 (by decide))⟩⟩⟩⟩⟩
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def RootsLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRRL {f : Assignment} (m : Model f) : RootsLRRL f :=
  ⟨linkLRRLL m, linkLRRLR m⟩
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863))) (.fork (leaf 98531217821735768159698950) (.fork (leaf 118211393167559) (leaf 127007486189767)))) (.fork (.fork (leaf 113812943986823) (.fork (leaf 118210990497927) (leaf 127007083520135))) (.fork (leaf 8486466157489704943750) (.fork (leaf 1646665) (leaf 40136939708425))))) (.fork (.fork (.fork (leaf 48933166964745) (.fork (leaf 57729259986953) (leaf 99135754527527676485877828))) (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527527676485877768) (leaf 114912455598217)))) (.fork (.fork (leaf 119310502109321) (.fork (leaf 119311039013001) (leaf 8560262142083443769540))) (.fork (leaf 7969930299079227113608) (.fork (leaf 8560226109437932765320) (leaf 8560262138234951729288))))))
def RootsLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRRRL {f : Assignment} (m : Model f) : RootsLRRRL f :=
  ⟨⟨⟨⟨(m.upC 34 0 [35, 38, 42] (by decide)), ⟨(m.upC 34 0 [35, 38, 50] (by decide)), (m.upC 34 0 [35, 38, 2] (by decide))⟩⟩, ⟨(m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)), ⟨(m.upC 34 1 [35, 38, 42] (by decide)), (m.upC 34 1 [35, 38, 50] (by decide))⟩⟩⟩, ⟨⟨(m.upC 34 1 [35, 38, 2] (by decide)), ⟨(m.upC 34 1 [35, 42, 2] (by decide)), (m.upC 34 1 [35, 50, 2] (by decide))⟩⟩, ⟨(m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)), ⟨(m.sepC 35 (by decide)), (m.upC 35 0 [34, 33, 3] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 35 0 [34, 43, 3] (by decide)), ⟨(m.upC 35 0 [34, 51, 3] (by decide)), (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))⟩⟩, ⟨(m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)), ⟨(m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)), (m.upC 35 1 [33, 39, 3] (by decide))⟩⟩⟩, ⟨⟨(m.upC 35 1 [33, 43, 3] (by decide)), ⟨(m.upC 35 1 [39, 43, 3] (by decide)), (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))⟩⟩, ⟨(m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)), ⟨(m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)), (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))⟩⟩⟩⟩⟩
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8560262142083443769480) (.fork (leaf 8560262142083443753096) (leaf 1663051))) (.fork (leaf 50033081294923) (.fork (leaf 58829174317131) (leaf 43435877294091)))) (.fork (.fork (leaf 129206509478091) (.fork (leaf 113813212455051) (leaf 1679437))) (.fork (leaf 51132458688581) (.fork (leaf 59929625469003) (leaf 51132458688525))))) (.fork (.fork (.fork (leaf 51132458639373) (.fork (leaf 59929625468941) (leaf 100344827885064449117683724))) (.fork (leaf 121510062301325) (.fork (leaf 121509793800333) (leaf 8707854109071898132676)))) (.fork (.fork (leaf 8707854109071898132620) (.fork (leaf 8707854107422429315212) (leaf 8707854109071898083468))) (.fork (leaf 1695823) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726))))))
def RootsLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRRRR {f : Assignment} (m : Model f) : RootsLRRRR f :=
  ⟨⟨⟨⟨(m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)), ⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)), (m.sepC 36 (by decide))⟩⟩, ⟨(m.upC 36 0 [37, 38, 44] (by decide)), ⟨(m.upC 36 0 [37, 38, 52] (by decide)), (m.upC 36 0 [37, 38, 4] (by decide))⟩⟩⟩, ⟨⟨(m.upC 36 1 [37, 38, 52] (by decide)), ⟨(m.upC 36 1 [37, 38, 4] (by decide)), (m.sepC 37 (by decide))⟩⟩, ⟨(m.upC 37 0 [36, 33, 45] (by decide)), ⟨(m.upC 37 0 [36, 45, 53] (by decide)), (m.upC 37 0 [36, 45, 5] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 37 0 [33, 45, 5] (by decide)), ⟨(m.upC 37 0 [45, 53, 5] (by decide)), (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))⟩⟩, ⟨(m.upC 37 1 [39, 45, 5] (by decide)), ⟨(m.upC 37 1 [33, 45, 5] (by decide)), (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)), ⟨(m.lowC 37 1 [36, 33, 45, 53, 5] (by decide)), (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩⟩, ⟨(m.sepC 38 (by decide)), ⟨(m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)), (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))⟩⟩⟩⟩⟩
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def RootsLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRRR {f : Assignment} (m : Model f) : RootsLRRR f :=
  ⟨linkLRRRL m, linkLRRRR m⟩
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def RootsLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRR {f : Assignment} (m : Model f) : RootsLRR f :=
  ⟨linkLRRL m, linkLRRR m⟩
def trieLR : Replay.Store := .fork trieLRL trieLRR
def RootsLR (f : Nat → Bool) : Prop := Replay.Claims f trieLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLR {f : Assignment} (m : Model f) : RootsLR f :=
  ⟨linkLRL m, linkLRR m⟩
def trieL : Replay.Store := .fork trieLL trieLR
def RootsL (f : Nat → Bool) : Prop := Replay.Claims f trieL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkL {f : Assignment} (m : Model f) : RootsL f :=
  ⟨linkLL m, linkLR m⟩
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)) (.fork (leaf 100949364644900102929432590) (.fork (leaf 131405532717255) (leaf 131406606491851)))) (.fork (.fork (leaf 8191291231262545068174) (.fork (leaf 8781650092016033906830) (leaf 1712209))) (.fork (leaf 44535523156041) (.fork (leaf 53331750412365) (leaf 44535523155985))))) (.fork (.fork (.fork (leaf 62127843434569) (.fork (leaf 62128917192783) (leaf 53331750412305))) (.fork (leaf 62127843434513) (.fork (leaf 53331750395977) (leaf 62127843418185)))) (.fork (.fork (leaf 44535388905489) (.fork (leaf 62128917192781) (leaf 53331750395921))) (.fork (leaf 62127843418129) (.fork (leaf 62128917192777) (leaf 53331750363153))))))
def RootsRLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLLLL {f : Assignment} (m : Model f) : RootsRLLLL f :=
  ⟨⟨⟨⟨(m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)), (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))⟩, ⟨(m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)), ⟨(m.upC 38 1 [36, 34, 54] (by decide)), (m.upC 38 1 [36, 46, 54] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)), ⟨(m.lowC 38 1 [36, 34, 46, 54, 6] (by decide)), (m.sepC 39 (by decide))⟩⟩, ⟨(m.upC 39 0 [38, 37, 35] (by decide)), ⟨(m.upC 39 0 [38, 37, 47] (by decide)), (m.upC 39 0 [38, 37, 7] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 39 0 [38, 35, 55] (by decide)), ⟨(m.upC 39 0 [38, 47, 55] (by decide)), (m.upC 39 0 [38, 47, 7] (by decide))⟩⟩, ⟨(m.upC 39 0 [38, 55, 7] (by decide)), ⟨(m.upC 39 0 [37, 35, 47] (by decide)), (m.upC 39 0 [37, 35, 55] (by decide))⟩⟩⟩, ⟨⟨(m.upC 39 0 [37, 35, 7] (by decide)), ⟨(m.upC 39 0 [37, 47, 55] (by decide)), (m.upC 39 0 [37, 47, 7] (by decide))⟩⟩, ⟨(m.upC 39 0 [37, 55, 7] (by decide)), ⟨(m.upC 39 0 [35, 47, 55] (by decide)), (m.upC 39 0 [35, 47, 7] (by decide))⟩⟩⟩⟩⟩
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 62127843385361) (.fork (leaf 62128917192721) (leaf 114912858317001))) (.fork (leaf 132505178595533) (.fork (leaf 114912858316945) (leaf 132505178595529)))) (.fork (.fork (leaf 123709085556937) (.fork (leaf 132505178579145) (leaf 114912724066449))) (.fork (leaf 132506252353741) (.fork (leaf 132505178579089) (leaf 132506252353737))))) (.fork (.fork (.fork (leaf 132505178546321) (.fork (leaf 132506252353681) (leaf 8855446076609906966728))) (.fork (leaf 8265082710607389065360) (.fork (leaf 82) (leaf 210)))) (.fork (.fork (leaf 5839167571) (.fork (leaf 6107619411) (leaf 836881924263577371784019197970))) (.fork (leaf 14430150867) (.fork (leaf 73148055830988085085618322) (leaf 51133264076883))))))
def RootsRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLLLR {f : Assignment} (m : Model f) : RootsRLLLR f :=
  ⟨⟨⟨⟨(m.upC 39 0 [35, 55, 7] (by decide)), ⟨(m.upC 39 0 [47, 55, 7] (by decide)), (m.upC 39 1 [38, 37, 35] (by decide))⟩⟩, ⟨(m.upC 39 1 [38, 37, 55] (by decide)), ⟨(m.upC 39 1 [38, 37, 7] (by decide)), (m.upC 39 1 [38, 35, 55] (by decide))⟩⟩⟩, ⟨⟨(m.upC 39 1 [37, 35, 47] (by decide)), ⟨(m.upC 39 1 [37, 35, 55] (by decide)), (m.upC 39 1 [37, 35, 7] (by decide))⟩⟩, ⟨(m.upC 39 1 [37, 47, 55] (by decide)), ⟨(m.upC 39 1 [37, 55, 7] (by decide)), (m.upC 39 1 [35, 47, 55] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 39 1 [35, 55, 7] (by decide)), ⟨(m.upC 39 1 [47, 55, 7] (by decide)), (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))⟩⟩, ⟨(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)), ⟨(m.pinC 40 0 (by decide)), (m.pinC 40 1 (by decide))⟩⟩⟩, ⟨⟨(m.upC 40 0 [41, 42] (by decide)), ⟨(m.upC 40 0 [42, 44] (by decide)), (m.lowC 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩, ⟨(m.upC 40 1 [41, 42] (by decide)), ⟨(m.lowC 40 1 [41, 42, 44, 32, 56, 8] (by decide)), (m.upC 41 0 [40, 43, 45] (by decide))⟩⟩⟩⟩⟩
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def RootsRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLLL {f : Assignment} (m : Model f) : RootsRLLL f :=
  ⟨linkRLLLL m, linkRLLLR m⟩
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 121510599237843) (.fork (leaf 134704738771155) (leaf 119311307530389))) (.fork (leaf 134705007206611) (.fork (leaf 134704470319253) (leaf 9003002018649834291348)))) (.fork (.fork (leaf 1761367) (.fork (leaf 48934106587207) (leaf 65426915254355))) (.fork (leaf 65426781003847) (.fork (leaf 122610110882003) (leaf 135804250415315))))) (.fork (.fork (.fork (leaf 119311441748119) (.fork (leaf 122609976631495) (leaf 135804653068499))) (.fork (leaf 122609976631447) (.fork (leaf 135804116164807) (leaf 135804116164759)))) (.fork (.fork (leaf 9076798002144061472918) (.fork (leaf 1777753) (leaf 53332287348809))) (.fork (leaf 53332287332425) (.fork (leaf 103972048106303450790821912) (leaf 123709622509769))))))
def RootsRLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLLRL {f : Assignment} (m : Model f) : RootsRLLRL f :=
  ⟨⟨⟨⟨(m.upC 41 1 [40, 43, 45] (by decide)), ⟨(m.upC 41 1 [40, 43, 57] (by decide)), (m.upC 41 1 [40, 43, 9] (by decide))⟩⟩, ⟨(m.upC 41 1 [40, 45, 57] (by decide)), ⟨(m.upC 41 1 [40, 57, 9] (by decide)), (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 42 (by decide)), ⟨(m.upC 42 0 [43, 40, 34] (by decide)), (m.upC 42 0 [43, 40, 58] (by decide))⟩⟩, ⟨(m.upC 42 0 [40, 34, 58] (by decide)), ⟨(m.upC 42 1 [43, 40, 46] (by decide)), (m.upC 42 1 [43, 40, 58] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 42 1 [43, 40, 10] (by decide)), ⟨(m.upC 42 1 [40, 46, 34] (by decide)), (m.upC 42 1 [40, 46, 58] (by decide))⟩⟩, ⟨(m.upC 42 1 [40, 46, 10] (by decide)), ⟨(m.upC 42 1 [40, 34, 58] (by decide)), (m.upC 42 1 [40, 58, 10] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)), ⟨(m.sepC 43 (by decide)), (m.upC 43 0 [42, 47, 35] (by decide))⟩⟩, ⟨(m.upC 43 0 [41, 47, 35] (by decide)), ⟨(m.lowC 43 0 [42, 41, 35, 59, 11] (by decide)), (m.upC 43 1 [42, 47, 35] (by decide))⟩⟩⟩⟩⟩
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136904298930391) (.fork (leaf 123709622509721) (leaf 136903762043081))) (.fork (leaf 119311441666201) (.fork (leaf 136903762043033) (leaf 123709622493385)))) (.fork (.fork (leaf 136904298930389) (.fork (leaf 123709622493337) (leaf 136903762026697))) (.fork (leaf 119311307448473) (.fork (leaf 136903762026649) (leaf 136904298930377))))) (.fork (.fork (.fork (leaf 136904298930329) (.fork (leaf 136903761928345) (leaf 51133398278219))) (.fork (leaf 67626206978131) (.fork (leaf 1810525) (leaf 53332555817037)))) (.fork (.fork (leaf 53332555767885) (.fork (leaf 105181121517887267174711324) (leaf 123709890928845))) (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218701))))))
def RootsRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLLRR {f : Assignment} (m : Model f) : RootsRLLRR f :=
  ⟨⟨⟨⟨(m.upC 43 1 [42, 47, 59] (by decide)), ⟨(m.upC 43 1 [42, 47, 11] (by decide)), (m.upC 43 1 [42, 35, 59] (by decide))⟩⟩, ⟨(m.upC 43 1 [42, 35, 11] (by decide)), ⟨(m.upC 43 1 [42, 59, 11] (by decide)), (m.upC 43 1 [41, 47, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 1 [41, 47, 59] (by decide)), ⟨(m.upC 43 1 [41, 47, 11] (by decide)), (m.upC 43 1 [41, 35, 59] (by decide))⟩⟩, ⟨(m.upC 43 1 [41, 35, 11] (by decide)), ⟨(m.upC 43 1 [41, 59, 11] (by decide)), (m.upC 43 1 [47, 35, 59] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 43 1 [47, 59, 11] (by decide)), ⟨(m.upC 43 1 [35, 59, 11] (by decide)), (m.upC 44 0 [45, 40, 36] (by decide))⟩⟩, ⟨(m.upC 44 0 [45, 40, 60] (by decide)), ⟨(m.sepC 45 (by decide)), (m.upC 45 0 [44, 47, 37] (by decide))⟩⟩⟩, ⟨⟨(m.upC 45 0 [47, 41, 37] (by decide)), ⟨(m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)), (m.upC 45 1 [47, 41, 37] (by decide))⟩⟩, ⟨(m.upC 45 1 [47, 41, 61] (by decide)), ⟨(m.upC 45 1 [47, 41, 13] (by decide)), (m.upC 45 1 [47, 37, 61] (by decide))⟩⟩⟩⟩⟩
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def RootsRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLLR {f : Assignment} (m : Model f) : RootsRLLR f :=
  ⟨linkRLLRL m, linkRLLRR m⟩
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def RootsRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLL {f : Assignment} (m : Model f) : RootsRLL f :=
  ⟨linkRLLL m, linkRLLR m⟩
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123709890863261) (leaf 139103322218653)) (.fork (leaf 139103053717709) (.fork (leaf 121510330736797) (leaf 139103053717661)))) (.fork (.fork (leaf 139103053652125) (.fork (leaf 1826911) (leaf 53332690034767))) (.fork (leaf 53332690001999) (.fork (leaf 69825498701911) (leaf 69825498701903))))) (.fork (.fork (.fork (leaf 123710025162959) (.fork (leaf 140202833862871) (leaf 123710025162911))) (.fork (leaf 123710025097375) (.fork (leaf 140202699579599) (leaf 122609976598687)))) (.fork (.fork (leaf 140202699579551) (.fork (leaf 140202699514015) (leaf 9371954918371161194702))) (.fork (leaf 1843297) (.fork (leaf 106390194929471083827036192) (leaf 9445746397716005191840))))))
def RootsRLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLRLL {f : Assignment} (m : Model f) : RootsRLRLL f :=
  ⟨⟨⟨⟨(m.upC 45 1 [47, 37, 13] (by decide)), (m.upC 45 1 [47, 61, 13] (by decide))⟩, ⟨(m.upC 45 1 [41, 37, 61] (by decide)), ⟨(m.upC 45 1 [41, 37, 13] (by decide)), (m.upC 45 1 [41, 61, 13] (by decide))⟩⟩⟩, ⟨⟨(m.upC 45 1 [37, 61, 13] (by decide)), ⟨(m.sepC 46 (by decide)), (m.upC 46 0 [47, 44, 38] (by decide))⟩⟩, ⟨(m.upC 46 0 [47, 42, 38] (by decide)), ⟨(m.upC 46 0 [47, 42, 62] (by decide)), (m.upC 46 0 [47, 38, 62] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 46 1 [47, 42, 38] (by decide)), ⟨(m.upC 46 1 [47, 42, 62] (by decide)), (m.upC 46 1 [47, 42, 14] (by decide))⟩⟩, ⟨(m.upC 46 1 [47, 38, 14] (by decide)), ⟨(m.upC 46 1 [42, 38, 62] (by decide)), (m.upC 46 1 [42, 38, 14] (by decide))⟩⟩⟩, ⟨⟨(m.upC 46 1 [42, 62, 14] (by decide)), ⟨(m.upC 46 1 [38, 62, 14] (by decide)), (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩⟩, ⟨(m.sepC 47 (by decide)), ⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)), (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩⟩⟩⟩⟩
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9445746397716005126304) (.fork (leaf 9445746397715736690848) (leaf 9445746396616225063072))) (.fork (leaf 98) (.fork (leaf 226) (leaf 876496006111077417330701516834)))) (.fork (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 73148646198864834995962018))) (.fork (leaf 64328745918563) (.fork (leaf 64328209031205) (leaf 107598678076773038304034852))))) (.fork (.fork (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 125909316706469))) (.fork (leaf 9003074085041038983332) (.fork (leaf 65428391780451) (leaf 65427854876743)))) (.fork (.fork (leaf 65427854876711) (.fork (leaf 135805726941411) (leaf 131407143526599))) (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 9076870068535266164902))))))
def RootsRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLRLR {f : Assignment} (m : Model f) : RootsRLRLR f :=
  ⟨⟨⟨⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)), ⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)), (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩⟩, ⟨(m.pinC 48 0 (by decide)), ⟨(m.pinC 48 1 (by decide)), (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 1 [49, 50] (by decide)), ⟨(m.upC 48 1 [49, 52] (by decide)), (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩, ⟨(m.upC 49 0 [48, 53, 57] (by decide)), ⟨(m.upC 49 0 [48, 57, 17] (by decide)), (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 49 1 [48, 57, 33] (by decide)), ⟨(m.upC 49 1 [48, 57, 17] (by decide)), (m.upC 49 1 [48, 33, 17] (by decide))⟩⟩, ⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)), ⟨(m.upC 50 0 [48, 54, 58] (by decide)), (m.upC 50 0 [48, 58, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 0 [48, 58, 18] (by decide)), ⟨(m.upC 50 1 [48, 54, 58] (by decide)), (m.upC 50 1 [48, 54, 34] (by decide))⟩⟩, ⟨(m.upC 50 1 [48, 54, 18] (by decide)), ⟨(m.upC 50 1 [48, 58, 34] (by decide)), (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))⟩⟩⟩⟩⟩
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def RootsRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLRL {f : Assignment} (m : Model f) : RootsRLRL f :=
  ⟨linkRLRLL m, linkRLRLR m⟩
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 62129454243913) (.fork (leaf 62129454243881) (leaf 57731273269289))) (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 57731139051561)))) (.fork (.fork (leaf 62129453998121) (.fork (leaf 61030076801067) (leaf 67627146567755))) (.fork (leaf 109412288176133265261412394) (.fork (leaf 138004750229731) (leaf 131407411962059))))) (.fork (.fork (.fork (leaf 138004481728715) (.fork (leaf 138004481728683) (leaf 62129722712141))) (.fork (leaf 62129722712109) (.fork (leaf 59930564993069) (leaf 62129722662989)))) (.fork (.fork (leaf 62129722662957) (.fork (leaf 62129722466349) (leaf 59930162339885))) (.fork (leaf 1957999) (.fork (leaf 69826572574827) (leaf 62129856929871))))))
def RootsRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLRRL {f : Assignment} (m : Model f) : RootsRLRRL f :=
  ⟨⟨⟨⟨(m.upC 51 0 [50, 55, 35] (by decide)), ⟨(m.upC 51 0 [50, 55, 19] (by decide)), (m.upC 51 0 [50, 35, 19] (by decide))⟩⟩, ⟨(m.upC 51 0 [49, 55, 35] (by decide)), ⟨(m.upC 51 0 [49, 55, 19] (by decide)), (m.upC 51 0 [49, 35, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 0 [55, 35, 19] (by decide)), ⟨(m.upC 52 0 [54, 48, 20] (by decide)), (m.upC 52 0 [48, 60, 36] (by decide))⟩⟩, ⟨(m.lowC 52 0 [53, 54, 60, 36, 20] (by decide)), ⟨(m.upC 52 1 [54, 48, 60] (by decide)), (m.upC 52 1 [54, 48, 36] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 52 1 [48, 60, 36] (by decide)), ⟨(m.upC 52 1 [48, 60, 20] (by decide)), (m.upC 53 0 [52, 55, 37] (by decide))⟩⟩, ⟨(m.upC 53 0 [52, 55, 21] (by decide)), ⟨(m.upC 53 0 [52, 37, 21] (by decide)), (m.upC 53 0 [55, 49, 37] (by decide))⟩⟩⟩, ⟨⟨(m.upC 53 0 [55, 49, 21] (by decide)), ⟨(m.upC 53 0 [55, 37, 21] (by decide)), (m.upC 53 0 [49, 37, 21] (by decide))⟩⟩, ⟨(m.sepC 54 (by decide)), ⟨(m.upC 54 0 [55, 52, 62] (by decide)), (m.upC 54 0 [55, 52, 38] (by decide))⟩⟩⟩⟩⟩
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 62129856929839) (.fork (leaf 69826572574823) (leaf 62129856897103))) (.fork (leaf 62129856897071) (.fork (leaf 69826572574799) (leaf 69826572574767)))) (.fork (.fork (leaf 62129856700463) (.fork (leaf 69826438324271) (leaf 61030076637231))) (.fork (leaf 69826438291503) (.fork (leaf 69826438094895) (leaf 140203907735787))))) (.fork (.fork (.fork (leaf 132507192090831) (.fork (leaf 132507192090799) (leaf 140203907735783))) (.fork (leaf 132507192058063) (.fork (leaf 132507192058031) (leaf 140203907735759)))) (.fork (.fork (leaf 140203907735727) (.fork (leaf 132507191861423) (leaf 140203773485263))) (.fork (leaf 140203773485231) (.fork (leaf 140203773452495) (leaf 140203773452463))))))
def RootsRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLRRR {f : Assignment} (m : Model f) : RootsRLRRR f :=
  ⟨⟨⟨⟨(m.upC 54 0 [55, 52, 22] (by decide)), ⟨(m.upC 54 0 [55, 50, 62] (by decide)), (m.upC 54 0 [55, 50, 38] (by decide))⟩⟩, ⟨(m.upC 54 0 [55, 50, 22] (by decide)), ⟨(m.upC 54 0 [55, 62, 38] (by decide)), (m.upC 54 0 [55, 62, 22] (by decide))⟩⟩⟩, ⟨⟨(m.upC 54 0 [55, 38, 22] (by decide)), ⟨(m.upC 54 0 [52, 62, 22] (by decide)), (m.upC 54 0 [52, 38, 22] (by decide))⟩⟩, ⟨(m.upC 54 0 [50, 62, 22] (by decide)), ⟨(m.upC 54 0 [62, 38, 22] (by decide)), (m.upC 54 1 [55, 52, 62] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 54 1 [55, 52, 38] (by decide)), ⟨(m.upC 54 1 [55, 52, 22] (by decide)), (m.upC 54 1 [55, 50, 62] (by decide))⟩⟩, ⟨(m.upC 54 1 [55, 50, 38] (by decide)), ⟨(m.upC 54 1 [55, 50, 22] (by decide)), (m.upC 54 1 [55, 62, 38] (by decide))⟩⟩⟩, ⟨⟨(m.upC 54 1 [55, 62, 22] (by decide)), ⟨(m.upC 54 1 [55, 38, 22] (by decide)), (m.upC 54 1 [52, 62, 38] (by decide))⟩⟩, ⟨(m.upC 54 1 [52, 62, 22] (by decide)), ⟨(m.upC 54 1 [50, 62, 38] (by decide)), (m.upC 54 1 [50, 62, 22] (by decide))⟩⟩⟩⟩⟩
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def RootsRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLRR {f : Assignment} (m : Model f) : RootsRLRR f :=
  ⟨linkRLRRL m, linkRLRRR m⟩
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def RootsRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLR {f : Assignment} (m : Model f) : RootsRLR f :=
  ⟨linkRLRL m, linkRLRR m⟩
def trieRL : Replay.Store := .fork trieRLL trieRLR
def RootsRL (f : Nat → Bool) : Prop := Replay.Claims f trieRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRL {f : Assignment} (m : Model f) : RootsRL f :=
  ⟨linkRLL m, linkRLR m⟩
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140203773255855) (leaf 9372022478413690945710)) (.fork (leaf 1974385) (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336)))) (.fork (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 9445818464107210014928))) (.fork (leaf 9445818464107210014896) (.fork (leaf 9445818463007429755056) (leaf 2007157))))) (.fork (.fork (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021))) (.fork (leaf 136905641074869) (.fork (leaf 2023543) (leaf 69826975162455)))) (.fork (.fork (leaf 69826975162423) (.fork (leaf 69826975031351) (leaf 113038991888536552793096246))) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183))))))
def RootsRRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRLLL {f : Assignment} (m : Model f) : RootsRRLLL f :=
  ⟨⟨⟨⟨(m.upC 54 1 [62, 38, 22] (by decide)), (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩, ⟨(m.sepC 55 (by decide)), ⟨(m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)), (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)), ⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)), (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))⟩⟩, ⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)), ⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)), (m.sepC 57 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 57 1 [59, 61, 49] (by decide)), ⟨(m.upC 57 1 [59, 61, 41] (by decide)), (m.upC 57 1 [59, 61, 25] (by decide))⟩⟩, ⟨(m.upC 57 1 [59, 41, 25] (by decide)), ⟨(m.sepC 58 (by decide)), (m.upC 58 0 [62, 50, 42] (by decide))⟩⟩⟩, ⟨⟨(m.upC 58 0 [62, 50, 26] (by decide)), ⟨(m.upC 58 0 [62, 42, 26] (by decide)), (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))⟩⟩, ⟨(m.upC 58 1 [59, 62, 50] (by decide)), ⟨(m.upC 58 1 [59, 62, 42] (by decide)), (m.upC 58 1 [59, 62, 26] (by decide))⟩⟩⟩⟩⟩
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983))) (.fork (leaf 9372058511608756486326) (.fork (leaf 136905775554745) (leaf 9445854497302812360920)))) (.fork (.fork (leaf 9445854497302812360888) (.fork (leaf 9445854497302812229816) (leaf 9445854497302006923448))) (.fork (leaf 9445854496202495295672) (.fork (leaf 2056315) (leaf 69827243499579))))) (.fork (.fork (.fork (leaf 114248065300118170422165562) (.fork (leaf 140204713140459) (leaf 140204713140411))) (.fork (leaf 139105067163835) (.fork (leaf 9372076526007534436538) (leaf 139105067245789)))) (.fork (.fork (leaf 9445872513900345131228) (.fork (leaf 9445872513900345131196) (leaf 9445872513900345000124))) (.fork (leaf 9445872513899808129212) (.fork (leaf 9445872510601273245884) (leaf 2089087))))))
def RootsRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRLLR {f : Assignment} (m : Model f) : RootsRRLLR f :=
  ⟨⟨⟨⟨(m.upC 58 1 [59, 50, 42] (by decide)), ⟨(m.upC 58 1 [59, 50, 26] (by decide)), (m.upC 58 1 [59, 42, 26] (by decide))⟩⟩, ⟨(m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)), ⟨(m.upC 59 1 [58, 57, 27] (by decide)), (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)), ⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)), (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩⟩, ⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)), ⟨(m.sepC 60 (by decide)), (m.upC 60 0 [62, 44, 28] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 60 0 [61, 56, 52, 44, 28] (by decide)), ⟨(m.upC 60 1 [61, 62, 52] (by decide)), (m.upC 60 1 [61, 62, 28] (by decide))⟩⟩, ⟨(m.upC 60 1 [61, 52, 28] (by decide)), ⟨(m.lowC 60 1 [62, 56, 52, 44, 28] (by decide)), (m.upC 61 1 [60, 57, 45] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)), ⟨(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide)), (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))⟩⟩, ⟨(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide)), ⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)), (m.sepC 62 (by decide))⟩⟩⟩⟩⟩
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def RootsRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRLL {f : Assignment} (m : Model f) : RootsRRLL f :=
  ⟨linkRRLLL m, linkRRLLR m⟩
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 115457138711704186634747998) (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894))) (.fork (leaf 115457138711704186097745982) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)))) (.fork (.fork (leaf 9445881521099734106334) (.fork (leaf 9445881521099734106302) (leaf 9445881521099733975230))) (.fork (leaf 9445881521099197104318) (.fork (leaf 9445881518900173848766) (leaf 70927023743073))))) (.fork (.fork (.fork (leaf 70927023743041) (.fork (leaf 70927023611969) (leaf 70926084087873))) (.fork (leaf 3227907) (.fork (leaf 3260675) (leaf 3285391)))) (.fork (.fork (leaf 3293443) (.fork (leaf 3318163) (leaf 3326211))) (.fork (leaf 3350935) (.fork (leaf 3375365) (leaf 3424517))))))
def RootsRRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRLRL {f : Assignment} (m : Model f) : RootsRRLRL f :=
  ⟨⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)), ⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)), (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩⟩, ⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)), ⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)), (m.upC 62 1 [60, 58, 54] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)), ⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)), (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))⟩⟩, ⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)), ⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)), (m.upC 63 0 [62, 55, 47] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 63 0 [62, 55, 31] (by decide)), ⟨(m.upC 63 0 [62, 47, 31] (by decide)), (m.upC 63 0 [55, 47, 31] (by decide))⟩⟩, ⟨(m.bitC 0 2 (by decide)), ⟨(m.bitC 0 3 (by decide)), (m.conC 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 0 4 (by decide)), ⟨(m.conC 4 (by decide)), (m.bitC 0 5 (by decide))⟩⟩, ⟨(m.conC 5 (by decide)), ⟨(m.bitC 1 0 (by decide)), (m.bitC 1 2 (by decide))⟩⟩⟩⟩⟩
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3482023) (.fork (leaf 3514795) (leaf 3547567))) (.fork (leaf 3383707) (.fork (leaf 3375377) (leaf 3440913)))) (.fork (.fork (leaf 3457297) (.fork (leaf 3490065) (leaf 3522833))) (.fork (leaf 3293461) (.fork (leaf 3424553) (leaf 3506473))))) (.fork (.fork (.fork (leaf 3522857) (.fork (leaf 3244331) (leaf 3391789))) (.fork (leaf 3522861) (.fork (leaf 3359023) (leaf 3408175)))) (.fork (.fork (leaf 3440943) (.fork (leaf 3457327) (leaf 3506479))) (.fork (leaf 3522863) (.fork (leaf 3162419) (leaf 3195187))))))
def RootsRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRLRR {f : Assignment} (m : Model f) : RootsRRLRR f :=
  ⟨⟨⟨⟨(m.conC 9 (by decide)), ⟨(m.conC 10 (by decide)), (m.conC 11 (by decide))⟩⟩, ⟨(m.conC 6 (by decide)), ⟨(m.bitC 7 0 (by decide)), (m.bitC 7 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 7 3 (by decide)), ⟨(m.bitC 7 4 (by decide)), (m.bitC 7 5 (by decide))⟩⟩, ⟨(m.bitC 9 4 (by decide)), ⟨(m.bitC 19 2 (by decide)), (m.bitC 19 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 19 5 (by decide)), ⟨(m.bitC 20 2 (by decide)), (m.bitC 21 1 (by decide))⟩⟩, ⟨(m.bitC 21 5 (by decide)), ⟨(m.bitC 22 0 (by decide)), (m.bitC 22 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 22 2 (by decide)), ⟨(m.bitC 22 3 (by decide)), (m.bitC 22 4 (by decide))⟩⟩, ⟨(m.bitC 22 5 (by decide)), ⟨(m.bitC 24 0 (by decide)), (m.bitC 24 1 (by decide))⟩⟩⟩⟩⟩
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def RootsRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRLR {f : Assignment} (m : Model f) : RootsRRLR f :=
  ⟨linkRRLRL m, linkRRLRR m⟩
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def RootsRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRL {f : Assignment} (m : Model f) : RootsRRL f :=
  ⟨linkRRLL m, linkRRLR m⟩
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3277107) (.fork (leaf 3309875) (leaf 3326259))) (.fork (leaf 3178809) (.fork (leaf 3178813) (leaf 3277117)))) (.fork (.fork (leaf 3375425) (.fork (leaf 3408193) (leaf 3440961))) (.fork (leaf 3473729) (.fork (leaf 3506497) (leaf 3522881))))) (.fork (.fork (.fork (leaf 3547567) (.fork (leaf 3342663) (leaf 3375433))) (.fork (leaf 3408201) (.fork (leaf 3424585) (leaf 3490121)))) (.fork (.fork (leaf 3391821) (.fork (leaf 3359055) (leaf 3408207))) (.fork (leaf 3440975) (.fork (leaf 3457359) (leaf 3490127))))))
def RootsRRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRRLL {f : Assignment} (m : Model f) : RootsRRRLL f :=
  ⟨⟨⟨⟨(m.bitC 24 3 (by decide)), ⟨(m.bitC 24 4 (by decide)), (m.bitC 24 5 (by decide))⟩⟩, ⟨(m.bitC 27 0 (by decide)), ⟨(m.bitC 29 0 (by decide)), (m.bitC 29 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 31 0 (by decide)), ⟨(m.bitC 31 1 (by decide)), (m.bitC 31 2 (by decide))⟩⟩, ⟨(m.bitC 31 3 (by decide)), ⟨(m.bitC 31 4 (by decide)), (m.bitC 31 5 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.conC 11 (by decide)), ⟨(m.bitC 34 5 (by decide)), (m.bitC 35 0 (by decide))⟩⟩, ⟨(m.bitC 35 1 (by decide)), ⟨(m.bitC 35 2 (by decide)), (m.bitC 35 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 37 1 (by decide)), ⟨(m.bitC 38 0 (by decide)), (m.bitC 38 1 (by decide))⟩⟩, ⟨(m.bitC 38 2 (by decide)), ⟨(m.bitC 38 3 (by decide)), (m.bitC 38 4 (by decide))⟩⟩⟩⟩⟩
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3539279) (.fork (leaf 3195219) (leaf 3277139))) (.fork (leaf 3293523) (.fork (leaf 3342675) (leaf 3211609)))) (.fork (.fork (leaf 3277145) (.fork (leaf 3342681) (leaf 3342685))) (.fork (leaf 3318163) (.fork (leaf 3375457) (leaf 3473761))))) (.fork (.fork (.fork (leaf 3490145) (.fork (leaf 3514795) (leaf 3539297))) (.fork (leaf 3195235) (.fork (leaf 3228003) (leaf 3260771)))) (.fork (.fork (leaf 3309923) (.fork (leaf 3342691) (leaf 3391845))) (.fork (leaf 3539301) (.fork (leaf 3391851) (leaf 3285391))))))
def RootsRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRRLR {f : Assignment} (m : Model f) : RootsRRRLR f :=
  ⟨⟨⟨⟨(m.bitC 38 5 (by decide)), ⟨(m.bitC 40 1 (by decide)), (m.bitC 40 3 (by decide))⟩⟩, ⟨(m.bitC 40 4 (by decide)), ⟨(m.bitC 40 5 (by decide)), (m.bitC 43 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 43 3 (by decide)), ⟨(m.bitC 43 5 (by decide)), (m.bitC 45 5 (by decide))⟩⟩, ⟨(m.conC 4 (by decide)), ⟨(m.bitC 47 0 (by decide)), (m.bitC 47 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 47 4 (by decide)), ⟨(m.conC 10 (by decide)), (m.bitC 47 5 (by decide))⟩⟩, ⟨(m.bitC 48 1 (by decide)), ⟨(m.bitC 48 2 (by decide)), (m.bitC 48 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 48 4 (by decide)), ⟨(m.bitC 48 5 (by decide)), (m.bitC 49 1 (by decide))⟩⟩, ⟨(m.bitC 49 5 (by decide)), ⟨(m.bitC 52 1 (by decide)), (m.conC 3 (by decide))⟩⟩⟩⟩⟩
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def RootsRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRRL {f : Assignment} (m : Model f) : RootsRRRL f :=
  ⟨linkRRRLL m, linkRRRLR m⟩
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3375473) (.fork (leaf 3408241) (leaf 3441009))) (.fork (leaf 3457393) (.fork (leaf 3482023) (leaf 3506545)))) (.fork (.fork (leaf 3539313) (.fork (leaf 3211639) (leaf 3252619))) (.fork (leaf 3309943) (.fork (leaf 3342711) (leaf 3449251))))) (.fork (.fork (.fork (leaf 3187075) (.fork (leaf 3219847) (leaf 3244411))) (.fork (leaf 3309947) (.fork (leaf 3342715) (leaf 3416479)))) (.fork (.fork (leaf 3359103) (.fork (leaf 3383707) (leaf 3408255))) (.fork (leaf 3473791) (.fork (leaf 3506559) (leaf 3539327))))))
def RootsRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRRRL {f : Assignment} (m : Model f) : RootsRRRRL f :=
  ⟨⟨⟨⟨(m.bitC 55 0 (by decide)), ⟨(m.bitC 55 1 (by decide)), (m.bitC 55 2 (by decide))⟩⟩, ⟨(m.bitC 55 3 (by decide)), ⟨(m.conC 9 (by decide)), (m.bitC 55 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 55 5 (by decide)), ⟨(m.bitC 58 1 (by decide)), (m.conC 2 (by decide))⟩⟩, ⟨(m.bitC 58 4 (by decide)), ⟨(m.bitC 58 5 (by decide)), (m.conC 8 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.conC 0 (by decide)), ⟨(m.conC 1 (by decide)), (m.bitC 60 2 (by decide))⟩⟩, ⟨(m.bitC 60 4 (by decide)), ⟨(m.bitC 60 5 (by decide)), (m.conC 7 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 62 0 (by decide)), ⟨(m.conC 6 (by decide)), (m.bitC 62 1 (by decide))⟩⟩, ⟨(m.bitC 62 3 (by decide)), ⟨(m.bitC 62 4 (by decide)), (m.bitC 62 5 (by decide))⟩⟩⟩⟩⟩
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1179664) (.fork (leaf 19) (leaf 147))) (.fork (leaf 1245208) (.fork (leaf 1277980) (leaf 1294366)))) (.fork (.fork (leaf 35) (.fork (leaf 163) (leaf 1376296))) (.fork (leaf 1409068) (.fork (leaf 1425454) (leaf 1572928))))) (.fork (.fork (.fork (leaf 67) (.fork (leaf 195) (leaf 1638472))) (.fork (leaf 1671244) (.fork (leaf 1687630) (leaf 1835104)))) (.fork (.fork (leaf 1966192) (.fork (leaf 115) (leaf 243))) (.fork (leaf 2031736) (.fork (leaf 2064508) (leaf 2080894))))))
def RootsRRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRRRR {f : Assignment} (m : Model f) : RootsRRRRR f :=
  ⟨⟨⟨⟨(m.filledC 7 (by decide)), ⟨(m.forcedC 8 0 (by decide)), (m.forcedC 8 1 (by decide))⟩⟩, ⟨(m.filledC 11 (by decide)), ⟨(m.filledC 13 (by decide)), (m.filledC 14 (by decide))⟩⟩⟩, ⟨⟨(m.forcedC 16 0 (by decide)), ⟨(m.forcedC 16 1 (by decide)), (m.filledC 19 (by decide))⟩⟩, ⟨(m.filledC 21 (by decide)), ⟨(m.filledC 22 (by decide)), (m.filledC 31 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.forcedC 32 0 (by decide)), ⟨(m.forcedC 32 1 (by decide)), (m.filledC 35 (by decide))⟩⟩, ⟨(m.filledC 37 (by decide)), ⟨(m.filledC 38 (by decide)), (m.filledC 47 (by decide))⟩⟩⟩, ⟨⟨(m.filledC 55 (by decide)), ⟨(m.forcedC 56 0 (by decide)), (m.forcedC 56 1 (by decide))⟩⟩, ⟨(m.filledC 59 (by decide)), ⟨(m.filledC 61 (by decide)), (m.filledC 62 (by decide))⟩⟩⟩⟩⟩
def trieRRRR : Replay.Store := .fork trieRRRRL trieRRRRR
def RootsRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRRR {f : Assignment} (m : Model f) : RootsRRRR f :=
  ⟨linkRRRRL m, linkRRRRR m⟩
def trieRRR : Replay.Store := .fork trieRRRL trieRRRR
def RootsRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRR {f : Assignment} (m : Model f) : RootsRRR f :=
  ⟨linkRRRL m, linkRRRR m⟩
def trieRR : Replay.Store := .fork trieRRL trieRRR
def RootsRR (f : Nat → Bool) : Prop := Replay.Claims f trieRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRR {f : Assignment} (m : Model f) : RootsRR f :=
  ⟨linkRRL m, linkRRR m⟩
def trieR : Replay.Store := .fork trieRL trieRR
def RootsR (f : Nat → Bool) : Prop := Replay.Claims f trieR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkR {f : Assignment} (m : Model f) : RootsR f :=
  ⟨linkRL m, linkRR m⟩
def trie : Replay.Store := .fork trieL trieR
def Roots (f : Nat → Bool) : Prop := Replay.Claims f trie
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem link {f : Assignment} (m : Model f) : Roots f :=
  ⟨linkL m, linkR m⟩
end Cert000356
namespace Public000356
open Replay
def s0 := Cert000356.trie
theorem start {f : Nat → Bool} (c : Cert000356.Roots f) : Good f s0 := init c
def a0 : List Nat := [2952957952, 36243148802, 37316956164, 81366276542470, 327691245096968, 362875617185801, 433244361363466, 327692318838795, 362876690927628, 433247582588941, 32987764985870, 314497105629199, 332089291673616, 367273663762449, 437642407940114, 332090902286355, 94562026885140, 314498179502101, 376070830657558, 446439574835223, 376074588753944, 15839432729, 15839498266, 49129623580, 50203365405, 50203430942, 125358553862176, 134154646884385, 538810364104738, 538809289838627, 125359090798628, 261699070038053, 261698532642854, 543208410681383, 543210021294120, 543207873286185, 138554841600042, 134156257693739, 270496236933164, 270495699537965, 420063644848174, 420063644323887, 552006114447408, 552005040181297, 23356674098, 24430481459, 57720606774, 204533056311353, 477245228093500, 538817879248958, 195736425959487, 261707661021248, 261707123626049, 490440443531330, 477245765029956, 490439906136133, 543218612277318, 490439904563271, 543216464269384, 543216462696521, 204533592854602, 270504827916363, 62016098383, 63089840208, 538822175789142, 538822174740567, 503629212717144, 261713567125593, 261711418593370, 261711417544795, 543222907768924, 525628573192285, 525628572143710, 543220759236703, 244120305373280, 270508585488481, 552019000922210, 525629647065187, 552017926131812, 552017925083237, 452155967554119818597306470, 37488234020042450866279, 456992261200455085206605928, 37488306086433655689321, 280497946748621297888268394, 4053719109960241263, 4485994296852648052, 20771693325835594526642945222512763, 4341995670427078780, 3477187980321656961, 309521907741557948292206722, 303501183946888, 333675923362465486624952457, 33650104151658132017290, 33650104160454225039499, 33945288098829180276876, 360275538129065881878466701, 34535655966782997729422, 5512533501747531921, 409067186688148, 33650680682787769553045, 33650680691583862575254, 394124871286943072636833943, 33945864629958817812632, 6089064631386116250, 479444521848988, 6377330196205408413, 514633189429406, 7295853388183507106, 2971197553511857752404421644452, 7278050121679507621, 111948501158, 4594197247685005486, 22068380843292189857609920607948976, 108816016638470804534857906, 2535607095438987400687659126963, 20771713137713992532636097872105655, 4486080067619557560, 222465965343991384744136889, 227304030166014491901694139, 2535602251470702789456286421189, 2297877871589778082501834739910, 27098230258113899537011192430301383, 2756521867099771080, 309521907741522755330183370, 99064254668, 110876397773, 116242288846, 99063206096, 115170382033, 4594197216543314132, 114097164501, 110873776342, 4090308651047897078225923150040, 116243075290, 114094018781, 94766665950, 309521760131563365580148961, 2703815797897605135904885706979, 4341995668552257766, 7223795794145579240, 6953685382506090729, 4341929675571073258, 3496097423040248503044232188140, 4594201648686043373, 2436553755900015480045579735278, 89936662768, 3842715797746508644749377671409, 696962762638935159074661713173158262214898, 4341995668553306356, 4594096082683302134, 7097695004579205367, 20771713123205406849302978133266683, 4341964877123031292, 2535586541190791994123202629887, 598950139931196099836867516921279926243586, 696973397761173723443703835238857208959242, 2466236504464184582818021249294, 2756521867371385103, 268412230975930273119015184, 4233764126655451409, 2060145019929821992367610532115, 110874824980, 309521759915366393673683222, 7368016548224176408, 1188492563824190901886307275035, 30992789678530975436453546179891484, 4486128445322891549, 4341929691677397278, 22068054025914073577486797781569824, 113022112033, 1743231160946945009770731671842, 2060182496630230028278498070819, 114096050468, 2535607095438915307899584287014, 2337514924208424269368581820711, 2505891694512800786721293340969, 309521907741557939702272300, 29856974723799453842299890167157037, 2178967920740494672307977294126, 2525647953615160345673234583858, 128161191223882248307216698, 4305949273708499260, 7367910982221435198, 2864608259770290495, 2050276558464307756820955664704, 165507709710553130562362028559650001220, 70125667467859048995623237, 309521317301597208548675910, 19148773691803441130778553508630858, 20771693325836184624233347672641868, 7205886961638838605, 22068054018656829184883491256865105, 2535607095438987380887859663186, 1355841817540776608745359685517108094177620, 4209092854719988327434923807062, 108725440855, 3621230588012564825, 37340191666703249609050, 7097906136584687965, 2535534550886718419098844238177, 285334240503034159461437794, 2337458098200855695762349527396, 2703815797897605127108792684902, 309521907597407567254327655, 29856826164950110498593756398719336, 261155133526670056931201390, 3044769835709141360, 2139382853850535149607305154932, 3188933411691041141, 696951461847953952723757231786984982450561, 36159726036811086172547, 128161191223776682304475526, 7224006926151061895, 2535592586410618537685625901450, 116241502603, 4485994296852124045, 309513052259431098070602126, 3441145982179807632, 29517817253581541380500, 309521907705489559727772053, 1818542084641476903094018127793584442118552, 30992789678531565732257304057188761, 115169595802, 4288321017234252665027930886555, 696951461847953957559460510245501681275292, 696951461847934145683128665702586596463005, 2060145019929713888383021814174, 3621195377330098592, 268409573888082166668005793, 268405146561409287078220194, 7205957338973999523, 93546631900718761154332858629853825328930121060772, 229719520333741153487622565, 3477187980321132966, 1633427147808094404879152092446149558276524, 18824334337289323978514790136091055, 108816016638576370537599408, 2060180081139792085641148502451, 2535573241531217159194674205109, 33208120994192310047158, 2576369085915009463, 115167760824, 99061633465, 261151591571659518334734778, 116242485691, 1049894052832678383850199585213, 20771693296819308550322025367867840, 2535609513880904410509552325058, 4053719109958668740, 3981527350535131592, 267195777479423560871481801, 2535607095438915314496654971338, 2828570640079393228, 1383056430390602602891193585965182824681933, 3188794843963331024, 3188794843964117459, 3188689286015226326, 3188689286016012759, 3188794843964314074, 20771346653048008763627949691703774, 309519841453954130643522015, 309520136673969680592409056, 309520136673969689182343649, 309517775130387494726537698, 309517479982482315373711843, 4017683683385217509, 4017421994785968615, 4017487965483635178, 4017683678553379308, 269622632751087438440927726, 4017683691438281200, 4017683691440443890, 4017683691439854068, 3981393197230068215, 3981454775251505658, 3981641704307823099, 3981650482950967805, 32617771131817820164607]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 813620959953268038390409394360067236637706408204919069067978604185537125666813876095484874951239932972586962843337148274373274266872240187964490000519108288709391656857712969966676818057677200206869773098664759242601189474872396037883195057495590112648196157091672614555472866862095385986858382739065537495952871631651991511092168215811570573007278689853644635325125681174672555451494740566578559774220716242173127821580419140833601855564258574860914777342231301042444748279475185851010797594371373511245043224705312932311082266038287319514817025875488321076927926188314434878633578642930631979131942524661047168128226946917837801279307184463984549349903795823004512979250863620707238947849699148810519607009817555780613129009625074824144511824567008179843062275939598568052430582221848666184560209263276465551819836918301863339893867546179357406571843013720426582696181888167912937622150284619943860446126401610967705132157612337238647894861343216989113723878731755854790906259330928882220470481191370284171270426554236221563018261233594872926619092722710211925659312740604975636990171980099149802430276133805574375902431950031159177650129165302525249104846392568831317017209042262841060241171024984809674732725616426640164049824249744700397712970761346394193141033205747163269854840881586617395657680431922790155454292837296887348288104293651378952670966390005849120348796832146019711753475089385487223474213921277845625731820258226247679590655270038518438691651170077723667040073869032017862616144226568555456559282793409118999840366588081870517857371335143742778653446588753472910579365215615546099886209207735860941128609836627398016302871339202828904171226116962223754093450650361332161681692159177991116156242266562599592435511388561152338854386864531188065241236387810604290460286630658730302708397904241865775858089015132790389938909781668555335799670538420652104381126390647713845277834493451808292419646183203722211431078964276822731952653719051297938797103481410681133750391131217270645302160235238078867849636306514245736313486534778834084589520785671444401882442602248780886868033785864036684644523223193286129870998512196081097965286516170449675116614945503136747512974434710349807580748543908469373221180535666654869194930483139574193897223209843746570824759358936620843288669769249781071415067887635820709523758051466870398522556406845980780982723591251993571923336700873250682846900556865249623103523856186337380323079249416146477718357144850946491668897595344882236321897758880748648911885759276544876817381297549737175772169082238171278734877647291418105015626512536947659233050126983085557272195818675206843386974292921554966496720509264319132107416747262432201181488423699633917572310494613014150026667031243911086637565658497181044061509842945408913340605773331815345398978657611098922654376638927791369483811432318171596088420668606384940342209743049098598119257497276115196475282574027564460155366114541102110314610568648941122154421248429853475604984975735455884129360697645888287086039358742971988482199225323847201226922886060170011821055536380667318870066972966933272721098397359324168741055720181599951696184947517268322065363173364683064371858837747320060168681741284505207197453195312183670422794839509878070334646891822458530730674127583820213762687915189227917845546059706343299357644077073327953800393718353145859454088555785361575984758283654120199826923032157330471699601792393795498078241785073146166103465643981623557627016368995460640301000280193864254454529813340410827539286567545343429626593240486311929197685111335548299100169996422651810614176034563134427632211914900155053380530665271664661074845430847121218870328216229244147095869367729283167930804166088022528732971931626264979230867511923661783907190254596623304877972491629062782007813380763600953060527456607254685481085065750687310360874120575341399003756956411018659943351055732129670423518578265610028174329364598815398862345610060760928349340776306997659239189584258066235117541676705181610630099792581114699868387255320296145412615890023453793700585124687285001423364797464166084177297410)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [3981454775249932802, 3981650495835869700, 3981615316028756485, 3981454769881223686, 3927616095328932360, 3765255599487980043, 3765255604858655246, 3765255599489815057, 3765176433577038356, 2540322680331571734, 2540335874471105048, 3765180832697291291, 2540322680331964957, 2535528504486444576722788487712, 251482546378110312668205601, 213996547099471265573409318, 213989463225483389888401963, 3188689285478355502, 3188794843964248625, 3188649703060542004, 3188645303939502647, 2540126954376925752, 2540322671742030394, 3873427740104069692, 3909597298772939326, 33650680676173249548863, 33650680676173249679936, 251482546378114710714716737, 251480184870609704674923074, 268409573888073368427500099, 268409573888082164520522308, 212794558642941571084325445, 170478908149190029101011528, 3657228582597825098, 33650104145052200899147, 213996547099471266647937616, 2468130936211640913, 2468265072335000147, 2468130931916411478, 2468265085220164184, 2468130936211378779, 2468269483267199581, 252679812396165522761749090, 252682173903670529877119591, 309513052259448694551614056, 309513052259448690256646761, 309512757039468324679848554, 2535586540748286579636283642476, 285334240503047353600971373, 309521907561374371651916398, 309521022117658833593438831, 285334240394947768404546160, 285334240503047360043422321, 280502669871783687829590642, 280502669871783671723463283, 280502669871779273676952180, 280501489100014571170828917, 309521317193497621741441654, 20771485330145967835733683886363256, 280502669691635288582132345, 309521317409705596817248890, 309521317409705588227314299, 261155133526670053709976188, 261155133526665655663465085, 309521317409670403855225470, 309521022045592442388615807, 280497946928765282983088768, 3765442532841099905, 4125765703508955778, 3837500125805417091, 3837500110504465029, 4125730486656176775, 287757110125100595384095368, 3441161349840704138, 3441152553747681932, 3440890865148433039, 3441161345008865937, 3441161366483702419, 3441027204590277270, 230932283580475674310709913, 3441152553748206235, 3441161349841228445, 3441161366484226719, 3369068566599307937, 4161728521776337570, 33945288083427156267683, 4161693328814117540, 3008767426697630373, 4305817321573126822, 4305861302038237863, 309521907705524752689795752, 309521907705524744099861161, 34535655960177066611370, 4233759695054443179, 265991427100947726281347756, 227301668694507496554762925, 265991427100947728428831406, 20771623987893733871128480461558449, 37045277948697001300658, 288967807336393311377658549, 265991427100934532141814454, 4305942654892839608, 33945864614548204917433, 36454910071947090956986, 33650104145052201030331, 3765255598414238397, 3765255604856689344, 3765255600026817218, 3765255600026686149, 3765255604858524359, 3765220415117726410, 3765180832699126477, 2540335874471498447, 2540335861586203345, 2540322667446670035, 2792559461285106388, 3765398553447895765, 2540335865881170647, 2540335865881563865, 2540197323121103580, 2540197327416464095, 3909388385120424674, 3909592894283191012, 3909592900725641958, 3909388385118851817, 3909557720916955882, 3909584109196022507, 3927616088885695213, 3909597292328129263, 3909597298770580209, 3909597285885678323, 3909452167799116532, 3909531335857541877, 309517775202445088764465910, 309517775202462680950510327, 285338963446048150155301624, 285338963446061359327220473, 285338963446061344294834938, 3188794838595408637, 3188794839131493120, 3188794839132279555, 3188794839132410629, 3188794838594622216, 3188863033280041737, 4305718350762677004, 2576230518723449615, 2576230523018875666, 4305687555310293781, 4305718350763725590, 4305949248205558552, 3585162192466744090, 4305931680447140635, 4305887698908287772, 3873533306106811166, 3909592900724069152, 3909592887839167266, 4413996060066452260, 3981650488319677222, 2576160149979271977, 2576364672027398955, 2576355875934376749, 2576355867344442159, 2576364663437464369, 2792537441256215347, 3369033407191257908, 2468269470381511478, 2468269474676740920, 2468269483266675514, 3873427768289792827, 3873533321407632188, 285338963337961759098409789, 3332927624226018112, 2468060563172234050, 3351084974279496516, 3351084959247110982, 280497946928769681029600071, 2972668235969991497, 280496766157000580476965706, 280497946928769688545792843, 261158675986180504375530316, 3333052995663565645, 4125660109321016143, 3909388378676400978, 3332927624225493845, 3332995816763429718, 3333061779677778776, 3332995813542204249, 3332927617783042908, 3333061779676468062, 3333066177722979168, 3441152570390680418, 4522025277055701860, 4305718341635871591, 4450029255668798312, 4161763682258522986, 3296966987800646508, 2720501866173305709, 2720471051125134191, 3873498141328937840, 3260933792198300530, 3837394544501724020, 2684437855522788214, 4413996075367273335, 4413925691322274681, 3296967015986566010, 4449958886924620668, 4450029270969619325, 4017551756753834878, 4522152845905892223, 4414031244438541185, 4450095242204156802, 3369033377931727748, 4450064440040887174, 4450064463931642759, 4522157248784307080, 3981522959197934473, 4522130830171968395, 4522130846546531212, 4305958044297532301, 4305958048056677263, 4305949248204510097, 4305949251963655058, 309521022045590243365360531, 309519841453954130643522452, 3441145973322027926, 2297877871588534939454990979992, 20771524945422867798456845350769562, 309519841453954130643522459, 2576349265979249565, 32617771131817819509663, 309519250959996385597592480, 2129479333536161973813113525154, 1743213024107757189641030603685, 2060125674164814610383950582696, 154208135832402282897925299711596827564, 2060145019929479448283585188782, 2535581702683176220599855616945, 1584732519971495642368890639285, 20771524930924908881464650750497719, 2060145019929479448283585188794, 2178967919116874929226134721468, 2178967919116874929226134721470, 1285060425791654276190630001054000297022402, 2486288266937504708, 19148773691793552450962736565064646, 1584744610116000199729493251018, 2535586539419544530183729714124, 2179031999269008311103748051919, 2535569614162417430107802309586, 20515247543100524499925, 32617771131810303316951, 2486288271232734169, 3351084959246586843, 2060145019929407491846227629022, 18824334337289323978501562706432992, 2486288279822668770, 309512757039468324679848931, 309519841453954130643522532, 2535586541190792097475954217959, 309519841453954130643522536, 309521022117658833593439209, 3441145951846077418, 2139382853850445062220785914859, 4305942654895002605, 309519841453954130643522542, 4305942651135792112, 2535528504486444453571043726323, 309519841453954130643522548, 3351084974278972406, 4305942651134743544, 93546631900718760099291027668964115880537179821049, 36159726030205155054586, 20771346662726499518796429993120765, 2535585330789215114097334293503]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 3904606618315378628007765629767775415564388459296796261095970823965578628113614096834018263352578655078104739377885207417693573812282437070954149249575134418670843673813028602394464025548860641529887407622441397947994459718595672274987806463030407104545910799367791222249348620686845829999425260758590779759844429654937798134480877356239131279175716007375329248052921362834897348149972648699259786974513569067419933705393865245959111502685534112239856686706222997414837437812588816443062904379149439949583567642773450006053621015496451150043421458600400384697032662524826129641831153024481166035381990153267789621527736071029025341093022948015153315161981290772247406212487543265777482569896036231455675445046389871575907446751040746458450340415655250179313608274125145601574527008740649208430782500953157172962553640288345028889031889074393272813975801481241033684781514196613738808710326522412801681931020580831277607019151277670871750017467497210477792944986592985407264946603587925278289363305869238148705884456227733877132273528871791234566370814614305362120968963757855443509256243724185619637313176896434050134785169532154819459756736646398048706918961798751677264676984525169568486140237384838969191367845942662813903832759571571811301194559588734653180946285850323990091840878755603365827192422640764712410395640477575689568384295340630494459483936113660181180933997162331042341497615463021659597767655642545148355436845545361886574739880468904889688371164919219107210783139770579712979542882443161002979959985597267956984000562327006735787460605452097760834937413713528157336058821188034279526459130628088409459896802418053526032148042702688365785771796114049494456117868086502023987123452482661462525874250622110526084419749523187852540124961342019135915101914790041276254053547609049090259951332912455552284933865274112655758961351292828310533532194238243950687902927241417900259179818390415780799654502684638983549188571019305118903085525797956243358892640532958439385568885966101519799262565192491534438797824685467575067283375019351957725181448124702934414308476695155405340216618039915717331145608151793965667767917955590810222085285293772641494614057562903081663067054713797956401758270273088077338509801713208714895369897533632245712223195356464294839830558502917405066032147318480266123050288955352550474919108475684173793327171167806915882725000978003835215440479852574207325242095053123882826698331531299539501435452781189669830881857249509145595532772566339429959557557023230820861532913223987405386552043527201074260403551975778542693526579509413025440896054908366071401147781302461946790846273237763522181676732589727870100760491501369082389912460196091526819546366700004708911569731758941254515532091019417129879065408469299784112727776493805632480086266553796239660655608094928212781072898685266122735469754385724177563820141497377421564680804941622451376789603045045857678696140365111496396607778939121796217498453119503101393973479458464621838660542599532762999419880793503918962055227318792643643762735166242493166272476906182812193231357197287209601894767355920597374915715865830427483231641696021182799507830767098288557602614885924810126072233396207100942826116091094493173839493571734829253511954426232719832766884305023016912159810558607053631058097460504298639414448367761138262185602793859084627209398392821302065239736765670536187748809147958141765933609793909428290667984898923971693052595577073836982910701517108677011525111996609300178186325231477140789239990618794830029619579543093061171616439186401861754063893609329957691374389967964072545681046326193360874266221923931101918463780474880505928423035405280207929044784158700799274765974293727939783023161391166893128485856534789118367045767481322769796899093764343593586186753260740754289966104087875304781856129705746195538782906441814362951983723046111944511230)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [2535585330788908728584646366208, 3927616088884122626, 267190907340820904672105475, 2535581703125898203714287309829, 1187047138631998389944036878533286798758921, 15253956771389217647043726767723538, 2535586541191152596570631246867, 7079786172072465429, 170160981429756110749117638991228572694, 2198811229290952912372897813527, 2535586541191152526205646279704, 696962762638935159077171010884909080253465, 1822466577015964885731460781082, 30992789678531565443993942556644379, 2540324866469925917, 32617771131817817936930, 2188941557571129007616266343459, 33945288083427961574436, 22068054025910384210657657361929254, 2179001770810855685107219305511, 2535596212596916686551268463674, 111947453503, 36454621808585590412352, 25962752096817538850997489246409794, 2535581703125844035173357720644, 2297868198706238467936451564615, 2436534411020596069551852688457, 314498179437645, 2540324870765286479, 2337514919485481325738042201168, 3441145956678440025, 4413890509095212123, 5709682289067471820298855831950676913814017183, 14898182845067905609940721431034654736486175905, 114095002786, 421296577035720612218600690631005352640021106881580226941708440748, 113021064365, 2535598631334107865081347708079, 3441145956677915825, 261155133526670052904670387, 7007728578034537654, 22068054023492532535399601993422008, 2139382856949714259147785770169, 18824354183020596863168875810002108, 7277944555676767421, 32912919032591608124606, 20771346662726499518734839623587009, 20771346653048008691517561378837698, 116242420931, 309519250869719866437047493, 1862055269945261281195340862662, 2535528504486444453568359175369, 1049894054456190038320753120460, 3793181271361012626553894802637, 2535596210826101460411803899086, 21105489440016006321359, 17850382506481349090705630550562003, 32617771131804933035220, 32174977073492469224661, 2540324879355221206, 21105561497610044249303, 21105561497601454314712, 138253991962672747240665223492881093854, 2178967919116856675133553120479, 2535586541190792097476491089120, 2535586541190792097476491220193, 193450269501214867772609762, 1584727675708891803698334274787, 2535586541190215636732778648804, 2535586541189314813445425108198, 18824235325049277457843757078811879, 199392962378917774033081601862299686120, 1393953442635604759260695088973257202996457, 7350072527049856237, 7350107715717436655, 4278461027105210126285281563888, 4129908222390964493297386657011, 4129915476241102157041575990516, 4169464264581917168233097630965, 115169793270, 7079856549407626487, 7079891738075206904, 7151738200107652345, 7151949332113134842, 7296029331521410299, 2109701312734860569394761438461, 3927616082441671936, 696973397761134109360380379437451675178254, 10661041265323429516012471510356575942741333264, 29856974723800044624501207652078866, 2535603467037836549418752873748, 3496097430124663024038861870357, 1188566314940663853926347117847, 4305942654893888793, 2540324879354828059, 2535586539419544543378406249756, 59621912717379268744478, 296215900252417628406322464, 297423793991242599276713249, 2535581703125898208112870692130, 696973397761134109364069890414766325110052, 32912919032599663351077, 1010279972608762059166349366567, 2535569613720560404210083697960, 8276213527147464961585632224875817, 24339961177118580614634365438301482, 27098388742246435634211296987354411, 3882325047432937501074916119853, 2060145019928326526778978342190, 28558900526089675536221342215968047, 20771346653048008691517573726934325, 158861569632506294769000117536192468278, 27452034129870520587575, 2198812442201593530315826992440, 268409131166215599398262073, 26861702303909472507195, 18012364472653832642701926691902780, 19313142309340103484510852521376087347143382336, 32912919032586776286529, 22286153118314570454338, 2129486587090971482838128137540, 484794308010173663173514565, 8600751885428078211327178519483719, 3441145973320914249, 5665042687046370114207266384095218100638848356, 11419244822007820913773619712323046611696751975, 17525824338741370083870488637740423, 1862080658273169120918363706760, 1187031185462100387719855177044268721903004, 271853087890112113547679543514526389681, 2535596213187284563294736487858, 488424774187363531564389811, 268530017900649823865420025863825528247, 25512520164085768368487886983018721708720995720357969586689478, 17850382506480462602154978942129607, 25962752096817538760927694648513995, 2337458099824385485577154598348, 2535530924109259467433406895575, 280501489099779258500552158, 489621598510463056628356575, 574469466864242175769500128737, 2416686261896018090165942359522, 14273173909758304645664393396825519311105955299, 2693927995832334109570004096484, 22068054025910384174628860342932971, 271849193192041206393003192482909427183, 20771346653048008259128027960514037, 696951461847953957559460510245502218278390, 5709426380775594192391681579764013396436325879, 51427804813941700593800907367024410794129852165595069240055289, 489621893730439023084836346, 5709518951538156823136003305291464479378511355, 484790026870272112745190908, 1187049132473992067317846234243877219276286, 3793130492639161564663763867135]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 3886013912920988932728279942343746409177706549912633904868556469112353832067082668865078880273030887577534590684581751094285989606393875742712126575804947142744533390707338455955802111232837020329172445753623662337131613612235985798914441795799714020604740293003443644223636545681226497710102834503320738529996933453107940556992544117868911267552438972301050602604436194435933587839485806855852504910280927566030598697187407469897809354807771015392869534504657467997008088310583930326158515202547094225263204978370629132740122855746918484010752299163091702929087388818041147293409310600840901439583813399351860600324523290890512214506575450455133806242794542677557402865943192716559664428737742044696232255368331017851529691268618165304091537837267839011185687284253312935401670326662443138078979145204158785693908579018702905621430205660684209746198048875242097507905008615438103258436587809878542862333089893873438747583370981252508648390391861197307762435237342227860065797811654379415853030780090911076950778262488575058666398922927789551640291635104566933622514881527076667885634639065865288002654284731887419393598817912658370940430669965702011160859231989565886976465324716440728083607390072053662571352048832598403702061674286701250877516936569600614823626073586078292357985746170581541028875944420101052154009500337336207387247203343376606228852385662319247515694090355264849078644170966453799744052992934340071663501833503153854280188758226830180617852151521968011393652448273321315679653992546792252112755243861065877726649179946272656942112010389853855023268122151648761032872857072689083420260651712967221812387769295590744205642381088896972573122298365070183782420177815022938442751171093039152140669482619480404181866864519547877959819874499969789196526680179626505053247175207028187065810611976026758157698230508074073616028575049988359675825041441693515197147363443292473422485868399470721693275751408970517351613746386017033802981933841317019981775366294873324347673937487939770416719755038111761839773685054134182837540828923837793855289286874315013242903551087280202589935495858953659385662044093137946549576531916509119997686248651347637378689104266165665087560318649041091647695516649354012318074193140814326843373147151167814400579799582353377640871556429833213668671068665506741286413941289372793810727205696692596639922143987950504911927183037202021471201605931878697627261870871900884012359083804021075628161506143230516070432807651542344776004313853632440665747797452429761898768905037015033025686550251467959721609343764632770832292879937747554109957501407690269163911295786938341585589152205824937833298433373447941706476692568039204184630239532861068090405655623825637441272339651431689800025843658124392270691930230583087668593642725593661142917348733250450045658498171318518031536752669992252448210714201621582734436066333675920513204405268041346049252199483328239195756946592381852557782280932573154335927141138668160043307468942065385333527003703267974098915726412828640702093698785398574617299406971380429095087339944814402001009208731770428805629111897728592103898926034213763200967032659394251198296850165473082538765487280498432072336805953023780912816861393993904654065211076262355946874322362044792584580165928066808700293777249549137742481065976479657727251852655488650171637866068896765911141503053556326834769816958183702636696043628320164474786288223664062821291084109927305720343667023016764215516641110815995813373769334535676055335173401388559488294568101131694956159233172970596748937725056767198164671669475723398478205861124944600762109)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [2139353837859670694039231665664, 1228185232491370291598523700738, 4706053881015238229109443133576707, 1782827107431177107382933067270, 280502522297692526400509453, 79661384824691772660548164599418053400864955831824, 32912919032599661188625, 3927616095326574099, 11419277493767668164403594924326520708347663915, 25962742157029449979516414812231212, 2337511298758914878794939242029, 309519841237737354106345006, 298640836990745804093003377, 32175031259649205343858, 11419348272500961295105861137940509999474939536, 11419277493768641739905460756022164191687677654, 59178001702577609250525, 5709682277768952587823653360977623746905249503, 489625730148730629444015840, 36159545993970054862567, 13202607425940841013754258908552256173426087658, 18012364477487469705436109633754860, 10616439774926368269729400073811279219729372925, 3169350170737839213873103640318, 2139353838154818594820001109759, 180151050738293605136865024, 17444704603844420345241976812607238, 22068054018656829292969882313529096, 2179001773910124864471024015124, 488415624530225585842460437, 143570985075514909918115977269378291535, 24502240283960079206180949076449105, 223674152753151596517136234, 36454693894767198869372, 2535581703126456656680988710796, 46407003808994764998372276100387734395976258164652, 309521907597392174091540423, 1208825874566677072069824054312462682167242, 16876549522757570884368575517693900, 2297868198410802226814945597390, 489629273238817616379025359, 2535581702978324130177254954960, 2139385271702120335664485242833, 2535598631334684310440485263314, 24502240267034084713908012895901652, 230932134997701365544523733, 36454982160312421849049, 2576349278864611290, 2535561150205940601794465634267, 1257825669390317094057816496093, 2720488672305747934, 170159034140139353899405374532292057057, 6277808204826867748256075580403336012476132183582274492387, 489621007782247759798736868, 2198774960040570770264945465317, 2576349270274676710, 99385679877009561480026227734143901688852336121838, 2337507665930563703933154629615, 2535598630449078342168929900529, 2535581702683176220599857190899, 298636409267707785222494197, 2535530924108971237057254660086, 1393959423188327278333987887901985840502775, 29856974740725743968868964479965177, 29856974723800044516414816594991098, 29856974723799011120373950611494907, 20771049489404236891729530452711420, 126291670167423157012830460627804493823]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 119517652714623364727421160063931044287167624146318606501439308000339017140271898051704857112830309652743471669246180146350204851434606829024468318739646476834496839366472971156790248511802353443815132216225842866546466228484928191308010220220617751846816642340226673166776734065514758495556557239955859405905133879011045460756139557644405144145410959476011876109574000876658797838777212724104305994448305976197537391855600195431934773883930097959795074475848087998569051753937103375822006897248681749738455776767729900592368338623032750805721351019060667394910739751411845496373176756120022103167311450480078235489116915748355367083896658049874826333348915024377241141336139478773905969478796641767692196159573372020399243788189536828562364281948844191727896014438594378923818423166296719932308282563137519965718817973895083514308720607719545619301630079715834141061348797684869044938303474665734393739460375350383685859161227325169696839834427275750327918286323806228442781310856336963954068081807330916226310983692716302776486487187486104926978701045657022047051055938588635662673278248292956832014158989826209372960503668507756510584333214567240686778354772403452849433822141354130978162601404468104999363417162892536224892390603122677399508597892668801942391938800824163743929880698211872445689191245860281789147059759531648869624639878257225631174380074073165814966348209790438603943026364058795920087935619430103874237058970223312805211338208893860697739734884850479426328240450420190093374648409861635849956628818542634300184632249793151692537572764757736140504962591589567637295411490057662477669067144951822048219267428764317469437286462988501690742250861596165175572756080929188051874001239306034035337711495097868308441942668856193504234114135923542059834206435114843832701726974968893469128046970124514280734632253415507541995230593678720889316133965894846677759424134132344872901422242028263057648051178767982266577111554376240585514553590622956704001497478998974573949433081453666347929979048902793203449984918486771214285079206349478300478304866728725799033435495946239894368951747156418034179349902176716532649283686264611987826089136159325211685696352710530685084732336087214281426338890574104167474296482707263550636472639967627012505458972878308796688224116391260763240173553227350079492771867210434344345631762267399386084968991814797115285407535211312577734572928411795027762737840861270481298993749194347967070684412638868850529530804121791353637817681502281790885054891870507816913707659104636750809693421541216268965517934636149030942615347268832199019253017147995290615781182184470536818450568670709157358200304635073570555827807303241859687225348381303196677064006568769278726952460712257987881153001665470215464554438054096684735711552999944704784371273378603516670043248762640858713559579767006476088341191364512578570812609281562541429194429010236723129753251718903325575247345671300462669974154502740843823909598039867746647002384804397391571632262466275778063082900485772665562590888735450946169989317316838368495199071880146927307386429447014678177517420915088855385376463157533020137656829674)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [1197920223475507325054061357213522179397632, 2535588959633159482662605559810, 29856974723800339286011030179059715, 1197937503439442625439211091315426973194244, 28558900489821458207910297825449995, 2109672292907379716632076883987, 534852968050690753680835221524, 2159189894479047164416242751514, 318456518137311499138839488702431072838897332085968138934674475071364248901661, 172895135267945310522447910, 119642771503373005324285479230543894569, 421296577035810411263703213299006999946339806174209665466615765149, 1611646414299419069061651573182691723712674, 2535586541189314916807304550564, 2535586541191152526201886021800, 1188531254173361584019180624041, 170161224818652007327713285552244398252, 22068054023492532463342007955396782, 489626320444547584414062767, 109617440180048359072398549647318552145662916630707, 2060125674459962638708068849845, 36454910071947896264890, 59621047916287302736059, 2198811229290898735036950780104, 3451261559077358889072256723345477972849176428577861196962656422729957, 18012938951791512731574037644056806, 51427804813941700593713771154663940432811836356586426857986281, 2535598630449366774856296437994, 1644442456963958651839307561939773518321902, 156867727757770297386263191064871704824, 2139382853850481084403018373370, 11419348269842180765172916028020619478321338619, 265991427100934502076553468, 26936040305926591007009837739809022, 3000899650941312264616664307967, 981793690210419621025727499967542005998756469493864708, 696973397598874832531167016045873128020234, 3927616095326574859, 20771485314429932180743505152055565, 1393950782881538978422019832964847504726288, 29856974740725743914876355076430097, 266532281208894289346236036504189475096, 2183432447663262018326284342652958679439642, 18012562555148341752397725535312158, 696973397761134109362889677149202493217056, 17688380755033181875220115165681953, 3179184780067605673664686070052, 147557289799595488223848727907608041767, 51427804813941700593713771154663940432810950912870888799508777, 7405904467644471974780897235453909421865156919219303160108, 11419310160875866130154635687208856202947336496, 1393953442635921716650452313143449869883697, 27098359020803094355197977560553779, 20771485312007653286780215605598516, 1393960088775930351781610060207182916294966, 147561995378043447339112745236609898809, 10304692263889458695279640215001405, 3704061686203061237807553157439, 79763335184342641713982345131836774720, 303467684174587936279107906, 1393960089749614756112273901974148071823684, 11419266602074200869546236809406403449040148805, 11419266602073308394006074564492538774018595152, 59621912706385495497041, 93546632004187865839335417195038545637768010930518, 11419266602073308146409604226679181389970807127, 20771445705180540323270039915927898, 20771663609227956237800582339762523, 20771524930929336604458693447915868, 17688400591091571994977751039482213, 29856974723799306268347300490549609, 29856974723799896564153261149886828, 1393962747556430537910696046304720529922443, 1881862310574007507380335024547, 6277808204826867748256075580403313035653607162003254155691, 1296104966386426581354152136503131743961725065587071409, 1034583355853405326512539021271391437330867, 156861885363981485116043769990047603124, 51427804813941700593713771154664138517725527775334675195369909, 2535564769898696755903724460470, 2198774960630794417474885917111, 261155133526654661889366456, 17687845917776000616043925442664889, 246086462363988876999107623070539450240297151293696755496157218183214407195066, 246086462363988876999107623070539450240293163609729207789167072846431952017851, 1053676920078831105802172608727905275443203528056379836, 2990996126346934166977589483965, 3644650234838746474654217836990, 332930529291976023566785861828517061320566714885624932445312141635182121228735, 3451261559077358889078469710979571994392943170953254084937592804743616, 2060125674459962513368306588097, 2693894144876241131035811060162, 332930529291976023566785861828517061320566715372402755679397512284923828640195, 246086462363988876999107623070539450240297151293716562536785784267612793215428, 3644650234838350142494383315397, 3031219814338352720284393211210485215417435415759101101063218503769791732778572230, 142907263503649847917448714821995076039, 20771554602799634864579678668331464, 34156340431871839186545296793573833, 15543100271418910559562875717839777414295189594060935537863882924286614251445751781834, 47408595877390007348422329699958247904252307007450750311471563, 266532281208899125049676657594164779468, 266534715395184980038613384951398603213, 2357561317058118101136135882990632535595470, 5664917457152681274215365734856560110819613135, 12132041000611518735354764127613036605043415504, 51427804813941700593713771154663980061400498472035953079261650, 20771524945434970015631453798308307, 1393953442635604690351332930972066558384601, 309521022117588447668378074, 2535596213187284563300105198043, 3451261559077358889072256812570242156908203848504534791231863291386344, 421296577035810421860839121684474865157623638649963925910711966188, 20041318583200859334186097788066287, 21156282759568436661374927589909919806315765531947004391851816462677723610938249327397160298888926436303373768643652195129855]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 44173777863412862303160664623225291692653434734786839289678979136171870329607396954407929409517875282395456198450302113975688829835412106907303911963281799147960852427379025716484162401127923297204034250959919904011383008603441506416027868575339744616047058888241127554670233065152816742877128526904932140373533735049037937148726298341992314895476926843091272266544467699745849025228547288834030535600762031188669214006163922973552028595884960745053841997722378998476138365357360875477570155008314068545685223323534527096772178333465484501959258071333345706123084623918231720426321861608262633427089081973020785398284930971061734747585102097136404592635162132259349064667296033715793759412392669086424660122162868879372320873209729580841884699952850156041057197228617072466389531561944787300325214625362166413337067411556950119872929919998561346066074640032480133431355350409152376760850978766365447076349588579256466414133911559400763312818581096770459170062952242884190153527150591670309214330972460455401734296924624718852393769580109679405398435179315696370946848578406664203915486335511332220745251929305196701330970414938213436004714054100339983249353860185068337217034104650710116767609153401458910639504363976155382557005000869588946783157827549195972380435279193588289110775743195475790256774897288053838456416668075825517940750856458702547168883523586408033735727536473462974683144534005844963830504651259216232651820715919444679774252624070972075541966765024817106312548788985952795521319520738312709590454028605853532358769095727234196552288351151433592409549125436238042365592742958155030617387375442066262609224375517224338832137117706654107959999369499598429722085367197821079177050528364369807168670124916152472369039291003557583539445902334719824639207100630527842108241880898024886985078312650360188173521856914318804336547470087172813681386209101301503501639792692463826994006012281314955548642496052992151492609389205160313201063246997574940611964412603750820668870214843801062801706870092046094676592490515155627755082414951208730734447097985894210812150379217769866727265347529501535283938418432957525043628440248071580041074095726578468040360854012131158172790885515562932199682193087860697828431685576754608827334184604879822748027137405779301520871847092901064012310143078693918626330013481456989261817932683573100397048139546851608824195276255137272898544076135297377161412299827999520198512219347785796551851520276830743692188293385702839794212182560486819314884718022405007220514194801248904404051930555631707556953238472608523801838843515732557761592964079640853288020652576926130125267272321394769407805906042182014025200832582952944926364798222249525264741224521047361514389225245804036569944366756489992375061350815534637918588414704108356485251751611157831656246687559342632196664926030021385461512168493972723713879666910142576665319971720124213533618287141953612281205397835642236467985013996436345909919952318013417239487326186440989943263749514764585487118182582178746146504104737005192211813373400848097656899568996268511887653651575198064148108352367733178297162937463187191486169886371348399886985874064043286041379635716259133684253545048982615178566692594357479211131020165986170890634798599029806692668389590514119237400863093395517184526324046087042837405238423154770939759999703899726167484540347492651808658537007073037774933130065461094266567627800070841)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [11419266592768549916612976165557217615032490518, 3407070924875061438760746752564, 11419244813367757771899824172063608570794220148, 421296577035810411263703235079739129764489309314082350996667505307, 20771049489404237756460245084740252, 421296577035810411263703213299008541607565482004079372912464501405, 2535598632220308253524911463070, 11419266602074200869546236809406403436155247264, 2015940299685796880376689648193859176546996468841055782283986699775171297485920929, 2535581705044936054729453869730, 144901105497323592586432953434038082214, 146232605400322586113184703578221845159, 2159189894479011140004385397417, 29856974740725743914825768951585450, 15543100271418910559562875717839777414295189534157944570450265416229921182337609439916, 851804308456918786179294436015, 664560148736860382539926464047240346296426591056075447, 32174977073492469226168, 1862055269945134949507258653369, 148226609653247774029852590385908161212, 1393953439065623301539838668838425278028482, 15543100271418910559562875516972521881920825272047493037779497430625749173484774628049, 456992261200419896807987922, 2535567196311643032720763525843, 29856974723800339790420785245887188, 30992789678529794556525480897125077, 17525844174799464983669766884170457, 9902707010299589232201730415498668104133384928, 7302519261623057190411338866891491, 1049896470389169703531149728484, 29856974740725743896811370441906917, 18956918471200479021700222156656656530574613222, 699386846634382456653707622271647832646218458003778152227370638060, 266540070129599432856499326616119581426, 1881862308359965754223705856755, 59768838006463713712885, 2535586541191152385455271713527, 3654495717120137964279579286264, 1188566313169704360854656064249, 11419342825324391159795911677888775946872167164, 93545962905586725034521519564195384708084106402561, 17688360972177268600057402129062658, 5709682299703729923327091353373306856221448963, 696982702600533133099077072948605171538696, 24339961197672090489566136931359497, 1393953442635882079590159767218168879389455, 20771614065016438365984082518547218, 29856974723799011120437723091213075, 29856974723799306268279130501192469, 19148892559433029966503385352117014, 1228110272006355867161353657111, 2208752234864608864964149386008, 59179190859610240555802, 489626615592457161813400347, 24502269994521022055307546924096284, 59768837944891062557469, 244588337076025290608459886472533023518, 127329077423463715303939077881146156445163804900389804818202616956693793574573294165039904, 20771524945437920341620992344890146, 2535586541191152385446680730404, 6277850114117872096987195021419483147360634448127877651239, 5709682297708589746509658564120864355028835117, 20771049489404237756460241326185262, 158213261923366617904213225703501481361621985303352, 3783299521305122754657777556282, 4169475150374980369451329952571, 1197918894166381925902983607718794446510909, 2139382853850210652909822810943, 24588919107531569350704816447883355021369330076480832728126524512605416700252174981956, 246086462363916463146715273955615911742456829634995267131178586120241354939210, 1208827866136931908512754277527544067267403, 3783298311050687153974434831181, 20771346653048008763575155416636239, 2178003884341876457071997795710076939672404, 170161549297591588630423411935105784661, 1393954771863897692098695390538689092033371, 1393921535321787573983422891570078608530270, 20771485312007652241940702932245343, 59179443065590373292897, 93546631764587201218268028649001897096929316739938, 9902717899333058656380080407982212407618181992, 9724148582267350799078674923978977392636730229, 93546632004184540334842781789227558886564625652605, 9724148582267350799081097202872813138297494440, 3451261559077358889072256723345465343803963069794226600854299852970946, 5787355738875033321469192389034194403477580961428447960015, 1897351107350941230418604763001598357779542589237509663072662166451564408526642175]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 620827946171402513832573109980982490515296426976493164140615564332501427255267923218409027454989062229011315943171168490041213967309766146647348398502553008864275352838125143596620639323743716001684640709396647679618164563412107705151474940109816068086304081066199043135936762031415840393951251939806633239028491663336212149958431883381042988715875033253189590448760703671461137387266424260890966060327693570998783805460753221181548268772011822667776278531998035360628155222151168977301208185082706252772003240320017149447710512555063755515795769641991772677353404224567463425209214057398585788327594390155350681893829520310053059546263220685376226202478751329569236914122936169976477539069463707721811997181782185091160828496187392399652958533719581145339684245602250309822344733028162418932110594409185133846254822597285637227297800559627442101674027945727336442293770896550757453068130976591745329108320262758691224063357169972768417186332632427767968547687112349383615586602195815645646308728812204411523862826896138997909210927469293360933277245647858565876897323744462017724239850376722754448873207649735647800630608640157463417812156424688469538753900303380532531184762054744201589467643037127340883282104040126915294771844265997088980483402706878789276766013151628241585224773108069522486002536792569834917698471769966255986221098842893655175241217879452649172741228162271605974981535772108143050752353746852473224164862377375500747568340657115796802874860946273528327696309813574990001639133345447887805094477786742465053512721031861455635381271481243124180611778349223563912725706989406856342973432867258870582329307654019289783486841828427390947646488976933693197617946299658452777130948451246734314243404973546188798318542058484243764149731043917214964748639358753550385392381629562314516013761883088920994662775635509725953251553213858261216044281020537257824938706119766448127858047894870848864974653647583437788888332427303295160293678350290021084075514969121610892385082066951837294648640523978281350737478176950500122035828442166674836456660180647282094728944675729657387327219303087496652639746867997476930021515018209181515067252460329159839585278496757723898720977074668626414225742701501555721671812643715556788394685531693671302726543984837071360382967517094345325589223534874463585587840562623812867613853668724497783129255336934205610376456326260811815577404237021258931037097549001431245976576743763151253414639816976136432017340917040579537449441286944254558558789903981953710188592837775189958932584357639111788749275328435645000020644863960765804831800325382490166404564126779683146983647784171675461106493822836374209719684501970945817265085714432177036329962165953978238768378521403290751716026629104657984922509318819983461177707522357246254366753326989560749370218810197729223284921209723617587498781530316616692842707770901884734628699822382317029937543828245398841050246118788593552817713727698790375595768765203317738880444233627635780752121932568512850344879814437412555147835549997145767312449236343342963376879273309651648316398421251449739251834397914566451880290954742752778260064)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [9813514917209708247262019879242373236284464136, 696982702600493519017819940782007959690253, 170161549297591588629378572422432431119, 47408595877395122737957459051274520483484613160471267568786449, 24346085496003353216839883709530415158039029221600644515965830459409318242403454852119, 17850382533080668709365656979250203, 17525586648210969206527534048222236, 2535569614457565388069080407069, 696982702600493519017820012839601997618207, 1188534881098448397303362100330, 144901105725115440444088661122376015055, 15543100271418910559562875717839777414294921925219549968148981271721740772164541750490, 277152800132335352597954314888699845852, 1034583358044331439259095924807168682630367, 1203383350213417173113876480505387862990048, 9813514917211655457619173582613642548553194724, 1187029856233965926918195737808061181205734, 1187047138469957002650700736120659651599598, 1043079802253014755769868925997411995893837780891491079345519307154879347895530592315795610872, 1393950783043758574679055985455597001383163, 3149776437497597065964296733410905254186811425090919347613479448541059021695130885, 24502269994521022055307546924195078, 421296577035840353780817705168194634529044747502965670196105977096, 36665527855710552197742495397138904678734684064837301075418789274370579721, 51427804813941700593713771154664138537070111272196659842129162, 51427804813941700593713771154664098920571002500798604720741644, 51427804813941700593713771154664138537071292728508505708567821, 51427804813941700593713771154664098913317447583110829672504590, 51427804813941700593713771154663980061400499354745879164361999, 51427804813941700593713771154664138517725527000711140167163152, 51427804813941700593713771154663940423138954060143496695815441, 51427804813941700593713771154663940371149093176547682185026834, 51427804813941700593713771154664079096603346965205097703546131, 51427804813941700593713771154664019675480575715149973430213908, 51427804813941700593713771154663940371149093176547682185223445, 51427804813941700593713771154663940430393394421546809802726678, 6277808204826867748256075580403317878589108180122296130839, 51427804813941700593713771154663940444901095363385050652220696, 6277808204826867748256075580403332385698655325296240893209, 6277808204826867748256075580403317878589000093731239238938, 51427804813941700593713771154663940437646654893895346488614171, 6277808204826867748256075580403313040228399692283222859036, 6277808204826867748256075580403313040229102258224213269789, 51427804813941700593713771154663940389283275690745287433166110, 421296577035810411264417054952661884687483710461351473962157514015, 20278503913713398118952299042474662260642940172502610068848752094470377071250678160672, 3451261559077358889072257481668829339358986131521617224155780002389281, 3451261559077358951938751258809704682305136014695096888528398948277538, 3451261559077358951938751258809704683603249860335908620773701335129379, 3451261559077358948945595905654027463511953683260279833527859443834148, 1222348914878115115476371352116924618094852963504820567721298046336508360996456389688026144038, 302173255588313909157399818934122655682958023167555415077935073961383198924071, 10947976638896917187030256112991025521170204972640021125348200925459611722636376201013114779606312, 300364004193980843603906522293361907090082906764002068548775509102873041837353, 6277808204826867748256075580403317878589108180122296130858, 3451261559077457058592496854836264016432346787214397106407141743828267, 28272734691961724019279927077646052103089098199558718201423403338294238508, 332930529291976023566785861828517061320566715129013848898205886538941769456941, 271415981884651794748013776041189930164877034069886741775990831100318080736558, 2727366895959867585059109780099212862642754605715094220570145270840142619063622959, 46493614653540315031049587745021388913054230333389659189757759300445576497, 666480773519902388773356232706881618458397308857290589942545849651, 666480773519902388773356232706881618458379174674776392338371714356, 332930529291976023566785861828517061320566714642236018410565688277816681700661, 19392321088756927326595239915035959, 127329077423463715303939077881146156445171113033073554124340890445729362217287253011864892, 2535588959633159482657773854013, 5274030676977536621504618869955908, 494460253628307528345886021, 17688360950410404732143796786830662, 666480773519902388773356232706881618498069427409246264632005107020, 17687845917783084742228982213909838, 79660314541385358840302869389897192797361343831381, 144901267756604052268621620673665310039, 20771524945420801150646432916839769, 170158871306356789605228182245944991067, 18012661590350009419754573004545374, 6277808188746335271340890613164805290954258548715611495779, 2535586541190215636732778650980, 1187046473855741189214484081234118221503846, 1034583355853385515835243902209332844698985, 15543100271418910559562875717913349175435034777879615170480631144151375927203517046123, 54641337575546847975648366001843421269021273923230269278920053, 170158871306351953901949723729246166390, 170160007675969104722397381766459694455, 332930529291976023566785861828517061320566715372541429147183933704544912678264, 24528922131245789387943265683427025409223029097638977929357301839549522677372554059129, 24588919107531569350704816447883355021369330076482159927812006286928818654981011152252, 11419168571503912855936881366103412486487940484, 671417287191866006899821140254553670013017635006147004222050934149, 231610242596550443165941174595256882539926869927636497334486344981201245576674, 246086462363988876999107623072001264256868142081225404763710332447837789756926, 302173255588313909157399818934122655699301546070987233585565101593277009501695]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 13752203697657360996707933706910568143593630256272288407907012281395517984064559755540385706168228377251048524095092655859926118395763961094663622059850333805985951817405926460803272730063077399318812423846477932647470069056321319350302906295274396687966962540765555065454267087283753587205730564403400688623493627569061897507475644531842287148939593604024977715890897164546583772462782564390987584085257723817215383196830474584749062571958078088330886400396232583172856433677639610382873852171011161126410736114813485182693879610183777399135846983459029144122294708002719205156953023757800237375792400062282192047542727014956250882096731178160134152088401646063067165953440365321794098109471805842951098506745853610076839112745824760251244651976308608336543630758177671735209285450355665526789579326525958946222590040492196555800482254384267234117165936265975915382274142929018484634737418171421810763351235131896150607259154009112748829486827832354170224470850736521028628827392043796182950895120220341299719206526386629695963506262582177740776056066547165477744091023926398161439078062843303056958203799415668394764263266853209637281876933280485862107870953300673122473056352255617800563406445443818698938415231993331854103631508622108808504547233645099203080480478671022016863882678507590674339128265313533450507785038317707008640036991501931685061232302039866228723068002077900129520144626078410466605446562773831392432406645433578773894085119388598310062466197025901848037159319763146350473901835040452411819435407895679574752586835276134516392186347061778298840222255759393544226896056954673354091889422259704978342663069630269107042049635952510182463863770266217639495494643018491320264557212167266825085536626334970087314214184631823961367885802364772832209371982008097096763553824776905972751258057031237614025958985123468139105033588490942558564905564413560483120596213506062989491329615418060554601002643598761216471133459653988951308028262201785890937026996122102830455805684234318790386210511425136984494706721927656851842353510675939661343347655420101032752974662238732250708704149715111788873052773344513012136696601583809604298864744011503703530901176958221498636012144950503186155523026271675672595668179071403653723098357024559414368594838296534149076006373053087340631368008119110905934896289877907943600734650477229116329855995175452187116136750027680016501477164142758760703412287350544851860466192879565381387949607284392685763629296061044910297518915646517088014027854949759478555024601760587544791293022116300627363205809676256606099654656974407573623285859166234400270557497746021725362276494623494033082855697425096852341523750439281257109480460239954725166028404908098261750439519590050814833148606856383795856964290536713133566638706901286781067990703994301217979391808914268797133128245804399192228603985860076257266899194576975693105108684272079736599555657515531502562100357002827792876389331708007169272730500706661754077043008303630471523547196493508455097154898074378091224394814001661150173908482139009718424962207260349345395924484336524952716450779765577165916622426386039576647856258759950113623957137312029101007355979073754173331448855738987546060640760175917908418899420822683148768428047075526808)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [170160007804748732013798904310731120223, 146230333740707396058781771553282203233, 421296577035840353780817705168194634697404592845777387582386872089, 9724148596891779706975147540482822558555316080, 6277808204826867748256075580403313039785677834514193751987, 2460581922357091070803202230627220743194169604990133669564501097697793378296831924, 421296577035810411263703224190703388294463320092079269305586851784, 11419321047252015516304307779883669893031927756, 11419266602073308146413231004138025264610025422, 2139379227073022200921264496591, 332930529291976023566785861828151685911233989156073973760432662826763722203091, 11419266592766278009395276458310126236190121940, 11419266594097940171633617773957554045755203546, 1187029856233767823863681823692195460030430, 9724148582269297950067899477282682830965874677, 4697613808744368022214152416111999597408881901201292412147871173801114474834432845427071394443628457788448767]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1443391686947180677198537237907398318046678260308183587358612364612887458602965981490417240504821084632157579435294397923872644878434278595591466855476461976974834851267774879266344165094676744974247728701679895015337415540537320480681494374701602834475250138346877148965090052648083312047833616113707024815981113309428719707601592865294652031234293783600693897369283501501812433740679165129178780656636671128215853058162228224701431388527751517718626979825420200777296827412362632193274371881799699850460402710498376121408748945113451645158301470448772147022468508796822042547693959446456578094326498910627058183789588089176759642760474976067705028663094597876977654523251967367102196314748492170286964331204327360801164107225520071002034616734765750649630421763332892145731716137613481302750741173190177904609267590409567718965948365276978268033444627354967761219201188635107005687408632986848742483295403296501067485938738189103072485326844157236935426667796358863360250475773982859221601247634450746301666308252215344454011633902525308746608966902100427309568435885648152739673591089381724797553716284235545705930623054428095476483063485475580046518860737531007606876783749460631391321386848607507204115111353596931936201831067792644197175247250101396231307686419342394894478182877368810248149075294920320338089409409019795175725655890566589090764291287125102690457880129211267942508929855920837770033281131229928349683063963581100781313791375733641555160488623702403565207602449801361885222377181975561498678305225560561695789037912412228978631687185452911742156440561784672219234739018021894653985711243343706467301102193135504741313629924041728938392411631019269754856469816089522433601609265490157050569615890445771903002063069161814242540341306164465145967961815585189190524905164193037890518847006365174384463243831512265911795780621279983898686288308477437814063306198689186385618527297349282727354858403405385102111187617495919753949997384109110247053241357478983413527121836198859635392955957327360915653756235821608045616277422831453078188451178830764385261166758893389646186997994495897761962106338752876372755794505330646418504036289833687209108775689502409027470967830518989330175318674013074644254472051555661920854926597152491916061322403484438188367954737472510875444457456960360722575441023247186649576634274212467820463465485136416399854018475293534311686679244809524798644551068379015336771209916424312933833177406031411287114952082986282152476203192836593084149257012482656511528757643053990375638114909074095153561977302333927378068104493030909099403893041279569728537972055838293324451017245698799825928080688786581809008928888689456068880178580582375286607434935548777394092281802748895992462815894447746772813924131081021658510300481422303290366899495175808818985959182860051217972978369214804036935179474976904708832267759116545731098241255488603732542979049937756467727783720353763725986942465760243184528159144)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [6277808204826867748256075580403313035653607162003254190365, 1187029858181275353129540942242758783672755, 6277808204826867748256075580403313040671121550052252230111, 421296577035810411263703235079739129576283737863798627689833210352, 421296577035810411264818446566896305031411042490225876336250495483, 17687845923831107464750938341515775]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 9898919693770934181391813654232165119168755557389347605436960949565763334468463771746320607585786645058086503770293115768919629627466363737296203273413446748145248255223546917771181950604367656383755065109336714810628861504185451294400991918022413287636825413047549916854092184048035548193924700963149534880250583208599842868466521763139539536449944140647105958915285924453819069220095937598866993553810199732278474769249405686630247875332281816561767197170386927071861905934341902123310691781510407898179297098907563113815544553943656755646656016603357073794648844012881269730963424204002627404598096494048235650852554299483992291468302760978883639746987913995351150954839600096085757435031606619152232006182927999757915633823928686178436318662619297454055292086438025834947670866946010699183923057209010226105611432594821879497254336247450067502382136816072661788781220580702701092109467490825336665817479243253424381728035403205439019692987757179744960211922450496703640769883562331966805572906793463149892263695361615000266652545804149724832094095917931262794282144460797431009431006077702611079885967113377608378013712272570959618603423795923279752888523500783986538567630456119999342012314988004736870717403998199611443262992722267784683134745513926715730732427372453985516435303037882425059699710985855625751911667885041279977425082526353302293236403119318863248082594245069488393160743195510967493512842657110039778122423707205726213557249994568577800099542543508123841195441695062773860828577614585797003855311593454836989338542458504841201092616011223285534845817411190201028119164287583554141586407237750404370148454509595049809899173586267912738218945019704463301297603797026453890905527518611049473296825159504771406156690648383739142386823602800022619675007007228043850696687799312273597505528477113003617340376707301321683933474705896976313682439254124708374475216455815152668820059202504901425648546965729561394578097444788377464659212948995750302284960733789812059533334250113789923793004853509285061505584521306385950961888035121230496389235404573584655238290176756594619412674888649458185852096501659025938081291718229845362585124685811942227116953331064342350251901895355319353088515576866687447591881337509500839190477036840911426533690184187239863056583855344481757262079569237525298079741049754296193720181812765843593575173159079062986434844159582712921746411880723430022482239610949431449561587976930684733327064343309011293229503099012123880903417268175486227454723493635638123755514862870581647767310029291001672953275546160158905707571077071806471585486489081937718225871446395353047998373016228831361741505904755256439973334541483047347294100790347343610733766055354112155258913622427783366273531211313665054618519050772020352052550265648465503802180564926326702725248027286070316)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [51427804813941700593806351884895145809545265618882022246982275, 6277808204826867748256076959745852856284321943030084674183, 6277808204826867748256077121985322644869119250209708974730, 766334009378279754425790743523339472597582811155407504, 766334009378279754425790476123451298297559468017984147, 51427804813942432682729618946879289997371428613908231076192916, 6277808204826867748256075580403336012475916010800160711317, 598959445987807126275663965731585131782814, 5095851216668506731603329554660011200350058647242203881252374599967391, 6277808204826867748256075580403336012919160286125964927648, 103360080281105837513754895482028696761869901106693204862011189550374467651490517602532312511337472674, 766334009378279754425790476123451298225501873980056229, 214861852547243552972106231570193077596817200230264611310002669423887416165989470777516713, 421296577035816408538170032597100190647822427683267762567858889387, 231610242596550443568362387345827873995891614283518395968268135853144631157424, 271415981884651794748013776041189930159432516199151728779018772421026844648114, 766334009378279754425790476123451298910049017340371643, 766334009378279754425790476123451741902122764011840193, 6277808204826867748256075823831875008959632169598836286164, 766334009378279754425790476123451298387631460565394135, 296745501405314712496919929011840409986004432866211469412189778327603754836847, 421296577035810411263703235081733296355972690993419478058666828726, 421296577035810411263703235081733296355969061706825137777944568805, 766334009378279754427494555061729041460574173000377319, 1360867361268860169342625658928762333095419624596614198752743084856267846248776762835008103403, 573439185637740223159937805792393222271085093437353588322943399610295209613026000383632529174877673137143, 110356576258578877251461620566879664731117569975289, 309521907561303985726858234, 766334009378279754427981332892216681550748907031241727]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 41321398976355922673307897333512226045837278827724345265444226073694710062189572463452953477843148200508946180136820809682889036478939130848839950530357303250859336331404698136465824773969013189846980991403301951171127903234164600269139056365166725084167261610912340420069400370713951101505068198787400101480299058318243790850879986431386809948305566359303554054252693615587204868479324998483230166942463543369152195337808582859055522204932090197701067994611529560839914551263577434956287930771094343400223317558643158409051482497214037027801200656053515404814983164763700735604586330277936182268340301093168606154855256447700520056738827873980728385491242676243533306492522395172305885075094086472577293701946840196467176085646818741427117749351631890770037536181327549507010801185915535997308821734029213044822270688693699255378699602665843390767475858615482107443545486220381628829277342825504430170330888062843337909392615299532876104975072862268457984120048092633284311780224779403229980258554601599361996344228041868714088751090168990985370501604000763998489816582736468212701458716210087671978470907719479822415055849876254686655387651138940176146773066657614924230234175076480603133580026674635239139148992615515333980715522278428292006237463090233268715240751405454794677439755005695902656610963290600110455725535113857913862197447840517412511572737110797584173733343119473504091563765460997005880761904820660404202589531180804537895308823997679438792698150353399864352874962197450491845346856705785961842919208311168198610069292963387326343116649270723076989129662802845608306531980877751964313752324411667228018742134941279034387367724871734983228176446039046346084546968197092912518342946200374663425115469193807871125415435858923711522889349452678985487099384188305130335589335384221470243150870156829499502549106863920907289279952537792244332014125899685443161400641428370446631200314028707011999871908301870673424950026959194582187457039680265881934751128094069161134372146022496803865972666986197422582383656050898101829167612312500759216525640647566972903598033472119951379362159363580925816354586819552501382581960511493643843515320207130429533199075942303715713621427564628227146497788435653060966503104183028639698149856569423173293036380575335146795744744075856124046403494672230464449754958522748061716712783227534693444335266507565417200822382835875222022959991389740262142350861861923993789906020037230740293656722178400195700086367341338044289921811922456192682000765772337732860410739832138894226252991250217148075837501522921197203921443059936487024452885701703853916098555332798083084420951144411049124568526616635966167074120350106382706400737273677344470424750978484468284744708924332354199922035504485875955130699981685245297059110275807884825908615714957477478568913377172533098985075509684129304549992834449593680576859099477372975330974655545243925876977574400118514414029400906434253)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [93546632004184540335179501479913488530926939678192]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 497 s10 9216 (Replay.Compact.unpack 497 9216 11396888038625545359764172096277545989565502887925518732157853145050640375140879578024219531749087295161014548626703562579996338266199187353669173115230354177211465688203915504800530825370686179052909229226183188784153116120935493486947532589149190197066212618003219528048321360933504576605211876511264349030177664281677397336580293108250660091380060910115394948181063867391661128399215275978496605218063317265889378376842073216762866978555167553209782320744843186205791336666126386670501302741319748079984459692905704280133624083881430936926394264980947651276798467745528315745104493677351948278182008330129662819047185078334237300627486969349455375538482640414089318796367630392963239669497155405034831314642779657087796517661926982916047508664561760688137272692306341868796179745101050830960431019958454950555760500405812543299445140580693774965676937299257653723911522111438369869173648559078517420608310481749647407949863501113838247830755982724364855045070594688493865485223802922132318520112682128371162107925686194290248795442122382196010656568181882142180325114117896059139579143580720284177409828446772722822559521841838108484866764915997038510768312488947577356403996857064557431838183273730941128586140101209918836315859124811985866931536525056178544670852659788722324165469608209326995405778579874521852808692953515790467786377985644677157202791071859862278340039541219548964844709521740625793126162163570427113021775469151254273701847789334598919800204132396397761966512773031354625315999422652577110846297581099364946906205654291314828657559114617862549424977580675086071376435368226543964976696684316108077779097827819928928654993466122133107166268222182219864952093693957128888240977862985575175823958263618561861898267655266254676595896528582996717295772374270884168861431778036629027694888557370143547861642682826993414167483640364075151027190786327916087321756894730636764543933414439693051364836859884075581707851631559963787674644980779620268592638061787537641579727166072389859374442050443222518497053110319123445489218777224014395718368186072969260691006030338637369980067621671905465496400941494986208526985444843681184310085655975903410165588334989968645516330759640400634449071543884254503315113240988941054997125643775899695482439551140906798680502808280651858223743379516280435025449165562248981529589954147146500106957193092755115356376905243154145265655502985291152258966020299816793444818750660852242966517921434527068178671113688566538727224883689866779642240394172573381381959701640815211379654514546844550365676709734354247586110890500985048565737606860993309484530787036200464788167050118345781845341299834954407838178509146706799895949420391305532791657611857)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert000356.Roots f) : Sat f 115792206567425340030221919006252407858530594696861082391507546213002430644224 := by
  have h := (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))) 9712
  rw [show get s11 9712 = 115792206567425340030221919006252407858530594696861082391507546213002430644224 by decide +kernel] at h
  exact h
end Public000356
open Q7.Orbit000356
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  have ord : Good z := ⟨inj,adj⟩
  have h := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  obtain ⟨i,hit,ok⟩ := Public000356.last (assign z) (Cert000356.link (h.model cut))
  have bit0 : assign z 116 = false := by
    have eq : assign z 116 = true ↔ Seen z 51 1 := cell (x:=51) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h0.mp (eq.mp u))
  have bit1 : assign z 118 = false := by
    have eq : assign z 118 = true ↔ Seen z 53 1 := cell (x:=53) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h1.mp (eq.mp u))
  have bit2 : assign z 109 = false := by
    have eq : assign z 109 = true ↔ Seen z 44 1 := cell (x:=44) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h2.mp (eq.mp u))
  have bit3 : assign z 94 = false := by
    have eq : assign z 94 = true ↔ Seen z 29 1 := cell (x:=29) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have bit4 : assign z 80 = false := by
    have eq : assign z 80 = true ↔ Seen z 15 1 := cell (x:=15) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 60 = false := by
    have eq : assign z 60 = true ↔ Seen z 59 0 := cell (x:=59) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 128 = false := by
    have eq : assign z 128 = true ↔ Seen z 63 1 := cell (x:=63) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 15 = false := by
    have eq : assign z 15 = true ↔ Seen z 14 0 := cell (x:=14) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have bit8 : assign z 46 = true := by
    have eq : assign z 46 = true ↔ Seen z 45 0 := cell (x:=45) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 62 = false := by
    have eq : assign z 62 = true ↔ Seen z 61 0 := cell (x:=61) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have bit10 : assign z 14 = false := by
    have eq : assign z 14 = true ↔ Seen z 13 0 := cell (x:=13) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h10.mp (eq.mp u))
  have bit11 : assign z 12 = false := by
    have eq : assign z 12 = true ↔ Seen z 11 0 := cell (x:=11) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have choices : ∀ i : Nat, (115792206567425340030221919006252407858530594696861082391507546213002430644224 : Nat).testBit i → i=24 ∨ i=28 ∨ i=30 ∨ i=93 ∨ i=120 ∨ i=124 ∨ i=160 ∨ i=188 ∨ i=218 ∨ i=232 ∨ i=236 ∨ i=256 := by
    intro k hk
    have bound : k < 258 := by
      by_contra! e
      have lt : (115792206567425340030221919006252407858530594696861082391507546213002430644224 : Nat) < 2^k := lt_of_lt_of_le (show (115792206567425340030221919006252407858530594696861082391507546213002430644224 : Nat)<2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 258, (115792206567425340030221919006252407858530594696861082391507546213002430644224 : Nat).testBit i.val → i.val=24 ∨ i.val=28 ∨ i.val=30 ∨ i.val=93 ∨ i.val=120 ∨ i.val=124 ∨ i.val=160 ∨ i.val=188 ∨ i.val=218 ∨ i.val=232 ∨ i.val=236 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit11,bit10,bit7,bit8,bit5,bit9,bit4,bit3,bit2,bit0,bit1,bit6] at ok

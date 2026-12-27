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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 738254851))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 9329221763) (leaf 9329238147)))) (.fork (.fork (.fork (leaf 58638879653990817760051331) (leaf 1089541)) (.fork (leaf 7147429601283) (leaf 11545744547843))) (.fork (.fork (leaf 20341837570051) (leaf 37934023614467)) (.fork (leaf 20342374440963) (leaf 37934560485379))))) (.fork (.fork (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555))) (.fork (.fork (leaf 108311090339971) (leaf 81923079708803)) (.fork (leaf 90719172731011) (leaf 1105927)))) (.fork (.fork (.fork (leaf 8246941245443) (leaf 12644987756547)) (.fork (leaf 39033266823171) (leaf 12645390409731))) (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 21442020302851) (leaf 39034206347267))))))
def RootsLLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLLLL {f : Assignment} (m : Model f) : RootsLLLLL f :=
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)), ⟨(m.pinC 0 1 (by decide)), (m.upC 0 0 [2, 4] (by decide))⟩⟩, ⟨⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)), (m.upC 0 1 [1, 2] (by decide))⟩, ⟨(m.upC 0 1 [1, 4] (by decide)), (m.upC 0 1 [2, 4] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)), (m.sepC 1 (by decide))⟩, ⟨(m.upC 1 0 [0, 3, 5] (by decide)), (m.upC 1 0 [0, 5, 9] (by decide))⟩⟩, ⟨⟨(m.upC 1 0 [0, 5, 17] (by decide)), (m.upC 1 0 [0, 5, 33] (by decide))⟩, ⟨(m.upC 1 0 [0, 9, 17] (by decide)), (m.upC 1 0 [0, 9, 33] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 1 1 [0, 3, 5] (by decide)), ⟨(m.upC 1 1 [0, 3, 9] (by decide)), (m.upC 1 1 [0, 3, 17] (by decide))⟩⟩, ⟨⟨(m.upC 1 1 [0, 3, 33] (by decide)), (m.upC 1 1 [0, 5, 9] (by decide))⟩, ⟨(m.upC 1 1 [0, 5, 17] (by decide)), (m.sepC 2 (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 2 0 [3, 0, 6] (by decide)), (m.upC 2 0 [3, 0, 10] (by decide))⟩, ⟨(m.upC 2 0 [3, 0, 34] (by decide)), (m.upC 2 0 [0, 6, 10] (by decide))⟩⟩, ⟨⟨(m.upC 2 0 [0, 6, 18] (by decide)), (m.upC 2 0 [0, 6, 34] (by decide))⟩, ⟨(m.upC 2 0 [0, 10, 18] (by decide)), (m.upC 2 0 [0, 10, 34] (by decide))⟩⟩⟩⟩⟩
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 39035280089091) (.fork (leaf 78624276406403) (leaf 83022322917507))) (.fork (.fork (leaf 91818415939715) (leaf 109410601984131)) (.fork (leaf 91818818592899) (leaf 91819355463811)))) (.fork (.fork (.fork (leaf 109411541508227) (leaf 7305658333200028598407)) (.fork (leaf 1122313) (leaf 13745036271623))) (.fork (.fork (leaf 22541129293831) (leaf 40133315338247)) (.fork (leaf 22541666164743) (leaf 13745036271621))))) (.fork (.fork (.fork (.fork (leaf 22541129293829) (leaf 40133315338245)) (.fork (leaf 22541666164741) (leaf 40133852209157))) (.fork (.fork (leaf 22541666230281) (leaf 40133852274697)) (.fork (leaf 40134926016521) (leaf 40134926082057)))) (.fork (.fork (.fork (leaf 92918464454791) (leaf 110510650499207)) (.fork (leaf 110512261111943) (leaf 92918464454789))) (.fork (.fork (leaf 110510650499205) (leaf 110512261111941)) (.fork (leaf 110512261177481) (leaf 7379382255801213173892))))))
def RootsLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLLLR {f : Assignment} (m : Model f) : RootsLLLLR f :=
  ⟨⟨⟨⟨(m.upC 2 0 [0, 18, 34] (by decide)), ⟨(m.upC 2 1 [3, 0, 6] (by decide)), (m.upC 2 1 [3, 0, 10] (by decide))⟩⟩, ⟨⟨(m.upC 2 1 [3, 0, 18] (by decide)), (m.upC 2 1 [3, 0, 34] (by decide))⟩, ⟨(m.upC 2 1 [0, 6, 18] (by decide)), (m.upC 2 1 [0, 10, 18] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)), (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))⟩, ⟨(m.sepC 3 (by decide)), (m.upC 3 0 [2, 7, 11] (by decide))⟩⟩, ⟨⟨(m.upC 3 0 [2, 7, 19] (by decide)), (m.upC 3 0 [2, 7, 35] (by decide))⟩, ⟨(m.upC 3 0 [2, 11, 19] (by decide)), (m.upC 3 0 [1, 7, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 3 0 [1, 7, 19] (by decide)), (m.upC 3 0 [1, 7, 35] (by decide))⟩, ⟨(m.upC 3 0 [1, 11, 19] (by decide)), (m.upC 3 0 [1, 11, 35] (by decide))⟩⟩, ⟨⟨(m.upC 3 0 [7, 11, 19] (by decide)), (m.upC 3 0 [7, 11, 35] (by decide))⟩, ⟨(m.upC 3 0 [7, 19, 35] (by decide)), (m.upC 3 0 [11, 19, 35] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 3 1 [2, 7, 19] (by decide)), (m.upC 3 1 [2, 7, 35] (by decide))⟩, ⟨(m.upC 3 1 [2, 19, 35] (by decide)), (m.upC 3 1 [1, 7, 19] (by decide))⟩⟩, ⟨⟨(m.upC 3 1 [1, 7, 35] (by decide)), (m.upC 3 1 [1, 19, 35] (by decide))⟩, ⟨(m.upC 3 1 [7, 19, 35] (by decide)), (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))⟩⟩⟩⟩⟩
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def RootsLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLLL {f : Assignment} (m : Model f) : RootsLLLL f :=
  ⟨linkLLLLL m, linkLLLLR m⟩
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7379454317793297612932) (.fork (leaf 1138699) (leaf 8247209713667))) (.fork (.fork (leaf 23640372502531) (leaf 41232558546947)) (.fork (leaf 23640506720259) (leaf 41232692764675)))) (.fork (.fork (.fork (leaf 41234571812867) (leaf 94017707663491)) (.fork (leaf 111610027925635) (leaf 94018647187587))) (.fork (.fork (leaf 1155085) (leaf 24740152582155)) (.fork (leaf 42332338626571) (leaf 42334217674763))))) (.fork (.fork (.fork (.fork (leaf 24740152582149) (leaf 42332338626565)) (.fork (leaf 42334217707533) (leaf 42334217674757))) (.fork (.fork (leaf 81000834017453136196747268) (leaf 86321394720907)) (.fork (leaf 95117487743115) (leaf 112709673787531)))) (.fork (.fork (.fork (leaf 95118293049483) (leaf 112710479093899)) (.fork (leaf 112711552835723) (leaf 86321394720901))) (.fork (.fork (leaf 95117487743109) (leaf 112709673787525)) (.fork (leaf 95118293082253) (leaf 112710479126669))))))
def RootsLLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLLRL {f : Assignment} (m : Model f) : RootsLLLRL f :=
  ⟨⟨⟨⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)), ⟨(m.sepC 4 (by decide)), (m.upC 4 0 [5, 6, 0] (by decide))⟩⟩, ⟨⟨(m.upC 4 0 [5, 0, 20] (by decide)), (m.upC 4 0 [5, 0, 36] (by decide))⟩, ⟨(m.upC 4 0 [6, 0, 20] (by decide)), (m.upC 4 0 [6, 0, 36] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 4 0 [0, 20, 36] (by decide)), (m.upC 4 1 [5, 0, 20] (by decide))⟩, ⟨(m.upC 4 1 [6, 0, 36] (by decide)), (m.upC 4 1 [0, 12, 20] (by decide))⟩⟩, ⟨⟨(m.sepC 5 (by decide)), (m.upC 5 0 [4, 7, 21] (by decide))⟩, ⟨(m.upC 5 0 [4, 7, 37] (by decide)), (m.upC 5 0 [4, 21, 37] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 5 0 [7, 1, 21] (by decide)), (m.upC 5 0 [7, 1, 37] (by decide))⟩, ⟨(m.upC 5 0 [7, 21, 37] (by decide)), (m.upC 5 0 [1, 21, 37] (by decide))⟩⟩, ⟨⟨(m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)), (m.upC 5 1 [4, 7, 13] (by decide))⟩, ⟨(m.upC 5 1 [4, 7, 21] (by decide)), (m.upC 5 1 [4, 7, 37] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 5 1 [4, 13, 21] (by decide)), (m.upC 5 1 [4, 13, 37] (by decide))⟩, ⟨(m.upC 5 1 [4, 21, 37] (by decide)), (m.upC 5 1 [7, 1, 13] (by decide))⟩⟩, ⟨⟨(m.upC 5 1 [7, 1, 21] (by decide)), (m.upC 5 1 [7, 1, 37] (by decide))⟩, ⟨(m.upC 5 1 [7, 13, 21] (by decide)), (m.upC 5 1 [7, 13, 37] (by decide))⟩⟩⟩⟩⟩
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 112711552868493) (.fork (leaf 95118293049477) (leaf 112710479093893))) (.fork (.fork (leaf 112711552835717) (leaf 112711552966797)) (.fork (leaf 7527046280383705464964) (leaf 1171471)))) (.fork (.fork (.fork (leaf 25839664226315) (leaf 43431850270731)) (.fork (leaf 25839664226311) (leaf 43431850270727))) (.fork (.fork (leaf 43433863553039) (leaf 43433863536651)) (.fork (leaf 43433863536647) (leaf 81605370651179753903570950))))) (.fork (.fork (.fork (.fork (leaf 81605370723245044522893318) (leaf 87420906365067)) (.fork (leaf 96216999387275) (leaf 113809185431691))) (.fork (.fork (leaf 87420906365063) (leaf 96216999387271)) (.fork (leaf 113809185431687) (leaf 96217938927759)))) (.fork (.fork (.fork (leaf 113810124972175) (leaf 113811198713999)) (.fork (leaf 96217938911371) (leaf 113810124955787))) (.fork (.fork (leaf 96217938911367) (leaf 113810124955783)) (.fork (leaf 113811198697607) (leaf 113811198828687))))))
def RootsLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLLRR {f : Assignment} (m : Model f) : RootsLLLRR f :=
  ⟨⟨⟨⟨(m.upC 5 1 [7, 21, 37] (by decide)), ⟨(m.upC 5 1 [1, 13, 21] (by decide)), (m.upC 5 1 [1, 13, 37] (by decide))⟩⟩, ⟨⟨(m.upC 5 1 [1, 21, 37] (by decide)), (m.upC 5 1 [13, 21, 37] (by decide))⟩, ⟨(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)), (m.sepC 6 (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 6 0 [7, 4, 22] (by decide)), (m.upC 6 0 [7, 4, 38] (by decide))⟩, ⟨(m.upC 6 0 [7, 2, 22] (by decide)), (m.upC 6 0 [7, 2, 38] (by decide))⟩⟩, ⟨⟨(m.upC 6 0 [7, 22, 38] (by decide)), (m.upC 6 0 [4, 22, 38] (by decide))⟩, ⟨(m.upC 6 0 [2, 22, 38] (by decide)), (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)), (m.upC 6 1 [7, 4, 14] (by decide))⟩, ⟨(m.upC 6 1 [7, 4, 22] (by decide)), (m.upC 6 1 [7, 4, 38] (by decide))⟩⟩, ⟨⟨(m.upC 6 1 [7, 2, 14] (by decide)), (m.upC 6 1 [7, 2, 22] (by decide))⟩, ⟨(m.upC 6 1 [7, 2, 38] (by decide)), (m.upC 6 1 [7, 14, 22] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 6 1 [7, 14, 38] (by decide)), (m.upC 6 1 [7, 22, 38] (by decide))⟩, ⟨(m.upC 6 1 [4, 14, 22] (by decide)), (m.upC 6 1 [4, 14, 38] (by decide))⟩⟩, ⟨⟨(m.upC 6 1 [2, 14, 22] (by decide)), (m.upC 6 1 [2, 14, 38] (by decide))⟩, ⟨(m.upC 6 1 [2, 22, 38] (by decide)), (m.upC 6 1 [14, 22, 38] (by decide))⟩⟩⟩⟩⟩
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
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1187857) (.fork (leaf 9346855575561) (leaf 82209907356971112272592904))) (.fork (.fork (leaf 82209907429028706310520840) (leaf 82209907429036952849072140)) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)))) (.fork (.fork (.fork (leaf 114908697059465) (leaf 97316510998665)) (.fork (leaf 114910844559501) (leaf 6493974569610265067656))) (.fork (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016)) (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312))))) (.fork (.fork (.fork (leaf 7674638256168252833928) (.fork (leaf 1220629) (leaf 29138736029701))) (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 83418980840616371454885892) (leaf 117108525670533)))) (.fork (.fork (.fork (leaf 7822230218758660702340) (leaf 1237015)) (.fork (leaf 30238247673863) (leaf 47830433718279))) (.fork (.fork (leaf 47832447000599) (leaf 84023517546408279781031942)) (.fork (leaf 100615985488007) (leaf 118209782210711))))))
def RootsLLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLRLL {f : Assignment} (m : Model f) : RootsLLRLL f :=
  ⟨⟨⟨⟨(m.sepC 7 (by decide)), ⟨(m.upC 7 0 [6, 5, 3] (by decide)), (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))⟩⟩, ⟨⟨(m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)), (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩, ⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)), (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 7 1 [6, 3, 39] (by decide)), (m.upC 7 1 [5, 3, 23] (by decide))⟩, ⟨(m.upC 7 1 [5, 23, 39] (by decide)), (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩⟩, ⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)), (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩, ⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)), (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)), ⟨(m.sepC 9 (by decide)), (m.upC 9 0 [11, 1, 25] (by decide))⟩⟩, ⟨⟨(m.upC 9 0 [11, 1, 41] (by decide)), (m.upC 9 0 [11, 25, 41] (by decide))⟩, ⟨(m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)), (m.upC 9 1 [13, 1, 41] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)), (m.sepC 10 (by decide))⟩, ⟨(m.upC 10 0 [11, 2, 26] (by decide)), (m.upC 10 0 [11, 2, 42] (by decide))⟩⟩, ⟨⟨(m.upC 10 0 [11, 26, 42] (by decide)), (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))⟩, ⟨(m.upC 10 1 [14, 2, 26] (by decide)), (m.upC 10 1 [14, 26, 42] (by decide))⟩⟩⟩⟩⟩
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7896026202252887867526) (.fork (leaf 1253401) (leaf 48929945329673))) (.fork (.fork (leaf 48932092846089) (leaf 84626873552489231146975240)) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)))) (.fork (.fork (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (leaf 87421711769739))) (.fork (.fork (leaf 102815008792731) (leaf 102815008776331)) (.fork (leaf 6936696433977169445004) (leaf 8117288054694580748428))))) (.fork (.fork (.fork (.fork (leaf 8117414157133615939732) (leaf 8117414157133615939724)) (.fork (leaf 8117414155484147122316) (leaf 8117414157133615890572))) (.fork (.fork (leaf 7010483411371519295630) (leaf 8191210140627843104918)) (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142)))) (.fork (.fork (.fork (leaf 35736342700049) (leaf 53328528744465)) (.fork (leaf 53330676293657) (leaf 53330676293649))) (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (leaf 55528894341157))))))
def RootsLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLRLR {f : Assignment} (m : Model f) : RootsLLRLR f :=
  ⟨⟨⟨⟨(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)), ⟨(m.sepC 11 (by decide)), (m.upC 11 0 [9, 3, 43] (by decide))⟩⟩, ⟨⟨(m.upC 11 0 [3, 27, 43] (by decide)), (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩, ⟨(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)), (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)), (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩, ⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)), (m.upC 12 1 [13, 14, 4] (by decide))⟩⟩, ⟨⟨(m.upC 12 1 [13, 14, 28] (by decide)), (m.upC 12 1 [14, 4, 28] (by decide))⟩, ⟨(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide)), (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide)), (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))⟩, ⟨(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide)), (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩⟩, ⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)), (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩, ⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)), (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 15 0 [11, 7, 31] (by decide)), (m.upC 15 0 [11, 7, 47] (by decide))⟩, ⟨(m.upC 15 0 [11, 31, 47] (by decide)), (m.upC 15 0 [7, 31, 47] (by decide))⟩⟩, ⟨⟨(m.upC 17 0 [19, 21, 25] (by decide)), (m.upC 17 0 [19, 21, 1] (by decide))⟩, ⟨(m.upC 17 0 [19, 21, 49] (by decide)), (m.upC 17 0 [21, 25, 49] (by decide))⟩⟩⟩⟩⟩
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def RootsLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLRL {f : Assignment} (m : Model f) : RootsLLRL f :=
  ⟨linkLLRLL m, linkLLRLR m⟩
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 55528357404677) (.fork (leaf 88255274414891845003001860) (leaf 88255274414894044026257412))) (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (leaf 125906229469349)))) (.fork (.fork (.fork (leaf 125906229502117) (leaf 8412526037914533249156)) (.fork (leaf 8412526040113556504708) (leaf 1368103))) (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 56628003282983) (leaf 88859811120682653817520134))))) (.fork (.fork (.fork (.fork (leaf 88859811120685952352403462) (leaf 100617059377319)) (.fork (leaf 96218610196615) (leaf 127005338443943))) (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (leaf 127005875364007)))) (.fork (.fork (.fork (leaf 127005338427527) (leaf 127005875298439)) (.fork (leaf 8486322021408760414342) (leaf 8486322024707295297670))) (.fork (.fork (leaf 1384489) (leaf 31338833174565)) (.fork (leaf 22542605918217) (leaf 57727112241189))))))
def RootsLLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLRRL {f : Assignment} (m : Model f) : RootsLLRRL f :=
  ⟨⟨⟨⟨(m.upC 17 0 [21, 1, 49] (by decide)), ⟨(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)), (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))⟩⟩, ⟨⟨(m.upC 17 1 [19, 21, 25] (by decide)), (m.upC 17 1 [19, 21, 1] (by decide))⟩, ⟨(m.upC 17 1 [19, 21, 49] (by decide)), (m.upC 17 1 [19, 25, 49] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 17 1 [21, 25, 49] (by decide)), (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))⟩, ⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)), (m.sepC 18 (by decide))⟩⟩, ⟨⟨(m.upC 18 0 [19, 22, 26] (by decide)), (m.upC 18 0 [19, 22, 2] (by decide))⟩, ⟨(m.upC 18 0 [19, 22, 50] (by decide)), (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)), (m.upC 18 1 [19, 22, 26] (by decide))⟩, ⟨(m.upC 18 1 [19, 22, 2] (by decide)), (m.upC 18 1 [19, 22, 50] (by decide))⟩⟩, ⟨⟨(m.upC 18 1 [19, 26, 2] (by decide)), (m.upC 18 1 [19, 26, 50] (by decide))⟩, ⟨(m.upC 18 1 [19, 2, 50] (by decide)), (m.upC 18 1 [22, 26, 50] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 18 1 [22, 2, 50] (by decide)), (m.upC 18 1 [26, 2, 50] (by decide))⟩, ⟨(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)), (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))⟩⟩, ⟨⟨(m.sepC 19 (by decide)), (m.upC 19 0 [18, 17, 27] (by decide))⟩, ⟨(m.upC 19 0 [18, 17, 3] (by decide)), (m.upC 19 0 [18, 17, 51] (by decide))⟩⟩⟩⟩⟩
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 57727112241161) (.fork (leaf 57728185999397) (leaf 89462576903014139050622984))) (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (leaf 92919941079177)))) (.fork (.fork (.fork (leaf 101716705222821) (leaf 101716168319113)) (.fork (leaf 101716705222793) (leaf 8560118009301034123428))) (.fork (.fork (leaf 8560081976655523119240) (leaf 8560118005452542083208)) (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016))))) (.fork (.fork (.fork (.fork (leaf 1400875) (leaf 32438747504683)) (.fork (leaf 25841543503883) (leaf 58827026571307))) (.fork (.fork (leaf 58826892337163) (leaf 102816082665643)) (.fork (leaf 96218878664843) (leaf 129204361732267)))) (.fork (.fork (.fork (leaf 129205167038635) (leaf 129205167055019)) (.fork (leaf 8633913990596238000266) (leaf 8633913991695749628042))) (.fork (.fork (leaf 1417261) (leaf 33538124898341)) (.fork (leaf 59926403964965) (leaf 33538124898317))))))
def RootsLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLRRR {f : Assignment} (m : Model f) : RootsLLRRR f :=
  ⟨⟨⟨⟨(m.upC 19 0 [18, 3, 51] (by decide)), ⟨(m.upC 19 0 [17, 27, 51] (by decide)), (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩⟩, ⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)), (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩, ⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)), (m.upC 19 1 [18, 17, 3] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 19 1 [17, 23, 27] (by decide)), (m.upC 19 1 [17, 27, 3] (by decide))⟩, ⟨(m.upC 19 1 [23, 27, 3] (by decide)), (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩⟩, ⟨⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)), (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩, ⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)), (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 20 (by decide)), (m.upC 20 0 [21, 22, 28] (by decide))⟩, ⟨(m.upC 20 0 [21, 22, 4] (by decide)), (m.upC 20 0 [21, 22, 52] (by decide))⟩⟩, ⟨⟨(m.upC 20 0 [21, 4, 52] (by decide)), (m.upC 20 1 [21, 22, 28] (by decide))⟩, ⟨(m.upC 20 1 [21, 22, 4] (by decide)), (m.upC 20 1 [21, 22, 52] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 20 1 [21, 28, 52] (by decide)), (m.upC 20 1 [22, 28, 52] (by decide))⟩, ⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)), (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩⟩, ⟨⟨(m.sepC 21 (by decide)), (m.upC 21 0 [20, 17, 29] (by decide))⟩, ⟨(m.upC 21 0 [20, 17, 53] (by decide)), (m.upC 21 0 [20, 29, 5] (by decide))⟩⟩⟩⟩⟩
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
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 59926403964941) (.fork (leaf 26941055082509) (leaf 33538124849165))) (.fork (.fork (leaf 59926403915789) (leaf 59927477723149)) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)))) (.fork (.fork (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238059478307602444) (leaf 97318390292621))) (.fork (.fork (leaf 95119232770189) (leaf 6936768500368374268044)) (.fork (leaf 8707709976289488486564) (leaf 8707655931444491223180))))) (.fork (.fork (.fork (leaf 8707709976289488486540) (.fork (leaf 8707709976289488437388) (leaf 1433647))) (.fork (.fork (leaf 34637770743847) (leaf 34637770711055)) (.fork (leaf 61027123585063) (leaf 61027123585039)))) (.fork (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))) (.fork (.fork (leaf 97318524510375) (leaf 97318524510351)) (.fork (leaf 131403519221931) (leaf 97318524477583))))))
def RootsLRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRLLL {f : Assignment} (m : Model f) : RootsLRLLL f :=
  ⟨⟨⟨⟨(m.upC 21 0 [20, 5, 53] (by decide)), ⟨(m.upC 21 0 [23, 17, 5] (by decide)), (m.upC 21 0 [17, 29, 5] (by decide))⟩⟩, ⟨⟨(m.upC 21 0 [17, 5, 53] (by decide)), (m.upC 21 0 [29, 5, 53] (by decide))⟩, ⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)), (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)), (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩, ⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)), (m.upC 21 1 [20, 23, 5] (by decide))⟩⟩, ⟨⟨(m.upC 21 1 [20, 17, 5] (by decide)), (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩, ⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)), (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)), ⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)), (m.sepC 22 (by decide))⟩⟩, ⟨⟨(m.upC 22 0 [20, 18, 30] (by decide)), (m.upC 22 0 [18, 30, 6] (by decide))⟩, ⟨(m.upC 22 0 [18, 30, 54] (by decide)), (m.upC 22 0 [30, 6, 54] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)), (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩, ⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)), (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩⟩, ⟨⟨(m.upC 22 1 [23, 20, 18] (by decide)), (m.upC 22 1 [23, 20, 6] (by decide))⟩, ⟨(m.upC 22 1 [23, 20, 54] (by decide)), (m.upC 22 1 [23, 18, 6] (by decide))⟩⟩⟩⟩⟩
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 131403519221903) (.fork (leaf 131403384971431) (leaf 131404458746023))) (.fork (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750)) (.fork (leaf 8781442908838841073806) (leaf 8781505959783715651726)))) (.fork (.fork (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750)) (.fork (leaf 1450033) (leaf 26941189365801))) (.fork (.fork (leaf 35737416622125) (leaf 26941189365777)) (.fork (leaf 62125695688749) (leaf 35737416622121))))) (.fork (.fork (.fork (.fork (leaf 26941189333009) (leaf 62125695688745)) (.fork (leaf 35737416622097) (leaf 62126769446959))) (.fork (.fork (leaf 62125695688721) (leaf 35737416605737)) (.fork (leaf 26941055115281) (leaf 62125695672361)))) (.fork (.fork (.fork (leaf 35737416605713) (leaf 62126769446957)) (.fork (leaf 62125695672337) (leaf 35737416572945))) (.fork (.fork (leaf 62126769446953) (leaf 62125695639569)) (.fork (leaf 62126769446929) (leaf 97318524526761))))))
def RootsLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRLLR {f : Assignment} (m : Model f) : RootsLRLLR f :=
  ⟨⟨⟨⟨(m.upC 22 1 [23, 6, 54] (by decide)), ⟨(m.upC 22 1 [20, 18, 54] (by decide)), (m.upC 22 1 [18, 30, 54] (by decide))⟩⟩, ⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)), (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩, ⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)), (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)), (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩, ⟨(m.sepC 23 (by decide)), (m.upC 23 0 [22, 21, 19] (by decide))⟩⟩, ⟨⟨(m.upC 23 0 [22, 21, 31] (by decide)), (m.upC 23 0 [22, 21, 7] (by decide))⟩, ⟨(m.upC 23 0 [22, 21, 55] (by decide)), (m.upC 23 0 [22, 19, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 23 0 [22, 19, 7] (by decide)), (m.upC 23 0 [22, 19, 55] (by decide))⟩, ⟨(m.upC 23 0 [22, 31, 7] (by decide)), (m.upC 23 0 [22, 31, 55] (by decide))⟩⟩, ⟨⟨(m.upC 23 0 [22, 7, 55] (by decide)), (m.upC 23 0 [21, 19, 31] (by decide))⟩, ⟨(m.upC 23 0 [21, 19, 7] (by decide)), (m.upC 23 0 [21, 19, 55] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 23 0 [21, 31, 7] (by decide)), (m.upC 23 0 [21, 31, 55] (by decide))⟩, ⟨(m.upC 23 0 [21, 7, 55] (by decide)), (m.upC 23 0 [19, 31, 7] (by decide))⟩⟩, ⟨⟨(m.upC 23 0 [19, 31, 55] (by decide)), (m.upC 23 0 [19, 7, 55] (by decide))⟩, ⟨(m.upC 23 0 [31, 7, 55] (by decide)), (m.upC 23 1 [22, 21, 19] (by decide))⟩⟩⟩⟩⟩
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def RootsLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRLL {f : Assignment} (m : Model f) : RootsLRLL f :=
  ⟨linkLRLLL m, linkLRLLR m⟩
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 106114751783085) (.fork (leaf 97318524526737) (leaf 132503030849709))) (.fork (.fork (leaf 106114751783081) (leaf 97318524493969)) (.fork (leaf 132503030849705) (leaf 106114751783057)))) (.fork (.fork (.fork (leaf 132504104607919) (leaf 132503030849681)) (.fork (leaf 106114751766697) (leaf 97318390276241))) (.fork (.fork (leaf 132503030833321) (leaf 106114751766673)) (.fork (leaf 132504104607917) (leaf 132503030833297))))) (.fork (.fork (.fork (.fork (leaf 106114751733905) (leaf 132504104607913)) (.fork (leaf 132503030800529) (leaf 132504104607889))) (.fork (.fork (leaf 7084346957107568115856) (leaf 8855301943827497320616)) (.fork (leaf 8855234388183685070992) (leaf 50)))) (.fork (.fork (.fork (leaf 178) (leaf 3691421747)) (.fork (leaf 3959873587) (leaf 757653760568577280690654298130))) (.fork (.fork (leaf 12282405043) (leaf 12550840499)) (.fork (leaf 12550856883) (leaf 73146875095234585264668818))))))
def RootsLRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRLRL {f : Assignment} (m : Model f) : RootsLRLRL f :=
  ⟨⟨⟨⟨(m.upC 23 1 [22, 21, 31] (by decide)), ⟨(m.upC 23 1 [22, 21, 7] (by decide)), (m.upC 23 1 [22, 21, 55] (by decide))⟩⟩, ⟨⟨(m.upC 23 1 [22, 19, 31] (by decide)), (m.upC 23 1 [22, 19, 7] (by decide))⟩, ⟨(m.upC 23 1 [22, 19, 55] (by decide)), (m.upC 23 1 [22, 31, 7] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 23 1 [22, 31, 55] (by decide)), (m.upC 23 1 [22, 7, 55] (by decide))⟩, ⟨(m.upC 23 1 [21, 19, 31] (by decide)), (m.upC 23 1 [21, 19, 7] (by decide))⟩⟩, ⟨⟨(m.upC 23 1 [21, 19, 55] (by decide)), (m.upC 23 1 [21, 31, 7] (by decide))⟩, ⟨(m.upC 23 1 [21, 31, 55] (by decide)), (m.upC 23 1 [21, 7, 55] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 23 1 [19, 31, 7] (by decide)), (m.upC 23 1 [19, 31, 55] (by decide))⟩, ⟨(m.upC 23 1 [19, 7, 55] (by decide)), (m.upC 23 1 [31, 7, 55] (by decide))⟩⟩, ⟨⟨(m.lowC 23 1 [22, 21, 19, 31, 7] (by decide)), (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))⟩, ⟨(m.lowC 23 1 [22, 21, 19, 7, 55] (by decide)), (m.pinC 24 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pinC 24 1 (by decide)), (m.upC 24 0 [25, 26] (by decide))⟩, ⟨(m.upC 24 0 [26, 28] (by decide)), (m.lowC 24 0 [25, 26, 28, 16, 8, 56] (by decide))⟩⟩, ⟨⟨(m.upC 24 1 [25, 26] (by decide)), (m.upC 24 1 [25, 28] (by decide))⟩, ⟨(m.upC 24 1 [26, 28] (by decide)), (m.lowC 24 1 [25, 26, 28, 16, 8, 56] (by decide))⟩⟩⟩⟩⟩
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1482805) (.fork (leaf 33538930286643) (leaf 31339638579237))) (.fork (.fork (leaf 33538661834789) (leaf 33538661834773)) (.fork (leaf 29140480991253) (leaf 93091568025198314593222676)))) (.fork (.fork (.fork (leaf 101716973740197) (leaf 134702591025331)) (.fork (leaf 134702322573477) (leaf 134702322573461))) (.fork (.fork (leaf 9002857885867424645268) (leaf 1499191)) (.fork (leaf 34638441930803) (leaf 65424767508531))))) (.fork (.fork (.fork (.fork (leaf 34638307680295) (leaf 34638307680279)) (.fork (leaf 30239992635415) (leaf 105015777091763))) (.fork (.fork (leaf 101717107957927) (leaf 101717107957911)) (.fork (leaf 135802102669491) (leaf 100617327796375)))) (.fork (.fork (.fork (leaf 135801968418967) (leaf 9076653869361651826838)) (.fork (leaf 1515577) (leaf 35737953558569))) (.fork (.fork (leaf 35737953558553) (leaf 31339772715033)) (.fork (leaf 35737953542185) (leaf 35737953542169))))))
def RootsLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRLRR {f : Assignment} (m : Model f) : RootsLRLRR f :=
  ⟨⟨⟨⟨(m.sepC 25 (by decide)), ⟨(m.upC 25 0 [24, 27, 29] (by decide)), (m.upC 25 0 [24, 27, 17] (by decide))⟩⟩, ⟨⟨(m.upC 25 0 [24, 29, 17] (by decide)), (m.upC 25 0 [24, 29, 9] (by decide))⟩, ⟨(m.upC 25 0 [24, 17, 9] (by decide)), (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 25 1 [24, 27, 17] (by decide)), (m.upC 25 1 [24, 27, 57] (by decide))⟩, ⟨(m.upC 25 1 [24, 17, 57] (by decide)), (m.upC 25 1 [24, 9, 57] (by decide))⟩⟩, ⟨⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)), (m.sepC 26 (by decide))⟩, ⟨(m.upC 26 0 [27, 24, 30] (by decide)), (m.upC 26 0 [27, 24, 58] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 26 0 [24, 30, 18] (by decide)), (m.upC 26 0 [24, 30, 10] (by decide))⟩, ⟨(m.upC 26 0 [24, 18, 10] (by decide)), (m.upC 26 1 [27, 24, 30] (by decide))⟩⟩, ⟨⟨(m.upC 26 1 [27, 24, 18] (by decide)), (m.upC 26 1 [27, 24, 10] (by decide))⟩, ⟨(m.upC 26 1 [27, 24, 58] (by decide)), (m.upC 26 1 [24, 18, 10] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 26 1 [24, 10, 58] (by decide)), (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩, ⟨(m.sepC 27 (by decide)), (m.upC 27 0 [26, 31, 19] (by decide))⟩⟩, ⟨⟨(m.upC 27 0 [26, 31, 11] (by decide)), (m.upC 27 0 [26, 19, 11] (by decide))⟩, ⟨(m.upC 27 0 [25, 31, 19] (by decide)), (m.upC 27 0 [25, 31, 11] (by decide))⟩⟩⟩⟩⟩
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
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 31339638497305) (.fork (leaf 35737953443865) (leaf 106115288719529))) (.fork (.fork (leaf 136902151184567) (leaf 136901614297257)) (.fork (leaf 106115288703145) (leaf 136902151184565)))) (.fork (.fork (.fork (leaf 136901614280873) (leaf 136902151184553)) (.fork (leaf 7084382990303170461848) (leaf 1531963))) (.fork (.fork (leaf 34638710399027) (leaf 33539064487979)) (.fork (leaf 67624059232307) (leaf 34638576115755))))) (.fork (.fork (.fork (.fork (leaf 67623924949035) (leaf 138001528610995)) (.fork (leaf 102816351084699) (leaf 138001260109995))) (.fork (.fork (leaf 138001260109979) (leaf 9224227824150619963546)) (.fork (leaf 35738222026797) (leaf 35738221977645)))) (.fork (.fork (.fork (leaf 95509714830349899919687708) (leaf 95509714816837451367415836)) (.fork (leaf 1564735) (leaf 35738356244527))) (.fork (.fork (leaf 69823350956091) (leaf 35738356211759)) (.fork (leaf 69823350956087) (leaf 69823350956079))))))
def RootsLRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRRLL {f : Assignment} (m : Model f) : RootsLRRLL f :=
  ⟨⟨⟨⟨(m.upC 27 0 [25, 19, 11] (by decide)), ⟨(m.upC 27 0 [31, 19, 11] (by decide)), (m.upC 27 1 [26, 31, 19] (by decide))⟩⟩, ⟨⟨(m.upC 27 1 [26, 31, 59] (by decide)), (m.upC 27 1 [26, 19, 59] (by decide))⟩, ⟨(m.upC 27 1 [25, 31, 19] (by decide)), (m.upC 27 1 [25, 31, 59] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 27 1 [25, 19, 59] (by decide)), (m.upC 27 1 [31, 19, 59] (by decide))⟩, ⟨(m.lowC 27 1 [26, 25, 31, 19, 11] (by decide)), (m.sepC 28 (by decide))⟩⟩, ⟨⟨(m.upC 28 0 [29, 30, 24] (by decide)), (m.upC 28 0 [29, 24, 20] (by decide))⟩, ⟨(m.upC 28 0 [29, 24, 60] (by decide)), (m.upC 28 0 [30, 24, 20] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 28 0 [24, 20, 60] (by decide)), (m.upC 28 1 [30, 24, 60] (by decide))⟩, ⟨(m.upC 28 1 [24, 20, 12] (by decide)), (m.upC 28 1 [24, 20, 60] (by decide))⟩⟩, ⟨⟨(m.upC 28 1 [24, 12, 60] (by decide)), (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩, ⟨(m.upC 29 0 [28, 31, 21] (by decide)), (m.upC 29 0 [31, 25, 21] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 29 0 [28, 31, 25, 13, 61] (by decide)), (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))⟩, ⟨(m.sepC 30 (by decide)), (m.upC 30 0 [31, 28, 22] (by decide))⟩⟩, ⟨⟨(m.upC 30 0 [31, 28, 62] (by decide)), (m.upC 30 0 [31, 26, 22] (by decide))⟩, ⟨(m.upC 30 0 [31, 26, 62] (by decide)), (m.upC 30 0 [31, 22, 62] (by decide))⟩⟩⟩⟩⟩
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 69823216705583) (.fork (leaf 96114251522628260181950494) (leaf 106115691405487))) (.fork (.fork (leaf 106115691405471) (leaf 140200686117051)) (.fork (leaf 106115691372719) (leaf 106115691372703)))) (.fork (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117023) (leaf 105015911243935))) (.fork (.fork (leaf 140200551866543) (leaf 140200551866527)) (.fork (leaf 105015642808479) (leaf 140200551833775))))) (.fork (.fork (.fork (.fork (leaf 140200551833759) (leaf 140200551768223)) (.fork (leaf 9371810785588751548590) (leaf 1581121))) (.fork (.fork (leaf 35738356260921) (leaf 35738356228145)) (.fork (leaf 35738356162593) (leaf 70922862567481)))) (.fork (.fork (.fork (leaf 96716463925156082222497824) (leaf 96718788228421268288241696)) (.fork (leaf 96718788228421268288176160) (leaf 96718788228421268019740704))) (.fork (.fork (leaf 96718788228420168508112928) (leaf 9445602264933595545776)) (.fork (leaf 9445602264933595545760) (leaf 9445602264933595480224))))))
def RootsLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRRLR {f : Assignment} (m : Model f) : RootsLRRLR f :=
  ⟨⟨⟨⟨(m.upC 30 0 [28, 22, 62] (by decide)), ⟨(m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)), (m.upC 30 1 [31, 28, 22] (by decide))⟩⟩, ⟨⟨(m.upC 30 1 [31, 28, 14] (by decide)), (m.upC 30 1 [31, 28, 62] (by decide))⟩, ⟨(m.upC 30 1 [31, 26, 22] (by decide)), (m.upC 30 1 [31, 26, 14] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 30 1 [31, 26, 62] (by decide)), (m.upC 30 1 [31, 22, 14] (by decide))⟩, ⟨(m.upC 30 1 [31, 14, 62] (by decide)), (m.upC 30 1 [28, 22, 14] (by decide))⟩⟩, ⟨⟨(m.upC 30 1 [28, 22, 62] (by decide)), (m.upC 30 1 [28, 14, 62] (by decide))⟩, ⟨(m.upC 30 1 [26, 22, 14] (by decide)), (m.upC 30 1 [26, 22, 62] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 30 1 [26, 14, 62] (by decide)), (m.upC 30 1 [22, 14, 62] (by decide))⟩, ⟨(m.lowC 30 1 [31, 28, 26, 22, 62] (by decide)), (m.sepC 31 (by decide))⟩⟩, ⟨⟨(m.upC 31 0 [30, 29, 27] (by decide)), (m.upC 31 0 [30, 27, 23] (by decide))⟩, ⟨(m.upC 31 0 [30, 23, 15] (by decide)), (m.upC 31 0 [29, 27, 63] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)), (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))⟩, ⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)), (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))⟩⟩, ⟨⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)), (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))⟩, ⟨(m.lowC 31 1 [30, 29, 27, 15, 63] (by decide)), (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))⟩⟩⟩⟩⟩
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def RootsLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRRL {f : Assignment} (m : Model f) : RootsLRRL f :=
  ⟨linkLRRLL m, linkLRRLR m⟩
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9445602264933327044768) (.fork (leaf 9445602263833815416992) (leaf 1613893))) (.fork (.fork (leaf 46734412161093) (leaf 55530505183301)) (.fork (leaf 42336097181701) (leaf 97926681115941660810297348)))) (.fork (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 112713432342661) (leaf 125908377215173))) (.fork (.fork (leaf 117111478853765) (leaf 8412670170696942895236)) (.fork (leaf 8412670172895966150788) (leaf 1630279))))) (.fork (.fork (.fork (.fork (leaf 47834058006599) (leaf 56630151028807)) (.fork (leaf 43435608825863) (leaf 98531217821732469624815622))) (.fork (.fork (leaf 98531217821735768159698950) (leaf 118211393167559)) (.fork (leaf 127007486189767) (leaf 113812943986823)))) (.fork (.fork (.fork (leaf 127008023060679) (leaf 118210990497927)) (.fork (leaf 127007083520135) (leaf 127008023044231))) (.fork (.fork (leaf 8486466157489704943750) (leaf 1646665)) (.fork (leaf 48933166964745) (leaf 99135164195684672269221896))))))
def RootsLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRRRL {f : Assignment} (m : Model f) : RootsLRRRL f :=
  ⟨⟨⟨⟨(m.lowC 31 1 [30, 27, 23, 15, 63] (by decide)), ⟨(m.lowC 31 1 [29, 27, 23, 15, 63] (by decide)), (m.sepC 33 (by decide))⟩⟩, ⟨⟨(m.upC 33 0 [35, 37, 41] (by decide)), (m.upC 33 0 [35, 37, 49] (by decide))⟩, ⟨(m.upC 33 0 [35, 37, 1] (by decide)), (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 33 1 [35, 37, 41] (by decide)), (m.upC 33 1 [35, 37, 49] (by decide))⟩, ⟨(m.upC 33 1 [35, 37, 1] (by decide)), (m.upC 33 1 [35, 41, 49] (by decide))⟩⟩, ⟨⟨(m.upC 33 1 [35, 41, 1] (by decide)), (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))⟩, ⟨(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)), (m.sepC 34 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 34 0 [35, 38, 42] (by decide)), (m.upC 34 0 [35, 38, 50] (by decide))⟩, ⟨(m.upC 34 0 [35, 38, 2] (by decide)), (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))⟩⟩, ⟨⟨(m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)), (m.upC 34 1 [35, 38, 42] (by decide))⟩, ⟨(m.upC 34 1 [35, 38, 50] (by decide)), (m.upC 34 1 [35, 38, 2] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 34 1 [35, 42, 50] (by decide)), (m.upC 34 1 [35, 42, 2] (by decide))⟩, ⟨(m.upC 34 1 [35, 50, 2] (by decide)), (m.upC 34 1 [42, 50, 2] (by decide))⟩⟩, ⟨⟨(m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)), (m.sepC 35 (by decide))⟩, ⟨(m.upC 35 0 [34, 43, 3] (by decide)), (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))⟩⟩⟩⟩⟩
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 114912455598217))) (.fork (.fork (leaf 119310502109321) (leaf 119311039013001)) (.fork (leaf 8560262142083443769540) (leaf 7969930299079227113608)))) (.fork (.fork (.fork (leaf 8560226109437932765320) (leaf 8560262138234951729288)) (.fork (leaf 8560262142083443769480) (leaf 8560262142083443753096))) (.fork (.fork (leaf 1663051) (leaf 50033081294923)) (.fork (leaf 58829174317131) (leaf 43435877294091))))) (.fork (.fork (.fork (.fork (leaf 50033081278475) (leaf 99740291233316286277107722)) (.fork (leaf 99740291233317385788735498) (leaf 129206509478091))) (.fork (.fork (leaf 113813212455051) (leaf 8634058123378647646346)) (.fork (leaf 8634058124478159274122) (leaf 1679437)))) (.fork (.fork (.fork (leaf 51132458688581) (leaf 59929625469003)) (.fork (leaf 51132458688525) (leaf 59929625468997))) (.fork (.fork (leaf 51132458639373) (leaf 59929625468941)) (.fork (leaf 100344827885064449117683724) (leaf 114912724082885))))))
def RootsLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRRRR {f : Assignment} (m : Model f) : RootsLRRRR f :=
  ⟨⟨⟨⟨(m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)), ⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)), (m.upC 35 1 [33, 39, 3] (by decide))⟩⟩, ⟨⟨(m.upC 35 1 [33, 43, 3] (by decide)), (m.upC 35 1 [39, 43, 3] (by decide))⟩, ⟨(m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)), (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)), (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))⟩, ⟨(m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)), (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩⟩, ⟨⟨(m.sepC 36 (by decide)), (m.upC 36 0 [37, 38, 44] (by decide))⟩, ⟨(m.upC 36 0 [37, 38, 52] (by decide)), (m.upC 36 0 [37, 38, 4] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 36 0 [38, 44, 4] (by decide)), (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))⟩, ⟨(m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)), (m.upC 36 1 [37, 38, 52] (by decide))⟩⟩, ⟨⟨(m.upC 36 1 [37, 38, 4] (by decide)), (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))⟩, ⟨(m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)), (m.sepC 37 (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 37 0 [36, 33, 45] (by decide)), (m.upC 37 0 [36, 45, 53] (by decide))⟩, ⟨(m.upC 37 0 [36, 45, 5] (by decide)), (m.upC 37 0 [33, 45, 53] (by decide))⟩⟩, ⟨⟨(m.upC 37 0 [33, 45, 5] (by decide)), (m.upC 37 0 [45, 53, 5] (by decide))⟩, ⟨(m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)), (m.upC 37 1 [36, 39, 33] (by decide))⟩⟩⟩⟩⟩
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
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 121509793849541) (.fork (leaf 112713566560397) (leaf 121510062301325))) (.fork (.fork (leaf 121509793800333) (leaf 8707854109071898132676)) (.fork (leaf 8117504253868195217548) (leaf 8707854109071898132620)))) (.fork (.fork (.fork (leaf 8707854107422429315212) (leaf 8707854109071898083468)) (.fork (leaf 1695823) (leaf 61029271330887))) (.fork (.fork (leaf 61029271330831) (leaf 100949364644900102929465414)) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438))))) (.fork (.fork (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 131405532717255))) (.fork (.fork (leaf 131406606491851) (leaf 131405532717199)) (.fork (leaf 8781650092566125297862) (leaf 8191291231262545068174)))) (.fork (.fork (.fork (leaf 8781587041621250719886) (leaf 8781650092566125297806)) (.fork (leaf 8781650092566125265038) (leaf 1712209))) (.fork (.fork (leaf 53331750412365) (leaf 62127843434573)) (.fork (leaf 44535523155985) (leaf 53331750412361))))))
def RootsRLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLLLL {f : Assignment} (m : Model f) : RootsRLLLL f :=
  ⟨⟨⟨⟨(m.upC 37 1 [36, 33, 45] (by decide)), ⟨(m.upC 37 1 [36, 33, 5] (by decide)), (m.upC 37 1 [39, 45, 5] (by decide))⟩⟩, ⟨⟨(m.upC 37 1 [33, 45, 5] (by decide)), (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))⟩, ⟨(m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)), (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 37 1 [36, 33, 45, 53, 5] (by decide)), (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩, ⟨(m.sepC 38 (by decide)), (m.upC 38 0 [34, 46, 54] (by decide))⟩⟩, ⟨⟨(m.upC 38 0 [46, 54, 6] (by decide)), (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))⟩, ⟨(m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)), (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)), ⟨(m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)), (m.upC 38 1 [36, 34, 54] (by decide))⟩⟩, ⟨⟨(m.upC 38 1 [36, 46, 54] (by decide)), (m.upC 38 1 [36, 54, 6] (by decide))⟩, ⟨(m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)), (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)), (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))⟩, ⟨(m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)), (m.sepC 39 (by decide))⟩⟩, ⟨⟨(m.upC 39 0 [38, 37, 47] (by decide)), (m.upC 39 0 [38, 37, 55] (by decide))⟩, ⟨(m.upC 39 0 [38, 37, 7] (by decide)), (m.upC 39 0 [38, 35, 47] (by decide))⟩⟩⟩⟩⟩
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 62127843434569) (.fork (leaf 62128917192783) (leaf 53331750412305))) (.fork (.fork (leaf 62127843434513) (leaf 53331750395977)) (.fork (leaf 62127843418185) (leaf 44535388905489)))) (.fork (.fork (.fork (leaf 62128917192781) (leaf 53331750395921)) (.fork (leaf 62127843418129) (leaf 62128917192777))) (.fork (.fork (leaf 53331750363153) (leaf 62127843385361)) (.fork (leaf 62128917192721) (leaf 114912858317001))))) (.fork (.fork (.fork (.fork (leaf 123709085573325) (leaf 132505178595533)) (.fork (leaf 114912858316945) (leaf 123709085573321))) (.fork (.fork (leaf 132505178595529) (leaf 114912858284177)) (.fork (leaf 132506252353743) (leaf 123709085573265)))) (.fork (.fork (.fork (leaf 132505178595473) (leaf 123709085556937)) (.fork (leaf 132505178579145) (leaf 114912724066449))) (.fork (.fork (leaf 132506252353741) (leaf 123709085556881)) (.fork (leaf 132505178579089) (leaf 132506252353737))))))
def RootsRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLLLR {f : Assignment} (m : Model f) : RootsRLLLR f :=
  ⟨⟨⟨⟨(m.upC 39 0 [38, 35, 55] (by decide)), ⟨(m.upC 39 0 [38, 47, 55] (by decide)), (m.upC 39 0 [38, 47, 7] (by decide))⟩⟩, ⟨⟨(m.upC 39 0 [38, 55, 7] (by decide)), (m.upC 39 0 [37, 35, 47] (by decide))⟩, ⟨(m.upC 39 0 [37, 35, 55] (by decide)), (m.upC 39 0 [37, 35, 7] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 39 0 [37, 47, 55] (by decide)), (m.upC 39 0 [37, 47, 7] (by decide))⟩, ⟨(m.upC 39 0 [37, 55, 7] (by decide)), (m.upC 39 0 [35, 47, 55] (by decide))⟩⟩, ⟨⟨(m.upC 39 0 [35, 47, 7] (by decide)), (m.upC 39 0 [35, 55, 7] (by decide))⟩, ⟨(m.upC 39 0 [47, 55, 7] (by decide)), (m.upC 39 1 [38, 37, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 39 1 [38, 37, 47] (by decide)), (m.upC 39 1 [38, 37, 55] (by decide))⟩, ⟨(m.upC 39 1 [38, 37, 7] (by decide)), (m.upC 39 1 [38, 35, 47] (by decide))⟩⟩, ⟨⟨(m.upC 39 1 [38, 35, 55] (by decide)), (m.upC 39 1 [38, 35, 7] (by decide))⟩, ⟨(m.upC 39 1 [38, 47, 55] (by decide)), (m.upC 39 1 [38, 47, 7] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 39 1 [38, 55, 7] (by decide)), (m.upC 39 1 [37, 35, 47] (by decide))⟩, ⟨(m.upC 39 1 [37, 35, 55] (by decide)), (m.upC 39 1 [37, 35, 7] (by decide))⟩⟩, ⟨⟨(m.upC 39 1 [37, 47, 55] (by decide)), (m.upC 39 1 [37, 47, 7] (by decide))⟩, ⟨(m.upC 39 1 [37, 55, 7] (by decide)), (m.upC 39 1 [35, 47, 55] (by decide))⟩⟩⟩⟩⟩
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def RootsRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLLL {f : Assignment} (m : Model f) : RootsRLLL f :=
  ⟨linkRLLLL m, linkRLLLR m⟩
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 132505178546321) (.fork (leaf 132506252353681) (leaf 8855446076609906966728))) (.fork (.fork (leaf 8265082710607389065360) (leaf 8855378520966094717072)) (.fork (leaf 8855446076609906966672) (leaf 8855446076609906933904)))) (.fork (.fork (.fork (leaf 82) (leaf 210)) (.fork (leaf 5839167571) (leaf 836881924263577371784019197970))) (.fork (.fork (leaf 14430150867) (leaf 73148055830988085085618322)) (.fork (leaf 48933972369429) (leaf 51132995625029))))) (.fork (.fork (.fork (.fork (leaf 51132995624981) (leaf 46734814781461)) (.fork (leaf 121510599237843) (leaf 119311307530437))) (.fork (.fork (leaf 121510330785989) (leaf 134705007206611)) (.fork (leaf 121510330785941) (leaf 134704470319301)))) (.fork (.fork (.fork (leaf 117112149942421) (leaf 134704470319253)) (.fork (leaf 1761367) (leaf 52232641470535))) (.fork (.fork (leaf 52232641470487) (leaf 65426781003847)) (.fork (leaf 47834326425623) (leaf 65426781003799))))))
def RootsRLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLLRL {f : Assignment} (m : Model f) : RootsRLLRL f :=
  ⟨⟨⟨⟨(m.upC 39 1 [35, 55, 7] (by decide)), ⟨(m.upC 39 1 [47, 55, 7] (by decide)), (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))⟩⟩, ⟨⟨(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)), (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))⟩, ⟨(m.lowC 39 1 [38, 37, 47, 55, 7] (by decide)), (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))⟩⟩⟩, ⟨⟨⟨(m.pinC 40 0 (by decide)), (m.pinC 40 1 (by decide))⟩, ⟨(m.upC 40 0 [41, 42] (by decide)), (m.lowC 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩, ⟨⟨(m.upC 40 1 [41, 42] (by decide)), (m.lowC 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩, ⟨(m.upC 41 0 [40, 43, 9] (by decide)), (m.upC 41 0 [40, 45, 33] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 41 0 [40, 45, 9] (by decide)), (m.upC 41 0 [40, 33, 9] (by decide))⟩, ⟨(m.upC 41 1 [40, 43, 45] (by decide)), (m.upC 41 1 [40, 43, 33] (by decide))⟩⟩, ⟨⟨(m.upC 41 1 [40, 45, 33] (by decide)), (m.upC 41 1 [40, 45, 57] (by decide))⟩, ⟨(m.upC 41 1 [40, 45, 9] (by decide)), (m.upC 41 1 [40, 33, 57] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 41 1 [40, 33, 9] (by decide)), (m.upC 41 1 [40, 57, 9] (by decide))⟩, ⟨(m.sepC 42 (by decide)), (m.upC 42 0 [40, 46, 34] (by decide))⟩⟩, ⟨⟨(m.upC 42 0 [40, 46, 10] (by decide)), (m.upC 42 0 [40, 34, 58] (by decide))⟩, ⟨(m.upC 42 0 [40, 34, 10] (by decide)), (m.upC 42 0 [40, 58, 10] (by decide))⟩⟩⟩⟩⟩
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 122610110882003) (.fork (leaf 135804250415315) (leaf 119311441748119))) (.fork (.fork (leaf 122609976631495) (leaf 135804653068499)) (.fork (leaf 122609976631447) (leaf 118211661586583)))) (.fork (.fork (.fork (leaf 135804116164759) (leaf 9076798002144061472918)) (.fork (leaf 1777753) (leaf 53332287348809))) (.fork (.fork (leaf 53332287348761) (leaf 48934106505241)) (.fork (leaf 53332287332425) (leaf 53332287332377))))) (.fork (.fork (.fork (.fork (leaf 48933972287513) (leaf 53332287234073)) (.fork (leaf 123709622509769) (leaf 136904298930391))) (.fork (.fork (leaf 136903762043081) (leaf 123709622493385)) (.fork (leaf 136904298930389) (leaf 136903762026697)))) (.fork (.fork (.fork (leaf 136904298930377) (leaf 8265118743802991411352)) (.fork (leaf 52233044189267) (leaf 51133398278219))) (.fork (.fork (leaf 67626206978131) (leaf 1810525)) (.fork (leaf 53332555817037) (leaf 53332555767885))))))
def RootsRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLLRR {f : Assignment} (m : Model f) : RootsRLLRR f :=
  ⟨⟨⟨⟨(m.upC 42 1 [43, 40, 46] (by decide)), ⟨(m.upC 42 1 [43, 40, 58] (by decide)), (m.upC 42 1 [43, 40, 10] (by decide))⟩⟩, ⟨⟨(m.upC 42 1 [40, 46, 34] (by decide)), (m.upC 42 1 [40, 46, 58] (by decide))⟩, ⟨(m.upC 42 1 [40, 46, 10] (by decide)), (m.upC 42 1 [40, 34, 10] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 42 1 [40, 58, 10] (by decide)), (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))⟩, ⟨(m.sepC 43 (by decide)), (m.upC 43 0 [42, 47, 35] (by decide))⟩⟩, ⟨⟨(m.upC 43 0 [42, 47, 11] (by decide)), (m.upC 43 0 [42, 35, 11] (by decide))⟩, ⟨(m.upC 43 0 [41, 47, 35] (by decide)), (m.upC 43 0 [41, 47, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 43 0 [41, 35, 11] (by decide)), (m.upC 43 0 [47, 35, 11] (by decide))⟩, ⟨(m.upC 43 1 [42, 47, 35] (by decide)), (m.upC 43 1 [42, 47, 59] (by decide))⟩⟩, ⟨⟨(m.upC 43 1 [42, 35, 59] (by decide)), (m.upC 43 1 [41, 47, 35] (by decide))⟩, ⟨(m.upC 43 1 [41, 47, 59] (by decide)), (m.upC 43 1 [41, 35, 59] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 43 1 [47, 35, 59] (by decide)), (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))⟩, ⟨(m.upC 44 0 [45, 46, 40] (by decide)), (m.upC 44 0 [45, 40, 36] (by decide))⟩⟩, ⟨⟨(m.upC 44 0 [45, 40, 60] (by decide)), (m.sepC 45 (by decide))⟩, ⟨(m.upC 45 0 [44, 47, 37] (by decide)), (m.upC 45 0 [47, 41, 37] (by decide))⟩⟩⟩⟩⟩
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
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 105181121517887267174711324) (.fork (leaf 123709890928845) (leaf 139103322218709))) (.fork (.fork (leaf 123709890928797) (leaf 139103322218701)) (.fork (leaf 123709890863261) (leaf 139103322218653)))) (.fork (.fork (.fork (leaf 139103053717709) (leaf 121510330736797)) (.fork (leaf 139103053717661) (leaf 139103053652125))) (.fork (.fork (leaf 1826911) (leaf 53332690034767)) (.fork (leaf 69825498701915) (leaf 53332690001999))))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 69825498701903)) (.fork (leaf 105785658223678075989245982) (leaf 123710025162959))) (.fork (.fork (leaf 140202833862871) (leaf 123710025162911)) (.fork (leaf 140202833862863) (leaf 123710025097375)))) (.fork (.fork (.fork (leaf 140202833862815) (leaf 140202699579599)) (.fork (leaf 122609976598687) (leaf 140202699579551))) (.fork (.fork (leaf 140202699514015) (leaf 9371954918371161194702)) (.fork (leaf 1843297) (leaf 53332690051161))))))
def RootsRLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLRLL {f : Assignment} (m : Model f) : RootsRLRLL f :=
  ⟨⟨⟨⟨(m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)), ⟨(m.upC 45 1 [47, 41, 37] (by decide)), (m.upC 45 1 [47, 41, 61] (by decide))⟩⟩, ⟨⟨(m.upC 45 1 [47, 41, 13] (by decide)), (m.upC 45 1 [47, 37, 61] (by decide))⟩, ⟨(m.upC 45 1 [47, 37, 13] (by decide)), (m.upC 45 1 [47, 61, 13] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 45 1 [41, 37, 61] (by decide)), (m.upC 45 1 [41, 37, 13] (by decide))⟩, ⟨(m.upC 45 1 [41, 61, 13] (by decide)), (m.upC 45 1 [37, 61, 13] (by decide))⟩⟩, ⟨⟨(m.sepC 46 (by decide)), (m.upC 46 0 [47, 44, 38] (by decide))⟩, ⟨(m.upC 46 0 [47, 44, 62] (by decide)), (m.upC 46 0 [47, 42, 38] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 46 0 [47, 42, 62] (by decide)), (m.upC 46 0 [47, 38, 62] (by decide))⟩, ⟨(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)), (m.upC 46 1 [47, 42, 38] (by decide))⟩⟩, ⟨⟨(m.upC 46 1 [47, 42, 62] (by decide)), (m.upC 46 1 [47, 42, 14] (by decide))⟩, ⟨(m.upC 46 1 [47, 38, 62] (by decide)), (m.upC 46 1 [47, 38, 14] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 46 1 [47, 62, 14] (by decide)), (m.upC 46 1 [42, 38, 62] (by decide))⟩, ⟨(m.upC 46 1 [42, 38, 14] (by decide)), (m.upC 46 1 [42, 62, 14] (by decide))⟩⟩, ⟨⟨(m.upC 46 1 [38, 62, 14] (by decide)), (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩, ⟨(m.sepC 47 (by decide)), (m.upC 47 0 [46, 45, 43] (by decide))⟩⟩⟩⟩⟩
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70925010329693) (.fork (leaf 53332690018385) (leaf 106390194929471083827036192))) (.fork (.fork (leaf 9445746397716005191888) (leaf 8302034753247350751392)) (.fork (leaf 9445746397716005191840) (leaf 9445746397716005126304)))) (.fork (.fork (.fork (leaf 9445746397715736690848) (leaf 9445746396616225063072)) (.fork (leaf 98) (leaf 226))) (.fork (.fork (leaf 7181475939) (leaf 7181492323)) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779))))) (.fork (.fork (.fork (.fork (leaf 15772459235) (leaf 15772475619)) (.fork (leaf 73148646198864834995962018) (leaf 1876069))) (.fork (.fork (leaf 59930430972003) (leaf 57731139264581)) (.fork (leaf 57731139264549) (leaf 59930162520101)))) (.fork (.fork (.fork (leaf 55531981545509) (leaf 134705544192197)) (.fork (leaf 134705544192165) (leaf 125909316706469))) (.fork (.fork (leaf 9003074085041038983332) (leaf 1892455)) (.fork (leaf 61029942616163) (leaf 65427989127267))))))
def RootsRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLRLR {f : Assignment} (m : Model f) : RootsRLRLR f :=
  ⟨⟨⟨⟨(m.upC 47 0 [46, 45, 63] (by decide)), ⟨(m.upC 47 0 [46, 43, 39] (by decide)), (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩⟩, ⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)), (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩, ⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)), (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)), (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩, ⟨(m.pinC 48 0 (by decide)), (m.pinC 48 1 (by decide))⟩⟩, ⟨⟨(m.upC 48 0 [49, 52] (by decide)), (m.upC 48 0 [50, 52] (by decide))⟩, ⟨(m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)), (m.upC 48 1 [49, 50] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 48 1 [49, 52] (by decide)), (m.upC 48 1 [50, 52] (by decide))⟩, ⟨(m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)), (m.sepC 49 (by decide))⟩⟩, ⟨⟨(m.upC 49 0 [48, 51, 53] (by decide)), (m.upC 49 0 [48, 51, 33] (by decide))⟩, ⟨(m.upC 49 0 [48, 51, 17] (by decide)), (m.upC 49 0 [48, 53, 17] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 49 0 [48, 33, 17] (by decide)), (m.upC 49 1 [48, 57, 33] (by decide))⟩, ⟨(m.upC 49 1 [48, 57, 17] (by decide)), (m.upC 49 1 [48, 33, 17] (by decide))⟩⟩, ⟨⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)), (m.sepC 50 (by decide))⟩, ⟨(m.upC 50 0 [51, 48, 54] (by decide)), (m.upC 50 0 [51, 48, 58] (by decide))⟩⟩⟩⟩⟩
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def RootsRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLRL {f : Assignment} (m : Model f) : RootsRLRL f :=
  ⟨linkRLRLL m, linkRLRLR m⟩
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 65428391780451))) (.fork (.fork (leaf 61029808365607) (leaf 65427854876743)) (.fork (leaf 65427854876711) (leaf 56631493189671)))) (.fork (.fork (.fork (leaf 135805726941411) (leaf 131407143526599)) (.fork (leaf 131407143526567) (leaf 135805190037671))) (.fork (.fork (leaf 9076870068535266164902) (leaf 62129454243913)) (.fork (leaf 62129454243881) (leaf 57731273269289))))) (.fork (.fork (.fork (.fork (leaf 62129454227529) (leaf 62129454227497)) (.fork (leaf 57731139051561) (leaf 62129453998121))) (.fork (.fork (leaf 108807751488355205487820840) (leaf 108807751456828358694338600)) (.fork (leaf 1925227) (leaf 61030211084387)))) (.fork (.fork (.fork (leaf 67627280851043) (leaf 59930565173323)) (.fork (leaf 59930565173291) (leaf 61030076801099))) (.fork (.fork (leaf 61030076801067) (leaf 67627146567755)) (.fork (leaf 138004750229731) (leaf 131407411962059))))))
def RootsRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLRRL {f : Assignment} (m : Model f) : RootsRLRRL f :=
  ⟨⟨⟨⟨(m.upC 50 0 [51, 48, 34] (by decide)), ⟨(m.upC 50 0 [51, 48, 18] (by decide)), (m.upC 50 0 [48, 54, 58] (by decide))⟩⟩, ⟨⟨(m.upC 50 0 [48, 54, 18] (by decide)), (m.upC 50 0 [48, 58, 34] (by decide))⟩, ⟨(m.upC 50 0 [48, 58, 18] (by decide)), (m.upC 50 0 [48, 34, 18] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 50 1 [48, 54, 58] (by decide)), (m.upC 50 1 [48, 54, 34] (by decide))⟩, ⟨(m.upC 50 1 [48, 54, 18] (by decide)), (m.upC 50 1 [48, 58, 18] (by decide))⟩⟩, ⟨⟨(m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)), (m.upC 51 0 [50, 55, 35] (by decide))⟩, ⟨(m.upC 51 0 [50, 55, 19] (by decide)), (m.upC 51 0 [50, 35, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 51 0 [49, 55, 35] (by decide)), (m.upC 51 0 [49, 55, 19] (by decide))⟩, ⟨(m.upC 51 0 [49, 35, 19] (by decide)), (m.upC 51 0 [55, 35, 19] (by decide))⟩⟩, ⟨⟨(m.lowC 51 0 [50, 49, 55, 59, 19] (by decide)), (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))⟩, ⟨(m.sepC 52 (by decide)), (m.upC 52 0 [53, 54, 48] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 52 0 [53, 48, 60] (by decide)), (m.upC 52 0 [53, 48, 36] (by decide))⟩, ⟨(m.upC 52 0 [53, 48, 20] (by decide)), (m.upC 52 0 [54, 48, 36] (by decide))⟩⟩, ⟨⟨(m.upC 52 0 [54, 48, 20] (by decide)), (m.upC 52 0 [48, 60, 36] (by decide))⟩, ⟨(m.upC 52 1 [54, 48, 60] (by decide)), (m.upC 52 1 [54, 48, 36] (by decide))⟩⟩⟩⟩⟩
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 131407411962027) (.fork (leaf 138004481728683) (leaf 9224444023324234301610))) (.fork (.fork (leaf 62129722712141) (leaf 62129722712109)) (.fork (leaf 59930564993069) (leaf 62129722662989)))) (.fork (.fork (.fork (leaf 62129722662957) (leaf 62129722466349)) (.fork (leaf 59930162339885) (leaf 110016824868412175078228012))) (.fork (.fork (leaf 1957999) (leaf 69826572574827)) (.fork (leaf 62129856929871) (leaf 62129856929839))))) (.fork (.fork (.fork (.fork (leaf 69826572574823) (leaf 62129856897103)) (.fork (leaf 62129856897071) (leaf 69826572574799))) (.fork (.fork (leaf 69826572574767) (leaf 62129856700463)) (.fork (leaf 69826438324271) (leaf 61030076637231)))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 140203907735787)) (.fork (leaf 132507192090831) (leaf 132507192090799))) (.fork (.fork (leaf 140203907735783) (leaf 132507192058063)) (.fork (leaf 132507192058031) (leaf 140203907735759))))))
def RootsRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLRRR {f : Assignment} (m : Model f) : RootsRLRRR f :=
  ⟨⟨⟨⟨(m.upC 52 1 [54, 48, 20] (by decide)), ⟨(m.upC 52 1 [48, 60, 20] (by decide)), (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))⟩⟩, ⟨⟨(m.upC 53 0 [52, 55, 37] (by decide)), (m.upC 53 0 [52, 55, 21] (by decide))⟩, ⟨(m.upC 53 0 [52, 37, 21] (by decide)), (m.upC 53 0 [55, 49, 37] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 53 0 [55, 49, 21] (by decide)), (m.upC 53 0 [55, 37, 21] (by decide))⟩, ⟨(m.upC 53 0 [49, 37, 21] (by decide)), (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))⟩⟩, ⟨⟨(m.sepC 54 (by decide)), (m.upC 54 0 [55, 52, 62] (by decide))⟩, ⟨(m.upC 54 0 [55, 52, 38] (by decide)), (m.upC 54 0 [55, 52, 22] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 54 0 [55, 50, 62] (by decide)), (m.upC 54 0 [55, 50, 38] (by decide))⟩, ⟨(m.upC 54 0 [55, 50, 22] (by decide)), (m.upC 54 0 [55, 62, 38] (by decide))⟩⟩, ⟨⟨(m.upC 54 0 [55, 62, 22] (by decide)), (m.upC 54 0 [55, 38, 22] (by decide))⟩, ⟨(m.upC 54 0 [52, 62, 22] (by decide)), (m.upC 54 0 [52, 38, 22] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 54 0 [62, 38, 22] (by decide)), (m.upC 54 1 [55, 52, 62] (by decide))⟩, ⟨(m.upC 54 1 [55, 52, 38] (by decide)), (m.upC 54 1 [55, 52, 22] (by decide))⟩⟩, ⟨⟨(m.upC 54 1 [55, 50, 62] (by decide)), (m.upC 54 1 [55, 50, 38] (by decide))⟩, ⟨(m.upC 54 1 [55, 50, 22] (by decide)), (m.upC 54 1 [55, 62, 38] (by decide))⟩⟩⟩⟩⟩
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
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140203907735727) (.fork (leaf 132507191861423) (leaf 140203773485263))) (.fork (.fork (leaf 140203773485231) (leaf 131407411798191)) (.fork (leaf 140203773452495) (leaf 140203773452463)))) (.fork (.fork (.fork (leaf 131407143362735) (leaf 140203773255855)) (.fork (leaf 9372026984762366017742) (leaf 9372026984762366017710))) (.fork (.fork (leaf 8855513644349823500462) (leaf 9372026984762365821102)) (.fork (leaf 9372026984762097385646) (leaf 9372022478413690945710))))) (.fork (.fork (.fork (leaf 1974385) (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336))) (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 9445818464107210014928) (leaf 9445818464107210014896)))) (.fork (.fork (.fork (leaf 8892402629997261095088) (leaf 9445818464106941382832)) (.fork (leaf 9445818463007429755056) (leaf 2007157))) (.fork (.fork (leaf 139104933028069) (leaf 139104933028053)) (.fork (leaf 139104933028021) (leaf 136905641074869))))))
def RootsRRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRLLL {f : Assignment} (m : Model f) : RootsRRLLL f :=
  ⟨⟨⟨⟨(m.upC 54 1 [55, 62, 22] (by decide)), ⟨(m.upC 54 1 [55, 38, 22] (by decide)), (m.upC 54 1 [52, 62, 38] (by decide))⟩⟩, ⟨⟨(m.upC 54 1 [52, 62, 22] (by decide)), (m.upC 54 1 [52, 38, 22] (by decide))⟩, ⟨(m.upC 54 1 [50, 62, 38] (by decide)), (m.upC 54 1 [50, 62, 22] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 54 1 [50, 38, 22] (by decide)), (m.upC 54 1 [62, 38, 22] (by decide))⟩, ⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)), (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))⟩⟩, ⟨⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)), (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))⟩, ⟨(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide)), (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 55 (by decide)), ⟨(m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)), (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩⟩, ⟨⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)), (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩, ⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)), (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)), (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩, ⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)), (m.sepC 57 (by decide))⟩⟩, ⟨⟨(m.upC 57 1 [59, 61, 49] (by decide)), (m.upC 57 1 [59, 61, 41] (by decide))⟩, ⟨(m.upC 57 1 [59, 61, 25] (by decide)), (m.upC 57 1 [59, 41, 25] (by decide))⟩⟩⟩⟩⟩
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139104664330421) (.fork (leaf 2023543) (leaf 113038991888536552793096246))) (.fork (.fork (leaf 140204444672231) (leaf 140204444672215)) (.fork (leaf 140204444672183) (leaf 136905775440087)))) (.fork (.fork (.fork (leaf 136905775440055) (leaf 9372058511608756486326)) (.fork (leaf 136905775554745) (leaf 136905641107641))) (.fork (.fork (leaf 9445854497302812360920) (leaf 9445854497302812360888)) (.fork (leaf 9187586568371679461560) (leaf 9445854497302006923448))))) (.fork (.fork (.fork (.fork (leaf 9445854496202495295672) (leaf 2056315)) (.fork (leaf 114248065300118170422165562) (leaf 140204713140459))) (.fork (.fork (leaf 140204713140411) (leaf 139105067163835)) (.fork (leaf 9372076526007534436538) (leaf 139105067245789)))) (.fork (.fork (.fork (leaf 9445872513900345131228) (leaf 9445872513900345131196)) (.fork (leaf 9445872513900345000124) (leaf 9445872513899808129212))) (.fork (.fork (leaf 9335178535360133824700) (leaf 9445872510601273245884)) (.fork (leaf 2089087) (leaf 69826438225983))))))
def RootsRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRLLR {f : Assignment} (m : Model f) : RootsRRLLR f :=
  ⟨⟨⟨⟨(m.upC 57 1 [61, 41, 25] (by decide)), ⟨(m.sepC 58 (by decide)), (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))⟩⟩, ⟨⟨(m.upC 58 1 [59, 62, 50] (by decide)), (m.upC 58 1 [59, 62, 42] (by decide))⟩, ⟨(m.upC 58 1 [59, 62, 26] (by decide)), (m.upC 58 1 [59, 50, 42] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 58 1 [59, 50, 26] (by decide)), (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))⟩, ⟨(m.upC 59 1 [58, 57, 27] (by decide)), (m.upC 59 1 [57, 43, 27] (by decide))⟩⟩, ⟨⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)), (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩, ⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)), (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)), (m.sepC 60 (by decide))⟩, ⟨(m.lowC 60 0 [61, 56, 52, 44, 28] (by decide)), (m.upC 60 1 [61, 62, 52] (by decide))⟩⟩, ⟨⟨(m.upC 60 1 [61, 62, 28] (by decide)), (m.upC 60 1 [61, 52, 28] (by decide))⟩, ⟨(m.lowC 60 1 [62, 56, 52, 44, 28] (by decide)), (m.upC 61 1 [60, 57, 45] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)), (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))⟩, ⟨(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide)), (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))⟩⟩, ⟨⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)), (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩, ⟨(m.sepC 62 (by decide)), (m.upC 62 0 [54, 46, 30] (by decide))⟩⟩⟩⟩⟩
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def RootsRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRLL {f : Assignment} (m : Model f) : RootsRRLL f :=
  ⟨linkRRLLL m, linkRRLLR m⟩
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 115457138711704186634747998) (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894))) (.fork (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430)) (.fork (leaf 140204578889967) (leaf 140204578889951)))) (.fork (.fork (.fork (leaf 140204578889919) (leaf 140204578824415)) (.fork (leaf 9445881521099734106334) (leaf 9445881521099734106302))) (.fork (.fork (leaf 9445881521099733975230) (leaf 9445881521099197104318)) (.fork (leaf 9445881518900173848766) (leaf 70927023743073))))) (.fork (.fork (.fork (.fork (leaf 70927023743041) (leaf 70927023611969)) (.fork (leaf 70926084087873) (leaf 3162371))) (.fork (.fork (leaf 3187075) (leaf 3195139)) (.fork (leaf 3227907) (leaf 3260675)))) (.fork (.fork (.fork (leaf 3285391) (leaf 3293443)) (.fork (leaf 3318163) (leaf 3326211))) (.fork (.fork (leaf 3350935) (leaf 3449251)) (.fork (leaf 3482023) (leaf 3514795))))))
def RootsRRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRLRL {f : Assignment} (m : Model f) : RootsRRLRL f :=
  ⟨⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)), ⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)), (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩⟩, ⟨⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)), (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩, ⟨(m.upC 62 1 [60, 58, 54] (by decide)), (m.upC 62 1 [60, 58, 46] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 62 1 [60, 58, 30] (by decide)), (m.upC 62 1 [60, 54, 46] (by decide))⟩, ⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)), (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩⟩, ⟨⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)), (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))⟩, ⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)), (m.upC 63 0 [62, 55, 47] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 63 0 [62, 55, 31] (by decide)), (m.upC 63 0 [62, 47, 31] (by decide))⟩, ⟨(m.upC 63 0 [55, 47, 31] (by decide)), (m.bitC 0 0 (by decide))⟩⟩, ⟨⟨(m.conC 0 (by decide)), (m.bitC 0 1 (by decide))⟩, ⟨(m.bitC 0 2 (by decide)), (m.bitC 0 3 (by decide))⟩⟩⟩, ⟨⟨⟨(m.conC 3 (by decide)), (m.bitC 0 4 (by decide))⟩, ⟨(m.conC 4 (by decide)), (m.bitC 0 5 (by decide))⟩⟩, ⟨⟨(m.conC 5 (by decide)), (m.conC 8 (by decide))⟩, ⟨(m.conC 9 (by decide)), (m.conC 10 (by decide))⟩⟩⟩⟩⟩
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3547567) (.fork (leaf 3383707) (leaf 3178765))) (.fork (.fork (leaf 3211535) (leaf 3244303)) (.fork (leaf 3260687) (leaf 3293455)))) (.fork (.fork (.fork (leaf 3326223) (leaf 3375377)) (.fork (leaf 3408145) (leaf 3440913))) (.fork (.fork (leaf 3457297) (leaf 3490065)) (.fork (leaf 3522833) (leaf 3178773))))) (.fork (.fork (.fork (.fork (leaf 3277077) (leaf 3293461)) (.fork (leaf 3211543) (leaf 3277079))) (.fork (.fork (leaf 3293463) (leaf 3326231)) (.fork (leaf 3375385) (leaf 3408153)))) (.fork (.fork (.fork (leaf 3424537) (leaf 3473689)) (.fork (leaf 3522841) (leaf 3178789))) (.fork (.fork (leaf 3260709) (leaf 3309861)) (.fork (leaf 3211559) (leaf 3309863))))))
def RootsRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRLRR {f : Assignment} (m : Model f) : RootsRRLRR f :=
  ⟨⟨⟨⟨(m.conC 11 (by decide)), ⟨(m.conC 6 (by decide)), (m.bitC 5 0 (by decide))⟩⟩, ⟨⟨(m.bitC 6 1 (by decide)), (m.bitC 6 2 (by decide))⟩, ⟨(m.bitC 6 3 (by decide)), (m.bitC 6 4 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 6 5 (by decide)), (m.bitC 7 0 (by decide))⟩, ⟨(m.bitC 7 1 (by decide)), (m.bitC 7 2 (by decide))⟩⟩, ⟨⟨(m.bitC 7 3 (by decide)), (m.bitC 7 4 (by decide))⟩, ⟨(m.bitC 7 5 (by decide)), (m.bitC 9 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 9 3 (by decide)), (m.bitC 9 4 (by decide))⟩, ⟨(m.bitC 10 1 (by decide)), (m.bitC 10 3 (by decide))⟩⟩, ⟨⟨(m.bitC 10 4 (by decide)), (m.bitC 10 5 (by decide))⟩, ⟨(m.bitC 11 0 (by decide)), (m.bitC 11 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 11 2 (by decide)), (m.bitC 11 3 (by decide))⟩, ⟨(m.bitC 11 5 (by decide)), (m.bitC 17 0 (by decide))⟩⟩, ⟨⟨(m.bitC 17 3 (by decide)), (m.bitC 17 4 (by decide))⟩, ⟨(m.bitC 18 1 (by decide)), (m.bitC 18 4 (by decide))⟩⟩⟩⟩⟩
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
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3375401) (.fork (leaf 3424553) (leaf 3457321))) (.fork (.fork (leaf 3506473) (leaf 3522857)) (.fork (leaf 3375405) (leaf 3391789)))) (.fork (.fork (.fork (leaf 3506477) (leaf 3522861)) (.fork (leaf 3359023) (leaf 3457327))) (.fork (.fork (leaf 3522863) (leaf 3162419)) (.fork (leaf 3195187) (leaf 3227955))))) (.fork (.fork (.fork (.fork (leaf 3277107) (leaf 3309875)) (.fork (leaf 3326259) (leaf 3391797))) (.fork (.fork (leaf 3178813) (leaf 3244349)) (.fork (leaf 3309885) (leaf 3211583)))) (.fork (.fork (.fork (leaf 3350935) (leaf 3375425)) (.fork (leaf 3408193) (leaf 3440961))) (.fork (.fork (leaf 3473729) (leaf 3506497)) (.fork (leaf 3522881) (leaf 3547567))))))
def RootsRRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRRLL {f : Assignment} (m : Model f) : RootsRRRLL f :=
  ⟨⟨⟨⟨(m.bitC 19 0 (by decide)), ⟨(m.bitC 19 2 (by decide)), (m.bitC 19 3 (by decide))⟩⟩, ⟨⟨(m.bitC 19 4 (by decide)), (m.bitC 19 5 (by decide))⟩, ⟨(m.bitC 21 0 (by decide)), (m.bitC 21 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 21 4 (by decide)), (m.bitC 21 5 (by decide))⟩, ⟨(m.bitC 22 0 (by decide)), (m.bitC 22 3 (by decide))⟩⟩, ⟨⟨(m.bitC 22 5 (by decide)), (m.bitC 24 0 (by decide))⟩, ⟨(m.bitC 24 1 (by decide)), (m.bitC 24 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 24 3 (by decide)), (m.bitC 24 4 (by decide))⟩, ⟨(m.bitC 24 5 (by decide)), (m.bitC 25 1 (by decide))⟩⟩, ⟨⟨(m.bitC 29 0 (by decide)), (m.bitC 29 2 (by decide))⟩, ⟨(m.bitC 29 4 (by decide)), (m.bitC 30 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.conC 5 (by decide)), (m.bitC 31 0 (by decide))⟩, ⟨(m.bitC 31 1 (by decide)), (m.bitC 31 2 (by decide))⟩⟩, ⟨⟨(m.bitC 31 3 (by decide)), (m.bitC 31 4 (by decide))⟩, ⟨(m.bitC 31 5 (by decide)), (m.conC 11 (by decide))⟩⟩⟩⟩⟩
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3178821) (.fork (leaf 3293509) (leaf 3162439))) (.fork (.fork (leaf 3211591) (leaf 3260743)) (.fork (leaf 3293511) (leaf 3342663)))) (.fork (.fork (.fork (leaf 3408201) (leaf 3424585)) (.fork (leaf 3457353) (leaf 3490121))) (.fork (.fork (leaf 3539273) (leaf 3244363)) (.fork (leaf 3391821) (leaf 3539277))))) (.fork (.fork (.fork (.fork (leaf 3359055) (leaf 3457359)) (.fork (leaf 3539279) (leaf 3162451))) (.fork (.fork (leaf 3195219) (leaf 3227987)) (.fork (leaf 3277139) (leaf 3293523)))) (.fork (.fork (.fork (leaf 3342675) (leaf 3178845)) (.fork (leaf 3244381) (leaf 3342685))) (.fork (.fork (leaf 3244383) (leaf 3318163)) (.fork (leaf 3375457) (leaf 3408225))))))
def RootsRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRRLR {f : Assignment} (m : Model f) : RootsRRRLR f :=
  ⟨⟨⟨⟨(m.bitC 33 0 (by decide)), ⟨(m.bitC 33 4 (by decide)), (m.bitC 34 0 (by decide))⟩⟩, ⟨⟨(m.bitC 34 1 (by decide)), (m.bitC 34 3 (by decide))⟩, ⟨(m.bitC 34 4 (by decide)), (m.bitC 34 5 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 35 1 (by decide)), (m.bitC 35 2 (by decide))⟩, ⟨(m.bitC 35 3 (by decide)), (m.bitC 35 4 (by decide))⟩⟩, ⟨⟨(m.bitC 35 5 (by decide)), (m.bitC 36 2 (by decide))⟩, ⟨(m.bitC 37 1 (by decide)), (m.bitC 37 5 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 38 0 (by decide)), (m.bitC 38 3 (by decide))⟩, ⟨(m.bitC 38 5 (by decide)), (m.bitC 40 0 (by decide))⟩⟩, ⟨⟨(m.bitC 40 1 (by decide)), (m.bitC 40 2 (by decide))⟩, ⟨(m.bitC 40 3 (by decide)), (m.bitC 40 4 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 40 5 (by decide)), (m.bitC 45 0 (by decide))⟩, ⟨(m.bitC 45 2 (by decide)), (m.bitC 45 5 (by decide))⟩⟩, ⟨⟨(m.bitC 46 2 (by decide)), (m.conC 4 (by decide))⟩, ⟨(m.bitC 47 0 (by decide)), (m.bitC 47 1 (by decide))⟩⟩⟩⟩⟩
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def RootsRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRRL {f : Assignment} (m : Model f) : RootsRRRL f :=
  ⟨linkRRRLL m, linkRRRLR m⟩
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3440993) (.fork (leaf 3473761) (leaf 3490145))) (.fork (.fork (leaf 3514795) (leaf 3539297)) (.fork (leaf 3162467) (leaf 3195235)))) (.fork (.fork (.fork (leaf 3260771) (leaf 3309923)) (.fork (leaf 3342691) (leaf 3178857))) (.fork (.fork (leaf 3211625) (leaf 3309929)) (.fork (leaf 3342697) (leaf 3309933))))) (.fork (.fork (.fork (.fork (leaf 3285391) (leaf 3375473)) (.fork (leaf 3408241) (leaf 3441009))) (.fork (.fork (leaf 3457393) (leaf 3482023)) (.fork (leaf 3506545) (leaf 3539313)))) (.fork (.fork (.fork (leaf 3162487) (leaf 3211639)) (.fork (leaf 3252619) (leaf 3309943))) (.fork (.fork (leaf 3342711) (leaf 3449251)) (.fork (leaf 3187075) (leaf 3219847))))))
def RootsRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRRRL {f : Assignment} (m : Model f) : RootsRRRRL f :=
  ⟨⟨⟨⟨(m.bitC 47 2 (by decide)), ⟨(m.bitC 47 3 (by decide)), (m.bitC 47 4 (by decide))⟩⟩, ⟨⟨(m.conC 10 (by decide)), (m.bitC 47 5 (by decide))⟩, ⟨(m.bitC 48 0 (by decide)), (m.bitC 48 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 48 3 (by decide)), (m.bitC 48 4 (by decide))⟩, ⟨(m.bitC 48 5 (by decide)), (m.bitC 51 0 (by decide))⟩⟩, ⟨⟨(m.bitC 51 1 (by decide)), (m.bitC 51 4 (by decide))⟩, ⟨(m.bitC 51 5 (by decide)), (m.bitC 53 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.conC 3 (by decide)), (m.bitC 55 0 (by decide))⟩, ⟨(m.bitC 55 1 (by decide)), (m.bitC 55 2 (by decide))⟩⟩, ⟨⟨(m.bitC 55 3 (by decide)), (m.conC 9 (by decide))⟩, ⟨(m.bitC 55 4 (by decide)), (m.bitC 55 5 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 58 0 (by decide)), (m.bitC 58 1 (by decide))⟩, ⟨(m.conC 2 (by decide)), (m.bitC 58 4 (by decide))⟩⟩, ⟨⟨(m.bitC 58 5 (by decide)), (m.conC 8 (by decide))⟩, ⟨(m.conC 0 (by decide)), (m.conC 1 (by decide))⟩⟩⟩⟩⟩
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3309947) (.fork (leaf 3342715) (leaf 3416479))) (.fork (.fork (leaf 3359103) (leaf 3383707)) (.fork (leaf 3473791) (leaf 3506559)))) (.fork (.fork (.fork (leaf 3539327) (leaf 1179664)) (.fork (leaf 19) (leaf 147))) (.fork (.fork (leaf 1277980) (leaf 1294366)) (.fork (leaf 35) (leaf 163))))) (.fork (.fork (.fork (.fork (leaf 1376296) (leaf 1409068)) (.fork (leaf 1425454) (leaf 1572928))) (.fork (.fork (leaf 67) (leaf 195)) (.fork (leaf 1638472) (leaf 1671244)))) (.fork (.fork (.fork (leaf 1687630) (leaf 1835104)) (.fork (leaf 1966192) (leaf 115))) (.fork (.fork (leaf 243) (leaf 2031736)) (.fork (leaf 2064508) (leaf 2080894))))))
def RootsRRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRRRR {f : Assignment} (m : Model f) : RootsRRRRR f :=
  ⟨⟨⟨⟨(m.bitC 60 4 (by decide)), ⟨(m.bitC 60 5 (by decide)), (m.conC 7 (by decide))⟩⟩, ⟨⟨(m.bitC 62 0 (by decide)), (m.conC 6 (by decide))⟩, ⟨(m.bitC 62 3 (by decide)), (m.bitC 62 4 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 62 5 (by decide)), (m.filledC 7 (by decide))⟩, ⟨(m.forcedC 8 0 (by decide)), (m.forcedC 8 1 (by decide))⟩⟩, ⟨⟨(m.filledC 13 (by decide)), (m.filledC 14 (by decide))⟩, ⟨(m.forcedC 16 0 (by decide)), (m.forcedC 16 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.filledC 19 (by decide)), (m.filledC 21 (by decide))⟩, ⟨(m.filledC 22 (by decide)), (m.filledC 31 (by decide))⟩⟩, ⟨⟨(m.forcedC 32 0 (by decide)), (m.forcedC 32 1 (by decide))⟩, ⟨(m.filledC 35 (by decide)), (m.filledC 37 (by decide))⟩⟩⟩, ⟨⟨⟨(m.filledC 38 (by decide)), (m.filledC 47 (by decide))⟩, ⟨(m.filledC 55 (by decide)), (m.forcedC 56 0 (by decide))⟩⟩, ⟨⟨(m.forcedC 56 1 (by decide)), (m.filledC 59 (by decide))⟩, ⟨(m.filledC 61 (by decide)), (m.filledC 62 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [2953023488, 36243148802, 37316890627, 37316956164, 28589718409222, 46182978195463, 81367350284296, 151736094461961, 81369497767946, 151738241945611, 310099059052556, 327691245096973, 362875617185806, 433244361363471, 327692318838800, 362876690927633, 32987764985874, 50579951030291, 156133067296788, 50581561643029, 85765933731862, 156134677909527, 85768081215512, 156136825393177, 156141120360474, 314497105629211, 332089291673628, 367273663762461, 437642407940126, 367275274375199, 367277421858848, 437646166036513, 32988838858786, 94561490014243, 164930234191908, 94562026885157, 164930771062822, 164938287255591, 376070830657576, 376074588753962, 14765690923, 15839498284, 49129623598, 50203365423, 50203430960, 134155721150514, 125358553862195, 134154646884404, 134154646360117, 116558165348406, 406867894505527, 538810364104760, 538809289838649, 538809289314362, 138553767727163, 261699070038076, 138553230331965, 138553229807678, 120956748795967, 420063108370496, 406868431441985, 406868430917698, 543208410681411, 402466089439300, 543207872761925, 138554841600070, 134156257693767, 270496236933192, 138554304204873, 270495699537994, 552006114447435, 411263256334412, 552005040181325, 552005039657038, 23356674127, 57720606802, 195735887450197, 204531982045270, 204531980472407, 186935499460696, 486042396954713, 477245229666394, 486041322688603, 486041321115741, 538817880821854, 468444840104031, 538817879248992, 208930565492833, 208930563919970, 261707123626083, 191334082908260, 261707122053221, 490440443531366, 477245765029992, 490439906136169, 543218612277354, 490439904563307, 472843423551596, 543216462696557, 208932176760942, 204533592854639, 270504827916400, 28725907569, 28725973106, 62016098422, 63089840247, 63089905784, 239721723891836, 230924556079229, 230924555030654, 239720648052863, 222119872073856, 538822175789185, 538822174740610, 503629212717187, 244119770468484, 261711956512901, 230925093015686, 230925091967111, 244119231500425, 261711418593418, 261711417544843, 226518455521420, 543222907768973, 525628573192334, 525628572143759, 543220758188176, 244120844341393, 270509123408018, 239722259910803, 239722258862228, 244120306421909, 244120305373334, 270508585488535, 552019000922264, 525629647065241, 525629646016666, 552017925083291, 452155967554119818597306524, 37488234020042450866333, 456992261200455085206605982, 37488306086433655689375, 29856974723799453842295496683983009, 19311171634843639299034763181101221, 2337507665930563637962456961192, 276876187542837179027984556, 280497946748621297888268461, 4161693304923361455, 2337443590943608688558549078194, 25962603507745050016945417319616692, 4053719109960241336, 4485994296852648125, 20771693325835594526642945222512836, 4341995670427078853, 3477187980321657034, 309521907741557948292206795, 4647736807289655502, 303501183946961, 333675923362465485819089106, 31288920875034642354387, 336094070185633119123738836, 31584104809011551080661, 353021097659567380011028694, 353021097659576176104050903, 33650104151658132017368, 33650104160454225039577, 355439244482730615269167322, 355439244482743809408700635, 33945288085635040743644, 33945288098829180276957, 34535655962384951218398, 34535655966782997729503, 5512533501747532002, 409067186688229, 391706724463766643239162086, 33650680682787769553127, 33650680691583862575336, 394124871286929878497300713, 394124871286943072636834026, 33945864629958817812715, 398961164933265145106600172, 398961164933269543153111277, 34536232497912635265262, 6089064631386116336, 479444521849074, 6377330196205408499, 514633189429492, 7295853388183507192, 7278050121679507705, 111948501243, 18986633266889553294897129575420161, 4594197247685005571, 170160738040838447601423226419181555974, 2535602256193645825450096726282, 2525698735436568861288082116875, 22068380843292189857609920607949068, 108816016638470804534857998, 891420807270470208267959341328, 1393966072005891313585665680595960831709459, 2535607095438987400687659127060, 20771713137713992532636097872105752, 4486080067619557657, 2535609513881102597475895054619, 2535607095439167551272239501596, 2535609513881102568887787426079, 37340263730895431340325, 2525698735879290719057111355686, 4594091681683837223, 170161874024157864153910905540753985834, 170161874024156654637885552544884166963, 227304030166014491901694260, 20771693325834561274770037698171193, 2535602251470702789456286421310, 28337567996603548832064, 309522645683343296409866562, 2297877871589778082501834740035, 2198793095403802821326351044934, 2080054402641839279612608376801642921267529, 309521907741522755330183498, 99064254796, 2612389085765177677, 110876397902, 116242288975, 113020539216, 86176993617, 99063206227, 115170382164, 147561671156635295549850405296306426200, 25962752021863400093069937994633561, 4594197216543314267, 114097164636, 106578940253, 110873776479, 4090308651047897078225923150177, 7007798955369697636, 114094805349, 116243075430, 2703815797897569098311773720936, 696951461847934145683128665702587133333865, 114094018922, 94766666091, 309521760131563365580149102, 270832296512713954319896943, 2703815797897605135904885707120, 4341995668552257906, 4990186322307715445, 7223795794145579382, 6953685382506090871, 4341929675571073400, 114632462713, 3496097423040248503044232188282, 170160738040838447600918911232584225149, 4594201648686043518, 2436553755900015480045579735423, 22717170342048119550463403786244480, 106579988865, 3921943964983715996342204371330, 3842715797746508644749377671555, 696962762638935159074661713173158262215044, 4341995668553306502, 1786018532904657977501067243884263977980297, 4594096082683302283, 7097695004579205517, 3297002176468226447, 110335922576, 4341964877123031441, 696973395326858697871029024285763966341526, 2535586541190791994123202630041, 598950139931196099836867516921279926243740, 170161873905298692912066126239391846816, 308307815698524033621234083, 3044752243523096996, 268412230975930273119015334, 4233764126655451559, 3496097430124663032834954891688, 2535607095586795555842531430825, 4845895190893957549, 110874825134, 2535592586410618522293267632559, 309521759915366393673683377, 7368016548224176563, 1785982645046865806446095994108585336607160, 30992789678530975436453546179891641, 4486128445322891706, 4341929691677397435, 22068054025910383940408691954782652, 22068054025914073577486797781569981, 2357267557271555189308433830338, 20771663615272139929595682694828485, 113022112198, 114096050633, 2337514924208424269368581820874, 4169507793586349827613654258124, 95303078350, 309521907741557939702272463, 29856974723799453842299890167157200, 2178967920740494672307977294289, 36454621705223176131026, 287752387290181791840145877, 114095854038, 86177714647, 36749841810949992124888, 107654255068, 128161191223882248307216863, 28189976018622125937120, 4305949273708499425, 7367910982221435363, 2864608259770290660, 891420808303109483869994357221, 2050276558464307756820955664870, 1733320387077744279796490441191, 165507709710553130562362028559650001390, 20528264722758957902355609271538160, 2060182498844019461108739084785, 227301667595365272741384690, 309521317301597208548676083, 19148773691803441130778553508631031, 26611640604183784937482479762412024, 19554610084607645923389050624250364, 2535609512110035015813586784765, 72754500095]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 62949817339089757185763120190526093083258573979412353512671182232436719425439923459851090338403355333015471759172908278490505883877618183617342719288943870788454650766259153862502336911810528200371621311197693931875361419393540440319099099505646680384187474023324434188850655780049869098209838759372918307025159911321168319511223978067487837653814000297631026129652694290007825961168623653494027113259009343521305930917954609101481767800895707453800132334002354211465631718155359509127821596165820150168932094582788095092875748364254432207037410580430763477030492011732483405409122001915868555299942002526850011089417181969627225172715743801059969908132474917375795366148500664175804149473247128510677857855290813099712427668475919987553685556450890450031841197957000691799586037833937990683413727047719557841258954119173925245188273686728331218065552715175337631329109619838074950680376670700372161525154863435387704659356775280094432011460285961170361571008788448210291706148555654486218269395230036066072839741724019883616825510007696337169699424764200691217900578820783217977244278329431960061375667225115815243274394491698950790538890422997304680080816009209701733516730694111047266036656174940984644280903933461037703391218258749551722447735609074779258138574636017408122282064952018763727826403705637157892913086711620327805591867920013780236360799301092088868253393588196321795500992973966209947349907906550201492400869645641299391879348332189930642789416778286931044335299929553833887906419019219836639242449709502607591750208524531982893844294973871687290623379461977138132700006347228904159665822848785513934609381453008872701394736162207624617380943809557150676182931210534056627796531912662014498861681525996487302311856627772031215975310497700811980772214007915992740323754382020184986937756489121884825349279967052578520395475826646820825488381988635718125240432750228201023917506106223462591083431832744913936749625896081253855372839840155162090708861248717395586252615026997198995397066279125062815653225785930581520216164989071941093642004465552111815213719372318366754950385048468884159217721778401366204395583738113324489174234905551461861296136529971171474476483981586348035168104641589001036558146736802114269424722164600407148410611925655920583085365892155260199306449595051510596593693247356329794552807632144631274567935815049872650996044770370411772507622702286996487184208153430688423323795929682972612078713757886538205667211383177229394355521053829047571007270095025474833011473420856554877789141885609074228194858707015973322465287434967385827816809375179916451317582703387448892326031720167847981643467683991098618163904783090983142603398858748717087713279146722970936280298593454040794698351249876239354488990971151207459183190901623952843198473557517699051828806551017557685759679918740302901155147634907615956526656179067627648667867523483763510283310619929431186806664202022658160698508400116081738841568830016749451946933439421794728482416323880209194841972683540737239036658498111625585589678013588825230937204161621628295112083974304477617418007700216767989214805927585629083258550405012084441294702164225018031654268453315756532612333673409039162477955691089679364694908228082489100333831776889631390587732850393318412422445099196045785189424440404402781526582757956830434482286839884897795816905958490563681216255270356117803736972201037195969858046956634634244041557864676444326242658199572842631741385470482535817472182402576131058613646717758805252034847756190312280518793730651375469536777197411819643731738527139338991906574103442756549217756653649816444283982408256862952950834239516299585978806116218412604421547623364359957311102794351784826595277793364945451961778608714997307382351111644622548702735671880798724476228245831007744744406882926274067251098925361951938356417743998704778203021256166987304188562027194053415899281979465088850032243529461418239532980923743508562155345283430816436101449439239632414410791373204070088845634127374883899883732337245936948472565113402482008206984068529757932067002207243475857845156104024372000033340334510956311058744881975620054031443311990957636441139532817494140837289342795778)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [772530199529268380138867921409, 20771693325836184624233347672642051, 7205886961638838788, 170161873905298692911435617877407273483, 22068054018656829184883491256865292, 2535607095438987380887859663373, 1355841817540776608745359685517108094177807, 108725441040, 489627354092752649356186129, 37340191666703249609234, 2060145021258005593267347264021, 2535534550886916610467797373462, 297430878405763601687351831, 2198814860053232779369416167961, 2535534550886718419098844238366, 3248479195432207288451746501152, 285334240503034159461437985, 2337458098200855695762349527587, 2703815797897605127108792685093, 309521907597407567254327846, 128161191223952625642377769, 1010229197724338242540376625709, 3188933411691041326, 89934828079, 696951461847953952723757231786984982450737, 851772872695809532164621668918, 36159726036811086172727, 2535586541633730295174879121978, 272040779574428810957787707, 128161191223776682304475709, 891420808303145517065596768833, 7224006926151062082, 3308021213146746178520289317443, 287752387182086604690231876, 287750321146750349220450885, 3621265772384653895, 696951462983798605926077764982827076817481, 116241502794, 309513052259431098070602315, 3441145982179807821, 29517817271173727425103, 287752387290172995747123792, 309521907705489559727772241, 2357318339682664901568280400468, 30992789678531565732257304057188949, 115169595990, 696951461847953957559460510245501681275479, 696951461847934145683128665702586596463192, 268409573888082166668005977, 7205957338973999706, 104433685083, 116241764956, 4288330689821401220373073367645, 1881894954818178465303507702366, 229719520333741153487622751, 193450860229511532757586528, 1633427147808094404879152092446149558276710, 18824334337289323978514790136091241, 15416433932924067207234250722185836, 108816016638576370537599597, 2060180081139792085641148502640, 15416433941386695608565637900079730, 2535573241531217159194674205300, 33208120994192310047349, 115167761014, 99061633655, 2327595686087580934484217238136, 116242485881, 1049894052832678383850199585403, 2703786782349516568134345298558, 5890906247781814912, 4486009690284397186, 598959445987807122646819913032512791908995, 20771693296819308550322025367868038, 2535609513880904410509552325256, 766340952447857187843473130016413831606549920041177740, 766340952447868084189968527341842176609651079060427415, 2535607095438915314496654971546, 23171650729718700085918, 4305942676640338592, 3188794843963331235, 3188794843964117670, 3188689286015226537, 3188689286016012970, 3188794843964314285, 20771346653048008763627949691703985, 309519841453954130643522226, 309520136673969680592409267, 287759176700890805498811060, 309520136673969689182343861, 2337443589319682461010925982392, 309517775130387494726537913, 309517775202462693835412154, 268414002115584923433702075, 309517479982482315373712060, 4017683683385217726, 4017421994785968832, 4017487970315473603, 4017487965483635398, 4017683678553379528, 269622632751087438440927946, 4017683691438281420, 4017683691440444110, 4017683683386790608, 4017683691439854290, 3981393197230068437, 3981454775251505880, 3981641704307823321, 3981650482950968027, 32617771131817820164829, 3981454775249933024, 3981650495835869922, 3981650495838098148, 3981615316028756709, 3981454769881223910, 3927616095328932584, 3765255599487980267, 3765255604858655470, 3765255599489815281, 3765220415115891444, 3765176433577038583, 2540322680331571961, 2540335874471105275, 2540335874472022781, 3765220415654728448, 3765180832697291523, 2540322680331965189, 2535528504486444576722788487944, 251482546378110312668205833, 251482546053851139497530122, 251482546378114711788458763, 213989463225483389888402192, 3188649703059755795, 2540322671741637397, 2540322680332489495, 3188689286016144154, 3188689285478355741, 3188794843964248864, 3188649703060542243, 3188645303939502886, 2540197327416070953, 2540126954376925994, 2540322671742030636, 3188924607005856557, 3873498141329134382, 3909597298772939568, 3909597298772153138, 33650680676173249549107, 31288920868433005679412, 33650680676173249680181, 287757110233195782534009654, 251482546378114710714716983, 251480184870609704674923320, 268409573888073368427500345, 268409573888082164520522554, 212794558642941571084325691, 170478908149190029101011774, 3765455743086891839, 3657228582597825345, 34536232491298115261250, 3657356142858081091, 3981628525200675652, 33650104145052200899397, 213996547099471266647937866, 213996546775207694356222799, 165642614574912352234804050, 2468269474676478804, 2468265076629967702, 3188858635233530711, 2468265085219902296, 3333026599868306265, 3765323785583465306, 2468130936211379037, 2468269483267199839, 285332469507516692287591264, 252679812396165522761749349, 252682173903670528801543018, 252682173903670529877119855, 252682173579406957584356212, 309513052259448694551614325, 309513052259448690256647030, 309512757039468324679848823, 2535586540748286579636283642745, 285334240503047353600971642, 309521907561374371651916667, 309521022117658833593439100, 285334240503047360043422589, 170161468049110926119229697732172518273, 309520136601859309996348290, 1393958759547904853896092289142432642372486, 280502669871783687829590919, 280502669871783671723463560, 280502669871779273676952457, 280501489100014571170829194, 309521317193497621741441931, 280502669691635288582132620, 309521317409705596817249165, 309521317409705588227314574, 297431763849446150641554319, 309513052187373504032674704, 309521022045592442388616081, 280497946928765282983089042, 3765442532841100179, 4125765703508956052, 3549128996864398230, 3837500125805286295, 3837500110504465305, 4125730486656177051, 287757110233186986440987548, 2139420336158699309939746149279, 3441161349840704417, 3441152553747682211, 3440890865148433318, 3441027209422115753, 3441161366483702699, 3441027204590277550, 230932283580475674310710193, 3441152553748206515, 3441161349841228725, 3441161366484816823, 3441161366484227001, 3441152570391794619, 2535598628972870446310038639550, 3369068566599308224, 223678138330812397652841411, 3441145973321438149, 31584104806807960851398, 3297002200358982599, 4161728521776141256, 4161728521776337865, 33945288083427156267978, 4161693328814117835, 4161693328814314444, 3188915811449770957, 33945288083427156071374, 3008701431572337616, 3188924613985244113, 3008767426697630674, 4305817321573127123, 4305861302038238164, 309521907705524752689796053, 309521907705524744099861462, 302267467199971058545202135, 34535655960177066611672, 3080767821703418842, 3188924607542793179, 4305830516786402268, 4233759695054443485, 4233794912980964318, 34535655960177066546143, 4233794912981029856, 265991427100947726281348065, 227301668694507496554763234, 265991427100947728428831715, 265991426992848141084922852, 3927616095328932838, 2535598630891385873171360453609, 20771623987893733871128480461558764, 37045277948697001300973, 288967805480879478575436785, 288967807336393311377658868, 19311171634843639299014938144969718, 18986633266889552087789476283421688, 265991427100934532141814777, 287752387290181798282597370, 287755044089764339914314747, 4305942654892839933, 288967807336496678357734399]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 7075874350862538664359629849826486164016926314732031660576846492264227009916512443095238644465287281880106009270910993251270246613820180597609404420540832605177584192922639587411400950656380212017313023479527641106843684447157000633647258690706304761948230468459761400077424270426252812357252389810223168856714799334422014817811049759064994565341415108181942831922401119886261419086715306730925662578968652404700680252566708724076749884830500418330331142665785188886084667953253006407416830283995070649282109293964526095149311752901101882725329123678009703113753015434803459358885270063651279214982723868141308784215336738025825489386569033648326687595184361539430347357724096288504700136742725133260565238722548446770875197699569554250155901242221597483854571549867137549022083268290717493177947396239483870163292598604812550566532150144228609963771926808965844226782018911655919981450818448236359562640757732151234915858209746359855480333172296410766602631291155066459451113388036441721205629303965649593747775572864291251683133831637080506390854017530164120145380475506211855300841487094636590454652520726058436358231604693781768702794435676053465128995078724228292827411541453135557828042164616546374516285696028248460814224286921410846586754731008891965911563882445610497890266569962121721108689593337806842622885932716265134868541077612842135198666069344501797642338995737688435188333157522492905997737260900054888714435531781750718950872434784977168420652369116679142869802398459695231217858855065715471886435056550959485286560897290820537496400072658245107855866009839078615951645975223245338183907903219028200392556402571519134848899756417850215770940020288904531820050321358338168378995457188117472600404945794196273402750040387711316229609775981269420476867053405625248832430094490655798181514815375050205921008054967693001569111131367265633771908602075307603790359287851236843175508573863224842991429765620257163958086327574050737523838612018500271685612586238731232899849424157358072249916731051775054012589550024129350349302336712121810447626503149104939946697975730520840781318357340669453961845183698862024085745164288848245053127811099049876303880796189649691870132128754345924867636818518851540591040946575485112312541583030811408651290443473090411914774979613118169605021059470368249390673981331171111295741255558750418176547829502194676420298375965963900947621605991875502560260748765575654677967497397501719839102250621519714832574376739752741489981824189405241102061307465395727839564879994405051104091869947424898982260771504494048505758389927251472627706356719840308757723553861184990342606710806940695080247428616337922768936726032722483173474404055771759748984651524038910552840509192635452654975618324491984237978596354239453049079841797156686121816953540171724266759207304015982996741420582191848694216624957113103792555682725096217503999501834769417557165646771407988553483537803671539341833183070736590135198866858179740300612302519811593364089497666069864966357790514965027885316232489497980241088899654493782572429323044509825774873254074091683950030099954243028552881743833494786917183932118404701532294946966199994500374138397033552139712354761911313046746872524027259532042287804553442802852299585769784055289235504218950270455671205384744521148117110937647466865290309031602009050583274955788801468502129749713936572793333697010685649718352400646695687401668480925595865860775526981092881683970813615068501414066411827926870587393798438350964934752960869818051424365130191050791227870145830802559063810173272781990859686950095455938073017861390591770129607908536291328371627067262314159434615600867051017199607231348939599042836664961311784095679487722337290536634757840048700652475308354044507999164571002360484069316400904206670510024122723719394365037987331995172336083592804465517827007316193)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [288967807336393320504464384, 288967215185069119869785092, 288967807336362525052081159, 33945864614548204917768, 36454910071947090957321, 288967807336393320505512972, 33650104145052201030669, 252682173903670529875285010, 3765255600024851477, 3765255598414238743, 3765220415652762650, 3765255604856689693, 3765255604858721312, 3765255600026817570, 3765255600026686501, 3765255604858524711, 3765220415117726762, 3765180832699126829, 3765220415654597680, 3765180831623550003, 2540335874471498805, 2540335861586203703, 2540322667446670393, 3765398553447896122, 2540335865881171004, 2540335865881564222, 3080825021809431615, 2540197323121103938, 2540197327416464453, 262368487501494530526188616, 3909388385120425035, 3909592894283191373, 3909592900725642319, 3909557720916956240, 3909584109196022865, 3927616088885695571, 309517775202445088764466260, 309517775202462680950510677, 2198842669479839115695202505815, 2535567196311643032727208334425, 285338963446048150155301978, 265994379336696616186156123, 285338963446061359327220828, 285338963446061344294835293, 3188794838595408992, 3188689284404614243, 3188794839131493478, 3188794837520880745, 3188794839132279916, 3188794839132410990, 3188689285479142513, 3188794838594622580, 3188649701986014327, 3333052988147373176, 4305718350762677371, 2576230518723449982, 2576230523018876033, 4305687555310294148, 4305718350763725957, 2576230523018417288, 3585162192466744458, 276876187398713162374321292, 4305887683875902605, 4305931680447141006, 4305887698908288143, 4233830072389604497, 3873533306106811539, 4017487970317046934, 4413996060066452632, 3981650488319677594, 2576160149979272349, 2576364672027399327, 2576355875934377121, 2576355863049016483, 2576355867344442533, 2576364663437464743, 2576364659142038697, 2576355875934901419, 2576364672026940589, 2576355875933918383, 2576355867343983793, 2576364663437006003, 4305830509270209716, 2792537441256215734, 3369033407191258295, 2468269483266413753, 3873533321407632570, 285338963337961759098410171, 3332927624226018494, 3351084974279496896, 280497946928769681029600451, 2972668235969991877, 3260968980865881287, 280496766157000580476966088, 280497946928769688545793225, 2535598630449366704487552259275, 261158675986180504375530700, 3333052995663566029, 4125695326173926607, 4125660109321016529, 3333066177724290259, 3333061779677779157, 3333061779676992727, 3333066177723503833, 4414004872534037722, 3441152570390680796, 4522025277055702238, 170161062381073117681406368095678174435, 4305718341635871974, 4450029255668798695, 4161763682258523369, 4161798899111302378, 4413996075367273707, 4413996075367404780, 4413925691322275054, 3296967015986566383, 4449958886924621041, 229721881805248148834555122, 4522152845905892595, 4414031244438541557, 4450095242204157174, 3369033377931728120, 4450064440040887546, 4450064455341708539, 4522157235899405564, 4522157244489340157, 4450064463931643134, 4522157248784307455, 3837394572687578368, 4522130830171968770, 4522139652303295747, 4522130846546531588, 4305958044297532677, 4305958048056677639, 4305949248204510473, 4305949239077704971, 4305949251963655436, 170160332353003264921788521560532096270, 2198774960039201605609480262928, 27599661940941261673747, 309521907309095825363113236, 309521317193497621741442325, 147561671156635295549760060590779798808, 170160332353003266989048960076055352602, 309521022045590243365360923, 3441145973322028317, 2297877871588534939454990980383, 170160332353003264922166894300123108641, 309519841453954130643522850, 2576349265979249956, 32617771131817819510054, 309519250959996385597592871, 2535603466742202376426998207785, 1584732519970919102451750016301, 2535586541190215636731166201136, 2060101495057081601962141029688, 36454621703019585901881, 154208135832402282897925299711596827965, 1584732519971495642368890639681, 20771663574154642537202271495591234, 20771524930924908881464650750498116, 259946060133111628267722054, 2060145019929479470275428357449, 2178967919116874929226134721867, 1285060425791654276190630001054000297022799, 2486288271232472401, 19148773691793552450962736565065043, 2535586539419544530183729714517, 170160332352904133005210667697480111448, 15254194488521300767853446987781468, 2357267557270960434848109696351, 19392320981155297266424431200441699, 2535569614162417430107802309990, 20515247543100524762473, 32617771131810303317355, 2327595686087418666326952383853, 2060145019929407491846227629424, 309513052187373504032675185, 2535528506110190488734386820467, 18824334337289323978501562706433397, 2535528504486444453571043726712, 309519841453954130643522937, 309519841453954130643522938, 2535528504486444453571043726717, 309521022117658833593439614, 1881894954818052311711613326719, 280497946928769688545793408, 3441145951846077825, 15416433941386695518467224320644483, 15416433932923329121258907739395461, 4305942654895003015, 4305942651135792521, 2198807602513638018746705384844, 265995560036324548006614413, 2535528504486444453571043726736, 309519841453954130643522961, 309521022045592442388616596, 4305942651134743958, 36159726030205155054999, 3351084974280283545, 20771346662726499518796429993121180, 2535585330788908728584646366623, 766334740129120217891696368192084253906257646485509541, 766339490009430654288167390717387502376646871828665770, 309521907561374371651917227, 2535581703125898203714287310253, 4305942642007938480, 2535528502124414535408690959798, 15253956771389217647043726767723961, 4413855324722468283, 2535586541191152596570631247292, 2535586541191152352470728349119, 3927616095328146881, 36455072201533676295618, 2297893584083225809989060007369, 3179184777706134166669339137483, 7079786172072465869, 170160981429756110749117638991228573138, 170160332352970625696915539905173951956, 154204727951759022481838877713252226520, 11419266602070874227546604788159097395320067549, 11419266602070874187863614168148393248429053428, 93546632004164601346978727268570690495517454898682, 13550046177237240766640392461915644, 19148456725939689698666059985196543]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 18985820296606465535483965013637344785303428846948126967593242818839482435909897371517130343192263618599126841378790705183144193697535792652134196882305817044340924473214886625853180213628732411904637798213813047099499931819353029764476650150343051037315684530266343517492510972758771046150655573369216465763799838086320304890865919593145683337172921785901059715240120334825833667143585164678167646437764681407266117590596122126470877658009966023916868646582137912044468372405473638559649684273556813819139060977203564849483782228030512214489637957638556895315791047563501634839961734760131664351688349699140225650054702947315075822869619115508015998982231004477047891159772594288662877796986623157788826521471069311372735607089540051389459656569970778961676117232320052149779006244642994971907715233168053187954710264886417782139322079201710589250871439910480800491257378857420095352198911872647887846326671185395581107019219281647731545091347422464574461991282501800694424956950900145831315452674731916543948313839656688228676100629279154547446981159849766089826448062027029758868898745892269246816091432564078767535343816939205912596804854824783400840935538362287755724613862411009510873405055825647460325403528370568309209488177240294065995749761833318616498131596959374313385501829595980064754479831674279111231597122511711993094003671553657177037898175429980295615387674264236847313587725212897434502187745646443125807641725390493624859761900769740687298894849376948569146861856099899409190050300981441232600127441760377129763961614967281939617826865536502006714403384257762617856021778449024853813572195048671442826218161329420972242682502889939192376764676377829475146122341155424388653391110899516664037209493713915668956529614571107480897435813045648329888535255477091777969983618451514567355066554388344684196130655175881680682320596677043485176695440295322038511689370925131516003418018298379263973867597957487981794509393730907008868581867205942487678704070848267399972134008678197362729702955638052732854121932738361883176316622276647133124074565054163372857568896532130529822690552129206155870119575288159670552025907664697155112808888313157915796785185978488207676043166484089426134899723384182277049286837791138256879200358575077196314827741837439151449618266263885392966528760107388396001704967075131049211903865907982577690001492945816980804502953034763584776521431318770900694530651050426663473928159075233801341607277973703605098684983008715562620417275712774020613976025096478634035912755240156861251946170174036467473412626832140016679089330444545957925013941895120112844829374264639126918680344443926760786414620447937487738633977457609739962563392133638528231423412443082290064718194808014316314382867540271497709989554502941118642077162879134636474037605674499981022948725299643534109066686918782482326065323853212558983894481858766625425220052607675359061961780423644019527651321819970142748093421468302896449249435114714336621359700829256240918982060561835911183974592944396838527878965046028482994818460132699627293009817241021210062506522661527882106582354953675728970806090364098267935581579891591417776852221152866051157820072327210153642710411670253971613213680502699924338603822048825121738595686543557595579175952653159693121667679281605717315871082011979187398682823270780195372854243249626801135469693693600738179831338841089232269997945170817145960269986884783852061294362766336760190361039713320905518579345111298076580326253990903259883619168658812475036304324286750732134577379853273666889266566053287842554429340705298174598656060875931580955546753458484281700974202739653587125149881903672531061480107538570143611680293916511368)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [93546632004164601346978727268570690495513965139471, 20771633898669669827913587602888208, 2535586541191152526205646280209, 696962762638935159077171010884909080253970, 30992789678531565443993942556644885, 2540324866469926424, 19310597162952133178106622731884059, 32617771131817817937438, 22068054025910384210657657361929760, 2703791618643090845805306058283, 1393953442635604759268369006583124854052404, 2703767439536114468502194361913, 111947454011, 99062421053, 696973397760896416411537729026142847669825, 25962752096817538850997489246410307, 2060171613640927802266523473477, 2297841599092084427477249955398, 2198832995563516145540457240135, 2297841599092084427477249955400, 2535581703125844035173357721164, 696973397761134109360380379437451138307662, 35273453656734243788367, 2337458098200297247216780973653, 2337458098200423486545349449302, 2337458098200405333608374867543, 2337458098200297176846962660954, 2337458098200405267637139805787, 2540324870765287005, 2337514919485481325738042201694, 4521990095902316128, 3441145956678440551, 4413890509095212649, 218000937236705274664644539967198205546, 102819731069, 5709682289067471820298855831950676913814017712, 14898182845067905609940721431034654736486176434, 114095003315, 421296577035720612218600690631005352640021106881580226941708441277, 113021064894, 2426628468426446286498499958465, 18824334375979673149183695580829381, 1393960088775841178995008425916647581980361, 1228113899226608630812138936012, 3441145956677916365, 28639554696389014273202082770327249, 2297877872327701882032567359188, 2535596212597763574395502859989, 7007728578034538198, 24015403003334267585545079154284247, 17850620224824718259678655260956378, 22068054023492532535399601993422556, 18824354183020596863168875810002655, 7277944555676767968, 24339961177120203982169250405422817, 40731654022604570400483, 2297868198411090562763542763236, 2535528504486444589931961521895, 32912919032591608125160, 20771346662726499518734839623587563, 20771346653048008691517561378838252, 24015403061363887644788582022125294, 2535528504486444576722789013233, 116242421490, 2535528504486444453572654339827, 170160332352887205681922275724937697017, 20810413596819610670846, 22068053984805873055860766882010891, 1049894054456190038320753121037, 2297868198706238496524829202190, 1056670809394777008848722898525227223313122555890964251, 1203363411468961852973272513925027807926051, 4090308651047825020631885223716, 24015403004543931401038843735185189, 24339961162611028003357850784143142, 2535596210826101460411803899687, 21105489440016006321960, 32617771131804933035817, 2540324879355221802, 21105561497601454315307, 4449888520324814636, 285330698061379751861819181, 2178967919116856675133553121070, 1862080656501741213910792673071, 2535586541190792097476491089712, 259948273562194914059491121, 1584727675708891803698334275378, 2535528502123531785898845738803, 2535528502124540636197451994932, 251480183104978719965976373, 2179035627817570765439863592758, 18012364472650584628464744766379831, 2426642974946274108458885453624, 170160332352887202140525786312294799161, 2337514919485571191021866587962, 20771623987872481150161179332515643, 18824235325049277457843757078812476, 2535581697221372627541961414461, 2297896001934864753349690136382, 2060145019928254499972876605247, 2179036835857532221208899622720, 158861569860352551224172192801498601282, 20771524945422867798492037239052099, 199392962378917774033081601862299686724, 691518244281343083802676734935060527978309, 93547301026541827916036058428621766310904546465606, 1393953442635604759260695088973257202997063, 7350072527049856844, 7350107715717437263, 4129908215306549972302756976464, 104432113489, 7007834144037279570, 7079680606069725011, 7079856549407627092, 7079891738075207509, 7151738200107652950, 7151914143445555031, 107651503960, 107652224857, 107653338970, 108725507931, 108725245788, 108727015261, 108727080798, 7296029331521410911, 109799249760, 109798987617, 2297814997556838663640997959522, 18824235244051099969711012697085795, 2297874244812192959687752423268, 2337496788549017624362499708774, 2297880289441291199971204536180, 1301395309280882401827870509148371052271480, 2060145019929479553840996423547, 10661041265323429516012471510356575942741333885, 20367673724659588142974, 2060145019929479553849586358146, 20771346653048008691517574265313157, 29856974723800044624501207652079494, 59179190848616466257800, 2535603467037836549418752874378, 3496097430124663024038861870987, 2576349278864152461, 170160332234136852080822576284065339281, 1188566314940663853926347118483, 4305942654893889429, 99062552470, 2357267556680538594069118719896, 2540324879354828698, 2337507670653398358862497847196, 2535586539419544543378406250397, 59621912717379268745119, 218004507406300869633558533587140614051, 154208135911641336370215142155966748582, 2535581703125898208112870692775, 696973397761134109364069890414766325110697, 2060145019929479483472252245932, 24339961177118580614634365438302125, 25962752021863695096846731642181550, 27098388742246435634211296987355055, 200722352614174895309368239632458848177, 691518244281333173028807534205086286747570, 34535385709015052228531, 28558900526089675536221342215968692, 2535586541190215636732239943605, 2535567196311643032727208335286, 20771346653048008691517573726934970, 158861569632506294769000117536192468923, 2060145019928326619139565688768, 2357306247029258980010930608065, 8600751951926230260637157810214850, 5314269552140490691, 990422157095772144947314169797, 2134469005859694749003435745701454906857414, 5709682289068120867316944045613556802548668359, 1257864359739487811379358472137, 2357267556680538523698763601867, 493260478042353178975541196, 32912919032586776287181, 484794308010173663173515214, 265991426992830518833878991, 494457301356523232541480912, 59030752105928597084114, 2297839181239940788443164186579, 752720740753879132505760733140, 3441145973320914902, 25962752021862809779247380339627991, 19148456740456982623156858487314393, 15416433957105092572871624823805914, 18823819338514878939410851131824091, 2535528504486444576722788816860, 1049881969330641089073049311197, 2535586541190215636732778780638, 5665042687046370114207266384095218100638849013, 488415624476188987919996918, 2535598632220308183156167809015, 3451261559076328860492236686080123535107831006709707568234286159239167]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 16109788188430562495154689157037167823063552929724882346058850310291846887331570022704419502572900987967007871238461207643418859222507394108201950146392591023524742796503722352898564332813384618763770455011823346948037903072812391175956690681854754252449318786487869123396348720368792863285745554432577990421200307570732324645374920059047140447198313890540958299604484709400125817253211489917467876675687051947239878005925552074768220745213196090100226790948659478415941794260217121075325973116927577035535718219844299982769389240849235066401679039596544450301350656137860515761306924869905916534230061823724434546088323552828670836596846737531988547539131963948544501231772370156115262118075349109982072053145470378312140306259978704805944465039502678874177311004011624247954804275894496345590008099834072512985626878235176655403514519309292877733797294962568531999192670339945427058490836277208548595224984192259100444142766820346029270229494668954068949782227390579707383320558529773904519290534625016932723835165266889374965162396693598593458832421839503068926009414042676311758378907367851626023454392853198269734700512495972895463749978439553111133625222827286800187775075975799644467394535936885765976647668585052940838150512559820990866193555178195199312095276038213229729929314212491954933630054300692718967348978895153130587152648868897902779136140207638869343048734292957346539226115881367591205196982944999166978546766513322466243429816304918364636160856323912733381565300426970338183602204877952717172415088309157897447222111474923233116886209511716671132116958450610962528405518162441989174014977797037489377110611384032328782649058567429120677610271324990860529116848183469449738771187195179780991701303253377173422001749896850471641025775881326236391637810675767083931378593732614236962077499732888459767293155383028673185535459235437558260671247523799740629352480573534726633974159116037795205839542239385271269772508514800983531097352376205503100626156269750130025104169880635230642040598550278320629187775241903300983851179243925933528173453106067457281557007040688751395905832011376748116403429474284223801041749207082460972526804703213820901149804246044239008631131462773667372256678791223754345036277144983882707571207920037914619509181573988136848100076263479530891929976503317081292888867651044511892088713880374477608329798644851047887049113063755940882254893759558041441392776281388502804469656333701730160146425143368451656446087596387431598637609967581892907700408290777845432632283433233062469266669124818531750363599236829653787108886594035144461335227800766029490989458945839554216038331847054314456163336519265884281318155726020690588458506445899893110604771683961494670220193208711539239398305088834391654989284501457492996287744969508531925944893045223747086969531101994637617015389863725029779277715580092084876690771697292896522606016381786812416587712231501248352088882983291067538336091572430702571494271575023555513299285499834408211780442228480191874433615528135139706184880173750370226589441805771580681129487057663401966794223490353437130299743563333238719057368676161238832066681942268309213980844430268560621911497239345792593358288134033705442514127960875583058070358882096289207367153907416685815072827607796158865884655609138404901060606676439450968086555738984606834753000265999529362169437082711796822783183532630056410297703501558703545500074840951880490970458401808776373643162953964700852577448720232308850253860826274113917366819765351225141077645153313765391251927726152886417411523169574991334645763977009837946598827554921613619939448722228025351636719824314175611061686628528325501575313277722350881711306138265669768574867877949810769567396599505689529333058655004)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [4001175750142882057173043288068, 1393953442635921680380906837273498514626594, 2535596213187284563294736488492, 25962752096817538778957488199833652, 2357255462403224703492628092982, 2337458099824385485577154598967, 2535530924109259467433406896194, 158861894359133021157828324988996032586, 1236260130768426148278836916496093746585183385119299666, 696951461847934136010689091135018992277588, 287752387290181789961099351, 1247958420835731862951499339865, 22068054025910384174628860342933595, 20771346653048008259128027960514657, 1010224359954790181413889120354, 17850679679801250138328677804349539, 18824354134656184083781184285579366, 4050609933913597853168197310568, 2535596213187284563300106770537, 5709518951538156823136003305291464479378511981, 483589071485436145577891950, 484790026870272112745191535, 4090308651047897095822405212272, 4706053881015238229109443133577329, 10616417987549315050763807159668356473118660725, 32912919032599661189238, 102315017151373505933001622186908083332161340708987, 2535598631334558231641151445120, 11419277493767668164403594924326520708347664520, 6277853106907136241254099638983712269666609553738247739535, 25962742157029449979516414812231840, 2337511298758914878794939242657, 298640836990745804093004005, 2535596212597529378434355828984, 11419315606723127258917357216493996398981093633, 11419277493768641739905460756022164191687678236, 484786189947515775469361442, 59178001702577609251107, 489625730148730629444016420, 20771346653048008799656746712176936, 2426632099630475114981438200107, 2535588957566818073172934138158, 26611551471292030678585439728965936, 36159545993970054863153, 154207973573052918134592383642197563698, 5709682289068607724376805634779097957286287667, 10616439774926368269729400073811279219729373502, 59822237494051238890933065288522078530, 2486288279822408003, 22068054018656829292969882313529669, 2179001774795568580009619495245, 2476109802223759482563888814414, 488415624530225585842461009, 489621598078064715842656685, 421296577035810411263703229635221259029478735506901654944434919889, 309521907597392174091540947, 421296577035810411263703213299008541647197697739305974663828249050, 488415624566254382861490651, 2535598631334684310440485263836, 24502240267034084713908012895902185, 28272734691961724019279927077646155556240126278669970585961443398601185788, 6277838137842526517604768379283338064404530982644515379711]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 113041792960122841985612227657351820524627554909228348611947805395904531639967661799063637367584003552413144344857217691125413240888974652947843710187118262050762166395715048258536777375342664064269643695754873779691858252055761033172922960437672472196716746885197691810907338808073044293192110731397186645764128809980617788764472908439554919894406942558735824516568607380268504506208127051693405028986617586222614836081874356722067145149877275944161065496607309230116363547528587094869309103908346590516766181738063645544154633658518779295012032075656137379188850003558836162190133935479459784762962138073265202205727835354608091029157397223724370598312838629073997791424673002610802128197684619457894176356750394780038616026298071898333098863192954188971152317577671911365259014634134053724099240180760574538205616028193975083425655447961197948676044154672487752895402805731033383371910404751548243120190989056092122586199805074341872712461916998504230870466415794496585517210504669863834160341135929229742125503520740481903750981192311280296899899963942406636069756767858182303373061339695518603984372969084290348991203110907058669646992509137690710102340282485327048821391078433518509566730585993413626787531295610225461095144544958710507544527595608050810044508622957018939516242241853581002261499503513534026003924344954134148817347869763698686117892518739123198315294206474503485064863547482628924269606357396370613333275958440837389764950878252492441892315192956430859265958777414544267694982732022902642069029134411123300631886046023776343145308347922712818852296017340640263314193702129450679012817863663943201047028148060068621856557938000303263755621522045404690351372247589675195299512547337864314911997489820702618728566425174372372238622260083460187868511751610950485340501107801982255826774799865710662390912298754979480107560078107778453065955154877098350281954521732886661690325266684715703981738041660958548805860187014903515631370503264808312432498155833812364768948789998690534371981343781029994540197611764698834330876119361207152851548742311335376931686221856862378971606492174979589874123989702580318382341611549295576297739261335730627012828499379142269383011971631308303558281551942200577970543581241444262882627897680611822937967888914788679114736907230046556329921598076667763539916805279369825292522916204900431627334856163547894311311124445555619879928619719214387874429877700509946164850037408115431735813609151221083049292305026535319542323620669662743427676015156760463046645275395980776107098285541473474409814582401899563064070707086069329231979684587907315147037670728979804012760439180932089186015139181226543636521533203688926132798864144530413146455896020459087910393135501442557681050591510857743511020405019435560827062119798203470030614623985053956286492010067038362367448924338931204188996691114628186505898247228974810915608773637971705369065328451926790573697450739028253427471174199582449621253994235889805824709863900822724210478307358001365901778421716682826307398144228889348327989834777327500320042227337449307816700266297932175378000192645901606777)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [36454982160312421849602, 2535598631334558090887020091932, 2535598631334558090882188253725, 2576349278864611870, 170159034140139353899405374532292057633, 12489930944306560906876874857156535250350971426, 2535567196311643032727208335907, 24015403015423525781686972854835748, 6277808204826867748256075580403336012476132183582274525734, 196730855098042842386652626004325177895, 2576349270274677288, 19392281410600092943811789486037545, 59769738840760411363883, 99385679877009561480026227734143901688852336122419, 280496766157000554706147894, 2337507665930563703933154630199, 4215745325804460600, 4288404439019196556581108193849, 59767901196167764286011, 4881923987912923708, 12132041001274104304084908534704678881859017281, 2535598630449078342168929901123, 20771623980639589270115496910658116, 36159834259530578664006, 1393960089262817137930951727350646126156360, 2535581702683176220599857191576, 981857264907189977982666716187461576152843330653526721, 103976180712942802710534851, 1393959423188327278333987887901985840503511, 2535567196015630295670635567856, 29856974740725743968868964479966011, 29856974723800044516414816594991932, 51427804813941700593713771154664138517723018531751890940369738, 22717219889877116118679628244327243, 5665004575420869330818056812885946399660972877, 28558890605644399778574334577089358, 2535588959633159482662605560655, 29856974723800339286011030179060560, 60211884228978627746642, 891420808302442918135768161107, 7278228229676735316, 2179001770810963562590529657685, 20771524930924908809283911410260822, 2535603466742941052527793937239, 534852968050690753680835222360, 51427804813941700593713771154663980061400499246659488107502426, 2540324870764895067, 318456518137311499138839488702431072838897332085968138934674475071364248935262, 172895135267945310522448735, 2535586541189062640457621183329, 2060145019928362647936047782757, 2060145019929515569440654629736, 170160981429700493962876875357635877740, 2535586541189314916807304551278, 170161062559392101304937067706565794671, 20771554602799635026935769481026416, 2476164204180808097871294765937, 26611551472500956462171267321207666, 1786018532904648073980753032910653939194740, 2535586541191152526201886022517, 2535586541191152385451512765302, 20771524945423015372510596271938424, 24339891873028119566789873865464698, 170161224818652007327713285552244398973, 2297839182273679039108884994942, 22068054023492532463342007955397504, 489626320444547584414063489, 2060125674164814729144091286402, 156867970829726957279434725111533935495, 2337458098200963709588591877000, 227300782998469403019484041, 2183432447663301632406951179011397819440013, 280502669871783670918159247, 36454910071947896265618, 2060125674164382181256839306132, 14720125258178344183506739271443899293939145622, 4288379048182891878979671694231, 59621047916287302736797, 488415624566269774144445342, 10348732801974443034279688963337673101177396132, 25962752021863399948941552289356709, 2337458091854238913122177784742, 154209109071069609796220332473735977895, 1393953442635604690351332930972075149237164, 93546988837896424566222631792554004975904491346861, 280502227149925902694226863, 26611888251432549219758815087958961, 285338962094704360897911731, 696973397761134129918908723650136883862452, 1049894059179133052320036920245, 2535567196015630361646165072822, 51427804813941700593713771154663940432811836356586427126422456, 20771524928510894200903976582781883, 2535598630449366774856296438716, 20771623980641212655651577389128637, 2535603467037386314801953381310, 2337458098938941770038559120321, 22068380834827200525276064625662914, 29856974723800044138097054733081539, 2727366895959867585059109780099211766338082528343039446593208498888258185985563589, 3179184780067605682460779092934, 2337458098938293044984031747016, 20771485312007653286898963398269897, 20365975797028741469210911040281546, 3793203032468739769020022004683, 156867727757770297386263191064871705549, 2337458099823736760522090224590, 102822878159, 1188550599347946925081322855377, 119847862585412454881298990809703529651649091148757, 488422708890709986844646358, 8844170577728779311229943918238680, 28272734691961724019279927077646155556240125991459417367666403335104535515, 1188557853050492613047138655197, 26936040305926591007009837739809759, 488424775016111637255396320, 2535586541190215636737610685409, 14809458907400877568325343530398266568638340067, 2199829808114022253121994010948559221070823, 22068054023492532463309021801257961, 696973397598874832531167016045873128020970, 20771485314429932180743505152056300, 1393950782881538978422019832964847504727023, 29856974740725743914876355076430832, 2183432447663262018326284342652958679440373, 696973397761134109362889677149202493217783, 3179184780067605673664686070776, 51427804813941700593713771154663940432810950912870889067944954, 4209150892753042062380757425147, 696973397761173744000165855818933655837692, 696973397598805524819832314203783342070782, 309521022045590226183429119]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 57690310514073422527249119579738084806376812971791077985464332454164292054596835272909036013448471439373915861671093656370028682942898829638523588665799904798456993355125776978394383751682694662058269890127386582147980461889424383075519883415305675211993234719790617915919541503297693282975723913031649243015081601149475452177898408264542905877630879441832302006282110694708330619426293685694269488916871095801404883618112195086482272184189857040117107810996034598102354359321080493188719569434391876679559497607919312386745105798054023851772749237293174250453612939295546183224625682132694443689107862868428536705437124422013111402372934057929257204568026698182638176010663182080686500233943249803130929841174416171823559707595705184515467782271984624518278193194789909763204392478797321806685428764823511538413520435328629709778094237042306046264160710683935726377531336445059689402088504009515198855032627016718462824026741898880923341209030283224677747771681075566979154094932375601612053381136357290959137134118280663664927245467628257901700479010227928311123775841212954399393123385595645584569947026909736349039299540258922191173495444367571130326000344794649762055247974641724904770534739202897264942008092350560069665983568885271796191123589132703881098770193557630608388481113281724290520245743115502597443957848427964416908381749196122571197332114766246193658058588225804748906845374604907278129772078300080805938132374050077839457198299473862655170152099789182039620057108141066642419251021467415265171555036161420451089917029328334408349182041825325069134144530163628301893008264984045270431726399584717664271212897124884389793107905755795060076099476341911507213639544157733424296500829312275263321075533716471538865404206509519311731695738609633091941440389282105611505043462329375403022559102683655776492913559708461431564395827560121792989784031513270285226663227232675199360813377122558604550745125456392746993003887576924880056754738018093340884296887030083498583723081379579816564817644012805683569589084357407019571075569644921390371539298640009594008956937492601639800018825271729943750404557894527974264926978036614337316213945951392873806546251029494326965358457243005761437141579313565352331649373394078292617940368656568735816947031084136444218283617215110576613248966634742937094546997729141133769907267614415859085433465856815712247730192127004203836636292838098985145095000745999866295688296505721065448461270079761797411675781980727958597519507449991292392298140676433235697338937477903854413946300021408842122483679665079273393401618817009929199805622345916915083830245442033137147157058381531451506190789303494646133593869116170562761167393903125366159554078305877819146911379572687268309335672722948478887775879992741023045642944763855791502205077038384276601723231797055052425115326810806437221080829972596280921562883076660396165958716569150315480200340318175604974851761345817766396330911793167303717837365974961692986783847465809594092289085998822083399587275668376820047066338400397787447376700361025278598674881792446699189198570275938441954710971172089535400253075250562706480805244992097637811803745687725126511442323451471312109654745726480733069754536253288473270358979117333719113078635373026124923192854445370199396304524152991984720294829227970566746246729328718718976917604474962961070777530831060499504385777498)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [159656301987812931042437264530847329449660719015663408723254676941073851717200890217405466, 2535598631334053687744861838396, 24339961162611028003346857010240576, 170161143768258679901514516401538505804, 1897351107350941230415390004183673659212648616528778065923999142422256386495519831, 51428000985348669434430238228030692657941594187798901932465241, 483579921197730470684302438, 1119225957147443119766388743271, 27098359020803094355197977560554603, 2535586541189314916798713568365, 20771485312007653286780215605599345, 1393960088775930351781610060207182916295795, 127329077423463715303939077880543456577906192842342208960716396869203088345964440145665142, 69429535443914703761133684873986220675630479383677, 24015492193046716192168374759070881, 99061898414, 696956778759917275674180706363260918832305, 4209150892753042071176850447545, 51427804813945721061413613476497978505129763279905121089920186, 2990996127232503985505847975163, 2060103912908684798025424968998, 1257875241105170327318731300147, 51427804813941701708903501508166686956482610775117452215622966, 59621912706385495498042, 2684448879902137659, 421296577035825388002980799464412553034798603399213791779119471950, 3654505389707286519624721767759, 2535588956533349904343361854800, 51427804813941700593828129956540384771788799186667018876919121, 51427804813941700593713771154663940429184616175884770573032792, 11419266592766277672675585772632753821753154912, 2535598628972924623646525103457, 2416726160727836142840430337378, 20771445705180540323270039915928933, 20771663609227956237800582339763558, 2416744297419774078210144902503, 170160981429753692897478405334027214187, 1393953442635901876968826581426455622655341, 20771346653048008763627949693279598, 143877817174753163081915760, 20771524930929336604458693447916913, 1743213024107757378757030583666, 30343673333377839419892039874714995, 2535586541189062640452252474741, 29856974723799306268347300490550647, 29856974723799896564153261149887866, 1393962747556430537910696046304720529923452, 1344954107619481164864635131683772508183936, 1881862310574007507380335025537, 26611521761940013613044678600695174, 51427804813941700593713771154664138522563002085339456087039367, 51427804813941700593713771154664138517725527775334675195403656, 37045277948688679804297, 421296577035810411263703224190703388294458482617913379713039506826, 212794557453841707422981515, 251480184834374173700136332, 2535564769898696755903724461453, 20771346595013665959522229243354510, 212794557489870503905074575, 20771524945423310250098635933228432, 2535596213187284563300106771857, 126945771375725736804621714, 246086462363988876999107623070539450240297151293696755496157218185413430451603, 2337458092001164351764633492884, 246086462363988876999107623070539450240293163609729207789167072848630975274389, 318456518137311499138839488702065697429575240504961482715008880056484317928854, 2990996126346934166977589484951, 2297829508358148511169507532184, 332930529291976023566785861828517061320566714885624932445312141635182389665177, 1393963412413916414669354182840646912712090, 2535586541189332929005179346331, 2693894144876241131035811061148, 332930529291976023566785861828517061320566715372402755679397512284923828673949, 246086462363988876999107623070539450240297151293716562536785784269811816471966, 3169205089604276505301820120479, 3644650234838350142494383316384, 11419348269841531728031736559176924971291385249, 2297823463728636350956746055074, 20771554602799634864579678668332451, 19148922220425651622898541632429476, 19914372085613408773804861234589262652261529307192032752355463990973587652556661956005, 15543100271418910559562875717839777406986298548845981448470199306695736527815822286246, 1897351107350941230415390102275363453893455753681389807212688802625475344803339687, 154208135911641336370215142140934364584, 15543100271418910559562875717839777414295189594060935537863882924286614253644775038377, 85077082745109147462242305299882319274, 15543100271418910559562875717839777414295189594063595698092910221617757308132545830315, 266532281208899125049676657594164780460, 1897351107350941230415390004183673658721972326481296290889947305877724506809474477, 15543100271418910559562875717839777414295100391082801575600344078744666714686521908654, 15543100271418910559562875717839777414295189615841667181032971883273732183765711363503, 266534715395184980038613384951398604208, 2535588959633159482657773854129, 12132041000611518735354764127613036605043416498, 2535530924108971113906584165811, 35272462746054202727861, 51427804813941700593713771154663980061400498472035953347698103, 20771524945434970015631453798309304, 1393953442635604690351332930972066558385596, 309521022117588447668379069, 2535569614458610311150005394879, 27451998140660752588224, 30992789678530975202226778574134721, 20771366472186161252558691468516802, 11419266592768549916612976165557217615032491460, 20771633898670112837995135714074053, 766334008753695510792269808151073779113498236951600586, 20771049489404237756460245084741069, 28272734691961724019279928539326242414843708873279624567650304462389026270, 15543100271418910559562875717839777406986700043939951456898119868860263883753788808677, 231610242596550448991778238817741229115469702644766376189089769331238109748717, 170160332352887203025591129110762266095, 38482852321233861903451415800555790170021638206640081922071086037595260770210044558963044190989254018746575756799]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 1357459368872374741336103795506875682475607877623122547417254173185847199676119112848768146795627946728835196828338492490147098561873708476578151353772176424232540492129598815679778758280575672765889265983255271215504597751151526676488567921371466070740339298845732488414746830202185464951156433492296299060104902650385331852422491994746236911059842965546659109156214215957300510619215312086900385184721051333824537526924544412549815129413137168074382751194608741982296718982749571845404191419404058415303777767529910505920232624023965964159074704901380058981046977517534977062153790984302933669025646632606188715559961839309200354376269859361104940595318939658250746936958855920060710675372211254177914044269109183347157994418118843224977712901348499235237781825667669036206136301502550437759655707739400077012110149883271100853097071136246245033483259512114549568897485034223569225980390252088657778632648607881626246010153975996838980362349206166868218607510677532809433351040187367247960722499879616115715352781770738557459590384669473283565090209079736720614048938279135354914914402799164543084142763075626163881745253936440551092249172659280065211364354844107876750356703980817976669681130824387309824424577804616449707466161828086941934758998726776527998226628782791761185413005136978978433491575702519921504586365264712566801431113410401374269173040111143992029311268407086652768528005964804350710026063819698073074275751228812670201289651063015884675526445643460249499362735534395088093909821276474554665200389270247721349947407145192431848031394679896266766056513428197888585759860692150081843901000591374521159233042600276823691671578694362727716434552998228673336239465340869193614990737863887944656615643282706945327206661756074964873888926822098713172623961747698746746236543467343749065278693610892077909934138423433254443302921239083905011051479433535434548197320356809462789760863728123776527843823742883175550839414148401049335737259621082233416947790384181762467048833478742415517980978311097456167244944982521581749670380748360517774619603262266145599515031120161511567376928161279902548836367164377891721202822819804681564780710733459494335247272174937014331121701160697488674774700046911613418781874934784981691845002854458487705714340787782030876716613798907634278382406655324652897914286535809371206934070612746935546271668931422282380094141880211724469023111656801084516464901407880204478090507123061992822307201709194904166227485988760015196014162818602004784704600753633647866453443444759760598229595208107967251514547587473212516243940721148648494436214380307219383425320605600485356477003428083084088925571357566897127644428971927664065503769708785974201743897815780660508078406859449722097459537080301715034394749336567904250180636157190709142896529682917755093744288043120565442130080453678292622231846853331768133262240212984777161421232331215481306186689471960459715350968425884949797213164554442665188802164440935092154177133721210985153718583884875387866557362251724192984241037416050610068825122757508203551328449861737319180765740269219189606652688229826973481499674896616926985376909676203298920672837235267517287822483615102345326952547271768613894049074840310129480348637669362303334981180278958036313969471245214629945204240111475173405306067291520269886106437738090910084263806566999290326209851935023084282240075044922402905054352837380074754507558504774)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [19489294676246695683891267642827607705549990167236192724875858937225779241517276765717, 193444660718164169470778949, 421296577035810411263703235079739129764489309314082350996667539094, 212686864563104973119707074282973339287, 25962752060549764262560811954511512, 2015940299685796880376689648193859176546996468841055782283986699775173496509177497, 2535581705044936054729453870749, 1524649773637478370562483669720069627846304, 2535569614458574141604223000225, 93546631955183879498564362741187599178715173363373, 59620975852096194780846, 15543100271418910559562875717839777414295189534157944570450265416229921184536632696498, 851804308456918786179294437044, 20771039542361560931608870163259065, 15543100271418910559562875516972521881920825272047493037779497430625749175683797884605, 2703794041512820998641948237503, 456992261200419896807988928, 29856974723800339790420785245888193, 332930529291976023566785861828517061320566715210143478850331722845935494799042, 75110388201605818484186083177116344009, 1393944136741282682736682466079160144535244, 421296577035810412361078479034935449427238967530818054390868123341, 1228148962355526549294227005134, 28640030147581239564983950168727247, 29856974740725743896811370441907920, 60358989631264794025681, 24015403000916416018380011912568530, 15543100271418910559562875717839777414295189555949976679626366552026481157487322767059, 18956918471200479021700222156656656530574614228, 146230333493091576415069040517923217111, 142907425762926676245476477252198211290, 14898672784542306814034274911276858702810291934, 1393942805241924460787688695643112204967647, 266540070129599432856499326616119582437, 7258237148291389161296184584730920619195539567179087486715, 886015276311197562079833691580986302118098817606524702, 30992789678529794556525481970999071, 30992789678529794556523282410479392, 51427804813941700593713771154663791869124576125132931512934188, 59769198393410351570734, 59768838006463713713968, 1049896478506746018849322999601, 59768765887296219422514, 246086462363988876999107623070539450240297152672920413166952531902998144884532, 2535586541191152385455271714613, 766334008843061869661055550441994690738591797605080890, 266532281208864066053171735778673696582, 266532281208864066053405938354607398732, 59621912706385494449997, 59621912717379269795663, 268533912123276806371067426603036843856, 960750286944347144303409930065, 696973397274118590758420271626216265752403, 2535528505667036210634339327828, 2535586540747709978145417240407, 93545962905586725034521519564195384708084106403675, 51427804813941700593713771154663980061401679676150618933469070, 2535603464676653448723030613903, 5709682299703729923327091353373306856221450137, 10527215006748052704295894415089535183563300771, 766334009378290663402223512803626108254955841460117447, 1393953442635921680373232883626044729597922, 15543100271418910559562876923141402298331774138285708772911548212670523242917952528367, 46773092961972511886986859822555545472450679545841, 1043079801402874751185093075784193295426156114963155300258723210789540765787628508260130627576, 8544909740056697027505973518966027594688512669390977522463709674097747746320082977498862304370687]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 82732226096546172057034010145506579930995596578912089308722696255437713714139931258434436388328246405420676242274254558438650861383112983314748952905649876516176621184082650355941605606320571035334249737744050362321924620947272785483922934970732181643595155289467653377718579594842360678086976442417081989188866423690155038458718375117397879443380767220842081878512500436697716654329208873471825700879064535781052938907552648601998091702048374907323523406287953064751465257228823198745507974845141587399218967176581515000891313870974062759769307780268377828042153883924951693109958814998599378246819911266690056747487968274305395447297177350143601498045202481667538633503004793787233901136558976338283736996067727371787156643778862155998419077099936649394103074742960605149681055438145643152773900018055867360100408115570053859971879791303342056744770469212674189810101068604139954598182565855339914764525446561318365927391216613204679233442583922751710833900398552923384750559613009780694970183219425527306682737615416493741504245143489539471208701888809284803133900663025835393856456670783782344947708535364704887999352022252291718026687603355777364380789573134443198413775695357501963447676442350024497635292333330212926980225314723041968964321532925257771502308086737593722339857594981197442808391425859487382308406082444783135769979467941793939298842874371335284267526543094995181202522021749413499590351498532478784486808655261675050596069952864660609458080983962353203129832996820796962046851795663458069642664007715194151739880687012970095183037709826856088861887959103779255134255412100969266694436661295682447485331451989327616243986989836795684276134889796419376281348078715605230692033208657811609589724112578356937295842491226923017542097298072286429606470622847414330451239563434731938041365215036614473114526329357293038887948913427858181186533151158244811293174579773395790441249723177624458669695083184482972579133282730613673698436139897016110532096341990446491286832518908415419993251578701574621314398494789922468191055115782135378689061227276713718198647409852849821785995223169001339556226224719654950636392189770694847461492860855408192762900245511143727750090267091182752214102529234642850405152558504374576447094633700373670666983024342799451473370847623081829388004823776821873957955727358187128315892230034625630231528307670578566575541787738633497372454946855588057882740256117545768960441329209949463474398560817346400622845411369396638776855348885233782912276344178144779285866218381573710551375242628462273706789370490962120882393308305836957067226723488191659276423788129500529518387734619002434141258043956384093966423333127300444400595134179034361564174206323869418097762167434116442539215813918470659014705891362953987074901881972512979738258366280648534270264492139668446485273448114031271261135192429444178169094945455450966724482053601528730119689979725582512434807390478771741321114633126759531492048057829775338421106884555136685418819524135914020365750909520324677157409783912)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [24339961197672090489566136931360841, 1393953442635882079590159767218168879390834, 25962752096817538760927692232368367, 20771524945423310250127230215692550, 421296577035810411263703213299007324663002561973331426934877102394, 170160332323304808292272996518011478331, 20771614065016438365984082518548824, 1101527943090237909726322891347770738601808400279871898, 29856974723799011120437723091214747, 421296577035810411263703213299007324663002561973061206558382760356, 333835154989142556343532510147435755519255635666059407146784859162212886061493, 2003779312559574779817875038258533947941304, 28272734691961724019279931096954107744588510857302480711497865661160137194, 41746722746226182023504025419516762050248802437389528082227574305829691894, 40640138354031531011332976206289138778819455396425035663898905738321273343]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 2686430270749039210379326580251687608363555724554769200668046553768968263939429303019253075686998310370616834175404758761031478651800871783070492353663311988433825836482915873760294280980204155170405363325577958150625437663304919190388122453625003758657979412667764046613199988389094773874743744784861721290173657385657426704149496010618390562214366494177192997587972906830168694722071002111703277703049707359559984016040761132222652654052311270609894943760594751416827135245929348964020727118214304110392527384231920077997709012755932399938320807730949082031895037597598702212143652221843852411273921011559089443478140280715423023983074979981593364810169788897062269569807916233492389068323818855478476692792800139956586435471873362271765361488039237623388686644035699677972925055690239459938639469851404034629474344000317853457320387027646312364841857820780482495965112444987098009240178374967883473531186788581427346649818257347354919571078225974259324176352391578830933025280694601379899211935898320710649217079791221291682745320917500458828360229780893289386108102859328608815644925923294520690731345084118177938180264829157577394877405366476168941800962114579800063202964376291074066002246241718697158009328489346030604341807196649435243541190006757447368482982546799397294917958424825920030650503359736622986479197072254010138230907258218757273399675947522594742022574998734391558818981314337305629089357056276066715680492958272719898976389749918798367017891959426401109264910377318045017420324688875932296491279862671522926160579656352141069339313970813058786324450186581782188106820088595862472166406873038526956650372610991681609749882004009478485638936251734834644852308283253453508204823352097799515286764194097927810661268737704837720325772122280087792522263794353479507924658646181750488477023819435020891146186031340273395948713204377851249154816291881756805448136080548778723155709007358389095779458693893593222999484403629948555338348098647137517014483471936891281156770836198788428105841494345302591241796383999264064782165156074654354347529675055422600909209312607918296609606500533158027549320145153452112550071610018399176198315154236001092529421841470941191280998310660676270746996380147056182929128067437950773867356499015894279141014134494399619105053829764854327191565681156446126769360221713225181442879815438025458154703653763249987653865374940270357101950241290678541876060886163210277898008206703105083088900527368916355500465422453325324256326679320931053036228904195471773282978312531158121724076066765994364502890633900250556052397115715828984611364721335302187667164305628134774340507136651542279877208197560092841054278998427377577670863184588838279891745935385019304634022198250126013037094771049821214095896849388185168143346834478333933891480157975937455745907593590494603892727755999798552069785068012818223781760637367446893901120832)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [20771485312007652241940702932771457, 18823423154174188574672089817293451, 526612886196651705851394326240202312838133178002909450940363776697, 11419266602073470702800505349271141346920637114, 2297835554462481915968337748674, 2183432450340609445712305338034396812845763, 19148892559433029966503385352119002, 2535603465562097023521988747995, 156867971245684482625929117592502805213, 1228110272006355867161353659102, 413071063216052742243862670511277433668363511553197658234069754593, 6277853106542474532018895573975537980896864784502731088622, 2535603466742940982159049761535, 19392321039183883569389671940367173, 2337458092000623915410228388680, 81160204827997148172600994407632993031392216597752885298111320, 51427804813941700593713771154663980061401679928352198066217836, 156867727836962198620291811660679881582, 59179190859610240557936, 22068054025910383940426286556750705, 19148456700549443491572253996229490, 1584655139273730809241371419508, 269190737200471374646961355993326691193, 18824215364465623698557852260508540, 158861569315635957263347276583548494723, 1247919730486561180818625995653, 25962752021862662079191798046827398, 24502269994521022055307546924098439, 588075062544134145538765227960585288852362, 29856974723800339700348799141028747, 60358917672639419687821, 59768837944891062559630, 244588337076025290608459886472533025679, 268530017900649823865203846482225832849, 2535586541189062627258649813906, 147617375052720896034358751122862828397778732622740, 2535586541189062627258112943018, 1224348167604776233594295686379240487027918829582590913, 18823918384599829795783226015622117, 3451261559077358889072256857171732552752505606136625295193251938575348, 2060125674459962511164720030711, 15543100271418910559562875516972521881920825272048157408566756146500190295111399646207]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 124284752952998623016103769774890657036654637062605231974150818473299687367023308488102269048445082664052410065372988443273745122304804386051167152602226307470502273337353958466451841589757398085219040547696646942121199083207884492523684609817690176409822831566975202735468450903549872010943391344300260347416576673492740134980152687512614552530932732898514564583290053342055797504202218738401468388469959159186497722397107597269497669382700909964110691206185142863833830190436518034658858987095128548948114645888508606589990558860451629370696007102326338852612662766054128975354796576158548669128203179186167102673290985459344455379694604068891343861620636373875008021645098327700065135395745825733512068844956388205169416958298002807984496304054195276099408906025923346000560238322955549541440958882938936626942398193296730962675571492405154990009899619964029926580893457287199040677895614348915882990837608960200870594021669701064065563364195805384840660538121713727004647542180572051751505358953194511377441773268901969745321760405198417551465581738854199230385321096235788984337949412352990380732948011919682449760246525191835847096616997234299463928035201698664047796148312133944427888971792445872046545384318881810730494967841865697879270040373617136891525770820600231992465885006586705150911596363978498299940295325910793096705954317973663714842768288132329212513144855174711011132547068404485579771771083776714678954525919635276609442423258944815877315273079452452237112343358911083721562443621501616121887059942138875222780432208920311766830086664139410897069425682296404963259349213790160771512825582859103753682585885720987019928851918081609913210215061013869326906704268681516400406141790689169893979744150960843836945374462340667964684449107907328460031340347562320838937580601106442228212490545132572227210701799155051954441005386899049801012170353593520485608224069686529309457500194976920623888962959358661926856838470480878017646704049333305553299289912333559999047135767725245148561013606307938378387595858432542349000573994594323041867634270379464657778942387985146570853970220764554861838729916555025474171494715436497023283955789956005888842008543485571010991224926708466782893793558349453740976208496737409263422161548637752377994482846629625935927999375029234367318319640508182901365358869162776819649983895600408988146301833438980227354577613521749113632773809498821008177895181229653853297891710119215033716636221037147313095641308291544677868907821482698497896976237216483258763970739183811374745708114367200236121802281918445261923949499735556779767239504977943238800221119829453497342882984564640233532448749310553183904519796342448618580007866037669598230982906095742998489405949345573145820130927660554038228823550058863722896051049646778782818018271244064155461870471834278988307020362642784102447945937660848347768091229838841231247373367898424034645735834861257006529391144638168326278336735304984601064307554050988202873428439484681)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [51427804813941700593713771154663980061401679063656670758970614, 127329077423463715303939077881146156445163804900389804818202616956693793574575493188298090, 20771524945437920341620992344892800, 51427804813941700593713771154664128619042687946412444969903513, 122040293452816909703165505518028043859733988582889, 14898672778560131795894836629756160619506247146, 2582540502757767550668032998757400084713884992669716169159729702865268511096564264642322374884952268864386537271480034815]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 678745755076562168040229638743069552913787838436283898189135424174517362632964400900768537150117498049075317458626849682806041808143767145903749204184423548300376060133250437157299990144565201973952565393504700399574876185216612029788695156126872794118570089693808164805519168961981967095489607588907254802952474602373463498942857427452722599078142679250674569492488914332392368377589155055577446357709150460503607454433763113004393281554922743171306477040750558664937928084528834084859383775864683231682821636046910007101222279479646702258358368485308505134634002911638233050946317064607531980831091314917659473388041256647424629963694947133941172031556823831057823615936152825933703555556768181252343490775115126032695264230662459879334250139661279256214738839996159949287294253053843727606382907352552702121489127028593882384320645272512064351992530124577056343321485932345057308420317894082846725130372192372849503766457000979084022897582738120128910492440302405771866267230139839804987496423493330940976589932794357673218162584569638420570896870032062176410903642388144549716906092878728937320841084728196481090430520230690651464053852317945284562434198106911050930708443810798049503244987171051555756852057464990267625373625120919933038747762187504332944973091484734645758607152059146811344156574152052018343756450208797146032076735983066144286468896826357885981047292105311281212047974641051904614036731960280968458547210147458850488190743009706413128719622483183713299464626281408601779460963448225025433681703911868731232954925522210840756592931635283975919219659828330737161862185309308601154656951129499222057919117416366683004044740660028463845899363525050311123451347454309810045483115319605255365561745564720237676768668251047135688435824305739683502381060425174931748318391648484720740207973696393933891962007847604386122004912008000414377694409422304246615222791418616692247737554447146451042728909314223092730010310341422859475052723514925523671025349407523172092706222171201149768049137003956311684533778457974014797330474443310062766125624187694179668677151375162753281440684606524223130758414441891581897770608093803683808504538330398369486706649719175557673304140009738289852352476678259585873009039498720437984778442466864654509084574991796439109291353530221583930038808762105682429828227063105866569978632530680441928837648598181748580947235643017413926487174968666651803644247917365118386898288136440490148710487258047108222340232326359410479510008001972743815488472513438170168604266684142107323928023313889627937246420453791435268292102191353796012380295279205069966846839450120269335981481426082943943707110358449433477786050495130325373576146952165487249117893474545519822050084329737503932715183927364807960740380619775798523695599717614069249005694335010515687312412349420939355643816581430841)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [51427804813941700593713771154663980061401679550049829367096853, 127329077423463715303939077880543456577904000411404018461441606306241725783667083852392082, 51427804813941700593713772484216722185779501841340254814774946, 421296577035810411263703213299007324663002554889475446856873158330, 5446330523341465048934000750791264403399366177125717835482603268089565, 370036526480759118971060030369723562600394395484642682830119615332038065006335, 5041972439251899998803395400992815539027690810611003892828627576104713, 5709682297708589746509658564120864355028838196, 67097657173839457949094358080453416661295824910079163178886995, 3288649080652513204936671976969502569444168552510674956733824792196142067502919517445199213800432208839334507858849113945, 421298384939231832380636954307959424157063315252143650347854079859, 10527214986814500932101796956865846085293549431, 3451276369422187170862177929690803602694662678547922002926454014650272, 10527214986814500932101801384192569547519043509, 5446330525149368470355117684532273355498860236668448073068052128507902, 22149480788073029620874840702822399]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 27403451845644157376840159423942466842094001252741776262388379338265677047568768016388902594435518903781102062076407147977302899540221192239345379555982113321209112334418885783455807869474851870946005970921799756005593567397085223638917473635775728040607096945039037890197753053736306669778797457956312229866522825392738575380831961273192837639800577457527329133603301132208482832197834094194808423460943487858543411806110429554658116806150094433506145020835406303844238310416658570002385583703552393878692767353232652309645180331648058238190734962233917806977958705272610886956195176468385237602307554684941702934616043806617753449480345354123084200248831282120898396189860486484477790029313316776118808671249309967573844210273283247083788471105561705063288393099520220604126020780570904341031028641827217551230531419166836057767448919389431192081371798205698743569566617170381902929691027533206887905910020313224157613043818701069918794311907379246782771383945116482884159306515166462903631376612254742067374417485076696589593104608294819022872379142071664640654054305716416774182779011991345454993137256155655196720572873426897750360762358246984139248952175488940196406630925171938048032175814492520296583431361713254205647498601799923404305017079819168883228338858906757351237858693989934104654510866362203631031516986547342828391137488063263833572800909942298989416628133223858953497756187392986128554977862519681334646017133998748182027201514356706066330406945832740788623866249471945683265037177622688826556468586875929387940009890403284930327951354516901885955717066000185632104718037493184457639114909873588438331668717521810071396955255420153872140125757582372443335637856671037488911767554709436914817563409154880827023066438172699308054684223166814019391183503296241590264485844320639309353928829199294030594762537918359158041958185946157411789125315865022928539879179584072595370551235105444134954507381740842422222010734185720601093445810217004030107569890203540099743261028128115491108723619724565325144250514706549561182020669046999481725881922557760469211811550607258812373043272991270589595750529994348015698051718345168912527673014953434605381394441376401133072806170285312236268995073624578415900441578706171789199071235925699019611608448627895918482777748178482177253306519048569268998115280083949326235754665060841948293818049227616411813141733819389531655268521800590656627955304551380535774621857245552804659555734472164661788101869423609014624593255764346353138240222362607100704573207153510938514186743852116734561530614104937953651243877427403751885161620847016120388698552330497992782580671394220650089673712809538715284790931201835343897171305394255745333445254390400694230854275129062423614298160854382944076800132541191881045503606525172)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [6277808204826867748256075580403317878589072151325277202793, 26611551472500956462171271884613994, 20771049489404237756460241326188907, 2015940299685796880376689648193859177216018825461507344765967690430612645202897261, 22717219886248567772404664603257198, 2535586541191206569397414472047, 18823898572717890141072689015826800, 24588919107531569350704816447883355021369330076480832728126524512605416700252443421045, 3783298311050687153974434834807, 127329077423463715303939071297721586583555254669667700031460001005444959771384997716208008, 175570645552926103591409496470742029210078387062926131343938149310584312434953130731153818, 170159196399425862488823578933936269723, 9168748552504958927012242972092830, 766334008753695510792269818094488497581627038941882800, 2535598631334918589980088347057, 231610242596550443165941162620077350918209511292900055623420942589698190911923, 24015403004543193513252696455621045, 108816016368347191775504823, 108816016638530184068901305, 2891964556475212830580196649403, 421296577035810411995703069702209719876317759647111377438351600061, 3451261559077358889072256946374713348173112005830314106165955480299968, 391731199607800654055318002651779709445890627998364648079813039989760479996362, 421296577035810411263703240524257000509413086648631703004926224843, 158197279955104343265212578823561750988, 59179443065590373296590, 13384336851744205249762077746644597380053856730425224562311849539514180111768055326539550799702487, 9346051564017924501822962291459055077662343717959973427484559239201428145532365786719306215860702, 7431833733293375745501466225945954599930361989437357527794156105992180802454970855843925994384953442086463993, 2535596212597493356218837379578, 24015403003334267693638067280947707, 56248226496150046322706517767291810561710581827049891616270847]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 375574530896813857396755185686961464419261336999560297903215490078183016366033842817849188636091199082023262548626334962801059417574101495573241588694830614616252567386514188684674162577448427152419507559283240390424906550890255875719029074569098368532909968611932396291840946786682777585501217709055887266468956772010934430268571420897356818808923729168558130635430128139980460167144311125089430834913719182020459095662696483063684847887464449561968472029819413174071074992489506924717392997193143756979840359527245208565386196453353246986864707179912968583389799783066544645869291371471170415923056963250667867290065741948545312274695359761384353239402890215028531801944640324692585363195511754525614537525499742357299746006071632099159320550498712272579295275012769586930251022350426719891311644325632349755775275610955299346841638692621869554619786024215519647127818162437695703730155844485739825560674140667105155231447427367785778925536506698066458937175518384247646599064657039240298525355482279032437243124710920040872580979441239708113340479824697410287331298766653989235798380308145615669630715574262290472042127537277836441268790284093922359773140442125765627915021058238696906644081777202264247434531797196188026673311817651527653155526405167758444763204315383169406539876831076828516906024282304700517689790073233210772609240715011580847601021464926216951770973068797694637052472505735492058181533810830161567553534125221950864087797680706721120972051321730623366817570667649517081058094574597321657919589495440029684727270529483667430630615556473588757261150987048560577208877392944941073681094404507648335064229037302878475521778301507650898462607021444523393381424144629815872176129114444300013387019439998818341319043144206875395744676476603981026959530527385414023760660066097326318858561899094363357035838639759995679322851943180973665038338517818133148974454356788937569923917053767712346268699872067143710183121712569013148479076610699098154234906862338786859702840072437568012501350834030497783138543268008732443404915746116387359307500746027859391811280247650221364761215232508754923399076748545437143872467758731307158989659211187297658786842951623386791512877368981771718202611649164682617025756156222096900295724426996681950392975052822558361782758088340950906648099000790236152853519847005682900973227958285081022520813688159045763450856416288249331993190171217056967701156157572449331604605058380217276250274583099320168748020718361164549919922931753887198205135998020771410650966503451537856579638813478785469723987909203321510929358719525752708873106112411596317725888537529862762948621475913984196162274699133348579499286597455314563302205311832556706868625977020906647863320846126946507721231409713640934939833189146162046099218299405424576257429692150638281290641017246494135624987222606072)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [484794898306054398140459573, 2971186667128732985177879718490, 51427804813941700593713772484216722180941289031068577709206114, 51427804813941700593713772484216722180941584719405712346491492, 2616206490292044037452481634490871374798943338411726460467552630904850029174631018, 2179035620732868011873547528812, 1897351107350941230415390102275363453893384974949070341142762323326803910668626627, 51427804813941700593713774478058715858315098729052739809880791, 51427804813941700593713771154663940426766322012960525650799337, 18012919148378842666404392656972522, 170161549426337339433366350341510474475, 696973397761134109362889677157998586243820, 15543100271418910559562875717913349175435926943821773489398405449274611543516126161646, 201437342709532062497684621229012091367294010288224261932701240551304960496771021580544760, 22717239696918039400308247250610937, 158197279955104343265212578823561751298, 69999900590544460834953349052917723766798022509837823702634139056603549705947861392456251954629454640, 1043079802253014755769869114721975983653314336883590003233322238369513083419880886290764049234, 2436528365948307702699026230216, 231610242596550443165941162620076637272573788392055291826410282354969584118750, 1633830182097681304902597381182202431319722822833292428764435080239998882610769416262496594918, 60212208527737974402024, 24346085496003353216839883709530415158039029221600644515965830459409318242403723291626, 15543100271418910559562875516972521881920825272047492551179959326551809361773580561407]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 1468997055370437221335461797709584698953014667328095079765265137548817390007328355465237421823551457928126229193731571974056103798496059259193445378456075765349328236905737171087971909274501145275622199699252904799353487127439831249347173451655391590402473185739504413698404686538258779296091980997784816094750470844981896026796026295911281376492332411987636864739693913495513017769290728208603952797027688576610801177551726964978319159598277812990503010281373093608346390650485401028850433035169041587282877183773681517964553953360681792273535019018736810894696422766150093284381116044995707492495432309837173861421198402199444829346895137968884532776197791335408756420407057977435997897174681342162401579438000795749633891163601826095741547986853056406355676745342562120555923323178541309909869088348436286541141066218840856621080698338585091198692903244202644823074878844622703793352080921806800853831234797730559283017414656557299036141458150346919411823954490756928386175582400951920063839009792956033165963602374054829702596868897484915392806962002020260289064683971001689599819964247137022473482094514431969455086421784990437880894546967567897493598035869330376974814596306594902620284251861770936683709371870367342845670806821107668582736266111644695151963886198648318586955231302196415018821331119333027760039472506454764445650561225233573515640414139914883239090338788746934738833229823999759757836329176215477266026762765766488716352640608496235469265448333863356590430473336830158930423956459484254374545844280840897212711429758435604357518779814111822766344763866340937158118930081121222513529312828251747616421896519303580238417643860104340797879290522352702480909035607126278615876145997409956572222559749544347905813630154162934969600545922100813033161020628906399168322574138084512915799706985756928151838962746591774370286976604056956260022732783238902086162230831538083446439683419518354973187097613889086148092632280277646754518104125967395901398695010745607095465425428520033727424361405081701332068492149254025351977322734209329491776083413721039114569544135531319790560078683524593839274226067763205152062609513485012336019616344044377852206280471721769851018708519846551304090156246819111942099604106020391627279711811809240233138792693603224994419956309776953318463017441297516447970454856922846585452913078080494257628367504848694314798279944823987209479489439349449583896700774097876477378382570076985511267043349252308559769115091031226033211914717177433528205239764386641753821233196941785515866972705451080704800482027924375926381800494312543909138375991183712102981744875042482097201034466424026541403294690623963026188806469006049621061633226078888753063395452185539278951728534252523396466188055376071318540607807447375983916982189784175835915182771473483862246121252531202819748924696)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [1043079802253014755769868926002349313598793867481331174084059250001515584547390098093679848526, 1247919730486525138823172303977, 15173025229983464511158774962007146, 51427804813941700593713771154663940426766322427291691368885451, 127329077423463715303939076235038899256695400628569506823903125137736167414954006587649229, 3451276369422187200805426062691949723392274204096296203209303202409688, 1208809258243283045623440007655456542043399, 51427804813941700593713771154663940426766322373248495840439565, 271853087890112113547679543512110247184, 1043079802253014755769868925997411996286207534322050612412311176729686670774653838675522268438, 17687845882719808754928201461804316, 127329077423465527868549149315857078201745748807763032720817458084892983195415720392961535]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 47184631771973289806337916527136963211365067918689267399884201818114524138460617272336114423682081312832947179496359026913880358810827806378353999216532214369494413267933458674310115750303249723976222459126439924970989562247266145861317982766073956514568921114090737619700504150542448718367927797016688041045094503760237859743035314064770255252143352118180591613057855512523839189456238986756565324834603061594451284519474472307358537119625959596199718836523216618759061278261314506117303472558535021767307061384109996644064452747099014467465804694991816004524896027957527570738172428402521956453948710330726895351034381864574709888997177810876098896244394888956666909053492496174368101427323573993923797435579716566224696131874164767755324101807962344746872806492028644300284226505569538535293827374238621946972049124393409691252910120511528474147647482060118989477649202127907204049897452604876733298942367083059490688058901091070717841917283676021577428411868896700504585329420913368353507895725258026476360539098006296751477484908024740087367593925428370800621678399608345333310474047861873088301708793652933389077603494422115795127738915960692045431402937152218711998920263814242895335902572440199219896500804866323951638778140627182581467865612621812835934678839850063356245964039313731614796411066950004882383725385119247952136882701207608348675385536899772946663786868668145843994147756245465906169213187549103589405999578627089310234611143500833369402545416416126011070116406747096732811447630771520760876603456247346558002141612631419311290626129525134528805992398602022193978059664237435069427034978341981571011459178737203671688883639858455197666762676451674481185433208766139101713198243662145216742782761127060489943938355791570551102446043832748209072528750581622460480968831963300511350696867168975834672789665229607445301707092171272796563261670467481414901334624021905496240130752855285668486130178136115396227334846427963696377020070243912509082217994143929250363373763359863741760148871702592949241824812709303926999444212300973999357230744938248209888597114800513944027333832221123317530877826522848529950794319304123887569918919652098609724712366711830987920003152900847651147881824814747210673428529534335040277181969737328376639297326014610398441636471104389244476336837452248690340863979083651584934171792355973949639821937604802171590641808552328983741347996133581395296713532113027093868337548008604375120190677970096009489103087785637812892089255137694941152582412725348175942974830223351342324897283353607022045251694521134505386882470678538120610646212216486923695361375696260774565016946145616265683057997287266762323722184866225924753764277646502326331441736350591963072661602991075169885002137606316197743779786663252303192323632578595881239975793253529343064530620824523426715747812554508577580452)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [2535569614458610311150005399056, 2535494646297624477092943965724, 13381035166929634655649252341682638786333388322, 24528922131245789387943265683427025409223029097638977604908088543047907095321632353897, 25962752079897299832976129221504648, 1897351107350941230415390102284344381767080921106871191677120096652163583106920087, 15543100271418910559562875717913349175435926965599844972338467110930586419149291695783, 1897351107350941230415390077755434800039163241216085952876554656538603501497397004, 1897351107350941230415390077755434799325517608151559831376755022404276546272276330, 766334009378279754425790476123451298874020220321443713, 158861894388749276589372254201884979077, 154205296017713260287461359781659226010, 170160332352979090537502972072613064608, 18823720296050358060243661689401254, 3666974043309522822485977755047968778614597990943688919822949981663147, 1897351107350941230415390102275363453001224479968701059692676022978992504205356974, 1862055269945261261422385311663, 12283229308782601068073998172889743980752715750873839296800137128261848213919561957631894353096659, 14273173909760901140760396682115557682494353369, 421296577035810411263703213299008622766932591588226161348360843237, 93546721207167995347849897920603750451656646733814, 1897351107350941230418604763049490305245449380408168933228690963598083034668642303]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 1870697291877850865246554908645418479480850129318621998327212955194406753372446033230944790402547597419888179455514317795535194035907588691043777366695002321085458943378818421537242724973730947117033665104752916430909309323845975206763616799263554076566196337688966461628005821480557778122976648999361132751267633399546843590130333103668768235213691841295653262109661328330711420290948438755034729529629941997703022800887691819212895718369426394173160817082441773022282705392228578628169976196572246931477375001386741080001342969750311118765378210741382736771060908312058244005169013032707469656647019598849874245621018675248357870966530500231562721280453525642750502604155686368948961308469940003610747169785898354004900447495111516930629860081137855833656837867308205636740503626121501276698180112837539916296678553507825325219628928742452054097059410682164235125513133162286132041972042869409164035263646030079010882477086163149757258054980287495071842923776031615540675845221499391795933328489569575057905901225482896576695379726623560338029994727265708502997573980779587134990916223188961023376427387918810703574825079127618926787102044428559740638600323017472083906374807794524506491598839474412152185683925582550607847731985513643850006834224539757396941588486283552117114298485837659223289267123365344293978995316768959749109943459021236576755728952443183307687162267557472863184874134511931185926164236960547647775922244144192715722343650740035201508183227184053331718157484595067133089850363020191516956025608926648315671652969451299205799411794200724634602869722351103680905441999127278644320617536803172954817684598533627470063997752435902472859863711581571256915237450509133837615680623331301053252392335682482951306671848700838602887427975994948975165922986583197556965000718269972042775095777651270232478758409211279400797604325342331257648945092846206386777823255190361976037332227108672663014177580936341872975665100635687039582060011032605938635754421981306271248115435004848878277649212969145596517301465688043114142287241577839317817945411686461104287426846382064079633458736019234988499064209285092056034399103750878003708850815391826934899029179462958843116753432100723555592136943327100958024225344617240718868042454761471378199283134000790188535058105358662919248076098341049880357804867536911566195060862417387100075340772062101518246665573812495612989391708818965713397276748227242761585268660375387023245787513663490425856710627446879644426329091005175676866873930279925688201683711777031998664103695278233639002170104241407647870126074212079534648555988482019392716487668769852545495316143372534111095625808047767534744747885607791405045617295253807493892893920839463051733084240176068410527489108494313010795287952795702937123375416316010048121480586612867223010131394191399740504760907788329667395442423825766009480612931689151211003289835467265841368536238812110406611867550888841315188081836)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [231610242596550443166333589233593549528193711939742325787071195080430329573413, 1393953441499789796068759333289810331578409, 1393953442635882061456272472998736090837043, 1043079802253014755769868925997411996286156639353158627083262141852388578367778153954363715664, 421296577035720606370988465869709863051643967765373568478307987537, 69999900590544460834953349052807295825249172303191329255803772608295321001259696202315351353773666458, 766334008753706442368743552155711418708528629145284763, 10948074437514028622950037357078639598261600081542711587874687209029951633682683502463717212434651, 15543100271418910559562874914272606720302351447137224248370454797665383421818572419305, 231610242596550443165941168607849871355021974741809572517993933953998145499389, 30923274895180803126596778519724419494984607353828093687972037766266007840, 38482852321233861903369918447098137212326432406957144018447907476415566498895468318045199684909586176897909535039, 3451261559077358889072257436991107714223990632980908089426592993423754, 127329077423463715303939071297721120692936382747909139805352018737267423335527694851125650, 332930529291976023566785861828517061320566714885624933656894562616802234118547, 28272734691961724019279927077646052105747716390977003719978470266756084116, 28272761658493624354355534644533564963685183100361295077373845689233879445, 36665527855710552197742495397138904678734684064837301075418789274639020438, 51427804813941700593713771154664138537070111272196659842167191, 51427804813941700593713771154664138537072178172224043767083416, 51427804813941700593713771154664098920571002500798604720779673, 51427804813941700593713771154664098913317447583110829672542619, 51427804813941700593713771154663980061400499354745879164400028, 51427804813941700593713771154664138517725527000711140435603869, 51427804813941700593713771154664138517725527883421066252300702, 51427804813941700593713771154663940371149093194562080694514079, 51427804813941700593713771154664079096603346965205097703584160, 51427804813941700593713771154663940371149093194562080694710689, 51427804813941700593713771154663940389283275690747485382619554, 6277808204826867748256075580403317878589108180122296168867, 51427804813941700593713771154663940444901095363385050652258724, 6277808204826867748256075580403317878589000093731239276965, 51427804813941700593713771154663940437646654893895346488652198, 6277808204826867748256075580403313039342955976745432822183, 6277808204826867748256075580403332385697844672964462031272, 6277808204826867748256075580403313040229102258224213307817, 6277808204826867748256075580403332385698547238905184039338, 51427804813941700593713771154663940389283275690747486456426923, 421296577035810411264417054952661884687483710461351476161180774828, 51427804813945355686004280750606128665205819952525353853694381, 3451261559077358951938751258809704682305136014695096888528399216718254, 3451261559077358951938751258809704683603249860335908620773701335167407, 19914772263073812938576245095913452677670579564640086904971540197336463767540261401008, 302173255588313909157399818934122655682958023167555415077935073961383467364786, 300364004193980843603906522293361907090082906764002068548775509102873310278067, 271415981884651794748013776041189930126765408001156258705092386748007144894900, 28272734691961724019279927077646052103089098199558718201423405537317499317, 332930529291976023566785861828517061320566715129013848898205886538941769494966, 296745501405314712496919929011840409969668220392297329360691315611774518309303, 271415981884651794748013776041189930164877034069886741775990831100318349177272, 36223816089515956115346671021953175047119357178283981397132561920729199033, 2727366895959867585059109780099212862642754605715094220570145270840142619063660986, 1499385807659605223208879965747182869990458638450161854941961793498243025430049480112574607803, 666480773519902388773356232706881618458397308857290592141569110460, 666480773519902388773356232706881618458379174674794406736881201597, 32248410193764591373784251645281608392490342515044340212136920513886958014, 13485052050134259252032665037377632238462718081171390111471597775667302599104461267022800604410303, 6277808204826867748256075580403317878589108180122296168896, 2971934264648846828227524866886037006596670083274900149584662865351564805534167489, 332930529291976023566785861828517061320566714642236018410565688277816681738690, 11419266602067060490728870452030791689316479437, 3023895964694092470923852346408687166925906406304092033131970819456079215912071633, 19392321088756927326595239915041234, 158861893972859456402429559615387546080, 20771524945420801474905606087520737, 165130985907934058053371196351941111225953028724943526874880894744267983380158051030020578, 2535588959633159482657773859299, 664835268962581182731201263524324268151562361156268725888223064549, 2994253189849339524895418174246463062515469290230174915715760904627095428917932518, 5274030676977536621504618869961191, 86238945182878747859153167668670021681287233745388, 3001649409549373096878098770913893002629596899865489397946405377506552050942259696, 1650126469908357193592744946689477456608134564136434936256416884452861794330404128601364279793, 3001649409549373096878098770913893002763423164414602596464745433783962821427245554, 30923274895180803126596778519724419494984607185439234125489569280328741363, 30923274895180803126596778519724419494984607185450114457866100942364520950, 20771524945420801150646432916845048, 170158871306356789605228182245944996346, 5500250416675766328523334780981639878680858385711218055139413814194683, 366403447203808566193354374883820936402221472210916279669446828752062172934653, 253323467941321139213080809633582444502913902063118205956010551529059781947902, 1188550599347946863507866399231]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 2680483126214566412928872075069745230799275242671477071554372191777075200473673656740516394977732636174288057527727246664830418938405959656803481616201604821776450861709942479162469833835990859522976081135895251256414147904266356048227939325267940033328214825055811761926789371881755451042319856579402265477733415017502825314765901306797855140352911319204354133382451240466740668879767709176017140082370793338548782467622350115009119216820689802637166603743887916512644349338310069749884807476580535897439869980906349058247917792626927227015734172050924848093333831826557072743821853078327501798825926947702105903427187075309737025938032898891943891519133009275601047479438198886010544578320904917980364646170021680714733716456325174647776672090863926682086102639542815199727734219020585543079505815542857247258399629124716049625859232334867895548029701305883553360475156105481632045911700808571152842454832889386360406697164708457221014976333249674867474722034176781128157074005031423909337755812895696883313671205960353917379060524184485958769175115906095962810727996813091708179513848525881961608811603570108431056084841789809838786092985965276273334345062357686944450535820583876001901317813102278214643071979532685757549517824329858665771360773684863174151722987995108170228362418991471421464514552198909508170215542420018486560726964813117623348770449014010487183048233129018688277624778237223199175209327328633946742005280414156196507229629316196988797552424047370878284773490208995753690761850812782306432211284620552542854862193377206842308319640132608126461150168967406486821358826667399900264520806865827945721390769866653861953422547509046166702643325859972893339032983102402490698787473855604293796934200353416541514662151187500285777916269410040054960628494848683166884566743961367439821135890110523934154201955675974046162919277693957196265032989585903726006390162086626507194135361254734966645676477163905387013809306104187388003527548728279139079164984404275056788338322615669653868696532873288134943019021992774727007694937250368411512940697396341333991058540944562393917569763882009628825934093079189731219020660492151340799364403546594688353365949613589480411713462463358161513270618915875557510348198018953948976190765583621053498461445731967618019979190240545969588275893336944960183162727263590726688350144831470003778616393287212248336038799524205270676505422525934372442198769674253317319077540480351399173354823872577591231314582722840546980757535640814196294920979888720978269384032895748641531359387107946654580723783965123451800228119983573109325835967336804888775285429098828812935197505249844102093939631859293001930011850282659678037909779298338725506025530060342927796472196481074390266086192574663616922996382113189981134275805217422067218079418963952834378912862051934146805675893374606909707685250177628674792796707437987634876230052570095620641143912406433011840522399149035898546478744062684758571170481034078597508819089373593708496769255859876107577027403641463277180395612024839235606583376092767543533504950387556518868277957343086746084610684824624961992048133)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [2535528502124396521007765991938, 2535528502124396521009376604675, 170158871306351953901949723729246171652, 93546631927959960916893500748244726777113436107272, 11419266602073308146384216489247188248945439244, 10527214986814500991542271543240902627499651615, 24528922131245789387943265683427025409223029097638977929357301839549522677372554097194, 135784786640143172218978916619800002696599964380936001284468048164420963000208381081694940, 11419168552891800208341377098742555713299067671, 175077207802518262680344976382139273188771370916050724095684453881905233214259184288969507, 1393953442635882003427833131496530872906564, 3451261559077358889072256901789559163747930168263328363008160505934674, 1499385807659605223208879965747182869990458641008101947033386851430265947933321282426057306976, 766339490544735660645864263118185807366957663360168801, 11419266602073470702800505349271141346920641408, 127329077423463715303939077880945289189632893242086938409383815911966118213589984491221904, 3451261559077358889072256901773222951111826083283093802366792035087276, 3451261559077358889072256901773222949489025309632288914584470336975820, 1393953442635901798379203501434642343670764, 15543100271418910559562875717888829246781359038340690236845622143082528257475894195199]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 1893424116297330745765340345942198403008973200993926698017565409690020415577334848120186257976915397664411744589028107124507039506921117302936327706162049291116964186891419877165808518440352957878437192772838544514125798921052845385506892480121954365008093848685625866668863009494769193482354770560980108862547501465971485873581006398352575943883508014811572952462586951269815411961514014889205075222626447384575862443076958661964802134424141455381733421510828698534491731500272097653723105508948998958167238407590796362846394099673986658514126918721938385465341917826206349546539213855568790619054071701967227647728814861672423484377059083785140289376307455954505314705155357868280382516177188842019782259962876296700427221240287966193748021027930929392633443980868736270309912373219654433497828358895907136096355482094724303311032606640791081565310154200029086946502439646419357099796652136169459200781449672496193930762122398285768642815422627782242256823377119252931331557737595865420155797904375835231065362093084448404480773369888344500787262582895804213413715517595619917469343982831104326002935588464215006000008209950222292116649430529714339042260261503438183592916463860324708870353285617673575831978830622940986736317850234133476149748131141356837853877281775247610701658768226373137062671931659507713257429593415348798052563004521829150984185518604359230204786668285404518342514553303281284354132526605078839294079536156746480438054918967762528641644138180643253382266674352815551869759104490486393629704904768912329763585390667676178201873921814637950067343279191798440120840280734977177678327564503384047750134227096118637177248327509107693911625468553554865855029966259951303775543183463625561250185412623171013031089769396544145857532988436370612925384661914439904341095821900593007458987444881453602414678155893921499513251277634399580478516074621064741317811844654054109502583024399227770272369942861504310974370348128692701706654415933035471535527239823150253510749425794854231986102371063652811403637289013547250029907640541912863569001422832459968746780621997445346457113700047173292026801088632026789601283292445614257977620853949095893185244397646576002741748694272404409292684045192358963110932378548954841440838663515603444069762966378013509420642901813147450341555571615945960479996814041182650362149431959457815372393465092536305534707061547570624323702091275945850102525326882614055430234733952720015856445819062343269038900818241522729263323057626916065472955446707241710217014747158719623369124362408751316343970071694072082382112215029229141794613903177642518511694658860842876237716612930543249577290885556039290545837456998780484154001584249833781477822781375317280087664170338367217901796315889585916881223754635064521390920200983461790778640781374839322244300842091769184690945540671859684787937299848597801037606857135026334828432839128271923445647980497498917557915288543445520)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [25962752021863695096846729762878470, 93546632004184540334842781789227486815776448328775, 2535586541189314916798713705746, 15543100271418910559562875717888829246782028060695979513271315711211924755706387412254, 20771623987893144151897621851485533, 6277808204826867748256075580403313039785677834514462192998, 18214418215723560981100370766474673419411978049131678406758593123598855474816714421613, 1897351107350941230415390004183672197354139446829437988589964455684351622990574958, 93546631927941349452966104746034444763048826418548, 231610242596550443165941174594160577867842184279100778095025248613281862923651, 20771544754896402528793383703164292, 1393953441499789796068759333289810331579781, 421296577035810411263703229635221258841250187086771163447425545677, 51427804813941700593713773148830720073394650402207052876789208, 1043079802253014755769868926002349313598793867481687991449760093142520830429456049492134737407]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 932526207806899794956195857322076977651039361129339528999254640451395686376150771562196055553666146448469010522882623143182894795554419393392922939670671762512235598407439270175983340072930604272661915692875737320067295710206376095041761870058056313239704817720316056300312647270473413432889252946918153681326925782522645664155553120918661875750001659307197858791888734920862862015402660331129971436315318526373505821206234854466248985962319177732291656018179859377336372815211845503281093489623350282335492412803736853475998833459633663466604250480788911938667160333774678718656913029006897654405710214102257534815966953962077216794383741654570496060400802431209015559776005068886837965195188870419253620591305471253911988420815929354488433579176216446949414203497382515606406205981508871057038457385158927938694016778339619237093862884458902111541782965895115319362596273285598505684189735121012591782130993077741015690300538803689367422754263183281370647869189397525458248606226613776868152381439128526317464225705837868777883915665454608534411561807005396003348112875320289812371143690618458334768892553071841342021446376760560388243753429812072751531282669667379295512332007789363317592324668861718123433289073214857141483659155932056357627302953940073387618979980415944893299891652099262550988598891687840017848173469015531280543654461038779212030872257364393424012510510361893178197787051605843860067359302561156015832981515201965562547092796223942193328586288924632398486383633784642498145030202254448802464473321182539067226589170340873480202427782491442289620431933142289974828959180262087610301085678936669800795700042322950121483329779912912169279940210018830326408191796672867537247272086084516516728779320039120856965423572931775262956202848892383758947508639874379131305175989165642653136324142388357194989366114257712246847317813932117539814034203434816540312663688154716306659948054998458737142691603926490759736477105899985412877390188098208149500413086480600901253652000987207063632090490305611557544178131479433616854533311860749702264803954619374439018656473734099058210637957373211322737301731922122187745164794871100279119795863209114386143733819659171526977017775397030504458198754946562675533284260786249563303141771586658251547854310369007536082158059305605725175838722020382196194196431462636278603402335019407440222615851528682159528363110620783383976955765478481442839588058824515329023944878109811511026438813697977833305198033108125299601306065527074397267582269403039259237743812713255305435167357256411854735377571131248497407138049911103256013089912798527519000951503831602865764516232788550554755856027678529416383716164244465783469832014135321599710321824493133168987914574420518510257778049722658643549578297170986743714129741177559427288298870371903598458720677702966549975843300647374149380093379976211794975754736729902897)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [421296577035810411264417033162628648018066254667912878273141192559, 51427804813941700593713779795700905390434813048140928228570992, 51427804813941700593713782454643674790754199017987376858052466, 51427804813941700593713783783871670575670071957823234157361012, 3451261559077457058591764855121404323973055768282343631536016205854582, 6277808204826867748256077121906089642666233057448257435511, 51427804813941700593713783782654686352726503861333769444964216, 51427804813941700593806351884895145809545265582853225228056442, 51427804813941700593806351884895145809545265618882022247020411, 51427804813941700593806351884895145786571395365550170292664188, 421296577035810418572460437701907973991887275487871537228947437437, 51427804813941700593806351884895145809545265510795631190128510, 51427804813941700593806351884895145786568738962345962079303551, 51427804813941700593713780460639421836551176226827614389319552, 28272761658493222276463686113354288265511328754534591238457851442392512385, 51427804813941701530497539919759402923614987577481949006837634, 51427804813941701530497539919759402923614987469395557949945731, 51427804813941701530497539919759402923615430569555695678306180, 51427804813941701530497539919759402900643183287428758484334469, 51427804813941701530497539919759402904272174463647882211538822, 3451261559077457058601265954015695340557586622911676126439211558287239, 6277808204826867748256076959745852856284321943030084712328, 51427804813941700593713779795863164667264026411532506238859145, 51427804813941700593806351884895145786571395293492576254736266, 51427804813941700593806351884895145786568739034403556117231499, 51427804813941700593806351884895145786568443814440782726477708, 6277808204826867748256076959646812813452833637073228183437, 6277808204826867748256077121985322644869119250209709012879, 6277808204826867748256077121906089642666809518200560859024, 51427804813941700593713779795863164667264026987993258542282642, 51427804813941701485896049522698156617566728651283234170910611, 6277808204826867748256075580403313038605374448572054681492, 51427804813941700593713771154664128614204770608305120387839894, 421296577035810411263703316749501357381179737045564670608820451223, 51427804813942432682729618947203650089865138154132235082315672, 51427804813941700593713780460639421836551176803288366692743066, 3451261559680304024475425642751228569890831926377084899745809772099485, 51427804813941700593713771154664128614204770248017150198200222, 51427804813941700593713771154663940429184026492568360041887647, 51427804813941700593800914016085096325387720338303852693206944, 51427804813941700593713771154664128614203884840330409158686626, 51427804813941700593713771154664128614203884804301612139722659, 6277808204826867748256075580403336012475916010800160749476, 231610242596557031210923902857481349117529756126299147234921282325814564403109, 15543100271418910923607734014272268510894366163097789792211547009867737772932687771561, 421296577035810418572460524826157119854627910721214304526900443050, 3451261559077358889072256723345465343965796473486899586870987704121260, 10013580098355090746898689881194356086691830254759247735829667751000111170940714192892443348154288, 51427804813941701485896060159442829526549038384689551535552437, 51427804813941701485896049522698156617567023799188413523736507, 231610242596550443568362387349482074251131471166061114180751852061625441630144, 170161062381041685314876372169469605833, 1393953441499789796068759333289810331580363, 5095851216668506731603329554660011200350058647242203881252374600005580, 15543100271418910559562875717913349175435926932934731914500043700038870838654710626267, 2734777589671055821566218323139768888745363874099871250372418611511587768671975392, 3451261559077358889072256901789559163748128264059417635184572040525817, 3451261559077358889072256901789559163747930175519244680121150560057341, 10616439745680106760930874517134686830818768895]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 84168926403723411805092753171917517904214820482385304794745960958315764092764259361180437597017054250579736556364054430194338855420363354994549315721972898022199293146891282722731519227983222471856774839825160215526518195010667281095571227816549838238771353381490838843760433417645094345392398635235878226601428037743507252236917392209930612864785557727791713292305611121987033558046108238029482693837612588524319938707652928713415399874181956103390384874530538087235980328280553293767080212736614351051196777373097328533784517923781340828676330566457043721820092452444459327391470641963369609771913972268163269570980256799378543769825701491603948329802989346462165500562146208996978677368153729341721632051639450265290880535322859097830708418630074234145222102771711398536308068177669241863911135799506350107570661983385240863982652485148973549363721353424375256743846225716711906305504797590971489147544684598567478966223967537266160051467597177064745308255559000766904648671786618277452400945258684298085032161040069822227776168070968472091800349614858188624343975443306650380519782525013592158598424086282672115474801847233155896450910906542066991629017880306246777783203735783709287911155354396296582065080387004506774367947214907315664092704291585808785987976559465498150759277964006395023224962079263704821829792443989732087417800841482909203966586264713129763994628104102223370612381417220480366882320864145050487033665254378064242775146079836365130476095611985037227307670596993351210484371804347736652565353112606795866686184118526823866661371294983349623783544894136949391224137824526322755584342125151147721937959780429996403423378260263840240364051774638290763495782523976404689735803967853024132640923054254119579650138426606095272431348080056906455415301511550953281462351839381014886390285022912125305054211534633138788582137800964534077276825468373812300615527844023234628623521884049998814134318107066927532854668537448820679954561577120180312440466520699294248462855636574896964462730162610529020615720606084750362108809183867634957809447654338461992123131736075303134236540233445734199965678467768551059288753608235871190816209841117075245847710238438061108969188988647668503358602540823782374762120971608839560473907157850383146190920211599150792592400138995122969048290031263931688847631249712149140626104313387896882114553344762554236363223129573119932999833034672430822793450440754578806214422450065990037022187095886183893367376932428336839130401963778312424869339659704825290151233655959160824667072876086473809193104693695479971564221838485730072677235462696330258962602802864302869457409424004762994739002208764121941738036041135169601017881595271848778938965759825328242171729916399051943872839701320069864378903444389256876781626037381733757978851785972239123853506708558904348266972125169335848333934331512101363178148322082190833275585324073766809948475824587962644706850818931141479658677183878361638644626108204713627413233032593133566725601443843458527619030531906550610730616473272867614541030959226704590245128623925)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [170161062381041685314876372169469605987, 51427804813941700593713773813688146527825744890834422936156342, 332930529291976023566785861828517061320566713993000802001357624341618160875775, 51427804813941700593713773813688146527825745575381566296472055, 766334008753695534718941758641484968784723955233372664, 6277808204826867748256075580403313038605338419775035718137, 3451261559077358966905260024934555096577506375881665729659543371954687]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 31686479715751219003357038031366432004998565314927886851452240407125335380086604145407561856802166866979966342641814252810957485332302588032677255377654030420201117596185708813670307755831785930522153374917294614679593600942977895664594941780248523694189748480274718770718055492889647119387926837232638598927715828466072189793539409942124844696986068701298994970518563323100364138251388905759754057555949488660361671514274433096352283849780694059118122152429686517977773963476643749286523265118541689737366389837639414379258949923384262184533495110653833179386738390256647813799633862192222286020435412148622890265627035893296918382217512508894304650021698189177128933755783588388916548657904339364509838515557731057564195228876411193617596584668564143215766250659733254364950646408742733075852811903782140869558100255497683143142704969616228196591925273073927963254213167046278890354495267924588374314906047632692056421654494575263769116778453134326281323692462789669172302095734904877613567653121194837820543401426476709800993154612704223178904846173233294887375760239184505713800122775902579018623931567880349055163460881819131791806801577649333877722645619367607960281885447724110709615002155995090638063814743223155839195348607139366237543505292347287130264144809745738289112013000219576296148403562047379724438372654322713418565146421099467189151652364526805650709812505152671487902376170296496388433416123123004899298779441893749533194431766318762196833940383422475912470109776469032534772727798316020902136593561304775369342948449255940240744613957841963218517000883102437565660601790003726526140724215420739597246163072528815051558890569502490936452073086204535355563908962024680682603940961366370054094066813648026812402645003661803229062214511837590875136863440977153712044241069323503828574576654392084276320728480936369820409320416386836544983622014848461854292688866203521281076640480190006602063067461165596845760118805239187148388902088763475080797070429291381065313692801721413466522068830890523744892924942734083394898972813156067623873681853786920433516406565436553022277026792286363251227392764199839345372145037336767603305388052827224453054916302248615908895786962562028731050789467701854399069604322258835902345935049722858570800095543682878535566967662122273607272465877947272706552132489157813712040858111350835031763559227124749182231304666188679224651853079817590410424183802701246004718713911696577162497858786433518779918430409900400087716186787833083969515898183736464717734992633534783438300653657257659258619743194709707567106831211255323209371771429523291913861773276739216598705547535365801663455084545401679916099104267795342325636023695383502451047212615789844349537583041362870186466856391162843155820789065927886165720131336649601637813824459372736349665114584055098827825373795724)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [296745501405314712496919929011840409986004432866211469412189778327604023278220, 766334009378279754425790505838851929804570030523595440, 766334009378279754425790476123451741902122764011879091, 766334009378279754425790476123451298657847438207662778, 766334009378279754425790476123451298225501873980095276, 421296577035810411263703213299008541607549762574259501967654828847, 421296577035810411263703213299008622737205104503851245579061214020, 6277808204826867748256075580403336012475555722829971110746, 421296577035810411263703213299007000005770602270622140877276756827, 421298585806487364754421397053220966950941428896353765205262252902, 149212514023207411557174237318960524651822923910877763138114929812928619907018682804681581, 82031782162483883626114666262170707450205110525717272078307761228567206957698744236291486401543027569, 421298585806487364754421397054550519544531142237283531443973962636, 3451261559077358889072256901773222949489094666920651690287241452370857, 6018812361780501578274422096910192099575198531339460615871450803569971003660541999509088537062562740761279427, 231610242596550443165941162620076458790386955465729350784208668590828465994712, 24345966906811018361189922409886404965579071414682006785894195250359933920745695198186, 8544909740056696879266765800005070198509902531294795459825856567712028702396806805466327576001533, 11148225423514502507254789397944421031110690462619867457440751004343316957671326971457150805752831]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 36905935935850465880215130640167715701849433021955397420112387748636561770387716455689653637141894340662420720256303665391434489780667406720955941755417823447038385811810849758819094001897734575796339750578388119429192236056079637073340568304023860607645841037941344468832049123261534604029693257084654056386637613794561394203898778728522811850472632052148197822229215489246018604689769517224690008050454512282536930072848222518434591679890794914984607902917541578459236245921776429982677729282955277182825889123848081402426781534343350022324391837381827427762853797464132616513159845314000802894403863937663759887241794651672709442609098303651842218715192277831455314625192280506133403836754608825667584601400041924083016317044160047734092345329325707396719766771992410410944609143699560885586952992877962854132164271423271313030225410873868880436345974353793099673739777945264107418454083035088667235762228204866614027593636617432169318321399803487933668172348565206043897801519835085233239677620629230382679807543675620341843027911518313050341037124963128333946979016468975106241216599779645845200282164576605455041632258167993114626009229047687152965180631392983908462443601205185747148047353216384061208640593124668517678360132947727851356711211648810330561874568140477647950494771387933286557674236366207946796455516525609747598526659335894157755622541773505059152192881097380895504385404341997799473638581403821866663139276649064487631425637537045623952919466616421294345092954313443978881368529536928544904971556651435306002024790685099668609517822926851537607696024205174794213215502941276062780420312362375012226002509933939662343304055261454202354302162273516729863523192711156287108595095243439907054107737052563114816880764576847820269837533880479190317053981018598670884694607617095552258432566639231899290608580192720305675203098282062816921901142931676544731882210488502346994541607624029636846271824196224922314985402671532408854129274140999086308477982149467722604282983764711716429244331107754211226262622912189254477909546717731582708428376517260233328050031486093194665240679167808172940938705032198726561159528396917685080270122906267862495218227271641777665037268976465135981354304439234408344862166958867146237264698639060097149519283353022052115206697476552423327754433556128916206610535053779116908074504115598348946933080749226965309581616908608208795706073208333567177691538211569152840700501195334328055424042928581099806823870660418624822325737111609818261516938637243427218122427399881126330484488364737701409789772422044071328244866311307935224705756004610613245648896309325774884098287574748207436320205202567584541160240148176468093128864073435162663330770928400591933524608376522956431632066568928646798665544172107480793707725775521873417024262976743898026129585074220934686901460435698536211429083462)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [93546632004184540335179501479913488530926939716959]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 352 s22 15360 (Replay.Compact.unpack 352 15360 815412887567986707736806152867185154107079276113435016390811600935019031880610595275007896558281320940092082572713086341641030963155284190263117471086245618235294809443194812393589245891684036525909941887735048721330821194850589785819969730144359472776524794025523926791392887801941449229345648138294410547220293141224503030798888650499263334132693853645078481857623796332002615011224459837084069513166718099206190811447375746129217286409460568048810503538332155417263706378039875981476320902266507074067370759908091687662987676420011150297070981291354269382103920268017045010115922196039851444388420159141580253222889067352706684013705936261333322913686466604677833215507034002665295093697389238725410644149633220025214829398542035988606690216821973129980415113089632231118759584612464355428640448423390059772420979924868816972790857615460174850771827907939472672641736997733685533803942742918195450913823164733378652439300605042270421831609808739503028882447943156422814567743371100468304935667084654453123674939709266862184645726964511623072158267664844715383501060285851762771503827295583586821941362456375296391845286717374901697336615100586462201857452359857699670806416518473700522329955052270866500458266996647884828281132999525819653171828898092268744038153680027045222488915973801463997462665447531850921856548956203018781361202452926147726603711273560925539137038744081264037687499471629254808320325243607135460448961352568362553493038533450610315892556604625522574490325087816239527686623010402431710980738037751774709977147988625376282051315044358295785769583741367373173693593715586988665772207947403226832055279990663641633926444569449163574207947307502586642827205422371559904958719858957894659653043146441804429292886341236316133863364664008282090382805136679194999735016924956810143122778767166245024082620980932473403267193693597483894532280820696572719489495392168485519110379422586877286958776)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert000356.Roots f) : Sat f 115792206567425340030221919006252407858530594696861082391507546213002447421440 := by
  have h := (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))) 15711
  rw [show get s23 15711 = 115792206567425340030221919006252407858530594696861082391507546213002447421440 by decide +kernel] at h
  exact h
end Public000356
open Q7.Orbit000356
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have bit11 : assign z 12 = true := by
    have eq : assign z 12 = true ↔ Seen z 11 0 := cell (x:=11) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h11.mpr trivial)
  have choices : ∀ i : Nat, (115792206567425340030221919006252407858530594696861082391507546213002447421440 : Nat).testBit i → i=25 ∨ i=28 ∨ i=30 ∨ i=93 ∨ i=120 ∨ i=124 ∨ i=160 ∨ i=188 ∨ i=218 ∨ i=232 ∨ i=236 ∨ i=256 := by
    intro k hk
    have bound : k < 258 := by
      by_contra! e
      have lt : (115792206567425340030221919006252407858530594696861082391507546213002447421440 : Nat) < 2^k := lt_of_lt_of_le (show (115792206567425340030221919006252407858530594696861082391507546213002447421440 : Nat)<2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 258, (115792206567425340030221919006252407858530594696861082391507546213002447421440 : Nat).testBit i.val → i.val=25 ∨ i.val=28 ∨ i.val=30 ∨ i.val=93 ∨ i.val=120 ∨ i.val=124 ∨ i.val=160 ∨ i.val=188 ∨ i.val=218 ∨ i.val=232 ∨ i.val=236 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit11,bit10,bit7,bit8,bit5,bit9,bit4,bit3,bit2,bit0,bit1,bit6] at ok

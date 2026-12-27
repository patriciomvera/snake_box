import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1
import Mathlib
namespace Q7.Orbit003456
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs




private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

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

private theorem partition (s w : List Nat) (p : Nat → Bool) :
    (s.filter w.contains).countP p + (s.filter (fun x => !w.contains x)).countP p =
      s.countP p := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    cases e : w.contains x <;> simp only [List.filter_cons, e, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.countP_cons] <;> omega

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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 20 z).toNat + (adjacent 36 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 20) +
      (l.filter w.contains).countP (adjacent 36) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 20 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 36 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 20, 36, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 20, 36, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 20 (by decide)
  have h2 := bound 36 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit003456
namespace Q7.Orbit003456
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
    (ports : Ports p a b c d e len = [0, 20, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit003456
namespace Cert003456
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
end Cert003456
namespace Cert003456
open Q7.Orbit003456
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 20, 36, 56]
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

def eligible (x s : Nat) := x ∈ columns true ∧ s<2 ∧ mult x ≠ 1
instance (x s) : Decidable (eligible x s) := by unfold eligible; infer_instance
def satisfied (f : Assignment) (x s : Nat) :=
  if mult x = 0 then present f x else f (slot x s) ≠ true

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
  unit : ∀ x s, eligible x s → allowance = 0 ∨ 3 ≤ mult x → satisfied f x s
  pair : ∀ x s y t, eligible x s → eligible y t → x ≠ y → satisfied f x s ∨ satisfied f y t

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
def atom (x s : Nat) := if mult x = 0 then both x else neg (slot x s)
omit m in
theorem atomOk (x s : Nat) (h : satisfied f x s) : Valid f (atom x s) := by
  unfold satisfied at h
  unfold atom
  split
  · rename_i z
    rw [if_pos z] at h
    exact h.elim (fun a => left (posOk a)) (fun a => right (posOk a))
  · rename_i z
    rw [if_neg z] at h
    exact negOk h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem unitC (x s : Nat) (h : eligible x s ∧ (allowance = 0 ∨ 3 ≤ mult x)) :
    Valid f (atom x s) := atomOk _ _ (m.unit x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pairC (x s y t : Nat) (h : eligible x s ∧ eligible y t ∧ x ≠ y) :
    Valid f (atom x s ||| atom y t) := by
  rcases m.pair x s y t h.1 h.2.1 h.2.2 with a|a
  · exact left (atomOk _ _ a)
  · exact right (atomOk _ _ a)
end Model
end Cert003456
namespace Q7.Orbit003456
open Cert003456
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
end Q7.Orbit003456
namespace Q7.Orbit003456
open Cert003456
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
end Q7.Orbit003456
namespace Q7.Orbit003456
open Cert003456

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 20 36 56 = [0, 0, 3, 4, 5, 6] := by decide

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
theorem Physical.failure (h : Physical t p) (x s : Nat) (hx : eligible x s)
    (no : ¬satisfied (assign p) x s) : bad (walk t p) x := by
  have bx := List.mem_range.mp (List.mem_filter.mp hx.1).1
  have cond := hx.2.2
  unfold satisfied at no
  by_cases z : mult x = 0
  · rw [if_pos z] at no
    have nw := mt (h.present_iff bx).mpr no
    simp [bad,nw,z]
  · rw [if_neg z] at no
    have yes := Classical.byContradiction no
    have hit : present (assign p) x := by
      have := hx.2.1
      rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
      · exact Or.inl yes
      · exact Or.inr yes
    simp [bad,(h.present_iff bx).mp hit,show 2 ≤ mult x by omega]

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
  · intro x s hx free
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have b := h.failure x s hx no
    have pay := List.countP_pos_iff.mpr ⟨x,hx.1,b⟩
    have one : allowance ≤ 1 := by decide
    have expensive : 3 ≤ mult x := by omega
    have occ : (walk t p).contains x = true := by
      unfold bad at b
      split at b
      · assumption
      simp at b
      omega
    have e : costly (walk t p) x := by rw [costly,occ]; simp [expensive]
    have more := List.countP_pos_iff.mpr ⟨x,hx.1,e⟩
    omega
  · intro x s y u hx hy ne
    by_cases a : satisfied (assign p) x s
    · exact Or.inl a
    right
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have one : allowance ≤ 1 := by decide
    have sub : [x,y] ⊆ (columns true).filter (bad (walk t p)) := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact List.mem_filter.mpr ⟨hx.1,h.failure _ _ hx a⟩
      rw [List.mem_singleton.mp hv]
      exact List.mem_filter.mpr ⟨hy.1,h.failure _ _ hy no⟩
    have m := List.Nodup.length_le_of_subset (by simp [ne]) sub
    rw [List.countP_eq_length_filter] at cap
    simp only [List.length_cons,List.length_nil] at m
    omega
end Q7.Orbit003456

namespace Q7.Orbit003456
open Cert003456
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 20, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit003456


open Q7.Orbit003456 Cert003456


namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

theorem lsb_pow2 (m : Nat) (hm : m ≠ 0) :
    ∃ j, m.testBit j = true ∧ m ^^^ (m &&& (m - 1)) = 2 ^ j := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hodd : m % 2 = 1
    · refine ⟨0, by simp [Nat.testBit_zero, hodd], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 0 := by omega
        simp [Nat.testBit_zero, hodd, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 := by omega
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv]
        cases (m / 2).testBit k <;> simp
    · have heven : m % 2 = 0 := by omega
      have hk_pos : m / 2 ≠ 0 := by omega
      have hk_lt : m / 2 < m := by omega
      obtain ⟨j, hj_bit, hj_eq⟩ := ih (m / 2) hk_lt hk_pos
      refine ⟨j + 1, by simp [Nat.testBit_succ, hj_bit], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 1 := by omega
        simp [Nat.testBit_zero, heven, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 - 1 := by omega
        have hk_eq := congrArg (fun v => v.testBit k) hj_eq
        rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow] at hk_eq
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv, hk_eq]
        simp

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2693693 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3293515) (lf 155653) (lf 155653)) (lf 56628003282983) (lf 15637995717) (lf 136905372803241)) (node (node (lf 11342585993) (lf 3375485) (lf 11342585993) (lf 11342585993)) (lf 91277957943850287122137102) (lf 53331750395921) (lf 141303419363505)) (node (node (lf 5838659603) (lf 11275624488) (lf 5838659603) (lf 5838659603)) (lf 1581237) (lf 104576584825608357357961242) (lf 2072701)) (node (node (lf 8191075032088930599054) (lf 15033172035) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 516155) (lf 6510223393) (lf 3162395))) (node (node (node (lf 1409359877) (lf 3211615) (lf 1409359877) (lf 1409359877)) (lf 1333091880732508196) (lf 1695949) (lf 62129722662957)) (node (node (lf 113809185431687) (lf 9663963152) (lf 113809185431687) (lf 113809185431687)) (lf 35737416605737) (lf 16175079633) (lf 811059)) (node (node (lf 1319063) (lf 15436374118) (lf 1319063) (lf 1319063)) (lf 9224227824150620029082) (lf 68725987057693) (lf 9445872513899808129212)) (node (node (lf 10805829789) (lf 125358687682646) (lf 10805829789) (lf 10805829789)) (lf 1441187619047702576) (lf 8634112179769926238370) (lf 3457321))) (node (node (node (lf 7231862348606289805445) (lf 3424615) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1925293) (lf 7315628109) (lf 8855504637150434525356)) (node (node (lf 1812111379) (lf 10469269532) (lf 1812111379) (lf 1812111379)) (lf 132504104607917) (lf 14832672917) (lf 1859763)) (node (node (lf 120407194820755) (lf 125355600674856) (lf 120407194820755) (lf 120407194820755)) (lf 68723570810909) (lf 16980353181) (lf 141303956250849)) (node (node (lf 15101075617) (lf 15772450916) (lf 15101075617) (lf 15101075617)) (lf 1614019) (lf 1892455) (lf 3522869))) (node (node (node (lf 13355901063) (lf 3482023) (lf 13355901063) (lf 13355901063)) (lf 15906250925) (lf 6375989319) (lf 1080995317913796814)) (node (node (lf 1220755) (lf 10940039198) (lf 1220755) (lf 1220755)) (lf 12148170899) (lf 135804653068487) (lf 2039929)) (node (node (lf 51131384569877) (lf 131953475846196) (lf 51131384569877) (lf 51131384569877)) (lf 139100905971869) (lf 105784551419033653416149022) (lf 3350935)) (node (node (lf 55528894308389) (lf 138554572243056) (lf 55528894308389) (lf 55528894308389)) (lf 56630687948871) (lf 9076870067985174806694) (lf 3506497)))) (node (node (node (node (lf 9518817198302440767492) (lf 3408215) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 6912598055) (lf 15637995657) (lf 1925227)) (node (node (lf 1155085) (lf 3473789) (lf 1155085) (lf 1155085)) (lf 12819226791) (lf 15101206735) (lf 141303419314353)) (node (node (lf 5838659591) (lf 12886237248) (lf 5838659591) (lf 5838659591)) (lf 1581225) (lf 14967070931) (lf 1711436586065690716)) (node (node (lf 8191210140077751713934) (lf 15435874371) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 516127) (lf 141302345474257) (lf 3490079))) (node (node (node (lf 4630683653) (lf 3473761) (lf 4630683653) (lf 4630683653)) (lf 11879653543) (lf 1695939) (lf 68726792429613)) (node (node (lf 96217938911367) (lf 105562780467216) (lf 96217938911367) (lf 96217938911367)) (lf 62126769446957) (lf 8855446076609906966672) (lf 2056437)) (node (node (lf 1319049) (lf 16107044899) (lf 1319049) (lf 1319049)) (lf 68723839311931) (lf 139103322218715) (lf 8255299647)) (node (node (lf 10805829777) (lf 131955757547606) (lf 10805829777) (lf 10805829777)) (lf 12953575601) (lf 1603340847750594628) (lf 3244331))) (node (node (node (lf 4764803079) (lf 3178861) (lf 4764803079) (lf 4764803079)) (lf 1532067) (lf 14027432077) (lf 7584211047)) (node (node (lf 10403094675) (lf 105563585773596) (lf 10403094675) (lf 10403094675)) (lf 132504104607889) (lf 134154513055892) (lf 16712114405)) (node (node (lf 981886983818403986) (lf 131952670539816) (lf 981886983818403986) (lf 981886983818403986)) (lf 106115557187765) (lf 6510338139) (lf 1157563659344281792)) (node (node (lf 303139) (lf 15435915366) (lf 303139) (lf 303139)) (lf 1613893) (lf 1612349146651181126) (lf 3473719))) (node (node (node (lf 22541129293831) (lf 3506547) (lf 22541129293831) (lf 22541129293831)) (lf 12684992653) (lf 14966989007) (lf 62129856946257)) (node (node (lf 10537312389) (lf 10603749406) (lf 10537312389) (lf 10537312389)) (lf 1387141674136125476) (lf 1108007568553951382) (lf 16712114409)) (node (node (lf 121506572181645) (lf 13087801408) (lf 121506572181645) (lf 121506572181645)) (lf 9298023808194401697948) (lf 123710025162911) (lf 3514795)) (node (lf 88255274378863047984037892) (lf 14430101703) (lf 136905372803303) (lf 3260741)))) (node (node (node (node (lf 1597573) (lf 3539287) (lf 1597573) (lf 1597573)) (lf 127004935774343) (lf 127557309087940) (lf 1007723)) (node (node (lf 112710479093893) (lf 3383707) (lf 112710479093893) (lf 112710479093893)) (lf 16040583343) (lf 123709085573265) (lf 8892402629997261095088)) (node (node (lf 10671546503) (lf 1597603) (lf 10671546503) (lf 10671546503)) (lf 136352328220840) (lf 16846119067) (lf 14020088513050138345532)) (node (node (lf 53328528793629) (lf 1925315) (lf 53328528793629) (lf 53328528793629)) (lf 105565935583406) (lf 1153045214564941984) (lf 3227941))) (node (node (node (lf 11074084997) (lf 3309923) (lf 11074084997) (lf 11074084997)) (lf 11879653513) (lf 1925339) (lf 139104396091621)) (node (node (lf 44533509398537) (lf 123154966773776) (lf 44533509398537) (lf 44533509398537)) (lf 62126769446929) (lf 12470404365078690807826) (lf 2056439)) (node (node (lf 32437673631771) (lf 16912449571) (lf 32437673631771) (lf 32437673631771)) (lf 35738221977645) (lf 15101305037) (lf 210014103650366)) (node (node (lf 123705863954577) (lf 126458870415456) (lf 123705863954577) (lf 123705863954577)) (lf 17248559281) (lf 130307766132933) (lf 3457327))) (node (node (node (lf 4765048839) (lf 3211631) (lf 4765048839) (lf 4765048839)) (lf 3288703013) (lf 15906611405) (lf 7584210991)) (node (node (lf 14161240211) (lf 123155772080156) (lf 14161240211) (lf 14161240211)) (lf 8855301943827497320592) (lf 5839151127) (lf 2072821)) (node (node (lf 33537319477275) (lf 12080144436) (lf 33537319477275) (lf 33537319477275)) (lf 139100906021045) (lf 53332690001951) (lf 3162371)) (node (node (lf 1351843) (lf 138553901154406) (lf 1351843) (lf 1351843)) (lf 1876165) (lf 13208364209366475784230) (lf 3391803))) (node (node (node (lf 92918464454791) (lf 3408249) (lf 92918464454791) (lf 92918464454791)) (lf 4228259887) (lf 16040714439) (lf 1657386792662171696)) (node (node (lf 1220741) (lf 125354929586206) (lf 1220741) (lf 1220741)) (lf 1387141674136010772) (lf 8120967255) (lf 1024123)) (node (node (lf 8117414157133615890572) (lf 126456722931776) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 4362592315) (lf 1008928926708973726) (lf 3293449)) (node (lf 125905692565637) (lf 14430036103) (lf 136904835915945) (lf 3211591)))) (node (node (node (node (lf 1335443) (lf 3293529) (lf 1335443) (lf 1335443)) (lf 1035920284480454790) (lf 127557309087880) (lf 2056427)) (node (node (lf 918828892453707908) (lf 3506559) (lf 918828892453707908) (lf 918828892453707908)) (lf 35737416622121) (lf 14027432081) (lf 1007715)) (node (node (lf 118208171532423) (lf 15033720928) (lf 118208171532423) (lf 118208171532423)) (lf 12819341499) (lf 53332555816989) (lf 139104127525053)) (node (node (lf 35736342732817) (lf 16644595832) (lf 35736342732817) (lf 35736342732817)) (lf 35738356260913) (lf 1859683) (lf 3309863))) (node (node (node (lf 13221601413) (lf 3457381) (lf 13221601413) (lf 13221601413)) (lf 10994736881380318609442) (lf 6241787981) (lf 139104396091565)) (node (node (lf 7674638256168252850316) (lf 131951059927056) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132503030849705) (lf 14698602707) (lf 2056419)) (node (node (lf 102815008792731) (lf 11274838056) (lf 102815008792731) (lf 102815008792731)) (lf 68723839311917) (lf 123709890863261) (lf 141304224751809)) (node (node (lf 15100813469) (lf 136354475212896) (lf 15100813469) (lf 15100813469)) (lf 565315) (lf 8707908163813707907236) (lf 3391797))) (node (node (node (lf 13355786375) (lf 3375473) (lf 13355786375) (lf 13355786375)) (lf 7315365933) (lf 1695823) (lf 132507192058063)) (node (node (lf 29139004465157) (lf 131951865233436) (lf 29139004465157) (lf 29139004465157)) (lf 3557187603) (lf 52232641470535) (lf 2007221)) (node (node (lf 51131384569883) (lf 125356405981236) (lf 51131384569883) (lf 51131384569883)) (lf 106115557073053) (lf 6376087583) (lf 3260675)) (node (node (lf 1351717) (lf 16644923512) (lf 1351717) (lf 1351717)) (lf 13758931077) (lf 9076870068535266394278) (lf 3375425))) (node (node (node (lf 9731907717) (lf 3506553) (lf 9731907717) (lf 9731907717)) (lf 3154436111) (lf 16040714383) (lf 132507192107241)) (node (node (lf 12147990677) (lf 131951999451166) (lf 12147990677) (lf 12147990677)) (lf 170428463464486) (lf 6376104027) (lf 1007675)) (node (node (lf 86441664369572614550765582) (lf 136352327729216) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 532543) (lf 1843297) (lf 3227927)) (node (lf 8412490009117514285188) (lf 127007486173319) (lf 16712016101) (lf 3162443))))) (node (node (node (node (node (lf 286725) (lf 3342667) (lf 286725) (lf 286725)) (lf 2751782919) (lf 13356277897) (lf 16175145129)) (node (node (lf 1187977) (lf 3391869) (lf 1187977) (lf 1187977)) (lf 11879702695) (lf 62127843418129) (lf 141303419347177)) (node (node (lf 2080563207) (lf 12080021539) (lf 2080563207) (lf 2080563207)) (lf 16711688373) (lf 14967087323) (lf 68727732019293)) (node (node (lf 8191210140627843104918) (lf 15033983072) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4228341791) (lf 12986944728738600452128) (lf 3244315))) (node (node (node (lf 2483101701) (lf 3318163) (lf 2483101701) (lf 2483101701)) (lf 1333088032240467976) (lf 1679555) (lf 68727060930637)) (node (node (lf 96217938927759) (lf 10939924496) (lf 96217938927759) (lf 96217938927759)) (lf 26941055115281) (lf 15101206673) (lf 679987)) (node (node (lf 1237129) (lf 1925155) (lf 1237129) (lf 1237129)) (lf 1548349) (lf 68725718491165) (lf 9335178535360133824700)) (node (node (lf 88521357631633) (lf 126458199326806) (lf 88521357631633) (lf 88521357631633)) (lf 1441187619047702560) (lf 1876069) (lf 3522857))) (node (node (node (lf 1105927) (lf 3457383) (lf 1105927) (lf 1105927)) (lf 1433763) (lf 14027432133) (lf 9298240007368015970476)) (node (node (lf 5570207763) (lf 10940022812) (lf 5570207763) (lf 5570207763)) (lf 132503030833297) (lf 134155184259268) (lf 1728691)) (node (node (lf 837756402579759250) (lf 126455112319016) (lf 837756402579759250) (lf 837756402579759250)) (lf 68723570745373) (lf 9298167940976811278492) (lf 141303956250817)) (node (node (lf 123708011454609) (lf 131956697071716) (lf 123708011454609) (lf 123708011454609)) (lf 1630403) (lf 61029808365639) (lf 3359031))) (node (node (node (lf 13356032135) (lf 3539313) (lf 13356032135) (lf 13356032135)) (lf 12684992677) (lf 7449731143) (lf 1080995317913600174)) (node (node (lf 99516339626131) (lf 92369580261406) (lf 99516339626131) (lf 99516339626131)) (lf 12550824083) (lf 135804653068439) (lf 3080313)) (node (node (lf 85837127663781805736230924) (lf 136351522422836) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 139100905906333) (lf 123710025195735) (lf 3416479)) (node (node (lf 55528088969221) (lf 138555109113976) (lf 55528088969221) (lf 55528088969221)) (lf 56630151012359) (lf 132506789404901) (lf 3522881)))) (node (node (node (node (lf 1106053) (lf 3424599) (lf 1106053) (lf 1106053)) (lf 6912532487) (lf 15638077637) (lf 893035)) (node (node (lf 86321394720901) (lf 3506557) (lf 86321394720901) (lf 86321394720901)) (lf 11745419407) (lf 16174948559) (lf 132506789224625)) (node (node (lf 10256777031044682629126) (lf 548899) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 16711688361) (lf 16846151899) (lf 1711436586065690684)) (node (node (lf 1318945) (lf 15436636262) (lf 1318945) (lf 1318945)) (lf 4228243487) (lf 141302345474209) (lf 3522847))) (node (node (node (lf 4630814725) (lf 3490145) (lf 4630814725) (lf 4630814725)) (lf 128104984289447) (lf 1794255) (lf 110016382146554406048989228)) (node (node (lf 113810124955783) (lf 9664225296) (lf 113810124955783) (lf 113810124955783)) (lf 35737416572945) (lf 1728595) (lf 2007267)) (node (node (lf 87970997764232) (lf 16107462768) (lf 87970997764232) (lf 87970997764232)) (lf 33539064504349) (lf 123709890977949) (lf 210014909087838)) (node (node (lf 12953329823) (lf 136353804124246) (lf 12953329823) (lf 12953329823)) (lf 17248559295) (lf 1603340847750594596) (lf 3260715))) (node (node (node (lf 1543626759) (lf 3309933) (lf 1543626759) (lf 1543626759)) (lf 1925307) (lf 14832738501) (lf 62129856897103)) (node (node (lf 12013707411) (lf 10469531676) (lf 12013707411) (lf 12013707411)) (lf 7084346957107568115856) (lf 1098999269451923604) (lf 2040053)) (node (node (lf 981886983952621714) (lf 136350717116456) (lf 981886983952621714) (lf 981886983952621714)) (lf 106115557187741) (lf 53332690034719) (lf 1157563659344150720)) (node (node (lf 319523) (lf 15772467302) (lf 319523) (lf 319523)) (lf 1459208065340948484) (lf 1612349146651181094) (lf 3506487))) (node (node (node (lf 22541129293829) (lf 3539315) (lf 22541129293829) (lf 22541129293829)) (lf 15906349229) (lf 16040730831) (lf 62129856946225)) (node (node (lf 12147990677) (lf 13087522846) (lf 12147990677) (lf 12147990677)) (lf 1387141674136125460) (lf 1108003719927611542) (lf 17249018089)) (node (node (lf 6936696433977169445004) (lf 117660629778496) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 9298023808194401632412) (lf 123710025097375) (lf 3547567)) (node (lf 125905692598437) (lf 15503843527) (lf 16175145191) (lf 3293509)))) (node (node (node (node (lf 1204359) (lf 3178841) (lf 1204359) (lf 1204359)) (lf 127005338427527) (lf 114362498449544) (lf 1941739)) (node (node (lf 112711552966797) (lf 3408255) (lf 112711552966797) (lf 112711552966797)) (lf 16040452239) (lf 132505178595473) (lf 9445818464107209818288)) (node (node (lf 14429708439) (lf 14362001443) (lf 14429708439) (lf 14429708439)) (lf 4228358203) (lf 9224371956933029675162) (lf 1711436585126035516)) (node (node (lf 35736342749201) (lf 16107044931) (lf 35736342749201) (lf 35736342749201)) (lf 105565935583390) (lf 9445746397716005126304) (lf 3309861))) (node (node (node (lf 13221568645) (lf 3375461) (lf 13221568645) (lf 13221568645)) (lf 15637815465) (lf 1053962173398220994) (lf 132507057823949)) (node (node (lf 6493974569610265067656) (lf 125353990062096) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 91882494582086001678942224) (lf 1761491) (lf 2023651)) (node (node (lf 50029859676187) (lf 16912769148) (lf 50029859676187) (lf 50029859676187)) (lf 35738221977629) (lf 16980386013) (lf 1720442135247568958)) (node (node (lf 123708011454623) (lf 15033262176) (lf 123708011454623) (lf 123708011454623)) (lf 17248559265) (lf 130307497435301) (lf 3178801))) (node (node (node (lf 9597689991) (lf 3244399) (lf 9597689991) (lf 9597689991)) (lf 4094042157) (lf 14832738445) (lf 7449927759)) (node (node (lf 7748434236364146507923) (lf 125354795368476) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1466419) (lf 6376054855) (lf 16980549813)) (node (node (lf 51129505521691) (lf 13087703092) (lf 51129505521691) (lf 51129505521691)) (lf 139100906021021) (lf 6510338127) (lf 3187075)) (node (node (lf 1368227) (lf 16107044971) (lf 1368227) (lf 1368227)) (lf 1613957) (lf 128108608413863) (lf 3522875))) (node (node (node (lf 9731907719) (lf 3424633) (lf 9731907719) (lf 9731907719)) (lf 3288719375) (lf 13893165199) (lf 13577312605488510795824)) (node (node (lf 1482901) (lf 126454441230366) (lf 1482901) (lf 1482901)) (lf 12685058213) (lf 23086432342) (lf 8389615707)) (node (node (lf 1302559) (lf 12885778496) (lf 1302559) (lf 1302559)) (lf 4362592315) (lf 1008928926708908190) (lf 3490067)) (node (lf 125906229436549) (lf 15503777927) (lf 15638257833) (lf 3227975)))) (node (node (node (node (lf 1597587) (lf 3391835) (lf 1597587) (lf 1597587)) (lf 1384489) (lf 127557309071496) (lf 1941613)) (node (node (lf 17043571204103) (lf 3539327) (lf 17043571204103) (lf 17043571204103)) (lf 26941189333009) (lf 132506252353741) (lf 1007699)) (node (node (lf 963857191810515078) (lf 15301640227) (lf 963857191810515078) (lf 963857191810515078)) (lf 12685107355) (lf 68725718605853) (lf 9445872513900345131228)) (node (node (lf 53328528777233) (lf 16912449603) (lf 53328528777233) (lf 53328528777233)) (lf 35738356162593) (lf 6913040483) (lf 3375401))) (node (node (node (lf 11074183301) (lf 3539301) (lf 11074183301) (lf 11074183301)) (lf 1433773) (lf 7315529805) (lf 139104127590605)) (node (node (lf 7674638256168252850312) (lf 136349106503696) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 132504104607919) (lf 14430134419) (lf 2056403)) (node (node (lf 120407194837147) (lf 13087604776) (lf 120407194837147) (lf 120407194837147)) (lf 68723839311901) (lf 139103322218653) (lf 141304224686305)) (node (node (lf 123708011454621) (lf 138553498501216) (lf 123708011454621) (lf 123708011454621)) (lf 581699) (lf 9003056068993060733092) (lf 3424565))) (node (node (node (lf 10134610055) (lf 3408241) (lf 10134610055) (lf 10134610055)) (lf 11879686309) (lf 5436465223) (lf 132507192058031)) (node (node (lf 1243008891726479364) (lf 136349911810076) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 483379) (lf 52232641470487) (lf 16712130791)) (node (node (lf 33537319477269) (lf 126455917625396) (lf 33537319477269) (lf 33537319477269)) (lf 139101174472877) (lf 6376054863) (lf 3293443)) (node (node (lf 29140078370853) (lf 16912449643) (lf 29140078370853) (lf 29140078370853)) (lf 125907840311429) (lf 8781695141208057757862) (lf 3408193))) (node (node (node (lf 9731907717) (lf 3539321) (lf 9731907717) (lf 9731907717)) (lf 7449468967) (lf 8781650092566125265038) (lf 141303419363565)) (node (node (lf 12147925125) (lf 136350046027806) (lf 12147925125) (lf 12147925125)) (lf 170428463464470) (lf 6241869907) (lf 8255135803)) (node (node (lf 122606218076303) (lf 138551351017536) (lf 122606218076303) (lf 122606218076303)) (lf 4362592303) (lf 53332690051153) (lf 3277079)) (node (lf 8412526037914533249156) (lf 127008023044231) (lf 136904835899561) (lf 3195211))))) (node (node (node (node (node (lf 286727) (lf 3211601) (lf 286727) (lf 286727)) (lf 6912548903) (lf 15638077639) (lf 16712016041)) (node (node (lf 11342585993) (lf 3416479) (lf 11342585993) (lf 11342585993)) (lf 12819243183) (lf 62128917192721) (lf 132507057856689)) (node (node (lf 47830836371463) (lf 12080930868) (lf 47830836371463) (lf 47830836371463)) (lf 1482921) (lf 16846135515) (lf 68727732019261)) (node (node (lf 8191210140627843104910) (lf 15301640259) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 4228243487) (lf 141302345490653) (lf 3490077))) (node (node (node (lf 4630585349) (lf 3375457) (lf 4630585349) (lf 4630585349)) (lf 1333091880732508168) (lf 1794253) (lf 68727060930605)) (node (node (lf 113810124972175) (lf 92368640737296) (lf 113810124972175) (lf 113810124972175)) (lf 62125695672361) (lf 16174948497) (lf 1666398938913718322)) (node (node (lf 1319061) (lf 1335403) (lf 1319061) (lf 1319061)) (lf 35738222026805) (lf 12839366271999406604316) (lf 9445872510601273245884)) (node (node (lf 106113677910173) (lf 14362173526) (lf 106113677910173) (lf 106113677910173)) (lf 1441187619047604256) (lf 59930162520101) (lf 3162411))) (node (node (node (lf 1543577607) (lf 3506535) (lf 1543577607) (lf 1543577607)) (lf 1532079) (lf 14832771277) (lf 9298226494919463764140)) (node (node (lf 82814444134824463330082835) (lf 92369446043676) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 132504104607913) (lf 120960373522580) (lf 9224480056518695862450)) (node (node (lf 981871590655615122) (lf 11275165736) (lf 981871590655615122) (lf 981871590655615122)) (lf 95507501207548606221221916) (lf 1826911) (lf 141303956119745)) (node (node (lf 8265006124671624773776) (lf 136354743648356) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 1728707) (lf 61029808365607) (lf 3408183))) (node (node (node (lf 7305658333200028598407) (lf 3359091) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11611185293) (lf 7449862223) (lf 1076488969238724782)) (node (node (lf 10537312403) (lf 98966650126366) (lf 10537312403) (lf 10537312403)) (lf 837768498751226002) (lf 1108007568553951430) (lf 17249018103)) (node (node (lf 121506840682651) (lf 138550545711156) (lf 121506840682651) (lf 121506840682651)) (lf 7084401006900703232156) (lf 123710025195679) (lf 3449251)) (node (lf 55528894341157) (lf 56630687883271) (lf 136904835916005) (lf 3547567)))) (node (node (node (node (lf 1204357) (lf 3473751) (lf 1204357) (lf 1204357)) (lf 88859811084653856798556166) (lf 14027366537) (lf 909419)) (node (node (lf 95118293082253) (lf 3539325) (lf 95118293082253) (lf 95118293082253)) (lf 16040452263) (lf 14027448465) (lf 9445818464107210014928)) (node (node (lf 10671546515) (lf 1597475) (lf 10671546515) (lf 10671546515)) (lf 2040001) (lf 14967070875) (lf 1711436586065559612)) (node (node (lf 18144022470673) (lf 1925187) (lf 18144022470673) (lf 18144022470673)) (lf 106115691405471) (lf 1153045214564942032) (lf 3178789))) (node (node (node (lf 9463472261) (lf 3514795) (lf 9463472261) (lf 9463472261)) (lf 11879653541) (lf 1925327) (lf 110016824881924623630434348)) (node (node (lf 927837190414786694) (lf 13087408144) (lf 927837190414786694) (lf 927837190414786694)) (lf 62126769446953) (lf 5839151123) (lf 2007251)) (node (node (lf 1269787) (lf 16643981347) (lf 1269787) (lf 1269787)) (lf 68723570860085) (lf 16980353243) (lf 210014909087806)) (node (node (lf 15100813471) (lf 138552827412566) (lf 15100813471) (lf 15100813471)) (lf 12953559217) (lf 1603336999258325028) (lf 3309867))) (node (node (node (lf 2617434119) (lf 3342701) (lf 2617434119) (lf 2617434119)) (lf 1053944579064430754) (lf 15906480325) (lf 62129856897071)) (node (node (lf 10403111059) (lf 13087506460) (lf 10403111059) (lf 10403111059)) (lf 8855301943827497320616) (lf 134155184144532) (lf 16712114357)) (node (node (lf 1286173) (lf 138549740404776) (lf 1286173) (lf 1286173)) (lf 139101174472891) (lf 53332690001999) (lf 1157563658807279808)) (node (node (lf 417827) (lf 131956831289446) (lf 417827) (lf 417827)) (lf 1679557) (lf 1612345298024710182) (lf 3522871))) (node (node (node (lf 1188959098322862084) (lf 3252619) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 15906218125) (lf 14027448463) (lf 62129722499121)) (node (node (lf 1286293) (lf 117658348077086) (lf 1286293) (lf 1286293)) (lf 1387137825643986964) (lf 1108007568553853078) (lf 1153058410315284712)) (node (node (lf 8117288054694580748428) (lf 123158187999296) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 9298023808193998979228) (lf 122610245099679) (lf 3383707)) (node (lf 125905424130181) (lf 13893165191) (lf 132506789404841) (lf 3342661)))) (node (node (node (node (lf 1335431) (lf 3211609) (lf 1335431) (lf 1335431)) (lf 783718705347707014) (lf 1044949476048404616) (lf 1958123)) (node (node (lf 918828891648401540) (lf 3441023) (lf 918828891648401540) (lf 918828891648401540)) (lf 8781505959783715618958) (lf 15101206733) (lf 9445818464106941382832)) (node (node (lf 14429642887) (lf 14362632278) (lf 14429642887) (lf 14429642887)) (lf 4228341811) (lf 1810525) (lf 141304224653533)) (node (node (lf 53328528793617) (lf 16107724912) (lf 53328528793617) (lf 53328528793617)) (lf 105565935485086) (lf 1153045214564843680) (lf 3211559))) (node (node (node (lf 10000375941) (lf 3391845) (lf 10000375941) (lf 10000375941)) (lf 8560081976655523119240) (lf 1679437) (lf 132507057823917)) (node (node (lf 7674566190327676371080) (lf 126453501706256) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 91882494649641645491191824) (lf 1794259) (lf 2023635)) (node (node (lf 10404369013426366930962) (lf 98967321215016) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 68723839311925) (lf 15101304989) (lf 141304224751857)) (node (node (lf 10805813393) (lf 15772418144) (lf 10805813393) (lf 10805813393)) (lf 9445602264933595480224) (lf 9003074085041039229124) (lf 3211569))) (node (node (node (lf 10134560903) (lf 3285391) (lf 10134560903) (lf 10134560903)) (lf 7315267629) (lf 15906480269) (lf 7449927727)) (node (node (lf 1220629) (lf 126454307012636) (lf 1220629) (lf 1220629)) (lf 434227) (lf 6376054807) (lf 2007269)) (node (node (lf 33537051025429) (lf 117659824472116) (lf 33537051025429) (lf 33537051025429)) (lf 106115557138605) (lf 6510338079) (lf 3227907)) (node (node (lf 1466531) (lf 16108052592) (lf 1466531) (lf 1466531)) (lf 15369543813) (lf 131407143297191) (lf 3178813))) (node (node (node (lf 11342520455) (lf 3449251) (lf 11342520455) (lf 11342520455)) (lf 7449485359) (lf 16040845519) (lf 1657386792661942320)) (node (node (lf 99516339626117) (lf 10604077086) (lf 99516339626117) (lf 99516339626117)) (lf 12685058197) (lf 23086432352) (lf 8389615675)) (node (node (lf 86441664369572614550798358) (lf 15772155968) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 4362592303) (lf 1008928926440472734) (lf 3178773)) (node (lf 6641602578041397330052) (lf 127008023109831) (lf 136905372803301) (lf 3293511)))) (node (node (node (node (lf 873787397950718084) (lf 3178845) (lf 873787397950718084) (lf 873787397950718084)) (lf 26940786663461) (lf 630851) (lf 68727060930661)) (node (node (lf 25840603766799) (lf 85771570872336) (lf 25840603766799) (lf 25840603766799)) (lf 62125695688745) (lf 123709085556881) (lf 1007667)) (node (node (lf 10134659209) (lf 15302156388) (lf 10134659209) (lf 10134659209)) (lf 12819325083) (lf 68725987057741) (lf 9445872513900345131196)) (node (node (lf 53330676293661) (lf 16913031292) (lf 53330676293661) (lf 53330676293661)) (lf 35738221944865) (lf 106993846205060452603936802) (lf 3408169))) (node (node (node (lf 13221666949) (lf 3359079) (lf 13221666949) (lf 13221666949)) (lf 1417379) (lf 6241755205) (lf 139104127590573)) (node (node (lf 7674638256168252833928) (lf 138548129792016) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030849681) (lf 14698569875) (lf 2056371)) (node (node (lf 120407060603027) (lf 117659019165736) (lf 120407060603027) (lf 120407060603027)) (lf 33538661785629) (lf 16980353229) (lf 141304224686273)) (node (node (lf 12953329809) (lf 126459138850916) (lf 12953329809) (lf 12953329809)) (lf 680003) (lf 9003074083391570215076) (lf 3473717))) (node (node (node (lf 13355835527) (lf 3441009) (lf 13355835527) (lf 13355835527)) (lf 12685025453) (lf 6376005711) (lf 132507191861423)) (node (node (lf 10537312403) (lf 138548935098396) (lf 10537312403) (lf 10537312403)) (lf 417811) (lf 52232641372183) (lf 16712130775)) (node (node (lf 51129505521685) (lf 12080472116) (lf 51129505521685) (lf 51129505521685)) (lf 139101174472861) (lf 6376054815) (lf 3318163)) (node (node (lf 55528357437477) (lf 16913358972) (lf 55528357437477) (lf 55528357437477)) (lf 15369543813) (lf 9076843046387410583718) (lf 3440961))) (node (node (node (lf 11342520453) (lf 3187075) (lf 11342520453) (lf 11342520453)) (lf 4228243471) (lf 1712209) (lf 132507192107217)) (node (node (lf 1237015) (lf 138549069316126) (lf 1237015) (lf 1237015)) (lf 170427658059798) (lf 6376087635) (lf 16980599003)) (node (node (lf 122606218043535) (lf 14362001475) (lf 122606218043535) (lf 122606218043535)) (lf 4362592287) (lf 6510338129) (lf 3293463)) (node (lf 1368103) (lf 8486466157489704943750) (lf 15638241449) (lf 3244363))))) (node (node (node (node (node (lf 286739) (lf 3277139) (lf 286739) (lf 286739)) (lf 56627600613383) (lf 14027382921) (lf 9150666052579048063144)) (node (node (lf 1384585) (lf 3441021) (lf 1384585) (lf 1384585)) (lf 11879702671) (lf 12396644407632502292496) (lf 141303419347153)) (node (node (lf 5838725143) (lf 12885426211) (lf 5838725143) (lf 5838725143)) (lf 2039989) (lf 14832853147) (lf 68726792364093)) (node (node (lf 8191210140627843072142) (lf 15302418532) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 516143) (lf 123710025113761) (lf 3359007))) (node (node (node (lf 2483200005) (lf 3408225) (lf 2483200005) (lf 2483200005)) (lf 1333091880732491784) (lf 1925325) (lf 68726792429645)) (node (node (lf 113811198713999) (lf 98965710602256) (lf 113811198713999) (lf 113811198713999)) (lf 35737416605713) (lf 132506252353681) (lf 2023669)) (node (node (lf 1220745) (lf 1925283) (lf 1220745) (lf 1220745)) (lf 35738222026781) (lf 15101305051) (lf 8255299679)) (node (node (lf 123705863954589) (lf 15772336214) (lf 123705863954589) (lf 123705863954589)) (lf 1441187618913386528) (lf 59930162274341) (lf 3195179))) (node (node (node (lf 2617319431) (lf 3539303) (lf 2617319431) (lf 2617319431)) (lf 1925295) (lf 15906513101) (lf 1957999)) (node (node (lf 10134659219) (lf 98966515908636) (lf 10134659219) (lf 10134659219)) (lf 132503030800529) (lf 134155184259220) (lf 16980582645)) (node (node (lf 981886983952629915) (lf 15771959336) (lf 981886983952629915) (lf 981886983952629915)) (lf 95509714830349899919622172) (lf 53332690034775) (lf 141303419248833)) (node (node (lf 1335331) (lf 138553766936676) (lf 1335331) (lf 1335331)) (lf 1859779) (lf 56631493189671) (lf 3424567))) (node (node (node (lf 1122313) (lf 3391859) (lf 1122313) (lf 1122313)) (lf 15906218149) (lf 14027448519) (lf 1974385)) (node (node (lf 12147925139) (lf 105563719991326) (lf 12147925139) (lf 12147925139)) (lf 1482805) (lf 999917328870719638) (lf 17249018101)) (node (node (lf 103914654638229) (lf 12885450816) (lf 103914654638229) (lf 103914654638229)) (lf 9298023808194401697964) (lf 123710025162959) (lf 3482023)) (node (lf 55528894275589) (lf 12027664488512300269574) (lf 15638257893) (lf 3227973)))) (node (node (node (node (lf 1335429) (lf 3490135) (lf 1335429) (lf 1335429)) (lf 96218610196615) (lf 15637979273) (lf 876643)) (node (node (lf 112710479126669) (lf 3359103) (lf 112710479126669) (lf 112710479126669)) (lf 12819226767) (lf 132506252353743) (lf 9445818464107210014896)) (node (node (lf 14429642899) (lf 1335363) (lf 14429642899) (lf 14429642899)) (lf 2039977) (lf 14698569883) (lf 14020088513050138345532)) (node (node (lf 35736342749213) (lf 1597547) (lf 35736342749213) (lf 35736342749213)) (lf 106115691307167) (lf 1013431976714698912) (lf 3195173))) (node (node (node (lf 10000343173) (lf 3539297) (lf 10000343173) (lf 10000343173)) (lf 11342749833) (lf 1794243) (lf 110016824868412175078228012)) (node (node (lf 26940249612297) (lf 117657408552976) (lf 26940249612297) (lf 26940249612297)) (lf 62125695639569) (lf 6107586579) (lf 2007219)) (node (node (lf 17044376608787) (lf 16644333688) (lf 17044376608787) (lf 17044376608787)) (lf 68723570860061) (lf 14832853149) (lf 210014908956734)) (node (node (lf 106113677910161) (lf 125359358771296) (lf 106113677910161) (lf 106113677910161)) (lf 17248559293) (lf 1603340847750348836) (lf 3326251))) (node (node (node (lf 4764917767) (lf 3162479) (lf 4764917767) (lf 4764917767)) (lf 1417261) (lf 13758931085) (lf 7584211023)) (node (node (lf 12013723795) (lf 117658213859356) (lf 12013723795) (lf 12013723795)) (lf 8855234388183685070992) (lf 1761367) (lf 16980549861)) (node (node (lf 18143888236565) (lf 105565196386356) (lf 18143888236565) (lf 18143888236565)) (lf 103916399665309) (lf 6510338135) (lf 1157561459784024256)) (node (node (lf 811043) (lf 136354877866086) (lf 811043) (lf 811043)) (lf 15369609413) (lf 1612349146650951718) (lf 3359035))) (node (node (node (lf 9731907719) (lf 3375481) (lf 9731907719) (lf 9731907719)) (lf 3288719399) (lf 14966972615) (lf 1657386792662171728)) (node (node (lf 12147925125) (lf 123155906297886) (lf 12147925125) (lf 12147925125)) (lf 11363464594523139899412) (lf 9076798001593970114710) (lf 2056315)) (node (node (lf 8117414157133615939732) (lf 125357211287616) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1564735) (lf 122609976598687) (lf 3178761)) (node (lf 125906229502117) (lf 15503909063) (lf 16712016103) (lf 3162439)))) (node (node (node (node (lf 1597575) (lf 3227993) (lf 1597575) (lf 1597575)) (lf 1035923583082487970) (lf 127556637982856) (lf 1925347)) (node (node (lf 918828892453732493) (lf 3473791) (lf 918828892453732493) (lf 918828892453732493)) (lf 1450033) (lf 16174948557) (lf 9445818463007429755056)) (node (node (lf 118208171532435) (lf 15033172003) (lf 118208171532435) (lf 118208171532435)) (lf 94905178124558541550665754) (lf 68725987057755) (lf 141304224522429)) (node (node (lf 53330676293663) (lf 16643981379) (lf 53330676293663) (lf 53330676293663)) (lf 1581121) (lf 1153045214430625952) (lf 3227943))) (node (node (node (lf 11074117765) (lf 3424613) (lf 11074117765) (lf 11074117765)) (lf 385069) (lf 5436448837) (lf 139104396091597)) (node (node (lf 7674638247921714299016) (lf 15771762704) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 97318524493969) (lf 1728659) (lf 2023603)) (node (node (lf 87421711769747) (lf 105564391079976) (lf 87421711769747) (lf 87421711769747)) (lf 35738221912093) (lf 139103322218701) (lf 141304224751841)) (node (node (lf 12953329821) (lf 131956428636256) (lf 12953329821) (lf 12953329821)) (lf 1597507) (lf 9003074085041039229092) (lf 3375413))) (node (node (node (lf 11208302727) (lf 3342703) (lf 11208302727) (lf 11208302727)) (lf 4094009381) (lf 8707854109071898083468) (lf 110620845065368920025317422)) (node (node (lf 29139004465171) (lf 15771861020) (lf 29139004465171) (lf 29139004465171)) (lf 3959857203) (lf 5839052823) (lf 16443547829)) (node (node (lf 51129237069845) (lf 123157382692916) (lf 51129237069845) (lf 51129237069845)) (lf 139101174472885) (lf 6376087639) (lf 3252619)) (node (node (lf 1859747) (lf 16643981419) (lf 1859747) (lf 1859747)) (lf 15369609413) (lf 9076870068535266394310) (lf 3277117))) (node (node (node (lf 1122439) (lf 3473785) (lf 1122439) (lf 1122439)) (lf 4228243495) (lf 14966972559) (lf 1657386792527724592)) (node (node (lf 10537312389) (lf 15771877406) (lf 10537312389) (lf 10537312389)) (lf 9002857884217955877012) (lf 1794139) (lf 1007707)) (node (node (lf 86441664369572614550798350) (lf 131954281152576) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 4362592287) (lf 1004422578034032798) (lf 3277077)) (node (lf 8412526040113757855906) (lf 118211393151111) (lf 16175145189) (lf 3342663)))) (node (node (node (node (lf 1089541) (lf 3277149) (lf 1089541) (lf 1089541)) (lf 10920688686960707141640) (lf 12175328519692063703106) (lf 62129722662989)) (node (node (lf 87420906365063) (lf 86871082516496) (lf 87420906365063) (lf 87420906365063)) (lf 62126769446959) (lf 132505178579089) (lf 811091)) (node (node (lf 1237141) (lf 15435874339) (lf 1237141) (lf 1237141)) (lf 12550824091) (lf 53332555702301) (lf 9445872513900345000124)) (node (node (lf 53330676293649) (lf 123159664394326) (lf 53330676293649) (lf 53330676293649)) (lf 11806208975238779502624) (lf 15504023779) (lf 3424553))) (node (node (node (lf 13221798021) (lf 3408231) (lf 13221798021) (lf 13221798021)) (lf 1532077) (lf 7315497029) (lf 130307497500845)) (node (node (lf 1543675923) (lf 86871887822876) (lf 1543675923) (lf 1543675923)) (lf 97318390276241) (lf 14832787605) (lf 1859795)) (node (node (lf 102815008776339) (lf 123156577386536) (lf 102815008776339) (lf 102815008776339)) (lf 68723570810925) (lf 14832738461) (lf 141304224555201)) (node (node (lf 15100813457) (lf 15301697636) (lf 15100813457) (lf 15100813457)) (lf 811075) (lf 9003074085041038983332) (lf 3506485))) (node (node (node (lf 11208417415) (lf 3457393) (lf 11208417415) (lf 11208417415)) (lf 11879686285) (lf 7449747535) (lf 131407143362735)) (node (node (lf 12147925139) (lf 10603487262) (lf 12147925139) (lf 12147925139)) (lf 12550840499) (lf 12617996332616565440534) (lf 16577781975)) (node (node (lf 51131384602653) (lf 15772057652) (lf 51131384602653) (lf 51131384602653)) (lf 139100905971885) (lf 6375989279) (lf 3326211)) (node (node (lf 29139809902597) (lf 136355548954736) (lf 29139809902597) (lf 29139809902597)) (lf 1630279) (lf 9076870068535266164902) (lf 3473729))) (node (node (node (lf 1122437) (lf 3219847) (lf 1122437) (lf 1122437)) (lf 7449600047) (lf 62128917192781) (lf 141303419363537)) (node (node (lf 2080563219) (lf 11274616867) (lf 2080563219) (lf 2080563219)) (lf 170428463366166) (lf 6376087579) (lf 16980598971)) (node (node (lf 7010483411371519295630) (lf 14362894422) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 4228341791) (lf 6510321697) (lf 3326231)) (node (lf 3154452519) (lf 14027382981) (lf 16712081641) (lf 3260747))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x63c4f2c3770745 0x25ac278896c93cf 0x27ae378872e93d3 0x9940b549ed8712) (w 0x1a6c39749ef84c6 0x1dc03f801c93e3 0x20d6442883493e7 0x113c04a49f590b6)) (q (w 0x1c94354872093ef 0x173435082fc8e43 0x27e644887c28e4b 0x220a4fdc55513d9) (w 0x27fe41389fd910a 0x16e62dc86ab0b7d 0x8e41c381ff05f1 0x1d5c3c687a903d2))) (q (q (w 0x243a887550ea6 0x1e36324872c8b7f 0x10cc04c80a1016d 0x5c418d814a8143) (w 0x1a7417d4a0182da 0x1f2c502c72f1407 0x203c3b28769112a 0x15942194a079016)) (q (w 0x1ab42624a098ad6 0x1aec26344c5899a 0x282e368871b099b 0x41c506c2d505f5) (w 0x28461718390941f 0x2204509c891111d 0x285e386872f142b 0x286608681110039)))) (q (q (q (w 0x139e27386b509d9 0x1322276c56707d2 0x287607d8a1b87a6 0x1c2450fc9fd10b5) (w 0xc3c49b4a218cde 0x223c3984a2392f2 0x1cdc4b64a258eda 0x1d144bd4a278e72)) (q (w 0x24da513ca271376 0x932514c3050602 0x1722515c38d071e 0x22444374a2d8b36) (w 0x3cc2634a2f911e 0xe7c51287d89463 0x23ec0d98978944b 0x22143ed4a339372))) (q (q (w 0x28de1868a22946b 0x252a51cc87f0ff5 0x288e5118a370612 0x28de0e081ab11dd) (w 0x209251dc4a10b19 0x1a9251ec88f1122 0x1bb2432c76d10ca 0x1b2c3764a3f8d8e)) (q (w 0xc14183894a9483 0x1db4447872e9487 0x21d43dd4a458fb2 0x29264138582948f) (w 0x1eda525c3f100c9 0x293e17c8a4d93f2 0x294649b85fd12dd 0x16d2529c6310b69))))) (q (q (q (q (w 0x20b44154a558bfa 0x295e51a87b89057 0x13aa52cc82b0b05 0x1bc43954a5b87de) (w 0x293e52782ec94bb 0x13a252fc02105d9 0xf342614a618ad2 0x24d4187896294c7)) (q (w 0x1b645184a439486 0x29961f884e69463 0x1bc4533c3790e5d 0x29ae44887d894d3) (w 0x223c3b687d90749 0x29be0db88be94db 0x231a538c9f90fb1 0x153c2c14a7381e6))) (q (q (w 0x239c18488e294eb 0x9f413c82f894ef 0x9f61e684c484f3 0xbe253cc1a10301) (w 0x12842cb4a7b8f86 0x29fe16a82ec94fb 0x24d2540c7150b69 0x224442c4a8381e6)) (q (w 0x2592543c83d150b 0x258a544c6cd0d8e 0x1a743964a8b81e6 0x2a3e3188720951b) (w 0x1e123aec75d0ef9 0xc2449a47698ed2 0x1e16514894f0efb 0x2582548c9f50ced)))) (q (q (q (w 0x192433a4a9381e6 0x1eb44118800952b 0x7254bc239083e 0xd5c38f4a9987e2) (w 0x1c7a54ec6d31537 0x1d843d74a9f8646 0xb5452747af8472 0x1ee44428870949f)) (q (w 0x2a8e25984c69543 0x1c7a552c6a10b59 0x27b2553c3610da6 0x2552554c583147a) (w 0x4aa555c93d060a 0x21b43bc4aad8342 0x29ce0768a728ef3 0x131a557c6490e61))) (q (q (w 0x238a558c5410da2 0x110c20c4ab38342 0x1d843bf4ab5882e 0x2ade44287b88eff) (w 0x266649789990039 0x13aa55cc6ad0e3d 0x29ac4474abb87e2 0x2af6536873094d7)) (q (w 0x2afe4ab81c1129d 0x2aba54cc3c31531 0x23ba560c76d111e 0x1c82561c1b90342) (w 0x21d44394ac58c36 0x1b8c564c7dd158f 0x2992566c3a51597 0x6e40954acf8ac6)))))) (q (q (q (q (q (w 0x2b4e2b484e695a3 0x20cc56ac8911079 0x2b6637b872e95af 0x144a56dc69d0e5d) (w 0x1eb411c4add8dfa 0x2b7e28a85968f5b 0x2b8649f830f1371 0x1cb4542ca85111d)) (q (w 0x1b8c3b3887695c7 0x192433a876790be 0x140c225843295cb 0x2b9e2ca859708de) (w 0x2ba625e813d0a25 0x2bae3b6883d0b91 0x23ae47088eb0039 0x2bb60898115021e))) (q (q (w 0x24544bf8a1911d9 0x14840b14a1995da 0x2bbe53883a282c7 0x221a578ca47110d) (w 0x2bc43864af390ea 0x2bde1bc83a295eb 0xbac3dc87630fb6 0x14843864af985aa)) (q (w 0x2bf628286c495f7 0x131257fc53f04f9 0x27cc1e6841b088a 0x27ce25a84b70866) (w 0x14b432286910e99 0xf341e883ff0866 0xf0c4f984c9098e 0x3c4070801c93e7)))) (q (q (q (w 0x4aa4f9c3c313e6 0x221c3864b018106 0x1d963dd87650de2 0x160a3ddc6f10e19) (w 0x1bc43854b038336 0x2c1e1ee84c8960b 0x27ea584c9f91101 0x1c32447c76d111e)) (q (w 0x1f6444083a30afe 0xde417c87c31122 0xbe2585c3350de2 0x1bc41bc870d1612) (w 0x285e3788a169613 0x1f0c586c37905f1 0xba43db8b0f8eda 0x2c4e3ec83a29623))) (q (q (w 0x2bbe1bc8aef05f1 0x28d44414b1585aa 0x1e7258bc3a3146b 0x88458cc7b9110a) (w 0x2c6e0f082ad05d2 0x2c763cf88750fb9 0x1f3426f876b1021 0x74c1f589f2963f)) (q (w 0xa0c2ea85d300c6 0xc3c10a823b048e 0x18c0e98579061a 0x174c36d86cb0dda) (w 0x17561e885ba8ba7 0x27ce386876b1119 0xd042908af505d1 0x2142590c6f115eb))))) (q (q (q (q (w 0x195c591c41f1472 0x202e43a880a964b 0x2c9e0cb837d0749 0x1f1e44a88750f8d) (w 0x1d52594c72f05f2 0x2cae00487a910da 0x16d42dd82670c85 0x2cbe1af824c965b)) (q (w 0x2cba3cfc8750f3d 0x220c386435186a2 0xf745964b2f8ec6 0x2cce16a82e89663) (w 0x29ea59ac6990b55 0x18ec2da476d8eda 0x2cde35082f894f7 0x93259cc2d505f1))) (q (q (w 0x16b21a9c35306c6 0xc741c8436383c2 0x1d7a18ec1870302 0xb84069475f8ec2) (w 0x2cee1cb874c8ec3 0x106a407c82d101d 0x7841104b3d80f6 0x2d063788708967f)) (q (w 0x2ca25a1c3791671 0xe245944b4586f2 0x1c325a3c6f10aaa 0x2c5c3864b499102) (w 0x2d3652b83a29697 0x9843464b4f85d6 0x1a343228b518d2a 0xa0c114821496a7)))) (q (q (q (w 0x2d5e312870a96ab 0x225acc66b0e15 0x16d23aac7570eaa 0x111c32247578d92) (w 0x23b25adc68f0d2a 0x1c225aec54f0aaa 0x1dac3d14b5f887e 0x1f363b587cc8f47)) (q (w 0x1dac3e04b6185f2 0x2cae595823896c7 0x16a23d4c7a90471 0x1ff420f4b658d32) (w 0xd261a4824c8ffb 0x217a5b3ca350e25 0x20a6414885f90c2 0x1e725b4c2ad167d))) (q (q (w 0x1dac4314b6b906a 0x299a3b5c7e30cee 0xb4c17b4b6d8d3a 0x1d4c3a8800896df) (w 0x1d4e43087a08ea3 0x1e863b188830f75 0x2dce57b8b718fb6 0x2d525bac37705fd)) (q (w 0xb5417e4b5583a6 0x2de628a84c696ef 0x11f420d4b7b81aa 0x2dfe1ee85ba96fb) (w 0x16da4f9c9f30fc5 0x4dc0b74b818d92 0x2e1634e870c9707 0x1ee44418b8785d6))))))) (q (q (q (q (q (q (w 0x21f43c047638ec6 0x1ee622884c28f03 0x24f2441c0fd030d 0x4dc0694b898a9e) (w 0x1c3e378870e9717 0x2e1a5c6c69d05d5 0x2d2445c88b0f7e 0x22443cd4b8780f2)) (q (w 0x1a523e1c7c3171f 0x15042634b918e6a 0x2e5609d816e9727 0xbf25cbc30f1299) (w 0xb545a34b9981fa 0x2e761bb8b389737 0x1c225a6cb4d05d1 0x12cc2744b9f8c3a))) (q (q (w 0x189419f870a9743 0x107c51c88209747 0x28e60458b869043 0xe9a1b3c31b06cd) (w 0xd541a44ba58556 0xda411f836c8693 0x1cac542867086ab 0xdb652682ea86d3)) (q (w 0x1312542c5690b1d 0x12cc2644ba78792 0x15741be872e9753 0x2eb635085aa9757) (w 0x1f0441b8baf85da 0x223444387e510ea 0x2b8e57186708f83 0x2a5a5d8c6490e55)))) (q (q (q (w 0x181a099c1310266 0x2ece20984170942 0x17725dac8751129 0x2ede36d85e50b3e) (w 0x13925dccaf3106d 0x158c2724bbb8ace 0x1a643844bbd8972 0xd225e0c5a9177f)) (q (w 0x9321a4c35713ba 0x173a1a5c34b06b2 0x11c43314bc38c92 0x2f1e1328170978b) (w 0x2f263298655152d 0x2a1e3388a870b91 0x19c442ec87510b9 0x155c54b4bcb9082))) (q (q (w 0x10ec3128381070e 0x19c4396872b08ba 0x21d442c88950cea 0x173c41e88411122) (w 0x2f3632486f1040a 0x192430e8bcb0b95 0x15744f64bcb8b36 0x2f4635184de979f)) (q (w 0x19c25e9c6490b91 0x1a642e44bd58c92 0x2f6624a859697af 0x21d441b4bdb8a6e) (w 0x1c445dc85aa906f 0x2752388c62903ba 0x186c38e4bdd8bfe 0x2ed65da884097bf))))) (q (q (q (q (w 0x23925f0c5450b29 0x28264a9895f1412 0x1652421c8611085 0x15a42ca4be3891e) (w 0x1c461a1871097cb 0x2f9e24785670b29 0x2fa62b1852b0b21 0x2caa41ecb8f1079)) (q (w 0x4c4097809b013a 0x26e0c6817502f2 0x23f2097c61d0e15 0x20e25c7c9ad0aba) (w 0x1454262483990c2 0x2bce579887297d7 0x1c7a5f6c3df0b99 0x4e40b74bef8a66))) (q (q (w 0x2fce318871c97e3 0x172a5fac71d13b9 0x1642ee4bf78c92 0x2fee2a2818697f3) (w 0x19da5fec0f30991 0x17825ffc709143e 0x12cc5fe4c018dbe 0x115404c4c038db2)) (q (w 0x1d7e3af8008980b 0x2ffa603c56309cd 0x9842de4bff8de2 0x302e15788ba9813) (w 0x2892606c47d0b29 0x166c2e54a258c92 0x30461f98418981f 0x46a42ec85d10e5)))) (q (q (q (w 0x137a08dc00d0016 0x22e2439c899101e 0x1f8a609c2ad0556 0xdc0b847e38fca) (w 0x305e2cd85cc982b 0x306625085eb0831 0x210260dcbb50e61 0x14cc263484190ea)) (q (w 0x30762a2859090eb 0x307e1ad834d0499 0x1782610c59f0bad 0xcc2644c238c8e) (w 0x22a41578976984b 0x1e2e3f2878a984f 0x2eaa614c3f31831 0xcec46a4c2b8de2))) (q (q (w 0xdf45364c2d93a2 0x41c47e4a6d9856 0x30c608388f2985f 0x27da619c55d13d5) (w 0x74c10c49f78072 0x85e0e982168433 0x1992172c1d505c9 0x185433046658c2a)) (q (w 0xff61e183fc8cc3 0x8522d0c3c70b41 0x1854331421583a6 0x190630986408cc7) (w 0x1912321c6130c85 0x7440fc46458c26 0x7d60e881f483f3 0x7da0fdc1d103f5)))))) (q (q (q (q (q (w 0x1b7452041f783a2 0x2f1630a8bc4986b 0x18b2317c60b0c5d 0x182c315462d8c16) (w 0x8360e5820c8c57 0xf9a258c3bd0961 0xee41e543e78776 0x195e30686568797)) (q (w 0x7a22cec60f0b39 0x1b542ea41e98392 0x28e60da8a388bab 0x2ff25bfc6d516fd) (w 0x41c5ba4bfd8db2 0x2b9e1e08ae696eb 0x2f22598c6d51661 0x5c0504bc98c1a))) (q (q (w 0x16fe0e485be8143 0x223adc75b0011 0x1dcc06240098eb2 0x1d663d28238818b) (w 0x8e23b9c7a70471 0x1ec414042398f56 0x1e963e783168503 0xc5a3d3c7d1062d)) (q (w 0x1fe420f43178fa6 0x1ec63fd841e8f57 0x107a3e7c7ff083d 0x200c20f47d19002) (w 0x12c640384b0883f 0x1672280c81b0a01 0x219c352459d9062 0x1fe643586a48fa7)))) (q (q (q (w 0x1e1a352c8690d49 0x22443d247879122 0x1e9e44287a68f4b 0x1f4a280c8850a01) (w 0x218414047d3910a 0x1e2641687888503 0xc5a062c82d0189 0x21f43f743178fca)) (q (w 0x1fbe43e884e8fcb 0x1eaa3acc87d0eb1 0x21fc3c747ab90fa 0x1dce43f87728f1f) (w 0x1e423d8c87f0f61 0x21b43cb479190da 0x1f9e43687e68f2f 0x205a3f9c86d0fe5))) (q (q (w 0x21543f447fb90da 0x2642a80088fd3 0x1f3a11cc8550471 0x208c3b847cf90aa) (w 0x1fae41187ea8ee3 0x20623fac8230fe9 0x208c3ad47ff9046 0x1f4641187d08eb7)) (q (w 0x72400c9910039 0xf1400e44298852 0xf061e0801c878b 0x72401c90d0039) (w 0xedc00e4807931e 0xf0e1e1801c876f 0x721e3c3c70039 0x10bc00e44238846))))) (q (q (q (q (w 0x205e49d801c885f 0x7240cc9870039 0x267400e481b92d2 0x20b64ca801c9047) (w 0x72418c97f0039 0x260c00e484f9316 0x21864a9801c90ab 0x72433c8ad0039)) (q (w 0x6c219401d919a 0x21a648884328037 0x10ca008c0110865 0x249c4344017802e) (w 0x200649388008867 0x200a2d0c1d70b41 0x249440341c7838e 0xede48783b69007))) (q (q (w 0x16721e3c1d7078d 0x240440b459d839e 0x205e48e8818900f 0x208a40cc9091035) (w 0x24ac416481b9266 0x20b648a88309047 0x2152418c921109d 0x2414430484f9232)) (q (w 0x2186451886690ab 0x28200ec8c30039 0x7845d740a18016 0x1c4c30d85bc90cf) (w 0x131426485150d7e 0x2b2c1d348698daa 0x283c538839e90d7 0x7842d7439f86ee)))) (q (q (q (w 0x78455282e890db 0x21fe1be8acc90fb 0xf12442c0771851 0x131c26284b707a6) (w 0x2372448c6d10a66 0x2caa451c333066a 0x77c456c2d905ae 0x106a466c2f105d6)) (q (w 0x243625085f707a2 0x21f655b883510f9 0x4400b801b1331 0x2eb4174491193b2) (w 0x22344438b63106e 0x24ee0f0861d0e16 0x254e1bb810705f5 0x226c4b4c7cd05f5))) (q (q (w 0x41c16a8389179e 0x1904135871e92ff 0x261e22686bb1307 0x282c36884c7098a) (w 0xe24507498b8a66 0x1b8c55082ea931f 0x2b241d1499185aa 0x2676199886a932b)) (q (w 0xdf44cac9950dc5 0x38407888069543 0x12843018418954b 0x2584324895a975f) (w 0x30e616a8952986f 0x279a566c2b11599 0xcec4634c3b9596 0x260c38d4c3d866a)))))))) (q (q (q (q (q (q (q (w 0x28c425b83c09307 0xccc1cf4c3f898a 0xb541b68a0e873f 0x19da620c37706db) (w 0xccc4f3485d90ba 0x1ef441c85aa9887 0x24ec1748699188b 0x132a623c61d03c2)) (q (w 0x1a746234c498792 0x191c396493b9276 0x27f45df85aa988f 0xfbc2f04bbf906a) (w 0x99c3204c4b8dbe 0x8041038b2a989b 0x31460fe8220989f 0x172a629c3970e9d))) (q (q (w 0x31562cd8649040a 0x13aa62bc54915b1 0x8146074c598d76 0x317615683a698b7) (w 0x317e0e581c90441 0x318625d811701a5 0x38e071813705c2 0x18be3e8884b0c5d)) (q (w 0x1c7a631c2dd05f5 0x29405c4c658dfe 0x1bbc2a2872e98cf 0x8142e64c6989d2) (w 0xe242aa873098d7 0x39c07d83b698db 0x31c61f6841298df 0x13ac2a280fd1409)))) (q (q (q (w 0x3e42634c7389ca 0x31de369854118eb 0x244263cc53d14c5 0x13a463dc56f0ada) (w 0x2f4e2cd8bd298fb 0x4400b801b1031 0x320634e82f898ff 0x1cba641c20305f9)) (q (w 0x18343374c858706 0x16ac48d4c878c16 0x2352644c1c9039e 0x4645324c8b87de) (w 0x323e3c58174991b 0x20943e68a131409 0x16a2648c583105e 0xefc4c2899b0c3a))) (q (q (w 0x1c2c4ed4c938772 0x4ba64ac60b0c22 0x1f541a24c978de2 0x1f563088708868b) (w 0x139a64cc1191575 0x1bd43864c9b8ade 0x1b6450e4c9d865e 0x327e30e8b40943b)) (q (w 0x328608b81191331 0x328e13882750e59 0x32963d588490c59 0x329e30582550876) (w 0x88a652c60b1949 0x32046514ca983b2 0x1eca655c27104de 0xbe215ac2b50eb2))))) (q (q (q (q (w 0xfbc27247b38702 0x9543164cad8dbe 0x1ece16d87b28c5b 0x32be1e5875f0fd9) (w 0x16aa658c3b90052 0x1a842e64cb38c1e 0x32de13882f8996b 0x88a3eac60b0fa9)) (q (w 0x2f0265cc1cb0392 0x17325e0c627086e 0x9bc6074cbb809e 0x20e443b4cbd84ea) (w 0x32ee0268cba997f 0x5da660c59b0b51 0x1af438f4cc3826a 0x1ebc4264cc585ee))) (q (q (w 0x1caa426c60b0c5a 0x1caa663c6110c1a 0x1be43974cc98d32 0x3312666c3731997) (w 0xfbc2eb4cc58da6 0x32ce3058cb2999f 0x334631482530e15 0x2192669c3730745)) (q (w 0x1c2a381c7030b4a 0xfc1e04cd596ca 0x9ce1398cc299af 0x205a661c0270445) (w 0x3366008801b002e 0xd2266dc4b314b5 0x335a1a4c3571266 0x3f42734cd783a2)))) (q (q (q (w 0x337e2a284e699bb 0x16ba63fc97518fd 0xf7c66f4ce183b2 0x1cb2671c0fd19bf) (w 0x112c2a14ce58df2 0x210c43b4ce78992 0x33ae00d83c299d3 0x33b63e8884b0c55)) (q (w 0x334a677c8570cad 0xa843d64cd38652 0x5c4164cf18532 0x33ce4d3801b0022) (w 0x2c761d28b1d0449 0xe8a67ac3cd0825 0x29141d14cf78fc6 0x33ee3ee83a299f3))) (q (q (w 0x316a67ec6ff0e45 0x1e240bc4cff9836 0x328463d84e682f3 0x284c5b682fa9a03) (w 0xe943ec8b6d93f2 0x341641e82249a07 0x8142d68b6b0445 0x6bc1da4b6b8b36)) (q (w 0x316c23185cc9a0f 0x32b2684c2050b36 0x191c3954cad8966 0x343641f85cc9a17) (w 0x139a687c3ef0831 0x343a688c0fd07be 0x125c4884d138bd6 0x2b545f64d158916)))))) (q (q (q (q (q (w 0x2c5e58b87ba97db 0x335a68bc6ff0e39 0x1f344234d19802e 0x148419d8b4a9a37) (w 0x154c2a487d09697 0x154c2a487fc9a3b 0x19641f585de9a3f 0x1db63b6879a9a43)) (q (w 0x31fa691c89b0e61 0x1732692c56d0ade 0x34162cd82051a0a 0x932693c61d0ced) (w 0x1772160c2c10576 0x1caa277c4ef0d7e 0xfec2754d1f9a3e 0xfa41f88cea9a53))) (q (q (w 0x6c00b882299d7 0x27e417d4d2b93aa 0x39c1e14d2d8fb2 0x34361028d0c9a5f) (w 0x2db2414c8290b05 0x2872698c3770aaa 0xf245be4d338966 0x18945b383a696fb)) (q (w 0xfbc2734b678672 0xfa42b784e49a6b 0x34e603984189a6f 0x2db269dc48d0831) (w 0xa3410a4b6d86f2 0x12a269ec5dd0bae 0x106269fc419156a 0x34fe69f8d4188d2)))) (q (q (q (w 0x10422d0c6170b41 0x340a6a1c4190066 0x155455e4d0386f2 0xab46814d4586fa) (w 0x352607384c89a8f 0x104a58ec2051639 0xc8c5ef4d4b80aa 0x303c10e867097bf)) (q (w 0xf126a6c85f0b56 0x28f44f54d4f8976 0x35462358662947b 0x354e1ba8cbd0749) (w 0xbe26aac05107cd 0xbf26abc3750412 0x116c2e44d598416 0xb405c445b88be))) (q (q (w 0x82c2e64d5b8176 0xcd438543e387c6 0x357e1e881f89abb 0x2626b0c1090419) (w 0xb605c80bb005a 0x15ac6b1c4890b29 0x19243788a209acb 0x2b26b4c61d1acf)) (q (w 0x35ae0c18181051e 0xda26b6c7d31125 0x4ba1b4c6490de2 0xe526b7c89313fa) (w 0x2621c9c393048a 0x97c01a845302d2 0xff201ac0b50176 0x1b2c264416988de))))) (q (q (q (q (w 0x18743788ae2872b 0x434088880695c7 0x35ce39d871a9ae3 0x1c6a6bac5330989) (w 0x187466a4d778c62 0x35ee18d81489af3 0x2fe2530c11314c1 0x308c3984bf980ae)) (q (w 0x27fe4ff85829847 0x224a6bcc3351af1 0x285a597c6f1165e 0x19da50bc5210682) (w 0x1dc1e24d7d890a 0xdf42aa8aae9aff 0x357e1e98d5e9b03 0x174e2eb85d30bb1))) (q (q (w 0x1d5a6c1c59f0b6d 0x13aa6c2c5e50b3e 0x357c2624d878966 0x3ec07388069b13) (w 0x17942cf85d29b17 0x12cc2614d8d8db6 0x36461e884c29b1f 0x1a5a6c9c5330e41)) (q (w 0x2ed43964d958942 0x366612e80b29b2f 0x16526cdc59b0b55 0x73417c4d9d8942) (w 0x1bc44cd4d9f8396 0x21ba6d0c5910e7e 0x1b2c2634da393f2 0x369e1e984c29b4b)))) (q (q (q (w 0x24ea6d4c37905f5 0x1bc43e94dab866a 0x36be3a285909b5b 0x36ba6d8c6cb1b4d) (w 0x281c26f4daf8382 0xeda6dac55d1b67 0x36c42638db78192 0x36e6283850f0d96)) (q (w 0x1cb26ddc1250b21 0x22045acc3a116b2 0x1f4c43287db1126 0xefc1de82d5066a) (w 0x21ca6dec3790de2 0xeec0838c2b0aba 0x3c46db4873877a 0x21c26dfc4c71b6f))) (q (q (w 0x3341db4dad9b5a 0x13144be83d31742 0x36fc3538db709e2 0x3706287850d0a0e) (w 0xb5443288331925 0x28c426389510daa 0x1d1c39f89931b6e 0xefc1de85911b42)) (q (w 0x143c6e089810382 0x36e44cb85070a1a 0x370e1e984c49b43 0x1a9c2634dc581ee) (w 0x1b444cd4dc789d2 0x141c2878dbe9b93 0x2bda6e4cdc91b7f 0x372e1998af7833a))))))) (q (q (q (q (q (q (w 0x37363718cbf0b51 0x163a6e7c3bf0772 0x18746e74dd18946 0xde44328b129b9f) (w 0xef42c7818b0de2 0x2c4e19a82d5077e 0x26146e789930942 0x141c28689970daa)) (q (w 0x36e46d089671b92 0x368436c89509b43 0x13c44be4da19b7e 0x36846e089809b7f) (w 0x175a6d0cdb9132e 0x16b44c24db987d6 0xc7c17b81d903e6 0xefc1dc83b70292))) (q (q (w 0x204664788109b83 0xb5419a88651691 0x2d4a5a4c3bf077a 0x4ac4c98469081e) (w 0x5946e784e708ea 0x33ac4c280cd0036 0x112c1e883b70a86 0x2d244a88bfd143a)) (q (w 0x243c38086f10e96 0x36dc25986e1131a 0x21320b2c51512ce 0x354c2d48bd304a6) (w 0x284c66683a3074a 0x21bc3f1883515aa 0xeec371887b10e2 0x10741df83b91216)))) (q (q (q (w 0x1b7c4c4441d86f2 0x13ac2738545083a 0x26141db8ceb019a 0x232c1e883d3033a) (w 0x1b442a0853d0992 0x263448781651336 0x259c4c08db70966 0x33ac06684ea82cb)) (q (w 0x1a9c1e983cd076e 0x36dc0b284c7098a 0x2604278897d0966 0x5966d0898d121e) (w 0x2c4c1db85670035 0x263425083d3079a 0x1d2e6d686e2883b 0x26146e7841d1325))) (q (q (w 0x254436886d51336 0x36dc51884c7098a 0x11f42c7441d8966 0x242e0488a00909b) (w 0x28060dc81ad0289 0x323e2b384890b1d 0x41c1de83bb1b69 0xeec40884de9b5b)) (q (w 0x41c2ae8811877a 0x62c0d688e906ee 0x107620e897d025a 0x36d609580870621) (w 0xf4c1db8c3f019a 0x1b846db84c5121e 0x36844b38165083a 0x6c00883b6883b))))) (q (q (q (q (w 0x11146e9c48f1b93 0x8ec04c4dd5931a 0x6c052831d0172 0x37026ebc00d019a) (w 0xa5c2a28dd71af6 0x284c41b83a113d6 0x23a445586d90fc6 0x25444468881110e)) (q (w 0x1c340c5818f0332 0x1bc419d8b171692 0x14c429a899b1196 0xde428a898d0a66) (w 0x36840b2841d1baa 0x7cc1884d7b92ce 0x190c35f85bd03da 0x5241ee823f0992))) (q (q (w 0x370636a8da1076e 0x1e8637187a110e1 0x3446eac3d10991 0x373c4c286d51b82) (w 0x14cc29885351336 0x264c0b2841d0dc2 0x21920b2cdb71af6 0x1b7c275441d8de2)) (q (w 0xefc1dc83629af7 0x375e43886e29b83 0x36dc6eac6d51ba9 0x20d46eb4dd98966) (w 0x37644c28dc11bb7 0xc2449c830112a2 0x99c0fa4dd982ca 0x21a61e888689bbb)))) (q (q (q (w 0x21f4174898503b2 0x21ec4388b6313fa 0x266c46583410dc6 0x13c44c085330a6a) (w 0x254416a8db70772 0xc046ec897d1272 0x1c826ecc1650612 0xc2449c4ddf86ba)) (q (w 0x25441e889851b82 0x20d46db84c50602 0x4dc4654db790e2 0x296e36f8a5a9bc3) (w 0x378e1df83bb18d5 0x5926f2c35d0e3d 0x374a0b2cdd91b6e 0x5943714db78936))) (q (q (w 0x16ce2d984ca82cb 0x374e3a38dcf1325 0x376636885410e45 0x379e06480f7076d) (w 0xd04175841d0f6d 0x37866f088e89bd3 0x369a6f5c6d110e9 0x379c4484ded8a66)) (q (w 0x1aec38f831b0292 0x243c39b85331b62 0x20426f7c3b70d8e 0x23a41bb81070aa2) (w 0x370a408c18b0342 0xeda6f8c0f10a82 0x25c0204df387a6 0xc1c18781a903ee)))))) (q (q (q (q (q (w 0x3f46d94df58256 0x1bb26d9c3bd0776 0x36cc6fa85f91502 0x14f44be854f00fe) (w 0x131435a86bf0966 0x8fc1bc8df3072a 0x3c46f88149028a 0xedc3638def1302)) (q (w 0x36ce2f789889503 0xefc1de86ef10c9 0x265c6d08a809bdf 0x20ea540c96702ca) (w 0x37d61768df396c6 0x5944cb830d1501 0x37de1f484ea9503 0x26026fcc6dd09d1))) (q (q (w 0x6a45804dfb8a66 0x37fe18789389bfb 0x1f6c55b82e903c2 0x380616a83330746) (w 0x6744c2830712a2 0x150426488cb07a2 0x6746f04e038d8e 0x3247014de1832e)) (q (w 0x131c6fd837901a2 0x259c36380c901a2 0x1b1c43a4dfb861a 0x381618389509c07) (w 0x1bb2703c53d1545 0x382e2f78e098db6 0x2a02703c6c71c0d 0x2a060b289971bf6)))) (q (q (q (w 0x37ee263844b0991 0x2d22673cce7098d 0x383e4b38e0d8de2 0x14841838951061a) (w 0x38464c0899b1196 0x2542709c19f1155 0x2a044cd83071c1a 0x370a70ac165132e)) (q (w 0xc344b38e150a2a 0x5944cb83b71bce 0x385644687ba9b87 0x24e270bc6cb1435) (w 0x384270cc9891bc6 0x5944cb8a811b86 0xddc19a8b169b87 0x145418689671bc2))) (q (q (w 0x381406886cb098e 0x379c6e1813711d2 0x266c0b289971c22 0xe8a6e1c9811502) (w 0xaac1d24de19a5a 0xfbc2f78ab49bcf 0x36de4c68db69c23 0x2d244c985151626)) (q (w 0x1bc418389511b7a 0x1bc46b68a689693 0xefc1de85451c37 0x25445a48e1d85aa) (w 0x2ed42e44b49860e 0xefc1dd86490f1a 0x266c5a48dc29c3f 0x36840b289971502))))) (q (q (q (q (w 0x2d2618689669503 0x5960b289971502 0x2a0636d85e90dd9 0x38226d0c5351195) (w 0x62c6064dc38bca 0xef416a86a4981b 0x1312352c6f1077e 0x2b5c6f14e218a62)) (q (w 0x7846fa4e239926 0x1842744df59b82 0xfdc2734e2589ca 0x389208cc11907ef) (w 0x2542713c6dd0966 0x36f44b346a58d4a 0x38ae3c487ca9c53 0x12cc36e81151575))) (q (q (w 0x38b638285a89577 0x19241bc8c1b0b91 0x1cd439c899312ce 0x592717c3bf0776) (w 0x11d43314e319576 0x38d623480169c67 0x139c23484b9002d 0x1b7420c8ab509d6)) (q (w 0x1bb271bc05700be 0x13aa71cc6dd0e82 0x27d43374e3b80be 0x18fc0fa49f58b52) (w 0x1a944cd463f8b76 0x24e2352c7390606 0xc3c4c289511b82 0x1cc43238d8d060e)))) (q (q (q (w 0x2264352896706f2 0x153c404880f106a 0x204470088ca8d4b 0x67470048118316) (w 0x204409580ed1196 0x105c1bc83d1130a 0xfcc03b896712a2 0x137c07e830d060e)) (q (w 0xeec2a785ef0d4a 0x36f47024811877a 0x38064cd899312ce 0x38f639b87410e8a) (w 0x2902408c8111302 0x164271fc6db0bde 0x204471f4e41834e 0x38c44be8165025a))) (q (q (w 0x1c7c17a88749023 0x1b1c37686b10d6a 0xbcc2db4e318a66 0x1ad42d886ec85e7) (w 0x2c32721ca0b1aea 0x1a74722c8470f9a 0x192470f85d11c8f 0xde410283bf0776)) (q (w 0x264c71189389c3f 0x388e2fc85ff0c0a 0x378a724c3d10b69 0x8145a187c91086) (w 0xc1c18789511272 0x2624725c30d12ce 0x153c53448119022 0x393e16a82ea9c9b))))))))) (q (q (q (q (q (q (q (q (w 0xbaa728c0d505d5 0x15bc00b4e538666 0x31e63688c789cab 0x14440a44e578966) (w 0x3b45c945118dfe 0x39662598b938da2 0x139c2868e550289 0x395600983f11cae)) (q (w 0x39521d9c3b30255 0x395625981151726 0x378a72dc34105d5 0xc243e98939107e) (w 0x25444c482d50de2 0x12cc180899b14b6 0xefc1de898d1caa 0x2b1c3714e5d822a))) (q (q (w 0x29a4730c8951cbf 0x3954273899b0a8a 0x259c08a898d07e2 0x1aec55c4e559cba) (w 0x265c72a81649573 0x141c2634e559022 0x39546df4e5d8a1e 0x105a6dfc811132e)) (q (w 0xccc4c84e5587e6 0x35407989511cc7 0x6b408880770256 0x5941bc8dad11d2) (w 0x26044658811132e 0x6cc2c84e659b7e 0xc6c0a481430a1a 0x39944b3873f0e3e)))) (q (q (q (w 0x36fc4c085330da2 0x50e0b280130a22 0x38d2288c6cf1aed 0x1c6c2cb8591089a) (w 0x38d603b812a9aef 0xde46d688e90222 0x1aec6bb873f12ce 0x3b472e84c71aea)) (q (w 0x5944c681b90da2 0x36fc4c081430a76 0x35de35d871e8287 0x399628685690289) (w 0x38ae0ba8e2b05f5 0x399e0098e591cc9 0x39a639f81c10b21 0x25f408a8e6714c9))) (q (q (w 0x36fc4c081650286 0x299608a8ace8287 0x16442c784a10e91 0xe5c43988e9035a) (w 0x2b3e283850d1336 0x232c4f38a7112a5 0x29c60d681b911d2 0x29965328acf12f9)) (q (w 0x2542567c5691919 0x139c70e8e6501d6 0x4c08a83f10256 0x30f44c840eb80ee) (w 0x35407980ed12a2 0x399e43786e29ccb 0xddc5078e6b93f2 0x1b646c482f69cdb))))) (q (q (q (q (w 0x39b44a883050a6a 0x52c11f831f0636 0x4ac08888e9028a 0x1dc075897d1cca) (w 0x4c4cb899b1402 0x36fc4c0814314ca 0x131a075c1651022 0xb546f441458a6a)) (q (w 0x3cc07689511196 0xc7e1df83bd01aa 0x25f4474897f12a1 0x4ac08a81110602) (w 0xc7e03b81c1063e 0x259a408c4950b1d 0x50c4cd80eb063e 0x3ae0b28dbf1302))) (q (q (w 0x3cc0a1c3d10989 0xc7e2598d9082cb 0x28c2500c0171b6d 0x36de4be8a658966) (w 0x21fa6dfcad51ccd 0x23a44b388ab0556 0x62c0d681c1037e 0x284c53448ab9272)) (q (w 0x1b8c4b3899b10de 0x165c2a287470e76 0x34a6f4c8ab0b1e 0x43c06f82e10976) (w 0x12841828de89ccb 0x39b625b84c69bd3 0x345a6e4c0171b91 0x26345004d178c62)))) (q (q (q (w 0x137a500c445091e 0x15ac4be88e9020e 0x15141de83bb17ce 0x37264c68dc89cdf) (w 0x28046e48e6f0b29 0x26242f5868c9cdf 0x210c2d48de30c36 0x20244068475106a)) (q (w 0xefc1dc8e6f1b92 0x20262938a010b2a 0x7043a38de90a62 0x1c3419d8da09403) (w 0x266c43886f113fa 0x22ac404873b0dc6 0x20264c289390a2a 0x232c455c33b0f41))) (q (q (w 0x202429b85391336 0x145449c8a0112ce 0x2eba404c9851bd2 0xc144044a01810e) (w 0xfde08a83f69013 0x375425b807f0789 0xf44208805918de 0x17dc250890f121a)) (q (w 0x122463848099012 0x149c29883d11b92 0x190a5d7c07702ca 0x1042de8c6f84da) (w 0x1afc25b83c503e6 0xf44079853317fa 0x243c36b81650a62 0x37526d0c809175e)))))) (q (q (q (q (q (w 0xedc06f8de9896e 0x2ebe5d78da100fe 0x6b46d0c56b0b1d 0x259c1bc8dad11d2) (w 0xf3400b873f0912 0x14cc6ba88911316 0x12d44be8dcf1336 0x264c4c6890f0966)) (q (w 0x373c4cd4e6f930a 0x26144c98e6f10ea 0x20245d780f30db2 0x2a6e39f8a9a9013) (w 0x37225d7c6cf17e5 0xe825f9c5630ace 0xef43a54e6f86f2 0x266c16a874b877e))) (q (q (w 0xfac2084e718a66 0x39d63e987c49ce7 0x30ea73bc4891b91 0x259c4748e798666) (w 0x6e40e081ad1196 0x39c4244858f12a2 0x2c7c4c74e7b92a2 0x23a44be8b1f820e)) (q (w 0x39ec2a2856b0ace 0x39ee4a883bd0776 0x39f61de83bb163d 0x5fc19983ab12cd) (w 0x444209805d1322 0x165c46583b700ee 0x35407880ed01c2 0x372413e8495079a)))) (q (q (q (w 0x39c407581ad0aca 0x39fe4048e7b12a2 0x254473f8e7d11d1 0x27b273ec5451012) (w 0xefc1de86f11ada 0x39fc72b899a9cff 0x15a42b188e91b92 0xb542a28e7d12fa)) (q (w 0x39f64048e7b12a2 0x111c26186bb0e35 0x2b72221c6d10886 0x110c56ecdc9096a) (w 0xd0407688ca9cff 0x219406a87b705d6 0x144c35486ef098e 0x3a061df83bd096a))) (q (q (w 0x2c4c2c68dd312cd 0x2c4e6e789930936 0x232c6e9c3411321 0x131406a80ed1d07) (w 0x3724589898507ae 0x39c473d8e7d1d02 0x3ac404895105aa 0x259c1998a709627)) (q (w 0x3b4734858f1196 0x39c416a827d092a 0x29c472b897c94e3 0x39f4589899b15ba) (w 0x254473880eb1cf6 0x1fc20948099012 0x1cdc3a08e0094e3 0x2b76298858d1b5e))))) (q (q (q (q (w 0x264a589c1ad0aed 0x1d043a2899b1c52 0x4947034daf8e6e 0x259c70e899b0aee) (w 0x36bc2cb81c1035a 0x2b74298830712a2 0x20244cb84250842 0x2d5e19c8b5695bb)) (q (w 0x20244cb8de31b65 0x2f4c4c24daf95aa 0x24e42f885fb1312 0x20244cb83bb1b5e) (w 0xb546d44daf95aa 0x17441028dfe9c03 0xeec36d89890c92 0xb5420e45d1877e))) (q (q (w 0x1b3436389511336 0x2b546d785d10dda 0x20244cb83bf077a 0x1b1c3648c92883b) (w 0x20244cb86db0dda 0x24e470f8b488ba3 0x324e4048997061e 0x107441985d11312)) (q (w 0x174670f8966883b 0x265c20e8c931b65 0x2c7c474441d9012 0xef41dd8565163f) (w 0x15ac58f4c938a8a 0xef41dd8c931b92 0x38145f9897d0a8a 0xcec0d388ca963f)))) (q (q (q (w 0x266c4398b7311d2 0x17fc71c897d1c62 0x62c366830312ce 0x14cc706899a8d9b) (w 0x265c18689670a2a 0x145436689511012 0x264c58f858d0b2a 0x20244cb8add083a)) (q (w 0x1b361358642883b 0x20244cb8e3d0839 0x21ce2938512883b 0x1bb2465ce231b65) (w 0x265c38088cb1c7a 0x1ad443948cb9012 0x232a439c0eb0d62 0x265c73b88730d96))) (q (q (w 0x39fa439c41d1012 0x3ac2998e770856 0x21cc4cd8737083a 0x36b2404c809132e) (w 0x37242b288e90712 0x20245f9846912fa 0x11142214809883a 0x107424a880890e7)) (q (w 0x20d46e08e04883b 0x26244c28de3107e 0x18142f785f91272 0xc342e889889013) (w 0x24e440486ed0db6 0x19ca2e8c6cb061e 0x186c44b858110be 0x191c6c28731157a))))))) (q (q (q (q (q (q (w 0xe92339cd8d07a2 0x3543f18dfd1c26 0x26146e08df51076 0x1a9426f80fd0ce6) (w 0x23a41568e1f1312 0x25446d6893905aa 0xef41dd8307061e 0xc344b383790a9e)) (q (w 0x19ce2e8841d1302 0x348a352c33505d1 0x12ec52d48098f9a 0x34f471b85dc9197) (w 0x23a62f783ef0dba 0x26140fe8b691bfd 0x1cc43238d8d0bbe 0x2db43e6879b1136))) (q (q (w 0x17bc07e854505f6 0x260452d8cad07de 0x12cc16a86dd083a 0x259c1bc867312fa) (w 0xbea56ec5d10e72 0x1f346fc8b1f81fa 0x2f4c71788470a8a 0x259c1bc84b30776)) (q (w 0x8bc20b4bf38e72 0x1c546e485b907d2 0x395c1e884c30a5a 0x24e45f989850bf6) (w 0x259c56e89891c3e 0x1b2c16a85d10e72 0x2cec339897d0966 0x2d242e88667083a)))) (q (q (q (w 0x1d0c707422f9c0a 0x2d8c7288aa28ba3 0xcd42e887f90a2a 0x1cd44b3899b0de2) (w 0xb543658c350e86 0xefc1de830712a2 0x174611789930bfe 0xefc1de854f1c35)) (q (w 0x25f416a841d1302 0x26222e8ce050ba2 0x17fc3768e4b0db6 0x8bc4c987350d8e) (w 0x8be5a485d11336 0x174634b846b0d1d 0x17dc339c3d10821 0x386256ec3e90916))) (q (q (w 0x106259dc6030bd6 0x6741d14b4987d6 0x324e1c48a1897e7 0x262436f8a5b18e6) (w 0x284c59d899317a6 0x21ec43787cd15aa 0x1324371898507a6 0x8bc4cb83bb1baa)) (q (w 0x104a639c97d0966 0x454273807708d2 0x38426084291a47 0x10a26d6c3e901e2) (w 0x1adc20c80d300ee 0xfa427384eb08d2 0x45408783b69b5f 0x31cc1e98daf076f))))) (q (q (q (q (w 0xfa42598dad0992 0x14f46e484f112fa 0x3ac48786d10a5a 0x8bc4cb841d1302) (w 0x259c61e83a698e7 0xc24182818b052e 0x21c297812b046a 0x36bc0fe89391b92)) (q (w 0x2cec60b8de303b2 0x1f8c41a8ad50b5a 0x1b8c43d887110de 0x264c1db8a5b1312) (w 0x37ec4c283d31b9e 0x243c1dd8dd50992 0x266c07583bf0772 0x13c44be84b318e6))) (q (q (w 0x8bc4cb841d1302 0x3b4741895081d7 0x31cc4cd80d501e6 0x265a1dbc22f132e) (w 0x254416a822f0e96 0xedc07586d90e97 0x2c1a075cc731336 0x13c46db43b781e2)) (q (w 0x8bc4cb841d1302 0x1d2e4cd874b01d6 0x265c20e84f11301 0x20d42d4441d845e) (w 0xee630d83bf0772 0x21c411786e3132d 0x1b4455143b98772 0xc8c4c880d512cf)))) (q (q (q (w 0x3ac20e897d0e96 0x1c8a583c22f132e 0x37bc0758b070da2 0x8bc4cb86e310de) (w 0x8be1dc874b05aa 0x1b4c1dcc0f31545 0x3ac4c2822f12a2 0x8be20e897d0e96)) (q (w 0x10744be80eb063d 0x3ae3a5822f0d9e 0x13a2117c1271ba9 0x1afc2da441d8972) (w 0x16ec6ee85b48e97 0x106a4c2c6ad0d7e 0x3846f44b078942 0x31ce298827c9677))) (q (q (w 0x186c33b4dad81e2 0x140c2b94daf8e46 0x14cc36884c29b67 0x370613281f49b6f) (w 0xe8a09fc13f0641 0x1ec2094dc9866a 0x13a41fd8d4e80f7 0x107a6a7c6df09ce)) (q (w 0x336a6e7c44109f2 0xe1c54b4cdb8dbe 0xfc0fa4de38702 0x16dc3ab82631bd3) (w 0x18c4547871b0d72 0x65c44f4def8e6a 0xd4c67e4df5833e 0x125400b4cfd849a)))))) (q (q (q (q (q (w 0xc641264df98912 0x27540088d2a9bff 0x9c3af8dce9a57 0xba438682eb0e16) (w 0x22b645682ea9b9f 0x2ab218fc6d5063d 0xd0457d4e058222 0xcfc3864afb8de2)) (q (w 0x298e2988a629c0f 0x1e440848c8303d1 0x1e463d687a90eb6 0xab458687c318bd) (w 0x7343524e0d9252 0x2d0c48346a58392 0x44c5a388de9c1f 0x2e82709c1cd0396))) (q (q (w 0x153c4898e198dba 0x72c1bc8b290a8a 0x386e3788907039a 0xe94033818b0255) (w 0x27e43a987d9043e 0xab458683790f92 0x7340e5830f11fe 0x20447f4e1d8392)) (q (w 0x387e15882ad1142 0x24a448380d51c39 0xc3470d89310e6a 0x1d0470e89289c37) (w 0xc344838e1b122e 0x1f641d04e1b81aa 0x2c341bc89f91c3b 0x240a711c1cd0396)))) (q (q (q (w 0x388c19a8e29860e 0x23fc3a9821e9c47 0x71c17e807d0f92 0x7240e681cb021a) (w 0x87e02a806701fa 0x1554681c1971a05 0x388c4988737122e 0x87e07e821f11be)) (q (w 0x384c489854f1689 0x1d0449889170de2 0x87c70f89290e6a 0xc3448381cd0396) (w 0x19242f7891e843f 0xf7c1e98929082e 0x1cc449884df0e6a 0xde42a789eb13e2))) (q (q (w 0x1f2c407830d120e 0x72c17e87cd1136 0x1a947144b45839a 0x2d1448b87371262) (w 0x71c17e87c5156e 0x44c08681111226 0xc3448381cd0396 0x351a10fc21f01fa)) (q (w 0x245c4948555032e 0x1a9449887370e6a 0xddc17f87c5156e 0x237c0e5830f11fe) (w 0xc3448380fd043e 0x172a10fce1b1c52 0x1dc0e34b45907a 0x384e5fb891e9a8f))))) (q (q (q (q (w 0x386e19d818f1329 0x387e3a988770dc5 0x33a63718ce90b95 0x2ea711c4b31ba9) (w 0x38be2538e29837e 0xee2718c2ad18bd 0x2c321dcc6d30a66 0x71a71bc1cd0396)) (q (w 0x38f600880170036 0x1c8a725c7cd05f9 0x23fa728c61b0646 0x167c6674e319c62) (w 0x39c63e784b0999f 0x1ce439a8e0d120d 0x172a706c1cd0396 0x1f1c3964c1b9836))) (q (q (w 0x73c0e58bf69cef 0x1bc42a7872a97ef 0x21ec3e68e369cf7 0x39fe371892c9cfb) (w 0x298273ece7d060e 0x5a740c6df0966 0x32fc6444e8388ea 0xc044834cbf8dc6)) (q (w 0x2b545fb4e7d9cfa 0x88a5fbc6e310de 0x7240e580671c3e 0xbbc1a088c09d0b) (w 0x7240e680d501da 0xf2a177ce7d1206 0xc2d685ab0c4e 0x23fa743c1cf0392)))) (q (q (q (w 0x1fa47434e898612 0xd0417680db0eee 0x7240038003039a 0x2adc41a8e7d1206) (w 0x7346ea891b05d2 0xbbc73e89030392 0x73c3e984ab156e 0x18744944003839a)) (q (w 0x17ec300891b1912 0x39f43528902800f 0x1b541e884ca85df 0x180655b82ee8bf7) (w 0x240a001c6f10005 0xc3e28e7d1c1e 0xc3473f46a58396 0xe00188710d4a))) (q (q (w 0x16d2352c4f1122d 0xc8c5624777888e 0x115413686408fd3 0x322629d871e958b) (w 0x2302743c30d120d 0xc8c199871f0a82 0x2c343e28ab705d2 0x7240e681cb0d62)) (q (w 0x24c43688e7d1206 0x1bb418689070006 0x3a2e00189310da2 0xbb25d3c0d5174d) (w 0x72c58687c5156e 0x39f448181c9039a 0xc344838e8b043e 0x3a365b188469d17)))))))) (q (q (q (q (q (q (q (w 0x241a747c6051d15 0x35446f812b0356 0x3f408380670732 0x32e462f82ed05d2) (w 0x1e8c5b18d9f05fa 0x7240e681cb0f9a 0x3a3c47f8e7d1206 0xc8c58889069d23)) (q (w 0x72c35d871d061a 0x23fc70686d1039a 0x186c00189311d1e 0x73c748883b0b56) (w 0x2c4673e89030392 0x1edc4fc8e371d0d 0x2c441ca80d505da 0x3a4441d85ad0792))) (q (q (w 0x240c0e781c9039a 0x17e448d4b119cfa 0x375a588ce8b1622 0x159471e4e0d956e) (w 0x165c2c884430ad6 0x6ac35289230a66 0xc4988e37120e 0x41c46f8b11125a)) (q (w 0x110e0e681cb05fa 0xc498873f0d49 0x4aa352cb11125a 0x1a947074e37810e) (w 0x39f448181cb0886 0x1a965888e7e8887 0x1b442998d7710e9 0x27e443786a490eb)))) (q (q (q (w 0x11a42cb44438886 0x24c458589168d4b 0x7340e587350e82 0x30d2588ce7d1206) (w 0x244c5888d778bfe 0x1d0c6bb4b118886 0x110c4898b11120e 0x2b542f28e129623)) (q (w 0x317c58d879b1236 0xc3448382ad0666 0x2e4c460830f11fe 0x240c0e781cd0396) (w 0x12cc58889291cfa 0x24c258dc4431226 0x38c26bbcb1b05de 0x35dc3de8839000e))) (q (q (w 0x2c4449486010f3a 0x1e7438b1b1262 0x24c41998b931181 0x240c0e482ef05e2) (w 0x110c48984b31cfa 0x1ef43a98c5e8c03 0x87c47f82ad0c02 0x30d4186830f120e)) (q (w 0x24a42218913000e 0x248c71e40079622 0x180603f8416843f 0x43c4654b1187aa) (w 0x2ad425c8e829197 0x4545fc8a5b09ce 0x175c58888cb038e 0x248c36f859f07de))))) (q (q (q (q (w 0x24b2491c4431226 0x247c588c00717ee 0x88c47f49239246 0x7240e58067010e) (w 0x7340e58b989637 0x12e4234821e9733 0x2ad45cc8a5b09ce 0x1f343d18b1b0832)) (q (w 0x87e221891307de 0xf2420b807f1a8d 0x232c10f883b0b5a 0x246c588891f07de) (w 0x244c0e781c91246 0x199210fc9290886 0x248e347869708d6 0x2c6e0038e6b1259))) (q (q (w 0x237c0d58e850255 0x24b458d8d9f0712 0x38341764b1b800e 0x7240e68b1b01aa) (w 0x1c4968e7d1206 0x39644604b1b9d12 0x734174833317ef 0x240c22189130392)) (q (w 0xccc5f94c5f9cfa 0x240c2598b931182 0x351e22189131cfa 0x228446f84a717c9) (w 0xe8c0c58199031e 0x244c73e89030666 0x351c48b8bf70886 0x244c62f8ab70fb6)))) (q (q (q (w 0x87c58d89070886 0x87e58d890706f2 0x244c46fc4b31435 0x2adc17680d50886) (w 0x72473e8903039a 0x2e640e387c5122f 0x1b4410f8115021e 0x24b210fc4431226)) (q (w 0x244a58dc007197e 0x245a62fc44319b6 0x2e640e387c50da2 0x244c62f8115021e) (w 0x2c4449441c78886 0x16520e3c1c7123e 0xf9a48bc1bf094e 0x172c42484630fca))) (q (q (w 0x16b421f862d0b9a 0x246c58d891f0442 0x180c2fb85eb11fe 0x21bc3d1883515aa) (w 0x72c371887b10e2 0x110c0e781c9000a 0x199c10f8007125a 0xe0018931038e)) (q (w 0xbbc1998bf71261 0x7240e687b705d2 0x39f448184431226 0x72c5878309120e) (w 0x161848907039a 0xaac46081b51141 0xecc09589070666 0x72c11087cd1732)))))) (q (q (q (q (q (w 0x1e8c65c806705d2 0x21ec5b182ed01aa 0x1447f80030dc6 0x240c0e68007125a) (w 0x1672001c1c91cfa 0x11546374005877e 0x71e3658aa2800f 0x36420e4c6db0ba5)) (q (w 0x1b3c68b41cb8daa 0x73e3698a9a839b 0x329a10fc18f073d 0x3cc61f42ef8cda) (w 0xefe305862e873f 0x3512221c19d1695 0x1b246f74463832e 0x174e1548b668b3b))) (q (q (w 0x15c62b8842b0ae9 0x15d62ed86b30bbd 0x2f022cec5f50b39 0x166c1b145db8872) (w 0x331435d85b286c7 0x34622d9c71f0e42 0x133455345df8036 0x18b6368854101f2)) (q (w 0x1c84317cac502e1 0x2fc65d8b2a8cdb 0xbb417482710626 0x2d8c59c82fd0442) (w 0x81416a87cd0f46 0x94c17447e58006 0x1e8c5b187e50442 0x8823f2c20505aa)))) (q (q (q (w 0x81465e827f0eda 0x2fc3ad476d98b6 0x16b417e80291976 0x2adc41a89f905da) (w 0x3ac16a879d0f36 0xc10281e10b36 0x2d8c52f87e49143 0xf2a3f2c0eb05aa)) (q (w 0x16b42d58025087e 0x228411187e51076 0x166c10287ad0fd6 0x18340f082d50eda) (w 0x1fe23b6c00318b6 0xf2a257c6fb095e 0x10fc37dc7fd0fce 0x1f9c2578cae8fcf))) (q (q (w 0x16ac21f82550eda 0x3ac3f2883b0b5a 0x88462d860d1a12 0x8142e682230092) (w 0xbb2024c0030b36 0xb0c34b44af83ce 0x1cd451f42c38c72 0xbb46f985ac8fcf)) (q (w 0x1fe659b85ca8fd7 0x24fa450c27504e2 0x3362460c9b118b6 0xd7c39048ff9382) (w 0x6ec2cb435f8c72 0x240e3a384a10a6a 0x3ee26380fb1a5d 0x61c0c481a10291))))) (q (q (q (q (w 0x40416e82fc920f 0x246e2a789aa9227 0x2c2a48fcb35025d 0x1a942c8492985aa) (w 0x9bc13d86748d4b 0x24c641a8866925b 0xb5451fcd2d0741 0x9a46ff4a5f86f2)) (q (w 0x29e40b6816f051e 0x134085428f8306 0x139a53cc2fb05f2 0x27b254dc05500b2) (w 0x188454b4aa39cc2 0xc2d685ab087e 0x1b7c1f78bbc887f 0xe2408382fe954f))) (q (q (w 0x1ee1e9807a958b 0x2c2e37b85570e55 0xc2ab855b152d 0x22343f183a0961f) (w 0x2c6e5ab82a91623 0x26a595c6dd0fcd 0xc099409b8006 0x2cd60018bcc8267)) (q (w 0x233259bc0031791 0xc62748cd8006 0x1d4600187509697 0x1d7a004c0030011) (w 0xc3aa475f8006 0x1d6e001875a8eab 0x1eba3d6c0030f59 0xc3d447af8006)))) (q (q (q (w 0x1d6600187588f53 0x8e23b9c0030ee5 0xc54b42398006 0x2d9e0018cf0952f) (w 0x32c215ac0030569 0xc6f14b998006 0x22b600188ac9783 0x1e425e4c0031b9d)) (q (w 0xf446db40038006 0x39440347918966 0x2fde72c88d4979b 0x289651285f3139d) (w 0x2896512860313bd 0x2d3a61fc3d3082d 0xdf42aa8adb032e 0x71428a8cfc989f))) (q (q (w 0x12040eb812b0b06 0xae431888bb0b6e 0x1b3c4ef841f058e 0x27143248653046a) (w 0x9440f2820d144a 0x1d7c3d48799049e 0x7f413d87550eb6 0x2d0c07e80bf0206)) (q (w 0x27644f1808716da 0x18342bc8173072e 0x1be462b89eb0e62 0x86c06a85550e5e) (w 0x1f644fc802703b2 0x313c1d187e11056 0x93e075819706fa 0xae63ad87990419))))))) (q (q (q (q (q (q (w 0x1f7456386e3049d 0x93e0cb837d0746 0x2b6c1278a4705d1 0x65c67d837d0aaa) (w 0x11bc6d9424f86fa 0x1b8c4a5479989d6 0x291e2f38cce944b 0x17dc4e7864913bd)) (q (w 0x375435f85d50bce 0x28940f086e3138a 0x3541be85550e62 0xba40ec87dd158e) (w 0x93c1d187db156e 0xdf42aa8adb032e 0x1d6c3d6424f989e 0x13cc3fd87fc98bf))) (q (q (w 0x3040ba4c6f88fe 0x1e043ba40c1817e 0x7a209ac0db026a 0x2b6c4a94175844a) (w 0x204c279837d0aaa 0x16a40ba47818dc2 0x195a0bac23704ea 0x20543c781751976)) (q (w 0x1eac21d843709e6 0x55c2c1845f18de 0x1140258177026a 0x1fbc3a88105009a) (w 0x1a643068d310f02 0x30456a80270dc2 0x315c3c389f9032e 0x155439786f90e62)))) (q (q (q (w 0x1e7c41580eb06fa 0x1f6c3ee87e1106a 0xdf40cb83a30fb2 0x65c5a6824f189e) (w 0x12e1be855515b6 0x30632b875510a5 0x4164d081e11279 0x12c09accf71135)) (q (w 0x1a42025c19706fa 0x306a0bac26704b6 0x1dba0bbc59b0c92 0x1d6c3c9424f8ea2) (w 0x1e0c13941e983d2 0x9ce3ad87550f5a 0x6c0088017109d 0xdc45b3476f936a))) (q (q (w 0x172a3c0c3a3074e 0x39dc59c47838d42 0x82432a83870f0f 0x1e4e0f082ec8f1f) (w 0x5c23f7c1c10b2d 0x522135c26d04d6 0x4aa068c0d10a1e 0x1492287c1151536)) (q (w 0x7a23d5c7ab103a 0x7a617482eb004e 0x1cac409c45d0cdd 0x217c4378a130c9e) (w 0xfec2ee481590ee 0x195a40ec6df0422 0x3c4262485384ea 0xbc2094b6787a6))))) (q (q (q (q (w 0x2252627c3d3098a 0x81439682210f3e 0x1a32637c6f10c92 0x329e30986150942) (w 0x184c30c86cf0e39 0x32c62f38e48995f 0x32e630b86130daa 0x336a65ec54f13d5)) (q (w 0x1b4438e4cbf81fa 0x175a667c6130c32 0x185c30a85d900c6 0x1864369871c99b3) (w 0x39ac17d4cf18c26 0x33ee363871c99ef 0x1e3267ec2051671 0x1b542da4d178de2))) (q (q (w 0x346630b861307a2 0x33ea696c64915c5 0x346267dc6130c32 0x387c1134d2f8bee) (w 0x35162fb85b49a63 0x1eea6a3c3d10b79 0x11f45f04d778a2a 0x351a6cfc6750e56)) (q (w 0x373e36a86170c26 0x1a7423f87551a3d 0xba433a820701ae 0x284c42f822105e2) (w 0x21bc43b87a316c6 0x7c3b786e310f6 0x235c4af81f50a66 0xd741ab871b0646)))) (q (q (q (w 0x109c30c8241195e 0x184c3048431085a 0x76436a8947131a 0x15f433a4caf8c92) (w 0x21dc509885f0e56 0x15f6378864910de 0x21dc509885f1b3d 0x27540e186e310de)) (q (w 0x347e4ee86f113b2 0x347c3b7857d0dc5 0x373c3248caf13ba 0x10b4213829713b2) (w 0x91c12082cf0862 0xec44e08d2f13aa 0x109e2fc8d18859f 0xb3a2bec625152d))) (q (q (w 0xbfa167c9c1084e 0x44c47b82050712 0x814112442781fa 0x10641ef8bd2995f) (w 0xe0412c876c9a33 0x2adc16a8cfd05d2 0x16ac3cd8ad513f2 0x166c0f0879d106a)) (q (w 0x1e7410282208f3b 0x251c14b8d1f83c2 0xc044af42cf859e 0x17544e042cf859e) (w 0x217c33a847d1a32 0x1b8c437887715aa 0xc2c4ec86170c92 0xa5c119822d0462)))))) (q (q (q (q (q (w 0x8b616782c513aa 0xba20e1c1c30b2d 0x78416a82271632 0x27746ec88d68463) (w 0x2c660ec85b6859f 0x2774123834919e1 0x16dc6f485b48693 0x185c309824119e3)) (q (w 0x18402e89069a33 0x2d9c1e140138026 0x4ac46b810d0a6a 0xba403380d50682) (w 0x1e8c5b1822714fe 0x27740f086e310f6 0x26d465c8d931382 0xb541f789a709e2))) (q (q (w 0xc24186894713b2 0xc044af83b1075a 0xa5c30989270356 0x2772483c22d1396) (w 0xec41d68d9312fe 0x23dc180895f0c26 0x2762483c9a7120e 0x241c4da84f1061a)) (q (w 0x3f44b44907934e 0x272c1f7890692d3 0x4c47b4907845a 0x272c1f989068027) (w 0x1ad40a24907845a 0xd042f088d70d4e 0x29fc17481fd01aa 0x1e8c5b181e10442)))) (q (q (q (w 0x1b8c65c887b1382 0xb544ee84f1136a 0x257c667894713b2 0xec41d68309061a) (w 0xa5c30b86150602 0x516483822d1396 0x13ac115805f0429 0x1b7c25985e10bae)) (q (w 0x91c30a8145134e 0x241c11689cb0c2e 0x17ac2f982cc828b 0x8ae0a282470482) (w 0x1762116c18f10fd 0x185411582298452 0x39844f549078c2e 0x33644838214999f))) (q (q (w 0x91c30a822b0bb2 0xc8c17b49078c2e 0xc443f180f30742 0x1b8c20d887b1abe) (w 0x90416584a30106 0x1adc3538297048e 0x26d40a2897506f2 0x1b7c4d3822b09e2)) (q (w 0x220a697c9d9120e 0x297c47b85850b16 0x38419a897f098e 0xc144ee83c312be) (w 0x2c1c056873b07a6 0x91c49382c7194e 0x5144ba8297085a 0x162e04384f1136a))))) (q (q (q (q (w 0x35e40708deb13b9 0x257c41a89fd0786 0xc1443883c907a6 0xb4425186e30836) (w 0x9041f9858b13aa 0xe4435a86a7124e 0x5144ba82470496 0x270411584f1136a)) (q (w 0x269c69780871972 0x162e4ec89070dbe 0x306420c84a305a1 0x8ac69780870b16) (w 0x1b7c4d384f1136a 0x91c12089d9120e 0x17c4114422b828a 0x8ac36d86170c2a))) (q (q (w 0x1d04253868c8453 0xb342f481c9136a 0x90411582290596 0x185c30982470c2a) (w 0x41c6814229828a 0x3241e1422b8a9e 0x3741e1403d807a 0xb460da812b01d2)) (q (w 0x1c6a2c5c5350b25 0x164e30986190da2 0x1f345098adb05f1 0x36da2f8c87b10de) (w 0x355c54b48838966 0x1bdc21d825908b6 0x19d4672869d0d32 0x1824324878d17aa)))) (q (q (q (w 0x8a44e58297131a 0xde45098ad513f2 0xb3a483c14512ea 0x18641918333066a) (w 0x137417f42cf8c26 0x95c12c85aa89bb 0x5141bc897484b3 0x5144ba82970742)) (q (w 0xb3c371887b0fc6 0x5144ba830512be 0x32e652b83a0994f 0x329e653830f13b1) (w 0x340e36483071a31 0x347c697c30712bd 0x272c4a38d031382 0x1062681c2970452))) (q (q (w 0xb645a54d9f8106 0x329c6814b4b85ae 0x81465a8b0c9a07 0x21bc56a887b0f9a) (w 0x8a44e58947196b 0x373e0a28ca712ea 0x1b8c6e783df1b3d 0x90416682cb094a)) (q (w 0x340c4ec8ca7048e 0x93c0364ca7828a 0xb343338bdc849f 0x329c0a282470482) (w 0x139a5eecca70c0a 0x17c43714d038226 0x151410285f09b9f 0x1a2c1638595128e)))))))))) (q (q (w 0x26d44ea88b70d12 0x2c9c483818b0326 0x1f8c42f8e6f074a 0xa5c43d886f10ee) (w 0xde411489cb194e 0x2764371814512ea 0x1b8c4ec490797ba 0x337c2f84de397ba)) (w 0x8146f18cb51bd3 0x23dc11989470226 0x272c6538379120e 0x8a60a289750452)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,3456759802112935745219127364654724322785640452),(2,222108194734179),(3,138554573168781),(4,1805979735667294212),(8,1053962173398220933),(9,581898921890794078051083804702),(11,1053962173398220935),(13,1053962173398220947),(14,702641815212294172),(22,515044718053547161499015979150),(26,66800826099900788803485832),(30,7342691439533838475398),(36,7261835529744121292993717613133828),(37,436884902009806879),(61,114362498031749),(77,389300641935207681905832873525591345864708),(80,38884340957047103400135936313234882695),(96,2271904729128194831414527776571396),(98,129660319644891343849947155),(104,116010960257179),(113,968373436358566035),(117,67),(125,73752592509750147162587270),(130,8412679160296561352741),(140,999917328669073543),(141,117658348609669),(151,14020088513050473963580),(153,2150128559605231334346751075393563),(154,1724914395572043808),(159,75564874335441879278280851),(161,15369732244),(162,15772164273),(177,703187724824897537175839735820),(178,15369732277),(180,1035950524204638342),(186,8892402627796626940069),(187,4169428086951623770150),(188,129660762420795607546511374),(225,9445746396615688069265),(227,136903963369620),(228,9187550532977523703905),(229,15369732306),(230,9445872508951535780027),(231,9335178524913699397813),(244,51177306242105847302383458256748167174),(250,810742502202318980),(251,1026919682631073957),(252,1026915284316102788),(253,1026919682362613892),(262,10847144907794660253702),(266,95668787273862),(267,126455515512999),(268,126455112851590),(271,3210026231941520678941),(276,15772344497),(277,436896996973215775),(278,544971292261212189),(279,15369650313),(280,3726512548007251353608),(284,1806001728584532012),(295,2435051291319650533380),(300,1603336999258267693),(309,8744747577974843482260),(313,1753254225954763819422961832527388271059811970501207703556),(316,170427658133519),(318,14765629588),(320,128452426897000134244352014),(327,38884422116383384638206448489983033492),(346,277330607695589446404865884176),(348,252559716987521837668862312452),(352,8892384591956164354210),(353,77380587593332631719485585),(359,129196978839605),(360,60150036978055297937506438),(370,102266662445202),(375,37480722203630075017445425),(377,73753182904656193364926645),(395,130870721258093759498174490),(398,67102467322050530428240014),(399,15369732311),(418,117268165960611931365933084),(420,1153050710176604284),(421,8633945525139679756445),(424,9335106447525834768546),(425,9335106447525364908189),(426,1135012671898681500),(431,9445872508950931742893),(433,13134545706772720951337),(435,9298023808193998979227),(436,4612194984565821653040),(438,3210012724991264808980),(457,12886466718),(458,136903292125332),(463,990891434696556676),(473,1157531217173840008),(475,134155788238981),(476,139103322169525),(479,307042076661112988414421516332),(480,887298196832829572),(481,896305396087570564),(482,950348591616016516),(483,124804368744580),(485,178125984538628),(497,1612345298024783879),(499,1468220762757849094),(507,122060220784775),(510,1035945575865442438),(526,1108007568822427798),(527,15053020595190753755202),(529,923326993851793540),(531,11438039789819988336681),(532,932334193106534532),(535,986377388634980484),(537,119860593524899),(543,484580867991042345405566264820243863289892),(545,4612235510912603635741),(557,1612345298024800335),(561,495449289687171103),(599,11363649242107861958661),(600,1801489334743490578),(610,14765555860),(614,138005085651092),(622,11437409215498043244582),(627,122060220711062),(630,123709488226454),(631,609136625549340423124380074134),(640,126035018123768025208995866),(647,999917325514866823),(648,9445872513900143747292),(696,123160269340830),(698,1071984270166769830),(702,20771479616327491572077834781940203566),(709,9445746397715199426717),(713,140754468823260),(718,76473745654667421699965096),(720,15436906723),(729,633901773675247879287477805204),(732,1062977070777794724),(735,421967749281312230811522458248172875595780),(744,9445818463007429746864),(745,4612194975767178092576),(746,127558718603428),(749,14021128846212858519629),(751,8634058124478226407589),(760,207264250576934),(765,125908847050900),(768,127556637982853),(789,13429734148748914294828),(790,140754468380829),(791,594282856124500891624589729940),(799,40546261376989397139897642915099639940),(800,1080994217999302828),(801,1135039063399170220),(802,1135037413527748780),(811,13503521126143398363182),(816,131957436235982),(817,131957436039342),(818,131407076245678),(822,5192923328738667914020240177209492),(825,127558718456006),(850,1153045214430617760),(870,1135039063399170237),(893,32039854985043497856811012),(897,1022576255403432186992226877477),(903,1711436585126035516),(904,309521885785527021147976441885),(912,1153060608667254972),(914,13209264929290070573078),(933,9003074085041039106244),(936,1751936540138848260),(937,3481897),(938,1787965337157812228),(939,9187541525778134745284),(940,1751958533056086060),(941,1823994134176776196),(942,3318039),(943,1842008532686258180),(944,7748447747163028619411),(945,15385147558008749203476),(946,169882935853116),(947,3022969),(948,3514653),(949,1445717610041311280),(950,108202661339683947062591529),(951,1008926177124515936),(952,3318025),(953,1769972931565568044),(955,73753035317191154398240964),(956,3252503),(958,106114952101928),(959,3350807),(960,122113314174702019414401056),(961,1612349146650796070),(962,4295393320),(963,549499631839911974),(964,3514655),(965,3547423),(966,1720442135448969278),(967,67077121941551),(968,139103590686935),(969,11363649242107862130708),(971,3252519),(972,609134207402548785087855706262),(974,1337625720956297257),(975,3449129),(976,68727597662268),(977,3547433),(978,124826092160020613624643610),(979,126035017979635242799349786),(980,1783483730447679532),(981,262472305979671133941301526556),(982,1819512527466643500),(983,1842030525603495980),(984,14499618272979467206722),(985,20804231206),(988,1099008615300833476),(989,208915598639164),(992,14056905428455328612372),(993,2548009),(995,3137847),(998,3547447),(999,14794766178158820032578),(1000,14942340130748496445506),(1001,1878068121400131634),(1002,208915598762076),(1009,3547457),(1010,8783169755489636316294748169338889),(1011,1139547611433148648),(1012,1153060607592603709),(1013,30528992813381748808515604),(1015,1153045214430625985),(1017,3252551),(1018,3318087),(1020,13209264933140576059430),(1021,3252569),(1022,14610298737421724516418),(1023,3318105),(1024,129202415255684),(1025,80273342496875),(1027,756685010740740136),(1028,170981440864318),(1029,3449175),(1031,3514711),(1032,1013431976714674336),(1033,13577312605488510918735),(1034,1697924137312157775),(1035,1026900988382969956),(1036,864771401797632064),(1037,1134987379439861884),(1038,8560329705974398263431),(1040,12950091770787864870978),(1041,1080944183911415920),(1044,13614134027244725207072),(1045,3514721),(1046,963850593599782998),(1048,1035908187637710950),(1050,3416421),(1051,3449189),(1052,3481957),(1054,2941225),(1056,3449191),(1057,3481959),(1062,1013431976714305617),(1063,1008886589873487968),(1065,13503521126143398363185),(1066,810728206269186100),(1070,1697919189174059056),(1071,3481969),(1072,657604719426961424),(1074,1860053722890649650),(1075,107605761626495690282967060),(1076,14020556910503813685308),(1077,544971293066657824),(1078,13134568224770857803817),(1081,140754468610253),(1082,1153060607928795284),(1086,15385039458423552778281),(1087,544971292261220383),(1089,139103322169540),(1090,132506655137927),(1093,15790975927630359339028),(1095,227057540538399),(1096,1139534411655708806),(1104,13209264929288661360678),(1105,1134992872366907445),(1109,563016480049340445),(1110,51177427936563469212387987540404125700),(1120,108207347366681900420472928),(1125,15503909011),(1126,51177427936563469212387987541813526534),(1135,134154848206981),(1140,9187532518028922773672),(1141,711649014467035166),(1151,1026940575633997924),(1153,132506252222621),(1157,4462669916623847844076646281920645),(1158,132506520920200),(1160,1117012568181407864),(1161,170430141087763),(1163,1153054010859307153),(1165,1117010363385913439),(1167,940942028867029695485570416676),(1169,77380144848956866029813934),(1172,563003284097769510),(1174,1657386790648406055),(1176,126041880375618785197236244),(1181,4612194980714644938793),(1193,1396163717603147807),(1203,139102986625172),(1204,238054401359922),(1215,68725315641375),(1217,633901773896676373164203933900),(1218,70126147096801536703266948),(1219,5192923329948036532075826305982661),(1221,9445872508401713160340),(1223,170430141210655),(1224,66524480446484),(1226,544971293200973856),(1228,1116972980930379896),(1230,4464404828953770197021),(1266,1441187618913255455),(1267,1441187618913247261),(1268,1008923977161056320),(1269,210015110283326),(1270,210015110283295),(1271,6383316631413488566420),(1272,210013029818430),(1273,1445724208050700348),(1274,34156213174253781957345348),(1275,108313439240333),(1276,3383607),(1277,210015110307871),(1278,3416445),(1279,14056855885013754445856),(1280,132506252263593),(1281,170432557203478),(1282,1720545488266575894),(1283,188572552904726),(1284,8302039248048467902494),(1285,1153060608667254932),(1286,170428463489046),(1287,1396163717401845791),(1288,864796143829500051),(1289,3383679),(1290,3137917),(1291,4612122919272450531357),(1292,83021986971678),(1293,134154512662661),(1294,14094344325),(1295,3121521),(1296,37783433377478385121067088),(1297,8053588008),(1298,206724830396456),(1299,1157562001754161216),(1300,12147228712),(1301,8633945526239057166495),(1302,1612349146651205702),(1303,3137913),(1304,14765670581),(1305,9150310206077084893214),(1306,3121473),(1307,106113677393950),(1308,936835043887792261),(1309,1153054010859307228),(1310,194072191680574),(1311,2398355985747843350550),(1312,140754200477928),(1313,8053489704),(1314,176479804309566),(1315,1108016365720871127),(1316,15348127970173423058976),(1317,7932847631706153353351),(1318,2548021),(1319,279252316505538580),(1320,1049444273005002792),(1321,76473561187228334476247236),(1322,9003074083391570215081),(1323,2629941),(1324,15827743316089871400992),(1325,127008023134358),(1326,210015110414430),(1327,292766964685078550),(1328,1108009217821393055),(1329,134155519803597),(1330,14765711541),(1331,210014908956737),(1332,210015110283329),(1333,3137857),(1334,4612077867332318527519),(1335,869283249371987996),(1336,114362498449541),(1337,9999646748),(1338,12986944727638753280032),(1339,86865713889310),(1340,93702007797182399720439826),(1341,76473561146694288360972484),(1342,1153054010859290784),(1343,169328347742228),(1344,1153058410181042407),(1345,92368976379944),(1346,8302025743298779676831),(1347,34156213174254881468891184),(1348,136905640345652),(1349,136349442048052),(1350,210014103388211),(1351,9445872508951536042172),(1352,1607847196626649136),(1353,131951395471412),(1354,1657386792192180272),(1355,262470492037476332793191841836),(1356,968383332164452484),(1357,122060220211335),(1358,9445872513898734166197),(1359,9445872513900344999997),(1360,544971293066526751),(1361,68727597678623),(1362,92368977051688),(1363,127008694296791),(1364,37782510954696409239257119),(1365,117653515960360),(1366,716158662482231432),(1367,1720437186975481918),(1368,139102315061396),(1369,756693258620698654),(1370,127557107761288),(1371,3416373),(1372,1153060607593439420),(1373,16711868551),(1374,4058707070319363227680),(1375,810736450055700532),(1376,1860048775423967294),(1377,88521222914078),(1378,170430141087775),(1379,3449209),(1380,3088705),(1381,2629753),(1382,4464621008333893271569),(1383,123709487833223),(1384,1013396237888684168),(1385,1013428126947205270),(1386,3383655),(1387,2941285),(1388,210013029883966),(1389,210013029646387),(1390,132506520838351),(1391,1153045213624926301),(1392,123153356161064),(1393,4612194985665198800944),(1394,544997684231667760),(1395,77379886544987041975279776),(1396,9224371956933029240979),(1397,1860047126156558406),(1398,118207634505758),(1399,292766964483670048),(1400,3121461),(1401,3121529),(1402,37783433305389451108974621),(1403,1441205211435073565),(1404,292766964684947476),(1405,1711436584387518493),(1406,74357940935342691024781490),(1407,13758603412),(1408,87970997764241),(1409,106389051217826614903808017),(1410,208915598770236),(1411,1085495068646211720),(1412,4612100385331260833830),(1413,210014103625815),(1414,170428664791078),(1415,262472003526792244406432153644),(1416,1715907196317302832),(1417,8302039255747332260001),(1418,292766964684996640),(1419,4612100385331395133472),(1420,9003074085041039228965),(1421,37783433377453643022172205),(1422,31132238211055851418157064),(1423,170434436251698),(1424,4612122896731656716317),(1425,13540387581146570522690),(1426,2271904730338006202848682145497134),(1427,1441205211434975263),(1428,549490835746865190),(1429,1139547611097530583),(1430,5111771407403575510474127448834244),(1431,210564866080828),(1432,623994323983129723818510745733),(1433,169328817643556),(1434,2535581006945671939854045827956777),(1435,33551491928950896100589612),(1436,170428463489062),(1437,1876115),(1438,1044949475913769093),(1439,10920927384338698674214),(1440,208915598770268),(1441,170428664815654),(1442,1337629569381580838),(1443,563003283091013663),(1444,1044962121103302792),(1445,2150190453584401461496005454520324),(1446,19647332235247982129479712),(1447,19647332235247982129446932),(1448,9445818464106941382829),(1449,5192920853161189796119410466488524),(1450,11879637126),(1451,14020088513050473668653),(1452,7748821399743472795646815998820412),(1453,5192920853161189796119410466226348),(1454,117658348167263),(1455,14020088513049064480837),(1456,238048428572710),(1457,3547445),(1458,1603349094557589572),(1459,1802373),(1460,89464680070542517336350758),(1461,3800484180132679155720),(1462,227055459901462),(1463,9002857884217016221747),(1464,176480005619772),(1465,563000535318757408),(1466,1396163717603049503),(1467,170427859386390),(1468,134154512662621),(1469,134154512211989),(1470,127552476291141),(1471,1044961022799282309),(1472,9187541525778134745252),(1473,66497856775239681491239059),(1474,1711436584052031539),(1475,7674566190327676371077),(1476,963862685744357416),(1477,63475173286816934754680979),(1478,1387176309222187028),(1479,1135024764445753439),(1480,76473745654672370307825840),(1481,16980263069),(1482,66499000599473590939918484),(1483,138555176222760),(1484,342311506240749574),(1485,563003283292340255),(1486,1396151622169837599),(1487,14020088513050473963612),(1488,135254830145686),(1489,14020088513050473570349),(1490,11806208974137992675345),(1491,14764515349),(1492,134154848600212),(1493,1720442133703827487),(1494,1603340847750209572),(1495,9445872513900143747260),(1496,1720442135448969310),(1497,614087781132905173920030982280),(1498,3137895),(1499,1121523316177813670),(1500,3121509),(1501,9076811512392852299974),(1502,1108009218089869510),(1503,15385147566807594008612),(1504,32039854985043497655459884),(1505,1612350795918393382),(1506,131957435981998),(1507,66497856833789775383339156),(1508,34714098371530974360876913147404806476809793323014),(1509,4612194981816907989030),(1510,6198813155830516449320),(1511,210015110225951),(1512,12617996332615759978518),(1513,1612350795918647366),(1514,1657386792527913008),(1515,1612356293946564678),(1516,1153045214430601376),(1517,1153060607928934560),(1518,16712032433),(1519,9445872513900344090685),(1520,1153045213624926303),(1521,9445818456959444705440),(1522,9445746393866908729503),(1523,9445818456958974943392),(1524,9445746396066401747101),(1525,13154549853),(1526,1860096054423994406),(1527,9445872513900345041084),(1528,66497856896837421320347796),(1529,11806353092076257116189),(1530,77380476926381189179605116),(1531,1139537163991171100),(1532,9076843046387410083975),(1533,7010483411371250794591),(1534,14094467253),(1535,4612194984565083340848),(1536,8781690634858913120422),(1537,14430011573),(1538,1067447680156934276),(1539,1013430327111630998),(1540,73752924623199418436657316),(1541,9150233644884560322601),(1542,1153045214563803169),(1543,1612349146651205670),(1544,1044962121102721159),(1545,1080943079768596521),(1546,66497856797758229383905413),(1547,1612345298226036774),(1548,1085494518890414216),(1549,4058747620860099018790),(1550,1153045214430232671),(1551,9335106449725394895010),(1552,9076870068535266418886),(1553,945860547475350514149565907006),(1554,1098993767732551813),(1555,8855301925678172479529),(1556,1085494518889906311),(1557,1720443782971269151),(1558,9298194926832661831741),(1559,1134993975838171159),(1560,1035914782559625239),(1561,1720443782971244575),(1562,140754200363223),(1563,1080990366486618164),(1564,1396163717603172383),(1565,544971293066518557),(1566,810733703222796349),(1567,127556637491333),(1568,3210026235790146920468),(1569,1441187618443485213),(1570,1391671665264181284),(1571,210022760923198),(1572,1098999269451530309),(1573,1071983720075550886),(1574,1080994217999302821),(1575,120960239321221),(1576,1333157302144147492),(1577,1157561459784024129),(1578,1612350795918647337),(1579,210013231210558),(1580,1130538760830238870),(1581,1612349146651205673),(1582,11806425149670160670752),(1583,262463237744553761983627837444),(1584,7932901679850289528979),(1585,170428463235091),(1586,9445872510600199241915),(1587,62871780364728738858016908),(1588,115461677146725808306569278),(1589,1612345298024710185),(1590,210014103674911),(1591,37783101291022669769416740),(1592,936862535100989575),(1593,15101173908),(1594,1098999269451800733),(1595,139102315258013),(1596,16980263117),(1597,9150589481488032718968),(1598,614092616356500735821922615416),(1599,981897982156210240),(1600,170432557203494),(1601,1396143375027191815),(1602,1720442134173540383),(1603,202317723689040),(1604,77380587633871626576560285),(1605,968383331761438748),(1606,122060220391559),(1607,1013430876867518624),(1608,29319919527915765226536982),(1609,83021986971711),(1610,208924121587772),(1611,1711436585461653564),(1612,1108003719927292039),(1613,968387732626989206),(1614,1711436584052023325),(1615,1711436585461653596),(1616,9150553421901131186296),(1617,210014908588079),(1618,307042983687519092713074475052),(1619,15772483761),(1620,1333156202162733064),(1621,210027525054511),(1622,15503966423),(1623,1333122117772058632),(1624,1099008066954502370),(1625,195720251220004),(1626,1697913689065660457),(1627,1396143375564267558),(1628,1391648023146627120),(1629,1612345298024325127),(1630,1720443783642538046),(1631,15503908887),(1632,1603340847884836932),(1633,10920657160112907026437),(1634,77380587498732848476881044),(1635,25636462686),(1636,210014103691358),(1637,210013029646395),(1638,210013029670971),(1639,68727597678654),(1640,14020088513049668231213),(1641,1441220604597854240),(1642,114861087508179586625601596),(1643,108312969494662),(1644,1108014716520554631),(1645,15503909014),(1646,122060220710935),(1647,118207567093831),(1648,1603372184301772868),(1649,118203875909655),(1650,210014103388219),(1651,76171329655755785660235924),(1652,544996034964373542),(1653,70730204196258027511496836),(1654,2271899778577775274351287710793772),(1655,15053047628335000698926),(1656,604186074354943536044875022504),(1657,981902380337037398),(1658,114362968227976),(1659,66524614639638),(1660,4501428928088392564768),(1661,1153060609539793084),(1662,1396172513494868009),(1663,4058747622509366460457),(1664,74961333834901890245099640),(1665,122060220711071),(1666,3800484181232660586504),(1667,77378373754336014173986961),(1668,1612345298226110505),(1669,210022760923230),(1670,1873554076412198953),(1671,1044962121573073032),(1672,122060219670551),(1673,1085494518219407496),(1674,1117025213370474616),(1675,1720443784716410942),(1676,9003069581441411481768),(1677,2941239),(1678,14942340134597927993410),(1679,463926290513526825),(1680,9076883579334148350118),(1681,968387732627292295),(1682,8228216242957416915008),(1683,13577366650332836921392),(1684,9076838533990616055943),(1685,1080983771162443888),(1686,4612194981816908103728),(1687,16712032308),(1688,544961945942654984),(1689,14429888645),(1690,127008492937366),(1691,1108003719927685279),(1692,1044949476047986823),(1693,1044948926292172936),(1694,74357498236005667501834374),(1695,72544109475056877080543368),(1696,1044957722989609096),(1697,127557309087877),(1698,9003096605238199337156),(1699,1099008066820260004),(1700,1098993770954137747),(1701,936857587298787463),(1702,70622499260159227230391533803200593961),(1703,8523395679379461947524),(1704,131957436063918),(1705,108210667235642776568061984),(1706,1468220762757849127),(1707,1396172513696170031),(1708,1396172512689307655),(1709,7674638256168252850309),(1710,14020088513050138124341),(1711,108313439436965),(1712,88859811269304740122779671),(1713,1153045214564835488),(1714,1153045213557817503),(1715,4612194984565821636688),(1716,4612194981816908349520),(1717,549707643026093256057979797638),(1718,1724945734069534770),(1719,14130768977492731273276),(1720,756692158707171368),(1721,76473782561672966145056988),(1722,139103322013844),(1723,208922041360444),(1724,940942028867029691635065167925),(1725,1040449725517054102),(1726,13577312604388260708369),(1727,950348591616041092),(1728,14093821435703349223455),(1729,9003074085041173471396),(1730,1121526065091354820),(1731,135254360244374),(1732,990886487297138836),(1733,815243901531111464),(1734,1121527164602982497),(1735,134155184300228),(1736,134155788320978),(1737,1153060608667295932),(1738,9445818463007429894320),(1739,197370525368382),(1740,57128128270896396512624776),(1741,1603340847884836900),(1742,1153054010859307168),(1743,127557309087889),(1744,8302025739450421870751),(1745,3088695),(1746,136903963328660),(1747,134155184259205),(1748,170428664791062),(1749,4612194980714980483113),(1750,15101173893),(1751,7464553207370559846349260808912944),(1752,136903963328645),(1753,1008928926910234782),(1754,9150449850655177883796),(1755,139103322128580),(1756,9076870068535266394319),(1757,1153045214564941973),(1758,563012080325107765),(1759,2941049),(1760,810740302977540228),(1761,1153058410180960485),(1762,14765236357),(1763,8191345278856656502932),(1764,11806479192865823432736),(1765,1441205211435016221),(1766,544994935318528068),(1767,66526762221606),(1768,1013431976714305681),(1769,563016477431799828),(1770,15369650324),(1771,3407993),(1772,1139548160517439645),(1773,2924665),(1774,1067452079008948356),(1775,9445872506202152771741),(1776,2398355985747843219478),(1778,77380587633871626241056925),(1779,11806208975237504303121),(1780,13909813387965023895590),(1781,139103322128532),(1782,1139544861244539013),(1784,16979828869),(1785,2924853),(1786,711647912471830561),(1787,1108003719927685270),(1788,1053966022494265479),(1789,134154513129620),(1790,87421241950353),(1792,170428664815638),(1793,1139547610023608468),(1794,716158662347915399),(1795,14020088513049064284205),(1796,1153058410180968679),(1797,140754200461543),(1798,2531449),(1800,1121523315238346888),(1802,237502900961340),(1803,136903291732101),(1804,136904097587350),(1805,4612230989720588640285),(1806,1855518784765788208),(1807,2433145),(1808,123708817047700),(1809,15369691284),(1810,1108007568553951367),(1811,136904097587335),(1812,8301971678658546483336),(1813,28412044382406501225152534),(1814,107599010185718710017753149),(1815,8892344050210917433480),(1817,131957436178606),(1818,87970997764231),(1819,92919471194260),(1820,9187577559523157352663),(1821,9076766473646993891463),(1823,17181909223),(1824,9445746397716004724893),(1825,5192923331459341344516256164372628),(1826,197366699671590),(1827,197370592108582),(1829,238047623168022),(1830,1720443783642538049),(1831,169328817643540),(1832,9335178535359059173437),(1833,11363487112521276694548),(1834,1044962120297414791),(1835,16980304077),(1836,16980304029),(1837,11363757328498918924308),(1838,134155116699796),(1839,3448953),(1840,3137657),(1841,544971292596740116),(1842,118209647952019),(1843,3375225),(1844,1139534415682830529),(1845,2547833),(1846,134155183751315),(1847,175926223011888),(1848,262470492332655769768214151186),(1849,1044962121103302852),(1850,1400686560898859058),(1851,170982246301758),(1852,544971292596756509),(1853,1720443784515035223),(1856,127008694263967),(1862,2941237)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2693693,get4 s2693693 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2693693 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1864191833517e9 0x3b409549078c26 0x13763e684dc97eb 0xde443d8cb50be2) (w 0x22ac4ee4de3840a 0x145429a853311ae 0x13c44da81bf0b2e 0xb2c16686890d16)) (q (w 0x276465382470482 0x269c0a2897517ba 0x51665382330452 0x2a5a114c0631c75) (w 0x184c5c042338c9a 0x20f460742cb8c2e 0x1b2468c468b967e 0x176466c8214907b))) (q (q (w 0x7244da48ab8db6 0xd9467e853b1396 0xc3c183894712be 0x185c12586150482) (w 0x27e41568e1c86cb 0xc8c1878365128e 0xc344ba837912ea 0x27743638cfb0e36)) (q (w 0x51434789d50c32 0x1db21b2c6130c2a 0x2b5e0f08d9b15ae 0x185c12386151155) (w 0xcfc1968ad69157 0x270456bc61d1276 0x251c45589cb107a 0xc0e181830b12be)))) (q (q (q (w 0x31bc4e081d90595 0xab44e582051796 0xde418789471156 0x27541b2830312ea) (w 0x184c30a81450d1e 0x1d0c18189d4828b 0xb2e0a2873913ba 0x257c1568d1f1381)) (q (w 0xc3c18389471a32 0x275436382cb12ea 0x26d40e489cb0e6a 0x185c30a81450e6e) (w 0xc2e10289288607 0xc3c183894712be 0x185c30a81c91396 0xc0c4ee82cb12ea))) (q (q (w 0xbec05f81e886cb 0x82c16a8cfd05d6 0xcd45a18b57025e 0x226c5b187cd0de2) (w 0xde468b889313fa 0x1b6c4e58d2f0e73 0xd944da874113aa 0xb2c4ba830313ba)) (q (w 0x2d0a41ec98d028a 0x185c30a85d903fa 0x272c1bc8d169157 0x284c44687cd1156) (w 0xcd4378812f1102 0x25d441e830712be 0x26d43a089d50596 0x51418189dd06ca))))) (q (q (q (q (w 0x1b241878d18828b 0x51618381451382 0x222456a88371a99 0xb2e2cd8881110e) (w 0x4bc33883990f19 0x210c4fe8859112e 0x192430e883f15aa 0x20445b43038de2)) (q (w 0xe66076854286cb 0x20f6310861f152d 0xba2455ca4d05d1 0x17944e08b8183c2) (w 0x27e455b8cfd1396 0x2c725eec7d90fb6 0x2c440974b1d86f2 0x345c53583a098df))) (q (q (w 0x33f40f088aa994f 0x17a42fa89cb1382 0x241c1bc830f128e 0x25d40a286eb0dd2) (w 0xc1c4af82d5061a 0xab45ee83a09157 0x241c16a88ab13aa 0x25d44a3895f06f2)) (q (w 0x1bac186830f060e 0x16f20a2c1450dd2 0xec0fa46e983b2 0x241e16b82e89157) (w 0x305a424c7591091 0x33925eec20707ca 0x193c33a4cd986e6 0x80c3aa445d88ba)))) (q (q (q (w 0xab41d04cfb8f52 0x1bcc27c87089a33 0x257c36c86c49a5f 0x164e29985929a9b) (w 0x1bc45d84def8e7e 0xb4c16a8d4c9bff 0x12cc5d080fd05f6 0x16f26a6c6170c32)) (q (w 0x383e30b86130d9e 0x19da709c7730f29 0x10e43374e1d8872 0x21c44fe86230e12) (w 0x272a718c87710be 0x8326a6cd4d0dbe 0x3542fd4e3b9c26 0xdec1b987ac8bf7))) (q (q (w 0x2f5e5eb878c9c7b 0xd264ee873f0691 0xe8419185330e45 0x251a30cc6130c32) (w 0x18641568e49860a 0x25d44ee86d30fc6 0x21ec37146198692 0xde430c814513b2)) (q (w 0x164a1a4c34912ea 0xd244ea85938e76 0x3874384434993ba 0xe841948b0f0c46) (w 0x21ec3f1898d0c12 0x27f45ab887710be 0x1bc4396865110e2 0x2764371886f1426)))))) (q (q (q (q (q (w 0x14542c84619828a 0x1d2430c866b0e12 0x21c44fe87010cce 0x284c378872d12ea) (w 0x5144ec86e310de 0x20c05646198a8a 0x91c079812b00a6 0x6b4123831d085a)) (q (w 0x80c00f80c080a7 0xbfc40082dd03fe 0x3f4086811105f6 0x1f344c68de300a6) (w 0x1cb4232854510f6 0x23dc0d686190de2 0x21bc5098a69179e 0xde40a289d90dc6))) (q (q (w 0x14e724834912ea 0xf7c1bc8cb51a99 0x25d4534854509ce 0x21bc5098053134e) (w 0x2764371887b0f9a 0x2b67248349028a 0x1ea432b83391635 0x80c3af875510ae)) (q (w 0x1bc44c68609084e 0x9ec17d82dd05b6 0x7c1bc80fd05fe 0x392408a810f1002) (w 0x119443d87cd015a 0x25d41bc872d14d2 0x1b8c4378a130de2 0x269c0a289d90692)))) (q (q (q (w 0x27b447b405380a6 0x14a056c5450ad2 0x38409540538602 0x91e2c989dc8183) (w 0x23dc45b82b110fd 0x27640c581ad037e 0xd94095431d828a 0x264473780d50562)) (q (w 0xde417d80fd0fc6 0x2764371887b0f9a 0xc7416782d5028a 0x14c4af824713aa) (w 0x14c4ba8311136a 0x1312123c145136a 0x5743d5431d8066 0x1cb41d1846509f2))) (q (q (w 0x11041bc8a691322 0x1bc419a870b0f76 0x1f8c4fe8a13048e 0x1b8c43d887110de) (w 0x257c4c6860912ea 0x5144ec89b500a6 0x7840a189c0848f 0x251a1a4c0d50a2a)) (q (w 0xba41a483658612 0x2d8c378870d1322 0x1b8c43889fd10f6 0x27646f789dd05aa) (w 0xd26029895f028a 0x2004213c06f1c09 0x5c409b803913ee 0x14d407684c502de))))) (q (q (q (q (w 0xc8c1a088d70482 0x7044bf88f70692 0x14c4af8def13ba 0xbec1c488f68693) (w 0x4aa216c0fd0226 0x145406a858f080e 0x5144ec870d1322 0x4a203c4e70382)) (q (w 0x272c67e836f0712 0x3a406e8d4f1002 0x139c218824b124e 0x16e2009c2d5085a) (w 0x7844e084090806 0x92e273861303b2 0x88c1028d351395 0x4c09580670496))) (q (q (w 0x1f3416a842d0f46 0x14c4af86e310f6 0x235c1b2814513b2 0x2b421684070682) (w 0x284c16a8349134e 0x21c443787cd13fa 0x277437886e310f6 0x257c12381c11bde)) (q (w 0x5144ec89b500a6 0x14e0cc8acc8027 0x4c0a284f113b1 0x91e34c85ca815b) (w 0x1d52125c6491762 0x87417443498212 0x1f345b183a11672 0x243bd43658fc6)))) (q (q (q (w 0x3b46fe440794f2 0x23dc46b88b70226 0xe8c0cb819d033e 0xde4371887b0fc6) (w 0x4c0a289d912ea 0x1d6a009c0ad134e 0x388c4e044318406 0x21ec5b182e903c2)) (q (w 0xb544c886e301aa 0x5144ec830112be 0x251c05689a70026 0x272a009c0130612) (w 0x18540fe82051896 0x357c5b745938c2e 0x164c60186d905f2 0xde407989470482))) (q (q (w 0x2b44d3887b0f9a 0x1b8c4af80130646 0x257c182814513b2 0xb3e0098975059e) (w 0x1f9411146138602 0x270430ac1e10b36 0xf4470746179baa 0x7841a089c113ba)) (q (w 0x3b453f81f511ae 0x257c12080d501e2 0x2d8c56a8617128e 0x21ec43785930f46) (w 0x182452d89cb0dc6 0x2764309895f0026 0x269c4a384b3028a 0x39ac2164013815a))))))) (q (q (q (q (q (q (w 0x2b44d3801305aa 0x5144ec861312be 0x379a009c2cf0612 0x1740c040ad833e) (w 0x90636785b6828b 0xb3e3e881dd0f59 0x1c2a216c6290e15 0x19bc4e945938dea)) (q (w 0x184e1bc872c8c13 0xbc230bc20516e9 0x1f5a30cc1e10666 0xbc211cc3470472) (w 0x10b21a3c33103ca 0x874607442d8672 0x17ac25084108faf 0x200616d87ac8fcb))) (q (q (w 0x1a5a45bc0771035 0xca42c948d78bee 0x121e157848691ef 0x249e1f08201152d) (w 0x1c84662861b19c1 0x257e0108cc2928f 0x25d60108027044d 0x2636308860f10c9)) (q (w 0x227e0d681bf113d 0x269e3058b4113b5 0x26d60ed833105e1 0x1cc24e0c6f91909) (w 0xe0466549cb8ca2 0xb540ed85be93ab 0x27c03245bf83c2 0x1be4189872e93b3)))) (q (q (q (w 0x16002886493bb 0x1ea2432c1b914f9 0x241a4fbc2a5053a 0x38bc4534907865a) (w 0x121e243866e959b 0x219258dc69d0e11 0x6b445f48658a76 0x2dd6022822296df)) (q (w 0x312e39d873d12d9 0x16f401bc0371b81 0x76c19e82f0990b 0x31608080c49987) (w 0x2582662c2050b9d 0x12665c9570e76 0x16d2002c7270c92 0x40463147278bc6))) (q (q (w 0x353631e81f498c7 0x37060b0815d0745 0x932393c59f0e4d 0x4c050424d8026) (w 0x2b9e0098ae68143 0x2cc2515c0131455 0x4c5ad4b318026 0xd4e009835296b7)) (q (w 0xd2a596c0131659 0x4c5a9434b8026 0x307e0098c1e96a7 0x421a8c01306a1) (w 0x4c00b40118026 0x6e009801a802f 0x33aa160c0130581 0x4c4744ceb8026))))) (q (q (q (q (w 0x37be0098df891d3 0x177a147c013051d 0x43440d40138026 0x27de4fb86748bbf) (w 0x19da6fcc01110a9 0x1d641a24e0f855a 0x1d6600d881a868b 0x12542448def0022)) (q (w 0x6c00b88309c3b 0x2142094e498022 0x21c3018b069cfb 0x37e600b8df89cff) (w 0x6c4034e838036 0x6ac5374e858022 0x3a1e19a871294df 0x1d62744c69d05d1))) (q (q (w 0xe823acc011002e 0x3a2e17481e904a2 0x3a3e19283310f59 0x1c32748c33b1189) (w 0x166c2d64e899d12 0x23404786408b5b 0x2342046c1710e46 0x3652561cac316de)) (q (w 0x2acc4624b6f8c06 0x365630e85ae9567 0x3a4e06e80e9109d 0x29be53781a111cd) (w 0x3a560e081b91191 0x105a74bcdd11149 0x2a40324e998c06 0x5c00e420f841e)))) (q (q (q (w 0xa3a74dc0110036 0x794174428f826e 0x5c7424e9d8662 0x3a7e158899c9d0b) (w 0x61a750c61b0b55 0x4341474ea386de 0x3a96328872c851f 0x3a0a147c019051d)) (q (w 0xe82753c5650ad6 0x19c2754c72d10a6 0x122c3324eab8ca2 0x3abe16083b49d5b) (w 0x102758cbc50bb1 0x22641254eb3800e 0x2036406880f1086 0x4ba407c7371911))) (q (q (w 0x4444cc4899943e 0xa240c34a1f821a 0x127448842898516 0x129c2cb4c898922) (w 0x3ade2b589109d6b 0x2e7a75cc65d0d25 0x4344784ebb96ca 0x11343214ebd902e)) (q (w 0x2c4c2c64ebf8b6e 0x108421284470b2e 0x1762760c9830e36 0x3b163968ec38c8e) (w 0x19c2763cca31d55 0x35b46724ec984a2 0xbea765c6f905b6 0x8242e54a8d951a)))))) (q (q (q (q (q (w 0x188c2be4ecd8c9a 0x3b3e08688548afb 0x6a768c629161d 0x10fa769c52b0a72) (w 0x1840a2443f8d32 0x3b5613d872c828b 0x16e276bc575139d 0x37e276cc633079e)) (q (w 0x3a0a6fcc52b1da6 0x3aaa76dc5290a6e 0x4442ef4edd853e 0x106c23383fc8bbf) (w 0x2d8c7454edf882e 0x1acc2dd4ee18fc6 0x365c6074ee38d4e 0x3b9e3278a969dcb))) (q (q (w 0x39fa424c8490c55 0x2b9e2508a0115ce 0x393273fc48f1221 0x165a774c7bb142a) (w 0x4ec0b64eeb8936 0x67c15883a49ddb 0x1dae3b583a09ddf 0x19da778c0a50175)) (q (w 0xadc1264ef390be 0xac46be42b7857e 0x35f61be8aae857f 0xc4e18982570471) (w 0x3bd608681111031 0x122685cd0b0391 0x77c2df4ef795aa 0x20cc3d18ef68b7f)))) (q (q (q (w 0x166c0f085ab1076 0x7947094ef785aa 0x330c4664e13841a 0x3bee2818e829df3) (w 0x219e17887e910cd 0x15d277ec5f90dd9 0x6cc4714eff8cb2 0x3c0e13181f49e03)) (q (w 0x1a52782c307129d 0x193c21f4f078cb2 0x2704398872f0ca2 0x16d46a685ba887f) (w 0x1dc4cc4d4d8d9e 0x17e02f85dc9e13 0xb041e785d10025 0x1ae42db85b50dfa))) (q (q (w 0x18c43678baf039a 0x174644d824a8027 0x3c2e56a8a130495 0x4a786ceb10bb9) (w 0x26dc4d780138bee 0x3c460e682c09e1f 0x29ea77fc3eb1dfd 0x122c7834a7b879e)) (q (w 0x18e631c824c9e0f 0x5c409d80931221 0x1fc784409382de 0x36e632c8db89e13) (w 0x1a32789ca4d19f9 0x29ac56d4f158cba 0x2bbc78cc3a31e2f 0x67c0364f1b86f2))))) (q (q (q (q (w 0x33c413185b680db 0x1b3c35886b3175e 0x2ebe2fa87350c62 0x3c76678825b0b6d) (w 0x191c78fc1fd0ae9 0x360e2f18d829e43 0x2f405a82870599 0xb363ad8e8e850f)) (q (w 0x7fc5b487c31671 0x19447734f2386ea 0x3c963e88e3c9dcf 0x3c9e38d86b919e1) (w 0x2aba794c37b1199 0xba2795ccfd0f8e 0xc42dd4f2d8b7e 0x111c4c14f2f8066))) (q (q (w 0x3cce0dc85969e63 0x3072798cf310e35 0x2c2c54b4f358372 0x165429b8ea69e6f) (w 0x3ce60d687370b2e 0xba2119c64b0465 0xec2dd4f3b83b6 0x3cf603f83d50256)) (q (w 0xbaa78bcf17169d 0x1f6c5098ab715b6 0xbaa79fc3a10fb2 0x3d0616a83791972) (w 0x29ba523c6df148d 0x17dc76c4a6f829a 0x3bfe2f58efe9db3 0x21926e1c6c91b85)))) (q (q (q (w 0x1b1c40748658e76 0x3bf63648efc901f 0x36e27a1c7411b39 0x1b7c2774db98bd6) (w 0x93e075824e89df 0x3ea062c2dd0189 0x182c2be40fb8db2 0x20f6305883c8afb)) (q (w 0x2282119c60d0465 0xe0476548a18412 0x1260f080489d97 0x3121ddc3bb124d) (w 0x37414740c5895a 0x1b1c39b8e0a851f 0x62c2a28f42924f 0x30760c58c1c9e87))) (q (q (w 0x2d826b2c1ad1ac9 0x2abc60d889b0d42 0x119c2eb4b618c92 0x3d162488e849837) (w 0x1c7c39086ff0c71 0x122c32e86948c73 0x3d261b78cfc9e8f 0x3b027a5c55d1af9)) (q (w 0x3d2a7a6c6fd0a52 0x1227a7ca0f0f8e 0x17327a8cad50ea6 0x1f1441f82ff09ae) (w 0x3d563e38a0e9ea7 0x3ada7a7c3791e9d 0x11b43314eb78aca 0x19410784190aea)))))))) (q (q (q (q (q (q (q (w 0x294a107c3f30422 0x1dc20c446d8bee 0x1254244801094a7 0x3d6609d81829eaf) (w 0x3bfc78382830429 0x3c5c1d14f5b8bd6 0x380426b8bd29e2f 0x226c44a87cd1082)) (q (w 0x172468d8e009ebb 0x3d7455784d309aa 0x3d761bc859b0c92 0x1f0e17e87c30441) (w 0x3c8c5b484311d1d 0x2f0e1028bc28863 0x1e327afc0790255 0x20246ab4f61848e))) (q (q (w 0x2a02404c3790caa 0x35b43964f638e6a 0x35b6308860d0c1e 0x3d9629485650b21) (w 0x33c26d0c4891b41 0x360e2cf8d8304c6 0x2b9a7b3c3f30785 0x31941264ae7835a)) (q (w 0x1c7a632c6d306a2 0x3b3a7b4c6b90d56 0x3f47004ecf8222 0x17ac3f3892e9ed7) (w 0x2adc41a88668fcf 0x79c456486783c2 0x24c21a3c34705e2 0x1cdc5204931956e)))) (q (q (q (w 0x3dbe37e89829edb 0x99c38a803b1b11 0x175437687571a9a 0x35d26c4c6d107a2) (w 0xf442ea8d4d0076 0x163a7b8c59f0bce 0x14f47424f738922 0xf3463f4f758a5a)) (q (w 0x39425b8ab09eef 0x377e2a08dde9ef3 0x2dfc7bdc03b0989 0x3adc2c84f7d87ba) (w 0x1cfc51988fb17b6 0x3a92519c9791372 0x3dc0b84f7f86f6 0x179c2ea4f818116))) (q (q (w 0x11a405d4f838b3e 0x16f27c2c0a5030e 0x3e1e368863b07ae 0x3e26296853d1221) (w 0x2442142c2850499 0x3e2e35d86fd18f2 0x3a6a7c6c6ef1755 0x3e3e2a0852d0a7a)) (q (w 0x7b62cf81ed16fd 0x2dfe19383370f59 0x3e46195833d0f59 0x18dc63c86bb1ae5) (w 0x1c603889d88c6f 0x2e0a7c9c2d705d5 0x3ac45db4b8381ca 0xbc412883a69d63))))) (q (q (q (q (w 0x21cc7414f958662 0x10d454b4f978d4a 0x38046b08b429f33 0x3e6e1f985749ac3) (w 0x1ac435c86ef1d89 0x13144c38a0a9d8b 0x1aec0e549879562 0x5c00d83c09f3b)) (q (w 0x3e7e1ee83d70866 0xe0f081db0005 0x12dc25a84330785 0xfac1f983d3079a) (w 0x17bc20c841b098e 0x2fe40e983c49f43 0x100c35f84b70bba 0x3e8426384c50066))) (q (q (w 0xa7d0c6db0bde 0x6a001c0eb05aa 0x14f47414ae995d2 0xcc05a4fa38a5a) (w 0xa7c15c4fa58072 0x39bc5a18109055a 0xa7e3e687e31c02 0x1e5e3d487971ac1)) (q (w 0x3ac3a8877501b5 0xe1c0ff8b3881b7 0x26d47948f3e8ea3 0x26d634e8f7e8eeb) (w 0x358615682b11149 0x26746b08c131291 0x192794c18b037e 0x11e61fc85e108f2)))) (q (q (q (w 0x3cfe07080f1109d 0x747bfc3331c9d 0x3ea604f80b49f4f 0x23627d5c5f3041d) (w 0x3a7c5614f7f9efe 0x6b40c588f9113e 0x262c3528f9e913f 0x4ac01988190e7e)) (q (w 0x12d425b8d750a66 0x3a7e09580771bd6 0x3b4727833311a1 0x36414f4fad81aa) (w 0x4045b183331c9e 0xa7a7d7c7cd1c02 0xb5472782e9004e 0x1f34700810116c6))) (q (q (w 0x3b142d884ca853f 0x1c7c390866d0d76 0x2b0c2a0829f0646 0x7f47d68faf11a2) (w 0xe5c5a183790e9e 0x26dc36880eb0b82 0xa7e3e6898f16c6 0x12336c1091905)) (q (w 0x339417d872f09b6 0x16fc3ad83810df2 0x1616a866d1426 0xccc38f8f8d1585) (w 0xf046db44db8646 0x4400d8433078a 0x14cc53e4c83802e 0x2eb45c04ec58e76)))))) (q (q (q (q (q (w 0x26bc30d8bad83c2 0x31227c6c5110e36 0x219c43e8c4981aa 0x2e9c1784fb18da2) (w 0x1ebc6774ba790fa 0x35c06c875a99df 0x32e45c04fb39f22 0x3ed616a8b809973)) (q (w 0x1f140aa8ab70f25 0x294c7ad41559c56 0x84c2ba4fb787d6 0x3eee56a876c9f73) (w 0xf442fb874b1ba9 0x3c123a5c6d10c62 0x3642574f05861a 0xb6616c8b989f7b))) (q (q (w 0x14b45ccc4b50985 0x3844114fbf8da2 0x1e4c06c80489f83 0x1f2455b87531086) (w 0x393a7e1c2d50f8a 0x360a7e2c32301aa 0x219a6c1c6310bc6 0x31244364fc781aa)) (q (w 0x10cc25a86c49893 0x33f27e4c1d503ae 0x257c3c94fcb9f86 0x366c41d87a316c6) (w 0x81416a81e11dee 0x3f362ff86ec9def 0x1ea415a806b0ea9 0x19b43a882550702)))) (q (q (q (w 0x3bdc59c82231226 0x8143ce8d1f1f86 0x3f3e0f080eb05aa 0xb5477b8bdf1701) (w 0x3f4e5d786ec9fa3 0x379636885411bc9 0x3b127eac6d11ec5 0x1aec7c64fd78382)) (q (w 0x21ec5b186d11f62 0x21b27c6c871106a 0x186c2658fd98792 0x1c7c3908fdb8d76) (w 0x219c06a8f8d0646 0x3e363688871106a 0x1d4453f866d1f65 0x17ac7db4fdd85aa))) (q (q (w 0x199c7e789b10916 0x3ede49f89b3072e 0x1aec3508ea11ae5 0x14cc3688fb11702) (w 0x1c7a750c1e1106a 0x3a841918d931fb6 0x14cc368886701aa 0x1aec2614ea1906a)) (q (w 0x21c45b18ea09f63 0x37cc1784ea190f6 0x18c42fb8f269be7 0x122c3494f2786b6) (w 0x14b429e876f0cba 0xd3460f82c11e4e 0x3c3c31889190da2 0x19762d186671232))))) (q (q (q (q (w 0x132e2de88ab0995 0xd3460f82c11d71 0x199c1ab8f0e9d73 0x22c2787c5a31232) (w 0xa5c15586930926 0x18e660f86389e4f 0x3f3e296853d0edd 0x15dc25a8125098d)) (q (w 0xf042614fdb835a 0x3844398433002e 0x165c7a686bb01e2 0x1b440e08ec11316) (w 0x12d40e54ec18a66 0x7042cb88731a56 0x7043524f4d8a66 0x84c1fc85e09fbf))) (q (q (w 0x14cc7ef42138cbe 0x197e244858c87f3 0x3f862998fdf1d81 0xbca7f1c4950b19) (w 0x1444547859d0d72 0x25c2179c5f50c62 0x1aec6db45119fae 0x3f96155821e8b3b)) (q (w 0x380a7f3c6b11ed9 0x390e29986d11c86 0x364c38f85b10b39 0xf122cec5330da2) (w 0x16747f345b18866 0x167629986d10e3e 0x3f9e247856b0b29 0x18521afc35f18c9)))) (q (q (q (w 0x3f4230ac7a3040a 0x32cc30a4c659e26 0xaf40164fd183c2 0x2dfc3c042bd8476) (w 0xdd414c83a48f03 0x35fa3c0c78106eb 0x2d9c263812b096e 0x44408683c096ff)) (q (w 0x3fa65b38b7f098a 0x1f5c6cd4feb81e6 0x3b42a08fe89fdb 0x3c1e2f58f069fdf) (w 0x378c1d289b1052e 0x3fc643d87e306f2 0x23440c78feb11dd 0x1b447c689570c5a))) (q (q (w 0x26c27f5c18b1232 0x3edc4684ff39bc6 0x255c7c685411f9e 0x26bc49f86e30602) (w 0xf343b74fb789e2 0x28c426284b51fe2 0x24fc7c6895701e6 0x3fc47e74f8d935e)) (q (w 0x25b4371893f1f1a 0x3fca7c6c4f11f6e 0xd409581111eb6 0x22c447780a50106) (w 0x23442458199031e 0x62c7f585411f9e 0x3edc4b686e31f1a 0x3d6e278893f135e))))))) (q (q (q (q (q (q (w 0x3e3605c82690059 0x13c47ad8f0f0cb9 0x3c9c23588d68cbb 0x378c37148d7852e) (w 0x24fc6c189b11e1f 0x3cc3a54d8392da 0x3d6c3688d830e97 0x21aa6c1c4f10cba)) (q (w 0x17dc16148d791ae 0x124c05282bd049a 0x6640c788b111de 0x18c419988d70316) (w 0x255a15ec8d11232 0x14f47e782bd0e96 0x360c0e68a8f0a82 0x13c449f865d12da))) (q (q (w 0x19247f641cd9eb6 0x2b54438883517aa 0xaf643b885f10de 0x20d43688c4910cd) (w 0x124e04184128587 0x1c7a32ec0830835 0x5a3a5c6d11f62 0x81478548d78426)) (q (w 0x16ce36885b2951f 0x1ae435d83d10995 0x1b445ea861b0e36 0x2d9c0fa8f828997) (w 0xbac06885fa9893 0x172c2a286a1030a 0x6bc599821d1e16 0x263c4778a2b0146)))) (q (q (q (w 0x192426582af1162 0x1f341a68c491362 0x26bc43b885f15aa 0x21ec5b1886f1f6a) (w 0xd741ab89570dc6 0xc8c1ad8919183e 0x13c449f81cd136e 0x364103875e81a3)) (q (w 0x76c661822101ae 0x19d421d841f077e 0x1e8c3248bd51616 0x21bc509887b16c6) (w 0x81e371887710be 0x1b442cf85e719e1 0x6bc2468f8c877f 0x22c44c780a711de))) (q (q (w 0x26c41038297055e 0x3f3c38c8459077e 0x3ed44d780d10a7a 0x1b8c43d87cd16c6) (w 0xd5c60f88d112ae 0x2604380835d06b6 0x26dc49f89191366 0x29e19181cd09e2)) (q (w 0x1b8c43d87e31cdd 0x25b4068c93f055a 0x7344db8323014e 0x319c47740a789e2) (w 0x62c0cc818f1162 0xd6e1808956835f 0x1c7c30d86bb0586 0x29c49f86d10e42))))) (q (q (q (q (w 0x13c44d786e310e2 0xbc430f82d8877f 0x2d8c5d68b8110fa 0x2cfc0238871106a) (w 0x1b8c43d87a3044e 0x26047ee804783c2 0x21ec5b187cd1366 0x3cda16cc1e10dc6)) (q (w 0x2e0430f866b05ae 0x3f74152829d175a 0x26cc4c081e105b2 0x20d443d8b630f9a) (w 0x1b8c4378a1310e2 0xfac2f042d788b2 0xd6a16cc6b90d62 0x26bc1df8fcf05ae))) (q (q (w 0x25b40e689b7127e 0x341c47742d789e2 0xabc2ae836f1162 0x132c5d8872d052e) (w 0x1bbc62489b10c92 0x1b44390871f0c7a 0x73427889b7127e 0x18046a643bf814e)) (q (w 0x167c1e885e707d6 0x6f47a483b48997 0x81c14b82af1162 0x3f3c22c84cb1362) (w 0x1f34509885f077e 0x1b8c43d886f10ee 0x26cc4c0870105ce 0x73427889b7127e)))) (q (q (q (w 0x16ca2fdc5a3014e 0xd6c4b645b381e6 0x13c44b682d70bf6 0x217c1df89ae85af) (w 0x21bc43b82c31426 0x255c35d86e310e2 0x377c3168de50c36 0x25b416b88d10a82)) (q (w 0xb0a16bc4f1127e 0x1c8438f861b0d76 0x11c19988d10a82 0xb5c15680a70da2) (w 0x1b8c438893f136e 0x251a023c1cd09e2 0x299c58780f3086e 0x383c368871f0dde))) (q (q (w 0x186c19b83271dba 0x26cc4c0872101a2 0x24fc4db82d7014e 0x21bc5098871106a) (w 0x734371887710be 0x11c4ab862d11a2 0x6ba068c4f1135e 0x383c130826d08fa)) (q (w 0x6be4db861b0c82 0x191c11081fd05b1 0x1bbc17b872d03b2 0x3cc0d7871d0d7a) (w 0xde462a83a51362 0x24fc4db82ad0da2 0x3f3c31688d1135e 0x11c4ab80d10a7a)))))) (q (q (q (q (q (w 0x1e8c56a8a1310be 0x21ec43788770fc6 0xb5c05389af0dc6 0x3f3a023c4f1039a) (w 0x2f544d88c490996 0xb5c156861b0c7a 0xb9c023893f136e 0x13c4371887710be)) (q (w 0x81c4d840d1839a 0x1c847e784590996 0x260438082e701a2 0xb5c15680a71366) (w 0x13c449f81cd136e 0x39ca0d7c0470b46 0x11f44d883d10bce 0x1d9c1568e0f17aa))) (q (q (w 0x3cc6ea42c38c36 0x3f3c161871d0d76 0x1b440d789570b66 0x7344db82d7014e) (w 0x11e02384f1127e 0x18b439080d112ad 0x13c402388d10a82 0x1aec5c94047814e)) (q (w 0x3b40db862f1bb2 0x3762053c35d0a82 0x28b2068c5410c5e 0xe9a0d7c64b07c2) (w 0x3532161c3370542 0xb5e1e8816516ce 0xb66395827f0cad 0x2dfa1aec5e70835)))) (q (q (q (w 0x13121dfc0ed036e 0x1cf44a444cb81da 0x123474245b3926e 0xa6446645fb8932) (w 0x10c199899d1f2a 0x1314411896101aa 0xf440758b6702ca 0x3fba300c9d31676)) (q (w 0x23e449588d90342 0x5744c846418da2 0x3c442a415f82be 0x195e0788fc08c97) (w 0x3fba35cc30511c9 0xc144b0475f8da2 0x239c3af88c890fb 0x17f420d49479212))) (q (q (w 0xd224cec3d1010e 0x183430443498202 0x12345a446098c16 0x2eb635f8a7a945b) (w 0x3bc23afc1a10ebd 0x13642e44c49891a 0x17f42ea44d98d3e 0x8c01285ae8d3f)) (q (w 0xf447b384168047 0x7440f680871676 0x2eb463c45af9f06 0x105c23383fd002e) (w 0x1b44043899d1f7e 0x441e24bad87a2 0x24dc750896e98cf 0x312c7628fd7157e))))) (q (q (q (q (w 0x18544ab4d078dc6 0x26cc4d8893f135e 0x312c68381cc9b07 0x3d1c2bb4ddf89e2) (w 0x2a7415d81b30dfa 0x239c1c485f09ce7 0x25c410281ad0dc6 0x377c1af8e73126e)) (q (w 0x14cc53e8a3b0a8a 0x13c42678c4b039a 0x231462188e2839b 0x254c4784c43926a) (w 0x21ec3e68ea105aa 0x185c47249538e76 0x1f8c621895312b6 0x21940d6887b0f9a))) (q (q (w 0x360c299873b14fa 0x1b8c43d886f15aa 0x3c3c49f461789e2 0x15da4a9c4f11362) (w 0x224425a8a5307da 0x12840798a31035a 0x1cec2998a3b14fa 0x133c0e6861712a6)) (q (w 0x29f40948418839b 0x2b542e683df0942 0x166c10286e310de 0x247449085330e76) (w 0x13c40e689191202 0x11c4a98c4a839b 0xe246e7495389e2 0x24dc4738c43840a)))) (q (q (q (w 0x29f47eb81ad0a22 0x1cec2998a3b0a8a 0x7f478d4d8392a6 0x1a142bb8477052a) (w 0x12d41c983230cf2 0x28c40d688751416 0x15140c584cf01e6 0x14cc39d835f072e)) (q (w 0x185c2998a3b14fa 0x254c39d81cd1b06 0x24047878920839b 0x35ca0e6cd83039a) (w 0x18c44a985331f3a 0x24da0e6c6d1039a 0x1b4431b435f9e02 0x3cc4c546178a66))) (q (q (w 0x25245e989408c6f 0x254e06a87928cf3 0x256a505c0f11309 0x14cc31b898b1f8e) (w 0xf447df4d73937a 0x3f7c5ed8e851d82 0x360e299873f0382 0xccc1a389b505d5)) (q (w 0x3fa446280d51506 0xf9447181ad0ebe 0x2b5450986791e96 0x1b8c43d886f16c6) (w 0x240449c86d11282 0x24dc2998949128a 0x734278893f1b06 0x398c46243e5899e))))))))) (q (q (q (q (q (q (q (q (w 0x50c265893501aa 0x24dc1f283d102ca 0x14cc0e684cf1b06 0x23021f2c4f1127e) (w 0x21bc56a89b70c92 0x26bc0e684f10dc6 0x1a645d8467989e2 0x81c33a855b08b6)) (q (w 0x217c4378a1315aa 0x81e32486e310ee 0x18f4337847d0141 0xc8c391861b0c76) (w 0xabc14e88b11df2 0x1c043248207052e 0x23442d189b31302 0x217c43d8b630086))) (q (q (w 0x1aec03b86e310ee 0x132c427895701aa 0x2d9c0b281431b22 0x3efc59d84f10da2) (w 0x11cc05d463d87a2 0x20c0de848d0826 0x81c14b82af1162 0x1c044b6830112ae)) (q (w 0x314c27889b31302 0x18f42a08fcf11a2 0x1b8433c85a307a2 0x7344db804707ca) (w 0x1cfc7f0463d89e2 0x230626789770cf3 0x26d62678fe112dd 0x253a5d8c4cf1fc1)))) (q (q (q (w 0x21c44338bb10c6e 0x262c06a89b50dc6 0x2b5462a46378a66 0x25bc4dac6e310de) (w 0x18de46086370e7e 0x18da460cdef14a5 0x73431e83e51e1e 0x1cfc1fc8f4c8c6f)) (q (w 0x151454743f992ee 0x217c337847d0b1a 0x1b8c324886f10ee 0x1aec368871b0c36) (w 0x2ec61fc85330396 0xabc02e8e291151 0x37bc1038413052e 0x20644a788c900ee))) (q (q (w 0x25cc5b381650996 0x3ac1fc8bb10e7e 0xf447df85a30e02 0x81e29981cb096e) (w 0xbac3ba839b15b5 0x2d8c50985450c02 0x21ec437858f0fc6 0x10c6f783331e52)) (q (w 0x132c41188d90dc6 0xf444e98a9316ce 0x50c06a81cb096e 0x98c455439b81d6) (w 0x2f5430d85bd0e46 0xb9c371887710be 0xfe615683d10da2 0x18ec7c38f030e45))))) (q (q (q (q (w 0x37bc20983ed002e 0x2d9c0b2885500ee 0x1aec1e88fbf0da2 0x14cc0e584b70d7e) (w 0x50c1cd83f90c03 0x1afc35d83d11f7e 0x18dc10385330396 0x81e0e683e50c7a)) (q (w 0x21c44a1873f1ae5 0x81c4d881cd0dc6 0xfb4724439b89e2 0x12d41e68def14a6) (w 0x24846f58d751122 0x1864079895a87cb 0xf9406a80ed11aa 0x21ec5b1839b12e2))) (q (q (w 0x1b8430389bd0dc6 0x81c4d881cd1286 0x3f7c72441cd89e2 0x1b4439f871b0c76) (w 0x72c35d83d11f7e 0x81c4d88533039a 0x398c46a439b89e2 0x3541e886010996)) (q (w 0xe6c4b885330286 0x13c410389b1039a 0x13c4184896c839b 0x21ec3e6898e840f) (w 0xf9610381cc8737 0x28ec500846f1fb5 0x14cc36884cf1d8a 0x7341fcc4f11896)))) (q (q (q (w 0x120c337461987ca 0x1c454b883d1152 0xbac40c81e50656 0x3b3406a80e105da) (w 0x3bd471b894705aa 0xf7c0fe88e7035a 0x2f4c6078b0b0736 0x2b54509885f035e)) (q (w 0x21ec437887716c6 0x25cc2998b670dc6 0x25bc4bb86490b36 0x86c3c284cf0cf2) (w 0x18641f280eb039a 0x3ef46668c5e80e3 0x13540958ac31d3a 0x8241058c6301fa))) (q (q (w 0x38047d6898f05aa 0x284c4d983791686 0x21ec43787cd16c6 0xc1404389570dc6) (w 0x1c40e684f1135e 0x136c1d141af81d6 0x21ec43787e31426 0x399a1cdc18b0dc6)) (q (w 0x157408383e596da 0xde41cd86b90907 0x1b4439d8ec5035a 0xe6e29981cd09e2) (w 0x4ac0a680d51efd 0x135455780870c82 0x283c700889f01fa 0x21bc3e68b631426)))))) (q (q (q (q (q (w 0xde427886e310f6 0x15740838b6c89b7 0x2f4c2698aae8c33 0x21bc56a8a1310fa) (w 0x256231bc3790dc6 0xe6c26d8637060a 0x1c60d78071039a 0x5a651d81691401)) (q (w 0x28040b483ed1fb5 0x1cec29986d11476 0x125c00841699d8a 0x17f45d641af8916) (w 0x1c40e684cf0737 0x14441cd867880e3 0x26c40e684cf12e2 0x30c21cdc07109e2))) (q (q (w 0x3ebc70088d50ebe 0xe6c03889211312 0x2734371887b0f9a 0x73427889b102d2) (w 0x256a0b4c071099e 0x1c40e68169060a 0xb547ee8b8080e3 0x1b8c43d87cd16c6)) (q (w 0x24fc4d9898103c2 0x29c468835b09e2 0x11c39e84f1135e 0x29e10384f112da) (w 0x1b0c1e48ce105ed 0x1c8c51884c50c36 0x23420b4c0f30da2 0x19b45c0875f1f66)))) (q (q (q (w 0x78416a875114fe 0x24644d9898112ae 0x12945a441cd89e2 0x3fa44588fcf0106) (w 0x2464368818b0332 0x2947e742078bd6 0x6a425280bb1fd2 0xa5c15588b10106)) (q (w 0x23421adc207074a 0x23bc48c839b8ebe 0x23bc0e680f306b6 0x1c436883790c32) (w 0x1f8c437893f1232 0x1b8c43d8b630f9a 0x11c3a784f1135e 0x73605383970dc2))) (q (q (w 0x3eb41d1820711dd 0x1b8414f83790c32 0x2d8c3f1807109e2 0x23ba103c3331426) (w 0x255c30c82070736 0x21bc43d80a71232 0x73418284f10dc6 0x3f745618946814f)) (q (w 0x13c416a8b81131e 0x253c0f0897301d6 0x133c053867912de 0x133c6838679126e) (w 0x21ec5b187cd09e2 0xc420e6c0a70dc6 0x7360e683970dc2 0x3a7c10780e11031))))) (q (q (q (q (w 0x263c47381ad1dea 0x253c5b380870be6 0x1b8c6d180710a66 0x29c26783f90cf2) (w 0x1bf454f4207839a 0x11bc1bc85770746 0x28ec5738a010316 0x1b44267873b1d8a)) (q (w 0x1e5a107c0a70a66 0x35413d89910662 0x4ac6b68ccd0e62 0x227c07e84d109aa) (w 0x1f3416a8e011686 0x18641bc8a1310f6 0x3eaa14fc6e310de 0x3fa407088550222))) (q (q (w 0xa7c48288e5035a 0x21c5b3820f0c32 0x1b8c43d886f0fc6 0x14cc2e084f10da2) (w 0x73410d80a700e2 0x84c63f41cd840e 0x5a41a883cd1122 0x25bc3718871106a)) (q (w 0x3cc6ba80711212 0x73c25a86bf0d6a 0x7342998a310d76 0x36e45894169814e) (w 0x14cc39d8ec51476 0x81e1f988c0839f 0xe7c69e83eb1f91 0x1afc35d86b5040e)))) (q (q (q (w 0x81e5b38a31096a 0x83e3918c4d05ed 0x84e44888d706a1 0x11d4435818b0b1d) (w 0x24047e485e1055a 0xc8c10981d31256 0x81c200840b041e 0x12d40b483cd039e)) (q (w 0x1ad435d86c30d7e 0x133c0798a311aea 0x73429980710da2 0x1aec06840a7814e) (w 0x73418280a681a3 0x5a605f80da814f 0x7360f983dd0b79 0x11e16b8715008d))) (q (q (w 0x1b441e885b51ee2 0x1c42f385af0b3e 0x180402341cf814e 0x167c36883d10b6a) (w 0x29c03885e70b5e 0x25e2023c1cf05ce 0x2e02038c7350e7a 0x2d32053c7931f66)) (q (w 0x22720e7c333033a 0x2e02103c19d033e 0x67419983a714ae 0xa7e56c843e8427) (w 0x83a16bc6190fb1 0x1aec3618dd9089a 0x3e41b08c77098a 0xba2107c6d10a82))))))) (q (q (q (q (q (q (w 0x1e540f38773064a 0x42474e820d0572 0x2d8c59c8c6305f6 0x1b8a106c2d50f9a) (w 0x12cc272435b95e6 0x183c3068ce88737 0x100632c8c2087f3 0xf02205c6ad09c9)) (q (w 0x19940ba443f9a86 0x136e11d8421092e 0x25ec47e88a30095 0xb6c2be870a8a23) (w 0x167c2ec81fd05f2 0x15644ad864712b2 0x1cb4752812f0abe 0x25843788a690f1a))) (q (q (w 0x255a300c3770e82 0x284c4fe860113f6 0x279c3ec87db13f2 0x14845b946018676) (w 0x18de19d860f833a 0x18f6183830d129e 0xbfc10a80fd0511 0x175c2ec81fd00c6)) (q (w 0x151432389590b3e 0x27f4534872d025e 0x1f643ed89f91426 0xab465383a112b6) (w 0x6b44b086f106f2 0x239431e89570e82 0x259449a833b0c02 0x1b9407588c7129e)))) (q (q (q (w 0xc1c375830f061a 0x18060ff8cfa8513 0x1c340ab87a51686 0x27f43ec89f901d6) (w 0x35c17481df03b6 0x1f6c55b82d505d6 0x2ce2332c2ad0742 0x35c33286f50c02)) (q (w 0xbac3ec89f901d6 0xb5417481df03b6 0xab41d087db156e 0x1bc430d8d5c8ccb) (w 0x234c46a859f0b6e 0xba464a81d90cca 0xb5465c86eb0dce 0x33f43ed89fd156e))) (q (q (w 0xab41d087d913f2 0xa4c5fd46659146 0x191c5e287310522 0x3f40fe8bb70bb2) (w 0x167c0d68e011686 0x271c4dd88fd13a2 0x199c37586e50cca 0x33f450982d51972)) (q (w 0xab41d087d913f2 0x2af2332c2891146 0x38642ec85450c8e 0x38045a180fd03fa) (w 0x27444d6859f031e 0x1bac37289c711ba 0xe843ec89f9141e 0x157c5e446799146))))) (q (q (q (q (w 0x3804534810301fe 0x36a35cc2d50de2 0x3ac3aa87fd0a36 0x4c609887a681b7) (w 0x199433c8c950d71 0x284c55b89fd19fa 0x32e43ec87db13f2 0x228c07582ad0742)) (q (w 0x2362332c28905aa 0x278233cc8d10e82 0x180235cc9bb0e82 0x2d3457787a503b6) (w 0x55c6e0815d0fb2 0x55e06c80d705aa 0x1f345b183171e59 0x2c24446814f0406))) (q (q (w 0x35c0ab87bb16e6 0x2a5a0a7c6f105aa 0x119422081530f4a 0x1cb43dd8d5d09f2) (w 0xa84509888d14d2 0x3d043db8b630532 0x1bc40a78b4f05d6 0xb543a089d3029f)) (q (w 0x54c4d9814e82a7 0x3ac33286790d72 0x53e14482d51146 0x2234396866b1ab9) (w 0x3d043db8b631426 0x54e37882d505d6 0x25045a6859f1631 0x3574097815d0c36)))) (q (q (q (w 0xae20abc6f10f76 0x38045a18ea5009a 0x223444087cd1426 0x54c06b80d902ae) (w 0x252437887391286 0x2534462893f0e82 0x1b9c18780eb029e 0xa2416a88a30dd6)) (q (w 0x1594293858e829f 0x131450584c282af 0x19962b58f72862f 0x84a0a7c379029d) (w 0x12c45f4213855a 0x228c18685110c1e 0x271a288c14f0512 0x19c2307c9bb121a))) (q (q (w 0x1bc46ae46798c3a 0xe1c1048ee48dcb 0x175c03182148e2b 0x1acc596471b8bb2) (w 0x72c79847758d4e 0x12d429486fd0942 0x1e56294858d0da2 0x25aa3cbc6a709d1)) (q (w 0x158c3ca47a7808e 0x21f602389148ffb 0x197a44ec3e909c9 0x20d4660465f8ace) (w 0x16dc1328cf0913f 0x230662287929157 0x358a44ec5671139 0x33ac3f248d78ace)))))) (q (q (q (q (q (w 0x446958e490782 0x1782484c0170036 0x243636f84e50d7e 0x220a4a3c1e116d5) (w 0x1a9c20549898782 0x1ff45ed8c828817 0x279e39f81c111ae 0x15ca505c6b118b1)) (q (w 0x295e27384eb0a12 0x7a6312861d03d1 0x16aa51fce3d147d 0x225441a88410fae) (w 0x37fc32483691126 0x258a1b4c61d0b36 0x20c45347d79e0a 0x1bfc1a6813e9527))) (q (q (w 0xd3619f8f3a827f 0x2a7e35886bb18d1 0x88421c8257152d 0xab41a242578cee) (w 0x95c1528a970a46 0xf0c1e284e484af 0x2b9e2a28cce95b3 0x2bce1bc86f118dd)) (q (w 0x397c4438ddb19a9 0x10cc2b781829627 0xdac29683910292 0xf041248243047a) (w 0x206a0a4c1130896 0x5241b0835b1aee 0x65c4ca41498646 0xaac435439186ee)))) (q (q (q (w 0x5240c581a910c2 0x23ac53288190646 0x201c41683230722 0xccc02541499032) (w 0x112e1a0893a8723 0x12a435c5e50b75 0x1bcc2be4b19866a 0xcd41d046f58dea)) (q (w 0x1afc37482f096d7 0x186c0a18d9101aa 0x1b54386870b0a2a 0x75c2ee46e987a2) (w 0x245436f83ef03a6 0x1044114843e9763 0x10fe1f786df1196 0x2a025e2c04712a9))) (q (q (w 0x37743ab4a818e82 0x2fee2fa86c90b76 0x1ea2607c52b0865 0x74c6004c218fe6) (w 0x3d0c48c4c0183ae 0xb544948b2915de 0x24cc19a86f106f2 0x17fc1838b2b10aa)) (q (w 0x3c00c86491046 0x23a44188205002a 0x3c00c830f100e 0x6440c81d7002a) (w 0x33f2618c015001e 0x215441883791cee 0xc3c183880711d2 0x6440c81d70de2))))) (q (q (q (q (w 0x31166188015001e 0x17e45958f611255 0x210c44d8c5b123a 0x81467e87c90f9a) (w 0x215447483791062 0xc3c40381d7060e 0x24cc00c8015001e 0x3c00c8819188a)) (q (w 0xae2618cc31002a 0xae602680bf004e 0x2ccc175821d04de 0x1f345b183a11c02) (w 0x24a4623889b0fc6 0x1bc4487837905aa 0x2cca10ec919066a 0x1db2622c3791e26))) (q (q (w 0x1f2415083251086 0x78467e8d1f188a 0x3c00c830f100e 0x215440c8379002a) (w 0x640078015060e 0x24cc540821c8543 0x17a42ec87e70d96 0x74c0eb892f0db6)) (q (w 0x215440c82a11242 0x3c00a892f060e 0x19ec705421d8032 0x16dc0e986db0bb2) (w 0x75c36481d10bea 0x33f41058e8a8543 0x1f345b18b4318c6 0xb54385888d0fc6)))) (q (q (q (w 0xa8441883790de2 0x186c3188933066a 0x247436485f50b6e 0x243c0eb81d1043a) (w 0x215461889151032 0x3c00a892f060e 0xc3c497421d8032 0x210c44d8f608543)) (q (w 0x81467e87c90f9a 0x19241bc82a1100e 0x5418388551032 0x8744958019001e) (w 0x17bc78642a1925e 0x1b6c12181d703a6 0x30c62f28eb08fcf 0x87415087e71241))) (q (q (w 0x14e4607421d925e 0x1bc4730872c8543 0x303e61e87ba8fcf 0x241453986d905ed) (w 0x75419183350676 0x11043d54c4583a2 0x15864108560988f 0x201c15687670cf1)) (q (w 0x17ac2f988171256 0x5400780190bce 0x1c2c2208ed09043 0x1eec52e837306f6) (w 0x27f450987e70de2 0x1b8c40b887110de 0x20845d88c451f06 0x74400a800f0032)))))))) (q (q (q (q (q (q (w 0x20864908925121e 0x5400780191032 0x1f345098a8c989b 0x139c43d886f01fa) (w 0xde433184750dc6 0x20b45d883ef0bd6 0x191c6268933008e 0x3c00c88190486)) (q (w 0x3002546c921002a 0x189c5914c0187de 0xe84385812f10a6 0x3e0c3f189fd102e) (w 0x156c2ab887b10e2 0x74466786e3188a 0xde44108925121e 0x11c49986f11242))) (q (q (w 0x20860078019002a 0x2452429cf831239 0x20864908c011042 0x313626285150e1d) (w 0x6440c8a8d1041 0x208a410c015001e 0x78409789010c06 0xbc434e86e9102e)) (q (w 0x354079885505d6 0x2a3600a800f0032 0x180c629cde3100d 0x21a440b812f1046) (w 0x21c45b189fd151a 0x7443718c4510f6 0x5402389330de2 0x1b8a434c00f0032)))) (q (q (q (w 0x3c00c801518a6 0x8d414b8e6e951b 0x21ec3f18a8d010e 0x74c0e88c450dc6) (w 0x206443480471266 0x3c00c80151042 0x169c6264869843a 0xf8c3e745a78792)) (q (w 0x13ec06184b10012 0x166c492890f0e06 0x2c4c31387bb15aa 0xb5459981e70b4e) (w 0x27f443d8b63188a 0x354371886f10e2 0x326a1f1cc451322 0xfa41c888e11432))) (q (q (w 0x37ac29689190866 0x7472b84b312ce 0x6400a882d1cb2 0x3544c844b1801e) (w 0x7419984b10e07 0x20841f189331cb2 0x64007882d1032 0x35c77043e3802a)) (q (w 0x243c00e8fa70666 0x5400782d516c6 0x1b9449944b18032 0x13410284b11cb2) (w 0x186c7008b0d06f2 0x21c44fe887b0f9a 0xf442de82d50dc6 0x7441f1891d0daa))))) (q (q (q (q (w 0x2064416882103ae 0xf8e00a800f0032 0x2464299853506d5 0x2ff418282f70292) (w 0x241407986d914ca 0x75411e84b307c6 0x64416824903a2 0x1b8a0a4c015001e)) (q (w 0x37a437141d5996a 0x926102837903aa 0x52610e88690291 0x10ca1b5c5391021) (w 0x17521f1c56d0ade 0x12c60eb81d10bee 0xf7c66286491046 0x1b9600a800f0032))) (q (q (w 0xf8c7cf87b90b79 0x1b94273856d0ade 0x74436a8309100e 0x3c0a484b303ae) (w 0x721f1c0150032 0x6406a80ed1cb6 0x201a372c015001e 0xc2448047b999fa)) (q (w 0x2a3640b8fd110d3 0x5400780191c46 0x1b9637288350292 0x21a2622c38919f9) (w 0xe242aa85f1040a 0xf8c54648698292 0x2b5443488e11432 0x21ec438886f106a)))) (q (q (q (w 0x20b44f389190dc6 0x540078019008e 0x2b5437243e38292 0x21ec438886f16c6) (w 0xf8c49982d50dc6 0xc243e687b88dcb 0x3c00c86e310f6 0x10ca3dcc149002a)) (q (w 0x165429385310912 0x14c45ec48698b22 0x14c43a38a7c951b 0x37fc219882317b3) (w 0x642a285650ad6 0x5240e08015001e 0x38c45858bc0989b 0x1d1c49586491746))) (q (q (w 0x27f45098c4d10d2 0x2384371887110de 0x7044bf86f10f72 0x1b9448a84f11232) (w 0x249448783e31266 0xc340a443e38292 0x24121f1c3e3125e 0xf8e0a483e30602)) (q (w 0x33142e584611991 0x2b545098653040a 0x201c1f186e310de 0x52418689990612) (w 0xf8e00a8019001e 0x3392372c61d1de5 0x186c6b347b98702 0x17bc36d8f0c90d3)))))) (q (q (q (q (q (w 0x75c0e983e31242 0x38cc65648e18486 0xf8c41689211802 0x199c470899909e2) (w 0x90c00a800f0032 0x238633388e08487 0x24be2e58d550b91 0x2efc1e485150995)) (q (w 0xc2440381e110da 0x6400a800f0292 0x2d025d1c8350c3a 0x1ef2600c87113fa) (w 0x313616a87b71ea2 0x1312629c79d0445 0x6cc5f24c598a6a 0x317e1c48f2a97cb))) (q (q (w 0xe6a618c6db1861 0x22643384c698ace 0x226630e86490de2 0x158c637c5270b21) (w 0x332618081489907 0x2d66378837916b1 0x247430d86d51a8d 0x21c44fe812f0e16)) (q (w 0x1bc40eb81d10dc6 0x23844cc80471266 0x333600a8019001e 0x7444908ba310a5) (w 0xd0446186e310e2 0x24cc6648855199a 0x544708999008e 0x19d2429c00f0032)))) (q (q (q (w 0x15145878ca3109a 0x214c3248dff1c62 0x217c46181bb0a6a 0xcfc1a0832d1426) (w 0x1b8c666886f10ee 0x2464492890f0de2 0x24cc66488550486 0x3c4708999008e)) (q (w 0x214e0a480150032 0x230e29885270865 0x3f416a838919ed 0x29844758ba1121f) (w 0x2a8c47549258966 0x2494530854511d7 0x15a447549258966 0x1b7c49248eb8a8a))) (q (q (w 0xf8c4f389211266 0x332442a82431232 0x23844cc8853105a 0x90e00a8019001e) (w 0x522429c5270395 0x128c54242438486 0x249636e84e491c3 0x2622569c11315a5)) (q (w 0x19243f349898486 0x139436f88311747 0xf141e189251332 0x24964c4881b0486) (w 0x1b744f58e611331 0x380460188549947 0x3f4534889b0f9a 0x24942a28ca309d6))))) (q (q (q (q (w 0xf0c1e089891036 0x13aa492c243078a 0x262612183c50786 0x19243f38e591035) (w 0x1b7436f89991062 0x67474d8a191312 0x10bc492876f032e 0x133c12184230852)) (q (w 0xccc42a492586f2 0x262672c8c03003a 0x286616a83351bc1 0x39f2664c6230e11) (w 0xab443088070946 0x2db43ec83a50562 0x249412183c30782 0x13ac07e81130ae6))) (q (q (w 0x10bc21483c50786 0xe8a2b9c5450486 0x218644d87e31312 0x328c418881b155e) (w 0xf042a285730dbe 0xbea2b9c243124a 0x1a743e6898999ba 0x2184371878d10f6)) (q (w 0xf0432487e71036 0x15cc12189250786 0x1e3436e89108f1b 0x15cc56c86df1062) (w 0x90c21784290846 0x133c649457386f2 0x2a3c18488068f1b 0x266441886e310de)))) (q (w 0xf0c27586dd0dbe 0x10a42b98c7f078a 0x1e341218423085e 0xf0c3c684e70a8a) (w 0x36dc40d478d8486 0x175c146866290c3 0x9258bba 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,51509734987502575367690101888523583492),(2,4605525852409051265916048618507919395421044740),(3,138554573168781),(4,1805979735667294212),(8,119860593524869),(9,77380587593330981445533858),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(17,1603340847749865477),(22,515044718053547161499015979150),(26,66800826099900788803485832),(27,98967322140813),(30,7342691439533838475398),(35,16979533911),(36,886454532439467931273647169540),(37,436884902009806879),(41,4464621008333893246993),(47,74357498236005667501695111),(54,79792683055667943508590596),(56,1157564208629350464),(61,114362498031749),(70,344407298648360227072717044857660658319505),(73,41210530509533317509903960959219826808),(77,389300641935207681905832873525591345864708),(80,4422080338314117699579800034803847),(83,51177428023221085351112044226535464966),(86,11806353092076256960529),(96,87970997756040),(98,1932092070642745363),(104,626470203840244957347201654932),(109,2535563671855190644012429787316228),(113,968373436358566035),(117,67),(125,8117513257767505510534),(130,8412679160296561352741),(140,999917328669073543),(141,117658348609669),(151,14020088513050473963580),(152,1032478867289171909012273487901),(153,2150128559605231334346751075393563),(154,1724914395572043808),(159,76471679389624492671361171),(161,15369732244),(162,8191250673024489439367),(164,1573027),(167,9482761497892474323009),(169,37783101119885884734742548),(170,3467903368067434568560936209709600260613185558),(171,1013430326641557663),(175,544986685759561757),(177,703187724824897537175839735820),(178,15369732277),(180,126113435359428612),(186,8892402627796626940069),(187,4169428086951623770150),(188,129660762420795607546511374),(215,132505782591621),(225,9445746396615688069265),(227,136903963369620),(228,9187550532977523703905),(229,15369732306),(230,9003074083391570092165),(231,29318849481636657039179805),(234,544992184458813481),(244,419248647526212502388084480795719975976966),(246,1044962122512277637),(250,810742502202318980),(251,1026919682631073957),(252,1026915284316102788),(253,1026919682362613892),(259,702640713217089569),(262,589386673847065438610858665177498918436904),(263,1139542662422372509),(265,279804977834402324929709416477),(266,95668787273862),(267,126455515512999),(268,126455112851590),(270,12886237304),(271,3210026231941520678941),(276,1108003719927357575),(277,436896996973215775),(278,544971292261212189),(279,15369650313),(280,3726512548007251353608),(281,279808000370424893023302664236),(284,307041168638452088749129302044),(288,9335115478367811158180),(289,1335409),(291,1612356293946564646),(292,7932775558166578995241),(293,14094924823110016024614),(294,102266259734690),(295,81073589989720068),(299,18481602077245201230016832510028347267060496730882332172820518),(300,1603336999258267693),(309,8744747577974843482260),(313,1753254225954763819422961832527388271059811970501207703556),(316,170427658133519),(318,14765629588),(320,128452426897000134244352014),(322,860289795288826018),(323,4868293345967529398097962876371080),(324,1157563659410702388),(327,8191345248616664244371),(335,63477857616355122065209119692523077663),(336,1013431426018992285),(346,277330607695589446404865884176),(347,837766848812695697),(348,252559716987521837670137520149),(350,13909353997715435724841),(351,13577312604388260847633),(352,1085473625552068770),(353,11806208965891655467037),(357,115154353777909426801123369),(358,2150098845719558045365482201071620),(359,17614319690372888063741565640026431525),(360,60150036978055297937506438),(363,176477455261727),(364,945896811228035281817214500927),(370,102266662445202),(375,37480722203630075017445425),(377,633901773859782885566607753384),(385,13245325257006199382081),(389,4612149942519683522601),(393,307041168638461097597651427356),(395,73753035317187854990737576),(398,120956212289669),(399,15369732311),(418,262462633392378466706752110620),(419,51177428023221085793878941840464576518),(420,1787976885251268612),(421,869298643609600157),(422,11363757328498919055401),(424,1139514621721690274),(425,1139514621251829917),(426,1135012671898681500),(429,3121273),(430,1040457421964214408),(431,8301791526421677801502),(433,13134545706772720951337),(434,130868618329269356206637097),(435,9298023808193998979227),(436,4612194981816908365865),(437,1013431975707672733),(438,3210012724991264808980),(442,1441187618040913952),(456,436884901539864605),(457,12886466718),(458,136903292125332),(460,9298167940976811278485),(461,135254830145734),(463,990891434696556676),(473,1157531217173840008),(475,134155788238981),(476,139103322169525),(477,17614360255194815450199064448174727207),(479,9003002006002027700374),(480,887298196832829572),(481,896305396087570564),(482,950348591616016516),(483,124804368744580),(485,178125984538628),(497,1335399),(498,66526762246166),(499,1468220762757849094),(507,122060220784775),(508,66527634972710),(510,1035945575865442438),(512,74357830281905344760897734),(515,6287759922768338561933927166033924),(517,134705074331846),(526,1108007568822427798),(527,15053020595190753755202),(529,923326993851793540),(531,716158662347989127),(532,932334193106534532),(534,14020088513049668362285),(535,986377388634980484),(536,402913099930017104502027388347558985351172),(537,119860593524899),(543,70126220901799928511389858),(545,4612235510912603635741),(549,4612194980714175078429),(557,1612345298024800335),(558,1657386791655301168),(561,495449289687171103),(566,9335151512112632447172),(572,609136323133350497794323972231),(577,66526292484127),(579,61151302975540655438302023850379321385),(585,114362498449553),(599,11363649242107861958661),(600,16175112355),(610,14765555860),(613,14765555869),(614,138005085651092),(620,13208364209366274596947),(621,8892375605099149762725),(622,15975308257630592942118),(627,122060220711062),(630,123709488226454),(631,70126220933327874010955926),(640,126035018123768025208995866),(647,999917325514866823),(648,9482761497892609032257),(688,2150173131189928875084353894891550),(696,123160269340830),(697,7932757550916841644097),(698,1071984270166769830),(702,309519165997544756919495245870),(709,9445746397715199426717),(713,1711436585125773371),(718,9445872513349582594236),(720,15436906723),(723,114853413662641073013882917),(726,1603338098971279396),(727,127558852845737),(728,65894242622850078675615876),(729,9482765956958927716392),(732,1062977070777794724),(735,6287809440369762416709180925820934),(744,15939599230480971186214),(745,4612194975767178092576),(746,127558718603428),(749,14021128846212858519629),(751,1134994527406293116),(760,207264250576934),(765,981899629007347752),(768,262463237744544753136515039236),(772,202326246514768),(775,9298244455434923311200),(777,210014909087809),(778,130879428319478576329433129),(779,139104395993293),(780,227054990139423),(789,13429734148748914294828),(790,140754468380829),(791,594282856124500891624589729940),(795,68725986828317),(796,633901773675301922483341738146),(798,1121465033201975325),(799,40546261376989397139897642915099639940),(800,1139542654636507164),(801,1135039063399170220),(802,1135037413527748780),(805,810729856341950516),(811,131951395651696),(814,127557309071505),(815,1153045214430683343),(816,131957436235982),(817,131957436039342),(818,8302025738897511932049),(822,1396163716596441095),(825,127558718456006),(828,13577366650333441073200),(837,33249260523574189116170278),(847,125909249368228),(850,1153045214430617760),(860,9482761497890326970464),(870,1135039063399170237),(882,15680295474735725805616),(884,114859317089132219013234741),(890,37783470270965980770877486),(893,32039854985043497856811012),(897,81921736933429),(903,1711436585126035516),(904,309521885785527021147976441885),(906,549499634591768623),(909,74357719601440902301991080),(912,1153060608667254972),(914,13209264929290070573078),(915,9003096605238333579460),(924,4612194981814559318069),(933,1153060607593316540),(936,170427859460137),(937,3481897),(938,1787965337157812228),(939,9187541525778134745284),(940,1135026966690889852),(941,1823994134176776196),(942,3318039),(943,139099093852317),(944,7748447747163028619411),(945,15385147558008749203476),(946,169882935853116),(947,3022969),(948,3514653),(949,34156139261156903927382064),(950,108202661339683947062591529),(951,1008926177124515936),(952,3318025),(953,1769972931565568044),(954,76171440408285519812329668),(955,73753035317191154398240964),(956,3252503),(958,106114952101928),(959,3350807),(960,122113314174702018139258909),(961,1612349146650796070),(962,4295393320),(963,549499631839911974),(964,3514655),(965,3547423),(966,7932757550916841644095),(967,67077121941551),(968,139103590686935),(969,11363649242107862130708),(970,1153060607929073883),(971,1103503968926580886),(972,609134207402548785087855706262),(974,1337625720956297257),(975,3449129),(976,68727597662268),(977,3547433),(978,124826092160020613624643610),(979,1139528366354800704),(980,1783483730447679532),(981,262472305979671133941301526556),(982,1819512527466643500),(983,1842030525603495980),(984,14499618272979467206722),(985,20804231206),(988,25636487227),(989,208915598639164),(992,14056905428455328612372),(993,1844890602695607746582),(995,3137847),(998,3547447),(999,14794766178158820032578),(1000,14942340130748496445506),(1001,1878068121400131634),(1002,208915598762076),(1003,98964100087860),(1009,3547457),(1010,1085494518890414276),(1011,68727597809726),(1012,1153060607592603709),(1013,30528992813381748808515604),(1015,1153045214430625985),(1017,3252551),(1018,3318087),(1020,13209264933140576059430),(1021,3252569),(1022,1153060607929049303),(1023,3318105),(1024,1819512526996881452),(1025,80273342496875),(1027,756685010740740136),(1028,463922443028152367),(1029,3449175),(1030,1544796801508032550),(1031,9335178538108174434461),(1032,1013431976714674336),(1033,13577312605488510918735),(1034,1697924137312157775),(1035,1026900988382969956),(1036,864771401797632064),(1037,1134987379439861884),(1038,8560329705974398263431),(1040,105564056002662),(1041,1080944183911415920),(1044,13614134027244725207072),(1045,3514721),(1046,963850593599782998),(1048,1035908187637710950),(1050,3416421),(1051,3449189),(1052,3481957),(1054,279807395833728110513388732462),(1056,3449191),(1057,3481959),(1060,277331515939669825596911108140),(1062,1013431976714305617),(1063,1008886589873487968),(1065,125909182669010),(1066,810728206269186100),(1070,1697919189174059056),(1071,3481969),(1072,68009825868619649396015228),(1074,139104395993245),(1075,1032519373351505834276999733268),(1076,8744319703021068714064),(1077,75264635322576059558822052),(1078,13134568224770857803817),(1081,140754468610253),(1082,1153060607928795284),(1086,139102583545977),(1087,544971292261220383),(1089,139103322169540),(1090,132506655137927),(1093,15790975927630359339028),(1095,227057540538399),(1096,1139534411655708806),(1100,4612194981816908087344),(1102,1108009217821393103),(1103,1878060425154437188),(1104,1612459097813557295),(1105,1134992872366907445),(1109,604186074354943536044874989709),(1110,51177427936563469212387987540404125700),(1115,1134987379641188476),(1120,267425577478387965482737369108),(1121,123709890871459),(1125,15503909011),(1126,51177427936563469212387987541813526534),(1131,1153045214095073440),(1135,134154848206981),(1136,8302025743295558443153),(1140,1121523315976626344),(1141,557140423225622190197937512569),(1147,1711436585125814331),(1151,1026940575633997924),(1153,132506252222621),(1155,1387177408666705956),(1156,557138912068617926374031491174),(1157,4462669916623847844076646281920645),(1158,8781690632659889864870),(1159,83021248503839),(1160,1117012568181407864),(1161,170430141087763),(1163,1153054010859307153),(1165,1117010363385913439),(1167,940942028867029695485570416676),(1169,77380144848956866029813934),(1170,74357793388417197140459718),(1171,139104932913377),(1172,563003284097769510),(1174,1657386790648406055),(1175,108210888628097960200814670),(1176,15385071001762416369684),(1181,4612194980714644938793),(1187,3800484180133484503048),(1193,11363865441278456381481),(1199,1333088032240345093),(1203,139102986625172),(1204,238054401359922),(1210,1333091880732368901),(1215,68725315641375),(1217,633901773896676373164203933900),(1218,70126147096801536703266948),(1219,633901773675297423283572678804),(1220,11437981243027986300978),(1221,9445872508401713160340),(1222,227056332455986),(1223,170430141210655),(1224,66524480446484),(1226,544971293200973856),(1228,1116972980930379896),(1230,15369633961),(1235,208924121587804),(1242,544997684231839785),(1248,210013029621791),(1253,1720437186371239983),(1258,25636356155),(1260,59847953106111429574983815),(1262,210013029638203),(1266,1441187618913255455),(1267,139103322169537),(1268,1008923977161056320),(1269,210015110283326),(1270,210015110283295),(1271,6383316631413488566420),(1272,210013029818430),(1273,1445724208050700348),(1274,34156213174253781957345348),(1275,980559736458885338501034229801),(1276,3383607),(1277,210015110307871),(1278,3416445),(1279,14056855885013754445856),(1280,132506252263593),(1281,170432557203478),(1282,1720545488266575894),(1283,188572552904726),(1284,8302039248048467902494),(1285,138003139313814),(1286,170428463489046),(1287,1396163717401845791),(1288,864796143829500051),(1289,3383679),(1290,3137917),(1291,4612122919272450531357),(1292,4611978786491584479254),(1293,134154512662661),(1294,14094344325),(1295,1116980128896811128),(1296,37783433377478385121067088),(1297,8053588008),(1298,206724830396456),(1299,1157562001754161216),(1300,12147228712),(1301,869299742987010207),(1302,1044962121035686024),(1303,3137913),(1304,14765670581),(1305,76473708666543750399918110),(1306,3121473),(1307,106113677393950),(1308,936835043887792261),(1309,1153054010859307228),(1310,194072191680574),(1311,1000287590675154022842518306838),(1312,140754200477928),(1313,8053489704),(1314,176479804309566),(1315,130857387729111),(1316,15348127970173423058976),(1317,7932847631706153353351),(1318,2548021),(1319,279252316505538580),(1320,1049444273005002792),(1321,127557309087879),(1322,9003074083391570215081),(1323,74357203016031898994720918),(1324,15827743316089871400992),(1325,127008023134358),(1326,210015110414430),(1327,292766964685078550),(1328,1108009217821393055),(1329,134155519803597),(1330,14765711541),(1331,210014908956737),(1332,210015110283329),(1333,3137857),(1334,4612077867332318527519),(1335,88521222651934),(1336,114362498449541),(1337,9999646748),(1338,12986944727638753280032),(1339,86865713889310),(1340,93702007797182399720439826),(1341,9335151507164830122189),(1342,1153054010859290784),(1343,169328347742228),(1344,1121530463808970977),(1345,92368976379944),(1346,8302025743298779676831),(1347,34156213174254881468891184),(1348,136905640345652),(1349,136349442048052),(1350,140752589529248),(1351,1860048775423967273),(1352,1607847196626649136),(1353,98965240840208),(1354,1657386792192180272),(1355,262470492037476332793191841836),(1356,968383332164452484),(1357,122060220211335),(1358,9445872513898734166197),(1359,1720513060794449982),(1360,544971293066526751),(1361,68727597678623),(1362,92368977051688),(1363,127008694296791),(1364,37782510954696409239257119),(1365,117653515960360),(1366,716158662482231432),(1367,1720437186975481918),(1368,139102315061396),(1369,756693250768879644),(1370,127557107761288),(1371,3416373),(1372,1153060607593439420),(1373,16711868551),(1374,4058707070319363227680),(1375,810736450055700532),(1376,1860048775423967294),(1377,88517128732700),(1378,170430141087775),(1379,3449209),(1380,3088705),(1381,2629753),(1382,596755107654527193536763691024),(1383,123709487833223),(1384,1013396237888684168),(1385,123709488152735),(1386,3383655),(1387,4612194981816908029993),(1389,210013029646387),(1390,132506520838351),(1391,1153045213624926301),(1392,123153356161064),(1393,4612194985665198800944),(1394,544997684231667760),(1395,122603936096318),(1396,75566055071188231870718099),(1397,1860047126156558406),(1398,118207634505758),(1399,292766964483670048),(1400,3121461),(1401,4612194980714980540464),(1402,37783433305389451108974621),(1403,1441205211435073565),(1404,292766964684947476),(1405,1711436584387518493),(1406,74357940935342691024781490),(1407,13758603412),(1408,87970997764241),(1409,106389051217826614903808017),(1410,208915598770236),(1411,1085495068646211720),(1412,4612100385331260833830),(1413,210014103625815),(1414,170428664791078),(1415,262472003526792244406432153644),(1416,1715907196317302832),(1417,4612231013362706186300),(1418,292766964684996640),(1419,4612100385331395133472),(1420,563003284097769503),(1421,1711436585126035507),(1422,3800322039550977507336),(1423,170434436251698),(1424,4612122896731656716317),(1425,13540387581146570522690),(1426,2271904730338006202848682145497134),(1427,1441205211434975263),(1428,549490835746865190),(1429,1139547611097530583),(1430,623995533130310267332200071364),(1431,210564866080828),(1432,76171182117838041390874757),(1433,169328817643556),(1434,2535581006945671939854045827956777),(1435,33551491928950896100589612),(1436,170428463489062),(1437,1876115),(1438,1044949475913769093),(1439,10920927384338698674214),(1440,208915598770268),(1441,170428664815654),(1442,1337629569381580838),(1443,563003283091013663),(1444,1044962121103302792),(1445,2150190453584401461496005454520324),(1446,19647332235247982129479712),(1447,19647332235247982129446932),(1448,9445818464106941382829),(1449,633901471333153050184327495884),(1450,11879637126),(1451,14020088513050473668653),(1452,115466436739913713262796860),(1453,633901471333153050184327233708),(1454,117658348167263),(1455,14020088513049064480837),(1456,508963389050437670),(1457,3547445),(1458,1603349094557589572),(1459,1802373),(1460,89464680070542517336350758),(1461,11806479192865823432752),(1462,227055459901462),(1463,9445818463006959730857),(1464,176480005619772),(1465,563000535318757408),(1466,10920657160113913782279),(1467,170427859386390),(1468,134154512662621),(1469,134154512211989),(1470,127552476291141),(1471,9003001988959463194772),(1472,11363649245956354228265),(1473,8117414157133750182035),(1474,1711436584052031539),(1475,7674566190327676371077),(1476,963862685744357416),(1477,63475173286816934754680979),(1478,1387176309222187028),(1479,1135024764445753439),(1480,76473745654672370307825840),(1481,16980263069),(1482,66499000599473590939918484),(1483,138555176222760),(1484,134155184332996),(1485,563003283292340255),(1486,1396151622169837599),(1487,14020088513050473963612),(1488,135254830145686),(1489,563016481458937918),(1490,11806208974137992675345),(1491,1032535088169139764695795048484),(1492,134154848600212),(1493,1720442133703827487),(1494,9335097462869789950121),(1495,76473745681695617137934504),(1496,127558852304982),(1497,614087781132905173920030982280),(1498,3137895),(1499,1121523316177813670),(1500,3121509),(1501,9076811512392852299974),(1502,1108009218089869510),(1503,15385147566807594008612),(1504,32039854985043497655459884),(1505,1612350795918393385),(1506,1139528365549494324),(1507,66497856833789775383339156),(1508,34714098371530974360876913147404806476809793323014),(1509,4612194981816907989030),(1510,6198813155830516449320),(1511,210015110225951),(1512,12617996332615759978518),(1513,1612350795918647366),(1514,1657386792527913008),(1515,115465624150921100168577086),(1516,1085491219013312672),(1517,1153060607928934560),(1518,13208332683068834127879),(1519,9445872513900344090685),(1520,1153045213624926303),(1521,9445818456959444705440),(1522,9445746393866908999839),(1523,9445818456958974943392),(1524,9445746396066401747101),(1525,13154549853),(1526,1860096054423994406),(1527,9445872513900345041084),(1528,66497856896837421320347796),(1529,11806353092076257116189),(1530,87971467542664),(1531,1139537163991171100),(1532,9076843046387410083975),(1533,616566985794377865346520776836),(1534,14094467253),(1535,4612194984565083340848),(1536,207266331328604),(1537,14430011573),(1538,1067447680156934276),(1539,1013430327111630998),(1540,73752924623199418436657316),(1541,9150233644884560322601),(1542,1153045214563803169),(1543,14020336229722482245697),(1544,1044962121102721159),(1545,1080943079768596521),(1546,66497856797758229383905413),(1547,1612345298226036774),(1548,1085494518890414216),(1549,74357719601440902302277839),(1550,1153045214429700129),(1551,1139516821281816738),(1552,1472735356159115308),(1553,945860547475350514149565907006),(1554,1098993767732551813),(1555,8855301925678172479529),(1556,1085494518889906311),(1557,1720443782971269151),(1558,9298194926832661831741),(1559,1134993975838171159),(1560,75264487748623469882228902),(1561,1720443782971244575),(1562,140754200363223),(1563,1080990366486618164),(1564,1396163717603172383),(1565,544971293066518557),(1566,810733703222796349),(1567,127556637491333),(1568,3210026235790146920468),(1569,544992186069229599),(1570,1396172512890789919),(1571,269902968640626434001976442908),(1572,7637744768021773295752),(1573,1157564208629153856),(1574,11400551763843016368132),(1575,120960239321221),(1576,1333157302144147492),(1577,31133566336092913367547912),(1578,1612350795918647337),(1579,210013231210558),(1580,123708212748436),(1581,1612349146651205673),(1582,11806425149670160670752),(1583,4169428083100581437471),(1584,7932901679850289528979),(1585,170430141284371),(1586,5192923331761572231898180083949609),(1587,65894242622850079749456006),(1588,1108009217821368518),(1589,1612345298024710185),(1590,210014103674911),(1591,1153045214564933792),(1592,936862535100989575),(1593,15101173908),(1594,1098999269451800733),(1595,139102315258013),(1596,16980263117),(1597,9150589481488032718968),(1598,614092616356500735821922615416),(1599,981897982156210240),(1600,170432557203494),(1601,1153045214363574432),(1602,604186074244249544311061151885),(1603,202317723689040),(1604,9150598490336890331256),(1605,968383331761438748),(1606,122060220391559),(1607,1013430876867518624),(1608,29319919527915765226536982),(1610,208924121587772),(1611,1711436585461653564),(1612,1108003719927292039),(1613,968387732626989206),(1614,1711436584052023325),(1615,1711436585461653596),(1616,9150553421901131186296),(1618,307042983687519092713074475052),(1619,37783101291024319976538160),(1620,1333156202162733064),(1621,210027525054511),(1622,15503966423),(1623,1333122117772058632),(1624,1099008066954502370),(1625,195720251220004),(1626,1697913689065660457),(1627,1396143375564267558),(1628,250083535267882063511752671273),(1629,1612345298024325127),(1630,1720443783642538046),(1631,15503908887),(1632,1603340847884836932),(1633,11363433064927097757716),(1634,1612349146650951721),(1635,25636462686),(1636,14020088513050473889869),(1637,9482765963555997745204),(1639,68727597678654),(1640,14020088513049668231213),(1641,1441220604597854240),(1642,114861087508179586625601596),(1643,108312969494662),(1644,210014103412795),(1645,15503909014),(1647,118207567093831),(1649,118203875909655),(1650,210014103388219),(1651,76171329655755785660235924),(1653,8043748802220791185540),(1654,2271899778577775274351287710793772),(1655,277332120402588641210264829996),(1657,981902380337037398),(1658,114362968227976),(1660,4501428928088392564768),(1662,1396172513494868009),(1663,4058747622509366460457),(1664,74961333834901890245099640),(1665,122060220711071),(1666,3800484181232660586504),(1668,1612345298226110505),(1669,945861454206631246657212915806),(1670,1873554076412198953),(1671,1044962121573073032),(1672,122060219670551),(1673,1085494518219407496),(1674,1117025213370474616),(1675,1720443784716410942),(1676,11806425149670295044137),(1677,2941239),(1678,14942340134597927993410),(1679,463926290513526825),(1680,9076883579334148350118),(1681,968387732627292295),(1682,8228216242957416915008),(1683,13577366650332836921392),(1684,9076838533990616055943),(1685,1080983771162443888),(1686,4612194981816908103728),(1687,1711436585126060123),(1688,544961945942654984),(1689,14429888645),(1690,127008492937366),(1691,1108003719927685279),(1692,1044949476047986823),(1693,1044948926292172936),(1694,74357498236005667501834374),(1695,72544109475056877080543368),(1696,1044957722989609096),(1697,127557309087877),(1698,9003096605238199337156),(1700,1098993770954137747),(1701,936857587298787463),(1702,626467786025566774630070681732),(1703,8523395679379461947524),(1704,131957436063918),(1705,108210667235642776568061984),(1707,1396172513696170031),(1708,1396172512689307655),(1709,7674638256168252850309),(1710,14020088513050138124341),(1711,108313439436965),(1712,756683909819277361),(1714,140752589545631),(1715,4612194984565821636688),(1716,4612194981816908349520),(1717,549707643026093256057979797638),(1719,14130768977492731273276),(1720,756692158707171368),(1722,139103322013844),(1724,940942028867029691635065167925),(1725,1040449725517054102),(1726,14093821435703147896863),(1727,950348591616041092),(1728,14093821435703349223455),(1730,1121526065091354820),(1731,135254360244374),(1732,626472924587516475052981125288),(1733,815243901531111464),(1734,1121527164602982497),(1735,134155184300228),(1737,1153060608667295932),(1738,13134644792563807584292),(1739,197370525368382),(1740,57128128270896396512624776),(1741,1603340847884836900),(1742,1153054010859307168),(1743,127557309087889),(1744,1013430876330262687),(1746,136903963328660),(1747,134155184259205),(1748,170428664791062),(1749,4612194980714980483113),(1750,15101173893),(1751,7464553207370559846349260808912944),(1752,136903963328645),(1753,1008928926910234782),(1754,9150449850655177883796),(1755,139103322128580),(1756,1108018014988288207),(1757,1153045214564941973),(1758,563012080325107765),(1759,2941049),(1761,140754200355045),(1762,14765236357),(1763,8191345278856656502932),(1764,11806479192865823432736),(1765,1441205211435016221),(1766,544994935318528068),(1767,66526762221606),(1768,1013431976714305681),(1769,563016477431799828),(1770,15369650324),(1771,3407993),(1772,1139548160517439645),(1776,2398355985747843219478),(1777,1697913690206511145),(1778,1153060609606557853),(1779,11806208975237504303121),(1782,1139544861244539013),(1783,123709689569415),(1784,16979828869),(1785,1607818055877165076),(1786,711647912471830561),(1787,1108003719927685270),(1788,68010231742057156204273716),(1789,134154513129620),(1790,87421241950353),(1791,1720443784716410974),(1792,170428664815638),(1793,1139547610023608468),(1794,716158662347915399),(1795,14020088513049064284205),(1796,1153058410180968679),(1797,140754200461543),(1798,2531449),(1799,13577312604387119996969),(1800,1121523315238346888),(1801,17614340000011127101951973209923690502),(1802,237502900961340),(1803,136903291732101),(1804,136904097587350),(1805,4612230989720588640285),(1806,1135030815786934396),(1807,2433145),(1808,123708817047700),(1809,15369691284),(1810,1108007568553951367),(1811,136904097587335),(1813,28412044382406501225152534),(1814,107599010185718710017753149),(1815,8892344050210917433480),(1816,13909408048608216727629),(1818,87970997764231),(1819,92919471194260),(1820,9187577559523157352663),(1821,262474118076930293647676858374),(1822,1819512527936544812),(1823,17181909223),(1824,9445746397716004724893),(1825,9445872513349582594196),(1826,197366699671590),(1827,197370592108582),(1828,1035947774888738918),(1829,238047623168022),(1830,1720443783642538049),(1831,169328817643540),(1832,9335178535359059173437),(1833,11363487112521276694548),(1834,1044962120297414791),(1835,16980304077),(1836,16980304029),(1838,134155116699796),(1839,3448953),(1840,3137657),(1842,118209647952019),(1843,3375225),(1844,1139534415682830529),(1845,2547833),(1846,134155183751315),(1847,175926223011888),(1848,262470492332655769768214151186),(1850,1400686560898859058),(1852,544971292596756509),(1853,1720443784515035223),(1855,74962293160180313788874872),(1856,127008694263967),(1857,981897982156111924),(1858,981897982156013608),(1859,14020088505352482988085),(1860,114859316620739711664037924),(1862,2941237),(1863,14905446628856040955950),(1864,6198808639032118452264),(1865,1008892638194090080),(1866,123705863176220),(1867,68010268698575905854128144),(1868,1085476375002161288),(1869,981897982155915292),(1870,11363649248705133297709),(1873,8191075032088662097983),(1874,1720442135448633391),(1875,8302039248048468779060),(1876,63478060952963170955203656505872597052),(1877,1657386792527462447),(1878,1085498917272559790),(1879,633898145016045481903791554720),(1881,623994324093648022934819766405),(1882,9445818456959310102673),(1883,9150598493085333971064),(1884,5192923329041194462796328870584482),(1885,940942028867029695485570678852),(1886,8412395414831426732062),(1887,5111771407403501709985382514655396),(1889,9076843046387410321519),(1890,139104395993248),(1891,14094969864054763257903),(1892,13577312605488510509093),(1893,60479716868155),(1894,1612350795918622767),(1895,810735354235617332),(1897,1013431426018943123),(1898,1720442132025958439),(1899,74962182511230070920511590),(1900,132506520756388),(1901,9335065932723052249140),(1903,8560325195776425787526),(1904,589385676195812714953657517110199597547526),(1905,1112516666678870180),(1907,279808000481105357465559973932),(1908,4612122918174616723516),(1909,9445818456959310471328),(1910,66499000473372251483439244),(1911,11806425167262682431505),(1915,486445391383273513),(1917,8228243265655498244148),(1918,140754200477925),(1919,132506654990502),(1921,851279296895164548),(1922,16710631476),(1923,1153054011261837488),(1924,136349240860792),(1925,1860048775423967270),(1927,544992185599664169),(1928,633901773564567400001813487778),(1930,77380144848956864553672879),(1931,28412155116929533650141204),(1932,3468280653922062196768),(1933,423374103127572512),(1934,604186074354943536044875063464),(1935,1071984270166769703),(1936,1044962120431427623),(1937,4169419059958408142889),(1938,262470492037476332793661743148),(1941,4169428083101185515561),(1943,9003056068993060249733),(1944,633901773896676373164203933905),(1945,1153045214430625949),(1946,1153045214430208095),(1948,76473745582598280105418804),(1950,73753035317191151109456005),(1951,123155302629472),(1952,292766964685078548),(1954,68010121075103512023670824),(1959,4169428079253096144927),(1961,15348154993969874845734),(1962,1724926490199891999),(1963,123709689569413),(1964,67103463518288104782012566),(1966,4169428086951154032693),(1967,720658413684662405),(1969,1139547611298930919),(1970,9445872500154771439775),(1972,1153060608063275196),(1973,170434436276277),(1974,1139547611433074913),(1975,633901773675297423283573186764),(1978,1139532215585407016),(1979,981897981686448192),(1980,16979828883),(1981,120959433744517),(1982,1044961022799741061),(1984,8117414157133615865989),(1985,15504023716),(1986,512564606734553706001419346056),(1988,1139547059999326328),(1989,1139548711078707320),(1991,139103053660188),(1992,14905446626656480772125),(1993,1387141674538803220),(1995,5192923324204900933564548378787892),(1996,507587455961990950708201242668),(1997,1071984270166507655),(1999,125908712800453),(2000,9187577554024793768084),(2001,1139532215585505332),(2002,7674732831760427630725),(2004,62870046294216368882516103),(2009,262463237855265752723526688774),(2010,1387164214594281513),(2012,8781695141206178521223),(2013,124825391359385098214801449),(2014,11363649242107862032389),(2015,16980336836),(2017,11474338740137854574621),(2018,169337475473461),(2021,3800484176834949619741),(2022,1153058410315284721),(2024,130879429445378483172057129),(2025,5192923331459341398563300587241640),(2026,139104932995303),(2028,13134969048988199067689),(2031,1153045214430617793),(2033,1153045214564942029),(2034,26296534892061089111187473),(2035,9445818456958437687455),(2036,9003001988959463268500)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2693693 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f243e688430ba1 0x2b661868c7e8ba3 0x108c21784290ae6 0x1b6426145738486) (w 0x90c1e08c029927 0x151434e89889947 0x1f345098aaf0e5a 0x1924371887b10de)) (q (w 0x90c1e186df1062 0x26262b989990f1a 0x191c2f081fd1671 0x2abc39888551062) (w 0x21bc3e68a131946 0xf1c2a286e310f6 0x15cc4cc89890786 0x262427282430f1a))) (q (q (w 0x15ce12183c50786 0x1ba23c6c5ef1a79 0x3b400e8341171a 0x2faa374cdd501aa) (w 0x7844988bbf01aa 0x27f437488170c3a 0x1b8c43d887116c6 0x1ba612183c50782)) (q (w 0x26262fc86c91659 0xc3440c8dab11fe 0xf1c33386e91222 0x108c21483c1085e) (w 0xf0443087010486 0x2302374c243078a 0x1f045cf8b1b0d32 0x262440b861d03c2)))) (q (q (q (w 0x108c1e386670e02 0x130c28a839501aa 0x90c1e083c50d96 0x108c1098ad88f83) (w 0x2186121842f0852 0x218447f85f91a99 0x206c2a0801d05aa 0xf1c36584c30f82)) (q (w 0x86c17383c50782 0x108c21486e90ede 0x1b8a3e0c243085e 0x13c44cc48619802) (w 0x1ba43b787c11183 0x10a4217857319e6 0x2a5a374c2430846 0x374c00e47c18a9a))) (q (q (w 0x3544cc881b0996 0x130c26286cb0da2 0x262612183c50782 0x741a0835b0e1d) (w 0x1dba56cc5150a6a 0x206c30e8ad909e2 0x1b543688999102e 0x10bc2b98cf30d96)) (q (w 0x262412184230852 0x105c04284a895b3 0x11c1cc40858822 0x199c04286051332) (w 0x15cc67983c30782 0x90c2118429085e 0x2164c486e9100e 0x11f42fe8d69102d))))) (q (q (q (q (w 0x206c0438413082e 0xf0426480851b6e 0x1ba440383c50786 0x90c56c89890a2a) (w 0x17cc0438416810b 0xf0c1e080851062 0x21637488070486 0x90c1e283c117f9)) (q (w 0x1e32042c08510aa 0x98c5e343998db6 0x30222b9c26b0b7a 0x3b1c54b425b84b6) (w 0x148c28d832f0686 0x1ba62b38e24865f 0x29b23c6c5631c49 0x1ddc59649898326))) (q (q (w 0x7d401884148eef 0x2cb42da8267088e 0x11743278a5c882b 0x38f44e587ac88bb) (w 0x15f41a1870a94db 0x129c0e14ad98f5e 0x3c426441c38e8e 0x43c1db83c69637)) (q (w 0x1aac35984e91c4a 0xcbc0974b8d8d7e 0x18743788b41102a 0x21bc509887113fa) (w 0x3ea2097c87710be 0x28d462e432f80e6 0x2e145c04bc78e1e 0x2e925c2cab713fa)))) (q (q (q (w 0x27f47444ba5833e 0x390c4c54beb956e 0x10061fa84009317 0x1d4c19d87df18b9) (w 0x50c01f81fa9803 0x26140e54c09898a 0xec0fd85f907a2 0x8145bb41fb9812)) (q (w 0x328e01f8f7a9813 0x33366ea83d11309 0x107266ec2ad0441 0xcd45a64ce18ada) (w 0x33c61568b6a99d3 0xe5267bc88d1d0d 0x11bc7cf4cfb8966 0x12cc6a784eb0a06))) (q (q (w 0x11d42724d078dbe 0x34f22ebc6df0bae 0x14bc008405f80be 0xfd45dd4d478a7e) (w 0x149c6e34bbb8dbe 0x198a6aac4b30ac6 0x166c3f542938526 0x352636c8d489ac7)) (q (w 0x5aa6b6c5311dd5 0x35226b9c0c7019a 0x6841474d49896e 0x5b41b38170851f) (w 0xcec0cc83a686cf 0x358e0f08d629aef 0x21aa6c1c5630839 0x3e7a435c6c90b3e)))))) (q (q (q (q (q (w 0xfbc3f24d918ada 0x2c6e1e98b1a8fcb 0x38b26d1c52f098d 0x1afc2dd4db78d32) (w 0x37061e885f91baa 0x371e2fa87351fa5 0x163a62cc0ed18b1 0x39c2634ddb8a6a)) (q (w 0x2caa6eec6d9096e 0xd741fe4ddf8bfe 0x1cb21aec00b00fe 0x284c06d8a6908ca) (w 0x1f6401380d7009a 0x33a45a78de10a46 0xb545778b730746 0x36e19d83790de2))) (q (q (w 0x379a4f7c9ef03e9 0x30f45e34ce98326 0x37ae08784ea9bd3 0x38a6210842b0a85) (w 0x42339c5f90ce5 0x229a675cceb07d2 0x11147414e2d891a 0x131a719c50308d2)) (q (w 0x390e28a852114e6 0x329a710c3d71c41 0x370c4ad82ad06f2 0x123c2938e82994f) (w 0x35b475385950b22 0xa2465389611cb7 0x290c0d68701187a 0x3d947cb4ca78dc2)))) (q (q (q (w 0x6b439b85331e72 0x1d040d68e5a9cc7 0x39ce61e8b729cb7 0x3c1461e8b2f14d1) (w 0x38847538590965f 0x6b465380ed0a6a 0x329e73189651e0a 0x30f423e85351e65)) (q (w 0x256430e8af317fe 0xab47318965194e 0x290c72d89611e0a 0x12447414bff8dc2) (w 0x1f1c5624ca7893a 0x38e44aa8c2b1c43 0x81472d85f511ca 0x256c364830f126a))) (q (q (w 0x137444d4e779b86 0xab468b8b61166a 0x25744a88e7712c2 0x256c1878935040a) (w 0x1bb436e89551b86 0xc344a786c906f2 0x15745b044dd8bf2 0x371c4b08e6311ca)) (q (w 0x25541bc84dd12ca 0x1bb418686dd129e 0x256c49a82050bf2 0x13763648dc3061e) (w 0x192410287831619 0x398e3708a428f07 0x1f3444a88410f06 0x25941bc8d171136))))) (q (q (q (q (w 0x25843a2894f0e6e 0xd9a3c1c4dd0e82 0x24604883db0ae6 0x15ce21285391215) (w 0x242e2cf83d51659 0x167c48585390121 0x1c3668d728123 0x27bc43585b7089a)) (q (w 0x1840488855019a 0x1d143a0805f023e 0x17942cf830f0db6 0x256c14481b90d92) (w 0x24626e87370f06 0x2fd45fc84031a79 0xc3c36d8741165a 0x6e436485e50b3e))) (q (q (w 0x1cdc3c1895b0512 0x3612366c09109ba 0xc3c36683cf0c7e 0x256c2cf85e50d92) (w 0x3cbc095463f8f06 0x6e4048863f01d2 0x256c2f2859f0512 0x1b2426e87370f06)) (q (w 0x3a403f812a8123 0x29a427c825689bb 0x1d4c42f889b173e 0x1f143e487cd13fa) (w 0xca430e86f105fe 0x2b8c327865115e6 0x1eaa12bc379055a 0x16a45cf84fb087a)))) (q (q (q (w 0x1f1441a89fd0fa6 0x176416e859905f6 0x3f412b81fd0c02 0xce4323864f09ba) (w 0x2b8c378861d0652 0x25940a681b915e6 0x1cdc1448379055a 0xc3c7048961126a)) (q (w 0x15e44ae89511502 0x253c00f809112b2 0x13ee36586db061a 0x10231fcd9718b5) (w 0x114422a8597024a 0x2d4434681f7089a 0x4a42cb41f796a6 0x2d4c34681f708a2))) (q (q (w 0x191c18787010942 0x1b8452183790c7e 0x256c378830d129e 0x1d04048895909f6) (w 0x290c1bc863f186e 0x256c04889590dc2 0xc344a786f109f6 0x1bb435a8dec8253)) (q (w 0x4a44b28a890e6e 0x235c09084ec8253 0x25942998b6683ef 0x3a42b98df889f7) (w 0x28545cf4573801a 0x2262366c6f113da 0x2444ac82ad187a 0x4ac0fb811a8f07))))))) (q (q (q (q (q (q (w 0x2ffc0dc80e90ae6 0x256c78286eb0f06 0x17bc03f8961126a 0x4a428a85ff0c0a) (w 0xe6a094cb6709f6 0x13ee4aa81f78dba 0x14cc29a8b2f12c9 0x3a0a2b9c5150a8a)) (q (w 0x30f46b747838a62 0x1b843eb86f114d2 0x1f5e2a2809112b2 0x37bc1b48fa112b5) (w 0x12dc25a8a4310aa 0x1b8436580ed098e 0x1514094809112b2 0x3ad23ebc7d70ae6))) (q (q (w 0xaac4c4490b837e 0x25843a08a7c93df 0x33a250ac5730fae 0x285455f8a6914d6) (w 0x24d42a285790712 0x229c72d88e5061e 0x1f5c4b087411216 0x1ad47e647d78ae6)) (q (w 0x15cc7628125098e 0x1f5c54489650e6e 0x21cc37e8e82942b 0x4942cb86a51e62) (w 0x1cdc2b980911316 0x28543eb8a8912ca 0x14cc6dd898a8ae7 0x30f41bb876a8faf)))) (q (q (q (w 0x6b40dc847d11ca 0x23923b5c5910b1a 0x2ffc4638de9031e 0x18743b585150a6a) (w 0x3c1415687d712ca 0x2444ac86e11486 0x2e623b5c9610ae6 0x43c42a47d78d96)) (q (w 0x25942998a3a942b 0xaac72d88e51312 0x15cc48b88a71e0a 0x26263b5830f126a) (w 0x2d4a535cddf12c9 0x12842c6868d08a2 0x284c39686470bfe 0xaac37883a50fb2))) (q (q (w 0x25545358701126a 0x3c140c983771312 0x396c48b88e5114e 0x15cc048876b061e) (w 0x245e08a8a148ed7 0xf7c4ad830317a5 0x241448b84e71a9e 0x1b8462a8a429313)) (q (w 0x25944ad8303142b 0x25843a2894f0e6e 0x1dac04889590e82 0x239429a828e94d7) (w 0x26244aa8a9313de 0x15cc3a0896112ca 0x290c04889590252 0x1cdc2bc814f0dc2))))) (q (q (q (q (w 0x4ac3b58745129e 0x6e4094885501ba 0x253c39b8579029e 0x38d2540c76b0e8a) (w 0x53c0dc8a8101da 0x1d144a787370af2 0x1afc5bc4a818ed6 0x7f42ae85d90d9a)) (q (w 0x47c767825711ca 0x2b8c3238a8101fa 0x1bac37382ad06f2 0x255453586db1486) (w 0x25844a789651312 0x1dac3a087450e6e 0x2444ac81290ae6 0x246370895d12a2))) (q (q (w 0x12dc02f806110a9 0x14bc14441298d7e 0x1f8c77742578a5a 0x160c4538961105e) (w 0x106423e848d0916 0x145412b8e8307d6 0x65c0948dfb098e 0x1bb44a7812306ee)) (q (w 0x1b2c18786db061a 0x239448b89550aa2 0x17bc04889571d9e 0x106a12bce170253) (w 0x3a0c1ec8b67088a 0x12d402f81c908e2 0x255c09182570d7e 0x4a418786db0122)))) (q (q (q (w 0xde40bb41298bde 0x290c78282050a9e 0x5de04889570dc2 0x315c4ea883d057d) (w 0x19443278a1310be 0x3bbc55e87d90fbe 0x1d7c6fe88a7040e 0x153c1bc822b11ca)) (q (w 0xc3449a894f055a 0x5dc4ad830f0252 0x2444ab8951120a 0x391c31f417792ca) (w 0x3c143248a1506f2 0x95e3708a43040a 0xb7448984ad1ce9 0x1f645f684188513))) (q (q (w 0xa5c58e83a500ce 0x14b4741848b1722 0x67478d83230e3e 0x2e4c67f88c70c8e) (w 0x1ac435a854f18f2 0x258439a85ff1f9a 0x3c14544859b04ae 0x8144b2809112ae)) (q (w 0x3c141bc86e11486 0xafe30286ec84af 0x1f341028c810c7d 0x3f32256cc5b108e) (w 0x44c70c45738e6a 0x15142a788e512aa 0x30dc1568b6108c6 0x2444ab837912c2)))))) (q (q (q (q (q (w 0x256231fc95b040a 0x377c6e3895504ae 0x2a244b2895b0c7e 0x2df212bc94f126a) (w 0x5dc70785a9024e 0x27544ac8599107a 0x217c6c681c918ae 0x19443278a13106a)) (q (w 0x1f643ed87df0c8e 0x231c0ce83a5157a 0x153c11588e50ebe 0x255c1bc8951120a) (w 0x258415685ef0122 0x5de54489651ec6 0x255466d811f0251 0x24d44a7825702ee))) (q (q (w 0x1fe2094c30f061a 0x3a0a0bbc7cd1082 0x1ff45f38edb1dd6 0x123c24d8e8284af) (w 0x18fe2c885970ac6 0x149c31f8be70f05 0x187415e463f8c7e 0x329c15788a6857b)) (q (w 0x164423e85270cea 0x30dc6ff85450b2a 0x217c4378a1312c2 0x25944ad86e310ee) (w 0x2972373c4cf178a 0x133c5e2896517c2 0x21bc509868d0c8e 0x2b7c5a0476b8dc6)))) (q (q (q (w 0x1b9c250876b0c36 0x1b8c43889fd0382 0x133c5e28965126a 0x1e12373c09112c6) (w 0x1fe610d876b872e 0xc541dd46e78dce 0x16642e485cb0fa6 0xc5630d86250b6a)) (q (w 0xf4418a848717a9 0xaf44ac86d50de2 0x156c26c87b1100a 0x284c42f8b0b1bfe) (w 0x21bc43b8e3115aa 0x24d437187e710e2 0x1d1c4b08c370ff2 0x2f144b286f10dce))) (q (q (w 0x256c4ae8951099e 0xc5604889630af2 0x2b642be85250e11 0x158440f838b0706) (w 0xe0e378841f0f9e 0x2b4a1c5c4611989 0x15644728cc507be 0x25744a8838b0706)) (q (w 0x1bc471889550af2 0x2b5443889fd0fce 0x1b8c4378a131bfe 0x256c18a8963126a) (w 0xe0e0488961186e 0x25541c1879112c9 0x70431f4383862a 0x25541c1838b8e8e))))) (q (q (q (q (w 0x197c7414383862a 0xe2c4aa43bb8a66 0x26d44b04315862a 0x24d41c18959062a) (w 0xc56048896312b6 0x1554366851516cd 0xe0e089891711ca 0xf7c1f78bd312b5)) (q (w 0x121e16d86008717 0xd1226cc6cb1f99 0x2252292c381070e 0x5de396889b02ee) (w 0x2d6a2b0c30d12c5 0x1b9e1a583590cb6 0x1c2615d8c1f1e21 0x38946fb86331df5))) (q (q (w 0x7d442a8ee30b72 0xc5c07880e1122e 0x1e4625986d50992 0x18fe4ab8abf0c7d) (w 0x39323e7c91714b5 0x142c36247f99426 0x32e06380cb09d2 0x141468380cf0d89)) (q (w 0x12cc06584c70992 0x32e2cf86df0daa 0x1c9a200c6df0801 0x207e7cf88058c66) (w 0x245a420c0f1085d 0x34065498996ce 0x198c12282e4936b 0xfec28585e10d8a)))) (q (q (q (w 0x1b7c25982291c4a 0x8a41db88548453 0x1b542598905136a 0x179c2da42298b3e) (w 0x3a0c7cf84c308a2 0x167c36a84b30452 0xfd42f385d68453 0x8a62cf84b30452)) (q (w 0x3840658f9f0991 0x2154065c6d50966 0x167c482881d03da 0x7b611485e30802) (w 0x245c0658d29085d 0x12cc48283dd1f3e 0x18d43c840cb8dbe 0x32c2f186d50e4e))) (q (q (w 0x8a42f1840103da 0x7b620684c48197 0x2c6a114cd0311c9 0x139c20589170966) (w 0x3e8c2338bc51c66 0x149c2448e82848b 0x13c44ab42e5888a 0x11147418489076f)) (q (w 0x10067198cad12aa 0x25542008527076d 0x25621dbce33195a 0x139c4b08e230706) (w 0x150c675848b01da 0x111471989051d06 0x139a1c1c57912ca 0x3c45968917080a)))))))) (q (q (q (q (q (q (q (w 0xf4471186d5171a 0x2562200c4451c66 0x11f44b084011ad2 0x256c12289650a2a) (w 0x30f461d43b7876e 0x23942aa8aa88803 0x384420450b8226 0x142c5d086a70992)) (q (w 0x11f448283f107fe 0x66c2598e330a2a 0x25941db84a5114e 0x9141c1852f118e) (w 0x102c58d8916848b 0x2554259824509ce 0x255a122ce3309e2 0x91612282e585ca))) (q (q (w 0x6021c1c3890fcd 0xde429243b7813e 0xdf451e85828a17 0x393409445258aaa) (w 0x23922ebc8251426 0x1b7420e81130a4a 0x175c2c145258252 0x149629289550a9e)) (q (w 0x178636e81130839 0x14940ce852f118d 0xb94719851508fa 0x9142b0894f12c6) (w 0x15842eb894e8a4b 0x29d4122896305ca 0x253c28a847d033e 0x38b412282e50ac2)))) (q (q (q (w 0x13ec22285251d06 0x119c12289631c66 0xb9622285251d06 0x7da27dc6350e4d) (w 0x72c4ac452588ce 0x359c25a82e50c3a 0x23dc11945d788fa 0x222433b866f0552)) (q (w 0x330441a883910b6 0xf441e489590c3a 0x25444ab851d0986 0x12d427b82e508fa) (w 0xac454842338d96 0x2564453861d1982 0xb9423e81cb0946 0xb9425a87d70792))) (q (q (w 0x1d9c33b42338466 0x2564453861d0562 0xb9423e81cb0946 0x175c1198963096a) (w 0x2624278895489ef 0x20c53981b50256 0x255c2548521118e 0x175c119896309ee)) (q (w 0x199c212842b05ca 0x2b545098bd68467 0xde4733842b8c92 0x158c48b84e707be) (w 0x1d3c4c144f7978a 0xb946d384f7063e 0x199c25a8425072e 0x1b444b18bc50dfa))))) (q (q (q (q (w 0x8ce11989650252 0x13de19d85210f41 0x8a62a285550451 0x1e122ebc4851605) (w 0x258461b823319fe 0x8146e7423392b6 0x1c7c34387228bc7 0x333c55089650646)) (q (w 0xe2411985e30f0a 0x15b44ab88e50322 0x29cc1e68e830ac6 0x1b7426384c312c6) (w 0x256c2a284690d4e 0x296c27384eb1416 0xb9418f898912b2 0x398455742338966))) (q (q (w 0x106430189610cdf 0x1b164ad80870466 0x24d2270c38909c2 0x1c9e301895b0bc6) (w 0x3a0a3b3ccbb1ab1 0x1ff23c8c56d0ade 0x258c5e289571996 0x1c2240ec7010252)) (q (w 0x2b747d147098e7a 0x4a44b18bc5063e 0x44c6fe48258e02 0x26d61ef85c89083) (w 0x167c2f3828d0bb9 0x198433186df07de 0x198603b84128bbb 0x9140788ceb010a)))) (q (q (q (w 0x395c1e8852d1676 0x2f14482831f1c46 0x2584380812912c6 0x280c3094663904a) (w 0x27e45098379104b 0x258c5e284e701fa 0x258c73387010252 0x280e2a287010252)) (q (w 0x280c1c5cdbf0715 0x258c3318959178a 0x2f12501c7010252 0x258c33189590716) (w 0x1cc21c5c7010252 0x280c1bc86e3145e 0x280e380812912c6 0x280c61b8cbf16d9))) (q (q (w 0x199c371886f178a 0x2856380812912c6 0x2f145018d35186d 0x1c0409489630cce) (w 0x2432517ca150a8a 0x28bc07e82ff03fa 0x21ec3e68a150a8a 0xfbc32383790dc6)) (q (w 0x2f143338a03186e 0x2436380812912c6 0x2f12501c07f1afd 0x1c0409489630966) (w 0x258c72b8bc4942b 0x2f12517c7010252 0x1c04094896313ce 0x139a486c90d129e)))))) (q (q (q (q (q (w 0x24d251ec1130f22 0x13ac1c484e119fe 0x245c4ad8c3709ce 0x198c4ac8bc50f9e) (w 0x258c2aa8a150cce 0x24344ab87010252 0x1fc1e9841289c3 0x258c5e2823309c2)) (q (w 0x2152270c7010252 0x198e5b3896701c2 0x24361f483f11f46 0x4a44b18bc509c2) (w 0x395c51e44e18e02 0x1c040948963178a 0xe2e1c584e111ca 0x4a44b186631789))) (q (q (w 0x24345e244e18e02 0x198e380812912c6 0x332c40e8a2f0775 0x258c5e289570716) (w 0x24d21ddc7010252 0x24d2362c5e30d8a 0x294c4ad86031886 0x8cc3e784e111ca)) (q (w 0x3e8c6d38a3d0452 0x2f1436884b31cae 0x258c331838b12c2 0x13861dd87010252) (w 0x2f141dd86630451 0x8a6380812912c6 0x4a44b18a3d1789 0x138421086630e02)))) (q (q (q (w 0x1b7c3938d428777 0xe2427384e5122e 0x2584270848b0cc6 0x4a44b18bc50716) (w 0xeec47282290e02 0x198c362895a8453 0x15bc47283890a8a 0x258c5e284e10452)) (q (w 0x3482114c7010252 0x8a436f85eb087e 0x4a44b18bc5120a 0x2584270848b0e02) (w 0x8a65e284b30716 0xe2e380812912c6 0x26216cc2d90e5d 0xb942c8426984d2))) (q (q (w 0x30c73843bb8b2a 0xfec6bd40c389fa 0x23941c486c4887f 0x15141e689630f22) (w 0x13ac27384130dba 0x1f3c08a823312b6 0x12cc00583f100ee 0x13860db85428467)) (q (w 0x13f61c58ae712c9 0x198e1c58ccf12c9 0x9142938ceb0825 0x9164828b6707a6) (w 0x3842738d5519d5 0x24141228855122e 0x298c4c48796848b 0x15544ab82450a62))))) (q (q (q (q (w 0xe2427e84b30cc6 0x102418a8956848b 0x9242738555129e 0x1fc49a89170bc6) (w 0x32b44ad8245010e 0x3092122c38909fa 0x3c418e424981e2 0xc7603f8916862b)) (q (w 0x37ea204c88f10dd 0xf7c6f58a3d0d4e 0x21bc2cd8ad50b9a 0x38410286e312b2) (w 0x24d442a895b1676 0x8cc043807f14b6 0x13f618e84b311ca 0x13f627e82330489))) (q (q (w 0x2154070840319f5 0x1b7412484eb00b2 0x12cc27e89630d96 0x227c42d4059863a) (w 0x258c1e98cfa8493 0x231a18ec91701e2 0xb2405e44018802 0x91418e44fd837a)) (q (w 0x91608a811311ca 0x27ac18ec38b12c9 0x198e1c4886f1426 0x4ac07082330c95) (w 0x2594534894f0356 0x151433188e50716 0x21bc509824500b2 0x17475142338dc6)))) (q (q (q (w 0x384350885505f2 0x81409585cd01e2 0xf7c4a787850356 0x66414b8acc8b9b) (w 0xcec4ab89950742 0x1b8c43d87e30886 0x231c5398e048c97 0x150a325c05d0c96)) (q (w 0x131c72e8137035a 0x384069812b1bf6 0x39ca362c6b70d4e 0x4ac28a818b0342) (w 0x1b1442a80f11b4e 0x1a9c38086f10c96 0x1642e6831d06f2 0x21bc56a887b0f9a))) (q (q (w 0x1b7c4ad84e70dc6 0x914259823309d2 0x253c3a3863e8b9b 0x3b4568463f92ae) (w 0xc8c6658bee8c97 0x231c2008c3b12ca 0x15544ab863f0c96 0x1ac42e688e50cc6)) (q (w 0x1b8c11984e90d4e 0x199c12280590966 0x231c5398aac8467 0x16432584008b9b) (w 0x15546674401848a 0x10061be840112ae 0x255c2b481ad0775 0x100447285cd09ee))))))) (q (q (q (q (q (q (w 0x91402c83970e92 0x100638082330dc2 0x13de5478cdf1989 0x2564065895b186e) (w 0x25442e68785025e 0x2584122805912ba 0x1b8c4378ad50466 0x1b7c27440cb8802)) (q (w 0x27b43f38545186e 0x284c06588e50712 0x91425986e310de 0x131a065c31d0466) (w 0x18f453985cd1b66 0x38640488df712ae 0x258c09486cb0dba 0x12cc02c82450196))) (q (q (w 0x386406383c280b3 0x1eb2065c1f71c4e 0xf4289423384f6 0x14bc776403d8986) (w 0x100636584c2848b 0x12cc6d880cb038d 0x18fe29387828b9b 0x3352331c3790159)) (q (w 0x19c2362c83513fa 0x38d2124c6490492 0x2ed45e94727822a 0x1d9c0f447839afa) (w 0x2b5438687130d32 0x35c3e68b6313fa 0x264443d887110de 0x7a61a082d50dc6)))) (q (q (q (w 0x97618c825d0509 0xbb2142cc8508ad 0x1ef47008a79017e 0xc661bc82d50f92) (w 0x27821e5c0250795 0x12f457e44578c1e 0x39e07382f6897b 0x24aa389c4f1109d)) (q (w 0x208a258c2430962 0x90c4954791810a 0x1f3e29e87228f2f 0x309a40ec55d1579) (w 0x64c47748239826 0x3e7c2da488f9162 0x1124142489f8daa 0x11262298455089e))) (q (q (w 0x19ac23284f91649 0xe84397872d04ea 0x21bc509887b0fc6 0x35742208701192a) (w 0x27f419a87bb0de2 0x35844a4444f90e2 0x38407884288cd7 0x149c2988e84920b)) (q (w 0x245e278893e921b 0x13ea49ac2ab1aed 0x7d227dc6d507a2 0x13ec6dc841106ba) (w 0x13ee2cf8f8307a2 0xf043c885eb082d 0x125c20d49898786 0x2c32517c3cd142b))))) (q (q (q (q (w 0x370a51ec69d1cd6 0x11045914a6b8e82 0x1bc43d0870b1d52 0x1f8c378870d09f2) (w 0x284c43889fd10f6 0x333c23286e310de 0x17dc1204a758fce 0x24ac0eb81d10c62)) (q (w 0x95438541d78486 0x2972120c3390742 0x2442121c9eb04fe 0xe82495c5270a62) (w 0x2a061bc833b16e2 0x178210ec8210439 0x1b3c53d45e18ada 0x29ee2988fe29043))) (q (q (w 0x16ba2cec7370b39 0x1b5c0e645af8bfa 0x4fe1c6813e839b 0x23821c6c4b90f19) (w 0x1cdc4c541b18362 0x1e3625d8dea8daf 0x370215fc6cb057d 0x1b1c2b948e18d96)) (q (w 0x1f3e36887ce8ae7 0x4a39ccdbd0e71 0x1b2c7d040138e7a 0x18e639e86389317) (w 0x1492179c6c905e5 0x1834677452588d2 0x12616a80489513 0x2eb2548c73d1d71)))) (q (q (q (w 0x167c61845af8b5e 0x242621989089553 0xa7a18bc6d5062d 0x39bc4b5429f9966) (w 0xd9c1318170955b 0x9ac1b34263806e 0x7046ce4acd800e 0x201256cc74715a3)) (q (w 0x2b0c2c74805879e 0x123c23d4adf8af2 0x2bf6008879095c7 0x2d0458283430f55) (w 0x1bcc27c870c8687 0x2c7665b82209607 0x2c8e0878115109d 0x313401280210fd5))) (q (q (w 0x8143ce8b330446 0x860f0859b05aa 0x1d22597c73b1b25 0x2d46352858f091e) (w 0x379a5a9c0e51cd9 0x14245c94b5b8332 0x14ec35285911c92 0x268c02389cf0e6e)) (q (w 0x1e542448e488a13 0x1cdc43985090b0e 0x14264d18047139e 0xafc44988671285) (w 0x1ac437789bd1756 0x3540b3880f0b3a 0x6ec4b8862d12b6 0x14242cb81a711e6)))))) (q (q (q (q (q (w 0x11c4e7853b0e6e 0x1ad42b941679346 0x1b440b384c70dae 0x14ec4d18047139e) (w 0xdf452289e482cf 0x59e72c8166857f 0x2072284c43d1991 0x11c4a6458786fa)) (q (w 0x9dc13f85ce8b3b 0x9fe0d08f5884ef 0x38e2407c56518dd 0x8145b4481d8bfe) (w 0x271c4a689d10f3a 0x18162fc86050bde 0x184c27589691135 0xde4351869b0956))) (q (q (w 0x1a8e29a8dd08d37 0x184a433c5351c81 0x1d62439c5d90c8e 0x203c70e49698a62) (w 0x15ac4b449e5835a 0x27942cb85950aca 0x8bc22b4969835a 0x257c024422f938e)) (q (w 0x136435a822f0f26 0x27441028d7d13c2 0x1d4c421889b1c7e 0x1f143e487cd156e) (w 0x15e44d68b8f141e 0xe24186897b172e 0x259416a896911fa 0x18144f0422f860e)))) (q (q (q (w 0x25ec3658c35103a 0x8bc1838965061a 0x274470e898a845f 0x12d42db89c71a3e) (w 0x131c56682630d7e 0x25940dc80ed0a6a 0x1b2c183814f0dd6 0x1ae43a08745055a)) (q (w 0x86c2bc822f144e 0x1924256422f972e 0x814324817688af 0x18164218048895b) (w 0x1c9235cc5351b89 0x21ec43787cd15aa 0x4ec29585128dd7 0x1d1625a88528e4b))) (q (q (w 0x2b2429c7e30cc5 0x26b2056c6e31592 0x1a2a4b4c4f11a66 0x1d34705468b840a) (w 0x884157824e93cb 0x1fc45b424f8446 0x289e27889ba916f 0x29165998fb314fd)) (q (w 0x167c7c183d10829 0x43c40d44158daa 0xde45ad4acd822a 0x25ec5b0ce5f0fba) (w 0x253418389e30602 0x14d47f44b69860a 0x3cc4998b6911ba 0x22f25b4c1ad0db2))))) (q (q (q (q (w 0x2da60798b691bfa 0x38ba5b8c0f31bf9 0x2c1c2398d650d12 0x14c41e9807b0eb2) (w 0x55c2ef812316ce 0x2dc60d684a716e2 0x3fa429a8b6111b9 0x2dc445e81ad1266)) (q (w 0xc144a6830112f6 0xc1c4f186d901e6 0x7cc75981cc96c3 0x104c20d83eb0c0e) (w 0x149c35f87591c3a 0x3fa41e98a1d0a62 0x1b6407983051266 0x48c2ef81ad060e))) (q (q (w 0x28c2499cb6116d2 0x9f25b0c4b50a4e 0x278a13ec53101e6 0x23f44bd822f0906) (w 0x120e4dd83011266 0x139c07e8e6b05fd 0x8bc4f181d507be 0x2eec2b389d1040a)) (q (w 0xddc24189ad0966 0x24cc4bd894d11fa 0x9f43ac8301060a 0x2fca241c9bb16c2) (w 0x4dc673493386de 0x1b6425b87610282 0x3cc09588b70ec3 0x177a45bc4830af2)))) (q (q (q (w 0x278c24188b712d2 0x2c0445e45df860e 0x26b46998acd015a 0x177c47e837709e2) (w 0xc04183897b13c6 0x120c0798305129a 0x40c0f1875a8bbf 0xbfc2d6878101fe)) (q (w 0x1f8c3e6883511ba 0x22f443d8871036a 0xdf410280ad0dc6 0xf244e389d1129a) (w 0x300c7118cdb060a 0x120c079899b13b6 0x120c27889ad0316 0xc1c4f1830112f6))) (q (q (w 0x177c09088fd0bbe 0x22de09085de815b 0x120c18384f113c5 0xc140ea894c92d3) (w 0x139c36f83df13a2 0x17842818ce113c6 0x26b453284b319ce 0x6ac4bd88b712d2)) (q (w 0x3cc2ef80ad0342 0x2b624185790db2 0x32ba241c3891409 0x2b2467445df8f46) (w 0x373245bc3770dc6 0x1644aa49698b36 0x9b422a86449337 0x18a412c8b0488ab))))))))) (q (q (q (q (q (q (q (q (w 0x90a502c9fd106a 0x13c44cd42438a9e 0x2b261588d769337 0x164a580c09112c5) (w 0x164e19483731622 0x1b6c2f78c510bb1 0x166432386e312c6 0x217c4ad85ab0cf2)) (q (w 0x22643d18ac7106e 0xce444688871112 0x1bc430e8b5703ba 0x22664cd89628bb3) (w 0x78c37986fb1b6d 0x18745df8b9f0e1e 0x165a588c9fd106a 0x333c1be88e5034e))) (q (q (w 0x2a5c28b8d2f12ae 0x3aac28a847d0bb6 0x217c4638c9f1c1e 0x4bc40a883513fa) (w 0x164c371887110ee 0x1b843a486f10bb2 0x1c04333895112ba 0xab418e83970c3a)) (q (w 0x20563a68e3e8b27 0xc7438086671602 0x164c4b1839712b6 0x256e1f98d388b27) (w 0x325c09789dd0689 0x4bc35188c69603 0x15144ab895112ba 0xabc453831d0dc6)))) (q (q (q (w 0x163c28a8b408d47 0x2c425a0c957157e 0x25742a28b410af6 0x176c23e861d12a2) (w 0x20d418e89fd0b26 0x7741e48d948af7 0x2774463834518b2 0x255c64b812f1d56)) (q (w 0x19dc22f857b1336 0x27f4509885f0cf2 0x21c44378877106a 0x18744a8895d0dc6) (w 0xc742c9894f0ac2 0x253c4cd8560868b 0x1a8c580445f8b26 0x21bc4fe8a1308be))) (q (q (w 0x229c0de86e310e2 0xd14157829d054a 0x25742c9894f0ac2 0x1b8a14ec31d12a2) (w 0xa7418e8561057a 0x193410085ca857b 0x118428487d0868b 0xda41658e3d1a5e)) (q (w 0x17645e98c371a5a 0x199c4a8895d0de2 0xc7414e85c10c3a 0x18741248303055a) (w 0x253c156829d063a 0x17e44ac8249857a 0xf64262429d92c2 0xf665e882fa857b))))) (q (q (q (q (w 0xb461f8808305a1 0xa7222fc8531135 0xc3c18b429d8bfe 0x17e41e8841b05ca) (w 0xf7c07e83d885cb 0x12940da84190256 0x231c5398663114e 0x110c3f187cd1016)) (q (w 0x39341bc889b112a 0xa744b086f10a9e 0x253c04889570492 0x1644aa86e10ac2) (w 0xa7609482e512b2 0x2a4c172c45f1c99 0x253c0948a43053a 0x2444ab86e10ac2))) (q (q (w 0x1e82048c05912aa 0x24444c41298a2a 0x3a47af429d92ae 0x117e357872287b3) (w 0x303a284c1a70775 0x6b46ed858f0a2a 0x30ac47289eb0a8a 0x2444b18bc512ca)) (q (w 0x163a2b0c05912aa 0x1cf4757457b8942 0x3a0c31f88108b27 0x10562f384148bb3) (w 0x30122edc6af1715 0x1cec12b467984da 0xa740488963178a 0x244371896284af)))) (q (q (q (w 0xa7425085608d47 0x21bc4fe8a1306f2 0x15864a786a310e2 0x81465a8d1105fd) (w 0x202e43d87cd06f2 0x2f3c44a8ac70d45 0x1645ec89551412 0x95c4b287470776)) (q (w 0x15e42b08397157e 0x8a44b24257853a 0x2584124877c8453 0xc2420a424984ae) (w 0xeee18e82570e02 0x253c1dd824912b1 0x156c31283428777 0x1644aa8b0f1616))) (q (q (w 0xa742bc895112ba 0xe1c1c086f11c62 0x297443889fd0fce 0x2584371886f1426) (w 0x2444b18257186e 0xeee18e83bb0687 0x2f3c61e850911c9 0x27f4509895516b2)) (q (w 0x21bc02c85450fc6 0x1b8c667887b10e2 0xeec1cb83790e92 0x258c14e831d0e02) (w 0xc7612b89610122 0x2d643a488671879 0x1f8c380829d072e 0x284c43889fd10f6)))))) (q (q (q (q (q (w 0x95c4b086e310de 0x29ca1ddc09112c6 0xffc4ac84c5025e 0x18fc2ec858f0e8a) (w 0x25844a8895d07d6 0x6cc14e831d04ae 0x30cc47283bb129e 0x21bc509829d12aa)) (q (w 0x258c66785450dc6 0x44c09542578122 0x16602c82568777 0x21541248b3b12b1) (w 0xfac1f9863f16ce 0xde44a7831d053a 0x2444b1822900b2 0xe2c1a1896480b3))) (q (q (w 0x1e8c58e405980b2 0x1c72048c1ff0f9a 0xd0472742299522 0x95e23085c88493) (w 0xa76294853719e5 0x2d7a18ec35700b1 0x28f40bb4343887a 0x10c21abc379040a)) (q (w 0x1e7c17d8975017e 0x1f6c3ee89f91262 0xb541bc82ad0fb2 0x80c011806c8717) (w 0x1d4c41c8221044e 0xe2c1d28b270632 0x1d743b881e112fa 0xab416a8cb91d1e)))) (q (q (q (w 0x8e79189a506f2 0x32e4747877100d9 0x89c791837905aa 0x78415682210406) (w 0x29e452684ae80db 0x1d4c036800112ea 0x1d740f081970632 0xab416a8cb91d1e)) (q (w 0x679189a506f2 0x193c5098c571079 0x41d28abd0fb2 0x3a3c011861f1a3a) (w 0xb547918cb9064a 0xde4156897d134a 0xe3437480168003 0x8146df8c168047))) (q (q (w 0x4ac040831080db 0x37f47028ebc844f 0xc6607681731b8a 0x3af21c5c4f11389) (w 0xc621c6c1730222 0x14bc5ca443180de 0x22c1c68dfc88c3 0x32f44d0408b81da)) (q (w 0x28444408c611426 0x271c4d7836f0f76 0xd2c1a985151da6 0x3940b5816d0646) (w 0x68c48e80a50146 0x23fa051c1370116 0x2e4222835388d2 0x5ac0b6825d0a06))))) (q (q (q (q (w 0x28c0c080e5123a 0xe3409b808b0346 0x140c29f88fe8147 0x4dc0bf80a50306) (w 0x3940b6425d8346 0x22c0d1838d04ba 0x31aa051c0a3026e 0x207c63f41a3976a)) (q (w 0x3843c8425d8daa 0x142630e886c895f 0x121a21fc115087d 0x12d47bb448785ba) (w 0x1622b0c4c7098a 0x3dc50d45c9860e 0x175401d8bfa8bb3 0x17562ff83d11baa))) (q (q (w 0x1a3c34b82911d59 0x18d449142918752 0xe3e1d48a2b071e 0x381a31fc3ad0dcd) (w 0x1c9234bc34d15e2 0x1adc63046a38aca 0x45c07281371742 0x1a9c69b8d4681cb)) (q (w 0x3943c885d91b8a 0xa02072c4b3191a 0x9e432a82091142 0x32ac14046e7870e) (w 0xe1c13c86550412 0x252401089c284f3 0x336c4e68e371c46 0x6ac08987030503)))) (q (q (q (w 0x283407e82808dd3 0x23643e681b701da 0x15544fd8a171136 0x26a437488f90712) (w 0x21c2374c9e109e2 0x252428a86e3170a 0x388c1848b671386 0x43c08a86570f22)) (q (w 0x1d7618489488e4b 0x1ba618686e913bd 0x14543838fd90989 0x118422c8d2a8ee3) (w 0x27ec68e88f905b2 0x1c14313899313a6 0x185442b8771177e 0x2b5450987ad0f5e))) (q (q (w 0x1b8c43d886f0122 0x277c16a89d303c2 0xcfc1968323061a 0x3b4184894915fe) (w 0x1ba41a088d9036e 0x26a23bec83513c2 0x1f76711879f89e2 0x1f744e1877d1bad)) (q (w 0x236418689df01da 0x1ba64f086e90682 0x232c1f786610f21 0x4ac03b87908efb) (w 0x237c3c847dd89ba 0x204608a810f0cae 0x21c441a83630eb9 0x2ea44e183c90dc6))))))) (q (q (q (q (q (q (w 0x204466d89cd1c46 0x25a472889908ebb 0xf241e884c11386 0x207e06a89cd0da2) (w 0x3efc20984691a55 0xfc42738a0b103e 0x336c3ae865700ee 0x26a43688e571022)) (q (w 0xc344ef86e9008e 0xffc32b84c48dd3 0x7042b185270b1e 0x1c94140475d87e2) (w 0x23e2140c3410cae 0xdac2a285691546 0x1d74675828111b2 0x1e5c4f383f113c2))) (q (q (w 0x34aa140c9b70382 0x2bfc6d083ff02ae 0x1c96076853518b2 0xffc3aec7030989) (w 0x23641a0852702ae 0xd6c38641578e4a 0x207e6d0851507ff 0xf343ae48538382)) (q (w 0x55c4298d2b0a62 0x23e439288d90682 0x27840e086f112fe 0x26dc14089a9008e) (w 0x3b46e988d882af 0x4443c8428181aa 0x1aa40958513019a 0x1e5c1408fe903da)))) (q (q (q (w 0x20420f6cb67096a 0x26a460382818816 0x27840f688f912fe 0x149c0e08e690b1e) (w 0x1c964bf89e083db 0x158c47c89a9008e 0x1c920f6c1ed0aca 0x1a944d488f90a66)) (q (w 0xffa352c8d71aca 0x145429a88d90682 0xffe4f081c11b42 0x26a42b3828109d9) (w 0x1bc41ff88f912fe 0x704352873f13c2 0x131403b86568503 0x125429883cd0826))) (q (q (w 0x55c0f682811a56 0xc344ef86e9136e 0x7b6180805882af 0x1e7c4db415782ae) (w 0xffe02389e08503 0x195e0c1847702fd 0x1a9603180570825 0x350a374c35b1609)) (q (w 0x11ea392c5eb07de 0x1ba223dc3e90ace 0xfa4634475d8682 0x214e11d86448f3f) (w 0x2ec242ac6470fcd 0xd2c5f848678bd6 0xaee0d282bb0582 0x131c6ee8ca30789))))) (q (q (q (q (w 0xbc214434b8db2 0x226602389a2912b 0x2682450c047133d 0x3afc43548a7808e) (w 0x7d42f2859f0d92 0x2dac51a8d5c90d7 0xf742288d84918f 0x17942cf8f7d1662)) (q (w 0xf6e1ed801087bb 0x1dc246bc22f1375 0x20d45df893101aa 0x2d4c042477183c2) (w 0xf4c04248df9b8a 0x232c08a8123082e 0x2162f78cdb07de 0x34fa390c53b0e41))) (q (q (w 0x1afc27284eb0246 0x239636d88e907de 0x25ba48ec3390f5d 0x2adc5d349239276) (w 0x14545c2493183c2 0x6f45c3494f9262 0x25ac6d589ac92a3 0x20d44fe891e92ab)) (q (w 0x1afc52d491f8c3a 0x14e4295801092af 0x25663a08a408a57 0x1a424aec4b71405) (w 0x214e5aa821510a6 0x258632c83f50ae9 0x15c20c867f1aa1 0x167c5db8399051a)))) (q (q (q (w 0x39e17080e680af 0xf12109c2d50425 0xf12146c6bf17f2 0x1be09583d900de) (w 0xd9e1b380a51b31 0x187441a89fd1d75 0x258e3658d8e8733 0xaf60088d470579)) (q (w 0x25961d0826f0419 0x22040fe8a1310e5 0x21ce37887bb1612 0x38f408480270eb5) (w 0x244c17482eb1d3a 0x1f345b18b3905fa 0x21ca4bac2d501d6 0xcd477448738a2a))) (q (q (w 0x1cc43e38e009327 0x1394275854501fa 0x7f4277499b86f2 0x13be7008b4301fa) (w 0x3ac17d848705fd 0x2776493896c890f 0xfac1a084151245 0x14d42988c7f1192)) (q (w 0xb9c4bb89370a4e 0x25bc22588c89247 0x7ec7f48f8301da 0x1b2c78282e71246) (w 0x1d044bb81ad126e 0x239c4ee88d71c7e 0xc3c1bc838912da 0x17220fdc30d0292)))))) (q (q (q (q (q (w 0xc344b68923866a 0x2bcc6e189ae93bb 0x199c156874d13ba 0x25b4380830f127e) (w 0xb541b249dd861a 0xa6465c862a86cb 0x1f44592884b046e 0x1cb427c844108ca)) (q (w 0x1eec11bc70b14d2 0xb541b2888d1136 0x3ac2e0830700b2 0xc3c49f89b303f6) (w 0x2774186896d0de2 0x13e6186896d1246 0x2e4c00f828d0255 0x23bc07685411706))) (q (q (w 0x30e4468860101fa 0xc941988e011686 0x318c18380590666 0xc8c4d980eb0db6) (w 0x18ae72c88d0851b 0x2b0a425c0590666 0x164199828d1872 0x18402f428d860e)) (q (w 0xe404a83c500de 0xe940c5817104d6 0x113414689f90fb2 0x131435d86bf1bb2) (w 0x3b42a08b531726 0xc1c02c833311a2 0x1b1c49f86db0bde 0xc1c425405f8646)))) (q (q (q (w 0x26dc156805f133e 0x17e49f896d1faa 0x9ae07e8e010b91 0xf6c3b7863b1b09) (w 0x9ac1fa841d1a9e 0x1b6c183805909de 0x1cc2135c5e512da 0x1354146c1fd1d86)) (q (w 0xc1c02c8a5f1686 0xf6e2f2859f0db6 0x1642a2828d1685 0xf6c4cf830704d6) (w 0x27e436d859f0bca 0xab41d087d91426 0x25b402f8fd5136e 0x3ed42e4426b927e))) (q (q (w 0x1f6c55b826b135e 0x26dc156805f0742 0x235c49f896d1faa 0xc340a4830f09f2) (w 0x325411b405f83f6 0xd94446889b0f76 0xcd416a80eb0de2 0x2c9427f87a4846f)) (q (w 0x8da135c4651512 0x249c46b828d8b82 0x25621edc1fb00be 0xf6c4a484ef8bd2) (w 0x1724187805f0db6 0x193c1018bc887b7 0x2adc53486131686 0x226c05f860b13f2))))) (q (q (q (q (w 0x231c3ec87db111a 0xab4678836514be 0x54c16a86f101d6 0x6e413140bf866a) (w 0x17946e185b7029e 0x14544a086c90b3e 0x35743868c970c36 0xc1c02c83350de2)) (q (w 0x3a9415c414f91ae 0x284c7008b4305d2 0x223444087cd16c6 0x54c06a80bf029e) (w 0xc1c02c82d5066a 0xf6c07585c10de2 0x7ec02f892711ae 0x224a05fc30f061a))) (q (q (w 0x53e49d861d0ee2 0x3b42c784890ac1 0x27ac2a286cb0a6a 0xd044648e95029e) (w 0x2fc49b81fb1276 0x53e186805f061e 0x1b6c0a784ef12ed 0x53e186805f017e)) (q (w 0x1c6c0fe86470f0d 0xf74435823b1552 0x25bc2cf85e514d6 0x1c040fd86db029e) (w 0x17c18780bf05ce 0x2fc78286f1061a 0x53c493897a829f 0x17e186805f017e)))) (q (q (q (w 0x36c4070843f0781 0x2fe25981c712c6 0x1a642cc8a131a15 0x3543c987eb0f6e) (w 0xb5420084c70792 0x11ac529414f83c2 0x72440c83f3124a 0x54e36d86bf096e)) (q (w 0x2d9c0a9814f1e09 0x2fc4b585ef0a9e 0x25bc363814900be 0x54e4bd830f126e) (w 0x2d8c048866d014d 0x78416a80eb0f9a 0x22a40418d3a814f 0x153c053882f0bae))) (q (q (w 0x21463f896b07d6 0x1504464852d0a7a 0x17c2f7830700b2 0x24dc4bb896f12e6) (w 0x25ec0a98515061e 0xc3c36d8d8882a7 0x54c18385e50b3e 0x1d34520415392f6)) (q (w 0x54c36d85790e02 0x20520a9c5ef00be 0x3b457f41fb8af2 0x78459088c904c7) (w 0x3c144b7897b05aa 0x1094210825d1faa 0x1afc09184ea84bb 0x1b6c47483ef1c22)))))))) (q (q (q (q (q (q (w 0x24dc12e81528573 0x262a12ec05f061e 0x2bec06a88c90a5e 0x25bc5b189fd0f26) (w 0x39ec27d889b1126 0x36e4323867f18fe 0x97449b805f0392 0xb547ea897b12d6)) (q (w 0x2904187830700b2 0xf6e0a985e90db6 0xfac77f8a5310a5 0x31fc1eec6590916) (w 0x23240768da50a5e 0x167c4b781e11642 0x97449b83db0d7e 0xb5402f8fd512f6))) (q (q (w 0x54c2f4830700b2 0x19fc78f43db861e 0x48c4738d13168e 0x139470584eb1a4a) (w 0x23a41f786ab0d7e 0x25ec12e805f0db6 0xc1c02c82d51faa 0xc3c0a985e907b6)) (q (w 0x2fe28180be8247 0x48a0a9c1131935 0x12d46d14123861a 0xe5c2bc89e484bb) (w 0x169c48f43db8e02 0x13ae4fe861d0d8a 0x2f2197c1a9065d 0x363470580830d02)))) (q (q (q (w 0x1e42277c05f0d92 0x98478e40a38146 0x20c18380bd050e 0xc3c364859f0bca) (w 0xf0205ec123072e 0x20c1e9838d0182 0x3060d485ef0cba 0x302130c379046d)) (q (w 0x30609183970292 0xcbc06084ef0179 0x19ec00340bd8352 0x1b2470583071156) (w 0xc3c6c685e50b3e 0x18dc469400780be 0x1c0405e80070116 0x1d32003c12300be))) (q (q (w 0x1b6c2db8a410cf6 0x1b2409183970af2 0x17c6c685e50b3e 0xba43fc87b6817b) (w 0x7bc02c82d5066a 0x3060ec805f0246 0x2f4060830703e9 0x304205ec701061e)) (q (w 0xf541ae40c197f2 0x2f40058d3d07d6 0xc3c36d859f0bca 0x13543e88a3e83df) (w 0x160c311854d0a8e 0xcd416a80eb178e 0x250417288b2850f 0x17c187800703de))))) (q (q (q (q (w 0xb944a040078246 0x7be02f8123061e 0x10c418c80790145 0x14fc24688fe80f3) (w 0x6a4076824500f2 0x1e6469808b0cce 0x1f8441582870c79 0xcec29083a70ba6)) (q (w 0x26fc23e805f00f2 0x48c15681ef1166 0x1e2045c30f1282 0x17c091808b033a) (w 0x1c3a03cc1ef1166 0x1e4003408b911a 0xde411b85c880f3 0xc3c2e0894100f2))) (q (q (w 0x2f203cc7010246 0x19f46c285b7007e 0x36342f2859f0d92 0x1e436489e500be) (w 0xe5c02f8579000e 0x48a003c7010246 0x17c01fc6c907b6 0x2c6411b88e280f3)) (q (w 0x199c1bc830700b2 0x17c18785c100f2 0x172203cc7010246 0xddc0cb81071432) (w 0x17c003807911e2 0xfc4d040078246 0x98201fc00700be 0xfc38085c10cce)))) (q (q (q (w 0x1c49e830700b2 0x1722003c123061e 0x1c04146403f9b56 0x48c333830f127a) (w 0x28e1bc812280f3 0x1e605180790b91 0x24f403c803f1351 0xfe0038123061e)) (q (w 0x16203cc0ed1189 0x148467b40bd81e6 0x3b417588c516c6 0x17a0f7c33501aa) (w 0x1c04091839703f6 0x2592143c66703f7 0x8dc44d89450fc6 0x1c040758e4d1252))) (q (q (w 0x17c18785c1066a 0xa1c01f80070246 0x982003c5c90146 0x255c474403f8e02) (w 0x5b4360887284c3 0x108c0bd80dd18c2 0x23c6a7832f0172 0x44c74283d9093e)) (q (w 0x229446289610bc2 0x24a411b81fd11c6 0xe5c0a486db0b82 0x17a433380070e02) (w 0x65c0c58bf305aa 0xe8414b83a3033e 0xc1c02c833500be 0xc3c09181fb0146)))))) (q (q (q (w 0x10d413d826a811f 0x3a144f5872d1d3a 0x25842f08a13156e 0x251447187d90fb6) (w 0x24a411b808f03fa 0xb5419a86f10096 0x3ac2e0830700b2 0x48c02f8701061e)) (q (w 0x28c2f48667000e 0x19ec44f408f83f6 0x167c6c68dc30bc2 0x7f44a088e312c2) (w 0x16458c8929046e 0x1c0418785c1060e 0x199c003812300be 0x23c0fd80a30bd2))) (q (q (w 0x23e6c48758800f 0x23c41088050e99 0x36346e1805708e2 0xc3c36d86c90b3e) (w 0x48c1cb805f0af2 0x23fa02bc5ef000e 0x15d435f83eb18f2 0x3c6c32381fd0392)) (q (w 0x234c0ce8333157a 0x153c11588f10ebe 0x17c1bc83970292 0x3f544e182ad00b2) (w 0x25040918007138e 0xc3c2f7830700ae 0x11f 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,529872492695226070267557486633),(1,51509734987502575367690101888523583492),(2,4605525852409051265916048618507919395421044740),(3,16711999613),(4,1805979735667294212),(8,119860593524869),(9,9335137994714264338594),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(16,463926290983329833),(17,9076811512392852275335),(22,515044718053547161499015979150),(26,66800826099900788803485832),(27,98967322140813),(30,41543324325933788479234830041705783430),(31,4612190477665108926505),(35,16979533911),(36,108209781791927237704228868),(37,436884902009806879),(41,4464621008333893246993),(43,1121523316177977524),(44,1474612),(47,16711999584),(54,544992186539229225),(55,522459663977790119690865098897),(56,1157564208629350464),(60,92368976281628),(61,114362498031749),(66,136904701567089),(69,1945623765749301308),(70,344407298648360227072717044857660658319505),(71,1121523315438813271),(72,1950086129596571684),(73,41210530509533317509903960959219826808),(77,389300641935207681905832873525591345864708),(80,4422080338314117699579800034803847),(81,16711999551),(83,130870131137938629264220189),(86,16912916604),(94,1220660),(95,9187519002831524389026),(96,9076843046387410665607),(97,262472003489930288054682533909),(98,1932092070642745363),(101,9187478466033005797508),(104,626470203840244957347201654932),(109,4612163435725574111261),(113,968373436358566035),(114,1080985970789310621),(115,1098981675319459987),(117,67),(125,8117513257767505510534),(130,8412679160296561352741),(140,999917328669073543),(141,117658348609669),(145,16711999552),(148,121504424468540),(151,113945870693662265891635229),(152,1032478867289171909012273487901),(153,2150128559605231334346751075393563),(154,1724914395572043808),(159,9334921798841399500947),(161,15369732244),(162,8191250673024489439367),(164,1573027),(167,338961783613217172387650225392602990420009),(169,118211393142943),(170,3467903368067434568560936209709600260613185558),(171,16107708528),(175,544986685759561757),(177,703187724824897537175839735820),(178,15369732277),(179,1139537164662710374),(180,126113435359428612),(186,8892402627796626940069),(187,549499634591449126),(188,129660762420795607546511374),(209,1724935288708972585),(215,132505782591621),(216,1013430876867125393),(225,1085491220019945617),(227,136903963369620),(228,9187550532977523703905),(229,15369732306),(230,1062975421308903557),(231,29318849481636657039179805),(234,544992184458813481),(235,16980418723),(244,2535600816101920712779843510796317),(246,1581108),(247,3407813757328104471107042667806760),(250,810742502202318980),(251,136904097587398),(252,1026915284316102788),(259,702640713217089569),(262,589386673847065438610858665177498918436904),(263,1139542662422372509),(265,34155881083301065054822429),(266,95668787273862),(267,126455515512999),(268,126455112851590),(270,12886237286),(271,3210026231941520678941),(275,74960485176567217224056977),(276,42540427933790804815619321815931297954),(277,436896996973215775),(278,544971292261212189),(279,138555177050236),(280,3726512548007251353608),(281,14905469169393964777511),(284,307041168638452088749129302044),(288,114859759342613973703311405),(289,1720443783642538031),(290,8080394567646874599564),(291,1612356293946564646),(292,1387177408263856148),(293,14094924823110016024614),(294,102266259734690),(295,732894656924153406636907610116),(299,13208364209366475989071),(300,1603336999258267693),(301,9003042556542897758381),(302,134155116716180),(304,1121523315238043798),(305,1679517),(308,918838238302544004),(313,1753254225954763819422961832527388271059811970501207703556),(315,1612345296145604655),(316,15681453008141989330991),(318,15101173941),(319,8191340761509711290518),(320,1080987070233518192),(322,40546241087151246336802813209816236200),(324,549493036447744019),(327,999920074226901139),(328,77380144848956866029953215),(329,131957436039311),(334,9335065932723589333078),(335,7748761916058790362494394700169247),(336,1013431426018992285),(346,277330607695589446404865884176),(347,837766848812695697),(348,1121523315238346920),(349,596753596976872535763031662740),(350,981897979001733253),(351,4501428928088258117663),(352,1085473625552068770),(353,11806208965891655467037),(357,115154353777909426801123369),(358,2150098845719558045365482201071620),(359,17614319690372888063741565640026431525),(360,7932996257091933094033),(363,176477455261727),(364,115465919339359775612452942),(370,4612122915424361062417),(375,37480722203630075017445425),(377,77380587629366377950445736),(385,13245325257006199382081),(389,4612149942519683522601),(393,307041168638461097597651427356),(394,14765072517),(395,8560320695475333660840),(398,139101174472756),(399,15369732311),(417,1711436586065436741),(418,13208377720165357707305),(419,51177428023221085793878941840464576518),(420,1787976885251268612),(421,8117382634685338910854),(422,11363757328498919055401),(424,1139514621721690274),(425,8412719720189254008932),(426,1135012671898681500),(427,544996034964103209),(429,3121273),(430,69218899316263053487014021),(431,8301791526421677801502),(433,13134545706772720951337),(434,15975173135897138208809),(435,23021104151719264446510612640123318574413295747208),(436,4612194981816908365865),(437,1013431975707672733),(438,3210012724991264808980),(442,1441187618040913952),(449,68727597809695),(453,1117018058625130583),(455,5192893615759947253175826592841887),(456,436884901539864605),(457,12886466718),(458,136903292125332),(460,15385147569556373078084),(461,135254830145734),(463,990891434696556676),(473,1157531217173840008),(475,67101286662872519467475079),(476,139103322169525),(477,968361891486400648),(479,9003002006002027700374),(480,887298196832829572),(481,896305396087570564),(482,950348591616016516),(483,124804368744580),(485,178125984538633),(494,623994626140793147030307963048),(497,1335399),(498,66526762246166),(499,1468220762757849094),(507,122060220784775),(508,66527634972710),(510,1035945575865442438),(511,1080932088410931287),(512,136903963328708),(515,6287759922768338561933927166033924),(516,207266331238431),(517,134705074331846),(522,76171182113334439884259496),(526,1108007568822427798),(527,15053020595190753755202),(529,923326993851793540),(531,716158662347989127),(532,932334193106534532),(533,1860048775423770686),(534,14020088513049668362285),(535,986377388634980484),(537,119860593524899),(543,127008023134343),(545,4612235510912603635741),(548,73752924623204366440267917),(549,4612194980714175078429),(551,113945870644100677342052405),(554,138554371768461),(555,508963389520199721),(557,1612345298024800335),(558,14094969865704030462000),(559,9335178530961013309619),(560,8080520668986331078804),(561,495449289687171103),(566,9335151512112632447172),(572,609136323133350497794323972231),(573,8781663607213365256334),(577,1720545488266321942),(579,93695662009124756369096708),(585,114362498449553),(598,549501283858890793),(599,131951395651716),(600,1876131),(606,74357940935342691024519315),(610,14765555860),(613,14765555869),(614,138005085651092),(620,140754200477937),(621,8892375605099149762725),(622,87971467542661),(624,76170591772482037993709729),(627,122060220711062),(629,15385251158945677746236),(630,123709488226454),(635,1022646679243355170146815369257),(638,8892267498363100954760),(640,126035018123768025208995866),(644,107599010140682711730659369),(645,3910993503941543952412),(647,999917325514866823),(648,9482761497892609032257),(658,136903627776207),(661,1013431426018943109),(696,123160269340830),(697,139104933036273),(698,1071984270166769830),(701,1085491220154384544),(702,309519165997544756919495245870),(707,4058675545121031979039),(709,9445746397715199426717),(713,626470504780333200254396809376),(718,756672915240050728),(720,15436906723),(726,1603338098971279396),(727,1139538264443240617),(728,65894242622850078675615876),(729,9482765956958927716392),(732,1062977070777794724),(735,6287809440369762416709180925820934),(740,2039860),(742,1121518367771648162),(744,1400681613432176678),(746,75264524633102767705456808),(747,106389641527148872808505361),(748,134154512736389),(749,74054454800065657444663443),(750,1080995317578129614),(751,1950115266721816584),(752,136903896260767),(753,544992186069401641),(760,207264250576934),(765,981899629007347752),(768,262463237744544753136515039236),(770,128459289270472276380557316),(772,202326246514768),(775,9298244455434923311200),(777,210014909087809),(778,130879428319478576329433129),(779,139104395993293),(780,227054990139423),(789,1139533865456238620),(790,140754468380829),(791,594282856124500891624589729940),(796,76473561187221734990135458),(799,42540407629094653310382290514216239261),(800,1139542654636507164),(801,1135039063399170220),(802,1135037413527748780),(805,123705595445384),(811,7637807818416556556438),(814,127557309071505),(815,1153045214430683343),(816,114362498449543),(817,1441205211434917905),(818,8302025738897511932049),(821,8855193839287182696488),(822,1396163716596441095),(823,544997684231782462),(825,136904567292102),(828,130302598029444),(837,4058747622506614882345),(843,37783433282871452972195881),(845,9076766467044017856577),(847,125909249368228),(849,9224385467181551575197),(850,114362363994247),(860,15100780677),(870,4612194980716926959647),(875,1139547611030364308),(882,15680295474735725805616),(883,15681344921750932439087),(884,68727597793340),(885,1697913689065439254),(890,37783470270965980770877486),(893,32039854985043497856811012),(897,81921736933429),(900,9335137994714264248482),(903,1711436585126035516),(904,309521885785527021147976441885),(905,8264798944243613638743),(906,549499634591768623),(912,9445872506202488275101),(914,1085494518219407493),(915,118208238616711),(924,563012082741026869),(930,15369773275),(933,1153060607593316540),(936,170427859460137),(937,3481897),(938,1787965337157812228),(939,9187541525778134745284),(940,1135026966690889852),(941,1823994134176776196),(942,563016481122983965),(943,139099093852317),(944,76170591592305613681623187),(945,15385147558008749203476),(946,169882935853116),(947,13209264929291949719559),(948,3514653),(949,12952436776),(950,108202661339683947062591529),(951,1008926177124515936),(952,126035128867287808038314025),(953,1769972931565568044),(954,76171440408285519812329668),(955,623995533130310267332200112324),(956,3252503),(958,8855477605105967595652),(959,3350807),(960,122113314174702018139258909),(961,34155954888307702462160927),(962,4295393320),(964,3514655),(965,3547423),(966,135254360244371),(967,67077121941551),(968,131951194325124),(969,11363649242107862130708),(970,1153060607929073883),(971,1966243),(972,609134207402548785087855706262),(974,1337625720956297257),(975,135255031472335),(976,68727597662268),(977,3547433),(979,1139528366354800704),(980,1783483730447679532),(981,262472305979671133941301526556),(982,1819512527466643500),(983,1842030525603495980),(984,14499618272979467206722),(985,20804231206),(988,25636487227),(989,208915598639164),(992,17614238573117501033245926504272347180),(993,1844890602695607746582),(995,3137847),(998,3547447),(999,1139548160517578940),(1001,1878068121400131634),(1002,208915598762076),(1003,136903963402436),(1006,8855157817642694377618),(1009,3547457),(1010,1085494518890553540),(1011,68727597809726),(1012,1153060607592603709),(1015,1153045214430625985),(1017,3252551),(1018,3318087),(1021,3252569),(1022,1153060607929049303),(1023,3318105),(1024,1819512526996881452),(1025,80273342496875),(1027,756685010740740136),(1028,463922443028152367),(1029,13909844948898690900009),(1030,1544796801508032550),(1031,1153045214363123871),(1032,1099010264903377008),(1033,13577312605488510918735),(1035,1026900988382969956),(1036,864771401797632064),(1037,1134987379439861884),(1038,1121530463808921815),(1039,557135585493260425419870380092),(1040,1139538264443338957),(1041,1080969473349263401),(1042,14094708648676084400150),(1044,13614134027244725207072),(1045,3514721),(1046,963850593599782998),(1048,1035908187637710950),(1050,3416421),(1051,3449189),(1052,3481957),(1054,279807395833728110513388732462),(1056,118208171507857),(1057,3481959),(1060,277331515939669825596911108140),(1062,1013431976714305617),(1063,1008886589873487968),(1066,131400029118526),(1070,1697919189174059056),(1071,3481969),(1072,68727597793372),(1074,139104395993245),(1075,132506654629974),(1076,8744319703021068714064),(1078,13134568224770857803817),(1082,1153060607928795284),(1086,139102583545977),(1087,544971292261220383),(1089,139103322169540),(1090,132506655137927),(1093,15790975927630359339028),(1095,8264852992934283845665),(1096,1139534411655708806),(1098,7637681711578803675270),(1100,1139537163924217958),(1102,1108009217821393103),(1104,1139533865389334624),(1105,1134992872366907445),(1107,1139536064412590180),(1110,51177427936563469212387987540404125700),(1115,544971291791450129),(1120,9150242659781671919703),(1121,123709890871459),(1125,15503909011),(1126,51177427936563469212387987541813526534),(1131,138555176222816),(1135,1098999265894645873),(1136,136904566931604),(1138,616566683673625959525132861584),(1140,1121523315976626344),(1141,557140423225622190197937512569),(1147,1711436585125814331),(1151,1026940575633997924),(1153,132506252222621),(1154,113810326331526),(1155,1387177408666705956),(1156,68010121102126211715170406),(1157,1153054010859290769),(1158,1013431426019033128),(1159,83021248503839),(1160,1117012568181407864),(1161,170430141087763),(1163,1008898683628609576),(1165,1117010363385913439),(1166,123617277219031559224901678),(1170,74357793388417197140459718),(1173,1117016417478754424),(1174,1657386790648406055),(1175,108210888628097960200814670),(1176,15385575404921151725609),(1177,11806776448033617313821),(1178,11806479192864413949969),(1181,4612194980714644938793),(1187,3800484180133484503048),(1191,15385147562956551528489),(1192,7674714809115379597445),(1193,11363865441278456381481),(1194,623986464415239727803475075113),(1197,1044962121102794887),(1198,14161297545),(1199,1333088032240345093),(1200,8892375605649576943782),(1201,136903963369668),(1203,139102986625172),(1204,544994935452770372),(1210,1072088114281993257530836820006),(1215,68725315641375),(1217,633901773896676373164203933900),(1218,70126147096801536703266948),(1219,633901773675297423283572678804),(1220,8523125425466923597956),(1221,1121523315573915796),(1222,227056332455986),(1223,170430141210655),(1224,66524480446484),(1225,4612122918174616723509),(1226,544971293200973856),(1228,1116972980930379896),(1229,74356870952116170133086261),(1230,15369633961),(1235,208924121587804),(1242,1612398075388420194),(1248,210013029621791),(1253,1720437186371239983),(1258,25636356155),(1260,59847953106111429574983815),(1267,139103322169537),(1268,1008923977161056320),(1269,210015110283326),(1270,210015110283295),(1271,4612077867331848757265),(1272,210013029818430),(1273,1445724208050700348),(1274,34156213174253781957345348),(1275,980559736458885338501034229801),(1276,3383607),(1277,210015110307871),(1278,3416445),(1279,14056855885013754445856),(1280,132506252263593),(1281,116009349562505),(1282,1878069770869030957),(1283,188572552904726),(1286,170428463489046),(1287,1396163717401845791),(1289,3383679),(1290,1085495067304034440),(1291,4612122919272450531357),(1292,4611978786491584479254),(1293,134154512662661),(1294,14094344325),(1295,1116980128896811128),(1296,37783433377478385121067088),(1297,8053588008),(1298,206724830396456),(1299,1135030259722166359),(1300,12147228712),(1301,869299742987010207),(1302,1044962121035686024),(1303,132506722082952),(1304,14765670581),(1305,76473708666543750399918110),(1307,106113677393950),(1308,936835043887792261),(1309,1153054010859307228),(1312,140754200477928),(1313,8053489704),(1314,762603103169222970812085280774),(1315,130857387729111),(1316,15348127970173423058976),(1317,7932847631706153353351),(1319,279252316505538580),(1320,1049444273005002792),(1321,127557309087879),(1322,9003074083391570215081),(1323,74357203016031898994720918),(1324,15827743316089871400992),(1325,127008023134358),(1328,1108009217821393055),(1329,134155519803597),(1330,14765711541),(1331,210014908956737),(1332,210015110283329),(1334,1000371008327802053104945807404),(1335,88521222651934),(1336,114362498449541),(1338,2535600815799799983376625553621052),(1339,86865713889310),(1341,140752589668557),(1342,1153054010859290784),(1343,169328347742228),(1344,563000535318659101),(1345,92368976379944),(1346,8302025743298779676831),(1347,34156213174254881468891184),(1348,33854018585804027250196524),(1349,136349442048052),(1350,140752589529248),(1351,1860048775423967273),(1354,1657386792192180272),(1355,262470492037476332793191841836),(1356,968383332164452484),(1357,122060220211335),(1358,9445872513898734166197),(1359,1720513060794449982),(1360,544971293066526751),(1361,68727597678623),(1362,92368977051688),(1363,127008694296791),(1365,117653515960360),(1366,11806880083053258440752),(1367,1720437186975481918),(1368,139102315061396),(1369,756693250768879644),(1370,127557107761288),(1371,3416373),(1372,1153060607593439420),(1373,16711868551),(1374,4058707070319363227680),(1376,1860048775423967294),(1377,88517128732700),(1378,170430141087775),(1380,11806479219254303629329),(1381,2629753),(1382,1135025313731870844),(1383,123709487833223),(1384,1153054010859307201),(1385,123709488152735),(1386,3383655),(1387,4612194981816908029993),(1388,132506252460225),(1389,210013029646387),(1390,132506520838351),(1391,8302034753246812422172),(1392,123153356161064),(1393,72846562295392469364818062),(1394,544997684231667760),(1395,122603936096318),(1396,75566055071188231870718099),(1397,1860047126156558406),(1398,118207634505758),(1399,292766964483670048),(1401,4612194980714980540464),(1402,37783433305389451108974621),(1403,1441205211435073565),(1404,292766964684947476),(1405,1711436584387518493),(1406,8855419053362740609158),(1407,13758603412),(1409,1711436584253612092),(1411,1085495068646211720),(1412,4612100385331260833830),(1414,170428664791078),(1415,262472003526792244406432153644),(1417,4612231013362706186300),(1418,292766964684996640),(1419,4612100385331395133472),(1420,563003284097769503),(1421,16376283269),(1423,170434436251698),(1424,4612122896731656716317),(1425,1008924524165496928),(1427,1441205211434975263),(1428,549490835746865190),(1429,1139547611097530583),(1430,623995533130310267332200071364),(1431,1139543212715417788),(1433,169328817643556),(1434,2535581006945671939854045827956777),(1435,33551491928950896100589612),(1436,170428463489062),(1437,1876115),(1438,1044949475913769093),(1439,10920927384338698674214),(1441,170428664815654),(1442,1337629569381580838),(1443,563003283091013663),(1444,1044962121103302792),(1445,2150190453584401461496005454520324),(1446,19647332235247982129479712),(1447,19647332235247982129446932),(1448,623996741502682518804737032352),(1449,134155183825043),(1453,11806208975237504278545),(1454,117658348167263),(1456,15101288629),(1457,3547445),(1458,1603349094557589572),(1459,1802373),(1462,227055459901462),(1463,9445818463006959730857),(1465,563000535318757408),(1466,10920657160113913782279),(1467,170427859386390),(1469,134154512211989),(1471,9003001988959463194772),(1472,11363649245956354228265),(1473,8117414157133750182035),(1476,963862685744357416),(1479,1135024764445753439),(1481,16980263069),(1483,138555176222760),(1485,563003283292340255),(1486,1396151622169837599),(1487,14020088513050473963612),(1488,135254830145686),(1489,563016481458937918),(1490,11806353092076122742801),(1492,134154848600212),(1493,1720442133703827487),(1495,76473745681695617137934504),(1497,614087781132905173920030982280),(1498,3137895),(1500,3121509),(1501,1040455223410835663),(1502,1108009218089869510),(1504,32039854985043497655459884),(1505,1612350795918393385),(1509,4612194981816907989030),(1510,6198813155830516449320),(1511,210015110225951),(1516,1085491219013312672),(1517,1153060607928934560),(1518,13208332683068834127879),(1519,9445872513900344090685),(1521,9445818456959444705440),(1522,9445746393866908999839),(1523,9445818456958974943392),(1524,9445746396066401747101),(1525,15385147558008749203492),(1529,11806353092076257116189),(1531,1139537163991171100),(1533,616566985794377865346520776836),(1534,14094467253),(1536,89767354301347138382331933),(1537,14430011573),(1539,1013430327111630998),(1540,1396172512890789910),(1541,9150233644884560322601),(1542,1153045214563803169),(1545,1080943079768596521),(1546,66497856797758229383905413),(1548,1085494518890414216),(1549,74357719601440902302277839),(1550,1153045214429700129),(1551,1139516821281816738),(1552,1472735356159115308),(1553,945860547475350514149565907006),(1556,1085494518889906311),(1557,1720443782971269151),(1558,9298194926832661831741),(1559,1134993975838171159),(1561,1720443782971244575),(1564,1396163717603172383),(1565,544971293066518557),(1567,127556637491333),(1568,3210026235790146920468),(1570,1396172512890789919),(1571,269902968640626434001976442908),(1572,7637744768021773295752),(1573,1157564208629153856),(1574,11400551763843016368132),(1575,120960239321221),(1577,31133566336092913367547912),(1578,1612350795918647337),(1579,210013231210558),(1580,15101100189),(1581,1612349146651205673),(1582,11806425149670160670752),(1583,4169428083100581437471),(1584,7932901679850289528979),(1585,170430141284371),(1586,5192923331761572231898180083949609),(1587,65894242622850079749456006),(1589,1612345298024710185),(1590,210014103674911),(1592,936862535100989575),(1593,15101173908),(1594,1098999269451800733),(1595,139102315258013),(1596,16980263117),(1597,9150589481488032718968),(1598,614092616356500735821922615416),(1601,1153045214363574432),(1603,202317723689040),(1604,9150598490336890331256),(1605,968383331761438748),(1606,122060220391559),(1607,1013430876867518624),(1608,29319919527915765226536982),(1609,120960373522613),(1611,1711436585461653564),(1612,1108003719927292039),(1614,1711436584052023325),(1615,1711436585461653596),(1616,9150553421901131186296),(1618,307042983687519092713074475052),(1620,1333156202162733064),(1622,15503966423),(1624,1099008066954502370),(1626,1697913689065660457),(1628,250083535267882063511752671273),(1629,1612345298024325127),(1632,1603340847884836932),(1633,11363433064927097757716),(1634,1612349146650951721),(1635,25636462686),(1638,8560320673483221794948),(1639,68727597678654),(1640,14020088513049668231213),(1641,1441220604597854240),(1643,108312969494662),(1644,210014103412795),(1645,15503909014),(1646,10920981434130827100196),(1647,118207567093831),(1648,1108005919286091926),(1649,118203875909655),(1650,210014103388219),(1651,76171329655755785660235924),(1652,11806208975237504294929),(1653,981902929958592674),(1654,2271899778577775274351287710793772),(1657,981902380337037398),(1658,114362968227976),(1660,4501428928088392564768),(1661,136903627669652),(1662,1396172513494868009),(1664,74961333834901890245099640),(1665,122060220711071),(1666,3800484181232660586504),(1668,1612345298226110505),(1670,1873554076412198953),(1671,1044962121573073032),(1673,1085494518219407496),(1674,1117025213370474616),(1675,1720443784716410942),(1676,11806425149670295044137),(1677,2941239),(1678,14942340134597927993410),(1679,463926290513526825),(1681,968387732627292295),(1682,8228216242957416915008),(1683,13577366650332836921392),(1687,1711436585126060123),(1688,544961945942654984),(1689,14429888645),(1690,127008492937366),(1691,1108003719927685279),(1696,1044957722989609096),(1697,127557309087877),(1698,9003096605238199337156),(1699,121509860581509),(1700,13154820243),(1701,936857587298787463),(1702,626467786025566774630070681732),(1705,108210667235642776568061984),(1707,1396172513696170031),(1709,7674638256168252850309),(1710,14020088513050138124341),(1711,108313439436965),(1712,756683909819277361),(1713,31133566403653505653219348),(1714,140752589545631),(1715,4612194984565821636688),(1717,549707643026093256057979797638),(1718,1153054010859167904),(1720,756692158707171368),(1722,139103322013844),(1723,11806479192864883712017),(1724,940942028867029691635065167925),(1728,14093821435703349223455),(1729,1108009218089869462),(1731,135254360244374),(1732,626472924587516475052981125288),(1733,815243901531111464),(1735,134155184300228),(1736,8449613206687204286623),(1738,13134644792563807584292),(1741,1603340847884836900),(1743,127557309087889),(1744,1013430876330262687),(1747,134155184259205),(1748,170428664791062),(1749,4612194980714980483113),(1750,15101173893),(1751,7464553207370559846349260808912944),(1752,136903963328645),(1753,1008928926910234782),(1754,9150449850655177883796),(1756,1108018014988288207),(1762,14765236357),(1764,11806479192865823432736),(1765,1441205211435016221),(1767,66526762221606),(1769,563016477431799828),(1770,15369650324),(1771,3407993),(1772,1139548160517439645),(1775,139104932995287),(1776,2398355985747843219478),(1777,1697913690206511145),(1778,1153060609606557853),(1783,123709689569415),(1784,16979828869),(1785,1607818055877165076),(1786,711647912471830561),(1787,1108003719927685270),(1789,134154513129620),(1790,87421241950353),(1791,1720443784716410974),(1792,170428664815638),(1793,1139547610023608468),(1794,716158662347915399),(1798,2531449),(1799,13577312604387119996969),(1801,17614340000011127101951973209923690502),(1802,237502900961340),(1804,136904097587350),(1805,4612230989720588640285),(1807,2433145),(1808,210562315501599),(1809,15369691284),(1810,1108007568553951367),(1811,136904097587335),(1812,1135030266232430748),(1813,28412044382406501225152534),(1815,8892344050210917433480),(1821,262474118076930293647676858374),(1822,1819512527936544812),(1823,17181909223),(1825,9002956932617996050484),(1826,197366699671590),(1828,1035947774888738918),(1829,238047623168022),(1831,169328817643540),(1833,11363487112521276694548),(1834,1044962120297414791),(1835,16980304077),(1836,16980304029),(1841,16710533160),(1842,118209647952019),(1845,2547833),(1847,175926223011888),(1852,544971292596756509),(1855,74962293160180313788874872),(1856,127008694263967),(1858,981897982156013608),(1862,2941237),(1864,6198808639032118452264),(1865,1008892638194090080),(1867,68010268698575905854128144),(1868,1085476375002161288),(1869,981897982155915292),(1870,11363649248705133297709),(1874,1720442135448633391),(1883,9150598493085333971064),(1890,139104395993248),(1892,13577312605488510509093),(1893,60479716868155),(1894,1612350795918622767),(1897,1013431426018943123),(1898,1720442132025958439),(1899,74962182511230070920511590),(1900,132506520756388),(1903,8560325195776425787526),(1904,589385676195812714953657517110199597547526),(1905,1112516666678870180),(1907,279808000481105357465559973932),(1908,4612122918174616723516),(1911,11806425167262682431505),(1915,486445391383273513),(1918,140754200477925),(1919,132506654990502),(1921,851279296895164548),(1923,1153054011261837488),(1924,136349240860792),(1925,1860048775423967270),(1927,544992185599664169),(1930,77380144848956864553672879),(1931,28412155116929533650141204),(1932,3468280653922062196768),(1933,423374103127572512),(1936,1044962120431427623),(1938,262470492037476332793661743148),(1941,4169428083101185515561),(1946,1153045214430208095),(1950,73753035317191151109456005),(1951,123155302629472),(1952,292766964685078548),(1954,68010121075103512023670824),(1959,4169428079253096144927),(1961,15348154993969874845734),(1962,1724926490199891999),(1963,123709689569413),(1966,4169428086951154032693),(1972,1153060608063275196),(1973,170434436276277),(1974,1139547611433074913),(1975,633901773675297423283573186764),(1978,1139532215585407016),(1980,16979828883),(1984,8117414157133615865989),(1985,15504023716),(1986,512564606734553706001419346056),(1988,1139547059999326328),(1989,1139548711078707320),(1991,139103053660188),(1992,14905446626656480772125),(1993,1387141674538803220),(1996,507587455961990950708201242668),(1997,1071984270166507655),(2002,7674732831760427630725),(2009,262463237855265752723526688774),(2010,1387164214594281513),(2012,8781695141206178521223),(2013,124825391359385098214801449),(2014,11363649242107862032389),(2015,16980336836),(2017,11474338740137854574621),(2018,169337475473461),(2021,3800484176834949619741),(2024,130879429445378483172057129),(2026,139104932995303),(2031,1153045214430617793),(2034,26296534892061089111187473),(2035,9445818456958437687455),(2036,9003001988959463268500)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2693693 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1afc6cf835309c9 0x23a41f782b911ca 0x271c7ea808f1342 0x1b6c2f7830700ae) (w 0x1c02f8579061e 0x3f405f841c80af 0x155459387d916da 0x52436d85e111e2)) (q (w 0xab402b805f072e 0x1c4e38fd51386 0x23e18789410246 0x10bc32381fd1f35) (w 0xccc0708abd1e36 0xf4c46984c7033a 0x3efc3af852d00b2 0x17bc18388f1096a))) (q (q (w 0x23c4d0854f0456 0x1b1c7ea89c3055a 0xe5c0a489c71282 0x48c1bc8007061e) (w 0x2cb2047c05700be 0xf4425a8d890baa 0x1b6c18386c9084a 0x17942cf8057061e)) (q (w 0x11fc1674057811e 0x20f434c86770b56 0x217c62b8a6713aa 0x19443278a13106a) (w 0x1f643ed87df0c1a 0xab407583a5157a 0x44d4408f86f2 0x12d40a74001927a)))) (q (q (q (w 0x15c02f8f8f1d36 0x17bc18380590d96 0xf3424c841a8173 0x81c0418a2d0172) (w 0x2e62f7812300be 0x2e45c980ed01a1 0x32e404783230316 0x168c02f82ad0426)) (q (w 0x48c1bc857300ae 0x1b6c183805905aa 0x5c23581c88173 0x237c35f83cd1316) (w 0x2e4c26580ed04ba 0x1b2c2f7805f0a82 0x1d6c4ea8a6c817f 0x35c3ec804d1426))) (q (q (w 0x2bbc6f081e703ca 0xccc0e78f170746 0x2fc46280d1833a 0x17c07580b9128a) (w 0xb540918379061e 0x2e602b830700b2 0xc8c35d81b50119 0x15045c980ed1826)) (q (w 0x190446c822b0096 0x2e44a481e1039e 0x168c187805f0a9e 0x48c1bc85730d96) (w 0x1b6c183805905aa 0x214408408d80ae 0x164046800104c2 0x17c1878573060e))))) (q (q (q (q (w 0x1b6c36580570246 0x2bfc1ee87588003 0x73c46e80ed04ba 0x168c091805f0146) (w 0x78416a85ef0d96 0x253402b80ad00b2 0x1d34003830f0002 0x17c2bc8e3f0002)) (q (w 0xf0a000c123072e 0x350a003c52b1da6 0x37bc63340579eae 0x16c202fc4950912) (w 0x5d46af40858022 0x3a444a6408d81ce 0xcec46740a3926e 0x97c04c40b992d6))) (q (q (w 0x2bf205fc0bb016a 0x212091c01b002e 0xc9471d4085802e 0x14b429e8122829f) (w 0x144c06483c082db 0x48a064c4c31b4e 0x10dc33b4175892a 0x574175417b90da)) (q (w 0xcec16a80db0f76 0x72c63c898282bb 0x1fd41288e3c8393 0x24bc68b8d9b0ce2) (w 0x116c509883710be 0x288444088871112 0x1924181859b193e 0x1620fdc6f10c3a)))) (q (q (q (w 0x149c3eb4207860a 0x97e39b8794846f 0x2862130c53516a5 0x81466e426b86f2) (w 0x3b7c0058ccc850f 0x41ca8a03060e 0xa3659d83d10bf2 0x141c49f89330311)) (q (w 0x5c48687db0a06 0x18402e88e3156e 0x3104175844508ce 0xc5c462841b082e) (w 0x3b403b833505aa 0x3545528a8301e6 0x24042fc83d1051a 0x1bcc3e040f3899e))) (q (q (w 0x1c3431386290b06 0x7bc0ce8521193a 0x3b446289451272 0x2d8c44687bf1056) (w 0x62606a833505d6 0x62449f82371bdd 0x2a9403b841b08fa 0xbac3db89f91aae)) (q (w 0x44a180d5066a 0x2b244a4418985aa 0x7be25184a1114a 0x3b7a11bc6dd1779) (w 0x158c74242b987a6 0xe5c3708a22859f 0x1b4401e84c68607 0x3a1201ec6fd0a5a)))))) (q (q (q (q (q (w 0xd7c4078bd91fce 0xff2182c39711c6 0x1b743cf4145828a 0x14b42128f6e860f) (w 0x11141f886608633 0x12cc67384c3154a 0x1574551432f879a 0x24f42ce830506a7)) (q (w 0xc16181894b0e8e 0x185c53d8ae71299 0x238c181894b0712 0xc143a384a117ca) (w 0xd7c1678a3a86bf 0xb3e1828747121a 0xc1416781c117cd 0x13c449e42cf8e8e))) (q (q (w 0xd7e181894b060b 0x1621c6c305127d 0x2a7438f89671f8a 0x1bbc2d986d1127a) (w 0x27ac397894d0b3a 0xc0c4a58667072e 0x21bc509887b16c6 0x14541ecc3890743)) (q (w 0xf6e167893f0aaa 0x16a401584370df5 0x64430d85830b56 0x150436888c50452) (w 0x253437786990b66 0x27ac3978c570742 0xe5c48089451272 0x155424584590cce)))) (q (q (q (w 0x21bc5098871106a 0x24fc37188791056 0xe24181894b059e 0x2b744a086e307b6) (w 0xb3c49f84f1127a 0x54a1d0c3031296 0x238c18283db87d2 0xb3c49f83a107bb)) (q (w 0x201a1d0c3031296 0x336c4658431822a 0x15541ec86e2886f 0xc0c4a582cf127e) (w 0x3dd4551894c87b3 0xe84181894b07b2 0xf66167893f0aaa 0x1dc09d80d3100d))) (q (q (w 0x4ac74286ad0d5e 0x3b46b883cd16fe 0x116e4808b670996 0x118412283590129) (w 0x32204ac425034a 0x3a1437e856d191a 0x24f42598e5712ce 0x25342ce8f750da2)) (q (w 0x27f457d41a59202 0x116c37188c510e2 0x238c0d2876b0356 0xc0c4a583a107b2) (w 0x9221acc2cf127e 0xd6c57d447f81aa 0xf6447181a50ed6 0x24fc181894b0742))))) (q (q (q (q (w 0x14bc74242cf859e 0xd6416788c504c6 0x155455142cf8742 0x14bc22d88e306b3) (w 0x6dc181894b1d0a 0x252a1d0c0ed15fe 0xf742aa83031546 0xe86181894b0742)) (q (w 0x1dac66d81e91285 0xb3c4a489390226 0x252c18283031296 0xe8446285210606) (w 0x25045418e2283d3 0xd7c1c486cd142e 0x14840f488e30aaa 0xb3c4a483a1118a))) (q (q (w 0x252c5d1894283d3 0x33d2182c9490606 0x336c6f78e8500aa 0xe241828aa71776) (w 0xb3c56783f111c6 0xc1625981e9127e 0x5bc403813d1d09 0xc8c4628b67191e)) (q (w 0x2184374875d0a2a 0x388c02c89410c3a 0x704552830118e6 0x252c1678949060a) (w 0x4f60f4893f0606 0x238c3ae86a31189 0x131c4bf861d0d52 0x50c25a80591282)))) (q (q (q (w 0x24347428b67073e 0x2524181894b1202 0x31cc09e893d059e 0xc060f4893f154a) (w 0x25fc1a0881f11c5 0x1bc4181894b00b2 0x4f449e81e9127e 0xd7e1cb8a28860b)) (q (w 0x231447185351b41 0xd7c02c830512fe 0x70409e893d0602 0x238a180c1e9127e) (w 0x284c28a8bcf1b42 0x2504438886f0732 0x104c1e483d10dc6 0xb3c4a4848907da))) (q (q (w 0x4f449e83031296 0x1dc0f4893f0382 0x11fc3c243058602 0x116c08888c50256) (w 0x2d8c5098bcf11c6 0x2434371887b10de 0x7041808077060a 0x24fc181894b072e)) (q (w 0x4f609e893d03d2 0x1cfc32f87fd1d09 0x167449e8e570a66 0x4f44a683031296) (w 0x24f4552896683d3 0x252c09e894d0b3a 0x384c54143018606 0x17c414f8aaf0ca2))))))) (q (q (q (q (q (q (w 0xc04021838918da 0x69447185551382 0x7a449f89451272 0x21c441a894d12ce) (w 0x2504371886f1426 0x4f42ce893d063e 0xc0c4a582cf1292 0xfdc3038d40834b)) (q (w 0xb3c1f4843700ee 0x252c09e859d127a 0x69455283018606 0x1b4418f8da712ce) (w 0x167449e84b3129a 0x696181894b027a 0x250a182c11709cd 0x1b8c21b886f1582))) (q (q (w 0x238c1e985550712 0x252455283db0992 0x24f425986d1059e 0x24fc181894b0b3a) (w 0x25340d28f7503d2 0xfa469141e9827a 0x2c18083d1059f 0x25340d28f7503d2)) (q (w 0x252c09e859d127a 0x3b242d5413d8606 0x2e0c40341a58c42 0x3dc5e641e99f02) (w 0xd7e12e8f448603 0x24fc0d6890d0af5 0x2f641bc89368743 0x15142b28e85199e)))) (q (q (q (w 0x6b4762894d0742 0xf4418b43a1927e 0x1b542cf8cb0862f 0xf6630d861d1282) (w 0xf7609e83e5126d 0x2c4c1e481290989 0x24dc36c8059066a 0x1b444a6861d027a)) (q (w 0xcd438186d51282 0x1b4436c894d00b2 0xf72094c13d126e 0x3f425984e50a8a) (w 0x31c21843dd9b0e 0xf9625984c71b4e 0xfdc2fd807b100d 0x24fc77788a5021e))) (q (q (w 0xf947ba85330a5a 0x253409484e31596 0x1b7c4a186490fce 0x4f449b83dd06f2) (w 0x139c2a2866e8253 0x1b7c1bc89430252 0x4a609e893707ba 0x3dd43f8845907cd)) (q (w 0x327c0d2894d0ee6 0x362a1eec515128a 0x17e4711841700aa 0x3b2c1ee894107a2) (w 0xbfc02885c70412 0x216402c889b0f9a 0x1a6c55788811066 0x24dc1bc8b6d1336))))) (q (q (q (q (w 0x7dc2a284b3099e 0x4f436e8d8701fa 0x252c00089430c92 0x162028c3df0252) (w 0x266c02882099462 0x436e89430c92 0x24dc1ef81291296 0x2092028c4b3027a)) (q (w 0x21ec43787cd1426 0x3e402c412986f2 0x1c04051833501f3 0x44a143dd926e) (w 0xf964a487490c92 0x10942bc80ed065d 0xcbe36584b31bf6 0x1742ff80b70cd5))) (q (q (w 0x1114209841b07fa 0x37ec26284b71406 0xc0c49b80011202 0xa5c1e686cb0842) (w 0x2d8c30e808a8863 0x10c2ff83471292 0x2242188aa50312 0xe8c1d3816304e2)) (q (w 0x1d8c44587db0ed2 0xf3419a89451272 0xc0c49b80f31282 0x24f413188c50a42) (w 0x1f6c27589488113 0x10c420d83a70bfe 0x12dc5018453088a 0x22406a8dfb098a)))) (q (q (q (w 0x240407983cd1282 0xc0c49b83350d96 0x35c40374089927a 0x14fc15e8dfb16a6) (w 0x238c46288a501da 0x62c0cb819d033e 0x24043658e630112 0x10841818937129a)) (q (w 0xd1a037c32f084a 0xe8c1d382710eca 0x14840ce87630fb6 0x3cc02188c51282) (w 0x2a0c1ee8aa501da 0x24dc4a689451272 0x238a044c0d50606 0x37dc742856d1632))) (q (q (w 0x12cc5528e25022a 0xf6c742408b9506 0x1b7404540f38bc2 0x24dc0378089127a) (w 0x238a044c94d0606 0xc0c49b819701e6 0x3ce2b78e848117 0x33c25e41638a06)) (q (w 0x389c0fb880719d6 0x1b2c36e89011c32 0x201c191808c819f 0x2c6402a8b1700b2) (w 0x149423a841906fa 0x3a1467588e31bee 0x17fc067850302c6 0x25042d081fb1292)))))) (q (q (q (q (q (w 0x71c28a8e2307a6 0x22c36584b319f6 0x24044a284cf0dba 0x24dc0008943129a) (w 0x22e044806f0606 0x2362bc8d710ae1 0x17641e98a030825 0x2404046800d801a)) (q (w 0x236234846f0d96 0x3636589010019 0x2404264895d0825 0x224c12540cf8d96) (w 0x7f44a48399107e 0x1dc20c80650bfe 0x19cc4a084770a8a 0x44a1846908de))) (q (q (w 0x626170805882c7 0x15c43b0899300b1 0x33c1e48163100e 0x24dc4a6808d001a) (w 0x22c49e80890606 0x11bc2bc85430a2a 0x1bc2818e8508d2 0x17fc39c8948801b)) (q (w 0x250c4808a030832 0x11bc18189370002 0x1b2c26384b708d2 0x398c26384b51d0a) (w 0x1bc4a686cb001a 0x2c64731400d8112 0x236181893711c6 0x222415488f7152d)))) (q (q (q (w 0x20fc41c83a71aa6 0x18742758cc10fb6 0x122c2ff8a52819f 0x250422c80cf1292) (w 0xf241e88e8507da 0x131412e8b53100e 0x24dc4a289391b8a 0x44a1806f0606)) (q (w 0x147428b85150112 0x25343658521118a 0x24dc19a8e62819f 0x33e4a680cf0606) (w 0x3a1418a803906cd 0x131412e880703d2 0x2294173828f084e 0x33c0c5819f1cc6))) (q (q (w 0x145429088c50d96 0x2340378303126e 0x264c4a68089001a 0x24dc4a6808b127a) (w 0x363708a430606 0x336a037c04713b5 0xbdc02c4089822a 0x33e07a8058811b)) (q (w 0x16206fc0df00b1 0xbd402c40ef81de 0x58e369805881eb 0x1620f4c6d900b1) (w 0xd3c02c41f785be 0x7ce0f9805883f7 0x7d2125c2e70621 0xb9c1aa41f585ce))))) (q (q (q (q (w 0xa3e1b0805884e3 0x16216fcbfd00b1 0xd4402c42e19806 0xbde63b805885eb) (w 0x162071c0e300b1 0x287402c4311873e 0xcbe6c58058862b 0x1620b2c16500b1)) (q (w 0xee402c43479cca 0xd461738984869f 0x1621aacd3300b1 0x3ec02c436194ca) (w 0xd9e316805881f7 0x2eba1cfc2e71a99 0x73402c43a785ce 0xee61738bfa839b))) (q (q (w 0x36d2107c20f00b1 0x324c02c442585ce 0x10c61738f02884f 0xda23fcd4900b1) (w 0xb9c224403785ce 0xa1617382848893 0x16224fcb6100b1 0xb9c20a40ad815a)) (q (w 0x89e1738226882b 0x162073c0e700b1 0x9f402c434b8696 0x16663a805884fb) (w 0x24ba173c2e7062d 0x117218bc59b0c92 0x21dc42f886f1426 0xdfc1c287ac88bb)))) (q (q (q (w 0x243ad877b0216 0x14bc29f81228013 0x19245a2822286ff 0x12f639f8874870b) (w 0x138e62e87630fb5 0x2320bac48902e9 0x51a0fbc1f703f6 0x153c78541478a0e)) (q (w 0x13be194891c83f7 0x13e61f78a710ef9 0x13ee28184451221 0x13fe29089ff15f5) (w 0x1afc07884310b79 0x5d2218c4c3098a 0x207228ecc4f177a 0x199c09145258d96))) (q (q (w 0x9ac4b8452b9212 0x28ec2c787470316 0x9ae55385630942 0xe2464580e511e5) (w 0x21ec3e68a0d0eba 0x9ac4e6861d0dc6 0x3ec01e80fd13a2 0x12cc0118bbd083a)) (q (w 0x17344e7831f137a 0x3ee55385631242 0x3241f8811509cd 0x3ec35386b1098e) (w 0x12cc55385631242 0x25c44f389d08193 0x191c37181290fce 0x16c479847b0712)))))))) (q (q (q (q (q (q (q (w 0x131c0638831159e 0x273c07e8c4f0d4e 0x12245dd889d07d2 0x3ee259830709da) (w 0x25c447981b31509 0x6ce5068e010712 0x15142b48aa311e5 0x39ac0d980fd1742)) (q (w 0x109c72b89d1092a 0x12cc53186a7079a 0x3ec064852a8367 0x10040d989ce8193) (w 0x3ee25980c9079a 0x31c20980550f21 0x1f9466d83ef0a3a 0x31cc53186a701f6))) (q (q (w 0x12cc0648495079a 0xfc46a58d868193 0x3841f183c281f7 0xf8c21141b396ce) (w 0x1a9c07d8b6701c2 0x12541e68c7314c6 0xc5a07dc0c90966 0x21bc3d88ad50fe2)) (q (w 0x25a4371860b0c3e 0x5a135c55f0ab2 0x109e1f884ed180e 0x2804292811d1765) (w 0x6cc3c883c11b0e 0x170418f84b30046 0xf8c0708b6701f6 0x454213411d8192)))) (q (q (q (w 0x47435384c30782 0x12cc5b380e107c6 0xf0208ec0fb0192 0x13141e980c907c6) (w 0x47426386a70046 0x144a011c0fb0966 0x6c2b1841d019a 0x1a9c354889d0046)) (q (w 0x12cc07d811d098e 0x1b8c3b188708047 0xf9c63540c98682 0x1d1c1628b6e819b) (w 0x273430e886081f7 0x4764e889cf137a 0x149c00d810f09d9 0x30820d9c0230a62))) (q (q (w 0x217c18b87b9034a 0x222456a8a13106e 0x327c38a8881110e 0x69637886490b36) (w 0x37542098a9b1209 0x278c0d289c507a2 0x12cc26789d713be 0x22520d2c4590f2e)) (q (w 0x3754162c4131536 0xb1218bc4b307a2 0xe0c47842c58982 0x55c4bb4383938e) (w 0x25a4094861d083b 0x9ac33744958dc6 0x125447e89e10712 0x3ac26781a50706))))) (q (q (q (q (w 0x13241e48797062e 0x191c08e84b30816 0x1e44567805b08f6 0xc5c16284c907a6) (w 0x159c5dd80fd0816 0x5d4675830709da 0x145425987970246 0x8c29885270a66)) (q (w 0xe2442a411d8366 0x2b3c02d88f308f6 0xb1426483d31062 0x14cc4e889cf1242) (w 0x149425081b30046 0x102c5dd84ed023a 0x16e25983e90ace 0x12cc1628a1b0851))) (q (q (w 0xfdc1f183e90816 0x6cc011856700b6 0xb8202dc11d0942 0x21c44fe870d0682) (w 0x3a6c1e086f10dc6 0x5c46180110eb2 0x474292805b1256 0x149c29885350366)) (q (w 0x8e01185150a66 0x16e294853719d5 0x3db208ecfc31685 0x31aa0d2c3a70bea) (w 0x6ce56a82f90d42 0x9ae43d886f0f9a 0xd043718beb10e1 0x9ae102826a858b)))) (q (q (q (w 0xc1e101810305f9 0xc5e1e786331a89 0xe0e16a83331bc1 0xe5401d826703e9) (w 0x1acc35a8ee30eae 0xe561bc84568077 0x1cdc3a089551351 0x26b4185899e87d3)) (q (w 0x44d187350e82 0x24f4186896b0dda 0x115e185893c8817 0x11ee22b803f1279) (w 0xdec1b985170af9 0x117422786e90f42 0x11ec19a82ad0dc6 0x115c4d180011356))) (q (q (w 0x25aa1b9c93d12fa 0xc344b5445783da 0x233c39089ac88f7 0x12561918333066a) (w 0x144e55b89fd02b9 0x96111802506c5 0x1ef462687531072 0x3bdc30d84951f6a)) (q (w 0x24f408283e9040a 0xe5c4d080011346 0x26ac2e489ab061e 0x26aa082c9ab08f6) (w 0x391412343e9861a 0x12561bc81770d3a 0x1f240bb8843048d 0xde45a186490a2f)))))) (q (q (q (q (q (w 0x8140d289a90a3b 0x69600089a3127a 0x2bbc59485151839 0xcd41bc86f11612) (w 0x172416a81a5135a 0x24f400089a3040a 0xde40bb41a592d6 0x1bc43248177840a)) (q (w 0x1cdc3a089ad1352 0x24f41f4896b034a 0x26ac08280011346 0x26aa082c9ab061e) (w 0x64427f41a5861e 0xd8c014804887d3 0x102a024c2d50f26 0x1244d085f5074e))) (q (q (w 0x2adc41a87531086 0x14743e287c91352 0x44d182051686 0x1b440d2893d1356) (w 0x14961b8876c8817 0x267c20583731359 0x233a082c1a5020a 0x4142e441a5833a)) (q (w 0x145c67e41059356 0x41423d4373840a 0x92446741059356 0x190a205c0d501da) (w 0x124405f447b8e32 0xb7408545178842 0x9ac58682ff009e 0x1ea45448779040a)))) (q (q (q (w 0x14a61bc887b0f9a 0x2f0a295c0ed1ba9 0x1fd422c89a307ce 0x7647c8816d1f06) (w 0xbb472789ad0086 0x233c06a840b105a 0x14ac6ea81cb1636 0x2cec36a82d5134a)) (q (w 0x11f44fb45378cce 0x13c1f384130fe6 0x173c5bb855307be 0x19241028a8f0f72) (w 0x33ca027ca1315aa 0x105c20d844507d6 0x13c4d185e705ce 0x1d4429b84b51406))) (q (q (w 0x1f3449e8915134a 0x21bc56a887b16c6 0xf44371887710be 0xecc125404f9676) (w 0x16f413680408767 0x28ac12541f183e2 0x1d3c6ba874884db 0x1b8c10286ea8a6f)) (q (w 0x203426f45479132 0x273c4dc854f040a 0x12ac25e85471356 0xabc59a44bd8966) (w 0x26ac4e788bb13c6 0x291446a454793ae 0x2ddc0488203040a 0x15365b187cd05aa))))) (q (q (q (q (w 0x21ec43889fd134e 0x76425e85470dc6 0x93409c80970082 0xec41d782951ab6) (w 0x4f40ab81ab030a 0x3f408d826d0a6e 0x104c1ef80eb0766 0x13c44d840418966)) (q (w 0x8140db858b1346 0x27f44d38b770a9a 0x1b8c43d88710f9a 0x138204bc4b301d6) (w 0x25c07e812b0382 0x76401b89510a8e 0x12d407586430b7a 0x1b5435f81f10a2a))) (q (q (w 0x13c45040978966 0xc127404f808e 0xe043cd89130cda 0xdcc0fd85d1070e) (w 0x192410282d50a9e 0x275c4d589cf1372 0x55c04b8891009e 0x10400f83df027a)) (q (w 0x1afc0f884b30432 0xf0c0a185150daa 0x11bc23983ed120a 0x179c210841308e2) (w 0x267420d85f90bee 0x12c41e88b3b1406 0x13e1028b148083 0x106c2fc80410495)))) (q (q (q (w 0x2cec501899d07a2 0x11ec04640418962 0x7c402081f3039a 0xfb448283c30286) (w 0x1afc36186d50842 0x280c20d85f70826 0x1061e88b3b0962 0x25e446d8c01050d)) (q (w 0x25e4e7894b13be 0xa041438c2d18b9 0x1f8c3d189e9071a 0x76404b86e310f6) (w 0x2b42de818b03da 0x14fc29e84510256 0x1b540b280bd04fa 0x17dc2fc899d0d7e))) (q (q (w 0xff403084b5010a 0x106c2f384b30082 0x12c450183d10826 0x2b5466240979676) (w 0x151c32486e310de 0x12cc075824b027a 0x274416289ce8237 0x145420e811b11aa)) (q (w 0xe5c125411b83b2 0x96c05b811b030b 0x14f422885bd03ea 0xf7c2fb85f90a7e) (w 0x12cc1fe805d06ba 0xf44209841b0bce 0x25c22484b11406 0x12d402080850daa))))))) (q (q (q (q (q (q (w 0x2de4ce86bf1676 0x46e48982770005 0x2374102826b0656 0x21ec3e689ad13a2) (w 0x7360ef886f15aa 0x2354102811b04d5 0x734205832d0682 0xb5453f81df131a)) (q (w 0x354255824b027a 0x21ec5b187cd0966 0x1b8c4c8886f15aa 0x2d42a3411b81aa) (w 0x393a05ac0eb0382 0x1484387888d16c6 0x278c1a080b51372 0x46c4a5897911b6))) (q (q (w 0x186c31d8185083a 0x50c14284cb01aa 0x17404b8449016e 0xf7c020808507fa) (w 0x104c2fc85f70bce 0xf4436a899d0836 0x280c25984b50d7e 0x31aa020cb3b0962)) (q (w 0x1d8c57a883f0d32 0x25e290834105aa 0x25a05ac19d09c5 0x359c30d85bd03b2) (w 0x236c4e789df0a42 0x17dc4a589e31372 0x35407883510bf2 0x11f435f83d10daa)))) (q (q (q (w 0x12d4258804100be 0x11142a140979676 0x154452c888a816f 0xd0450f88fb0322) (w 0x3b3437a411b8a42 0x1d8c57a883f0d32 0x616290834105aa 0x2d629083410169)) (q (w 0xf842de81d90309 0x273c6b380970c36 0x236c4ef85210bce 0x17e42fb89e31372) (w 0x3ac1e886d505ce 0x12cc082847d0d7e 0x17c05b814301aa 0x12c459d84b50082))) (q (q (w 0x34542238642812f 0x1a7c1878a5503d6 0x12d435f83d10daa 0x2fac3ed41858082) (w 0x1f1460441cd974a 0x6dc3ee80fd17d6 0x7364a581cd12f2 0x3f416a82050f85)) (q (w 0xcd44bc81b70fba 0x252c4ef82af039a 0x76443485bc839b 0x22ec20a89cf039a) (w 0x26e4246846713be 0x14540428d1513c6 0x3b42658aff051a 0x1afc1e886d5012e))))) (q (q (q (q (w 0x12c4020805f08fa 0x6142598b3b096a 0x6162338010812f 0x1c142be85490a01) (w 0x88433b812d125a 0x4f40db82af02d6 0xcd420e832301d6 0x208c54a412d97d6)) (q (w 0x73620e8a5112e2 0x22d40f9c0fd1811 0x4f40db812d0fba 0x217c4838335039a) (w 0x1f343d18b6317d6 0x1b8c43d887110ee 0x1f4a01bc03703b2 0x19d45a585c50e0a))) (q (q (w 0x217c110833f0cee 0x21c443b87a317d6 0x22c415786e310f6 0x24fc4d889b71366) (w 0x76400f80eb006e 0x4b651389ac806f 0x7c432185bd006e 0x11f450184ab0b46)) (q (w 0x17c05b84bf0a2a 0x2cb424684590962 0x105436a83d10d7e 0x1114042848b08ce) (w 0x12cc0208b3b096a 0x7644834037812e 0x19342a585bd152e 0x160c30d86250c46)))) (q (q (q (w 0xabc0ca86770cea 0x13c449e89a311da 0x20ac43d8b6301d6 0x1f5443b885f10f2) (w 0x656371887113fa 0x10744a483351749 0x1b8c43d87e3032a 0x65427888ae832b)) (q (w 0x7361578ae4832b 0x24fc4d889b71162 0xf14702812d032a 0x12342338415006e) (w 0x2dc04284590916 0x1b5428a84bf088a 0x280c25986bf07a2 0x12c4020805f08fa))) (q (q (w 0xde04b8b3b096a 0xbac46686a10689 0x21bc5b18ad51986 0x26cc371834110f6) (w 0x24fc4d889b711a2 0x1a841a288ac832b 0xbc417581db03be 0xd0427888ce83b7)) (q (w 0x2b5443d8b6303b6 0x1d8a0edc6e310de 0x23620f8c3410a42 0x7c446a88c503b6) (w 0x21c443b885f0c12 0x4b423e81950dc6 0x3542fb85e70086 0x50c17384cb078a)))))) (q (q (q (q (q (w 0x3ac1e8803716ce 0x12c4020805f0966 0xde04b8b3b096a 0x105c22384670109) (w 0xf4436a85fd14aa 0x12c450184b50d7e 0x61204bc0411676 0x1afc20b83511042)) (q (w 0x111c21887ce825b 0x1aec36a808502da 0x10c43914185896a 0x73445741db8daa) (w 0x20a433a41cd9352 0xabc10cc6490a9e 0x273c45d88db0336 0x4144a589b913be))) (q (q (w 0x22640e6893c84b7 0x14542a0825b008e 0x73625986bb03b6 0x22bc37182af10b9) (w 0x76e023893d1352 0x19dc42c820503f5 0x277c4e788bb055e 0x76c082894b1372)) (q (w 0x61424681cd0c36 0x4b42fc85f70bce 0x280c25983d1006e 0x12c4020805f08fa) (w 0xde04b8b3b096a 0x7b44bc819f0431 0x26e4082851508fa 0x277c45d82af139e)))) (q (q (q (w 0x208c572412d9296 0x13c449f89b1136e 0xd5a0c2c47d03da 0x24f44d189a90c92) (w 0x179c096818508ae 0x122c2468467082e 0x2f4222828d010a 0x17c04b803702ca)) (q (w 0x12d42598a030082 0xde59d83d10962 0x26a445782af1529 0x38a40238899127a) (w 0x217c23e84450952 0x26b2020c6e310ee 0x17e4cf88cf03e2 0x17c27881951375))) (q (q (w 0x104c1f6809782da 0x1b8c43880430082 0x37bc63881228083 0x72c1e887450a62) (w 0x2c6c59d879100ee 0x31c2096c6d5006e 0x17401a4165891a 0x59404b40358826)) (q (w 0x3ac02086e310e2 0x10603b804301aa 0x2da04bc5e71ca9 0x139c209816d0a06) (w 0x1dc08a83f1059e 0x262020c041030b 0xadc11a80b303d6 0x4940c083930642))))) (q (q (q (q (w 0x1414360830904e2 0x12a459685030a0e 0x2dc030806300ba 0x267420b8e29088a) (w 0x12c402085fd0b5e 0x1dc04b8dd505be 0x2cec3c8812d030a 0x14ac0e586d51636)) (q (w 0x278a020c3d1006e 0x25e44ef89cf0e72 0x17f42d78309061e 0x61403b809705be) (w 0x2c6c59d8791025a 0xdc29581cb0daa 0xfa2031c04107a2 0x236c4f188fb16ba))) (q (q (w 0x292204ccefd1372 0x23ec0f881910aa2 0x2de4dc88db13c6 0x25c44b681f11a19) (w 0x144449b88c912f6 0x60404c80b7061a 0x166408280d5024a 0x2cb43ba85030a0e)) (q (w 0x18402e816d0246 0xb7c1ef840508ce 0x1dc04b85151baa 0x2cec3c8812d030a) (w 0xf4429586d51636 0x111423e80630082 0x2da030c0370396 0x46c4bc81bd076e)))) (q (q (q (w 0x13ec4f18507016a 0x14540b684a90246 0x277c4dc844508fa 0x96a04cc94b11b6) (w 0x105c2fc8099091a 0x35416f847d00c2 0x1dc04b85151baa 0x4b40c28041020a)) (q (w 0x1b5458d8b3b0f22 0xf4401b852b0396 0x13542c1406180c6 0x209c242819b05fa) (w 0xb5410288bb0f8a 0x3540d5803503e2 0x278a04cc0770a2a 0x154446d819109fe))) (q (q (w 0xd208dc9b911f6 0x46c24288bb037a 0x278c05a89790132 0x273c46d894b02da) (w 0x17e41f689b913be 0x18c030841b0826 0x25c0c28041020a 0x2cec3c88077025a)) (q (w 0x2c6c29583d105be 0x72c6ea80d50daa 0x1dc1e14035806e 0xee2020c41b0822) (w 0x26641e38417010e 0xb7c59d84b10786 0x1b5401b8b1b07a2 0x2e6a030c0350bee))))))))) (q (q (q (q (q (q (q (q (w 0x25ec4b8896d040a 0x514288893711ce 0xc3c01d86ed024a 0x375429582df061a) (w 0x141c28180970942 0x122c22280170a5a 0x2cec36a8b1b0082 0xfc401b81cb0962)) (q (w 0xd42fb8077082e 0x51405b403b87a2 0xec08280d5024a 0x140c283852d07e2) (w 0x1dc00b8097082e 0x375429582df00c2 0x72c222847d0a2a 0x17dc020848b0942))) (q (q (w 0x2cec36a80371636 0xee01a84b107a2 0x17e278805f1bad 0x17c30780c911a1) (w 0x5c20b852d07e2 0x35429585a300ee 0x72c22285151baa 0x17dc020848b0942)) (q (w 0x12c459d86d51636 0xdc16f803b006a 0x21c1cf403b87a2 0x10bc1e384170a86) (w 0x1114250803b0786 0x2c6c01a85f70082 0xdc16f852b0396 0xf4436a84b11676)))) (q (q (q (w 0x12dc25a8084806b 0x7f41028ed6806f 0x1c5c78a82f48077 0x17e1d582908083) (w 0x392030c07302c9 0xccc521406398f6 0x24dc0ce83790746 0x1ce023894b0606)) (q (w 0xfac30386890b29 0xd403d865d08de 0x1b8428b80bb1f4a 0x1672042c1bf0922) (w 0x20c042409786a6 0x24f404b88e2810b 0x2160118085014a 0x14d43328bcf11c5))) (q (q (w 0x21bc50981bf010a 0x8c49e859d0dc6 0x148c28d8f24810b 0x35dc1d182a70f42) (w 0x251449b80a30332 0x4f446284591272 0x1b8c43d87e3008e 0x2294011893d0b3a)) (q (w 0x69c5a84085810a 0x1bc45d588e30ad6 0x21429a813d126e 0x1b84371886f1426) (w 0x8c49e859d008e 0x25e05187ba810b 0x116c2bb824b093d 0x1b8425081b90b1e))))) (q (q (q (q (w 0x4f4042890d0046 0x2d661d88c48133 0x238c04285790741 0x24f402380a3016a) (w 0x4f449b80990046 0x131c6bc81e88133 0x50c01b83c91282 0x24dc4868c73098a)) (q (w 0x37fc4a140b5827a 0x1ba42c683d90a8a 0x243402386e10e92 0x2d41ee886f1426) (w 0x1b8c438883513fa 0x4f404280991292 0x2de011893d0b3a 0x2d405b81ef00f1))) (q (q (w 0x2524042813d126e 0x27f441a887b0fc6 0x167404c86e310e2 0x245c03cc023127a) (w 0x1d6c4ea87ac810b 0x2d62b680f28133 0x109205bc5551381 0x238c55980c98226)) (q (w 0x3b409e89371632 0x24fc3708afb118a 0x396042893d00f2 0x238c28780e319ad) (w 0x284c53389fb0a8a 0x2894191886f011a 0x3ce35b86f10f76 0x4540878315100d)))) (q (q (q (w 0x46e042893d0966 0x3cc55984091449 0x974742811b1bee 0x390c17086e1029a) (w 0x2f46fd8079127e 0x7a4042893d0966 0x1c0404b893701ca 0x24fc07281e91c86)) (q (w 0x21449e84b300f2 0x3dd204bc35b027a 0x24f404b894d07b6 0xbbc2c140e5810a) (w 0x21fc509882b18ae 0xf244b4886f10f2 0x10dc17089430dc6 0xe441be855506aa))) (q (q (w 0xd44a080e511c6 0x3dd44628459033a 0x24fc49c85150a82 0x2534042893d00f2) (w 0x39609e8937012e 0x1e449f839106c1 0x24f4072813d126e 0x39644624079810a)) (q (w 0x24f404b894d00f2 0x32345524079810a 0x259c03c88e3016a 0x25c4a68c7901ca) (w 0x1e6042893d0966 0x2d4091803d09c9 0x15cc63c8d371932 0x252c36e84b31202)))))) (q (q (q (q (q (w 0xe44462408580f2 0xc0c49b8301065e 0x250204bc0791296 0x155404b87831baa) (w 0x8c4a4893f00a2 0x24dc00089430ae6 0x252c36e84b30606 0x25e04288e300f2)) (q (w 0xc7c1e880611ee9 0x1e0c23189411ac2 0x252449f80510c92 0x44a185730046) (w 0x2144718303126e 0x1b7404b8e250a8a 0x14625980791296 0x1440458023127d))) (q (q (w 0x290a028c0791296 0x24dc00089430e72 0x18603c894b0606 0x1e44a587411475) (w 0x22e0d68594810b 0x1d04042890d091e 0x1e44a580611292 0x2140ba858c80c3)) (q (w 0x8bc39b853304be 0x18603c894b00c2 0x2161bb81070705 0x62c73181b9118a) (w 0x14449e8303126e 0x18447180791296 0x28c24e835e812f 0x161c1d18d6107ba)))) (q (q (q (w 0x226c3f1837d0d96 0x2534028893d1856 0x1e44a58303126e 0x2d40c98e96816b) (w 0x1cdc3a083e51292 0x24dc04b858f0b22 0x238c03c894b0606 0xdf409a409780c2)) (q (w 0x2314051818f1856 0x25c2998535129a 0xc0c49b806111c6 0x14449e80791296) (w 0x226c3f1807280c3 0x24f40008943155e 0x24fc0288b89001a 0xc0c49b837900c2))) (q (q (w 0x262039c0791296 0x73c50980d903ca 0x42440487d915f2 0xb544a08bf30202) (w 0x17241d383330706 0xde403989490ae6 0x24e44a2819d1712 0x14449e8303126e)) (q (w 0x24fc00680011286 0x1ce03c894b00c2 0x25e2b986b51725 0x398c7a7875f11c5) (w 0x24dc00089431202 0x1cc46280971292 0x24f4030893f001a 0x1e44a5830300a2))))) (q (q (q (q (w 0x1860928596801b 0x14cc36b831902ea 0x252c33386cb0e6e 0x1722039c03500f2) (w 0x1f8c4628bf30666 0x15c4557889b0ebe 0x44a1890106f2 0x15140288303126e)) (q (w 0x24fc03c894b001a 0x11d4346407380e6 0x18c41798f7508d2 0x252439a800d0bea) (w 0x26603c894b00e6 0x284c1a489d50f51 0x2d3c3ec802703ca 0x6745f981cf0706))) (q (q (w 0x380a051c2d50666 0x24fc05acec5024a 0x172416a88090146 0x1ad41bc8097118a) (w 0x252404c89410ae6 0x24dc49c894500e6 0x250c028893d0606 0x151403c894b0002)) (q (w 0x13447004073801a 0x226c44987cd0fa6 0x24f41bc86f113d6 0x166c006854500a2) (w 0xc0c49b80011286 0x1cc4a680791296 0x1e44a585c905aa 0x318c77040999282)))) (q (q (q (w 0x2ca444d820b0f9a 0xde419a82d514d2 0x250c49c86f10b92 0x252c18189370002) (w 0x1514028893d00f2 0x168c039894d001a 0xdec4e5400d8132 0x1ce1288b3280a3)) (q (w 0x33b4424846519b1 0x15642af841e80f3 0x1a643f8892e8133 0x28e672872d0ee6) (w 0x39659c804d1419 0x48a055c0ab00c9 0xd47ef8ec50632 0x1cfc0e08bdb0a66))) (q (q (w 0xc2400640f38da2 0x24440008e488213 0x4962358c1a8237 0x1c8a09ac1ad1d89) (w 0x322413486790dfa 0x2ce05d80b3093a 0x2442042c18f0109 0x3b5459c413d88c2)) (q (w 0x50e1c389f91426 0x1c32017c02f1751 0x4dc630414596f6 0x5b61bc844e82cb) (w 0x60628a83410e19 0x2bda0c2c6e10209 0x26520c9cab70fb6 0x3cc4b583790646))))))) (q (q (q (q (q (q (w 0x25a46dc8898832b 0x1ac437e83c919e6 0x3da438f874b0c36 0x185c0c58195165e) (w 0x1b4429989a114fa 0x4140cac0350e76 0x72e55188be833f 0x1e420e6c3e31241)) (q (w 0x31aa0edc98910ce 0x4544cc41eb9a36 0xd44d741ef821e 0x7ee01a89c483e3) (w 0x331203ac0750019 0x8663248dff176a 0x8d629c849b0fdd 0x2adc4fe81451c9d))) (q (q (w 0xc3c49d800c828b 0x96e31a869284a3 0x76a12fcdd31375 0x3a620edc4cf1196) (w 0x9a63c883c10786 0xc24006802103e1 0x196c4d8831d0646 0x962136c919183e)) (q (w 0x342406642598d42 0x15b43b740cd8b36 0xf467542718ade 0xf61f884b31cae) (w 0x283c08381790f95 0x3e2c38f41798aa2 0x119454442779f12 0x2b6c142c6130503)))) (q (q (q (w 0x9c0b4428d8d3a 0x268a0b4c0e5004f 0x65c45f42918002 0x37d444742a7833a) (w 0xb3e02388ce856f 0x1e4a134c08704d1 0x132416a80d51c1a 0x205c1e083c50da2)) (q (w 0x129424942e7801a 0xbc6367846c85df 0x7b2179c4b10781 0x2664371887b014e) (w 0x3ec186801d001a 0xbcc40b86451206 0x8f4401879101e6 0xf34011882d0782))) (q (q (w 0x73207dc3c10292 0x8f61e0879110ce 0xf040a4830d1181 0x3ee11e80fb109e) (w 0x8f63c885eb0399 0x21f44b08fbf0865 0x1e440e6830d1332 0x21f20e9c1d301f6)) (q (w 0x74c4cc853d1b1e 0x3ec368823d061a 0xb9a0e9c1491036 0x266440d81d304d2) (w 0x1e4417881ed061a 0x8f640d80fb078e 0x354199819305d5 0x213c5d4801d05aa))))) (q (q (q (q (w 0x1b4407d88831cb2 0x64e11e88191036 0x205c7c782050239 0xc3c00683b90986) (w 0x20b402389110236 0x3ec1e387910326 0x108c2178429078a 0x206440d86d103a6)) (q (w 0xf1407d82df047a 0x180c006411b83a6 0x5d62508174823b 0x39a09fc2e3027d) (w 0x15bc08c40e783d2 0x64e2b482708233 0xaf2009c1d70025 0x7a402c40f781ee))) (q (q (w 0x74e368831880b3 0xd2a003c2a1000d 0x195438a41d183a2 0x30e1de80c283af) (w 0x8a211ec03705bd 0x1c6402042298e7a 0xe0ef80028083 0x5ea0efc3af0c7d)) (q (w 0x3ac004417b8c3e 0x9a6475811a8013 0x32138c771129d 0x17b400642a1861e) (w 0xb8e2f9800c857b 0x32163c2c70019 0x21c00640818102 0x1f603e800c810f)))) (q (q (q (w 0x32108c2110019 0x86c10b400d840e 0x85610d8214840f 0x7d20fcc21b03f1) (w 0x86c12541f58436 0x86e16d8528842f 0x16ec125c26703e9 0x16d2173c6c90eae)) (q (w 0xa82125c5bb0496 0x105a179c5c905ce 0xd44b742f5810e 0x21c08e84168603) (w 0xf8c084821c8613 0x8741e18308843b 0x36ca10ec0fb0f22 0x296c36f8db90226))) (q (q (w 0x35441884c5195a 0x20d456a87931fa2 0x21ec438886f16c6 0xd401188170dc6) (w 0x8741e380fb0f22 0xc2641682d50966 0x1b8c40b894f10e1 0x46c40c8335006a)) (q (w 0x1454162430f843a 0x7043a3801d14fa 0x3ec3c8811b18b2 0xd440b81e1061e) (w 0x761848713043a 0x52421184290479 0x7607d801d03da 0x2b543b6837119f9)))))) (q (q (q (q (q (w 0x3bdc3db862913f2 0xb9c19a88171f6a 0xf1c07d811b0b92 0xc3440c80011062) (w 0x52610e801d1332 0x7341e280fb05bd 0x3ee00e89990002 0x205c00080211061)) (q (w 0xcd43c881490bea 0x206410e80fb0236 0x7600e8999061a 0x343a07dc6b509b1) (w 0x7a4046411b8942 0x25ec6ef896a8293 0x25c20e6c41d061a 0x393a10ec001061a))) (q (q (w 0x2c15c423d866a 0xb1637489ac8573 0x139a16fc61d04e1 0x3f42a28699136a) (w 0xe24506866f0e5a 0x284c56a887b0f9a 0xb9e32486e310de 0x11ac0608d430039)) (q (w 0x291c2f3859f0bba 0x336a184c3ef0dbe 0x4244b6430f921e 0x178c72c88d11cf2) (w 0xc3c4d88aa31376 0x23ba18cc3890a8a 0x10c066431d9546 0x1eb456a801d0fea)))) (q (q (q (w 0xe1c388886f08fe 0x1bc4371825f0702 0x166c4dd89b3199e 0x14fc20888d1023a) (w 0x140c06a876f088a 0x12cc26184c90a2a 0x151401a89af133e 0xc866a38dc4863f)) (q (w 0xcbe088810d0039 0x31aa1a2c2df1bad 0x27e456a82fd09ae 0xdc4001434b840a) (w 0x14fc1eb84c486a3 0x3ed41a587b686a7 0xa1a1a5c59b05aa 0xbe44898d5706a2))) (q (q (w 0x1edc3de89f90ea6 0x15d21a8c20505aa 0x21c2108c3f30422 0x264437180d509d6) (w 0xfc402a8d8686b7 0x15140c9831c80ab 0xc7e1e6831e863b 0x2494095895305c5)) (q (w 0x26bc52d86bf1406 0x28dc18481530226 0x232c1f786df11de 0x2d8c16a8919061e) (w 0x26e40f686e310f6 0x4221aec96d061a 0xb9c477811309ee 0x2b541ae89b10c92))))) (q (q (q (q (w 0x26dc0f686e310de 0xd764b6830d1372 0xf6c0c98e57063d 0xc644d886a711de) (w 0xd742678cdb1b0e 0x25b418689b903da 0x4541f884e70016 0x44c67081ae863f)) (q (w 0x17ac477801d1a86 0xc3c46583ef0dbe 0x25b418689b903da 0xeea0d7c31f06ba) (w 0x30fa187c8ef146e 0x178c084435f80fe 0x25b418689b90712 0x139c2a281af1362))) (q (q (w 0x251a1b8c35f1646 0x104403389af0792 0x64c24b8ab5062e 0x1acc1b888ef0212) (w 0x213c273878d0d4e 0x7b41ae835f1646 0x6bc4d8831f12da 0x1f244af86048327)) (q (w 0xc3c1c48cfd149e 0x1e7411180671e7e 0x17dc10289af03c2 0x25b40f6835d023a) (w 0xd7e0d789b1063e 0x166c08481eb19f9 0x26c44b681f103da 0xd7c0c983df035e)))) (q (q (q (w 0x387c6548ed883d7 0x1a9c4dd84e9063a 0x7b41ae824b05e2 0x424102830d1372) (w 0x7ac1c488ef0226 0x19c0d789b112da 0x12ec1af81930806 0xbc618f807f109e)) (q (w 0x3b640fac4db03e9 0xbc43598ce119d6 0xd740f6891900fe 0x4241af8193035e) (w 0x7ac1c488ef0226 0x9b4347419392da 0x312c00986310e12 0x35474988d104be))) (q (q (w 0x7b448c8193061e 0xe241af831f06ba 0x25b418689b903d6 0x88c033830e8327) (w 0x26bc0f0879d1e7e 0xe2408482050326 0xc7c0d789b103d6 0x1dba0c9c96d03da)) (q (w 0x23bc4d880951dfe 0x2bfc4f583890c2a 0x189c0fe88d1161e 0x284c11189070682) (w 0x2d8c4a7827115aa 0x21bc151829b0f46 0x1b8c698887b10e2 0x7844588f3f136e)))))))) (q (q (q (q (q (w 0x20c03b807f068a 0x26cc4c08067010e 0x26bc45089bb03da 0x26e40c9899f006a) (w 0x351a0d7c96d061a 0x26dc46889b11dfe 0x29c02481fd16ce 0x4245bb801d068a)) (q (w 0x4ac07e810d0222 0x7b401a89af1366 0x1e8c3e6830d1372 0x97c468411196c6) (w 0x2b5408880d501da 0x21ec438886f106a 0x28dc47781af0dc6 0x22844dd899f12fe))) (q (q (w 0x7b418689b90326 0x33a4458411192da 0x234456181b506fa 0x17dc50a41938222) (w 0xccc4ca41af879e 0x23420f5c18b1586 0x337c215425f9ca6 0xc22136ca13155e)) (q (w 0x3c8417f429b9196 0x21ec3e683790252 0x12e4234876e8253 0x4a407e8a5b09ce) (w 0xfbc0888ab50832 0x4ac10b80ee8253 0x36a412c848681df 0xe940c580ef01fa)))) (q (q (q (w 0x17ac4db82ad1a32 0xe5c4d9812905c6 0x1f343f183790dc2 0x1b8c438883510f6) (w 0x7c0888035135e 0x354749825e81df 0x265407f82cc8253 0x4a4095818b03d6)) (q (w 0x380407286e701fa 0xde44d9898105aa 0x21ec5b187cd10ee 0x444371886f15aa) (w 0x202c2a285f084b3 0x964006825f840a 0x2c00f80ef1362 0x2e08886e306f2))) (q (q (w 0x8fc13381470e45 0x6a40b1808d03f2 0xcec19188b11376 0x64c4ca814d16b6) (w 0x37c0c4812b0316 0x2a7c43d87e3068e 0x284c1bc800b1646 0x44401a86e310de)) (q (w 0x7f423c8a5681bf 0x10fc1fd8b0d0d7e 0x3344d8828d0dbe 0x1fd415688b10352) (w 0xe945ad82c3064e 0x64c4ca878106ea 0x133c1bc89b30316 0x2b5443d87cd0fc6))))) (w 0x26bc371886f1426 0x2c5918111006a 0x438086 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2040039),(1,6287809446716622969688733140688914),(2,4605525852409051265916048618507919395421044740),(3,8302030241950000717958),(4,262469282558110257122470051844),(5,8265109693717480939616),(6,426024),(8,119860593524869),(9,1139543212245393596),(11,119860593524871),(13,119860593524883),(14,9798992004),(16,463926290983329833),(17,1843415),(18,7221270710536817952140875106910213),(19,166648580919173126),(22,515044718053547161499015979150),(23,1098996519732846725),(26,229),(27,14161658060),(29,74962182511230067832856615),(30,1139532765945454754),(31,4612190477665108926505),(32,5132046386948660105942762339450932),(33,554662123303118804981901951017),(35,16979533911),(36,886472673890805450350734516265),(37,436884902009806879),(39,3800322046148852654112),(40,1720437186371264559),(41,4464621008333893246993),(42,135254359744647),(43,1044958823239434373),(44,120960373202996),(45,9335065932723656384674),(47,8892393620598848757951),(48,1153045214430625941),(49,74962256221648470158844024),(54,544992186539229225),(55,68177841971287),(56,1157564208629350464),(57,1387141674136117293),(58,9195020328),(60,4259594797532611226069142793327421635126738988),(61,114362498031749),(62,9195003944),(64,9731907624),(66,391848905266159645),(67,1122344),(68,15503908999),(69,1153045214564843679),(70,9002857882567748780084),(71,34155881083317008778731552),(72,1950086129596571684),(73,41210530509533317509903960959219826808),(74,66195809783272061550067844),(75,139104932995229),(76,15053020597939398524959),(77,389300641935207681905832873525591345864708),(80,4422080338314117699579800034803847),(81,63477898173746689206588640032519995436),(83,130870131137938629264220189),(85,62569216823395208158838919),(86,16912449588),(89,23112760264852499306148624005555839033456899162232),(90,1139547611097473234),(91,210013230948383),(92,7896071240446439505981),(94,1220660),(95,515044717463179285298995593348),(96,9076843046387410665607),(97,32040039488516880866050069),(98,1932092070642745363),(100,74961333780837803995856949),(101,9187478466033005797508),(103,86321663090740),(104,153825244167971894369393398524290219261981),(109,4612163435725574111261),(111,554662122786609963219775029289),(113,968361341596360756),(114,170428463489031),(115,103365100068916),(117,67),(121,16980385985),(122,12684795956),(123,119860593139845),(124,10537312308),(125,140754200436947),(130,14362280022),(132,1581096),(136,15033172032),(140,118211392823431),(141,8892375605650248097928),(142,16175145000),(145,131956026753228),(146,9076843046387410673871),(148,762638769543425937668078739506),(150,16108003553),(151,113945870693662265891635229),(152,1032478867289171909012273487901),(153,2150128559605231334346751075393563),(154,139104395993247),(158,5030547674663953338593341550526584),(159,1139516821147476115),(161,227057338851375),(162,126039519651757711136620597),(163,995397782834741403),(164,846774597487591476),(167,17614339910880350967769306588158156806),(169,118211393142943),(170,3467903368067434568560936209709600260613185558),(171,16107708528),(174,114859316620747408580976669),(175,544986685759561757),(177,16980549684),(178,7932901679850490855571),(179,1139537164662710374),(180,93694038655110024119115797),(182,13909408037609945964597),(186,15101280465),(187,549499634591473705),(188,29319661138375899051450382),(189,911231467481404650877782196265),(192,14020520860264572559389),(194,16711860310),(202,9335137992516649820246),(207,1139543211977130070),(209,1724935288708972585),(210,7895909078421643730977),(215,132506520756360),(216,1013430876867125393),(217,124833028320445410897633318),(225,1085491220019945617),(227,136903963369620),(228,77380587633871627583455442),(229,5829873757561685786652),(230,1121464484453072960),(231,29318849481636657039179805),(232,990882637664010292),(233,1153060608935755995),(234,544992184458813481),(235,67077122334767),(237,1040449720550473860),(239,5111763977345377460464585245212829),(244,2007092),(245,48663728783935964510068766),(246,1581108),(247,1117010915222388856),(248,15033204832),(249,1396198904525398057),(250,596757225119516543542083625001),(251,9002853371271070253108),(252,1026915284114505769),(253,16643981412),(259,126455515504681),(260,14765670452),(262,589386673847065438610858665177498918436904),(263,1139542662422175796),(264,1071984270166253608),(265,34155881083301065054822429),(266,95668719894569),(267,136352327180329),(268,4612194981816438407209),(269,4203842934868591632494072508697937952576446494),(270,16710942784),(271,3210026231941520678941),(275,74960485086489726984265781),(276,5132068673496882697495886960271522),(277,436896996973215775),(278,544971292261212189),(279,138555177050236),(280,3726512548007251353608),(281,14905469169393964777511),(282,9445818456958303740061),(283,1121520016971980998),(284,307041168638452088749129302044),(286,1387177409069359124),(288,114859759342613973703311405),(289,1720443783642538031),(290,8080394567646874599564),(291,1612356293946564646),(292,1387177408263856148),(293,604184865318429929678664278057),(294,102266259734690),(295,732894656924153406636907610116),(296,9187041560789963472949),(299,13208364209366475989071),(301,77380144857962414540718253),(302,134155116716180),(303,13909813362126097989673),(304,134155519369363),(305,1679517),(308,68010305569533958764396665),(309,1697913689065635881),(310,15237978961274930520126),(312,15385147566807593689129),(313,1753254225954763819422961832527388271059811970501207703556),(315,77380587624864426046750840),(316,15681453008141989330991),(318,15101173812),(319,8191340761509711290518),(320,33854018585813373099032620),(322,7748182559818210247613281638662188),(323,10920981455023158665252),(324,549493036447744019),(327,139100905775156),(328,136903559790678),(329,131957436039311),(333,131956899356887),(334,9335065932723589333078),(335,7748761916058790362494394700169247),(336,2039848),(339,711654509541597217),(346,277330607695589446404865884176),(347,1008893187613794337),(348,1044961571749560453),(349,596753596976872535763031662740),(350,132506789404712),(351,4501428928088258117663),(352,1085473625552068770),(354,9298122849997573242940),(355,132503030603816),(357,115154353777909426801123369),(359,1139528363938881564),(360,7932996257091933094033),(363,176477455261727),(364,115465919339359775612452942),(367,15385147569556372758569),(368,14430011444),(369,15638257704),(370,4612122915424361062417),(371,7932644949379338641439),(375,132504440307857),(377,9187523509730156249220),(378,127556637982760),(379,139102315061300),(384,12885721152),(385,16711688232),(386,999917328065093779),(387,1396143375027265543),(389,4612149942519683522601),(392,990880987457028148),(393,307041168638461097597651427356),(394,14093951028),(395,1099010815599329485),(396,67708074114616555024588831),(400,13825712261),(407,10671546500),(417,1711436586065436741),(418,4612231016111485132841),(419,118207835955252),(420,1787976885251268612),(421,3800484190579314827305),(422,11363757328498919055401),(423,139103322169396),(424,765081100343942785383006642217),(425,125907839983764),(426,14429495348),(427,544996034964103209),(428,68727597703199),(429,4612231016111485190197),(432,14765711412),(433,13134545706772720951337),(434,15975173135897138208809),(435,140754468184116),(436,4612194981816908365865),(437,1013431975707672733),(438,3210012724991264808980),(441,495452588020768809),(442,1441187618040913952),(447,131956228079773),(449,2398355981898344538134),(450,34155954874767764374192136),(453,1117018058625130583),(455,5192893615759947253175826592841887),(456,436884901539864605),(458,508963389520224297),(460,15385147569556373078084),(461,135254830145734),(479,9003002006002027700374),(482,950348591616016516),(485,178125984538633),(493,14430101663),(499,1468220762757849094),(507,122060220784775),(508,66527634972710),(511,1080932088410931287),(512,136903963328708),(515,6287759922768338561933927166033924),(517,11364158201647346663477),(526,16107044928),(530,9150449839659390500917),(531,1013428127349784711),(532,932334193106534532),(534,14020088513049668362285),(543,127008023134343),(545,4612235510912603635741),(549,4612194980714175078429),(551,113945870644100677342052405),(554,138554371768461),(555,117653516058676),(558,1697925786579361840),(559,9335178530961013309619),(560,8080520668986331078804),(577,1720545488266321942),(586,60480052273190),(591,15101288500),(598,549501283858890793),(599,131951395651716),(610,14765555860),(613,14765555869),(614,138005085651092),(620,140754200477937),(622,87971467542661),(627,122060220711062),(630,123709488226454),(631,15089999660526313381934),(636,1080990918592037060),(638,8892267498363100954760),(644,107599010140682711730659369),(645,3910993503941543952412),(649,15385147565705666142237),(651,557135585493246925617446846596),(654,508963387104206886),(658,886396201694722425032303542313),(702,309519165997544756919495245870),(713,626470504780333200254396809376),(726,1603338098971279396),(732,1062977070777794724),(735,6287809440369762416709180925820934),(740,2039860),(742,1121518367771648162),(744,1400681613432176678),(747,106389641527148872808505361),(749,74054454800065657444663443),(751,1950115266721816584),(752,136903896260767),(768,262463237744544753136515039236),(777,210014909087809),(780,227054990139423),(789,1139533865456238620),(791,594282856124500891624589729940),(796,76473561187221734990135458),(800,1139542654636507164),(805,123705595445384),(811,7637807818416556556438),(817,1441205211434917905),(822,1396163716596441095),(837,4058747622506614882345),(843,37783433282871452972195881),(849,9224385467181551575197),(850,114362363994247),(860,15100780677),(870,4612194980716926959647),(875,1139547611030364308),(882,15680295474735725805616),(884,68727597793340),(914,1085494518219407493),(915,118208238616711),(924,563012082741026869),(936,170427859460137),(937,3481897),(938,1787965337157812228),(941,1823994134176776196),(943,139099093852317),(947,13209264929291949719559),(950,108202661339683947062591529),(953,1769972931565568044),(955,623995533130310267332200112324),(959,3350807),(964,3514655),(965,3547423),(966,135254360244371),(967,67077121941551),(968,131951194325124),(969,11363649242107862130708),(972,609134207402548785087855706262),(974,1337625720956297257),(976,68727597662268),(977,3547433),(979,1139528366354800704),(980,1783483730447679532),(981,262472305979671133941301526556),(982,1819512527466643500),(983,1842030525603495980),(985,20804231206),(989,208915598639164),(995,3137847),(998,3547447),(999,1139548160517578940),(1001,1878068121400131634),(1002,208915598762076),(1006,8855157817642694377618),(1009,3547457),(1011,68727597809726),(1012,1153060607592603709),(1021,3252569),(1023,3318105),(1024,1819512526996881452),(1029,13909844948898690900009),(1031,1153045214363123871),(1032,1099010264903377008),(1033,13577312605488510918735),(1040,1139538264443338957),(1041,1080969473349263401),(1045,3514721),(1050,3416421),(1052,3481957),(1056,118208171507857),(1057,3481959),(1062,1013431976714305617),(1063,1008886589873487968),(1071,3481969),(1072,68727597793372),(1074,139104395993245),(1087,544971292261220383),(1090,132506655137927),(1100,1139537163924217958),(1104,1139533865389334624),(1105,1134992872366907445),(1107,1139536064412590180),(1115,544971291791450129),(1125,15503909011),(1131,138555176222816),(1136,136904566931604),(1151,1026940575633997924),(1153,132506252222621),(1155,1387177408666705956),(1157,1153054010859290769),(1160,1117012568181407864),(1161,170430141087763),(1165,1117010363385913439),(1173,1117016417478754424),(1174,1657386790648406055),(1176,15385575404921151725609),(1178,11806479192864413949969),(1181,4612194980714644938793),(1191,15385147562956551528489),(1197,1044962121102794887),(1201,136903963369668),(1203,139102986625172),(1204,544994935452770372),(1210,1072088114281993257530836820006),(1215,68725315641375),(1219,633901773675297423283572678804),(1223,170430141210655),(1224,66524480446484),(1226,544971293200973856),(1228,1116972980930379896),(1258,25636356155),(1260,59847953106111429574983815),(1267,139103322169537),(1268,1008923977161056320),(1269,210015110283326),(1270,210015110283295),(1271,4612077867331848757265),(1272,210013029818430),(1273,1445724208050700348),(1274,34156213174253781957345348),(1276,3383607),(1277,210015110307871),(1278,3416445),(1281,116009349562505),(1282,1878069770869030957),(1283,188572552904726),(1286,170428463489046),(1287,1396163717401845791),(1289,3383679),(1291,4612122919272450531357),(1295,1116980128896811128),(1297,8053588008),(1303,132506722082952),(1305,76473708666543750399918110),(1308,936835043887792261),(1312,140754200477928),(1314,762603103169222970812085280774),(1317,7932847631706153353351),(1321,127557309087879),(1323,74357203016031898994720918),(1324,15827743316089871400992),(1325,127008023134358),(1328,1108009217821393055),(1331,210014908956737),(1332,210015110283329),(1334,1000371008327802053104945807404),(1335,88521222651934),(1338,2535600815799799983376625553621052),(1339,86865713889310),(1342,1153054010859290784),(1343,169328347742228),(1344,563000535318659101),(1347,34156213174254881468891184),(1348,33854018585804027250196524),(1349,136349442048052),(1350,140752589529248),(1351,1860048775423967273),(1356,968383332164452484),(1359,1720513060794449982),(1360,544971293066526751),(1361,68727597678623),(1363,127008694296791),(1365,117653515960360),(1366,11806880083053258440752),(1368,139102315061396),(1370,127557107761288),(1371,3416373),(1372,1153060607593439420),(1373,16711868551),(1378,170430141087775),(1382,1135025313731870844),(1384,1153054010859307201),(1385,123709488152735),(1386,3383655),(1387,4612194981816908029993),(1388,132506252460225),(1389,210013029646387),(1391,8302034753246812422172),(1392,123153356161064),(1393,72846562295392469364818062),(1396,75566055071188231870718099),(1397,1860047126156558406),(1398,118207634505758),(1399,292766964483670048),(1401,4612194980714980540464),(1403,1441205211435073565),(1404,292766964684947476),(1405,1711436584387518493),(1407,13758603412),(1409,1711436584253612092),(1411,1085495068646211720),(1412,4612100385331260833830),(1414,170428664791078),(1415,262472003526792244406432153644),(1420,563003284097769503),(1421,16376283269),(1423,170434436251698),(1424,4612122896731656716317),(1425,1008924524165496928),(1427,1441205211434975263),(1428,549490835746865190),(1429,1139547611097530583),(1433,169328817643556),(1435,33551491928950896100589612),(1436,170428463489062),(1438,1044949475913769093),(1439,10920927384338698674214),(1441,170428664815654),(1443,563003283091013663),(1444,1044962121103302792),(1446,19647332235247982129479712),(1453,11806208975237504278545),(1454,117658348167263),(1457,3547445),(1458,1603349094557589572),(1459,1802373),(1462,227055459901462),(1465,563000535318757408),(1466,10920657160113913782279),(1467,170427859386390),(1472,11363649245956354228265),(1473,8117414157133750182035),(1479,1135024764445753439),(1481,16980263069),(1483,138555176222760),(1486,1396151622169837599),(1487,14020088513050473963612),(1489,563016481458937918),(1490,11806353092076122742801),(1492,134154848600212),(1500,3121509),(1504,32039854985043497655459884),(1509,4612194981816907989030),(1511,210015110225951),(1516,1085491219013312672),(1518,13208332683068834127879),(1519,9445872513900344090685),(1521,9445818456959444705440),(1523,9445818456958974943392),(1524,9445746396066401747101),(1531,1139537163991171100),(1540,1396172512890789910),(1541,9150233644884560322601),(1542,1153045214563803169),(1546,66497856797758229383905413),(1548,1085494518890414216),(1551,1139516821281816738),(1553,945860547475350514149565907006),(1556,1085494518889906311),(1557,1720443782971269151),(1559,1134993975838171159),(1561,1720443782971244575),(1564,1396163717603172383),(1570,1396172512890789919),(1571,269902968640626434001976442908),(1572,7637744768021773295752),(1574,11400551763843016368132),(1577,31133566336092913367547912),(1578,1612350795918647337),(1579,210013231210558),(1580,15101100189),(1581,1612349146651205673),(1583,4169428083100581437471),(1584,7932901679850289528979),(1586,5192923331761572231898180083949609),(1589,1612345298024710185),(1590,210014103674911),(1593,15101173908),(1596,16980263117),(1597,9150589481488032718968),(1598,614092616356500735821922615416),(1601,1153045214363574432),(1603,202317723689040),(1606,122060220391559),(1608,29319919527915765226536982),(1611,1711436585461653564),(1612,1108003719927292039),(1615,1711436585461653596),(1616,9150553421901131186296),(1618,307042983687519092713074475052),(1622,15503966423),(1626,1697913689065660457),(1628,250083535267882063511752671273),(1629,1612345298024325127),(1632,1603340847884836932),(1634,1612349146650951721),(1635,25636462686),(1639,68727597678654),(1640,14020088513049668231213),(1641,1441220604597854240),(1643,108312969494662),(1645,15503909014),(1648,1108005919286091926),(1649,118203875909655),(1651,76171329655755785660235924),(1652,11806208975237504294929),(1653,981902929958592674),(1657,981902380337037398),(1660,4501428928088392564768),(1662,1396172513494868009),(1664,74961333834901890245099640),(1665,122060220711071),(1666,3800484181232660586504),(1671,1044962121573073032),(1673,1085494518219407496),(1674,1117025213370474616),(1676,11806425149670295044137),(1677,2941239),(1678,14942340134597927993410),(1679,463926290513526825),(1682,8228216242957416915008),(1683,13577366650332836921392),(1687,1711436585126060123),(1688,544961945942654984),(1690,127008492937366),(1697,127557309087877),(1710,14020088513050138124341),(1713,31133566403653505653219348),(1714,140752589545631),(1717,549707643026093256057979797638),(1718,1153054010859167904),(1728,14093821435703349223455),(1729,1108009218089869462),(1731,135254360244374),(1736,8449613206687204286623),(1738,13134644792563807584292),(1743,127557309087889),(1744,1013430876330262687),(1747,134155184259205),(1748,170428664791062),(1749,4612194980714980483113),(1750,15101173893),(1751,7464553207370559846349260808912944),(1752,136903963328645),(1753,1008928926910234782),(1756,1108018014988288207),(1762,14765236357),(1764,11806479192865823432736),(1765,1441205211435016221),(1767,66526762221606),(1772,1139548160517439645),(1775,139104932995287),(1777,1697913690206511145),(1778,1153060609606557853),(1784,16979828869),(1785,1607818055877165076),(1787,1108003719927685270),(1789,134154513129620),(1790,87421241950353),(1791,1720443784716410974),(1792,170428664815638),(1793,1139547610023608468),(1798,2531449),(1799,13577312604387119996969),(1802,237502900961340),(1805,4612230989720588640285),(1808,210562315501599),(1809,15369691284),(1813,28412044382406501225152534),(1815,8892344050210917433480),(1821,262474118076930293647676858374),(1829,238047623168022),(1831,169328817643540),(1833,11363487112521276694548),(1835,16980304077),(1836,16980304029),(1845,2547833),(1847,175926223011888),(1852,544971292596756509),(1855,74962293160180313788874872),(1856,127008694263967),(1862,2941237),(1869,981897982155915292),(1870,11363649248705133297709),(1874,1720442135448633391),(1883,9150598493085333971064),(1890,139104395993248),(1900,132506520756388),(1907,279808000481105357465559973932),(1908,4612122918174616723516),(1911,11806425167262682431505),(1915,486445391383273513),(1918,140754200477925),(1919,132506654990502),(1923,1153054011261837488),(1924,136349240860792),(1927,544992185599664169),(1932,3468280653922062196768),(1933,423374103127572512),(1941,4169428083101185515561),(1946,1153045214430208095),(1950,73753035317191151109456005),(1951,123155302629472),(1952,292766964685078548),(1961,15348154993969874845734),(1962,1724926490199891999),(1966,4169428086951154032693),(1973,170434436276277),(1980,16979828883),(1986,512564606734553706001419346056),(1988,1139547059999326328),(1989,1139548711078707320),(1993,1387141674538803220),(1996,507587455961990950708201242668),(2002,7674732831760427630725),(2009,262463237855265752723526688774),(2010,1387164214594281513),(2012,8781695141206178521223),(2013,124825391359385098214801449),(2014,11363649242107862032389),(2015,16980336836),(2017,11474338740137854574621),(2021,3800484176834949619741),(2024,130879429445378483172057129),(2034,26296534892061089111187473),(2036,9003001988959463268500)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2693693 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x213c02180bd0255 0x85c0058b2301be 0x10e08886e1072e 0x2c8c477831909cd) (w 0x26ea066c3f10016 0x8f472980df8c56 0x5cc0f5812b01aa 0x21ec5b18379019a)) (q (w 0x2c59181110dc6 0x39e406f40cd85aa 0x4ac0c581eb1b92 0xde416a80cd0252) (w 0x1b8c43d8b630fc6 0x340058b230222 0xd0c2d4400b8086 0xb6c13d8b0f0c4e))) (q (q (w 0x36a417f82410d42 0x1f8c3e6883513fa 0x1f9c43d887109aa 0x1bc41bc86e3199e) (w 0x267c45089bb0087 0x260401a89af0016 0x1f12005c1111366 0xe544d740cd828a)) (q (w 0x26c408889b7006a 0x37e00589b90002 0x1ac41bc8c65135d 0x1cd452085c9006a) (w 0x26c408880df0bfe 0x26e44dd86c70002 0x37e0058ae10016 0x26e2077c00b15c1)))) (q (q (q (w 0x1e2094c00b0b92 0x1f646ae82410882 0x27e4446889b1606 0x841b28b291612) (w 0x4a419a82d519fa 0x8140bb86550c92 0x37c37880ef06f2 0x26c408889b31302)) (q (w 0x2e00589b90002 0xba03cc6bf0495 0x3cfc5d4402f8066 0x45c6c384030d96) (w 0xbc36e8055109e 0x1e62019c00b0d96 0x2ea44b180cb018e 0x31e36586dd0966))) (q (q (w 0x2c8c36e84031b0d 0x1544278033018e 0x246436e86cb005e 0x177c4d8402f8016) (w 0x1b8c15588cb10f6 0x20c03f88b1109e 0x2c0338111010e 0x2a017c02f1372)) (q (w 0x1722017c02f00ee 0x20c45882ab1a3e 0x44d881110016 0xbc4cf80471372) (w 0x2db43cd403383e2 0x341411284d309ae 0x20c4584055840a 0x44d880550556))))) (q (q (q (q (w 0xcc4dd80431372 0x4444d9898103e2 0xbc4cf800b00ce 0x29fa005c00b010e) (w 0x3e4a014c02b0052 0x81428e402b865a 0xf4403c8400805f 0x1c72019c6cb0bf2)) (q (w 0x10e33e865b183e 0x2cfc11180690569 0xcac52280d70c02 0x7843c98091067a) (w 0x2d8c7de87a31f6a 0x2d8c7da405585aa 0x6c00b801c80d3 0x311447e40118022))) (q (q (w 0x35b4008401793a2 0x4200dcbe71906 0x4203cc80f0ad6 0x7045f38be9046a) (w 0x16442938174818f 0x1f400e40cb8b2a 0x94c0a7407580ea 0x2c9c13783a301ca)) (q (w 0x1f65ce819706ee 0x37e2cf85e71041 0x2360678c150119 0x2d8c16a80911489) (w 0x22048c6e310f6 0xb541a64009808a 0x33e0f6896e808b 0x2362077c33506c9)))) (q (q (q (w 0x1f3a088c8f91cf2 0x3542268e4f0646 0x1b4429e8dfb0986 0x4a62968010822f) (w 0x6400780150039 0x56078801c801f 0x7a425980bd1bf5 0x25ec72c88c88033)) (q (w 0x28ba0a7c1970322 0x239a0bbc11d010e 0x62615388c90322 0x64e308860d0c25) (w 0x7ae175831305d9 0x2a220f8c6bd08bd 0xf4680422584ea 0x23ec72b8da718f6))) (q (q (w 0x3c25988db0722 0x10fc00e42358da2 0x8d2125c4b301c2 0x2be211ace590a2a) (w 0xa8411a42598666 0x1abc0b2801c846b 0x131c6fb8ce101ee 0x12cc0768113087e)) (q (w 0x68421240f78dbe 0x371465080ed02cb 0xe5c28a8b1911f6 0x8d44f1852111b6) (w 0x299c0a2889284cf 0x12cc2e686cb0a8a 0x145400786f1066a 0x8d41338b9704ce)))))) (q (q (q (q (q (w 0x336c01089ce828b 0x271402588fb1942 0xcd446d80351b8a 0x7846f98362846b) (w 0x9be07688d484cf 0x364213ac0ed11a5 0x3b445f427b8ade 0x99c13a8b1904f6)) (q (w 0x71c1e480d504de 0x419a85cd12c6 0x14542908235001e 0x6740274235828a) (w 0x278c72c88db0666 0x131c6d3824b139e 0x51428a86d10966 0x270a027c23513c6))) (q (q (w 0x2aec00e414586c6 0x12cc6d881c701c2 0x13e02781c78a2a 0x271a11ac283040d) (w 0x1a441d4267806a 0x59e0b389b080d3 0x13c137c0230015 0x27e47b5826c809f)) (q (w 0x1fa4010426d86f2 0x24ec4e2427b9dee 0x2a1a151c341051b 0x16e42dd861b0b32) (w 0x350c20d83df0062 0xf7c575403187aa 0x19d411b859910b2 0xc423e81750eee)))) (q (q (q (w 0xc636485f907aa 0x8de027810912f1 0x7ea153c55518bd 0xf244e782d51ac6) (w 0x369c26180d50496 0x145436884b3098e 0x244211bc23713c6 0x13c511424b8a1a)) (q (w 0xd8c3838068809f 0x7bc66d40699dee 0x13c03489cf16ce 0x131436a83c9138a) (w 0x236c25980ed098e 0x14544dc82370a42 0x6e3a3801a809f 0x31a027c023009d))) (q (q (w 0x71c02740698e8e 0x14fc2978010809f 0xcb419f87a8818f 0x8de6708010838f) (w 0x42161c5890835 0x932166c4ed1b06 0x3c60f424d801e 0xbc600783c485b7)) (q (w 0xb02184c00f0851 0x3c67542c1801e 0xc4e0078638861f 0x3fa218cc00f0ebd) (w 0x3c1df431d801e 0xd360078a02863f 0xb421aec00f0b25 0x3c1c742d1801e))))) (q (q (q (q (w 0xaee00782ba86bf 0x77a114c00f0451 0x3c18841df801e 0x16e007805a8623) (w 0x2a62020c00f0081 0x3c01e4365801e 0x3e0078042807b 0x3154021ce8d0f25)) (q (w 0x2dd4127437185aa 0x8147e1879d1812 0x7841b880d701b2 0x27140f78a5b139e) (w 0x1b4425980351636 0x7be46d8a2313be 0x15142aa8d0311f5 0xdc616a8792849f))) (q (q (w 0x37fc12783df1989 0x19244408ad51426 0x236c4e78a2315f6 0xa6c151437b93be) (w 0x278c1bd8a2313be 0x7be4dc88db03de 0xccc13687d915ed 0x7bc46d89cf13be)) (q (w 0x31ec681426d9372 0xb8c55a839111f6 0x7ea151c3ef010e 0x7bc13682a30426) (w 0x7be4ef88db1372 0x7ba109c7fb0f51 0x70400d41ef8046 0x9b60ce82588037)))) (q (q (q (w 0xb5406b80d9080d 0x82c4fc826d0547 0xde457b8aef0fb2 0xccc4cb84cf0722) (w 0x82e46d819d05aa 0x3e241c483db11f5 0x27147e1827b19fa 0x7bc39e88db006a)) (q (w 0x9b651189cf12f2 0x278c1a0802103f5 0x288c4e788db04da 0x3b6403f81f483f7) (w 0x273a0d7c5f7035e 0x7d64dc81fb0416 0x296c68a834d1a25 0x232c36f811319c2))) (q (q (w 0x1b4458d899883f7 0x278c46580890966 0x23ec46d8389142e 0x26e41f7824f03f6) (w 0x7be01181ef03ea 0xa9c47d826300c5 0x18e4ef81ef1446 0x1ce40face5913c5)) (q (w 0x277c4dc806303de 0x7d40f74063939e 0x93e07681ee8417 0xc5c4e281e118a5) (w 0x35ac35786c118f6 0x2664033813718c2 0x93c6fe87270256 0x23ec08983db09ba))))))) (q (q (q (q (q (q (w 0x18c4dc820b168e 0x25e410282d5036e 0x82e4e78a2303de 0x3741b28ab51a01) (w 0x684089842509ba 0x3fc3aa41a183de 0x2c640fa424f8206 0x7bc0d088fb04db)) (q (w 0x26e41cb811d010e 0x9ec1cb821684f7 0x18e011820b00c6 0xdfa105c5551921) (w 0x1b7c08980f71bee 0x37dc48840f78966 0x1b541a980fd04ba 0x1b343e689c505f6))) (q (q (w 0x27ec1c485551136 0x3dc4f188fb0966 0x13c16a8e5901da 0x26e403186df03de) (w 0x9b40f740f793be 0x26e4553817484db 0xe5c0d088fb04da 0xb8c0438a230832)) (q (w 0xa7a0d0c06307de 0x1f143e688351136 0x2ee46ca426d85f6 0x1bc44e28b9f03c2) (w 0x13c4f389e30536 0x13e41e481a113be 0x18c07b8aa702ea 0x3dc10b81a081ef)))) (q (q (q (w 0x1f3458f8a5681ef 0x27ec0fe889b1dfe 0xe241f786df168e 0x23ec0f782d503ea) (w 0x26e403180f703f6 0x221402b89988343 0x3dc2f581a1154e 0x15e03188cb07de)) (q (w 0x82a031c1190611 0x3bc70a40f78712 0x2362077c379066a 0x10c62d41a19cb2) (w 0x2600482228087 0x25b2021c2d50085 0x128c59e41ef8046 0x17e41ea80311046))) (q (q (w 0x7d601189b68063 0x88420d84991045 0x211c1c287a300ce 0x16642dc85cb03b2) (w 0xf3c32488210c76 0x298435f82f283f7 0xf3c0fd874d0062 0x239c1ed85e10022)) (q (w 0x17e410283730712 0xc3432486dd1dfa 0x239a018c21d083a 0x208c1c480d51082) (w 0x192434583730086 0x874018896f083a 0x23a018c30d0542 0x2fda021c555032e))))) (q (q (q (q (w 0x8c1bc89b1039e 0x36ac4e881e105aa 0x44e680310542 0x3eea0fdc001137a) (w 0x7ea105c79b064a 0xd401882a1005e 0x6844f041fb80ae 0xb541bc80ef039e)) (q (w 0x7d4150803103c2 0x13c02b81fb1386 0x1244b74031806a 0x20d43a988430bea) (w 0x1f143e48b2b156e 0xe245a382f912f6 0x44b882d5040a 0xfe01f89d083eb))) (q (q (w 0x7ee479839111a9 0x2c44228d1d14b1 0x88c3b687ad015e 0x347c3ce832d056a) (w 0x6bc4b781e10042 0xf6c2f08011086a 0x8143c7869711ce 0xa8407582d503ea)) (q (w 0x1bc44b9800112e2 0x133c33381cd061a 0xb441ea8acc815f 0x20c2528d9f0836) (w 0x372c4e388bd11ba 0x210c3ec80490cc6 0x27e455b88350ea6 0x8145a187c50f92)))) (q (q (q (w 0x377c00080ef13a2 0x2be15080af0bfe 0x235a058c30d03dd 0x2bc0588ddf01de) (w 0x13c02b80310542 0x10f421c89f48063 0x1aa4266404f8882 0x196c049824c80af)) (q (w 0x4e422a86910cb2 0x11840b781711a2a 0x24aa049c0350bd6 0x311c38540af88ee) (w 0x2aa058c6f10f76 0xb6c6d740ab87da 0x2a47c58485055e 0x276403280ab1176))) (q (q (w 0x287c070899907e6 0x2a60d58b67063a 0x2ae03d80a5017d 0x175c1f5847d1176) (w 0x14547c4853d0b06 0xc6446d81ab0152 0x20c60582308273 0x2aa0e6c9c500ce)) (q (w 0x66c1f588bb091a 0x2a409c8f890a7a 0x23ec18c81ab11b6 0x7f40e6854f0712) (w 0x302417d82fd139e 0x1efc4fc885f1056 0xb547da87b70f7a 0x277c4d586d112f2)))))) (q (q (q (q (q (w 0xc44f18035138a 0x17400e40a99446 0x196c07082950076 0xc4c5b3831d075a) (w 0x3bfc0d58f8904ee 0x120c1b781fd11f6 0x284c2f582fb05fa 0x843db89cf13f2)) (q (w 0xd44e282d51f6a 0x288c01889ab0a9e 0x278c36880a900e2 0xd4146403b92f2) (w 0x288c01d805d93be 0x2ae018891a8153 0x77c13180ed0279 0x1c040d58b2111b6))) (q (q (w 0x4f62f582d5006a 0x3bfc09e89fb11f5 0x27e450982fd03fa 0x3ed41a587b7139e) (w 0xd44e281e105aa 0x288c05480311356 0x4e201dc9790076 0xabc0cd8b3f03fa)) (q (w 0xd44e2831911b6 0x5fc24c824a8153 0xdbc05d8f85030e 0x7f459f8b39052e) (w 0x2a445d809f13b2 0x153c62a89cf07e6 0xd44e281ab1356 0x3c43c880a98062)))) (q (q (q (w 0x277c0e6812b01c2 0x41c47d81ab01fa 0x27e44d586d10076 0x217c3a987b715aa) (w 0x3ed43df882b0f7a 0xc44f18035138a 0x3ee205dc9791446 0x130437e8313001e)) (q (w 0xfcc52984171a2a 0x4ac07080f1003a 0xb04783400f8bd6 0x266418e813f1f12) (w 0x3c03f8077024e 0x94626400f8356 0x1c400789cf040a 0x1ef43a988390176))) (q (q (w 0xd44e281e11f6a 0x288c07e89e30da2 0xec4bc810711f6 0x288a007c0311356) (w 0x24a012c00f00ba 0x8420789cf03be 0x3b415d89c50256 0x148446d80350996)) (q (w 0x17638081ab0a2a 0x50c59989d50005 0x22043e68b631426 0x1bc402e870d111a) (w 0xc44d589d70a9e 0x40447d800f004a 0x25e401889ab020e 0x3e511803b01fa))))) (q (q (q (q (w 0x9612187c70ea1 0x271469382df10b5 0xee24282af006a 0x5ec33a85191dcd) (w 0x17615784850bae 0x26644fc87530151 0x287c07087b70f7a 0x5845b3831d0f26)) (q (w 0x1b440d5800f0a2a 0x218c423882f05aa 0x275c18c88db014e 0x26ac5118035138a) (w 0x24e4bc803113c6 0x287c6fe80a9095d 0x19b43d6875b003e 0x27e43a980c50ea2))) (q (q (w 0x1e4c3db87bd0f7e 0xb54368815102b6 0x17445d8083108e 0x29c417883b10c6) (w 0xcac19e89791446 0x236c01a89c5001e 0x26ac05589e30632 0x265c4eb89df0062)) (q (w 0x1ec1f58f888153 0x1ee08f8a1f063a 0x27c35283cd017d 0x37f407080f11332) (w 0x160c09c847d00f6 0x22ec04180930152 0x6ac055899700ba 0x218c41d882f0da2)))) (q (q (q (w 0x29c423876d139e 0x271419e89df13ae 0x25e44d58a23006a 0x278c18c88db0656) (w 0x287a02ec00f0062 0x37f4052848d1472 0xec23088bb1222 0xc8c51180ed04c6)) (q (w 0x236c4bc81ab13be 0xee007805d0682 0xe2407b81591c55 0x9b202ec2d5020e) (w 0x78416a81070712 0x26ac4ef89971446 0x271401d88fb0156 0x4ca01dc031006a))) (q (q (w 0x38ac0bc8481013a 0x41c1c4833d00ba 0x6f447d88db1176 0x265c0c581ab036e) (w 0x9dc22c897913ae 0x3c191803b00e2 0x26ac2a789e30da2 0x273a02ec2d50062)) (q (w 0x8a468f86851692 0x4fc37f82971e12 0x4c4e2835d076a 0x273a03dc2770916) (w 0xdbc1d48f071f96 0x4c4e2827700f6 0x6440aa82fa80f7 0x1ec47d81070712)))))))) (q (q (q (q (q (q (q (w 0x4c4e280710da2 0x25e4007832313c6 0xc44d5854f0076 0x4e02e8a2305aa) (w 0x150407680571bc9 0x17400988da80bb 0x25e44f1803b00e2 0x1db468d8c088027)) (q (w 0x226c0fe8e4a80bb 0x1744e782d91dfe 0x1c622c82d50cce 0x13246dc840f00bd) (w 0x1adc35786c108aa 0x12dc069816b0cae 0x3f40958f09026e 0x2714230891100e2))) (q (q (w 0x6dc01a80ed04c6 0x1c0401d832312f2 0x1bc42a7834111b6 0x288c01287af10ae) (w 0x275c19f80311356 0x3e0078013065a 0x23ec1c48f5513f5 0x4c01889ab001e)) (q (w 0xde416a80d0801f 0x150407689868027 0xd44e2801311b6 0x275c4cb89df0e9e) (w 0x153c00783970af2 0xc44d589e30da2 0xde416a8b4c8027 0x1d6c11987308077)))) (q (q (q (w 0x35c02686f91426 0x33e43ec81e703ca 0x73c12c8f1b0706 0xb540ce83331b96) (w 0xfb4529405f86f2 0x1c608e8177006e 0xc9402e8db9139d 0x1c413180370662)) (q (w 0x1afc68a804b020e 0x97447d89990d6a 0x3b46f88b931ef2 0x271402f88db0632) (w 0x278c3688013006a 0x153c00789d7132e 0x33e2009c0311356 0xcd43788ee90afe))) (q (q (w 0x153c00783790026 0x52007c0311356 0x5604f801381c2 0x203c6b28a8d1221) (w 0x27c059407b835a 0x3d0414b82b11176 0xc745b380d50026 0x1ec3a486d10a66)) (q (w 0x23ec0d6833313be 0xe5c4d588db010a 0x1ee00789b90062 0x29b2049ca23010e) (w 0x157427a89d50ffe 0x1f3455b889b1d3a 0x287c47d8c390f8a 0x4b435c864b138a))))) (q (q (q (q (w 0x3c4dc89ab13ae 0x27601889df05aa 0x30e43e6889b1855 0x21c04e409f91f6) (w 0x89a049ca230126 0xb1c0408e2f002a 0x24ac2c74015835a 0x38bc00a817d014a)) (q (w 0x22ec25382c70102 0x4d44f180db0332 0x288c1cb89d7035a 0x5600789b90126) (w 0x26ac00a808511f5 0x163a00aca230062 0xe475b82451cfe 0x316429a81b91b5a))) (q (q (w 0x12dc2ed408181da 0x287c325807504c2 0x3b400789b90102 0x6e476289e3013e) (w 0xc44d5801511b6 0x24c511800f1372 0x96c057802c802b 0x191c16484a70386)) (q (w 0x26c39989c51176 0x1e2444d8fb5008a 0x1f2c3e680d9156e 0xe24507836d0f8a) (w 0x151475b88fb020e 0x278c56886f10682 0x704079874717b2 0xc44d589d7132e)))) (q (q (q (w 0x236c00789b9002a 0x23ec7f288ba805b 0xc44d581ad037e 0x20600a800f1372) (w 0x3b143e2851313c5 0xb44bc80811b52 0x3c4dc89d711b6 0x4b44e2408185aa)) (q (w 0x26e400a8d1f010b 0x112c0424093801e 0x3c4dc8015010b 0x103403d409b93be) (w 0x26c4f18a331f7e 0x5cc0d6858f02ea 0x27646d800f1372 0x27e4f180f312f1))) (q (q (w 0x2a647d897f043e 0x26ac00789b9013a 0x277c15788db0062 0x1ea04ec0151176) (w 0x28cc06f8333039a 0x24c4e7809b13c6 0x26e400a81731d6e 0x2a446d89df001e)) (q (w 0xc44d5800f1372 0x277c157809d11b6 0x278a049c0151176 0x236c04985330136) (w 0x9fa049c00f1372 0x26e0748a1f0756 0x4ec04d83af02dd 0x6e42c8858f02ea)))))) (q (q (q (q (q (w 0x85c00789b90a6a 0x3cc10b409b802a 0x5400789b913c6 0x2a61318eb6813b) (w 0x2744bf88fb0136 0x3c4dc80311356 0x36a049c0930137 0xb44bc409d8332)) (q (w 0x22ec4eb809d005b 0x6b476289e311b6 0x27600789b90126 0x25e428a89f31269) (w 0x2ae2508ad90b1e 0xaac1be8f191971 0xd44bc89c50666 0x3c4dc801501e6))) (q (q (w 0x63401889ab0aba 0x22ec46d809d11f6 0x278c4f7802c815f 0x5404e88fb015e) (w 0x24c45d80311356 0x25e428a80ee805b 0x128400a8ad915be 0x26e443289e3029a)) (q (w 0xb40548173001e 0x276049800f1372 0x23ec4f7890312f1 0xb443289e3013a) (w 0x26e400a88bb0126 0xb601889ab001e 0x20c079807b12f1 0x1ee00789b9005a)))) (q (q (q (w 0x236c03d808513c5 0x277c00789b9002a 0x114c75b407b8136 0x128c56c81c309fa) (w 0x1ec00a82170106 0x3e00789b9005a 0x3c47d81070101 0x26c03d80311356)) (q (w 0xba47d982ec801f 0xb60188104802b 0x290435886b50391 0x17c4de407b8d8e) (w 0x3ac4e4821d006a 0x25ca040c00f0002 0xc00a4085861a 0xe1c1c0866d1226))) (q (q (w 0x2a3c79585d10f6e 0xb5407580850007 0x204150802f040a 0x24e016800f0a9e) (w 0x76406a88e11385 0xccc01d825900be 0x153c04989d3083a 0xee007802d01d6)) (q (w 0xa02fc30d12f5 0x153c51182d5040a 0x67410e841d010a 0x3c01680eb0076) (w 0xb6186896e8007 0x232201dc0351379 0xd4469830d1eba 0x446a8031119e))))) (q (q (q (q (w 0xc049c8d9001e 0xc344bb40038016 0x74c0ba80608137 0x14cc36b807b0bf2) (w 0x15e446b80618e6e 0xc0203dc003001e 0x3c181834104a2 0x112c180409d883a)) (q (w 0x1074007809d061a 0xa84007409d80f6 0xee39c803a8153 0x3c00080af9b56) (w 0x33f442385248167 0x3bdc7e189750c52 0x274c4d489c3040a 0xc409680b3139a))) (q (q (w 0xd04001800f0002 0x24c054809d00f6 0x1ee186800e8007 0x25ec18c82a711cd) (w 0x403d896d12e2 0x10745118003001e 0xce6e2803280f7 0x418c822b11e5)) (q (w 0xc00582ad001e 0x61403d80a9005e 0x82a017c031001e 0xd441438b811d3a) (w 0x276c13381e105aa 0x4054802f13a2 0x1ec018800f030a 0x20cc01a8144805f)))) (q (q (q (w 0x1902049c54f16da 0xf241508093020e 0x27842a080ed098a 0x1ec01789cd136e) (w 0x614001814d0002 0x1b5a017c031001e 0x3c017822f01da 0x135c604402f8006)) (q (w 0x87410282190ba2 0xbc082800f0a9e 0x2bc05480310016 0x3c00080a9005e) (w 0x6d40f9812a80f7 0x1f145d288b90106 0x270c150894f0fb6 0x26c19a80ed006a))) (q (q (w 0x4005807b139a 0x1ee0178003001e 0xb2049c30d11cd 0x874150803315ae) (w 0x1ec29a800f005e 0x94401d402d8006 0x4017802d066a 0x30e447c402d801e)) (q (w 0x1f1407681b9063a 0xa8401989c31262 0xb44d4841d066a 0xc4365807b0a6a) (w 0xe0178003001e 0xb639a874312f5 0x203c03c8be30021 0x1d0426c402f9ada))))))) (q (q (q (q (q (q (w 0x2ae2019c035135e 0xc8c55887350a82 0x2c6402580ed13a2 0x3c00088f303f6) (w 0x2f7c010403b8006 0x17fc3768ef70d62 0x874016805f0602 0xb60078003061a)) (q (w 0x20401d831911a9 0xee007800113a2 0xad402e806b0691 0x954111832d038e) (w 0x9401081e11dee 0xc041028d1f0f3a 0x4140758085043a 0xc333830d0062))) (q (q (w 0x401f4021801e 0x960018667001e 0xfe38080210616 0xbe3a081ad005d) (w 0x1bc458686b50199 0x3c36580030066 0x94102833505aa 0xb2025c0a90e02)) (q (w 0x2a400786cb0042 0x210c02483008043 0x1f2455b88350ea6 0x8140498ac50f8a) (w 0xc3410e8105005e 0x840058003001e 0x234a010c0a90062 0x372c01a8267012e)))) (q (q (q (w 0x1d4c42187d90092 0x1f244fc8ab7106a 0x3c01d8cfd0f8a 0xc4082854f0152) (w 0xfc001802106f2 0x3ec05a402d8152 0xb4005874111ae 0x12a001c00f0006)) (q (w 0x2a408280250696 0xcd43808031005a 0x33f2001c0210006 0x2742007c2d503d6) (w 0xb3c46e40219132 0x26b4079896a804b 0xcc40398e6e805b 0x241c0b482fa805f))) (q (q (w 0x2cca018c2d50702 0x38040ae823d02d2 0xa01dc33506f2 0x14f4094403f89e2) (w 0x27440b388d48093 0xba42d287d28097 0x17643d8b6310e2 0x26f202fc02d133d)) (q (w 0x343a035c0211c46 0x1bc4d2407382ea 0x206023805e80f7 0x28c398869904ad) (w 0x2161bc81930c26 0x195410082470e55 0x32c54680788127 0xdc3518010812f))))) (q (q (q (q (w 0x14d46398da100ae 0xd0c3138cc08137 0x26e0d3809a813b 0x1ea2051c8f111a6) (w 0xc1400e40a9849e 0xf4c187856f0232 0x259c264852d0092 0x72057c6d10966)) (q (w 0x1d45838c2907a6 0x338c6624075823a 0x26b2059ca8f1812 0x2ba205ac00b033e) (w 0x6c4b84007800e 0xfac24484188037 0x84414980648177 0x109406e801d07e6))) (q (q (w 0x38040fe80fd09ba 0x21c00186e11686 0xc0b686e280cb 0x4244b540bf81d6) (w 0x26a405a80bf018b 0xaf4043811a816b 0x39e41518e528197 0x39416a8b6301d6)) (q (w 0x1b8c43d87cd06f2 0x3ac0b640cd8006 0x21c171807281a3 0x278406681a080e7) (w 0x34600186e301a2 0x32c068810912ed 0x33402540cb816a 0x1f345b189fd0076)))) (q (q (q (w 0x2724371887b10e2 0x273400d80d18006 0x6e00580b50196 0x1bc430e8d5d0189) (w 0x6e405d8064816b 0x334467808705c6 0x2d44d6805f01e6 0x21ec43887cd13fa)) (q (w 0xc00586670dc6 0x6e00d89a31342 0x344032caa700e5 0x19400d40738036) (w 0x19608489708037 0xd400580730036 0x1d408684248037 0x1ce0d680030dc2))) (q (q (w 0x137c3e6889b13e1 0x30bc5c78e01140e 0x306400983df00e6 0x11c2678087110a) (w 0x2fc1bc83970006 0x239a03ac01b0016 0x2214084801300e6 0x2f6403c8ad080e7)) (q (w 0x1ca03cc1c10e8e 0x1d4084897b12fe 0xc00d80470016 0x1d63a4809680e7) (w 0x6b400186e1072e 0x27844bf88f9083a 0x6c005804700e6 0x151404540738006)))))) (q (q (q (q (q (w 0x24b402888fd08fa 0x284c30c885f1686 0x21bc43b87cd041a 0x271c03786e310f6) (w 0xe5c3a48379017e 0x11c33380eb0dc2 0x1be00d800b0006 0xc33386e100e9)) (q (w 0xc0238109035a 0x1bc53b801b0016 0x1bc735898e80df 0x1be03980030036) (w 0x1ce5b383d30585 0x35407688a31321 0xd403740758006 0x3b412488c880df))) (q (q (w 0x354212408b81aa 0x38340d6832f047a 0x84370897f11e6 0xae41cb84cf0006) (w 0x2c267806f023a 0x273205ac0870036 0x8419a80b506b6 0x26f4001801b099e)) (q (w 0x1bc032803500de 0xbd41e981da8037 0xb8c04383ef0112 0x19603e801a8043) (w 0x9e174802705d5 0x1f6402689f90545 0x372c1c18aef15f2 0x3ac0ce83330722)))) (q (q (q (w 0x302026c37905aa 0x1afc01b82f1024a 0x2e4c7bc8df10d6a 0xc4d6802504c6) (w 0xdc22786e2806f 0x170400d80eb009a 0xde417180210006 0x170400d800309e2)) (q (w 0x1704278801a806f 0x844b5401b8006 0x6e084801b006e 0x8608983db046d) (w 0x156c2ab815f0f55 0x333c4ca860b0882 0x3ac00186e90f42 0x1ca01bc379066a))) (q (q (w 0x25c1978749023a 0x2d8c0d6808b084a 0x1b8c01b887b11ce 0xfc04380470dc2) (w 0xfc005800312fe 0x6b421240378212 0x380401f80fd0016 0x23f4370897b00ea)) (q (w 0x1b8c43d87cd131e 0xdc0848003008e 0x17423280c2806f 0x264466787e70c4e) (w 0xd44d086e30dd2 0x1bc44d282d506f2 0x31401b83350006 0x122c038404d806e))))) (q (q (q (q (w 0x9744d4801d19e6 0x37c457f8f791726 0x214012864901da 0x1f8c36880cd005e) (w 0x1f3413c8ad516c6 0xb544378a1310f6 0x26b437188771346 0x6c0018037009a)) (q (w 0x139a01bc037018a 0x237201ecd25007a 0x1b8403a88fd02ca 0x380407e84cf019a) (w 0xdc371887b0f9a 0x29bc064404d8006 0x2bec4fd88c911ce 0x2d8c00186e10116))) (q (q (w 0x284c43889fd10f6 0x2bb401e405d90de 0x1b4458d8c7911ce 0x2a4241403d8966) (w 0x79401e8555016e 0x39644648fbd148a 0x166c3b3805d12f6 0x25cc18082d504f2)) (q (w 0x1f3443b80eb12e2 0x284c56a887b16c6 0x6c01b86e310de 0x1f3401d401b8006) (w 0x21c44fe887b16c6 0x21bc509801b0326 0x323201dc0030dc6 0x2bc74d80130ada)))) (q (q (q (w 0x396408b88bf07b6 0xec2598b63009a 0x3f454f84cf019a 0xde443d87cd1c02) (w 0x1b8c4378a130036 0x234a01ec0370006 0x396439181110c62 0x11044b482670da2)) (q (w 0xacc24085830a2a 0x2cdc3b980290f6a 0x31b407f827904e6 0x1941738b270aaa) (w 0xc9401e8173029e 0x3f40138a9f0646 0xbc70080e518ae 0x3ac16a8379019a))) (q (q (w 0x1e2c3e687e310ee 0x21e4415887b16c6 0x21bc509801b0326 0xc01b84cf0dc6) (w 0x42401b826f0076 0xc37082168037 0x11a46d940278036 0x32b41e98b670826)) (q (w 0xcac098402987de 0x24407f85bf0df2 0xb541c4830705f6 0x21ec3e6887101d6) (w 0xbe001801b0dc6 0xde03f88cb0039 0x6c4d88c4511dd 0x6dc07687268077))))))))) (q (q (q (q (q (q (q (q (w 0xbc469403d804e 0x2ea41e4836311e2 0xbc007404d8036 0x2d8c3e6801b13f6) (w 0x23c44378a1310f6 0x1a9c02680d51fa2 0x20d401383971b0e 0x21ec3e6803b10e2)) (q (w 0x284c0498035198e 0x6c371886f15aa 0xfc408a84e70a8a 0x2352007c03d0006) (w 0x3c479802f007a 0x4542738545198e 0x1b8c4378a1307e2 0xe24478400f8006))) (q (q (w 0x1f3400d8cfd1fa2 0x2b54438883510f6 0xc371803510de 0x21ec3e680b2807b) (w 0x6c371886f15aa 0x34c2026c6490006 0x8e4095825300ce 0x16fc00e8b3301ba)) (q (w 0x3f407f81b709ba 0x1d4424188d501ca 0x2dc4fd802f0712 0xf447989c90aaa) (w 0xe5c075803b001e 0x21ec5b187cd004e 0x6c371886f1426 0xa400e400f8006)))) (q (q (q (w 0x3c04480371196 0x29f40c081ca801f 0x1a456c87470a8a 0xc371887113fa) (w 0xa6013800f0382 0x109c1b286b1000d 0x139c26e84ed059a 0x28342a280fd06d6)) (q (w 0xbc1c489ed11aa 0x284c02688f31392 0xa40ab81c110de 0x21ec3e680170de2) (w 0x279c00d80030dc6 0x9a2003c027001e 0xc56c88850e4a 0x2a9c0ba88cb004e))) (q (q (w 0x151435f8c22802f 0x7f407e8d3514b6 0xfbc36f8b39141a 0x23c428488fc8053) (w 0x13e41e480290712 0x1f3400b81570536 0x284c438883510f6 0xc00d86e310de)) (q (w 0x2a9c0ba802713ce 0x252003c00f000e 0xc8407680111bfa 0x45c133400f84c6) (w 0x15b406a80110f26 0x326464687270d62 0xf6c01381ab0036 0x5e25982d5000e))))) (q (q (q (q (w 0x6c4e88fd1138d 0x2b54438883510f6 0x395c057402990de 0x5c0098029006f) (w 0xd443d8b63000e 0x23547e888d28027 0xd4007801315f6 0xf6c08980270036)) (q (w 0x27f441a887b000e 0x3e4378ad510e2 0x5040c183ab06bd 0x15b479e8c8d003a) (w 0x8400886a70d66 0x44c00d81af0bee 0x1c1ed80270356 0xc00786e28027))) (q (q (w 0x26c47e889ae802f 0x20d443d8013002e 0x1b8c4378ad510e2 0x26c2009c0030036) (w 0xc371804d001e 0x336c009802702ae 0x1e01180070226 0x54a007c055117d)) (q (w 0x11c47e401387ea 0x5e003800311da 0x1b442a080fd063d 0xbc4d68a0d004a) (w 0x21ec3e6898f0712 0xc003807b0dc6 0x80c0048b768043 0x5419e80d701ca)))) (q (q (q (w 0x7847da83711f7a 0xd418c88a7119e 0x1c001801b01d6 0xb545b187a30f9a) (w 0x1f343a8803f135a 0x1ec00d86e310f6 0x8400b8003000e 0x3b404d4009804e)) (q (w 0xc0038025002b 0x8405382668043 0x2c03d898f002e 0x1c1cb805f0102) (w 0x6c371887b0f9a 0x2601380090006 0xaa00bc3590005 0x116416c40218062))) (q (q (w 0x189c2308d1d19e6 0x3ed41a282710646 0xd413189a11fa2 0x284c56a883501d6) (w 0x233c378840b10de 0x843b988510f5a 0x1d4443889fd15f6 0x11400389a50f9a)) (q (w 0x6c371887b16c6 0x1c00b88ed0006 0xd416f89a08043 0x82014c0070036) (w 0x1c00b88ed0356 0x8601a88f0802f 0x233a00bc03f002d 0x26844d480551206)))))) (q (q (q (q (q (w 0x21ec07580350052 0xc00d86e310e2 0x269400b800b072e 0x240c0074007800e) (w 0x3ac0ab80790042 0xc00d86e310f6 0x263c00b800b072e 0x1c371887b0f9a)) (q (w 0x1e44e9400f8006 0x5c005800f11ea 0x1b8c43d87cd131e 0x28a007c003000e) (w 0x12014c03504ea 0x92404880d701b2 0x19b45b1886f01d6 0x1f3400d82d50006))) (q (q (w 0x1f344c7802910f6 0x6c43882df10f6 0x151442640058016 0x1f546638c870a2a) (w 0x21c44fe800f000a 0x21dc42f886f1426 0x2c0e080030dc6 0x9c0048007002e)) (q (w 0x162a2880a8007 0x54c01085551b9d 0xde410281d507be 0xd8402480bd00d6) (w 0x72003c003015a 0x1b7c21f83f50f1a 0x3e00185c88013 0x1d3c1d283670349)))) (q (q (q (w 0x5e001857906f2 0x6e001828f1bb1 0xa3c17b86c30291 0x6a010c00301f2) (w 0x5a00dc54100ae 0x26a437087a7055a 0x3e400d4017808e 0x7640a4401b8006)) (q (w 0x7fc586822105a6 0xc8c19482251512 0x1e8c4fe8a750482 0x21c46f187e30f9a) (w 0x1f9c371860d10f6 0xc1bc86f101d6 0xa600181ec804f 0x2002015c9f90365))) (q (q (w 0xbe17f82fb03fe 0xdd4669828514d1 0x15f470740318de2 0xf62aa82be8077) (w 0x1640718063018d 0x16201fc0030966 0x333a022c0030a6a 0x161bc86e3000a)) (q (w 0x1fda026c37904bd 0x32ec1f3810b0efe 0xbfc32985c305ba 0x8141ab8cb5161a) (w 0xde456a887b0f9a 0x1ca417c405590de 0x115a02bc69d048e 0x161434a40598006))))) (q (q (q (q (w 0x854145828315c6 0x123c44283eb1dfe 0xc07c405d8cb2 0x18e00180f480bf) (w 0x7a2032c00302c5 0xc14740678006 0x1ae001820880d3 0x2aaa037c0031515)) (q (w 0xc17040718006 0x1d6001831480e7 0xd5203cc003068d 0xc1b0407b8006) (w 0x1fe001836680fb 0x142a040c003041d 0xc05e40858006 0x22600180ac810f))) (q (q (w 0x742045c00301cd 0xc13e40918006 0x256001834e8127 0xc4204bc003093d) (w 0xc0fb409b8006 0x10600180408147 0x522006c0030019 0xc06740a78006)) (q (w 0x236001808c8153 0x30ca001c0030031 0x81401540199c42 0xca419c82808057) (w 0x2b653a8ccf0fce 0x1cbc17f8ce304d5 0x1f3410280571426 0x15e4378ad510f6)))) (q (q (q (w 0x278a057c3791745 0x1a7458640b391ae 0x27e41bc81ff1d4a 0xa444d540b59426) (w 0xddc0c783a48177 0x268c4b489a0817b 0x1a1c1e480c1020a 0x1afc259861b0d06)) (q (w 0x6c26280910d6a 0x17c03f80211562 0x28200dc0350a82 0x71410382350476) (w 0x1de39380771496 0x8fc18d81f90115 0xd403e8079028e 0xfdc23b807680f3))) (q (q (w 0x122c03c801d022a 0x1de001808700f6 0x333c4eb821309e5 0xca444d87e306ea) (w 0x155401e89eb0672 0xf6378819706fa 0xf601e800511f5 0x239c1c480570dc5)) (q (w 0x23ca01ec03d12f2 0xf601e89cf06b2 0x239a02bc2b716e5 0xc8c02b89791546) (w 0x28c51c814b02d6 0x4842a2847708d2 0x1e341cd8cd70072 0x10fc00483f51bee))))))) (q (q (q (q (q (q (w 0x31c044803d0dbe 0x12cc033854104ba 0x14540068073010e 0x1ec004403980fa) (w 0x14b400684b300ee 0x32b2004c07d0092 0x224673803d0a06 0x1f400680390012)) (q (w 0x262598067010e 0x2734371804d0019 0x25dc4ef881119b6 0x42004c0670012) (w 0x12404d40399b72 0x17ac4ad8eff003e 0x2db43d489a3049e 0xa640fe8205094a))) (q (q (w 0x22bc4378337064e 0x1b8c550887f1b9e 0x26940cb8379116e 0x22400d802500e2) (w 0x23b45ae8379199e 0x244b581051352 0x2352004c00b01d6 0x12cc03d8a5b007e)) (q (w 0x34002801b8226 0xde404486f10886 0x7e0438036800b 0x210445d4005800a) (w 0xf7c01587d90cc6 0x3469a84e7139e 0x21c001811318f6 0xcba002c00506f2)))) (q (q (q (w 0x12946fe841b07a6 0x22bc04380830bd6 0x1543f189a30cc6 0x5cc03886e310f6) (w 0x1600281051352 0x34d41ef806d12e1 0x44c69284e7001a 0x25bc4bc896b0006)) (q (w 0x2c0048035000a 0x43c03d801c800b 0x62443f4009822a 0x2241ca8e5911e6) (w 0x1e156803d000e 0x12cc36f87991a69 0x14006800700fa 0x110c057801a800f))) (q (q (w 0xde400f80890de2 0x6c00480068037 0x44c63e4007800a 0x273c36f804311f6) (w 0x12cc001800d072a 0x140038035138a 0xaa40818e3a8007 0x2dc6c08dcf00a2)) (q (w 0x15540218b270906 0x21ec3e687e306f2 0x1e371886f1426 0x145400b8c9f1359) (w 0x2684333831d00e2 0x6a401a808700ce 0x27f44d2800711da 0x1f8c77788af10e2))))) (q (q (q (q (w 0xde44d086e310f6 0x1400189ab006a 0x19a45b240038016 0x31b41c4872f0b06) (w 0x25bc47381890aaa 0x31544b84007806a 0x1240038013001a 0x284c41580891cb2)) (q (w 0x21e441a839915aa 0x14544b7887110de 0xd403983c900fa 0x25ac4bc896d0dc6) (w 0x3c01480050006 0x1610284948007 0x12b45e582a50109 0xb2c64b86f1040a))) (q (q (w 0xe2a003c6490c3a 0x27a44bc4009806a 0x135c0d18ada8027 0x8141bc82ff161a) (w 0x10ec0ce8582802f 0x8465288db0a3e 0x16b466081d903ba 0xf7c45d82ef0792)) (q (w 0x226c635866318ae 0x1f34421882b0fb2 0x5c3e487cb13f2 0x147a98653106a) (w 0x27142a782050b36 0xd41bc804713be 0x29c11d81f8802f 0x6e5298041042a)))) (q (q (q (w 0x12477f83eb0916 0x1ad435b84c700ea 0xf3401c401d806a 0x1ac26286bf096a) (w 0x1b046a1801a803f 0x3bfc1f58db90916 0xd400e801f0092 0x19c00b89cf0bd6)) (q (w 0xc023806f13be 0x3ac044804712f2 0x25ea00bc003001a 0x273a00dc979008e) (w 0xbfc0fe82051dfe 0x20c3e6812b01fa 0xde445d889b036a 0x442a782e514d2))) (q (q (w 0x1bc033825d04c6 0x148419d8ee8803b 0x13c44ef801d11b6 0x3426780130006) (w 0x4e00780170006 0x4a00bc3ff13bd 0x67404740138052 0x34023807f11b6)) (q (w 0x153c00d80890012 0x4c333874f0006 0x271445389c68037 0x1604372401d806a) (w 0x29a4156808f112e 0x242a784f112f2 0x4c006801b0006 0xe0058029001e)))))) (q (q (q (q (q (w 0xd44d080098046 0x1c7c0318e028017 0x14cc01986b10d6a 0x1cec00584cf003a) (w 0xc2bc89c700ca 0x42009c0351386 0x640fe8eff0126 0x23fa00cc003012e)) (q (w 0x17ac049831d00ba 0x6b404b808700ce 0x26f400c88f1006a 0x2a44e183791e1e) (w 0x4c0058003001a 0x3c4e2400b806a 0x652005c0350016 0x2544d440138046))) (q (q (w 0x13bc05840138026 0x15e470d85590132 0x1f9c3068ccf0006 0x66371887113fa) (w 0x86a00dc023119d 0x75c04e8b0d0032 0x119430680eb040a 0x1f341bc8ccf0fce)) (q (w 0x27f4216883510f6 0x2c37886e310e2 0x17c16980a68033 0x88400d8b0d03b2) (w 0xe74191833b03fe 0x640188a75015a 0x1e8c4fe8a13085a 0x21bc30687e30f9a)))) (q (q (q (w 0x1b8c3f3887b10e2 0x4c04486f1001a 0x2c075800306f2 0x4c00481048027) (w 0x4c00480588027 0x6602380888027 0x156c013401b8026 0x1b8c4378a1314d2)) (q (w 0x6c043801d8026 0xa4473401f801a 0x88c1e585ac8043 0x1eb43f6875b03c6) (w 0xfe414487b30f5e 0x75c04e8205140a 0x1e8c3e6859b17ba 0x21c44fe883510f6))) (q (q (w 0x2c371886f15aa 0x2322005c6f10026 0x17400840258052 0x25c463985eb063a) (w 0xa40438097035a 0xa44b9402780ce 0x8400580268057 0x21bc5098003179e)) (q (w 0x6c009800d0dc6 0x7e2005c01f01d6 0x5c404680a704ca 0x6e01a805f00ce) (w 0x22ec1be82d719d1 0x14cc09a890b11f6 0xa44bc80030e76 0xbc3ff84f4803f))))) (q (q (q (q (w 0x1f6444087cd0482 0x30ac30c81071136 0x1bc400980030af2 0x20c624402786f2) (w 0x2a0405582971176 0x4446d85150676 0x24c00a831d1d6e 0x19c378802912f2)) (q (w 0xc0d68097010e 0x2244eb802711f6 0x25e4009800d003e 0x2e007800b0052) (w 0x32008c02912f1 0x277c0438017003a 0x2c20e800b0026 0xab4006400b801e))) (q (q (w 0x20408288cf045a 0x2c33380030046 0x19240024013806a 0x4c04440058016) (w 0xc04a88ec8027 0xcba009c0130112 0x18bc3ee81f1011a 0x1a429d805f1706)) (q (w 0x140258e81119e 0xc2bc81ad001a 0xd4032800b0cce 0x22d200bc0130112) (w 0x16c4e781b100a6 0x2c0018ad31d02 0x14cc043831c803b 0x3e6200fc1ad00ca)))) (q (q (q (w 0x1cc409186f70c9e 0x36842a2856514ce 0x2c33380030b1e 0x3e9428b402786f2) (w 0xa741f580a50826 0x22bc04184a3004e 0x2ab45ad8337064e 0x21bc3f18a13016a)) (q (w 0x4144d186e310f6 0xab4002801d134a 0x2c1cb81ad001a 0x534009808901d6) (w 0x4e0018379002e 0x333c05c85151e69 0x41430e82c510c2 0x1d241bc80091342))) (q (q (w 0x2c33380130e02 0x4e01a8003072e 0x1601a80051379 0xb2009c00f0025) (w 0x5e00180130046 0x216429188131781 0x34bc56a8c9f19a2 0x315400382cb1796)) (q (w 0x1924256820506d2 0x1e005861d0de2 0x6e00d86c30089 0x4bc46781bb0212) (w 0x1ba437185150646 0x26944be800310c2 0x268430e801312d6 0xd400b800b0012)))))))) (q (q (q (q (w 0x2ec0038302803b 0x26944b5801d1356 0x5c004897d1342 0x64003c0350026) (w 0xca4606803a8013 0x1f8c42f8d19074a 0x117432885450aae 0x1f9c667887b10ee)) (q (w 0xde400686e3055a 0xe5c3a480070006 0x24380800b0cce 0x2a4009c0eb0dc2) (w 0x540104017806a 0xac0978bcf004a 0x284c07580070006 0x5c005800910de))) (q (q (w 0x12004c0130dc6 0xd400489c50002 0x2415089c48003 0x2f2000c001006a) (w 0x236c47d86190fb2 0x1c3338081003e 0x3415680030012 0x6a002c0350016)) (q (w 0xcec46d85350372 0x140598af30646 0xc00080090af2 0x3c005800d055a) (w 0x2cc030809e8003 0x2c33380030af2 0x42001c0010012 0x2c3a002c0090002)))) (q (q (w 0xe0464f8cd1009e 0x166c0eb82cb1796 0x19241028369095a 0x2a4015821d0c3a) (w 0x3400080eb000e 0x1400580030de2 0x6a 0x0)) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h28 h44 h52 h58 h59 h63 h64 h76 h92 h100 h106
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2693693 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3668,(R u1 Z5 1),(R u1 Z5 1)⟩,Z943,(R u100 Z1847 100),Z2691⟩,⟨⟨(R u76 Z184 76),Z3873,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1154,Z2026,Z2894⟩,⟨⟨(R u27 Z528 27),Z3982,(R u27 Z528 27),(R u27 Z528 27)⟩,(R u92 (R u76 Z1432 76) 92),Z2299,Z3158⟩,⟨⟨Z772,Z4085,Z772,Z772⟩,(R u63 (R u27 Z1566 27) 63),(R u44 Z2453 44),Z3441⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3752,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z1011 u28 28) u52 52),(R u101 Z1889 101),Z2766⟩,⟨⟨Z333,Z3898,Z333,Z333⟩,Z1193,(R u100 Z2054 100),(R u57 Z2927 57)⟩,⟨⟨(R u92 (R u76 Z597 76) 92),Z4004,(R u92 (R u76 Z597 76) 92),(R u92 (R u76 Z597 76) 92)⟩,Z1496,Z2345,Z3208⟩,⟨⟨(R u76 Z804 76),Z4125,(R u76 Z804 76),(R u76 Z804 76)⟩,(R (R Z1628 u28 28) u64 64),Z2537,Z3512⟩⟩,⟨⟨⟨Z87,Z3787,Z87,Z87⟩,(R u85 Z1064 85),(R u37 Z1913 37),Z2802⟩,⟨⟨(R u1 Z411 1),Z3941,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1223,(R u106 Z2161 106),(R u121 Z2943 121)⟩,⟨⟨Z657,Z4026,Z657,Z657⟩,Z1519,(R u106 Z2374 106),Z3307⟩,⟨⟨(R u76 Z822 76),Z4143,(R u76 Z822 76),(R u76 Z822 76)⟩,(R u101 (R u65 Z1692 65) 101),Z2594,Z3570⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3830,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1106 85),(R u37 Z1969 37),(R Z2853 u127 127)⟩,⟨⟨(R u106 (R u76 Z489 76) 106),Z3962,(R u106 (R u76 Z489 76) 106),(R u106 (R u76 Z489 76) 106)⟩,(R u121 Z1271 121),Z2213,Z3052⟩,⟨⟨Z690,Z4046,Z690,Z690⟩,Z1545,Z2404,Z3328⟩,⟨⟨Z898,Z4163,Z898,Z898⟩,Z1782,Z2646,Z3618⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3718,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u27 Z954 27),(R u100 Z1854 100),Z2700⟩,⟨⟨Z247,Z3877,Z247,Z247⟩,(R u85 Z1166 85),(R u100 Z2042 100),Z2903⟩,⟨⟨(R u27 Z532 27),Z3988,(R u27 Z532 27),(R u27 Z532 27)⟩,(R u92 (R u76 Z1437 76) 92),(R u101 Z2313 101),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z776,Z4089,Z776,Z776⟩,(R u63 (R u27 Z1572 27) 63),Z2475,Z3465⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3761,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u92 Z1020 92),(R u101 Z1894 101),Z2771⟩,⟨⟨Z343,Z3903,Z343,Z343⟩,Z1197,Z2061,(R u121 Z2931 121)⟩,⟨⟨(R u92 (R u76 Z608 76) 92),Z4009,(R u92 (R u76 Z608 76) 92),(R u92 (R u76 Z608 76) 92)⟩,Z1504,Z2358,(R u63 Z3226 63)⟩,⟨⟨(R u76 Z808 76),Z4129,(R u76 Z808 76),(R u76 Z808 76)⟩,(R u92 Z1637 92),(R (R Z2562 u52 52) u58 58),Z3521⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3810,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1069 85),(R u101 Z1935 101),(R u63 Z2811 63)⟩,⟨⟨(R u65 Z437 65),Z3946,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1228,(R (R u106 Z2167 106) u108 108),(R u121 Z2974 121)⟩,⟨⟨(R Z669 u69 69),Z4030,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1527,(R u63 Z2385 63),(R Z3312 u127 127)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4148,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1712,(R (R Z2615 u52 52) u59 59),Z3577⟩⟩,⟨⟨⟨Z147,Z3840,Z147,Z147⟩,(R u85 Z1110 85),(R u101 Z1986 101),Z2862⟩,⟨⟨(R u76 Z496 76),Z3967,(R u76 Z496 76),(R u76 Z496 76)⟩,(R (R Z1310 u28 28) u58 58),(R Z2219 u108 108),(R u92 Z3093 92)⟩,⟨⟨Z715,Z4066,Z715,Z715⟩,Z1549,Z2415,Z3337⟩,⟨Z906,(R u100 Z1796 100),Z2678,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3724,(R u65 Z23 65),(R u65 Z23 65)⟩,Z972,(R (R u100 Z1865 100) u108 108),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z291,Z3881,Z291,Z291⟩,(R u85 Z1170 85),Z2046,Z2908⟩,⟨⟨(R u76 Z543 76),Z3992,(R u76 Z543 76),(R u76 Z543 76)⟩,(R u92 (R Z1442 u91 91) 92),(R u101 Z2322 101),(R Z3183 u58 58)⟩,⟨⟨Z781,Z4094,Z781,Z781⟩,(R (R Z1601 u91 91) u127 127),(R Z2484 u108 108),Z3491⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3773,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u92 Z1032 92),(R u101 Z1901 101),Z2790⟩,⟨⟨Z372,Z3909,Z372,Z372⟩,Z1202,(R Z2086 u42 42),(R u121 Z2935 121)⟩,⟨⟨Z621,Z4013,Z621,Z621⟩,Z1511,(R u106 Z2366 106),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨Z812,Z4134,Z812,Z812⟩,(R u92 Z1650 92),Z2579,Z3540⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3820,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1077 21),(R u101 Z1939 101),(R u63 Z2815 63)⟩,⟨⟨(R u65 Z450 65),Z3952,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1232,(R u44 Z2174 44),(R u121 (R u106 Z2978 106) 121)⟩,⟨⟨Z674,Z4036,Z674,Z674⟩,Z1533,Z2389,Z3317⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4152,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R u106 (R u100 Z1752 100) 106),(R Z2620 u59 59),Z3591⟩⟩,⟨⟨⟨Z173,Z3859,Z173,Z173⟩,(R u21 Z1131 21),(R u101 Z1996 101),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u106 (R u76 Z500 76) 106),Z3973,(R u106 (R u76 Z500 76) 106),(R u106 (R u76 Z500 76) 106)⟩,(R (R Z1314 u28 28) u58 58),(R u44 Z2229 44),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z723,Z4072,Z723,Z723⟩,(R u27 Z1554 27),(R Z2431 u127 127),Z3357⟩,⟨Z928,(R u100 Z1800 100),Z2682,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3730,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z986 u91 91),(R (R u100 Z1869 100) u108 108),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R Z298 u69 69),Z3885,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1187,(R u100 Z2050 100),(R u57 Z2923 57)⟩,⟨⟨Z556,Z4000,Z556,Z556⟩,(R u85 Z1475 85),Z2333,Z3204⟩,⟨⟨Z791,Z4098,Z791,Z791⟩,Z1608,Z2488,Z3505⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3780,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1907 37),Z2794⟩,⟨⟨Z403,Z3914,Z403,Z403⟩,Z1215,(R u121 Z2102 121),(R u121 Z2939 121)⟩,⟨⟨Z647,Z4020,Z647,Z647⟩,Z1515,Z2370,Z3303⟩,⟨⟨(R u76 Z816 76),Z4138,(R u76 Z816 76),(R u76 Z816 76)⟩,(R u37 (R u1 Z1666 1) 37),Z2590,Z3564⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3826,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1085 21),Z1958,Z2838⟩,⟨⟨Z476,Z3957,Z476,Z476⟩,(R u57 Z1245 57),Z2181,(R u121 (R u106 Z2982 106) 121)⟩,⟨⟨Z681,Z4042,Z681,Z681⟩,Z1540,(R u63 Z2398 63),Z3323⟩,⟨⟨Z883,Z4157,Z883,Z883⟩,(R u106 Z1756 106),Z2642,Z3614⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3863,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u21 Z1141 21),(R u101 Z2000 101),Z2886⟩,⟨⟨(R u106 Z504 106),Z3977,(R u106 Z504 106),(R u106 Z504 106)⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),(R u37 Z2278 37),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z749,Z4076,Z749,Z749⟩,(R u63 (R u27 Z1560 27) 63),Z2435,Z3425⟩,⟨Z932,Z1810,(R u100 Z2687 100),Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3670,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u27 Z944 27),(R u100 Z1848 100),(R u100 Z2692 100)⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z3874,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,(R u85 Z1156 85),Z2027,Z2896⟩,⟨⟨(R u27 Z529 27),Z3983,(R u27 Z529 27),(R u27 Z529 27)⟩,(R u92 Z1433 92),(R u101 Z2304 101),Z3166⟩,⟨⟨Z773,Z4086,Z773,Z773⟩,(R u63 Z1569 63),(R Z2459 u64 64),Z3445⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3756,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z1013 u28 28) u52 52),(R u101 Z1890 101),Z2767⟩,⟨⟨Z334,Z3899,Z334,Z334⟩,Z1194,(R u100 Z2055 100),(R u57 Z2928 57)⟩,⟨⟨(R u92 (R u76 Z599 76) 92),Z4006,(R u92 (R u76 Z599 76) 92),(R u92 (R u76 Z599 76) 92)⟩,Z1500,Z2349,Z3209⟩,⟨⟨Z805,Z4126,Z805,Z805⟩,(R (R Z1629 u28 28) u64 64),Z2541,Z3515⟩⟩,⟨⟨⟨Z88,Z3789,Z88,Z88⟩,(R u85 Z1065 85),(R u101 Z1932 101),Z2803⟩,⟨⟨(R u1 Z415 1),Z3942,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1224,(R (R u106 Z2164 106) u108 108),(R u121 Z2944 121)⟩,⟨⟨(R Z665 u69 69),Z4027,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1520,Z2379,Z3308⟩,⟨⟨Z823,Z4144,Z823,Z823⟩,(R u101 (R u65 Z1698 65) 101),Z2606,Z3572⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3832,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1107 85),(R u37 Z1970 37),(R Z2856 u127 127)⟩,⟨⟨Z491,Z3963,Z491,Z491⟩,(R u121 Z1280 121),Z2215,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z697,Z4047,Z697,Z697⟩,Z1546,Z2409,Z3331⟩,⟨⟨Z899,Z4165,Z899,Z899⟩,Z1784,Z2674,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3719,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u27 Z956 27),(R u100 Z1856 100),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z284,Z3878,Z284,Z284⟩,(R u85 Z1167 85),(R u100 Z2043 100),Z2904⟩,⟨⟨(R Z534 u12 12),Z3989,(R Z534 u12 12),(R Z534 u12 12)⟩,(R u92 Z1438 92),(R u101 Z2316 101),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z777,Z4090,Z777,Z777⟩,(R u63 Z1573 63),Z2477,Z3467⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3762,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1022,(R u101 Z1895 101),Z2776⟩,⟨⟨Z344,Z3904,Z344,Z344⟩,Z1199,Z2064,(R u121 Z2932 121)⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z4010,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,Z1506,Z2359,(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨(R u76 Z809 76),Z4130,(R u76 Z809 76),(R u76 Z809 76)⟩,(R u92 Z1639 92),(R (R Z2563 u52 52) u58 58),Z3522⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3816,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1073 85),(R u101 Z1936 101),Z2812⟩,⟨⟨(R u65 Z440 65),Z3947,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1229,(R u106 Z2168 106),(R u121 (R u106 Z2975 106) 121)⟩,⟨⟨(R Z670 u69 69),Z4031,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1529,Z2386,(R Z3313 u127 127)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4149,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R (R Z1734 u36 36) u42 42),(R (R Z2616 u52 52) u59 59),Z3578⟩⟩,⟨⟨⟨Z153,Z3841,Z153,Z153⟩,(R u85 Z1111 85),(R u101 Z1987 101),Z2863⟩,⟨⟨(R u76 Z497 76),Z3968,(R u76 Z497 76),(R u76 Z497 76)⟩,(R (R Z1311 u28 28) u58 58),(R Z2220 u108 108),(R u92 Z3096 92)⟩,⟨⟨Z718,Z4069,Z718,Z718⟩,Z1550,Z2417,Z3339⟩,⟨Z922,(R u100 Z1797 100),(R u100 Z2679 100),Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3725,(R u65 Z25 65),(R u65 Z25 65)⟩,Z981,(R (R u100 Z1866 100) u108 108),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z293,Z3882,Z293,Z293⟩,(R u85 Z1171 85),Z2047,Z2909⟩,⟨⟨(R u76 Z545 76),Z3997,(R u76 Z545 76),(R u76 Z545 76)⟩,(R u21 Z1449 21),Z2325,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z785,Z4095,Z785,Z785⟩,(R (R Z1602 u91 91) u127 127),Z2485,Z3495⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3775,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u92 Z1033 92),(R u101 (R Z1904 u69 69) 101),Z2791⟩,⟨⟨Z400,Z3910,Z400,Z400⟩,Z1205,(R u121 (R u106 Z2093 106) 121),(R u121 Z2936 121)⟩,⟨⟨Z622,Z4014,Z622,Z622⟩,Z1512,(R u106 Z2367 106),(R u63 (R Z3237 u59 59) 63)⟩,⟨⟨Z813,Z4135,Z813,Z813⟩,(R u92 Z1651 92),Z2586,Z3545⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3821,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1078 21),(R u101 Z1940 101),(R u63 Z2823 63)⟩,⟨⟨Z455,Z3953,Z455,Z455⟩,Z1235,(R u44 Z2175 44),(R u121 Z2979 121)⟩,⟨⟨Z675,Z4037,Z675,Z675⟩,Z1536,(R u63 Z2390 63),Z3318⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4154,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u106 (R u100 Z1753 100) 106),Z2630,Z3596⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3860,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u21 Z1132 21),(R u101 Z1997 101),(R Z2883 u64 64)⟩,⟨⟨(R u106 (R u76 Z501 76) 106),Z3974,(R u106 (R u76 Z501 76) 106),(R u106 (R u76 Z501 76) 106)⟩,(R u92 Z1325 92),(R u44 (R (R (R Z2247 u12 12) u36 36) u42 42) 44),(R u57 Z3111 57)⟩,⟨⟨Z724,Z4073,Z724,Z724⟩,(R u63 Z1557 63),(R Z2432 u127 127),Z3408⟩,⟨Z929,(R u100 Z1801 100),(R u100 Z2683 100),Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3735,(R u65 Z32 65),(R u65 Z32 65)⟩,Z989,(R (R u100 Z1870 100) u108 108),Z2753⟩,⟨⟨Z305,Z3886,Z305,Z305⟩,Z1188,Z2051,(R u57 Z2924 57)⟩,⟨⟨(R Z564 u91 91),Z4001,(R Z564 u91 91),(R Z564 u91 91)⟩,(R u85 Z1481 85),Z2339,Z3205⟩,⟨⟨Z792,Z4099,Z792,Z792⟩,Z1614,(R u57 Z2490 57),Z3508⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3783,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1060 85),(R u37 Z1908 37),Z2796⟩,⟨⟨Z404,Z3915,Z404,Z404⟩,Z1217,(R u121 Z2106 121),(R u121 Z2940 121)⟩,⟨⟨Z648,Z4021,Z648,Z648⟩,Z1516,Z2371,Z3304⟩,⟨⟨Z819,Z4139,Z819,Z819⟩,(R u37 (R u1 Z1672 1) 37),Z2591,Z3566⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3827,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1103 85),(R u37 Z1959 37),Z2839⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z3958,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,(R u57 (R u27 Z1248 27) 57),Z2183,(R u121 Z3027 121)⟩,⟨⟨Z683,Z4043,Z683,Z683⟩,Z1541,(R u63 Z2399 63),Z3325⟩,⟨⟨Z894,Z4158,Z894,Z894⟩,Z1757,Z2643,Z3615⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3864,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u21 Z1142 21),Z2009,Z2887⟩,⟨⟨(R u106 Z505 106),Z3978,(R u106 Z505 106),(R u106 Z505 106)⟩,(R (R (R u27 Z1364 27) u28 28) u59 59),(R u37 Z2281 37),(R u57 Z3124 57)⟩,⟨⟨Z765,Z4077,Z765,Z765⟩,(R u63 Z1562 63),Z2437,Z3427⟩,⟨Z933,Z1811,Z2688,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3690,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u27 Z945 27),(R u100 Z1850 100),(R u100 Z2693 100)⟩,⟨⟨(R u100 Z186 100),Z3875,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u85 Z1157 85),Z2031,Z2898⟩,⟨⟨Z530,Z3984,Z530,Z530⟩,(R u92 (R u76 Z1434 76) 92),(R u101 Z2310 101),Z3167⟩,⟨⟨Z774,Z4087,Z774,Z774⟩,(R u27 Z1570 27),Z2464,Z3456⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3758,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z1014 u28 28) u52 52),(R u101 Z1891 101),Z2768⟩,⟨⟨Z335,Z3900,Z335,Z335⟩,Z1195,(R u100 Z2056 100),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u92 (R u76 Z603 76) 92),Z4007,(R u92 (R u76 Z603 76) 92),(R u92 (R u76 Z603 76) 92)⟩,Z1501,(R Z2351 u42 42),Z3210⟩,⟨⟨Z806,Z4127,Z806,Z806⟩,(R (R Z1631 u28 28) u64 64),Z2548,Z3517⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3791,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1066 85),(R u101 Z1933 101),Z2804⟩,⟨⟨Z429,Z3943,Z429,Z429⟩,Z1226,(R (R u106 Z2165 106) u108 108),(R u121 Z2945 121)⟩,⟨⟨(R Z666 u69 69),Z4028,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1521,Z2382,Z3309⟩,⟨⟨Z827,Z4145,Z827,Z827⟩,(R u101 (R u65 Z1703 65) 101),Z2607,Z3574⟩⟩,⟨⟨⟨Z139,Z3833,Z139,Z139⟩,(R u85 Z1108 85),(R u37 Z1972 37),(R Z2858 u127 127)⟩,⟨⟨(R u106 Z492 106),Z3964,(R u106 Z492 106),(R u106 Z492 106)⟩,(R Z1282 u91 91),(R Z2217 u108 108),(R u92 Z3085 92)⟩,⟨⟨Z701,Z4048,Z701,Z701⟩,Z1547,Z2412,Z3333⟩,⟨Z901,Z1785,Z2675,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3721,(R u65 Z21 65),(R u65 Z21 65)⟩,Z959,(R u100 Z1857 100),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z287,Z3879,Z287,Z287⟩,(R u85 Z1168 85),(R u100 Z2044 100),Z2906⟩,⟨⟨(R u76 Z539 76),Z3990,(R u76 Z539 76),(R u76 Z539 76)⟩,(R u92 (R u76 Z1439 76) 92),(R u101 Z2317 101),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z779,Z4092,Z779,Z779⟩,Z1582,(R Z2482 u108 108),Z3488⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3763,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u92 Z1026 92),(R u101 Z1896 101),Z2777⟩,⟨⟨(R Z349 u69 69),Z3905,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1200,(R u57 Z2080 57),(R u121 Z2933 121)⟩,⟨⟨Z618,Z4011,Z618,Z618⟩,Z1507,(R u106 Z2361 106),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨(R u76 Z810 76),Z4131,(R u76 Z810 76),(R u76 Z810 76)⟩,(R u92 Z1643 92),(R (R Z2565 u52 52) u58 58),Z3524⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3817,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1937 101),Z2813⟩,⟨⟨(R u65 Z443 65),Z3948,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1230,(R (R u106 Z2169 106) u108 108),(R u121 Z2976 121)⟩,⟨⟨Z671,Z4032,Z671,Z671⟩,Z1530,Z2387,(R Z3314 u127 127)⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4150,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,(R u106 (R u100 Z1749 100) 106),(R (R Z2618 u52 52) u59 59),Z3579⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3854,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,(R u85 Z1112 85),(R u101 Z1988 101),Z2875⟩,⟨⟨(R u106 (R u76 Z498 76) 106),Z3971,(R u106 (R u76 Z498 76) 106),(R u106 (R u76 Z498 76) 106)⟩,(R (R Z1312 u28 28) u58 58),(R Z2221 u108 108),(R Z3099 u108 108)⟩,⟨⟨Z719,Z4070,Z719,Z719⟩,Z1552,Z2421,Z3341⟩,⟨Z925,(R u100 Z1798 100),Z2680,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3726,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z983 u91 91),(R u100 Z1867 100),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R Z296 u69 69),Z3883,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1180,(R u100 Z2048 100),Z2910⟩,⟨⟨(R u76 Z547 76),Z3998,(R u76 Z547 76),(R u76 Z547 76)⟩,(R u21 Z1458 21),Z2329,Z3198⟩,⟨⟨Z786,Z4096,Z786,Z786⟩,(R (R Z1604 u91 91) u127 127),(R Z2486 u108 108),Z3500⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3776,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1038,Z1905,Z2792⟩,⟨⟨Z401,Z3911,Z401,Z401⟩,Z1206,(R u121 (R u106 Z2096 106) 121),(R u121 Z2937 121)⟩,⟨⟨(R Z643 u5 5),Z4017,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1513,(R u106 Z2368 106),Z3301⟩,⟨⟨(R u76 Z814 76),Z4136,(R u76 Z814 76),(R u76 Z814 76)⟩,Z1656,Z2588,Z3546⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3823,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1080 21),(R u101 Z1941 101),(R u63 Z2824 63)⟩,⟨⟨Z459,Z3954,Z459,Z459⟩,(R u57 (R u27 Z1239 27) 57),(R u44 Z2177 44),(R u121 (R u106 Z2980 106) 121)⟩,⟨⟨Z677,Z4040,Z677,Z677⟩,Z1537,(R u63 Z2392 63),Z3321⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4155,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,(R u100 Z1754 100),Z2639,Z3598⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3861,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u21 Z1133 21),(R u101 Z1998 101),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z502,Z3975,Z502,Z502⟩,(R u92 Z1326 92),(R u44 (R (R (R Z2249 u12 12) u36 36) u42 42) 44),(R u57 Z3112 57)⟩,⟨⟨Z747,Z4074,Z747,Z747⟩,(R u27 Z1558 27),(R Z2433 u127 127),Z3412⟩,⟨Z930,Z1808,Z2684,Z3649⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3742,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z990,(R u37 Z1874 37),Z2764⟩,⟨⟨Z308,Z3896,Z308,Z308⟩,Z1189,Z2052,(R u57 Z2925 57)⟩,⟨⟨(R u76 Z593 76),Z4002,(R u76 Z593 76),(R u76 Z593 76)⟩,(R u85 Z1487 85),Z2343,Z3206⟩,⟨⟨Z793,Z4100,Z793,Z793⟩,Z1620,Z2511,Z3509⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3784,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1061 85),(R u37 Z1910 37),Z2797⟩,⟨⟨Z405,Z3916,Z405,Z405⟩,Z1218,(R u121 Z2109 121),(R u121 Z2941 121)⟩,⟨⟨Z651,Z4024,Z651,Z651⟩,Z1517,(R u106 Z2372 106),Z3305⟩,⟨⟨(R u76 Z820 76),Z4141,(R u76 Z820 76),(R u76 Z820 76)⟩,(R u37 (R u1 Z1677 1) 37),Z2592,Z3568⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3828,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1104 85),(R u37 Z1960 37),Z2842⟩,⟨⟨(R u76 Z486 76),Z3959,(R u76 Z486 76),(R u76 Z486 76)⟩,(R u57 (R u27 Z1251 27) 57),Z2188,(R u121 Z3028 121)⟩,⟨⟨Z684,Z4044,Z684,Z684⟩,Z1542,(R u63 Z2401 63),Z3326⟩,⟨⟨Z896,Z4159,Z896,Z896⟩,(R u106 Z1758 106),Z2644,Z3616⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3866,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u21 Z1143 21),Z2011,Z2888⟩,⟨⟨Z512,Z3979,Z512,Z512⟩,(R (R (R u27 Z1365 27) u28 28) u59 59),(R u37 Z2287 37),(R u121 Z3137 121)⟩,⟨⟨Z768,Z4083,Z768,Z768⟩,(R u63 Z1563 63),(R u44 Z2440 44),Z3428⟩,⟨Z936,Z1817,(R u100 Z2689 100),Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3703,(R u1 Z15 1),(R u1 Z15 1)⟩,Z946,(R u100 Z1851 100),Z2695⟩,⟨⟨(R u100 (R u76 Z187 76) 100),Z3876,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,(R u85 Z1158 85),(R Z2033 u36 36),Z2899⟩,⟨⟨(R u27 Z531 27),Z3987,(R u27 Z531 27),(R u27 Z531 27)⟩,(R u92 (R u76 Z1436 76) 92),(R u101 Z2311 101),Z3178⟩,⟨⟨Z775,Z4088,Z775,Z775⟩,(R u63 (R u27 Z1571 27) 63),Z2470,Z3460⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3759,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z1015 u28 28) u52 52),(R u101 Z1892 101),Z2770⟩,⟨⟨Z336,Z3901,Z336,Z336⟩,Z1196,Z2057,(R u121 Z2930 121)⟩,⟨⟨(R u92 (R u76 Z605 76) 92),Z4008,(R u92 (R u76 Z605 76) 92),(R u92 (R u76 Z605 76) 92)⟩,Z1503,(R u106 Z2356 106),(R u63 Z3225 63)⟩,⟨⟨Z807,Z4128,Z807,Z807⟩,(R (R Z1632 u28 28) u64 64),Z2560,Z3519⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3792,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1068 85),(R u101 Z1934 101),Z2806⟩,⟨⟨(R u65 Z434 65),Z3944,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1227,(R (R u106 Z2166 106) u108 108),(R u121 Z2973 121)⟩,⟨⟨(R Z668 u69 69),Z4029,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1524,Z2383,Z3310⟩,⟨⟨Z830,Z4146,Z830,Z830⟩,(R u101 (R u65 Z1704 65) 101),Z2610,Z3575⟩⟩,⟨⟨⟨Z141,Z3835,Z141,Z141⟩,(R u85 Z1109 85),(R u101 Z1985 101),Z2859⟩,⟨⟨(R u106 Z495 106),Z3966,(R u106 Z495 106),(R u106 Z495 106)⟩,Z1288,(R Z2218 u108 108),(R u92 Z3091 92)⟩,⟨⟨Z709,Z4065,Z709,Z709⟩,Z1548,Z2413,Z3335⟩,⟨Z903,(R Z1787 u36 36),(R u100 Z2676 100),Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3722,(R u65 Z22 65),(R u65 Z22 65)⟩,Z968,(R u100 Z1860 100),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z288,Z3880,Z288,Z288⟩,(R u85 Z1169 85),Z2045,Z2907⟩,⟨⟨(R u76 Z542 76),Z3991,(R u76 Z542 76),(R u76 Z542 76)⟩,(R u92 (R u76 Z1440 76) 92),(R u101 Z2320 101),(R Z3182 u64 64)⟩,⟨⟨Z780,Z4093,Z780,Z780⟩,Z1587,(R Z2483 u108 108),Z3489⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3764,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u92 Z1029 92),(R u101 Z1898 101),Z2778⟩,⟨⟨Z370,Z3908,Z370,Z370⟩,Z1201,(R u57 Z2083 57),(R u121 Z2934 121)⟩,⟨⟨Z619,Z4012,Z619,Z619⟩,Z1510,(R u106 Z2362 106),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨⟨Z811,Z4133,Z811,Z811⟩,(R u92 Z1645 92),(R (R Z2567 u52 52) u58 58),Z3525⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3818,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1076,(R u101 Z1938 101),(R u63 Z2814 63)⟩,⟨⟨(R u65 Z446 65),Z3951,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1231,Z2170,(R u121 Z2977 121)⟩,⟨⟨Z672,Z4035,Z672,Z672⟩,Z1532,(R u63 Z2388 63),(R Z3315 u127 127)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4151,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R u100 Z1750 100),(R (R Z2619 u52 52) u59 59),Z3589⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3858,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u21 Z1130 21),(R u101 Z1995 101),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u76 Z499 76),Z3972,(R u76 Z499 76),(R u76 Z499 76)⟩,(R Z1313 u58 58),Z2222,Z3105⟩,⟨⟨Z720,Z4071,Z720,Z720⟩,Z1553,Z2426,Z3351⟩,⟨Z927,(R u100 Z1799 100),(R u100 Z2681 100),Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3727,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z984 u91 91),(R (R u100 Z1868 100) u108 108),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R Z297 u69 69),Z3884,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1182,(R u100 Z2049 100),Z2911⟩,⟨⟨Z551,Z3999,Z551,Z551⟩,Z1470,Z2332,Z3200⟩,⟨⟨Z787,Z4097,Z787,Z787⟩,Z1606,(R Z2487 u108 108),Z3501⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3778,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1044 21),(R u37 Z1906 37),Z2793⟩,⟨⟨Z402,Z3913,Z402,Z402⟩,Z1214,(R u121 (R u106 Z2100 106) 121),(R u121 Z2938 121)⟩,⟨⟨Z645,Z4019,Z645,Z645⟩,Z1514,Z2369,Z3302⟩,⟨⟨(R u76 Z815 76),Z4137,(R u76 Z815 76),(R u76 Z815 76)⟩,Z1659,Z2589,Z3563⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3825,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1081 21),Z1957,Z2829⟩,⟨⟨Z465,Z3956,Z465,Z465⟩,(R u57 Z1242 57),(R u44 Z2179 44),(R u121 Z2981 121)⟩,⟨⟨Z678,Z4041,Z678,Z678⟩,Z1539,(R u63 Z2394 63),Z3322⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4156,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R u106 Z1755 106),Z2641,Z3602⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z3862,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,(R u21 Z1140 21),(R u101 Z1999 101),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u106 Z503 106),Z3976,(R u106 Z503 106),(R u106 Z503 106)⟩,Z1339,Z2276,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z748,Z4075,Z748,Z748⟩,(R u27 Z1559 27),(R Z2434 u127 127),Z3417⟩,⟨Z931,Z1809,(R u100 Z2685 100),Z3651⟩⟩⟩,⟨⟨⟨⟨Z35,Z3746,Z35,Z35⟩,(R Z1010 u28 28),(R u37 (R Z1888 u5 5) 37),Z2765⟩,⟨⟨Z331,Z3897,Z331,Z331⟩,Z1191,Z2053,(R u57 Z2926 57)⟩,⟨⟨(R u92 (R u76 Z594 76) 92),Z4003,(R u92 (R u76 Z594 76) 92),(R u92 (R u76 Z594 76) 92)⟩,(R u85 Z1490 85),Z2344,Z3207⟩,⟨⟨Z797,Z4124,Z797,Z797⟩,(R Z1627 u28 28),(R u121 Z2516 121),Z3510⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3786,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1062 85),(R u37 Z1911 37),Z2798⟩,⟨⟨(R u1 Z408 1),Z3940,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1220,(R u106 Z2150 106),(R u121 Z2942 121)⟩,⟨⟨Z656,Z4025,Z656,Z656⟩,Z1518,(R u106 Z2373 106),Z3306⟩,⟨⟨(R u76 Z821 76),Z4142,(R u76 Z821 76),(R u76 Z821 76)⟩,(R u37 (R u1 Z1678 1) 37),Z2593,Z3569⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3829,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1105 85),(R u37 Z1961 37),Z2851⟩,⟨⟨(R u76 Z488 76),Z3961,(R u76 Z488 76),(R u76 Z488 76)⟩,(R u121 Z1268 121),(R Z2196 u59 59),(R u121 Z3039 121)⟩,⟨⟨Z687,Z4045,Z687,Z687⟩,Z1544,(R u63 Z2402 63),Z3327⟩,⟨⟨Z897,Z4162,Z897,Z897⟩,Z1765,Z2645,Z3617⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z3868,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,(R u21 Z1144 21),Z2025,Z2893⟩,⟨⟨(R u27 Z524 27),Z3981,(R u27 Z524 27),(R u27 Z524 27)⟩,(R (R (R u27 Z1366 27) u28 28) u59 59),(R u37 Z2291 37),(R u121 Z3138 121)⟩,⟨⟨Z771,Z4084,Z771,Z771⟩,(R u27 Z1565 27),(R u44 Z2448 44),Z3430⟩,⟨(R u27 Z941 27),(R u100 Z1845 100),(R u100 Z2690 100),Z3666⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

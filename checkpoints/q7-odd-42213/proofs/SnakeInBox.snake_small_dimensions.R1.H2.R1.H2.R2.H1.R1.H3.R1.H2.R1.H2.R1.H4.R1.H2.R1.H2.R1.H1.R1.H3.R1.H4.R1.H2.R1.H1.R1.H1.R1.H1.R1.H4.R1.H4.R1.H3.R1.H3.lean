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
private def s2693693 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 12819226791) (lf 6510338135) (lf 3506547)) (node (lf 927837190414786694) (lf 68723839311931) (lf 1925347) (lf 12885426211)) (node (lf 837756402579759250) (lf 15369609413) (lf 16980582645) (lf 16107044931)) (node (lf 1351717) (lf 15101206673) (lf 3326211) (lf 1351717))) (node (node (lf 13221568645) (lf 132504104607919) (lf 1004422578034032798) (lf 3506559)) (node (lf 29139004465171) (lf 139101174472877) (lf 8855504637150434525356) (lf 16107462768)) (node (lf 8117414157133615939732) (lf 13960265924) (lf 140754200477940) (lf 15033262176)) (node (lf 3154452519) (lf 134154513055892) (lf 3309863) (lf 3154452519))) (node (node (lf 7305658333200028598407) (lf 12550824083) (lf 1876069) (lf 92369446043676)) (node (lf 12147990677) (lf 516155) (lf 62129856946225) (lf 136350717116456)) (node (lf 53328528793629) (lf 7315628109) (lf 139104127525053) (lf 16107044971)) (node (lf 11342749833) (lf 6376104027) (lf 3522871) (lf 11342749833))) (node (node (lf 112709673787525) (lf 1482921) (lf 9076870067985174806694) (lf 105563719991326)) (node (lf 10134659209) (lf 12953559217) (lf 1666398938913718322) (lf 123158187999296)) (node (lf 15100813469) (lf 16040845519) (lf 141304224686273) (lf 15100813469)) (node (lf 12685025453) (lf 123709890977949) (lf 3227993) (lf 12685025453)))) (node (node (node (lf 1597573) (lf 16040583343) (lf 6376054815) (lf 3219847)) (node (lf 7674638256168252850316) (lf 35738221977629) (lf 68727060930605) (lf 1597603)) (node (lf 981886983952621714) (lf 14430101703) (lf 16980549861) (lf 16912449603)) (node (lf 55528894341157) (lf 1728595) (lf 3514795) (lf 55528894341157))) (node (node (lf 13221666949) (lf 132504104607913) (lf 6510223393) (lf 92368640737296)) (node (lf 12147925139) (lf 139100905906333) (lf 7584211047) (lf 16912769148)) (node (lf 86441664369572614550798358) (lf 13960265864) (lf 8389615675) (lf 138553498501216)) (node (lf 6912532487) (lf 6376054807) (lf 3309867) (lf 6912532487))) (node (node (lf 11342520455) (lf 1387137825643986964) (lf 1062975421309026468) (lf 13087506460)) (node (lf 5838659603) (lf 106115691307167) (lf 132507192107217) (lf 13087703092)) (node (lf 53330676293661) (lf 14832738501) (lf 9445872513899808129212) (lf 16912449643)) (node (lf 1433773) (lf 14832853147) (lf 3408193) (lf 1433773))) (node (node (lf 112711552966797) (lf 16711688361) (lf 8121098343) (lf 123155906297886)) (node (lf 1319061) (lf 581699) (lf 2007251) (lf 131954281152576)) (node (lf 15101075617) (lf 53331750395921) (lf 141303956119745) (lf 15101075617)) (node (lf 15906218149) (lf 16980386013) (lf 3408225) (lf 15906218149)))) (node (node (node (lf 1335443) (lf 35737416622121) (lf 123710025162959) (lf 3441021)) (node (lf 1543675923) (lf 33538661785629) (lf 139104396091621) (lf 15033720928)) (node (lf 33537051025429) (lf 14430036103) (lf 16443547829) (lf 126458199326806)) (node (lf 125905424130181) (lf 14698602707) (lf 3195157) (lf 125905424130181))) (node (node (lf 2617434119) (lf 8855301943827497320616) (lf 1153045214564942032) (lf 123154966773776)) (node (lf 12147925139) (lf 9298023808193998979228) (lf 110620845065368920025317422) (lf 13087604776)) (node (lf 7010483411371519295630) (lf 1679555) (lf 2072701) (lf 131956697071716)) (node (lf 127005338427527) (lf 1108007568553951382) (lf 3424565) (lf 127005338427527))) (node (node (lf 11342520453) (lf 12685058197) (lf 1892455) (lf 126454307012636)) (node (lf 10256777031044682629126) (lf 1581121) (lf 1153054011731837104) (lf 126455917625396)) (node (lf 106113677910173) (lf 15906480269) (lf 210014909087806) (lf 138555109113976)) (node (lf 1433763) (lf 16846119067) (lf 3195211) (lf 1433763))) (node (node (lf 17043571204103) (lf 94905178124558541550665754) (lf 7584129065) (lf 15771877406)) (node (lf 17044376608787) (lf 1630403) (lf 2023635) (lf 14362894422)) (node (lf 303139) (lf 132506252353743) (lf 1157563658807279808) (lf 303139)) (node (lf 3288719399) (lf 139103322218653) (lf 3309933) (lf 3288719399)))) (node (node (node (lf 2483200005) (lf 62126769446953) (lf 122609976598687) (lf 3383707)) (node (lf 12013723795) (lf 139101174472891) (lf 139104396091565) (lf 15436374118)) (node (lf 51131384569877) (lf 127008023044231) (lf 16577781975) (lf 136353804124246)) (node (lf 8412526040113757855906) (lf 14832672917) (lf 3178789) (lf 8412526040113757855906))) (node (node (lf 13355835527) (lf 3557187603) (lf 1153045214430625952) (lf 138548129792016)) (node (lf 1220741) (lf 4362592287) (lf 1080995317913796814) (lf 126455112319016)) (node (lf 8191210140077751713934) (lf 1925327) (lf 14020088513050138345532) (lf 15772467302)) (node (lf 26940786663461) (lf 8120967255) (lf 3408183) (lf 26940786663461))) (node (node (lf 1187977) (lf 170427658059798) (lf 1108016365720846502) (lf 10603487262)) (node (lf 14429708439) (lf 1441187619047604256) (lf 1153054011597390000) (lf 138550545711156)) (node (lf 15100813471) (lf 14966989007) (lf 141304224751857) (lf 15100813471)) (node (lf 1053944579064430754) (lf 68725987057693) (lf 3424599) (lf 1053944579064430754))) (node (node (lf 96217938927759) (lf 12550824091) (lf 909419) (lf 11274616867)) (node (lf 102815008792731) (lf 15369609413) (lf 1859795) (lf 15302418532)) (node (lf 1351843) (lf 132506252353741) (lf 3227907) (lf 1351843)) (node (lf 7449600047) (lf 9298167940976811278492) (lf 3457393) (lf 7449600047))))) (node (node (node (node (lf 1106053) (lf 11745419407) (lf 53332690001951) (lf 3539315)) (node (lf 6493974569610265067656) (lf 68723570860085) (lf 1941613) (lf 12886237248)) (node (lf 981871590655615122) (lf 125907840311429) (lf 16712114405) (lf 16107724912)) (node (lf 29140078370853) (lf 16174948497) (lf 3350935) (lf 29140078370853))) (node (node (lf 11074117765) (lf 97318390276241) (lf 1843297) (lf 3539327)) (node (lf 29139004465157) (lf 139101174472861) (lf 9298240007368015970476) (lf 16643981347)) (node (lf 8117414155484147122316) (lf 114362498449544) (lf 2056315) (lf 15772418144)) (node (lf 2751782919) (lf 134155184144532) (lf 3457321) (lf 2751782919))) (node (node (lf 1122313) (lf 1482805) (lf 7315693605) (lf 98966515908636)) (node (lf 12147925125) (lf 516143) (lf 7584210993) (lf 138549740404776)) (node (lf 35736342749201) (lf 14027432133) (lf 9445872513900345131228) (lf 16108052592)) (node (lf 792726454291169416) (lf 6376087579) (lf 3359035) (lf 792726454291169416))) (node (node (lf 95118293082253) (lf 16711590057) (lf 7584145509) (lf 10603749406)) (node (lf 1237141) (lf 17248559293) (lf 2023669) (lf 125357211287616)) (node (lf 123708011454621) (lf 14966972559) (lf 141304224555201) (lf 123708011454621)) (node (lf 15906250925) (lf 16980353243) (lf 3293529) (lf 15906250925)))) (node (node (node (lf 1204359) (lf 16040452239) (lf 6375989279) (lf 3375485)) (node (lf 7674638256168252850312) (lf 68723839311925) (lf 68726792429645) (lf 14362001443)) (node (lf 1286173) (lf 15503843527) (lf 2072821) (lf 16913031292)) (node (lf 55528894275589) (lf 1761491) (lf 3547567) (lf 55528894275589))) (node (node (lf 13221798021) (lf 132503030800529) (lf 12986944728738600452128) (lf 98965710602256)) (node (lf 1220755) (lf 7084401006900703232156) (lf 7584211023) (lf 98967321215016)) (node (lf 86441664369572614550765582) (lf 13960249480) (lf 1007675) (lf 126459138850916)) (node (lf 88859811084653856798556166) (lf 12617996332616565440534) (lf 3326251) (lf 88859811084653856798556166))) (node (node (lf 1122439) (lf 11363464594523139899412) (lf 1099004218327990436) (lf 117658213859356)) (node (lf 2080563207) (lf 105565935583406) (lf 141303419363537) (lf 117659824472116)) (node (lf 53330676293649) (lf 15906480325) (lf 9335178535360133824700) (lf 16913358972)) (node (lf 1417379) (lf 14967070931) (lf 3506497) (lf 1417379))) (node (node (lf 918828891648401540) (lf 2040001) (lf 7584145449) (lf 125354929586206)) (node (lf 1220745) (lf 680003) (lf 2007219) (lf 136352327729216)) (node (lf 123708011454609) (lf 15101206735) (lf 141303419248833) (lf 123708011454609)) (node (lf 12684992653) (lf 15101304989) (lf 3490145) (lf 12684992653)))) (node (node (node (lf 1597587) (lf 35737416605737) (lf 123710025162911) (lf 3506557)) (node (lf 10134659219) (lf 68723570810925) (lf 132507057823949) (lf 15301640227)) (node (lf 51129237069845) (lf 15503777927) (lf 2007221) (lf 14362173526)) (node (lf 125906229502117) (lf 14430134419) (lf 3277079) (lf 125906229502117))) (node (node (lf 10134560903) (lf 8855301943827497320592) (lf 1013431976714698912) (lf 125353990062096)) (node (lf 10537312389) (lf 1564735) (lf 132507192058063) (lf 117659019165736)) (node (lf 8191075032088930599054) (lf 1794253) (lf 1711436586065690716) (lf 136354743648356)) (node (lf 783718705347707014) (lf 1108003719927611542) (lf 3506485) (lf 783718705347707014))) (node (node (lf 1122437) (lf 9002857884217955877012) (lf 7449927719) (lf 131951865233436)) (node (lf 10671546515) (lf 11806208975238779502624) (lf 1085498367919390896) (lf 15772057652)) (node (lf 123705863954589) (lf 1695823) (lf 210014908956734) (lf 123705863954589)) (node (lf 1532079) (lf 9224371956933029675162) (lf 3244363) (lf 1532079))) (node (node (lf 25840603766799) (lf 12819341499) (lf 8120999977) (lf 131951999451166)) (node (lf 32437673631771) (lf 1728707) (lf 2023603) (lf 15033172035)) (node (lf 319523) (lf 123709085573265) (lf 1157561459784024256) (lf 319523)) (node (lf 4228259887) (lf 16980353229) (lf 3211631) (lf 4228259887)))) (node (node (node (lf 9463472261) (lf 62126769446929) (lf 1008928926708973726) (lf 3408255)) (node (lf 14161240211) (lf 139100906021045) (lf 139104127590605) (lf 1925155)) (node (lf 121506840682651) (lf 8486466157489704943750) (lf 2039929) (lf 138552827412566)) (node (lf 8412490009117514285188) (lf 134155184259268) (lf 3227941) (lf 8412490009117514285188))) (node (node (lf 11208417415) (lf 483379) (lf 6913040483) (lf 86871887822876)) (node (lf 1482901) (lf 532543) (lf 1080995317913600174) (lf 11275165736)) (node (lf 1318945) (lf 1794243) (lf 1711436585126035516) (lf 131956831289446)) (node (lf 2751782949) (lf 23086235734) (lf 3424567) (lf 2751782949))) (node (node (lf 11342585993) (lf 170428463366166) (lf 1071983720075411622) (lf 10940039198)) (node (lf 14429642887) (lf 1441187618913386528) (lf 1007699) (lf 12885450816)) (node (lf 123708011454623) (lf 16040730831) (lf 141304224751841) (lf 123708011454623)) (node (lf 3288703013) (lf 68725718491165) (lf 3490135) (lf 3288703013))) (node (node (lf 113810124972175) (lf 9224227824150620029082) (lf 1007723) (lf 11275624488)) (node (lf 120407194837147) (lf 1876165) (lf 1859763) (lf 15435874371)) (node (lf 1368227) (lf 123709085556881) (lf 3252619) (lf 1368227)) (node (lf 11879702695) (lf 1826911) (lf 3482023) (lf 11879702695))))) (node (node (node (node (lf 1204357) (lf 16040452263) (lf 6510338079) (lf 3252619)) (node (lf 7674566190327676371080) (lf 68723570860061) (lf 68727060930661) (lf 1597475)) (node (lf 981886983952629915) (lf 15369543813) (lf 2040053) (lf 16643981379)) (node (lf 29139809902597) (lf 132506252353681) (lf 3416479) (lf 29139809902597))) (node (node (lf 13221601413) (lf 132503030833321) (lf 6510338081) (lf 9663963152)) (node (lf 1243008891726479364) (lf 139100905971885) (lf 9298226494919463764140) (lf 16644333688)) (node (lf 8117414157133615890572) (lf 114362498449544) (lf 1024123) (lf 131956428636256)) (node (lf 6912548903) (lf 1761367) (lf 3195179) (lf 6912548903))) (node (node (lf 9731907719) (lf 1387141674136125476) (lf 1099008066820260036) (lf 105563585773596)) (node (lf 1237015) (lf 516127) (lf 13577312605488510795824) (lf 105565196386356)) (node (lf 53330676293663) (lf 14832771277) (lf 9445872513900345131196) (lf 16643981419)) (node (lf 385069) (lf 14967087323) (lf 3522875) (lf 385069))) (node (node (lf 112710479126669) (lf 2039989) (lf 8121016421) (lf 13087522846)) (node (lf 1237129) (lf 9445602264933595480224) (lf 2056437) (lf 126456722931776)) (node (lf 12953329809) (lf 8781650092566125265038) (lf 141303956250849) (lf 12953329809)) (node (lf 12684992677) (lf 14832853149) (lf 3318163) (lf 12684992677)))) (node (node (node (lf 1335431) (lf 8781505959783715618958) (lf 123710025195735) (lf 3391869)) (node (lf 7674638256168252833928) (lf 68723839311917) (lf 68726792429613) (lf 14362632278)) (node (lf 18143888236565) (lf 13893165191) (lf 16980549813) (lf 123159664394326)) (node (lf 88255274378863047984037892) (lf 1794259) (lf 3383707) (lf 88255274378863047984037892))) (node (node (lf 7231862348606289805445) (lf 132504104607889) (lf 141302345490653) (lf 9664225296)) (node (lf 99516339626131) (lf 9298023808194401697964) (lf 7584210991) (lf 105564391079976)) (node (lf 122606218076303) (lf 12175328519692063703106) (lf 16980599003) (lf 15301697636)) (node (lf 127005338443943) (lf 1108007568553951430) (lf 3375413) (lf 127005338443943))) (node (node (lf 11342520455) (lf 1387141674136010772) (lf 9003074083391570215076) (lf 123155772080156)) (node (lf 5838725143) (lf 105565935583390) (lf 141303419363505) (lf 123157382692916)) (node (lf 10805829789) (lf 15906611405) (lf 9445872510601273245884) (lf 136355548954736)) (node (lf 1532077) (lf 14967070875) (lf 3522881) (lf 1532077))) (node (node (lf 918828892453732493) (lf 2039977) (lf 8121016361) (lf 126454441230366)) (node (lf 87970997764232) (lf 811075) (lf 2056439) (lf 138551351017536)) (node (lf 8265006124671624773776) (lf 16174948559) (lf 1157563659344281792) (lf 8265006124671624773776)) (node (lf 15906349229) (lf 139103322218701) (lf 3514795) (lf 15906349229)))) (node (node (node (lf 873787397950718084) (lf 62126769446957) (lf 123710025097375) (lf 3539325)) (node (lf 10403094675) (lf 68723570810909) (lf 132507057823917) (lf 15302156388)) (node (lf 51131384569883) (lf 127008023109831) (lf 16712130791) (lf 15772336214)) (node (lf 125906229436549) (lf 14698569875) (lf 3490079) (lf 125906229436549))) (node (node (lf 11208302727) (lf 434227) (lf 1153045214564941984) (lf 131951059927056)) (node (lf 12147990677) (lf 4362592315) (lf 132507192058031) (lf 123156577386536)) (node (lf 8191210140627843104918) (lf 1695939) (lf 1711436586065690684) (lf 138553766936676)) (node (lf 1035923583082487970) (lf 1108007568553853078) (lf 3522869) (lf 1035923583082487970))) (node (node (lf 11342520453) (lf 170428463464486) (lf 131407143297191) (lf 136349911810076)) (node (lf 14429642899) (lf 1441187619047702576) (lf 9445818464107209818288) (lf 131953475846196)) (node (lf 10805829777) (lf 7449862223) (lf 210014103650366) (lf 10805829777)) (node (lf 1925295) (lf 1810525) (lf 3293515) (lf 1925295))) (node (node (lf 87420906365063) (lf 12685107355) (lf 8121098281) (lf 136350046027806)) (node (lf 50029859676187) (lf 1859779) (lf 2056419) (lf 15033983072)) (node (lf 417827) (lf 15101206733) (lf 3162371) (lf 417827)) (node (lf 7449485359) (lf 14832738461) (lf 3285391) (lf 7449485359)))) (node (node (node (lf 10000343173) (lf 97318524493969) (lf 1008928926708908190) (lf 3441023)) (node (lf 7748434236364146507923) (lf 139100906021021) (lf 139104127590573) (lf 1925283)) (node (lf 6936696433977169445004) (lf 14027382981) (lf 17249018103) (lf 125359358771296)) (node (lf 8412526037914533249156) (lf 120960373522580) (lf 3309861) (lf 8412526037914533249156))) (node (node (lf 13355901063) (lf 417811) (lf 15504023779) (lf 10469269532)) (node (lf 99516339626117) (lf 4362592303) (lf 1076488969238724782) (lf 15771959336)) (node (lf 18144022470673) (lf 1053962173398220994) (lf 141304224653533) (lf 136354877866086)) (node (lf 10920688686960707141640) (lf 23086432342) (lf 3473719) (lf 10920688686960707141640))) (node (node (lf 1384585) (lf 1581237) (lf 1108012517094375590) (lf 92369580261406)) (node (lf 118208171532435) (lf 12953575601) (lf 1007667) (lf 13087801408)) (node (lf 10805813393) (lf 14966972615) (lf 141304224751809) (lf 10805813393)) (node (lf 7315267629) (lf 15101305051) (lf 3539287) (lf 7315267629))) (node (node (lf 113810124955783) (lf 1548349) (lf 1941739) (lf 12080021539)) (node (lf 102815008776339) (lf 1613957) (lf 1728691) (lf 15436636262)) (node (lf 1466531) (lf 132505178579089) (lf 3260675) (lf 1466531)) (node (lf 12819243183) (lf 53332690034775) (lf 3359091) (lf 12819243183))))) (node (node (node (node (lf 1335429) (lf 12819226767) (lf 6376087583) (lf 3449251)) (node (lf 7674638247921714299016) (lf 35738221977645) (lf 68727060930637) (lf 1335363)) (node (lf 981886983818403986) (lf 1630279) (lf 16712114357) (lf 16644595832)) (node (lf 55528894308389) (lf 8855446076609906966672) (lf 3449251) (lf 55528894308389))) (node (node (lf 11074183301) (lf 132504104607917) (lf 6510321697) (lf 10939924496)) (node (lf 10537312403) (lf 139100905971869) (lf 1957999) (lf 16912449571)) (node (lf 1302559) (lf 13289160840) (lf 8389615707) (lf 136354475212896)) (node (lf 6912598055) (lf 5839151127) (lf 3244331) (lf 6912598055))) (node (node (lf 9731907719) (lf 1387141674136125460) (lf 1099008066820260004) (lf 10469531676)) (node (lf 2080563219) (lf 106115691405471) (lf 141303419363565) (lf 12080144436)) (node (lf 35736342732817) (lf 15906513101) (lf 9445872513900345000124) (lf 16644923512)) (node (lf 10994736881380318609442) (lf 16846135515) (lf 3375425) (lf 10994736881380318609442))) (node (node (lf 112710479093893) (lf 1581225) (lf 6913040425) (lf 117658348077086)) (node (lf 10805747849) (lf 1597507) (lf 2007267) (lf 15772155968)) (node (lf 15100813457) (lf 1712209) (lf 141303956250817) (lf 15100813457)) (node (lf 11611185293) (lf 15101305037) (lf 3375457) (lf 11611185293)))) (node (node (node (lf 1597575) (lf 1450033) (lf 123710025195679) (lf 3416479)) (node (lf 1204243) (lf 68723839311901) (lf 110016382146554406048989228) (lf 15033172003)) (node (lf 51129505521691) (lf 15503909063) (lf 2007269) (lf 125358687682646)) (node (lf 125905692598437) (lf 1728659) (lf 3178773) (lf 125905692598437))) (node (node (lf 1105927) (lf 7084346957107568115856) (lf 141302345474209) (lf 13087408144)) (node (lf 10537312403) (lf 9298023808194401697948) (lf 7449927727) (lf 11274838056)) (node (lf 122606218043535) (lf 1695949) (lf 16980598971) (lf 15772450916)) (node (lf 127004935774343) (lf 999917328870719638) (lf 3391797) (lf 127004935774343))) (node (node (lf 9731907717) (lf 12685058213) (lf 1099008066820014244) (lf 125354795368476)) (node (lf 5838659591) (lf 105565935485086) (lf 1153054011731837136) (lf 125356405981236)) (node (lf 88521357631633) (lf 14832738445) (lf 210014909087838) (lf 138554572243056)) (node (lf 1925293) (lf 14698569883) (lf 3547567) (lf 1925293))) (node (node (lf 918828892453707908) (lf 136352328220840) (lf 8121098341) (lf 10604077086)) (node (lf 1269787) (lf 1614019) (lf 2023651) (lf 14362001475)) (node (lf 1335331) (lf 14027448465) (lf 1157563659344150720) (lf 1335331)) (node (lf 15906218125) (lf 123709890863261) (lf 3539297) (lf 15906218125)))) (node (node (node (lf 1089541) (lf 35737416572945) (lf 122610245099679) (lf 3359103)) (node (lf 10403111059) (lf 106115557187741) (lf 139104396091597) (lf 15435874339)) (node (lf 51129505521685) (lf 118211393151111) (lf 16712130775) (lf 131955757547606)) (node (lf 6641602578041397330052) (lf 16443482309) (lf 3522847) (lf 6641602578041397330052))) (node (node (lf 13355786375) (lf 3959857203) (lf 1153045214564843680) (lf 136349106503696)) (node (lf 1286293) (lf 4362592303) (lf 132507191861423) (lf 125355600674856)) (node (lf 8191210140627843072142) (lf 1794255) (lf 1711436586065559612) (lf 15435915366)) (node (lf 1384489) (lf 9076798001593970114710) (lf 3359031) (lf 1384489))) (node (node (lf 11342585993) (lf 170428463464470) (lf 1108016365720846534) (lf 138548935098396)) (node (lf 10671546503) (lf 1441187619047702560) (lf 1153054011731607728) (lf 136351522422836)) (node (lf 12953329823) (lf 14027448519) (lf 1720442135247568958) (lf 12953329823)) (node (lf 1925307) (lf 68725718605853) (lf 3342667) (lf 1925307))) (node (node (lf 113809185431687) (lf 12819325083) (lf 893035) (lf 138549069316126)) (node (lf 87421711769747) (lf 1679557) (lf 2056403) (lf 15301640259)) (node (lf 811043) (lf 16174948557) (lf 3187075) (lf 811043)) (node (lf 7449468967) (lf 16980353181) (lf 3342703) (lf 7449468967)))) (node (node (node (lf 11074084997) (lf 132503030849705) (lf 1008928926440472734) (lf 3473791)) (node (lf 1220629) (lf 106115557073053) (lf 130307497500845) (lf 16107044899)) (node (lf 8117288054694580748428) (lf 13356277897) (lf 17249018101) (lf 126458870415456)) (node (lf 1368103) (lf 134155184259220) (lf 3211559) (lf 1368103))) (node (node (lf 13356032135) (lf 12148170899) (lf 8634112179769926238370) (lf 10940022812)) (node (lf 10537312389) (lf 4362592287) (lf 1974385) (lf 131952670539816)) (node (lf 35736342749213) (lf 1679437) (lf 141304224522429) (lf 138553901154406)) (node (lf 11879653543) (lf 23086432352) (lf 3506487) (lf 11879653543))) (node (node (lf 86321394720901) (lf 16711688373) (lf 1108016365720617126) (lf 98966650126366)) (node (lf 118208171532423) (lf 17248559295) (lf 679987) (lf 117660629778496)) (node (lf 12953329821) (lf 16040714439) (lf 141304224686305) (lf 12953329821)) (node (lf 11879686309) (lf 139103322218715) (lf 3211609) (lf 11879686309))) (node (node (lf 113811198828687) (lf 35738222026805) (lf 1958123) (lf 12080930868)) (node (lf 120407194820755) (lf 15369543813) (lf 9224480056518695862450) (lf 1925187)) (node (lf 1859747) (lf 16175079633) (lf 3293443) (lf 1859747)) (node (lf 11879702671) (lf 53332690001999) (lf 3391859) (lf 11879702671))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4fc3a9c2b905ad 0x1b7c1dc86e08eab 0x1d6629285528eaf 0x79c08e475b858a) (w 0x136c2a9475d83ca 0x12c029801489b7 0x153427285488ebf 0x153630c85b68a93)) (q (w 0x18323b0c4050eb5 0x1d962f487638c1e 0x112622484e7089d 0x71c16181a104a9) (w 0x15ec2cc85a7031a 0x42ba85790aee 0x16662548550889f 0xcf40378077010d))) (q (q (w 0x154c26e825680ef 0x162430e85bf010f 0x16262ec85db0b0e 0x1d9e20a840f0679) (w 0xe761d184e90739 0x150c1d1c4f7073d 0x8d412b47698a16 0xb2a3b6c0cd0ed7)) (q (w 0x186430b476f8482 0x154c3b9c60b0ee3 0x149420487758a6e 0x34c06b80148eef) (w 0xebc27883b48ef3 0xed62088309075f 0x30c3bdc2fd0741 0x1bac13686ac8efb)))) (q (q (q (w 0x15742ad86e08eff 0x1ca42b486ec8f03 0x97435647818f02 0xb240ec478384c2) (w 0x2ec1cf4785858e 0x1e2630785c88f0f 0x17423c5c26b0efd 0x99c360478d8c12)) (q (w 0x19a23bfc77f0f16 0x10c23c5c16902ae 0x18642f3478f86fe 0x17f427047918c2e) (w 0x140429045fd8b1a 0x1e5628285208f27 0x1e5e13082650d81 0x171c2c686170aa5))) (q (q (w 0x1e6e30385b08f33 0x1022f4c5e90855 0x15342d640418622 0xbec24884448f3b) (w 0x1e862c685ac8f3f 0x17aa3d1c30f08b9 0x1e242d745eb8bda 0x1e9e18783b28f4b)) (q (w 0xe6a3d4c5250a9d 0x14942a847ab85ee 0x1aac13686d68f5b 0x144c3c347978f2e) (w 0x1ebe18883ae8f0f 0x14943d8c2bb0aa5 0x1ed630c85c68f67 0xb623dbc4650e39))))) (q (q (q (q (w 0x1ee630b858d0b8e 0x190a3ddc54d0b8d 0x100421547bd8176 0x1984133865c8f7f) (w 0x1f0e17b839c8f83 0x9223e2c37f0871 0x14f422247c7846a 0x1f2e05d86aa8f93)) (q (w 0x1f3628385010db1 0x15223e7c0bb0dad 0x99c35547d18922 0x17523e9c7830d8a) (w 0x71c19685a90bca 0x1f5e18880148fab 0x16ae0e385830b55 0x1b2a3ecc38b073d))) (q (q (w 0x3b23edc6b304c2 0x2dc3de47dd829a 0x1f7e25485548f7b 0x1f861fb850b073d) (w 0xca23f1c14d0cb9 0x16ba3f2c3270686 0x1c1c00a47e78c1e 0x13a42a347078d4a)) (q (w 0x1fae18883b28fd3 0x15523dac7b50c2d 0x5a436247ed8f72 0xbc43eb47ef8d9a) (w 0x5840a686688faf 0x1fce20687ae8fe3 0x154a3fac16101d9 0x14b41e947f789ba)))) (q (q (q (w 0x16a62d481c68ff3 0xcf23fdc34b099d 0x10e41ae83c50692 0x199400a47fd886e) (w 0x36406d80d50cb6 0x1bc43bc86668ccb 0xb5a332c6650d1a 0x1e6c30847798f76)) (q (w 0xaec16b479b8a6e 0x16bc2c285c90fff 0x14da400c235048e 0xf1c27f480387b2) (w 0x201e1fa87c2900b 0xbdc19583450739 0xe341c7833d0ebe 0x129426985708ebf))) (q (q (w 0xbec18e833d07c6 0x1d7c1d0839f05ee 0x2ac00a475f85e2 0x1d7e178875f0172) (w 0x14da404c05901d9 0x16c42c385250c22 0x16c629285368b0f 0x14d2308c3050741)) (q (w 0x1534305480b8ee6 0xb5c2138536901b 0x16dc30c85c70c16 0xa2c29282bb04aa) (w 0x14dc4068254901f 0x1dd2406c5250576 0xaec12a47758a4a 0x16362c685b71023)))))) (q (q (q (q (q (w 0x9522dbc5c705ad 0x8d43bcc2bb0ef2 0x1e263c4860c9027 0x162c2ee481585ae) (w 0x1d7a40bc5c10756 0x115401f817b0616 0x6cc0e481d503f6 0x5ec211826b04da)) (q (w 0x14542828521007e 0x1d7e17d844a88ab 0x206629b858b0c29 0xa541ec879b0489) (w 0x1e342f9479b8a4a 0x17623c6c4b1065a 0xafc16c45d98c0e 0x181c2dd481b828a))) (q (q (w 0x154c12a85bb8c3a 0x169c30285788c0f 0x7a4251481d8002 0x76240fc4450896) (w 0x207a152c29b054a 0x8d41224821860a 0x209624d84449047 0x762413c23504a9)) (q (w 0xb2a14ec29d0552 0xaa609b813304ee 0x15c22c0c5830b01 0x17b42ed458385a2) (w 0x20a629285328bb7 0x181a415c2bb104d 0xb14303482d8576 0x14da417c525080a)))) (q (q (q (w 0x205429b48318c16 0x20d63d282d69067 0x78c2674837848e 0x20e626784a509ae) (w 0x20ee0fd81bf0365 0x14d241ec7890a69 0x130429a483f8912 0x15ec2bc80009083)) (q (w 0x15ee28184448af3 0x134426b83470949 0x100420286669087 0x17062c585c0908b) (w 0x71a2c5c58b0b69 0x120c29945b5903a 0x169e2d381c6903b 0x14ea2e9c5d30659))) (q (q (w 0x17ec2fc48478f12 0x212626e87b08bf3 0x15d62bb85750001 0x16c22bbc5fb0b45) (w 0x168e2e485850c1a 0x5ec41d45fb8ffe 0x27c1ea839e9077 0x2136182844a9097)) (q (w 0x48240cc8190b99 0x137429b484f81ee 0x16142d7860d048e 0x1616062813689bb) (w 0x2722d7c4010d65 0x149429c460d81ee 0x214602b808a8a73 0x482429c3f7073d))))) (q (q (q (q (w 0x9b4361485581f6 0x216611a882e90af 0x14ca41ac8350489 0xe2c1d84533890a) (w 0xab613a82ac90b7 0xac2428c22b10a1 0x91a157c2af039a 0xd2c22342b18f3a)) (q (w 0xe2c1d0479d8896 0x102415f855290bb 0x3cc07a87d490bf 0x145421e845c81eb) (w 0x218e20883ac90c3 0x21961c8840d0759 0x762433c3930765 0x12ea14bc297053e))) (q (q (w 0x79c092486986be 0x21b6204875a90d7 0x10e2437c4df0755 0x21ce1f6887186ea) (w 0x197a30bc7a10c2d 0x1d9e36486d30ece 0x1e861b88411086d 0x3c403880730b69)) (q (w 0x4f4094812b01e6 0x3c6242853480e3 0x3ce38d84090ced 0x1512242c0f90241) (w 0xdc22e48758922 0x21e61fd813690ef 0x118243dc0bb0741 0xe2c43d44618a32)))) (q (q (q (w 0xd44037487d8a26 0x16062c0800090ff 0x1cc2440c40d075d 0x1dda441c47508e6) (w 0xc4c1944777857e 0x18842ed83aa910b 0x86410b8634910f 0x17362e785cc9113)) (q (w 0xca2445c0230249 0xfa41cf488d86fe 0x22461fd8434911f 0xa86150829903b1) (w 0x165a449c0210741 0x202c3ac45978b9e 0x2256189888c9017 0x1ee244bc52510bd))) (q (q (w 0x207a3dcc897057e 0xbec21e839d07ce 0x11d423688830e76 0x226e06686769133) (w 0x6d244ec4090eb1 0x11fc25e41b582f6 0x12e623f84b8897b 0x10fa18dc2f10635)) (q (w 0x5ec0d9443f85ea 0x12ee23f84ba8367 0x128a250c47d0941 0x11f425244a388fa) (w 0x66e0bc819a894b 0x6720cbc179032d 0x5e40cc419d82f2 0x227e28b87948333))))))) (q (q (q (q (q (q (w 0x123a434c47f10d1 0x5cc0d5448f88ee 0x12c623c84b08357 0x1d7a0c6c1710319) (w 0x143c426475f8a1e 0x21ee289887a909b 0x20823fec2ef0ff9 0x3c03b48218a1e)) (q (w 0x113e0b8844e80ef 0x22bfc57f0001 0x16940e340018afa 0x15f62e18270838f) (w 0xcb2138c5c504e1 0x175419645a58ba2 0xcb62eb832c8b87 0x13822e2c5ff09c1))) (q (q (w 0x180427045d18c06 0x15f630c857c89c3 0x16522e2c60f0b89 0x173c13845958bda) (w 0x1646304859084e3 0x16920e3c609038d 0x18142cd45a58c12 0x173e30285e08b37)) (q (w 0x178a000c5f50001 0x17942bf45d58bca 0x170e2f285c28aff 0x5219ac3350029) (w 0xbbc00a42f385e6 0x175e342801485df 0x52173c2e70029 0xbd400a42f185e2)))) (q (q (q (w 0xcc6198801485eb 0x5219dc33b0029 0x1be400a45e18d62 0x179636e80148bc7) (w 0x522f6c70b0029 0x1bc400a45f58e06 0x180637e80148bff 0x52301c6f50029)) (q (w 0x18bc00a46058d92 0x5632480148c13 0xcf2009c0130679 0x2419e460f8d12) (w 0x3e007833c8013 0x10fa19ec69d0c1d 0x5bc2eb443f82fe 0xb9e34382e68baf))) (q (q (w 0x178217ac17f05e9 0x1a542f145e18cf6 0x179634185e48bc7 0x17d22f6c6a90bd9) (w 0x1a342ff45f58d42 0x180634c86008bff 0x1812301c6910c05 0x189c30446058cfe)) (q (w 0x5631f80148c13 0xb4a03bc00300ed 0xb4e15c876d0f76 0xbca307c04b1129) (w 0xe7c1ce838f05fa 0x195a30cc50b07d2 0x16d2313c2890516 0xcaa11cc239046e))))) (q (q (q (q (w 0x18be1bf85b585f6 0x2400780130e0d 0xbfc195463f8e8e 0x33412b464986fe) (w 0x17431746858572 0x188c2e082568d13 0x33411a82c510da 0x12840f685468d63)) (q (w 0x1b761a584f70d93 0x1da4285839f073a 0xb143b646f187d2 0x2ac05c85e08deb) (w 0x1bf611a86848df3 0x1c0e36a846f0d9d 0x1c2e39a846f0e9d 0x2286232846f0e75))) (q (q (w 0x228e145828f0c85 0xbba364c6c90a85 0x22961ce8787071e 0x1db2169c28905a5) (w 0xae4158c2350562 0x22a62538550914f 0xb6a455c1e90941 0x37404e48ad8432)) (q (w 0x3dc11f88af8726 0x8f412b40ad815a 0x22c62388732847b 0x30c17348b388ea) (w 0xc3419148b58162 0x22e6060839e916f 0x1eaa45dc50d07ee 0x105c31f48bd87e6)))) (q (q (q (w 0x4c2f248bf8832 0x962460c009001e 0x37c3d748c38346 0x165e2cb8128918b) (w 0x179c2e08771010d 0x1d222f7c42b0bde 0x11ee23b847b0a6a 0x1faa3a4c52501e1)) (q (w 0x10641d748c781be 0xa1429485369193 0x1df6289877c850b 0x232e06e80df0e0d) (w 0x233628c830f0759 0xad4467c52b0aa5 0x234e187845691a3 0x178a46ac02b05dd))) (q (q (w 0x235e0048013001e 0x235246cc38b0f4d 0x1b9c46048d582f2 0xe841a483f89183) (w 0x237600982f091b7 0x17fa46fc5f70961 0x1c540098009001e 0x238e2e682d691c3)) (q (w 0x4aa472c79905ad 0x22fc1d7412b8b2a 0x212412b48e79196 0x171c424c54d0ee2) (w 0xe2c46648e985b2 0x23ae1878328919b 0x23b61b683770c7d 0x151240ac8150b61)))))) (q (q (q (q (q (w 0x3c46a48ef8a5e 0xf64147883291ab 0x20f641e82d69067 0x2302478c6230aa9) (w 0x762479c4170832 0x1172113c2270442 0x23721dbc3b709f2 0x17d246ec3090622)) (q (w 0x23d63a18013001e 0x23de2e3854d04ad 0x1df247cc0b105e1 0x211c16d48fb8716) (w 0xeba423c28d0912 0x10641d648fd861e 0xaec42448ff8612 0x115c10281b29093))) (q (q (w 0x1f941c3490188ba 0xd6419449038652 0x120421f49039206 0xca40108320887f) (w 0x23a615d88e8920b 0x241e15f84050fd9 0xc8a484c21911d1 0xe4c179490b8066)) (q (w 0x1e463c88758921b 0x952487c35b0975 0x14d20d3c2b7034e 0xbec0cd49118516) (w 0x22c00d806e9227 0xdac21b401b8112 0x20248bc415122b 0x81e09a8133040e)))) (q (q (q (w 0xb3a48cc5c50c35 0xc6a0e9c2cd03a6 0x14141d042cd86ba 0x34c06b85e0859f) (w 0x24762af85429237 0x150a48fc3e90739 0x9d408349218922 0x21de01a88769247)) (q (w 0x17823b2c7650855 0x11bc35f492581aa 0xa543ba49278d6e 0xdc2f0477587b2) (w 0x24ae02582f29253 0x1162489c2fd1225 0x111a22ac45708aa 0x10f42bd492d887a))) (q (q (w 0x24c61c583b2925f 0x1782499c9130739 0x115249ac0c30162 0xe6a49bc515087a) (w 0xbec1cd49398716 0x24f61bf84d89277 0xe7a49fc37f086d 0xbf41cd49418a0a)) (q (w 0x251615d82569287 0x250a4a3c5690869 0x5a44a349498a0a 0x252e2c483aa928f) (w 0x254173494d8812 0x14144a4839f129f 0x15424a8c3c9079e 0x186c30582d51082))))) (q (q (q (q (w 0xa2c2e285fd0b92 0x149417682eb046a 0x102444348418576 0xbac17480cd112e) (w 0x253e05c894e910f 0x25c1734953873e 0xe7437782fd10b6 0x254c271894f0772)) (q (w 0x25561e783cd0792 0xe7c287846f0ded 0x10d42b58701129e 0xf3c4aa86f302d2) (w 0x254438283c9079a 0x256617e839c92af 0x138c1cf495b817e 0x142c384495d8762))) (q (q (w 0xf241e7895292bf 0x1ffa4afc95f12a7 0x258614487ff8292 0x16da4b1c3810865) (w 0x4ec29282bb0bfa 0x8d417682eb0866 0x1c041bf85b78516 0x1c1428786f708de)) (q (w 0x1b6c4af83c9079a 0x1b1a4abc95112ae 0x254e4a989570a26 0x1bca4abc3b90ddd) (w 0x2544382895312aa 0x254e185845692a3 0x255635784730ded 0x9e41298261032a)))) (q (q (q (w 0x17724afc2e7020e 0x17f441845978b2e 0xbb417582350516 0x1c041ac88388bbb) (w 0x4c23783af06c2 0xb9c46e86f7012e 0x21ec3be834905f6 0x14942b785dd0d8e)) (q (w 0x146c37f86870a62 0x20c61ea86db0716 0xecc23285190df5 0x1bdc17388dd012e) (w 0xfcc1d082fb05fa 0x1a1c41887090a16 0x20c64a7838b0dfe 0xb9c46e80970765))) (q (q (w 0xe7427182fd05ee 0xe2c4a78831073e 0x1a1c37983b90dde 0x4a418c9510dfe) (w 0xbdc2db82e70822 0x1c0437f837f05fa 0x143c38486f708de 0xe7c1ce86c70a16)) (q (w 0x25961c5894f0f0e 0x259e0b081590205 0x25324b4c51911a5 0x253606682eb05d2) (w 0xbac17485970755 0x3344b5c4090b2f 0x4ec0ac86630572 0x25964b286ef01de)))))))) (q (q (q (q (q (q (q (w 0x25b6076805d04dd 0xbf417388a5012e 0x146c4a7839d0d0e 0x254436d883112ca) (w 0x4c00482e6914b 0xd144b7c37112cb 0x72403749718dfe 0x4c03d82a90112)) (q (w 0x257a002c005012e 0x83c1fd80051246 0x17343b882d50eb2 0x182c331862d0a26) (w 0x4fc0a386c70c2a 0x20542ee85370276 0x1c243238525051e 0x1bfc1f483e707d6))) (q (q (w 0x22944b882bb07aa 0x1636d89511062 0x11340c8819504dd 0x7341d084a309f2) (w 0x25441738107060a 0xbec1d042a98a1e 0x143c154809b0c5b 0xf9c1f5846f0dee)) (q (w 0x20c4452851b07d2 0x164a780050e02 0xeca154c5250bf9 0x10f448048318a32) (w 0x1bec37b8519061e 0x2296357846d08e6 0x2292316c50f0c59 0x65a452c00504ce)))) (q (q (q (w 0x1114029892383d2 0x143c17d862f0ebe 0x1c0437d86f7087a 0x1abc23a846d08e6) (w 0x1bbc1dc86f3129f 0x14133825d114a 0x229607b8646800b 0x151a3d3c5190f4d)) (q (w 0xde44b742a38546 0x25be237870092bf 0xc3c19349718ad6 0x142c1fb854a92e7) (w 0x25405f82e692eb 0x91c15485ac92ef 0x229433142a9852a 0x25e6285888e914b))) (q (q (w 0x9d408389770c31 0xfa44a484f70a8e 0xb9c28086870ab6 0x334201859692f7) (w 0x4ec0a686630572 0x2e41fb89588b2f 0x25fe17e82e692fb 0x5540cc806d0059)) (q (w 0x1b6076826504da 0xbac17480c51295 0x1b43e485208333 0x1bbc20080530332) (w 0x13c427c838b07e6 0xaec4bf82cf073a 0x25f40838103039a 0x14044bd86f30172))))) (q (q (q (q (w 0x14382895105ce 0x14382826b0db6 0x66618483b280db 0x20223e4c3e90de5) (w 0x9b4357480982aa 0x1f9c12281871297 0x8d414482d70b92 0x1bdc13286c712f7)) (q (w 0xe8432382fb0292 0x22924bfc50107ee 0x25fa452c1450292 0x1f2415d809b012a) (w 0x140404a809b073e 0x223a3e4c26b0db6 0x994363497f8a02 0x260e1f987d89303))) (q (q (w 0x260a4c2c5150a41 0x1f2403649838a02 0xe82036c0050e0a 0xe7a1a4c39f0692) (w 0x14942ee47c991b6 0x9ac4c3c6db11b7 0x191c1ec82650d8e 0x1b1a4c4c6f30e12)) (q (w 0x1b4384826511b6 0x25624c5c0050e0a 0x9ac36d898b07aa 0x1438282e712ee) (w 0x262e30a85b092b3 0x26224c6c22b0119 0x14382806d12b2 0xae4145881492b3)))) (q (q (q (w 0xf5413586db114a 0x260404d8505073e 0x25dc4ac80f70cc6 0x1c2400287051312) (w 0xb5a04dc6f300da 0x85c16c48a591ee 0x25de18787e492b3 0xf542db86ff12bd)) (q (w 0x1b1c42085dd0e02 0x1eca2eec52504ca 0xfec4afc5251232 0x262611a82ed05d6) (w 0x26c13286c70bba 0x14382806d0e12 0x9ac36d406d92a2 0x14382806d0137))) (q (q (w 0x1b6162896a800b 0xbb4175823509c1 0xf41d844e18a4a 0xc5c1d745dd875a) (w 0x177206fc0df062f 0x1b1a4a8c5170716 0x210436d496b89c2 0x26462ca85be931f)) (q (w 0xe2c28b80db0fd5 0x3a4cac0051327 0xe44007499786b2 0x1f941d983af06b2) (w 0xd401d85170652 0x145c2b285209333 0x267624884469337 0x267e225849f032d)))))) (q (q (q (q (q (w 0x157412f896b0e11 0x1bdc23886ae92d7 0x24dc38089a184da 0x155438484a70ab2) (w 0x25ac36d82bb0f66 0x188620085db0c42 0x4ec2cb897b0c8d 0x191c0a4897a8b2f)) (q (w 0x1bdc2cb80ed016e 0x1b1c19382bb05f6 0x994189804b0db6 0x18841d580c504d6) (w 0x165e17582e90802 0x1c0436d88411301 0x15942b486218e12 0x165c379896b8ab6))) (q (q (w 0x25ee28a87948b2f 0x1bbc00280ef0b2e 0x9444474597932a 0x148427684f10a8e) (w 0x111a4d1c3e90a02 0x13c429049a5849e 0x259c06b8136934f 0xd6421049a98016)) (q (w 0x26ae21a8439079a 0x1b24d6c8870db5 0x1bcc07789ab0276 0x1b63778663019a) (w 0x138436d825f0d8d 0xfec1d585db110e 0x1c24007836b086e 0x40c1f883ef0236)))) (q (q (q (w 0x1bfc174806d0792 0x334379800b05d6 0x1c22036c6ef0cc6 0x1b42ad8569135a) (w 0x1b637986ef0cc6 0x1b1c23582630d5d 0x1c2438086db1082 0x3be2ad85650ad2)) (q (w 0x56419487fd0655 0x1437f837f0096 0x98e235894a8237 0x3bc036811b0e02) (w 0x26542cb86fb0de6 0x694303406d800a 0x1b1c35782bb046a 0x9ac132826d0db6))) (q (q (w 0x3be38484010a4a 0x1bda08dc2fb0889 0x11ac38084670f3e 0x1484277826d0d5e) (w 0x1bbc07784e18a02 0x1b42cb86fb132a 0x252e20087b28f3f 0x3ba4d5c235048d)) (q (w 0x11ac38040ef8ab2 0x3be13686af01de 0x1e7a4d6c09f048d 0x165c37d806d01de) (w 0x3a036c9950dde 0x142c45e40ef8832 0x41a3cfc38b0b2f 0x214a1e8c52f07a2))))) (q (q (q (q (w 0xe2c429c50b016e 0xf340778102917b 0x2c188879f075e 0x3be1c580db10a6) (w 0x1bec133846d0d5d 0x265606d838b0f4e 0x119405d862d0ded 0x186c2e282350d8e)) (q (w 0x1bec1fd85250f66 0x3bc3d383af0e12 0xbb417586ff0622 0x265436d838b01b6) (w 0x1fa627b87e881df 0x1b438280ef0009 0xf3c1e4839e81df 0x1c140778956932b))) (q (q (w 0xf3c3c340ef80da 0x9d40f681070556 0xfa41e885470a86 0xc9a155c2d10a16) (w 0x1bec17d83cf8626 0x12c23784690dee 0x2c155855f0e02 0x1bcc0368705000a)) (q (w 0x56c21a42ab81de 0x9d40838101079a 0xaac36d85630a8e 0x3bc37983e90a16) (w 0x406002800b07a2 0x265a155c5091241 0x150c21c84350696 0x248602580ec87a3)))) (q (q (q (w 0xaec4a6866301ae 0x13dc1e885630db6 0x2dc4ca839f123e 0x1437f81610a16) (w 0x3bc379810107e2 0xf4627b85468203 0x26561e684130205 0x4a6094899104ad)) (q (w 0x264600588bd1329 0x265e2b181690869 0x1bbc06d89910f5d 0x3bc37980050202) (w 0x1ebe06d87f28203 0x10d4219837f0ad9 0xb44443866302b2 0x1fce1e483cd0e12))) (q (q (w 0x191c3aa87bb0d09 0x26460ac81610cc6 0x1ebe3d787f30ddd 0x26244ca80b50d8d) (w 0x36c18880ed075e 0x198a05ac04b0016 0x3b23f9c0d7110e 0x262436387f30176)) (q (w 0x1f9400747f38096 0x9dc4d4803900fa 0x1bfc05b8103020e 0x2d437787f30096) (w 0x70a03ec00b12ce 0x91416a8181041e 0x16e42a687e70b8e 0x8d4145876d04de))))))) (q (q (q (q (q (q (w 0x41e15c82d10486 0xfac289893304a5 0x9d408386c704c2 0x40c08481cd04f2) (w 0x3b401d80d70cc6 0x12c05a86ef00fa 0x1ebc005870912ce 0x1b407786f30202)) (q (w 0x8d4154400b800a 0x2ec05b86c70c8e 0x1b617682eb013e 0x1bbc33186b10d8d) (w 0x3b406d80d704ba 0x1b6c025816900da 0x1bcc08087090016 0xe72002c00501de))) (q (q (w 0x1b605d800b85f6 0x1e1a03ec38b1275 0xe4c04e40b58716 0x3be06a80a9047e) (w 0x2592080c38f073d 0x12444774103801e 0x40e37f8102820f 0x2552084c05d1119)) (q (w 0x36c18b427784c2 0xe3c02982f284f3 0xc8401b88b50c5a 0xdfc343862f05f6) (w 0xc5e02986488553 0x22da13bc2a904ed 0xf9c17d810306d6 0xaa6025806d07ba)))) (q (q (q (w 0x1134324c1ef0945 0xe3c1798195005a 0x2ec1f4887b09f2 0x144403683e705f6) (w 0xb613b82a90d0e 0x2a40cac38f0c59 0xaa4016805305ce 0x2a620a8432805b)) (q (w 0x9dc016896f0ded 0x9de2848874805b 0xaa620684110205 0xc82288c2bb05a9) (w 0x11a437d82fb0616 0xf74081846f0dee 0x1a2435747af87ce 0x1bec232846d0dee))) (q (q (w 0x17435746898616 0xca417d86f708e6 0xf7408186890642 0x1a263d7870107ce) (w 0xf743d7c36b0205 0xca2344c689068a 0x1bbc4a7830900ba 0x191c36d82891322)) (q (w 0x1b1c11a816102d2 0x1fce344836b0866 0x1bd606688170de9 0x105420886630dde) (w 0xbac17487f307f6 0xba437a47f38d8e 0x12c195481785d6 0x2e405582e710eb))))) (q (q (q (q (w 0x40c3e1837505ee 0xb43f98689081e 0x22d440b8662916b 0x205e1fd802d0d8e) (w 0xbac29289190eb5 0x1e7c38448b585da 0x10343318103116a 0xfec40b86ef0826)) (q (w 0xb43f986c7046a 0xe6c27b8542902f 0xd0e2858343068e 0x1fe6081838d0ff1) (w 0x91c14a80b70c8d 0xe7c2fe809f0b5a 0xe341e984e50a46 0x1b6a291c2ed05d6))) (q (q (w 0xde42db843112e2 0x21d22dbc46f0e02 0xe3c05c82f306ea 0x143c18087ab073a) (w 0x148c08185b70dee 0x1a243f988170d0e 0x1401686c7046a 0x1b6c14489908a47)) (q (w 0x2dc4cb84330c8e 0x1a2411a87c306ea 0x16dc3cf86ee8b6f 0x205c29187090ff2) (w 0x1b1c34480050fe6 0xc3c22f402d805a 0x159431045238a32 0xf9c21889470ab6)))) (q (q (q (w 0x18860ac84208b6f 0x15a4384898f0e01 0x260a344c55b0aca 0x2624384842101d2) (w 0x10e40b481590db6 0xf9c13286c70d12 0x1c14199832f0b6e 0xa3441f45b7805a)) (q (w 0x1fce11a89448d13 0x11c43578269131d 0x140c36387090dee 0x145429085070a02) (w 0x1c123fcc02d0e0a 0x1fe437d802d04c6 0x1bd637a866284c7 0xfec17582e9081e))) (q (q (w 0x40c20a86f48ff3 0xfec17582e90ff2 0xba64c082a90dde 0x198c14781530c8d) (w 0x268c38488870bf6 0x97c36d899b0dde 0x1c22283c13b0a0e 0x1b6c1ea83e911b6)) (q (w 0x1b1c016870504d6 0x10c421b83d50a0e 0x16dc131870105d2 0x128a131c02d0e0a) (w 0x25ac13142e983da 0xf4a131c02d0e0a 0x25ac290450787ba 0x141a2dbc02d0e0a)))))) (q (q (q (q (q (w 0x141e00284ed09e2 0x1ebc28385050b6d 0xb6131802d0e0a 0x103c33182c51299) (w 0xaa41ac86ef0206 0xd0a016c263005a 0xdd401642a9868a 0x11ac37d402d84c6)) (q (w 0x9b435785210a2a 0x17e426242638a0a 0x1fb4241861f0852 0xbec253892f0aaa) (w 0x11c437b4429926e 0x86423586fb0852 0xaec200826d0d5e 0xb4379826b0db6))) (q (q (w 0x131614582448853 0x1e9a283c5c111e1 0x266422e45b78726 0x17e618785171202) (w 0x155425389371341 0xfec12b85c10c46 0x1bcc3d388cd018a 0x1bbc1c58235005a)) (q (w 0x157436d82bb0852 0x31412b455d84c6 0xc240e083268c3f 0xf8c29e81030892) (w 0x1bdc3cf82fb0736 0x1bec23586af08c6 0xe2c28282630aba 0xb42c184290dde)))) (q (q (q (w 0x40e04d8263097e 0x26020e0c43d0bf1 0x159c4c341038206 0x162c4d687d884c7) (w 0xa2c13185d107aa 0x156436d87090a4a 0x8d4282889f0ace 0xbb417582650d8e)) (q (w 0x257a131c1030e02 0x1bcc17682eb0802 0x98c3778235005a 0x145437d42639302) (w 0x1564280852109c2 0x98c38481030e02 0xd6c268409b8136 0xbec190410389b2))) (q (q (w 0xca2131c30906da 0x52416b44298616 0x15761ac832289c3 0x160e06d83af0096) (w 0x174606d80d505cd 0x17443d384650df5 0x18b41d086f705fa 0x1bcc1dc86ef0716)) (q (w 0x191e04d8705005a 0x198e0258311064d 0x2e4055839905ce 0xb437983b90dde) (w 0xb9a363c09b0e0a 0x17441d9809d0622 0x11943824005800a 0x25cc37d46db8136))))) (q (q (q (q (w 0xe5c00280530db6 0x191c37b84e309d6 0x1bbc1c586c70c5a 0x1c1401686f30772) (w 0x2e430843978136 0xbf427580048c23 0xe2c1cb839d073e 0x17443f582e6800b)) (q (w 0xe2c00280b90156 0xbec36d86f6800b 0x138c28c839b0df6 0x255c1cb838b000a) (w 0x26c382802d0de6 0xb628587d8800b 0xec204dc0eb0c59 0x13e422242e78722))) (q (q (w 0x112c4918444872f 0xcaa2e8c4e909f2 0x2ac0ca464786fe 0x1b1e1f387c2832b) (w 0xf1420e46db8172 0x1bce02e832a8ddf 0x1bd61f4850b0735 0x9ea37bc1e7032d)) (q (w 0xc6448640fd81fa 0x1bee28c83af0762 0xcb61a083c10659 0x65a380c51911b1) (w 0x15ec0f287098056 0x1f442a184f5088e 0x3a3d7c5590922 0x23d23f5c36b06ea)))) (q (q (q (w 0xcb23fcc7430012 0x91c29a80190b02 0x91a196c2450a6e 0x143c03e42398472) (w 0x160606b87dc80fb 0x200e29282951005 0x6323d5c3e70f55 0x15fc2cd80cf1186)) (q (w 0x13122cdc5a90b4e 0x1a02262c17102ea 0x20bc32c48179056 0x20fe0ba817301b2) (w 0x1a2c443c51710b5 0xaec30383fb0802 0x1494340817502e6 0x10c09d80ec916b))) (q (q (w 0x15dc2e381bd05b2 0x204415d85bd0a9a 0x5cc13686790432 0x19e2461c17102ea) (w 0x86c10c862500ae 0x1a0404f88c28c4b 0x22d435385590d3e 0x230c34f48b584d6)) (q (w 0x1a0445a868f0aca 0xb5245ac09f04d6 0x204415d854d0b8e 0x19f2461c17502e6) (w 0x230c14588d984ca 0x19e42bb81bc9187 0x175c12c80510b7a 0x5c40ba817301a6))))))))) (q (q (q (q (q (q (q (q (w 0x10e0198043018a 0x10140dec14511d1 0x230c353855b0d1e 0x10e06280430cb2) (w 0x20fc34584011059 0x1594353868f0a4a 0x10c312869f0ab2 0x9ac340817502e6)) (q (w 0xc1c17e83268087 0xaec20084db0756 0x16fc2ed826b0d02 0x5cc12c85c10c46) (w 0x131446c457782ea 0x15dc347855b0d4e 0x175c12c85b90fce 0x36406980d70d16))) (q (q (w 0x9ac340817502e6 0x2422021c043018a 0x1a3c34f8405028a 0x1314353855b0ab2) (w 0xae412d85b90fce 0x19640b9826d0cf2 0x9ac34080c50086 0xb5a021c8b511b2)) (q (w 0xdfc2694577827e 0x176e1c5862c8b7b 0x175a312c3d51039 0x59c045481d832a) (w 0x5cc408483f870a 0x11d434f48b582ea 0x4c2eb48c38abe 0x76246cc009001e)))) (q (q (q (w 0x93c0c984b5020e 0x10f42488447099e 0x1a7c34b869306fe 0x230c23a846d08e6) (w 0x99413086a30cf2 0x5be286869b02de 0x1a4a127c5c104b1 0x1a2c43e82fb08e6)) (q (w 0x19e40b7868f0772 0x5be13286a304c2 0x19e2461c43d11a5 0x16ec2a848d384c2) (w 0x153a474c2bb11b7 0x1a8a477c5250802 0x2072478c2650772 0x1a5c349860f062e))) (q (q (w 0x1a6c23684731132 0x2ec13286a302de 0x19e4478868f0a26 0x1494416481d84c2) (w 0x1a9c0ba817307f6 0x11b4469416f82de 0x20b634b82650d46 0x36c27c82611201)) (q (w 0x20b428c83af075a 0xc3c0b7881d0d16 0x5be40e868b105a 0x1a0240ec361001d) (w 0x18f20b7c16f04ba 0x27c05b824b052a 0x5bc33e817102ea 0x11cc13586a28497))))) (q (q (q (q (w 0x20b41338678905b 0x5bc33e828b0d02 0x5d43168693048a 0x92c0b7867d02e2) (w 0x5dc2e283890fce 0x131433e417782ea 0xc4c22e424b82de 0x14940bb4389835e)) (q (w 0x1a7c237869282ef 0x205c33e44c585f6 0x5cc0bb85b902de 0x2e400f80ec905b) (w 0x1d7c2228495032e 0x1a4c21e850f05f6 0x1a7c23684730d2e 0x55c33c86a308ea))) (q (q (w 0x1964416826704d6 0x5cc12c80cd018a 0x5dc2dc816f02ea 0x20b61dc868e82ef) (w 0xa242a383f70c79 0x16e43f3824504fa 0x5d40b984ed1022 0x142c0b7867d02e2)) (q (w 0x9ac34081770d4e 0x5dc353850b0a42 0x16e43f382489133 0x5c40ba81731022) (w 0x2264021816f0cfa 0x2362021c26b0d02 0x10d41a18415081e 0x20b434d83e90872)))) (q (q (q (w 0x1a9c45a868102ae 0x196402186a302ee 0x5d40b98259019a 0x1a9c2b1882c8687) (w 0x196602186a302ee 0x205a44cc05d01d9 0x19f40b983430cb2 0x131448f434382de)) (q (w 0x1a9c1dc868f0abe 0x131602186a302ee 0x142c1f483d1111d 0x27c13e84c5105a) (w 0x16e43f387c7048a 0x1a9c0b881750686 0x19f402186a302ee 0xd6421c404382de))) (q (q (w 0x1a9c407868e82ef 0x5d40b985590aca 0x1a2c44f816f0cfa 0x159c44f43438086) (w 0x10c34583430d02 0x1a4c0e086968687 0x9b433c847108d6 0x1a7c021868b0d36)) (q (w 0x14c19341c18686 0x3542db434385fe 0x1f941c8881c87a3 0x36c43b87a7075e) (w 0x115c1a183d10bae 0x1a6c28c843d061e 0x12f21a1c0430d16 0x131626884d906b6)))))) (q (q (q (q (q (w 0x1a8c23983430d25 0x22f431e43438382 0x175e1c5877a8b6f 0x92c14485b70d4d) (w 0x5c40ba85ad048a 0x5bc33e80430d16 0x5cc2c682670d02 0x10e133868102ea)) (q (w 0x1a8c23683430d2d 0x10e02186790382 0x1f620b7c3510c91 0x145422a41718a0a) (w 0x5d6287893a82e7 0xb4a083c509020d 0x52441941c1827e 0xb4e0a289068497))) (q (q (w 0x211a1a1c5030f5d 0xcdc20f4215842a 0x13bc22f441b8836 0x11cc395441f88b6) (w 0x24c433445588da 0x117e00988d488b7 0x235a2c6c5590f25 0x58c21c45b78e5e)) (q (w 0x58e2b5837f07d6 0x30e1cf80c311f1 0x10d231ec235101d 0x23dc16a417782ee) (w 0x196615d82350c93 0x95c12a803101a1 0xcc01b83ae81a3 0x146418788648cf3)))) (q (q (q (w 0xb14066825a8cfb 0x1a2e15f85888d03 0x1a3e30a85cd05a9 0x1c2349c5170b19) (w 0x10c07a40718086 0x15d6021857481eb 0x15e2000c0430001 0x10c2bf45798086)) (q (w 0x16a602185a88aff 0x169a2d5c0430b55 0x10c0e345a78086 0x1a5e02187d4838f) (w 0xcb211cc0430471 0x10c2cd432d8086 0x166e05785e08087 0x20da34dc8bd0ca1))) (q (q (w 0xafc20287f7028a 0x15fc2d081aa8d3f 0x32c0fb84530b43 0x1014424882b0122) (w 0x209a351c0050a9a 0x10142aa86a30376 0x642e3854d057e 0xb5c2e487e7048a)) (q (w 0xafc20287f7028a 0x238c31141bb8d3e 0x51415f81bb0d3f 0x7a40ef84d28377) (w 0x6342bf859c8d47 0x240078602831b 0x209a2cec7230026 0x61c12446a791b6))))) (q (q (q (q (w 0x741a283228493 0x1e4e17b83491286 0x7b60f781ed0249 0x91412380190319) (w 0x95c3dd8754831b 0x2e41ce47af8572 0x7419147bb85fa 0x1af23e3c2fd073a)) (q (w 0x11bc23987430452 0x11fc1bf84ce8fab 0x143c08d47d988fa 0x1d6208dc48108fa) (w 0x46c397480f8802 0x115a3eac7d5102f 0x120423f8459007e 0x20b60d28826903b))) (q (q (w 0x1a5a419c5250b31 0x5ac21c44898912 0x211e0c0844682d7 0x1c2622387090889) (w 0x219e240847d039e 0x1f5613587d50e8d 0x120423f81bf08b1 0x116440e81b3037f)) (q (w 0x223e24081d508fe 0x46c39784730d79 0x10bc2c248b58e8e 0xe7c32c8671085a) (w 0x1b4c055828b0d62 0xbf4130874b05e2 0x1f6432380810abe 0xce40ea869d0456)))) (q (q (q (w 0x1c8c3ea86e7041e 0x1d0a040c05d0772 0x138c189808108de 0x7540eb82cb09e2) (w 0x22d408d872f0faa 0x1d1c44785190e2a 0xca41c082328103 0x22d402e8081111a)) (q (w 0x146438a83b90e46 0x7540e78747111e 0x14540df40818faa 0xe14267411b8102) (w 0x8c40b987230aca 0x73c040811b045e 0x120423e81d508fe 0x3340de40818faa))) (q (q (w 0x254178411b8802 0x29c17841bd8052 0x6fe0ae80ed0166 0x205a0e7c38b0de9) (w 0x20439c81d788ca 0x8ce3d282d4845f 0xb2e117826d0e8d 0xce6281826510cd)) (q (w 0x1cba217c2650da5 0x1af419c858588ce 0xca2040c0810e72 0xb2c040433980b2) (w 0xb2e1dc87148103 0x206040822f0e8d 0x3b2117c0d9075d 0x140c4334671816e))))))) (q (q (q (q (q (q (w 0x116440e81b28d3b 0x12040ea847f0a2a 0x1a74238872e83ab 0x97e12f82690d7a) (w 0x1af40ea846b0e71 0x204268874304da 0x1d0a0eac47d08fe 0x97e0ea856704be)) (q (w 0x99435e88670b09 0x5cc39c850104da 0x11fc0ea855b0e46 0x69431e42698902) (w 0x99435e86d30acf 0x11fc0b9873904da 0x1d2c12f86e70902 0x2440c6458584d2))) (q (q (w 0x8d4416824704ae 0x20ac34480f10352 0x162c2e085250516 0x20cc30d87630c46) (w 0x1ce421786898576 0x1c8c2b287430a2a 0x1b9c134874b0b0a 0x10be37f81d504be)) (q (w 0x11fc22c819f1055 0xaec419469d8902 0x18542e0869d0e72 0x1494078860b0ee2) (w 0x10bc13286d30516 0x15943a1825f0dce 0x9a43a585850e46 0x9b443341d583aa)))) (q (q (q (w 0x9940ea872f0a06 0x97e0c3824483ab 0xb52134c68f01e1 0x15e2217c8330f6a) (w 0x167a2c2c5a70346 0x16a2347c1ab038e 0x3b215ac2bd056a 0x11fc2de42bd8156)) (q (w 0x206391808108fa 0x7543a3846f102d 0x11f4040874288fb 0x11f606785788103) (w 0xb5441381b90489 0x16f62e685c10b16 0x606880010b25 0x4ca068c14b12b1))) (q (q (w 0xb2c04045938072 0x1ce44b481d50e8e 0x12040ea874703ae 0xaec2a8408188fe) (w 0xa1c0c4824c83ab 0xb2e1bf832083af 0x17b223fc23b0b51 0x12b42aa44818096)) (q (w 0xb0616088ce8d3b 0x61c11a8183089d 0xfc40b087c4889f 0x1af60ac863a87e3) (w 0x17f2011c0230ded 0x32411e4237846e 0x127624e8196847b 0x46608c811705ad))))) (q (q (q (q (w 0x7622fec43d0889 0x20403b41d98102 0x1b4e04087fc80ef 0x2082373c0810f09) (w 0x20442146f78102 0xa76040829c8dff 0xa5a38ac081103d 0x20441c42978102)) (q (w 0xa8604082a08e47 0x22152c0810549 0x20400740098102 0x4e0408012801f) (w 0x2372113c081044d 0x2042fc472f8102 0x1ce604087ea8bf3 0x1812040c08108bd))) (q (q (w 0x4c2f6445f8012 0xdac39c80090e87 0x16c191474786ea 0x1d2e02e864680b7) (w 0x117e009800f08bd 0x1e1600480130bc1 0x1d0a29dc28b0a75 0xb523a1c009001e)) (q (w 0x636122818d03b6 0x26320edc28f0c81 0x12823eac167070a 0x4942a5806300ca) (w 0x1fc435e864c80c7 0x1af63f186408943 0x87e10f822503b1 0x135a112c9630c51)))) (q (q (q (w 0x62412247d986fe 0x3c3c247e3850e 0x1fae04986048f0b 0x117a256c4ad0aa1) (w 0x12f23f8c40f082a 0x89c17247fd86da 0x205e434845885cb 0x207606980d70e0d)) (q (w 0x4de1018201026d 0x8061b9837b0c7d 0x18fa40fc3850871 0x34c3354821882a) (w 0xd2c25148338bc6 0x18842184839888e 0xcbc19983470872 0x1162310c6c90a86))) (q (q (w 0x121c2444843894e 0xf841f780128913 0x164e01e859290cf 0x1cf2447c1f70aa1) (w 0xbe422448b5883e 0xfb422f44498926 0xd5c18d43ed87be 0x632467c3270656)) (q (w 0x112a469c5cd0b16 0x1d2a46ac4e309de 0x1b4e1bf81090da6 0x252a3a5c3710c7d) (w 0x10e246bc5b10ee6 0x3ec08f437986f2 0x237603d808a91b3 0x876111821d03b1)))))) (q (q (q (q (q (w 0x1fca111c2bf0fbd 0x61422748e38b82 0x23c6185845c889f 0x197247ac4b3083d) (w 0x7940cb415b82b6 0x23e613286c491ef 0x112a483c4b309ad 0x12762848445093a)) (q (w 0x1172484c04b0e0d 0x40c040403b8076 0x1114296822705f2 0x11cc38e4081888e) (w 0x14244ce41038d6a 0x19ec2398695121b 0x249a48cc17902fe 0x13d404049279106))) (q (q (w 0x12442848277020e 0x1c94237871c8103 0x1b3c23986aa820f 0x1b5423a86aa9277) (w 0x1ae423a873a928f 0x253e40b845c929b 0x11d40db89190d41 0x1cc4234872a9233)) (q (w 0x23d618588f492ab 0x241a412c2f91049 0x12640ec490786da 0x3ec034863e8933) (w 0x2422034c121024a 0x12cc4a9490980a6 0x12de25b84ce92a7 0xb5c4abc7b50fed)))) (q (q (q (w 0x258e15d877912bf 0x9dc38481e5088d 0x124428484ed09de 0x77c22342778ab2) (w 0x67c20f41df8e12 0x2140ff823092cb 0x16ec3ef41ff811a 0x113c1224231905a)) (q (w 0x8400f844a889f 0x150c1a386c892cf 0x25ae0c1824492d3 0xbfc07680270895) (w 0x255c41b496f80a6 0xaec119824692af 0x14644614971846a 0x25ce28189849187))) (q (q (w 0x1f521f8c55f07e1 0x140c29047d580ae 0x260e2b2893e9303 0x30a1dbc519076d) (w 0x11dc24440c38a26 0x14042ad89848913 0x4ec1fd8982930f 0x224609d88909307)) (q (w 0x115a48bc159122d 0xdcc3c2498986ae 0x1524297849886e7 0x102411144998a8e) (w 0x14b41ef86208a93 0x1db42dd8548931b 0x263e2dd876c8a93 0x20822a4c2bb0a91))))) (q (q (q (q (w 0x12c1944821881e 0xdd41b580089323 0x265e07d8134932b 0x3b24abc95705ad) (w 0x141c0d34999809e 0x2612257c2bb095e 0x119435c45078ab2 0x1c7a4cec4550d6e)) (q (w 0x1afa4d0c6b508da 0x1c924d1c46908da 0x19ea4d4c6b508ea 0xdac05449199232) (w 0x24b40f287088153 0xc4c178492d887a 0x1b3c23286d0935b 0x1ede3db871e935f))) (q (q (w 0x26c634a84650d31 0x151a4aac8a112a9 0x194a4d9c4f509ce 0x1a524dac64f08de) (w 0x1b424dbc6a108de 0x1a924dcc6d508d2 0x62c11c49bb8b1a 0x1e520ebc1d7049a)) (q (w 0x14b436442398ab6 0x150e2968542849b 0x7a429e80271265 0x1d7c290857b093a) (w 0x26f6285893385f6 0x1d7c24e8027123d 0x1e124dfc43d05f6 0x1f824e0c3e307e6)))) (q (q (q (w 0xe724e1c0af071e 0x2716182884d004e 0x11324e3c43d0ebd 0x2726285849b0602) (w 0x272e1f183f30c7d 0x18fa0fec1fd03b1 0x273627b852d0b2e 0x64621e81911099)) (q (w 0x125c2cb84f71239 0x2136057884e892f 0x107a427c81710c1 0x1b743b449cf8626) (w 0x5d236ec7e1073a 0x4c177476989ee 0xc14180833d001e 0x61c0c180428603))) (q (q (w 0xe3419e82f08087 0xc4c17e82f7071e 0xca4195839f0616 0x21dc0bd82f293a3) (w 0xc7c27c838f08ba 0x27441cf839d0042 0x8d402140218a2a 0x163c0524043800a)) (q (w 0x209a2bac0050aea 0x18a22c7c2c30342 0x180a4e8c2190436 0x2124e9c0ab0172) (w 0xfa43e2408580ea 0x16ac46f49d58abe 0x8ce119825e91bf 0x9224ebc23504bd)))))))) (q (q (q (q (q (q (q (w 0x4a42dc81110fce 0x6c60d8841e8223 0x18b24ecc0ab073d 0x142c24882fb072e) (w 0x23e613588f8872f 0xf8c4edc38d0735 0x2ac2fa49dd8a16 0x24b6248892c93bf)) (q (w 0x5fc19e838d09fd 0x9dc29044ff82fa 0x142c1fb82a293c3 0x278e28585068547) (w 0xca224cc2a10931 0xc2c02e89e586da 0xfcc2ce49e78f6e 0x3a41cf49e987c6))) (q (q (w 0x27ae0ac8421071a 0xcf400782ef0735 0x13dc05c80ab0552 0x18843788439131a) (w 0xaa61f4850b02d2 0xaa4310c16902ed 0x13d44d242a987d2 0x124415587d10686)) (q (w 0x70610b81c08557 0xd0e28589a712fd 0x10da27ac33d05e5 0xb62378c371082a) (w 0x24aa4c6c2b70422 0x1eec1cf80ed071e 0x35c06982ee934b 0x269e3dd89a5073a)))) (q (q (q (w 0x40a4f6c0b707ee 0x24b44d049ef8772 0xe5e05d8396925b 0x24b24f8c36d099d) (w 0xee44f7850b072e 0x268425989f0872f 0xee41cb87d113d2 0xcaa1cbc9ef0922)) (q (w 0x120c22247d180b2 0xee41cb89a8925b 0x1b43dd849c872f 0x7e425849a985f6) (w 0x2dc1ce454f8a9e 0x194c0a689ec93df 0x27c628586730d42 0x27b24efc0b913bd))) (q (q (w 0xbec37949ed8a16 0x11f6064847c93e7 0x27b24fac4f91049 0xdbc46e49ed829a) (w 0xbec4d6832691bb 0x26b60c8805d032a 0x1a0e341846f0dc6 0xc4c177838f13b1)) (q (w 0x1743dd83290656 0x5e44d649d9936e 0x1a0c37449ad938e 0x1b9423286e28d07) (w 0x3c4fa859693ef 0x277419383570636 0xbec285805d13e6 0x27e600482f293eb))))) (q (q (q (q (w 0x24724fdc3b91341 0x12444fd83e90ed2 0x1ab23b4c50b133a 0x142c24b415b82b6) (w 0x2e42e8449787d2 0x27ee3b489a2923b 0x152a154c5630551 0x3c24d89c911ee)) (q (w 0x12c39c8323061a 0x142c3dd806d0c0a 0x13e427b82fb13ba 0x1b61f48175071e) (w 0x1da63b489fb1299 0x1e3c084835d13d5 0xa242bb48f793aa 0x27261dc87b68aef))) (q (q (w 0x27ee20480cd1091 0xb363c782cd0211 0x424166830d13d5 0x157c1f4850b0f1e) (w 0xe944e4895513aa 0xddc00442cd8ed2 0xe944fa49c986da 0x180a166c2cd0ed2)) (q (w 0x150a3b4c9d30202 0x107c2ce84cb0992 0xc4c0d787e50652 0x1744f487bb0ed2) (w 0x41c081850b13ce 0x23da081c2cd0772 0x150e1f4850b0abe 0xe2627c84f10711)))) (q (q (q (w 0x1da62a588ab04a5 0x18640bd88f109fd 0x13dc27c838905ee 0x142c4bc891f09e2) (w 0x39c178888c8713 0x1f1430786190156 0x1eec48c89270abe 0xe942a140e787d2)) (q (w 0x13fe166810301ce 0x51c31a846f0c65 0x8d44da8289106e 0xaa41c086830576) (w 0x2dc27f89d90e06 0xe940738389013e 0x40c1f482cd0a16 0xaa413080e68553))) (q (q (w 0x15d2073c2cd0206 0x14f41cb41038122 0x11144df82a99352 0x26b421e850b05f6) (w 0xaa21c4c0e7059a 0x142c17d844500da 0x39c16689ad087a 0x1baa036c3890486)) (q (w 0x20d2073c5590ac2 0x97a154c2890292 0x52414482db0f4a 0xe264fd85c6859b) (w 0x13f44ba834b0ed1 0xa9c45d839d09ee 0xa9e28583f70182 0x62c0e3827f0489)))))) (q (q (q (q (q (w 0x1f8c0d585a10b3e 0x209c11e8257019e 0x6ae11a85c10b16 0x15421cbc38b0759) (w 0x13a41d644ff8f6a 0xddc25e86a28a7b 0x6ea25ec1c9065e 0x150e37686770c4e)) (q (w 0x95411d84890a69 0x1b3c21e8459033e 0x102c20386d1094e 0x16642a884ad01e2) (w 0x159436a85250f66 0x1d84366423b8572 0x15343b887630476 0xa3c3aa85c70b92))) (q (q (w 0x5241ec85fa8477 0x1b14203c28f04ab 0x4da244c26504d6 0xfc12d81b3018a) (w 0x10f422b8459033e 0x3c41fd84a70d9e 0x1dc43b187b30aa2 0x1b442e385c90a9a)) (q (w 0xaec10c842f05aa 0x15940ac86d50a4a 0x8ec32f84890d9a 0x1b1436c86ab051e) (w 0x9ac28e80050c86 0x161209bc26504da 0x15f4415823b8342 0x153400285370226)))) (q (q (q (w 0x6140c187630b8e 0x8d412380a1048a 0x86416a85c90fce 0x14a411d8826885f) (w 0x153400280a1085e 0x6140c182470b8e 0x17243f38235048a 0x2442217c21905aa)) (q (w 0x10f422385250906 0x604217864f0ca2 0x8cc28f824508f6 0x17243b187e7046a) (w 0xb542e3854d105a 0x21e2217c6270432 0x21a42aa82090416 0x67c4308459094e))) (q (q (w 0x5643f9882b018a 0x1ca433b873f087a 0x12fc28e842f0e6a 0x20b43b882350466) (w 0x86416a85c70a9a 0x1fb2105c1370c4e 0x221c22c83fb094e 0x1fcc41580c5033e)) (q (w 0x1cfc38d843d027e 0x1db428e87350cae 0x189c16a85c70a9a 0x31c205832c885f) (w 0x14943f987b30196 0xf5c2ba40c7846a 0x32e00285790ba6 0x82c217847b018d))))) (q (q (q (q (w 0x1dc43f38763105a 0x8cc2e385c90a9a 0x189c002821905aa 0x194a063c137046a) (w 0x1d3a105c64d0aca 0x8ea1ebc7290aca 0x20d43bc857d0306 0x44c08c81170b8e)) (q (w 0x44e05180a1046a 0x17042c58271089d 0x203430a810d0346 0x28408985b10bf6) (w 0x1a5a086c525046a 0xd541a0810f0afa 0x15442d889110782 0x84c3b886150f66))) (q (q (w 0x25c42d6858b0422 0x14940868837048e 0x8d42b28741021b 0x43c390810c821f) (w 0x14063820b07ae 0x31e09b82350c4e 0x18542a884c11221 0x25c42d6858b0ee2)) (q (w 0x4362928235048e 0x1adc41a843d108d 0x244407881170906 0x1682078c5250b62) (w 0x1fcc41584ad0062 0x185430585c10ee2 0x43405080a301e2 0x1afc29286890d72)))) (q (q (q (w 0x1b0c32086b50aca 0x147c1368005018e 0x31e09b82350c4e 0x3c620783dd0865) (w 0x43e1ce891d0735 0xb32063c2bb018d 0x6ec31d41138432 0x189c135854304aa)) (q (w 0x1cd208cc0c7026e 0x6ca0c1c7290c5e 0x82e22c8457007e 0x84e27184ef0e29) (w 0x14b41bf817512d1 0x10c4285838d07be 0x9c6206825587be 0x1c22166c3090759))) (q (q (w 0xb321ebc44703ce 0x104448a42cd8822 0xbbc39782ca87bf 0x3c00980090ff2) (w 0x1c64239870e8817 0xbbc0e7442f8d66 0x113e271853c839f 0xebc1d983cb0839)) (q (w 0x147615a86488983 0x3f228fc0590c55 0xe6a07ec52f0532 0x25aa14cc30107ce) (w 0xbcc1d645298526 0x1494134452f85e2 0xa240dd42698576 0x150e14581ba8a7b))))))) (q (q (q (q (q (q (w 0x11722bac28b05a9 0xc3c2bcc17b02fe 0x1b2a2c2c68d0a32 0x15944c2459980da) (w 0x112c491857a8b3f 0x5ec23045d38a06 0x260c348446182fe 0x8d431e86070ef2)) (q (w 0x1aa414585250576 0x17d413286930c0a 0x3400380110952 0x17842fc8601034a) (w 0x34003801104da 0x1c00885e502fe 0x236c4164619801a 0x17e430286010576))) (q (q (w 0x149413682650bc2 0x1c00885e502fe 0x1a8230cc619001a 0x17e4300869308d6) (w 0x1c13685e102fe 0x18643548011001a 0x24400c85a08c33 0x6e40f885a18062)) (q (w 0xb543f98823048e 0x188c2e685c10b16 0xaec11a863d1152 0x1a4414585250d0e) (w 0x9b423385e08373 0x189e00680070022 0x1414354859f0371 0x1a9428a84591376)))) (q (q (q (w 0x189c34c817b02fe 0x1a9413286050bca 0x6e60088007001a 0x145422c84c71309) (w 0x140c0bc844702f6 0x6a40c6462782fe 0x162c415823d105a 0x14d430a85cd0b82)) (q (w 0x180415d8525046a 0x1244354828b0c4e 0x1a5428184470906 0x1a1c0bf81790372) (w 0x181430c868d0bca 0x1c00686a504ca 0x9b435241b98022 0x186423585e08c33))) (q (q (w 0x1a840088007001a 0x5ec4a746198372 0x1a6428a81d102fe 0x6e635281b90c32) (w 0x19fc3de851304a5 0x5f413e828b051e 0x13fc288417d82f2 0x1740e1820f0576)) (q (w 0x178c239867b0a4a 0x1c008817d138e 0x1a640bd8179001a 0x3400380110bca) (w 0x1aa4036858482fb 0x5f634c84a702fa 0x1a42230c30f08c1 0x3b43b881591296))))) (q (q (q (q (w 0x196c062809f0b8e 0x1ac432c897105aa 0x98410786050516 0x5ec0bc805d0386) (w 0x44006806d0d52 0x271c34a44ff800e 0x5e427f85e108e6 0x4400684610d1a)) (q (w 0x5f434c82bb000e 0x3400380110bca 0x5e43af89b082fb 0x6e40be845102fe) (w 0x5fc0bc875e88c3 0x14461f3887089ff 0x17961f3856b0f89 0x1c1c133846d0bc1))) (q (q (w 0x44003846104d6 0x5e43ce4619801a 0x72c22384a302fe 0x253a251c17f02f2) (w 0x5ec30c86990a2a 0x189e25f81d102fe 0x8c231ac3eb0739 0x14544274231858a)) (q (w 0x196e20883968c93 0x10d2251c4a3136d 0x1a1e206868387ba 0x11a434c85190f45) (w 0x189c383817f02f6 0x1a960068011000e 0x1a6427188170af1 0x5ec25f84690946)))) (q (q (q (w 0x189c38381d102fe 0x1b40068011000e 0x4400386270e0e 0xf7419e417b801a) (w 0x1a942ff41d187ce 0x34008800702f6 0x128e1ee817482f7 0x73a2bcc5170759)) (q (w 0x146430041cf82f6 0x189e23486008bff 0x15e438383ad0a32 0x15e60bd82f305e2) (w 0x145c28c86270e0d 0x1fcc43e86048c4f 0x3143d986230b82 0x15e41fd86270766))) (q (q (w 0xbc417781cf0bda 0xeca0e7c17b05e6 0x189c0bd82f305e2 0x73c2ce81450cca) (w 0x5ec19883350676 0xa2c45241cf874a 0xe0402d4579846a 0x86c10c86090bc2)) (q (w 0xbbc42485c705b2 0x10740e7817b05e2 0xbc41d980c501b2 0x5ec19d833505e6) (w 0x18fa02dc62707f6 0x146430084690a2e 0xcd4198805b0a5e 0x16e15d817b0676)))))) (q (q (q (q (q (w 0x12ea0e7c6f50bd9 0x107622e8457040a 0x16c297c26b1181 0x5ec198833b066a) (w 0x11a420e860080b7 0xcd417882f5097e 0x1c1c23485ff02f6 0x140c38a405b80b6)) (q (w 0x18fc23885b7083b 0xcec17a84bf08ea 0x5ec198833505de 0xbcc17781cf0a62) (w 0x11c42f141cf82f6 0xbd425f8531083a 0x10760bd82ef0662 0xcd419881130a5d))) (q (q (w 0x16da297c17b0676 0x5411a852f093a 0xe6c20e85ed07ee 0xbcc17782f50a0a) (w 0x73c2ce81b70486 0x5ec19d8331066a 0x10761dc8706802b 0x23840e7859d002a)) (q (w 0xcc419a833b00b6 0xffc34b401582f6 0xbbc02e832680b7 0x5ec00a85e105e2) (w 0xbcc177887a802b 0x5600a860502f6 0x21aa0e7c5151201 0x11360f6844d03ca)))) (q (q (q (w 0x1772297c4110bb9 0x50c3dc45ff881a 0x65c00f83248c13 0x1c5422281e9068e) (w 0xad434e85a8864b 0x15ac1c2816a856b 0x189e05c83a082d7 0x177406a861105e9)) (q (w 0x13e427384ef0762 0x21602380848763 0x14e629c87891159 0xe74005802b0339) (w 0xbec2e881748c23 0x6763088027033a 0x174631682fb0ba1 0x20d2308c41705cd))) (q (q (w 0x8642ba46978516 0x14ee30a853a8d3b 0x2402352c38b059d 0xf94004403b8076) (w 0xc5443146a987ea 0xf744ae46f58a32 0xde2384c38b081a 0x25c08e476987ce)) (q (w 0xab4092479d8126 0x51c16d42ad823e 0x10f422547a5851e 0x105c18047b58a06) (w 0x211e18782ca902f 0xe7a313c2fd0c4d 0x13e4225484f87ca 0x2782431c2fb0c5a))))) (q (q (q (w 0x2dc31a48698ab2 0x21ae1f584328c6b 0x144c1c780b1073d 0x21e6029832a90e3) (w 0x32c3d983550aa1 0x6405080310ee2 0x20dc45283db0b8e 0x1de42fd82d70d2e)) (q (w 0xa3c15d8525046a 0xf6e3ae81968197 0xeca3aec14312b1 0xcdc1fc48ab81aa) (w 0xc240044337865e 0xdbc315472f8e5e 0x1b3c21e8932915b 0x9b428a879708e2))) (q (q (w 0x117a45dc6d70a16 0x236e1e28359068a 0xf541ec87bd073d 0xdc41ee845e91e3) (w 0x1da43f88437086a 0x1a023f8c56502b2 0x1b2c44b88f78b76 0x6943f8865f1336)) (q (w 0x1b44281826d0d56 0x11ac36a47f192e6 0x9b435587f1122b 0x9ac36289730da2) (w 0x1b6443489148fe3 0x9b436886ab0fe2 0x3f8c50312e6 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,6287759922768338561933927166033924),(2,67),(4,119860593524869),(5,15369732244),(7,119860593524871),(9,119860593524883),(10,80273342496881),(13,515044718053547161499015979150),(16,9187577554024793768084),(17,98967322140813),(22,139102986625172),(29,9076838540037124849815),(32,7932847631706153353351),(33,51509734987502575367690101888523583492),(45,17614238573117501033245926504272347180),(49,344407298648360227072717044857660658319505),(52,41210530509533317509903960959219826808),(54,16979533911),(56,389300641935207681905832873525591345864708),(59,4422080338314117699579800034803847),(62,15369732311),(64,77380587593330981445533858),(66,7674566198024459092103),(67,1720545488266575894),(77,15369650313),(84,1013430876330262687),(86,968373436358566035),(90,14765711541),(97,8117513257767505510534),(99,9482761497892474323009),(101,4612163435725574111261),(104,11806353092076256960529),(111,999917328669073543),(115,1157564208629350464),(119,118209647952019),(120,1013430326641557663),(121,1135024764445753439),(122,2150128559605231334346751075393563),(126,76471679389624492671361171),(128,134155183751315),(129,126113435359428612),(131,1080989269927862368),(132,132506252263593),(134,37783101119885884734742548),(135,9003042553244362899624),(136,3467903368067434568560936209709600260613185558),(137,279804977834402324929709416477),(140,9482761497892609032257),(141,436896996973215775),(148,28412044382406501225152534),(149,129660762420795607546511374),(155,1157563659410702388),(173,8301791526421677801502),(177,132506252222621),(181,1085491220019945617),(183,138554573168781),(184,136903963369620),(185,1121527164602957921),(186,15369732306),(187,1153045214430617760),(189,1335409),(190,105564056002662),(193,9298244455434923311200),(198,3568538476257635046128936893837132156448686086),(200,127008962322565),(202,1876115),(203,810742502202318980),(204,1108003719927685270),(205,1026915284316102788),(206,120958360027301),(211,1396172513696170031),(213,589386673847065438610858665177498918436904),(216,1071983718196174983),(217,95668787273862),(218,126455515512999),(220,12886237304),(221,436884902009806879),(222,7342691439533838475398),(223,60150036978055297937506438),(224,26296534892061089111187473),(227,1769972931565568044),(231,9187519004479382159494),(232,123709890871459),(233,12886466718),(234,210014909087809),(235,51177428023221085793878941840464576518),(236,102266259734690),(237,6198808639032118452264),(239,73753182891143742128267432),(246,8744747577974843482260),(254,860289795288826018),(255,4868293345967529398097962876371080),(256,9150598490336890331256),(259,549707643026093256057979797638),(261,9076870067985174610088),(265,9298271534214339461316),(266,4612194975767178092576),(270,837766848812695697),(271,1085469776657326242),(273,14093821435703147896863),(274,68010268698575905854128144),(275,1085473625552068770),(279,122060220711071),(280,4169428083100581437471),(281,250083535267882063511752671273),(283,15237560097920202006581),(284,139104933036257),(285,262463237744544753136515039236),(286,170430141284371),(292,11363649242107862130708),(293,4612235510912603635741),(294,633901773675297423283573186764),(295,238047623168022),(298,1153060607929073883),(303,11363649245956354228265),(305,132506520838351),(308,4612194980714980540464),(312,1153060607929049303),(315,76473745681695617137934504),(316,122060220784775),(322,1711436584052023325),(331,869298643609600157),(332,73752924618707915652055245),(334,1139514621251829917),(336,1139516821281816738),(337,1153060609606557853),(338,1139514621721690274),(339,1139542662422372509),(340,29318849481636657039179805),(341,633901773859782885566607753384),(342,5111711971772587458231506138464396),(343,1135012671898681500),(344,3210012724991264808980),(346,1000371008327802053104945807404),(350,87970997756040),(352,25636356155),(357,132506252263620),(358,1108009217821393103),(359,136903292125332),(361,495449289687171103),(370,633898145016045481903791554720),(371,1108007568822427798),(372,1135039063399170237),(375,887298196832829572),(376,896305396087570564),(377,950348591616016516),(378,124804368744580),(384,125908712800453),(395,132506520920197),(397,1035945575865442438),(402,41875631369448579203028976807133380773),(406,34714098371530974360876913147404806476809793323014),(408,923326993851793540),(410,932334193106534532),(411,1135030266232430748),(412,13960265873),(413,986377388634980484),(414,119860593524899),(417,1153060609539711124),(420,134154513129620),(441,68010121075103512023670824),(444,9445818456959310471328),(452,176477455261727),(459,135254830145734),(462,14765555860),(465,138005085651092),(471,122060220711062),(472,125909316911319),(474,123709488226454),(475,8523395679381877997718),(487,127006747459719),(488,15503909011),(491,73753182891143742128193677),(493,445709195115306919975552450692),(495,1153045214095073440),(502,9335065932723052249140),(504,139104395993245),(515,68725986828317),(517,68010121102126211715580016),(525,123160269340830),(526,9150242659781671919703),(527,130857387475110),(532,127007553347720),(535,1117018066276122710),(543,15436906723),(548,132506520756388),(550,4949474988141426546028659145416852),(551,134705074331846),(554,126459139006505),(557,1108003719121903763),(559,981897982156111924),(560,1573027),(573,208924121587772),(574,1787976885251268612),(575,1819512526996881452),(576,1134987379641188476),(578,66497856896837421320347796),(580,1121465033201975325),(583,13429734148748914294828),(587,139104395993293),(588,633901773675301922483341738146),(590,76473007717332334281031812),(592,88517128732700),(593,125909182669010),(594,1135037413527748780),(598,1720442135448633391),(599,463922443028152367),(600,13503521126143398363182),(603,9445818463005819134127),(604,131957436235982),(605,131957436039342),(606,1085493967792218277),(608,74357203016031898994720918),(610,9445818463007295275182),(621,210013029818430),(622,15385147558008749203476),(624,11806353092076257116189),(634,65894242622850078675615876),(639,1876131),(643,1139547611298930919),(648,140752589529248),(654,1000287590675154022842518306838),(655,98965240840208),(657,130857387614374),(660,11363757328498919055401),(663,9076811512392852299911),(665,14020088513050473963612),(668,309519165960660268824102510624),(669,15938549889018276356149),(670,436884901539864605),(673,563003284097769503),(676,4169428079253096144927),(678,3383607),(679,945896811228035281817214500927),(686,1004416529646256264),(691,4612149942519683522601),(698,11806479192865823432752),(699,11806208975238309601309),(700,4611978786491584479254),(701,1121526064957112516),(702,124826092160020613624643610),(703,1823994134176776196),(704,716158662347915399),(705,968387732627292295),(706,15503482966),(707,169882935853116),(708,188572552904726),(709,3547445),(710,139104933036273),(711,170427859460137),(712,3219733),(713,8191250673024489439367),(714,3514655),(715,16980263117),(716,1139528365549494324),(717,6198813155830516449320),(718,1008926177124515936),(719,1121530463808970977),(720,252559716987521837670137520149),(721,176480005619772),(722,14499618272979467206722),(723,1783483730447679532),(724,1819512527466643500),(725,1842030525603495980),(727,963862685744357416),(728,208915598639164),(730,15369633928),(731,1026940575633997924),(733,3137847),(734,130868618329269356206637097),(736,3547447),(737,14942340130748496445506),(738,1878068121400131634),(742,3547457),(743,3252569),(744,1031423281989845124),(745,75264081897717705106325636),(746,3318105),(747,134154848206981),(748,3449175),(749,15369691284),(750,1108007568553951367),(752,756685010740740136),(753,1026900988382969956),(754,1085491219013312672),(756,15348127970173423058976),(757,3514721),(758,1134987379439861884),(759,29319919527915765226536982),(762,1080944183911415920),(764,1121523315976626344),(765,563000535318757408),(766,1099008066954502340),(767,9076811514592211124359),(768,1035908187637710950),(769,1008886589873487968),(770,810728206269186100),(771,549490835746865190),(772,4612077867332318519313),(774,63475173286816934754680979),(775,132506655137927),(776,1108005919286091926),(779,3137845),(780,1335399),(783,170434436251698),(784,1153045214430617793),(786,1711498165360763002),(787,16376283269),(790,15369650324),(791,132506520920200),(794,15101100189),(798,563003284097769510),(799,1117012568181407864),(803,132506252247176),(804,75264487748623469882228902),(812,292766964685078550),(813,1108009217821368518),(817,14430011527),(818,83021986971678),(824,87971467542664),(828,122060220211335),(830,127008694296791),(832,170430141087775),(833,1153045214564933792),(834,1396163717603147807),(835,1153045214363574432),(836,4612194981814559318069),(837,1544786353596915734),(839,262474118076930293647676858374),(841,139104932995287),(843,37781330218939061262123040),(845,1139537163991171100),(846,96718677764131257546350633),(847,1724914395572043808),(849,1085498366040055973),(850,136903627669652),(851,549499631839911974),(852,121509860581509),(856,68725315641375),(862,756693250768879644),(867,15101173908),(868,633901773896676373164203933900),(873,1153054010858872992),(877,15101173893),(878,633901773675297423283572678804),(883,869299742987010207),(887,1008928926910234782),(888,9445818456958437687455),(889,13960249513),(890,1040455223410835663),(891,9298240002969432588421),(892,92368977051688),(893,8523395679379461947524),(894,1396163717603172383),(895,77380550699847784177467564),(896,15503909014),(897,1080989266975072308),(899,1116972980930379896),(900,1013430327111237780),(901,1135039062794535033),(906,76171329727819428086251716),(913,77380550699847784177729740),(919,981902929958592674),(924,123709689569415),(929,1135026966690889852),(931,1135030815786934396),(932,1711436585461653564),(933,74962293160180313788874872),(937,1441187618913255455),(938,1441187618913247261),(939,1008923977161056320),(940,210015110283326),(941,210015110283295),(942,11806208975237504294929),(943,15369781412),(944,210015110307871),(945,3416445),(946,14056855885013754445856),(947,8302039248048467902494),(948,1153054010859167904),(949,170428463489046),(950,1396163717401845791),(951,864796143829500051),(952,3383679),(953,3137917),(954,4612122919272450531357),(955,4612100397426224365599),(956,292766964483670048),(957,134154512662661),(958,14094344325),(959,8053588008),(960,1157562001754161216),(961,12147228712),(962,981897982156013608),(963,14765670581),(964,3121473),(965,106113677393950),(966,2271904730338006202848682145497134),(967,1153054010859307228),(968,194072191680574),(969,1098993771558256773),(970,17181909238),(971,8053489704),(972,176479804309566),(973,4612122896731656716317),(974,6936696433976968110220),(975,16980304077),(976,9445818456958974943392),(977,1108012517094514854),(978,11806479192864883712017),(979,127008023134358),(980,210015110414430),(981,134155519803597),(982,210015110414398),(983,2398346973049755246614),(984,210014908956737),(985,210015110283329),(986,1121523316177797284),(987,1035953273654157408),(988,4612077867332318527519),(989,1802373),(990,9999646748),(991,12986944727638753280032),(992,86865713889310),(993,14765629588),(994,1153054010859290784),(995,120960239321221),(996,76171329655755785660235924),(997,92368976379944),(998,136905640345652),(999,136349442048052),(1000,13960249489),(1001,4295393320),(1002,1085491216597000332),(1003,968383332164452484),(1004,1153054011731746992),(1005,117653515960360),(1006,716158662482231432),(1007,1720437186975481918),(1008,139102315061396),(1009,11363649248705133297709),(1010,13758939272),(1011,3416373),(1012,1153060607593439420),(1013,6641507992001781465140),(1014,4058707070319363227680),(1015,810736450055700532),(1016,9445854487955688030260),(1017,170428664815638),(1018,1013396237888684168),(1019,210013029646387),(1020,1080983771162443888),(1021,9445818464105330745541),(1022,1085498917272559790),(1023,1441205211435073565),(1024,292766964684947476),(1025,1711436584387518493),(1026,74357940935342691024781490),(1027,13758603412),(1028,87421241950353),(1029,4612235516961863745596),(1030,4612100385331260833830),(1031,1720443783642538046),(1032,170428664791078),(1033,292766964684996640),(1034,4612100385331395133472),(1035,8449613206687204286623),(1036,1445724208050700348),(1037,1441205211434975263),(1038,1116980128896811128),(1039,9445818456959310102673),(1040,9150598493085333971064),(1041,169328817643556),(1042,1139544861513105613),(1043,170428463489062),(1044,208915598770268),(1045,170428664815654),(1046,1396172513494868009),(1047,563003283091013663),(1048,1040449725517054102),(1049,8412395414831426732062),(1050,19647332235247982129479712),(1051,19647332235247982129446932),(1052,623995533130296754882104098980),(1053,11879637126),(1054,37783433354935644885319712),(1055,8892344050210917433480),(1056,563012080325107765),(1057,1108012517094113391),(1058,117658348167263),(1059,1085494518890553540),(1060,227055459901462),(1061,134154512211989),(1062,8117414157133750182035),(1063,1098998719695790228),(1064,8892267485169968095374),(1065,16980263069),(1066,66499000599473590939918484),(1067,138555176222760),(1068,563003283292340255),(1069,135254830145686),(1070,134154848600212),(1071,1720442133703827487),(1072,1121523316177813670),(1073,134155787862164),(1074,1108009218089869510),(1075,1013431426018943123),(1076,76473745668184818255823016),(1077,1013431975908999325),(1078,210015110225951),(1079,12617996332615759978518),(1080,14765432979),(1081,1153060607928934560),(1082,13960249479),(1083,1108012517093875847),(1084,13960249477),(1085,14094467253),(1086,14430011573),(1087,1067447680156934276),(1088,1013430327111630998),(1089,131956697145385),(1090,127007552766087),(1091,136904097587350),(1092,1080943079768596521),(1093,66497856797758229383905413),(1094,132506252263560),(1095,1720442132025958439),(1096,1153045214429700129),(1097,1098993767732551813),(1098,1085494518889906311),(1099,1720443782971269151),(1100,92919471194260),(1101,1134993975838171159),(1102,1720443782971244575),(1103,17181909207),(1104,131956831363173),(1105,810733703222796349),(1106,2398355985747843219478),(1107,3210026235790146920468),(1108,210022760923198),(1109,1108003719927611539),(1110,941366133653930000),(1111,7932901679850289528979),(1112,1117018059967438889),(1113,136354743590953),(1114,9150657026134043983974),(1115,936862535100989575),(1116,1098999269451800733),(1117,9335092931775056191540),(1118,16980304029),(1119,9150589481488032718968),(1120,981897982156210240),(1121,130857387729111),(1122,122060220391559),(1123,1108003719927292039),(1124,968387732626989206),(1125,9150553421901131186296),(1126,15503966423),(1127,1035945575193837702),(1128,210013029670971),(1129,589385676195812714953657517110199597547526),(1130,135805055565988),(1131,4612122918174616723516),(1132,66499000473372251483439244),(1133,1004424226965717044),(1134,7637744768021773295752),(1135,277332120402588641210264829996),(1136,981902380337037398),(1137,238048629923862),(1138,4501428928088392564768),(1139,74961333834901890245099640),(1140,170982246301761),(1141,127008023117960),(1142,1117025213370474616),(1143,1720443784515035223),(1144,9002956932617996050484),(1145,8228216242957416915008),(1146,132506654990502),(1147,210562315501599),(1148,16710631476),(1149,14429888645),(1150,127008492937366),(1151,1108003719927685279),(1152,9076838540037124849798),(1153,8855446084305950998664),(1154,13960265861),(1155,1153054011261837488),(1156,136349240860792),(1157,936857587298787463),(1158,1139543212245663908),(1159,131957436063918),(1160,14020088513050138124341),(1161,108313439436965),(1162,1080962873528057897),(1163,140752589545631),(1165,756692158707171368),(1168,87970997764231),(1170,7932856639454627004456),(1171,131956697530489),(1172,7342560826347343609896),(1173,950348591616041092),(1174,1099004218327990381),(1175,1121526065091354820),(1176,135254360244374),(1178,815243901531111464),(1179,1121527164602982497),(1180,134155184300228),(1181,1026919682362253364),(1182,1153054011597529264),(1183,1153054010859307168),(1184,136903963328660),(1185,134155184259205),(1186,170428664791062),(1187,1080962877890699316),(1188,136903963328645),(1189,1720443783642538049),(1190,1080990365681393766),(1192,136904097587335),(1193,1108018014988288207),(1194,131956832239737),(1195,28412155116929533650141204),(1197,14765236357),(1199,3468280653922062196768),(1200,1441205211435016221),(1201,423374103127572512),(1202,130857387474983),(1203,1099004218327507077),(1206,9150449850655177883796),(1207,9003042556540481618053),(1208,292766964685078548),(1209,140754200355045),(1210,1139548160517439645),(1211,127008023093384),(1213,17181909223),(1214,16979828869),(1215,1139547610023608468),(1216,140754200477925),(1218,140754200461543),(1219,139104932913377),(1220,9076870067985174896847),(1221,237502900961340),(1222,1441187618040913952),(1223,1724926490199891999),(1224,13960265863),(1225,16711868551),(1226,123709689569413),(1227,67103463518288104782012566),(1228,720658413684662405),(1229,1121530463808921815),(1230,126459139391609),(1231,4949494796088970878297956299374724),(1232,1035951070872805472),(1233,131952670613607),(1234,9003001988959463194772),(1235,9003001988959463268500),(1237,169328817643540),(1238,15504023721),(1239,1035953270701367348),(1240,126459139350649),(1241,1153060608063275196),(1244,1080990366486700084),(1246,76473745677185420239470760),(1248,1139532215585407016),(1249,16979828883),(1250,125909249785989),(1251,15504023716),(1252,132505782591621),(1253,1139547059999326328),(1254,1139548711078707320),(1255,130857387212935),(1256,756683909819277361),(1258,139104395993248),(1259,1387164214594281513),(1261,134155184332996),(1262,16980336836),(1263,131951395651696),(1265,139104932995303),(1266,132505044304008),(1270,139099093852317),(1271,14765555869),(1272,1139542654636507164),(1273,15369633961),(1274,1139537164931612841),(1275,1035953271506673728),(1276,65894242622850079749456006),(1277,227054990139423)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2693693,get4 s2693693 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2693693 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11ac48cc51b0f2d 0x24763f885650daa 0x19c181844d0559 0x10f417f871480cf) (w 0x11341f78066889b 0xba43ce4067887a 0x1ed4223834b02de 0x19c302809707b6)) (q (w 0x159401d80e3007a 0x10f413685150ad2 0x1b4409b81610a06 0x19e3f8855b123a) (w 0x19c443b831f1201 0x9b428a85650e2a 0x4dc0b08503087a 0x1fc42ad891d0da2))) (q (q (w 0x267c49740e380ce 0x140c13680e305f2 0x38e48e86d1087a 0x38c059896701d9) (w 0x10f409b816100ce 0x1fc42ad891d0da2 0x14c07640678a06 0x11c435540e38166)) (q (w 0x1b3c2cf826d0daa 0x1e5a09bc50500ce 0x1b44174c51b08ce 0x19e03386cf026e) (w 0x14ca09bc2e90d9d 0xba6292875b0ee6 0x1b2c1edc517072d 0x11361f3845e87df)))) (q (q (q (w 0x1822299c167103d 0x14144ed459f842e 0x36c06a86048c13 0x1d6e1a2832a8ce3) (w 0x4da3b9c9150da1 0x1b64368877310d2 0x1b5209bc6ab0f9a 0x1b6428d85071176)) (q (w 0x4de13681370f9a 0x117a283c8490b8d 0x9c43d083ed06f2 0xde616887d284e3) (w 0x1bfa1f6c26b0dad 0xa7e14b829f096a 0x117a37fc7711295 0x17f214cc50f0532))) (q (q (w 0x1e7618087738926 0x233418788db0641 0x1343f583ae8f9b 0xc8419388db00aa) (w 0x65405c833a809b 0x98c33f837708be 0x176c03e804d0622 0x11b435589f305f6)) (q (w 0x1f43e686d11372 0x174475404d85f6 0x236c3dd867080ab 0x24ec46687a700aa) (w 0x1361c5804d135e 0xd141ee836b08bd 0x1541dc86cc80ab 0x1c5233fc04d0d96))))) (q (q (q (q (w 0x1f3617d850f087a 0x15436647d38e06 0xafc3c8842a80ab 0x252c09b4791880a) (w 0x197a2f3c5e70ee2 0x145c17380d90f22 0x179c2154791826e 0x1e463c886cb0802)) (q (w 0x1fae28b80d905cd 0x1e440a483e50c85 0x15446d83d506ce 0x19fc1f686c50dae) (w 0xfb42f386c48f23 0x1efc33f86d700aa 0x1b141ea83670296 0x22b433f805507da))) (q (q (w 0xfbc1a2879108be 0xd5c33f86d711b6 0x1561a2879108be 0xf6a1f7c4950bf9) (w 0x1342cc45e786ae 0x17f629881370dae 0xc3c21e820508b9 0x117625c84bb0a32)) (q (w 0x24aa25cc04b0645 0x2ac30244bb80a6 0x153e2a785528cff 0x20c20f5c1eb00dd) (w 0x2e444943198632 0x1efe02986708f23 0x1814055831f0d49 0x145c3c883b3006e)))) (q (q (q (w 0xe2c02686d70a0a 0xbf435240378f7e 0xc7e33880b90dae 0x19c60b2822d0119) (w 0x1b6218fc04d063d 0x2dc3fa45fd8bfa 0x190c3de87dc8f23 0x1efc377839e8f7f)) (q (w 0x66436684890f7a 0x141428b888700ce 0xc7c02686d7026e 0xbc201bc38b006e) (w 0xf6c4a888870126 0xc7e0fb85a8809b 0x6f61cd81bd07a5 0xe6a3dfc3e511b1))) (q (q (w 0x1340b847dd8a0a 0x1132026c38b1292 0xaec068444d87ba 0x1fc606d892081a3) (w 0x78613981e103f9 0x20120fec1830e9d 0x2c41294273872a 0xe5600a85f48163)) (q (w 0x1fb22fac17b0d41 0xc0422247f58812 0xbb411b43018a1e 0x17cc2d281c705d6) (w 0x130c1a081dd0962 0x11ec1aa83c103ea 0x154416a85b11222 0x1dc42e486150aa6)))))) (q (q (q (q (q (w 0x14c42d687e70b16 0xcd20e3c28b0a4a 0x1e120fac0ab0172 0x1ad211bc3dd07ce) (w 0x85c3d242eb8772 0x143c17d83ee85db 0xfbc43c819687df 0x3c21f7c9c705f6)) (q (w 0xbbc19344b182b2 0xddc19544c385e2 0x25ca2f9c2f70b4b 0x5e448647a58aca) (w 0x5e60bd86a102fe 0xa3416a81dd0a69 0x1d640fc87a882f7 0xf741f3863e82ff))) (q (q (w 0x7e609f87b883bb 0xaec14785a305a9 0x5f60be81b88b47 0x1faa0dcc9a31299) (w 0x142441246a1882e 0x3f616380fc8a13 0xd0a163c3910bfd 0xe4c45543438ab6)) (q (w 0x17fe28288628727 0x202344c8410d11 0x141401040818ac2 0x12662b084988043) (w 0x179a155c5030555 0x11e446f45e786b2 0x1ea64d689f488f3 0x102a324c43d0c91)))) (q (q (q (w 0x143c087433d867a 0x19b4232866a821f 0x1cfc23287348817 0x1b0c23a874e8f73) (w 0xab40f281248fd7 0x7b415640238046 0x5a449f41e582de 0x1dca402c56b055b)) (q (w 0x1284219477385f2 0xf143e2481f8846 0x1b0a412c169100a 0x1c8a418c73508e6) (w 0xdc41b247fb8ff6 0x2106004839486cb 0x180a283c5070ea5 0x1e8a431c0d501b6))) (q (q (w 0x15b23d1c519087a 0x21a60bb843306e2 0x120c3b888a909a5 0x149416b883d0b8e) (w 0x40605781009127 0x1d4e15f87990ea5 0x1b0a3ccc2bf0fe9 0x5344cb47f580da)) (q (w 0x1a0e20786829153 0x116622c84a703a9 0x1d1a455c3e70e85 0x22aa456c1590d06) (w 0x10e421b840f082a 0x7f2455c159115a 0x13c423387350136 0x25ec39f82230f2a))))) (q (q (q (q (w 0x3cc3b685c10c46 0x1bb442b84230e36 0x22ac33b82c504d6 0x26e44f82650db2) (w 0x119c39f87470041 0x13e41c684470e6a 0xfac1cf81e50046 0x9940638161016e)) (q (w 0x1e042b285690a0a 0x215c0db84230136 0x7961f5895a8137 0x7f607d83e107a5) (w 0x342111c38d0945 0x15c44c243e18b9a 0x120602984808947 0x17b41c680270c59))) (q (q (w 0xc9c1b683130e86 0x271c0ca84810656 0x1cfc287877305f6 0x1fac41886c308da) (w 0x271c17d83248903 0x17b2192c50f087a 0x1d422b4c0db01aa 0x120613082650902)) (q (w 0x17b61c683dd0f0d 0x19de1f380bb0f85 0x21a3a3c2b309c1 0xdc3654087858a) (w 0x7bc1a884a48f03 0x5fe200817e86a3 0x1e0636b83b90f01 0x95a3e1c57112f5)))) (q (q (q (w 0x1640df47eb90de 0xf8431141bf8622 0x154136810e87c3 0x1faa02ac2fb0656) (w 0xca40768307018a 0x344315838302ba 0x17042ec86430f7a 0x188c30e824b0b9a)) (q (w 0x1494200894b0576 0x19c36684710daa 0x1b2c28d83ed0d8a 0x4dc02a86cf006e) (w 0xf861f0894a80ab 0x4dc3cb80550a3e 0x1b3428d83ed0d8a 0x15601b86cb00ce))) (q (q (w 0x2662033c6cd0f02 0xdfc21941378166 0xb962b082e487db 0x21fa28fc4eb0c19) (w 0x228c28341ef83de 0x166406684090db2 0x58432f80370d96 0x1b5c033813b02b2)) (q (w 0xfb2283c6c500aa 0x171c3b8875907f6 0x19c2fd82d707aa 0x3b21f6c8a30576) (w 0x117c09780610cfe 0x19c22680f10866 0x15c428807b00ea 0x197c31583850faa))))))) (q (q (q (q (q (q (w 0x19c1f6813f028e 0x157c13840618c86 0x19c02a86d70b32 0x170426f868484e3) (w 0x1ecc34586230756 0xc1c1fd8767018a 0x42443588071132 0xdc36587bd06fe)) (q (w 0x1b64030810b00ce 0xde362850704e2 0x65418b860f0c09 0x19c236893b0da2) (w 0x18602a86d70d56 0x1b4c0304037806e 0xdc16887ef0ad6 0xc8201bc0670846))) (q (q (w 0x1f4c033837505ee 0x15436b85fd0a62 0xdc4dc4061806e 0x184084c0550dae) (w 0xa641c7860480c3 0xc2c18981910446 0x15436b89470e06 0x424030803700ce)) (q (w 0x15614a89aa806f 0x5dc1b08625099d 0x14bc007406186e2 0x15c1374067858e) (w 0x1604419410981da 0x2dc093895b1012 0x9c61dc87328323 0xa6609380d71065)))) (q (q (q (w 0xb1e20784150b6d 0x21521f6c0450321 0xa64404444d87ca 0x1c3a02fc0b700be) (w 0x182c4578771101e 0x1c7415985b10ede 0xa741ea88670e6a 0x47408f827d052e)) (q (w 0x1a5403d8079015e 0x1e607b805f029e 0xd1422fc3590b6d 0x47c0f083c50112) (w 0x4cc0578695023a 0x3dc02f814f00f2 0xfd42db40798532 0x4c403d8135078a))) (q (q (w 0x47a0f0c14f01ee 0x53c14c81e1015e 0x1e603c80f700be 0x53e287879d1181) (w 0xda0f0c0db0631 0x2fc3bd431984ca 0x141e292880a89bf 0x18b43af80270ba5)) (q (w 0x8243fe452f85f6 0x82616e84d109b2 0x1b9c16484950989 0xb8414f42c985ba) (w 0x7f620781fc853f 0x3dc42d84f3115d 0x1aa2207c0dd015e 0x137c4ad84e311fe))))) (q (q (q (q (w 0xe2c462840f072a 0x1c0444c81b8881f 0x1cec13389a2898b 0x136606c870109a3) (w 0x2dc3b580c50989 0x188c32985c102be 0xb1420287610eea 0xee438b84d90ce6)) (q (w 0x99c49344c58e9e 0x9ac262874c89b3 0x277c2eb8394898b 0x255226fc0db01aa) (w 0x158626f87010bb6 0x1fe22c0c2fb12a9 0x16044ee832306b2 0x277c0258311075e))) (q (q (w 0x1e7c26f87010ac2 0x131403687170a16 0x6e2262c26b0e9a 0x25522b0c30f04ce) (w 0xc741ce89df0626 0x3c61ee822301e2 0x277a18ec30b09a1 0xf9c17b839d10ea)) (q (w 0x3c418e87f906ea 0x1d3c0b486b10ce6 0x1c942b0871700da 0xc7622784de81e3) (w 0x1d3a268c22309b1 0x1c5c33983e90d62 0x5de1ef891702ee 0x97c39883250371)))) (q (q (q (w 0x99c30a86bf0b16 0xfac32982950a6e 0x5a412180a907aa 0xc741da425f8e9e) (w 0x19cc35887170822 0x158c3a7852504be 0x5de0b4823502ee 0xc8c1ce804b13bd)) (q (w 0x1fe41ba83e705ee 0x1c9407884d102ee 0x3c6135874d098a 0x3c40bbc25d006d) (w 0x4d41b1813081e3 0x97618789048263 0xb2a12fc3090cb5 0xf1421c431d8616))) (q (q (w 0x72425243df886e 0x89c14b8484898b 0xcd20a8c1510442 0x1b43884221803a) (w 0x1216036870c852f 0x1ed2268c06d0e1d 0x65c21e85031072 0x15d43c4891089b3)) (q (w 0xc141a6892e8ac3 0xc1621e89c50dee 0x1ca2181c3030011 0x40400a434d8136) (w 0xbf400a457592b6 0xf4406d80e5064e 0x240a00ac701061e 0x13e41d683b301ca)))))) (q (q (q (q (q (w 0x160628a85f9061e 0x1b8a2ccc2f70f09 0x13e43d345d788e2 0x17ee2b287948bb3) (w 0x20ec0d984c509a5 0x12cc18a841e898b 0xca4265890e8bfb 0x21840e78205006a)) (q (w 0x8fc05841cf887a 0x44e11a81128163 0x81627c887705e5 0x3b409b804505e5) (w 0x8fe2828938808b 0xb540f8c1f10355 0x67c3b884588c0b 0x14942d8880d0c16))) (q (q (w 0xa2c46b445987aa 0x3140cf83b68c1b 0x1b821dbc7f31056 0xc942eb461d930e) (w 0xf741f388c10616 0x189612186e90d5a 0x18940ce89c70bad 0x1ba435688f90486)) (q (w 0x1b8430e897b0aca 0x676135826d0576 0x1b8430ec28b0631 0x25cc38e462584d6) (w 0x8642b8862504d2 0x14c413686b5097e 0x16f2312c26b0dc2 0x8cc24745bd846a)))) (q (q (q (w 0x1e342f881c50422 0xf041a083550b86 0x71629a87b30aa2 0x16f430a86230b62) (w 0x11441328037046a 0x1ad4390819d000a 0x9ac370852504da 0x9ac370861d0c4a)) (q (w 0x5c10280ec8423 0x2dc1fb884d10a6 0x193411d80c50cd2 0xa1c3f9882b0dfa) (w 0x99401b828904fe 0x1c840028515047a 0x22f4326401784fa 0x1282102c0370512))) (q (q (w 0xdc14480170dfa 0xf401d401784ca 0x9403582f3008a 0xb6409d812503da) (w 0xd2c00b854d0b8e 0xe7427b84f912ea 0x2dc1fb810110a6 0x99401b82890c9a)) (q (w 0x9f428086b50a2a 0x1c341328204802f 0x278c3928219002e 0xc6200bc6b50dc2) (w 0x24ba022c0c50fe6 0x1bec181859d0936 0xedc022831505ce 0x1b8428a8265006e))))) (q (q (q (q (w 0x67c4218554808b 0x196441583a900d7 0x10f428a8265006e 0xfec035882a83db) (w 0x1c341328045006e 0x153428a843d03da 0x86416a85c70ee2 0x1b8400b89e30e4a)) (q (w 0x275c18c40458d6a 0x17243f380450e3a 0x1c9410c801705aa 0xd3435a86e113c6) (w 0x9ac230826d0422 0x11ec0e24017833a 0x16f430a86230b62 0xa2c11a80050a4a))) (q (q (w 0x1e341e1857c808b 0x112035c35508f2 0x261c1a681c588a2 0x1afa0f6c19d002e) (w 0x5c28a81ed0bf6 0xcb20f6c31904da 0x75441584ab0346 0x11dc2a687e70f66)) (q (w 0x172430a86230122 0x16f432c85610b8e 0x149400282190d3a 0x246145810d046a) (w 0x111c06381610045 0x1adc281843d12e6 0x14dc3a4848307aa 0xdc14585251222)))) (q (q (q (w 0x1682011c34d04ca 0x1fcc4158245095a 0x182c2e0858b0ee2 0x27c04880230c2a) (w 0xdc11a828b021a 0x14228852504ca 0x5c4c3834d03da 0x8e136826b033a)) (q (w 0x9b401184710d59 0x17ec374409184d6 0x5c01185150122 0x129c353409184d6) (w 0x724324820b033e 0x10f43d2830509b2 0x67428a80910dc6 0x9b401182430a62))) (q (q (w 0x23e4292826b002e 0x261c37640918046 0x9ac00b80230122 0x2ac0f082ee802f) (w 0xe2c0b8823f1292 0x1ab42eb86e88047 0x14544de409184da 0x244132843d04da)) (q (w 0x15c43ca40918dda 0x24428a84230a62 0x108c3e14091802e 0x43605b8806818f) (w 0x8d40c3879b0c8a 0x278c47c86e30dda 0x53e199832f029e 0x25dc27c80e50765)))))))) (q (q (q (q (q (q (q (w 0x67628a85f9061e 0x9b4356814f0121 0xf94010414f802e 0x924401809f0c8a) (w 0x186c371858b0ec6 0x230447783ef0c46 0x5cc4a984a70996 0x1b7c0a786ad002e)) (q (w 0xdc11a89e30dda 0x14543ca826d04ca 0x264426241a38122 0x12cc1b6830b11ea) (w 0x25041f288c103ab 0x61c3cd8645016e 0x68c27c843d0dc6 0x278c376814f0d5a))) (q (q (w 0x99401b8235002e 0x25920d1c26d0122 0x1984475882f0996 0x26141d988f301ca) (w 0xc3c27384f9075a 0x53c00b85150bf2 0xdc11a89e30dda 0x9b404881a304ca)) (q (w 0x8e1e280228123 0x242072c0d91191 0xe34427409184d6 0xb4421184a2829f) (w 0x55404241a38a62 0x164266808c810b 0x5c2818937130a 0x1e603c839483db)))) (q (q (q (w 0x2340ff81e303bd 0x140c21e805904ca 0x23604882d104da 0xbf414c82bd05dd) (w 0x77e0aa87d100b2 0x77a0f1c2bb0089 0x77e04882d108c2 0x2140ef81ed0119)) (q (w 0x131c0b7408d82aa 0x140c4c2826507ae 0x5c1368937087a 0x17c203864e82df) (w 0x5c298808d02de 0x131c2b8408d8122 0x108c28a84470f2a 0x10f4281809105a2))) (q (q (w 0x16b20b7c017126e 0x8d414582450dfe 0x5c0488193006e 0x9940cb41938302) (w 0x14c4136816f0326 0x64e43b888482df 0x77e0b782ff10f1 0xff41d485c30a39)) (q (w 0x14e4215848707fe 0x7b61458235000a 0x77c35b83e10c65 0x24400b826d011a) (w 0x9b41f086b6811b 0x1e20efc0170122 0x13e1f68191009e 0x13c1fa836f0b6d))))) (q (q (q (q (w 0x12fc0aa80b70f7e 0x1222027c64f00be 0x8542e585eb03da 0x13c14783d905b6) (w 0x18cc3968367002e 0x1adc048821903be 0x524027405f84da 0x18cc00b809100be)) (q (w 0xc62027c08d03be 0x1adc02782bb008a 0x14c4048826d08a2 0x111c015816e809f) (w 0x10f428184c9125e 0x140c2518017126e 0x5c211808d009e 0xae298809105a2))) (q (q (w 0x13e28181a30121 0x11432e405f802e 0xaec13280370a86 0x9b4228805f097e) (w 0x17e2988091002e 0x51406685790631 0xac02f866b0572 0x1c3a015c091002e)) (q (w 0x13e0158017009e 0x14c422884bf03c5 0x1acc1328037009e 0xae048826d0056) (w 0x9b435985310389 0x242027c091097e 0x13c18c405f8576 0x11c438b404f80be)))) (q (q (q (w 0x9b4359804f00f3 0x2ec01b404f8056 0x162c1ec853a811b 0x27c05b82470c82) (w 0x31c00b41558516 0x31e298809105a2 0x1734302416f897e 0x18f402286230d76)) (q (w 0xa2c29880051296 0x24400b826d08a2 0x17c0b7804f0056 0x14c40f1402b8632) (w 0x5be2ec85f8809f 0x22bc08f84fb08b1 0x224198812d014e 0xdf403286fb010a))) (q (q (w 0x1a8406c8785026e 0x197431486410bfa 0x114431e8045033e 0x14c416884610a2a) (w 0x138411a84bf0056 0xb5c0a581450276 0xa2c00b82d5041e 0x31c02f8265006e)) (q (w 0x1aa032c26d0122 0x15443f1833f03ee 0x1dc43f387850eb2 0x171c2e485fd0d42) (w 0x1940cf86bb0cba 0x14940dd863d008a 0x99401b82350516 0x14c4136800508a2)))))) (q (q (q (q (q (w 0x12fc0158091002e 0xc02032c0c700be 0x24dc4b986a1098e 0x1adc32e85fd087a) (w 0x150c31e8045033e 0x9b42288265006e 0xac04880170a62 0x194063805f097e)) (q (w 0x1164de87428057 0x11428487730ae1 0x24dc4b981cf06be 0x9b428a8503087a) (w 0x24416880170846 0x165c2db40458056 0x5cc20f84f90616 0x1fb44b184a7033e))) (q (q (w 0x27b432781490512 0x1184200811b0cd6 0xdc00b82bb05a2 0x1cd44f187310432) (w 0x11435b80910056 0xeb2032c26d04ca 0x160427c833908be 0x1c3c2fc830f033a)) (q (w 0x11439a89e300ca 0x108c136851504ca 0xb9a022c02b002e 0x171c42480c50046) (w 0x1a8433584051036 0x5c16884610a2a 0x278c3988219008a 0x1adc048802b0e6a)))) (q (q (q (w 0x67c4e7402384da 0x1fb44b1833b094e 0xe7c0a482890156 0xf8c01b82fd0c9e) (w 0x19ac1c689dd13da 0x1c3c200811b04ca 0x278c39882190046 0x118439a86b70a02)) (q (w 0xaec015826d05a2 0x8e02280170122 0x9b4132838d0a5d 0x8e011843d008a) (w 0x1aca022c3f70c95 0x11c4011406580f2 0x3c1ad817280d7 0x15d427c82f70042))) (q (q (w 0x214c4f780b7029e 0x86282801707ee 0x1dc42bf82c10569 0x62405085c70062) (w 0xb5c3bc88a50316 0x52414482a912ae 0x1aec010864100f3 0x9b400b800500d6)) (q (w 0xdc11a80910576 0x18a010c02304ca 0x222413e84f702ba 0x6ec1fb8853016e) (w 0xaa44f886530236 0x100401086bf030e 0x1414220826d002e 0x8d404882bb0b1a))))) (q (q (q (q (w 0x8c28a8265006e 0x5bc00a84de8043 0x9b42c6802100ca 0x5628a85050046) (w 0x53c40381d50e85 0x17c1548657016e 0x14142208091002e 0x120401b8187046a)) (q (w 0x9b400a86c30046 0x25ec00a85710056 0x24416880170846 0x5e4ca8904802b) (w 0xdd41b5873913f1 0x8e00484f48043 0xae05886a31225 0x17e35681db0d85))) (q (q (w 0x18e009800f1081 0x18a011c00f0045 0xbba032c3e307e6 0xe6c4a183d3012a) (w 0x149447487f280d7 0x2261ba8062810b 0x91a048c2b90af1 0x8d406585b1022e)) (q (w 0x165c3644095851e 0x98401b40c782ea 0x47e1ee8608822f 0x402096c55b04a9) (w 0xaec2bc413787d6 0xcac1c780208297 0x8617d822302ea 0xbec2ed86630df1)))) (q (q (q (w 0x5be4ce83b90d66 0x99446780030ba1 0xbec00a82cf0976 0x1d1c09c4173832a) (w 0x17241e283c90d6a 0x19743f3800f046e 0xd141ab803d0072 0xcac19388a7048e)) (q (w 0xa2c11a810f0c82 0x1f2c05d80b70096 0xbec0b9809f0df2 0x16a09cc3a50cf6) (w 0x122c246842b0a4e 0x5241ec82850a6e 0x190435d86af02aa 0x18542d985eb016e))) (q (q (w 0x27c14582470b16 0x1ad408f873880b7 0x12c195836700b6 0x16b42a681a70df2) (w 0x1ae404f828b048e 0x233a02dc235002a 0x146c3bf411f85fa 0x6f41cf415585a2)) (q (w 0x5ce29683e30a16 0x1a0c2f286f10f09 0x56e168865d02b6 0x97a0c8c5930635) (w 0xccc126419d8a2e 0xc4425c41a387c6 0x1f241cd86f9068a 0x26720dec2f70716))))))) (q (q (q (q (q (q (w 0x88c3c241c580fa 0x1b04493837506d6 0x20940308420839f 0x186c3b18169100a) (w 0x14940ad812710da 0x1b042b586b30fea 0x1664423406182aa 0x5d43c7899d081a)) (q (w 0x1842b5838b046e 0x1e820adc1550d82 0x15ac030815b02d2 0x56e1dc86b280c3) (w 0x1ad20eac1550d82 0x554360806102b6 0xebc482892483b7 0xdb40ed830904f2))) (q (q (w 0xf44131899c83b7 0x2414194804b0bc2 0xd741b681550d82 0x18435a815b03b6) (w 0x1daa0edc1550d82 0xc2407241df858a 0x78e32e815b01cb 0x36c06a87bb0bc1)) (q (w 0xf540f6c1c50e02 0x17820ffc1550d82 0x81638083d101b6 0x7b60aa81ed0d81) (w 0xbec1d8892d1051 0x186c4ce87630a1e 0x1b0c37788cd0ec2 0x1b040ff81ed1382)))) (q (q (q (w 0x1ad409381db02aa 0x554360815b00c2 0x17820f6c0610d6a 0x13ac02580fb013a) (w 0x2694076878509d2 0x27bc05b891b05ee 0x1aa0ffc67b0f76 0x1e142968417118a)) (q (w 0x1acc1c5879f005a 0x1b0c3fa89c10a16 0x1c040e2420b8cf6 0x19741dc86b301b2) (w 0x1ad40aa86c103da 0x27c02a41c580c2 0x18542c5899d0bb6 0x36438083791006))) (q (q (w 0x197410583b90d66 0x55436081db03da 0x1e1202ac0610d6a 0x154320810d07ca) (w 0x249a02ac1db038a 0x1b043c2838d0c5a 0x2dc403805502aa 0x2e005892680c3)) (q (w 0x2dc02a81550d82 0x1adc3e681b8838b 0x1afc0aa86c105d2 0x7141ea853100aa) (w 0x78c05b8807080a 0x1860aa86c100c2 0x36438084690d71 0x55436080550d7e))))) (q (q (q (q (w 0x56e0aa86c102b6 0x1dd435b87cb0bb5 0x10140ea82c505d2 0x19041ec815b0cba) (w 0x18602a86bf00c2 0x2a0adc5db124d 0x1540aa86c1046e 0x2e03086b50df2)) (q (w 0x1ae41858325124d 0x14c402a86bf08d2 0x1e0a0e2c1550d82 0x2c0e2c1c505a2) (w 0x8dc01089268017 0x19ec005804b038a 0x1ad40aa86c100aa 0x21c40cb400b80c2))) (q (q (w 0x7c24f83e70bc2 0x10f419584450e2a 0x73c28782fb138e 0x7e36089270372) (w 0x160a010c0dd075d 0x10f401d40618612 0x6e4380830f0a32 0x2c3fa86b3124e)) (q (w 0x2e02a81550d82 0x24a201dc0bf0b35 0x13e4190832b138a 0x143c17d839b071e) (w 0x2fe0a7837280ab 0x43c3f283131339 0xe7437c80bb0096 0x116c2f040bb85ee)))) (q (q (q (w 0x3761c583490f26 0x249a087c4bf02b5 0x1e120adc4bf0a1e 0x178406e801d0aba) (w 0xeb442e845b01b6 0x43a00ec9310716 0x56c1e2801d0732 0x249a00ec38b075a)) (q (w 0x7625f801d00fa 0x12fc00e85190371 0x3763c38036803b 0x43e11b816f0d69) (w 0xc24131801d0d7d 0x764ce807d021e 0xc5c0ca89290595 0xee435a81b90c8e))) (q (q (w 0x267417d801d0d66 0x30401b401d8d82 0x14c402f828b0183 0x5435c410f8d5a) (w 0x56e35f856d0952 0xccc21180b70379 0x5be282838b0692 0xe741c784bb0eb5)) (q (w 0xbdc282867b0692 0x4e435b82f700b6 0x246435981550d5a 0x75a02dc16f0d86) (w 0xb5c16d81f30b0e 0xf640a484dd0b92 0x4e401786410d6e 0x1f2c08786f9016e)))))) (q (q (q (q (q (w 0x1ab436186bb0d5e 0x1972017c09f02aa 0x6643c284170a86 0xe2c37c85dd01b6) (w 0x3943c241398f96 0x145c09c416f8d42 0x1ab402d802f0d66 0x1972017c6c302aa)) (q (w 0x554356814502de 0x5be20c87848273 0x26413941bd878a 0x25441ed85e10e5e) (w 0x141428b867b110e 0x178413e802a8133 0x150c0198815006e 0x179c1b08329057e))) (q (q (w 0x1e14397865d0332 0x1afc04c83c5037a 0xbf435b843f08c6 0x1a940b883d50bb6) (w 0x145c09c85050716 0x5435c86c30cf6 0xbc02d81550d5a 0x1afc1b689908057)) (q (w 0x1e1418686b708c6 0x53c08085e105f6 0x1ae402d895b073a 0x19041ea802f002a) (w 0x1834361850507b2 0x1ab4361802b0d66 0xbe28d879702aa 0xda02dc0db0e01)))) (q (q (q (w 0x2f401b409984a6 0x4061288036817b 0xda09cc50d006d 0xa6c01b41bd8a26) (w 0x756121826e838b 0xaba0cbc243032d 0x21ec01b41d78486 0x78e43e803683b7)) (q (w 0xda0f6c2a5006d 0x1df401b40ad815a 0x82e49a803683e7 0xda077c0ef006d) (w 0x2d401b421191f6 0x30e0618036816b 0x9da10ac2430939 0x90c2e9423b8486))) (q (q (w 0x93615380368493 0xda128c24312d9 0x17b401b425390e2 0x97e240803684ab) (w 0xda084c2430211 0x19dc01b40b18162 0xde45c80368487 0x222048c0cd0121)) (q (w 0xf24082408986d6 0xf643b28802820b 0x20f4221869684c3 0xa2c29282bb046a) (w 0x99623286e504c7 0x193c06280af0e11 0x1cb437180cb0296 0x15ac09d87b904ca))))) (q (q (q (q (w 0x94c3c7843302e6 0x1cbc19d83dd081a 0xca44d882f70622 0xe2c31788eb0c8e) (w 0x1bcc4ce40af86fe 0x1f1c432808884a7 0x9be282899a84cb 0x9ce19e84bf00c5)) (q (w 0x15ac09d814b0dc9 0x10341bf878f0866 0x31439f89550cfa 0x219417380c302e6) (w 0x1cf403e838b00ce 0x19f42068699009a 0xc4406d83ae8187 0x138c276839f00d6))) (q (q (w 0x19f420686990186 0x19e4194406b8716 0x138c1cf80930c02 0x1bd416683090f8e) (w 0xe2c1da836b0822 0xdd403e82528187 0x1ac139414b85ee 0x52c39e406b8186)) (q (w 0xe2c03582f70fba 0xc8c01983948187 0x1c0418782650126 0x1eac27180c3108e) (w 0x1ac1ba82f70d8e 0x242c498406b8716 0x186417840938622 0xcc2061c7bb0156)))) (q (q (q (w 0x24c3dd80ab0c32 0xbdc36387ab09c6 0x24e035838b06ea 0xc441da8881001d) (w 0x24c407083268297 0xe2c03380c305de 0x186405587bb0126 0x36c0a540c380d6)) (q (w 0x30c271839b05de 0xe2c3dd80ab0c32 0xbba061c09300d6 0xe7417e806b0c32) (w 0x30c1cf84e300ce 0xf4a033c0930716 0x4c20682e7012e 0x138c27282cd00ce))) (q (q (w 0xe2c04980c3073e 0x15ac114893c80cf 0x24e4aa873c80d7 0xf7400980d50769) (w 0x7d204bc06707ce 0xbec31683230cf2 0xe2c3a684630e66 0x19e411040c38bea)) (q (w 0xbec31680e18646 0xe64070414b8716 0x7d607886e881c3 0x17d40a589550185) (w 0x104437a814b0126 0x18c044872f033a 0xf9c1ee838b0bea 0x2ba049c09700ce))))))))) (q (q (q (q (q (q (q (q (w 0xe8417e86010066 0x19c39e869901c2 0x24c137837f012e 0x104422786f5076a) (w 0xcd2019c38b0612 0x113c1c580e10ef6 0xcc13c86190612 0xdfc04b80670822)) (q (w 0xbbc19040338126 0x3c0e8800905e2 0x25c049837f0066 0xce03383dd07ce) (w 0x1112033c23b0471 0x2292049c2f90926 0x65a04bc2350512 0x15ec167802703d2))) (q (q (w 0x9e27784f111aa 0xa2c14480450e35 0x1c6c2b3870c808b 0x5438885590aca) (w 0x1acc13586df0a42 0x30e2b386b2815f 0x11d4061804f0d65 0x30c38880150e32)) (q (w 0x9ac36f40c38d66 0x1f9c3b1809481c3 0x1c4423386b2812b 0x1c64136870f002a) (w 0x67613587188297 0x19c0e8c46b0e2d 0x19e00a87110d66 0x1de430383d51121)))) (q (q (q (w 0xa2c15d8525101a 0xc6411a80670e36 0x1acc00a8711034a 0x15940e840678dbe) (w 0x1c44359819d00ce 0x9b438c814b002a 0x9b438c40678e32 0x6760a082608297)) (q (w 0x2bc11d80c30e35 0x119c38b870f0a06 0x1c6400a871108d6 0x52c35980670e1a) (w 0x1c6407087190632 0x2be05b862c80cf 0x1b7a061c1a51025 0x12ec2da4045808a))) (q (q (w 0xfe2070c19509fe 0xf6426e414b868a 0xd5c01141d1852a 0x143c2228327068e) (w 0x12ec1c684f905f6 0x386070819509fe 0x1c3432581d10e35 0x1ce445b80628443)) (q (w 0x5d417d822307ce 0x189c0ca83950096 0x22da111c50f01c2 0xf140a5422986de) (w 0x1841d7832300ca 0x18602580db0622 0x70c041818f00dd 0x4cc0e9827b043a))))) (q (q (q (q (w 0x13ec13381d701d2 0x1c541e283c9078e 0xf401f8039070e 0xc9c19b83450296) (w 0x13fc0dc87a913e6 0x12c1e7862d03b6 0x6541ca822300c2 0x2bc0ba850f0c4e)) (q (w 0x1d4201fc2fb01c2 0x1bac3a6873d0d12 0x76c3d4826704da 0x88c030804b079e) (w 0x143c3138195072a 0xbec07080af02ea 0x21140ce406f807e 0x1c9c32a87510cea))) (q (q (w 0x100c2f4414b9302 0x1d4433a81d10282 0x1b920c7c7270caa 0x4640fa86ad08d6) (w 0x4cc0a5818f04d6 0xf24033809f01d2 0x1940318213078a 0x76c1ab803d0072)) (q (w 0x12c1e783d50c5a 0x6541ca822300c2 0xbec057850f0c4e 0xd141b3806f007e) (w 0x12c19380e102ea 0x143c3138195072a 0x12c19582fb01c2 0x189c17d8195072a)))) (q (q (q (w 0xbc201ec0e10a1e 0xfe19583210096 0xbd4193805d0491 0x65427f82f10e0e) (w 0x38431382fb03b6 0x69442c40618a1e 0x198437686e50dc2 0x3a40c881190d5a)) (q (w 0x9ac13680270a42 0xdfc31680af03b6 0xf8c1e483c5079e 0xfc1b68345001e) (w 0x13fc0ca850f0c4e 0xc9c18880e102ea 0x9e17d803d0096 0x27c0748191031d))) (q (q (w 0xf8c188802700ce 0xf3c19383c50792 0x76c030804b001e 0xd9c1ea862d015e) (w 0xdb41bf8175068a 0x143c0708627007e 0xf427f82fb032a 0x1860748190804f)) (q (w 0x1b8433481470121 0x1c340c1864d0c62 0x199c2e4875480cb 0x1d5c3258221008a) (w 0x99c03080650772 0x27c05781db0882 0xf141c1837f0c5a 0xd1400783e30792)))))) (q (q (q (q (q (w 0x143c313803f06da 0x3840ba84ff032a 0xf3c01e83270622 0x11601382fb0096) (w 0xee4359846d0e21 0xc9c18880451342 0xfc1bf804b079e 0x13fc0ca850f0c4e)) (q (w 0xbec0708027007a 0xfe402e8214804f 0xbc419d82f5064e 0xfc1a2837f004e) (w 0x2bc0ba8627007a 0x13fc0ca80e103b6 0x8a013c2fb0a1e 0x22d2011c38f071a))) (q (q (w 0x7b201ec19f034a 0x82201fc53f096e 0x11c114404585be 0x18645f840e808f) (w 0xaec16b82890f2d 0x1b040aa86ad0292 0x9c4ce406580da 0x10540a9886880df)) (q (w 0x1ab4292885f0cba 0x17040cf86808123 0x1bc311865d083e 0x24420a836106ba) (w 0x1fd428d816110d2 0xfac01986b300da 0x83c44940918016 0x1972057c1f9057e)))) (q (q (q (w 0x1fd409d80af02b2 0x197409f80ae81c3 0x17c0708433082a 0x1fd41b8800b0d5a) (w 0x190401986b300da 0x73c02a40e18122 0x15628d80e1124e 0x249c0e782fb10e9)) (q (w 0x1acc036851b003e 0x1fc0d9401f8066 0x10b43bb83650cba 0x1ab402f87fb006a) (w 0xc2c18e888d11ea 0x1fd4036800b004e 0xf5404880330d66 0x1bc259837100aa))) (q (q (w 0x17c2d84035803e 0x10840ea825480ab 0xdfc0b0843303fe 0xd411b80330a36) (w 0xdfc057406f8016 0xcc35987f5027e 0x12c432e407f8c82 0x1acc036805f00fe)) (q (w 0x2c356806f0066 0x1bc05d878480df 0x7c1bf8035046e 0x16a201ac2eb003f) (w 0x5ba037c57f0582 0x364128407f882e 0x1ab42a1865d0d7a 0x200c32080b70016))))) (q (q (q (q (w 0x1acc00f86b50a36 0x146400e4091806a 0x3540f985e0803b 0xd4359838b01b6) (w 0x2bc00e8198815f 0xd2428d814f0f0a 0xd4359838b011a 0x14c402a8091037a)) (q (w 0x1ad404881bd11e2 0xd4359838b003e 0x23344ce401d8016 0x15601380350d66) (w 0xd9c4ce825d0409 0x52402a83fb0856 0xf6400580270d5a 0xd4359801f0d6a))) (q (q (w 0x24600e86130bd6 0x1fc35682bf0cb9 0xfec086800b0eb2 0x1dc401a86b300aa) (w 0x244320801d0c16 0x1b0c07289c0803b 0x15601a86b3003a 0x14f410882051339)) (q (w 0x190401380550cba 0x1acc00f86b507ee 0x1ab400e86c3006a 0x14f405a40558016) (w 0x2c356801f0d6a 0x2e01a86b300aa 0x1b0c00588bd0c81 0x2e01a86b3003a)))) (q (q (q (w 0x197403f88c50df1 0x165c02a802d0016 0x1acc1c5801d0d86 0x5cc1d6400b806a) (w 0x23fc463807f00c6 0xe2c33d858d0b2e 0x7600586c10a2e 0xec105853d0c81)) (q (w 0x2c36081550d5a 0x118c31686b6803f 0xcc35f86b5003e 0xe2c00a86b90b1a) (w 0x197400586c10a2e 0x11c4e0401f803a 0x1adc4e8807d05f6 0x1ad4254846305a6))) (q (q (w 0x1ae42c680330d7e 0x19740aa86ad002a 0x1b0428b801f003a 0xcc35a401d8016) (w 0x2c360801d0056 0x1ae43448796803b 0x1b040aa86ad002a 0x15943c7401f8016)) (q (w 0x10da015c00b0d82 0xac11b837102b2 0x1b0400f86bf0aca 0x224218401f8016) (w 0x156c1f4812d0056 0x2c360801f0136 0xae40668096803f 0x24640b086410057))))))) (q (q (q (q (q (q (w 0x1acc0aa86ad0276 0x197400586c1003a 0xdec05f4035803e 0xb5c4e8810f00be) (w 0x173415f85050f32 0x7435988970c46 0x1b040aa86ad0d86 0x50c112403b8016)) (q (w 0x15940ad86bf0076 0xd421984350ab6 0x2c36081550d5a 0x1a7a01ac01f0cba) (w 0x17c09f8897057e 0xfa41f586c30c82 0x1ab400f865d006a 0x1acc00586c102aa))) (q (q (w 0x1734032401f803a 0x5435c87df0c46 0x742d7802f0d66 0x1ab415d801f0d6a) (w 0xd600586c102aa 0x1dc4051818900dd 0x12bc2e388010552 0x1adc27080c9019e)) (q (w 0x8ec1448097046a 0xd435f858d0632 0x1aec0a485af0576 0x1acc0aa86ad0d5e) (w 0xbc00a86b9003a 0x2c360801f0d6a 0x16342788852806b 0x15244f6865c8077)))) (q (q (q (w 0x5435c867b1232 0x190401d86bf0d5a 0x7c35a802f006a 0x1b040aa801d0d66) (w 0x3a421c401f8016 0xfa41a181a30112 0x1b0425f85050ab6 0xc62017c0270016)) (q (w 0x173432084e10512 0x106c3ef862313da 0x5435c867b0576 0xfec00e81550d5a) (w 0x1ad400586c1003e 0xd84267402f805e 0x124415589c106b2 0xbc35f8559003e))) (q (q (w 0x169a01ac00b0d82 0x6243b8847d0582 0x25c41b85c70032 0xa240a484e10552) (w 0x3a44bf4047846a 0x11c35a805593aa 0x190418c8235095e 0x163427882bb0076)) (q (w 0xbc35f80350d6e 0x55435686af0d76 0x5435c801d0d66 0x7c1fd800b0d82) (w 0x17141d387f2805f 0x1d64311861b0b82 0x7435982bb0a4a 0x1ae421d801f07f6))))) (q (q (q (q (w 0x1b040aa86ad002a 0x8d401786c30016 0x1adc00586c10632 0x170411e88d2806b) (w 0x1ecc30386230352 0xc6415d828b046a 0x5435c86af0a4a 0x2c36081550d5a)) (q (w 0x7c1fd801d0d66 0xd4220802f0d86 0x209c018876a8017 0x27540d18062803b) (w 0x21cc1f480270c42 0x7e285856302d2 0x2622017c2670015 0x5644ea403586b6))) (q (q (w 0x7bc296854a808f 0x20c1bd820103d6 0x4fc015405f8116 0x18e226863e8057) (w 0x15343b8888f104d 0x212c29b40658586 0x1f628d806680df 0x1a3c10f87e30389)) (q (w 0xc425381f70fb2 0x1f9c46887f70aaa 0x119421787711092 0x258c2e385c908e6) (w 0x1a34389827d05ae 0x1b7c15d855f0a36 0xa5a03fc70f003e 0x14b4470846512a6)))) (q (q (q (w 0x1fc4d9854709da 0x125c3c7813b07f6 0x142c1f4870f0f8a 0x1a6203fc0270abe) (w 0x161426140838c32 0x35406d87068117 0x2be013871c8123 0x2a05dc0270e65)) (q (w 0x1bc4d540498092 0x2a037c7e70ec6 0x135205fc26d08e2 0xf4404540cf892a) (w 0x7c4413408b874a 0x1e8c38f40d58b82 0x3863928469020e 0x12ec4a987e50b39))) (q (q (w 0x3a634884f90796 0x43e20c84170b39 0xe2c3cf81730e5d 0x4ac2df41198622) (w 0x4ae201876d019a 0x4b64e589cd0a8d 0x192a00cc0190205 0x13fc177410380da)) (q (w 0x2c23987068267 0x178c252806b04d6 0x72c1ca801f0266 0xbbc23082f705de) (w 0xbbc2c2808280d7 0x1184135841c8107 0x20c035860305de 0x20e23385e280d7)))))) (q (q (q (q (q (w 0x3f2044c37f0111 0x6f405840fd8482 0x37e20c80de8163 0x202087c413021d) (w 0x6f401b408182f2 0xfe2a0803e806f 0xa7a021c1850085 0x9b4005413385c6)) (q (w 0x52e115800a8287 0x2a02bc0570015 0x144005405d80ba 0x56e0d6800a80a3) (w 0x2a0b7c1af0015 0x6dc0da400b822e 0x5ce0db81b2822f 0x65a0bac1b70335))) (q (q (w 0x6dc0ea4179836e 0x112c0f481788307 0xc9a0c2c5030af6 0x9c371418f80ba) (w 0x1864017817c8323 0x5f4178818e82fb 0x9c2f1417d80d6 0x20a0cac17d08e6)) (q (w 0xbd40358319030a 0x65438380150c02 0x13c43ca406b82fa 0x5f61bf88ea8107) (w 0x1b920c2c1bd0131 0x26aa0cac01504d6 0xc08f41978516 0x47e02e83288007)))) (q (q (q (w 0xc3c22e835b1209 0x1c7c461816f0116 0x11a408380e100ba 0x1aa070c4bf08ea) (w 0x11741ad8193120a 0xc3c28c88c3087a 0x66606281de82df 0x48a070c0e10e49)) (q (w 0x1b842bb864d053a 0x115c0ad84e70932 0x155423984a70a46 0x188c2a985250e52) (w 0x1bbc1e682c50b8e 0x1c742a685c107f6 0xbfc0128199075a 0xc9c26083910052))) (q (q (w 0x974029836d1392 0xc3c28c8691024e 0x3a437d402981c2 0x38401488630f4e) (w 0x1a4428c830f07a2 0x35c069806a8053 0x38625e817881af 0x9c38e8473005d)) (q (w 0x3a6370826b0e4e 0x2792091c2f90b49 0x56e348859d0e5e 0x2a0b7c3d102dd) (w 0x1e9c06c86690052 0x23ac1bb815b0722 0x1c7423981070f6e 0x238c30a4029804e))))) (q (q (q (q (w 0x110c0768911018a 0x65c411813b013e 0x2c0e382630516 0x1ca4292847308ca) (w 0x9c38e8029090a 0x50a014c0e90576 0x1c9c00a871f08ce 0x1bc2dc40298052)) (q (w 0xa601480ae81d3 0x1c9c00a84670e3d 0xa2057c0af08e6 0x2bc02e415b80ba) (w 0x3540c640298052 0x7416a823d034e 0x173415b82350b7a 0x151200ec58b0b82))) (q (q (w 0x2be26484b50542 0x1aa06ac0270f71 0x260048013001e 0x3e3d086870ed2) (w 0x4e34184150011 0x10dc21a83dd0111 0x4c1b0842082f3 0x179421b83df0e46)) (q (w 0x124028806a831b 0x2f444580988093 0x26611a852880a3 0x16f205ec1770dc5) (w 0xf8c00441998516 0x1c006806a8337 0x2e403540078022 0xe2c0468348801b)))) (q (q (q (w 0x1742f94011837a 0x22fc08c88e6833b 0x14f433a879f1286 0x142c003838b0caa) (w 0x1cf423180ba8233 0x2ac0f0806a8347 0xf5408c41a78716 0xa244004119917a)) (q (w 0x4660a18118835b 0x232c05b814d04a1 0xf542a1867512b6 0x1d441ec865505a2) (w 0x1bc30d41af8232 0x13428283fb0f62 0x1c292828b0716 0x6bc42b81af07aa))) (q (q (w 0x119c39e406f8232 0x19d446587010233 0x9c4ad87330376 0x19420d7c28b0caa) (w 0x2dc32741b3816e 0x6de20c8816836b 0x150c0db80b70c75 0x5c40d98467036a)) (q (w 0x1c00a804d047e 0x1bc1ea83d9035e 0xa240a480c2809b 0x1cf43a888bd0caa) (w 0xe2c1cf8943034e 0x1d4403783d50a16 0x119c398404d809a 0x2ac4c9806a80df)))))))) (q (q (q (q (q (q (w 0xf541c5894902e2 0x45a026c04d0187 0x9c39a417183f6 0x1340198028835f) (w 0x13401786ea809b 0x6de2028230836b 0x6e639e84670175 0xe2c1cf8943034e)) (q (w 0x6d43a883d50a16 0x136026877e834f 0x1cf43dd80910e01 0x143c399804d08ce) (w 0x19541c580b7073e 0xf5439381a707b2 0x3e2b5800e809b 0x13606180330099))) (q (q (w 0x2461fa83e50011 0x762061c6110011 0x1c17941a7800e 0x70e0038334836b) (w 0x1cba0e2c007044d 0x1c24c41cb800e 0x74600389ec839f 0x12ea0e9c007134d)) (q (w 0x1c17241d5800e 0x6fe00381be83af 0x5420ecc0070591 0x1c0994151800e) (w 0xfe003803e8267 0x2ba0edc0070fad 0x9c4594007800e 0x77e3bf874d015f)))) (q (q (q (w 0xfec202822f0ce9 0x7ae235877e83d3 0x22c20f6c74d0e7a 0x1dfc0b7c74d02de) (w 0x68c3a641ed83da 0x19d445f822e8347 0xc3c02e87e50a7a 0x7bc08980ba83df)) (q (w 0x195439381ed0346 0x173c2d340bb8e9a 0x2ee01980ba8227 0x6b2007c169001d) (w 0x28c00041a38292 0x68c000c2350142 0x1de42e381a90a9a 0xe9429e82bb0ffe))) (q (q (w 0x52411a82890e0a 0x119c39941a38caa 0x6e60dc877e83db 0x48c224805301c1) (w 0x6e40d1873c81c3 0x75447541238e4e 0x36430887a711da 0x1c1a0d1c3d10a32)) (q (w 0x16c1c5850b0c4e 0xb143ba875107a2 0x7a40d186750caa 0x2ec0918727061e) (w 0x43403040bb8066 0x2ec3bf81b70cea 0x22f43a840618e9a 0x18405d86890247))))) (q (q (q (q (w 0x18639e874d0e4e 0x2ea0dcc1230175 0x24c0f641e9816e 0x81c27584fb117e) (w 0x1fc438380f7115e 0x39407181e91012 0x6e4417867501b2 0x8d40af80610e4e)) (q (w 0x1dfc05d86eb034a 0x1f9447340618e7a 0x94407180a703b6 0x24e05d814d01b2) (w 0x29e1b68309023d 0x19d4071c5430245 0xb4402e80bb0126 0xb440c1411f8e4e))) (q (q (w 0x1860198061023e 0x2ea08fc4050bdd 0x19f404440e381c6 0x24c33a80e30e4e) (w 0x1743bf832905a2 0x1840b78061061e 0x170430f84c08127 0x1d840cf862311ea)) (q (w 0xb141878519105e 0x19d405d82350246 0x1c9c03080930346 0x183c00b87068177) (w 0xc3c04980bb0cfa 0x70a00bc06107a2 0xb1408f406181be 0xa2c0cc898a8127)))) (q (q (q (w 0x22f432940bb8576 0x47e01986e081c7 0x7d2091c0330e49 0x5be0a1819508d6) (w 0x1cac00a80bf0e75 0x9c0a1846b002a 0x38c3a74199802e 0x8d415d80bb0552)) (q (w 0x48c0a1816f030e 0x13400b81990e62 0x1a4c37640e3804e 0x1b9411a81a5105e) (w 0x13c39f416f802a 0x19b429e86508333 0x38423386e28347 0x198407286a10012))) (q (q (w 0x54372814302de 0xbfc2b4416f84d6 0xe0c19c832b037e 0x1cd431c865700b2) (w 0x171c23380d112c2 0x1cfc0d2882b0a9a 0x5bc34980150176 0x9ac08f40d18286)) (q (w 0x1a4c05d834c823f 0x38c0a180d1023e 0xe8a00bc04d002e 0x9c0c6404d89ca) (w 0x69a068c56b06fe 0x134c25984b500d2 0x49447680f906a2 0x1a6013844d0242)))))) (q (q (q (q (w 0x1aa071c36303b9 0x2ac106803d0072 0x1eec0e982e1096a 0x55c4e5812d039e) (w 0xacc0cf867511ea 0x1dc412b8259010e 0x119c2d6873d0a9a 0x9c399823513ae)) (q (w 0x1dfc00b87190802 0x1d4428581df01ce 0x2dc03140398dd6 0x1e6c32a8133021a) (w 0x8d4013853102ae 0xf43b08674807b 0x1dc412c819f11ea 0x119c2d6873d0a9a))) (q (q (w 0x1ccc0c3823513ae 0xe43bf81df004e 0x1c0d840398dd6 0x23b41cc852d039e) (w 0x1ac1898991064e 0x1e07680ab0172 0x3f44e581c5120d 0x12c075870703a6)) (q (w 0x4640ab800700a6 0x9c39981df01ce 0x1dfc06287510a16 0xe437580cd0cea) (w 0x1a2003c0170e32 0x1ccc233873d0266 0x195401380b702a2 0x14c40ab83d507b2)))) (q (q (q (w 0x208c1608042807b 0x17042c5877100ca 0xf429b86150c16 0x1c643a284010a4a) (w 0x19d400381df002e 0x5c38c80cd0192 0x1e3bf80390dd6 0xe60bf85bb0b1d)) (q (w 0xb1404981150251 0x3d201ec235019a 0x4a4095836900e6 0x3341628291007a) (w 0x59433a86550c6e 0x1c1409d815702be 0x4b41a986eb0e8a 0x1c13e81df01ce))) (q (w 0x1c6420087510a16 0x1cf201ec235002e 0x3f448484670852 0xdb4040873303ae) (w 0x43825a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,6287759922768338575444726786465798),(1,126458199605381),(2,67),(3,9150125545845831467061),(4,14631420108),(5,426024),(6,10000416902),(7,132506252402881),(8,14430085172),(9,9445746398264686805151),(10,2040039),(11,14429388853),(12,166648580919173126),(13,515044718053547161499015979150),(14,1072088113765389847874794594351),(15,16980385985),(16,999917328065093779),(17,14161658060),(19,229),(20,1835104),(21,391848905266159645),(22,139102986625172),(23,1581096),(25,1843415),(26,1108012517094465743),(27,120960373202996),(28,4612122915423555805225),(29,139104932995229),(30,74959341226211074309095477),(31,76473450416678704055296052),(32,7932847631706153353351),(33,2854839792378261125862716558562384290434187305),(34,1085497268004987071),(35,139104395993247),(36,9799016488),(38,16846127252),(39,4612190477665108926505),(40,604181237028121879175312220212),(42,1139547611097473234),(43,9731907624),(45,15503908999),(46,1122344),(47,23112760264852499306148624005555839033456899162232),(48,968387730009636996),(51,14362280022),(53,9798992004),(54,16979533911),(55,1080989262411522089),(56,389300641935207681905832873525591345864708),(59,4422080338314117699579800034803847),(60,153825244167971894369393398524290219261981),(62,16711860310),(63,9335137992516649820246),(64,1139543212245393596),(65,17181909203),(66,563010430923350038),(68,15101280465),(69,1040449720550473860),(70,1220660),(72,14832746653),(74,15385147565705666142237),(75,2398355981898344538134),(76,1387177408263987241),(77,138555177050236),(83,132505581248552),(84,1013430876330262687),(86,968361341596360756),(87,16643924009),(88,103365100068916),(90,14765711412),(93,563000535318700073),(94,125351036977204),(95,16711032933),(96,10537312308),(97,9076766471448373223574),(99,77380587633871627583455442),(101,4612163435725574111261),(103,77380144857962414540718253),(104,9298244504369231306912),(106,138553901154425),(107,10671546500),(110,14765670452),(111,118211392823431),(112,8892366597350138224681),(113,9150598493086474690680),(114,14430101663),(115,1157564208629350464),(116,94002985431970038006906933),(119,118207835955252),(120,16107708528),(121,1135024764445753439),(128,12684795956),(129,1139528363938881564),(130,995397782834741403),(131,1080989269927862368),(132,74960485086489726984265781),(134,1679517),(135,1004420928095117408),(136,3467903368067434568560936209709600260613185558),(137,1553800149451784236),(139,126455515504681),(140,1117019159478968361),(141,436896996973215775),(145,131955824656480),(150,77380587624864426046750840),(152,7637807818416556556438),(155,134155519369363),(156,16980549684),(161,2039848),(165,132503030603816),(167,134155116716180),(170,16711688232),(173,15033172008),(177,132506252222621),(181,1085491220019945617),(184,126455716831273),(185,95668719894569),(186,1026915284114505769),(187,1581108),(188,140752589668512),(189,114859759342613973703311405),(190,1085494518890553480),(193,136352327180329),(194,846774597487591476),(199,13289160744),(200,12885721152),(201,1108012517094457479),(202,16710942784),(203,1387177409069359124),(204,76170812642454782121254953),(205,139103053660364),(206,16174915624),(209,69519064501586093236822069),(213,589386673847065438610858665177498918436904),(214,292763114984939540),(215,16912449636),(217,126453837250588),(218,116008275722372),(219,4169428084749848879135),(221,436884902009806879),(222,2007092),(224,26296534892061089111187473),(227,11400650843585379811381),(229,119861197504711),(232,16979845277),(233,1098999266096177300),(234,14161166473),(236,77380144821933616515244191),(238,1117016417478754424),(239,136355548954688),(240,127008023134343),(241,14430011444),(242,15100780677),(245,65978281812032),(246,1117018059967356969),(249,14093951028),(250,16107044928),(254,9224385467181551575197),(264,14429495348),(273,16108003553),(281,250083535267882063511752671273),(289,15101173812),(293,4612235510912603635741),(294,1139542662422175796),(295,238047623168022),(296,9150449839659390500917),(298,15101288500),(303,16912449588),(305,563005483121025056),(308,4612194980714980540464),(312,1117018058625130583),(316,122060220784775),(331,1139537163924217958),(337,1153060609606557853),(340,29318849481636657039179805),(342,1153054010859307201),(344,3210012724991264808980),(346,1000371008327802053104945807404),(352,25636356155),(355,8412728730136951906404),(374,11806479192864413949969),(396,2039860),(399,14905469169393964777511),(417,139104932864148),(422,138555176222816),(424,138554371768461),(434,72846562295392469364818062),(452,176477455261727),(457,135254360244371),(459,135254830145734),(462,14765555860),(488,15503909011),(496,4612122915424361062417),(504,139104395993245),(517,1035953269224972318),(550,8080520668986331078804),(554,126459139006505),(575,1819512526996881452),(616,1139536064412590180),(621,210013029818430),(623,1099010264903377008),(643,563009333357953084),(648,140752589529248),(655,74054454800065657444663443),(665,1153054010859290769),(670,436884901539864605),(673,563003284097769503),(678,3383607),(679,115465919339359775612452942),(691,4612149942519683522601),(703,1823994134176776196),(708,188572552904726),(712,3219733),(714,3514655),(719,4612077867331848757265),(721,563000535318659101),(725,1842030525603495980),(731,1026940575633997924),(736,3547447),(742,3547457),(746,3318105),(754,1085491219013312672),(765,136905708413153),(767,136904566931604),(775,132506655137927),(779,3137845),(794,15101100189),(798,563003284097769510),(799,1117012568181407864),(803,132506252247176),(818,83021986971678),(824,8892267498363100954760),(830,127008694296791),(833,1153045214363123871),(836,563012082741026869),(845,1139537163991171100),(856,68725315641375),(867,15101173908),(877,15101173893),(878,633901773675297423283572678804),(887,1008928926910234782),(894,1396163717603172383),(896,15503909014),(899,1116972980930379896),(901,1135039062794535033),(933,74962293160180313788874872),(937,4501428928088258117663),(939,1008923977161056320),(940,210015110283326),(942,11806208975237504294929),(944,210015110307871),(950,1396163717401845791),(952,3383679),(956,292766964483670048),(959,8053588008),(965,106113677393950),(968,123705595445384),(970,17181909238),(975,16980304077),(979,127008023134358),(982,210015110414398),(983,2398346973049755246614),(985,210015110283329),(989,1802373),(991,8080394567646874599564),(992,86865713889310),(996,76171329655755785660235924),(999,136349442048052),(1005,117653515960360),(1008,139102315061396),(1009,11363649248705133297709),(1010,13758939272),(1011,3416373),(1012,1153060607593439420),(1016,118208238616711),(1017,170428664815638),(1021,77380550699847784177729733),(1024,292766964684947476),(1026,132506252460225),(1032,170428664791078),(1036,1445724208050700348),(1038,1116980128896811128),(1039,8302034753246812422172),(1040,9150598493085333971064),(1041,169328817643556),(1046,1396172513494868009),(1050,19647332235247982129479712),(1055,8892344050210917433480),(1065,16980263069),(1089,131956697145385),(1094,132506252263560),(1098,1085494518889906311),(1099,1720443782971269151),(1101,1134993975838171159),(1102,1720443782971244575),(1104,131956831363173),(1108,8191340761509711290518),(1119,9150589481488032718968),(1122,122060220391559),(1126,15503966423),(1131,4612122918174616723516),(1134,7637744768021773295752),(1138,4501428928088392564768),(1141,127008023117960),(1142,1117025213370474616),(1146,132506654990502),(1147,210562315501599),(1150,127008492937366),(1154,13960265861),(1155,1153054011261837488),(1156,136349240860792),(1160,14020088513050138124341),(1163,140752589545631),(1186,170428664791062),(1193,1108018014988288207),(1194,131956832239737),(1199,3468280653922062196768),(1200,1441205211435016221),(1201,423374103127572512),(1207,9003042556540481618053),(1208,292766964685078548),(1214,16979828869),(1215,1139547610023608468),(1222,1441187618040913952),(1223,1724926490199891999),(1224,13960265863),(1237,169328817643540),(1249,16979828883),(1258,139104395993248),(1259,1387164214594281513),(1275,1035953271506673728),(1277,227054990139423)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2693693 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x10c16e89070231 0x10e0408733025a 0xb140a0811104ad 0x142c0218675019a) (w 0x1d44040873301ce 0x77c375800704fa 0x8d400b87190802 0xa8a01ec03d0efe)) (q (w 0x10e1fb80b7009a 0x39c021803d0ca9 0xf6375875103be 0x23d4311819f049d) (w 0x12fc233873d0a9e 0x112021c353046a 0x13cc27d835112a6 0xe3c04e811d0262))) (q (q (w 0x314076890901ee 0x1ccc226863f0086 0x57c01380b7021a 0x14c40ef827d0dd6) (w 0x149420082950caa 0x1dfc01c85ab0bee 0x1d1414980170e32 0x1e003803d0506)) (q (w 0x19d4162898f0ec1 0xf400b8719000e 0xaec11a8078800f 0xfdc05b86dc8073) (w 0x9c39980390caa 0x1d14382874d0ae6 0x100400382d10846 0x5c38c87510a16)))) (q (q (q (w 0xaec11a88348073 0x15fc18f8554807b 0x284018852b0ee2 0x23942e3818b0312) (w 0xaa40d68963012e 0x8d40a4828912c2 0xc344c840438576 0x1cf2022c19d0046)) (q (w 0x434011846712a6 0x13c427c88ed008a 0x214c4e1814f0e0e 0x10c32a80b712fa) (w 0x142c01c80270e66 0x1c3a287050ea2 0xe600b87190802 0x149446b842711c9))) (q (q (w 0x1c15d80390516 0x1e00b87190802 0x1d4006c0ab0019 0x245c288863e8073) (w 0x17a022c1590d06 0x83c10d863700ea 0x1eec04f800d12e2 0x15b428583e903a6)) (q (w 0x564144874d008a 0x1c6432a802b0cea 0x1c393801705a2 0xad2022c77f00ba) (w 0x10241df82c10baa 0x17043f386230fc6 0x207433a86fd0b72 0x88c0f287910e66))))) (q (q (q (q (w 0x1c39387190e8a 0x17e00b874d046a 0x1bf42e08623112d 0x17402f40638cea) (w 0x422022c77f008a 0x52c02b883f0072 0x774219403982b2 0x20fc01c812f00f6)) (q (w 0x18dc1c2814b00ae 0x11c3a880cb028e 0x1dfc168874502b2 0xe60038727008a) (w 0x1c6401c802b0ce9 0x10ca015c77f002e 0x9441087bf0e96 0x18d41f581610db6))) (q (q (w 0xe3c28f4025816e 0x20743c88049026e 0x2dc0038727004a 0x5844ea875100c6) (w 0x5c38c802b0caa 0x1143bf80070e4e 0x33c071801a804b 0x129c116838502d6)) (q (w 0x1c42ab87330c6e 0x165431189d70132 0x16fc2e080a30fce 0xb143b682b10b72) (w 0xfec4108675019a 0x1d441568525052a 0x5a400f856b0bca 0x5c38c87450e0a)))) (q (q (q (w 0x19540038727004a 0x19d40e086368037 0x5c38c815902ce 0xae01280070e4e) (w 0x27542dc80950ea1 0x6c375802b128a 0x1c39387450caa 0x88c399402b846a)) (q (w 0x1c393802508e2 0xb7c45440398e9a 0x482022c0b3103a 0x22407d804505c6) (w 0xfac0b084350866 0x940c180070e4e 0x1d4400f8182808b 0x15e01280070e4e))) (q (q (w 0x11402fc10d1041 0x1c6402b86b10cea 0x1160038727002e 0x1baa02bc1470195) (w 0x1d1402b801b8036 0x27543a886550c6e 0x1c393803902b2 0xf5440c82ec80af)) (q (w 0xdfc40284330dd6 0xafc4af823280c7 0x1bac3998289042e 0x1c9c012801f004e) (w 0x5c38c8409000e 0x195402b8675027a 0x167c00d401f8c6e 0x15c33a801f0ea2)))))) (q (q (q (q (q (w 0x18dc00b8719004a 0xf5405d401b8072 0x94402881f0dd6 0xfc43a8810b06fe) (w 0x17c09380070e4e 0xe400387270036 0x167c0b186ea803f 0xfc43a8801f0cea)) (q (w 0x9431b80390036 0x5c38c80070e4e 0x19c41a788208037 0x1641c0880502d6) (w 0x6c01c80250306 0xaa003c0070e4e 0x1c640038675019a 0x1e0228039002e))) (q (q (w 0x31a00dc01700cd 0x14043ca84ed09e2 0x9c021872a803f 0x540028737032a) (w 0x11ac0a14025800e 0x6c0038401004a 0x27c2ff87308057 0xf40d680430302)) (q (w 0xac3a081f50512 0x1c00d80050802 0x6540f581f48037 0x6e003801b0292) (w 0x193a015c0270e55 0x54328802708c6 0xa400d8653000e 0x156c1f4801e8037)))) (q (q (q (w 0x6c0038423069a 0x55405f8190803f 0x64201cc1f5000e 0xe401ec26b08e2) (w 0x1a01cc1f5000e 0x1a2401540438286 0x1c00a804588e2 0x15c037873a80af)) (q (w 0x6c00380150446 0x6e0218039003e 0x198200fc26b000d 0x1b9437681d1036e) (w 0x1c00a801f0dc2 0x7e0fa877f0036 0x540e8811b0cd9 0x6c0148219000e))) (q (q (w 0x1f400f804308d6 0x1cfa00fc017000e 0x54021801f08d6 0x9c037401f800e) (w 0x7c01cc73b0286 0xd0a00fc007002a 0x1c00f809b016e 0xf4003401b8036)) (q (w 0x10c00d80450086 0x5401c8007002a 0x17ec38e401b800e 0xfdc3f4401f804e) (w 0x1cfc13e87e10ab2 0x68c2a181bb016e 0x6c00380150cda 0x65423381908073))))) (q (q (q (q (w 0x194201ec00704d6 0x1cfc012803903a2 0x662012c007002a 0x6c25f8007002a) (w 0x14c401e85670073 0x204427880e8808b 0x141400d801f0a4a 0x6941458235000e)) (q (w 0x15e02185310072 0x193a01ec03d0085 0x258401381af0076 0x20b42a685c708ce) (w 0x10040218007004a 0xf415d801700ce 0x5e02180450036 0x15941a6808300a9))) (q (q (w 0x1c00d80170052 0xe42338056800f 0x1c29880170086 0xa5c39f4007807a) (w 0x6e0818656802f 0x66a012c3b9000d 0x224475403987e6 0x1444009403b8cfa)) (q (w 0x7f4004401382f2 0x1b1c054804d0046 0x1aa01ec15307d6 0x72c20c80df0042) (w 0xe841f1803905fa 0x86285838b005a 0x191c44a82fd00d5 0x1e2c068402d8092)))) (q (q (q (w 0x1c7c01987108087 0x16443d780a4808b 0x177c0c580c50cca 0xeec122824701da) (w 0xaec13181c70276 0x1b7c17e808f0516 0x191c0168235001a 0xa4387860f005e)) (q (w 0x1bbc3dd404980ba 0x5f4053808b021e 0x13602e805b119a 0xa403f80490e35) (w 0x126003819d009a 0x11402481230e2d 0x17401d4045804e 0x11bc25f81070e1e))) (q (q (w 0xee0228027000e 0x1c022846f0055 0xbc372403b8076 0x185400e81aa808b) (w 0x19ac33784431222 0x94200ec28b000a 0x1c28d802d01a6 0x27c00e802d82b2)) (q (w 0x1ac40e389ab1046 0xec01485250516 0x136a024c2bb05a2 0x16241d585c10c46) (w 0xb444d80f30fe6 0x183c446800d060e 0x1c03683a500ba 0xa402482bb05a2))))))) (q (q (q (q (q (q (w 0xb433040498076 0x1ac4307802f001a 0xa4024802f0dda 0x36003803b00da) (w 0xb44009c56d0025 0xb60ac80070a36 0x1d3c358867303ea 0xec014806d001a)) (q (w 0x74411400d800e 0x1ac4145802d038e 0xec03680290a4a 0x12fc38582bb000e) (w 0x7601d800700da 0x1c25f851b0025 0x1c036802f02b2 0x743e0803b0052))) (q (q (w 0x4c358870a8027 0x12fc003803b00da 0x942006c027001a 0x56406b8197013e) (w 0x1ac415d866d038e 0xe9400380170a36 0xe94006800305a2 0x11402e803b0052)) (q (w 0xbf4045400d801a 0x174187805b031e 0x91400c82468027 0x110c2128506802f) (w 0x1534000401984c6 0x1de440085c70062 0xa2429e8961012e 0xaec11a80050292)))) (q (q (q (w 0x6d401a81928003 0x25f427884f90046 0x6c08688531386 0x912002c0070e36) (w 0x1414581c70032 0x1144006870f0002 0xaec0098027046a 0x114400680070772)) (q (w 0x11441dc800c800b 0x4c36f4019800e 0x160178019000a 0x4e06c80e50185) (w 0x35c219839904a1 0x6741bf82c702b2 0x102c23280030c8e 0x17428d86b112aa))) (q (q (w 0x9c0128029001a 0x3540178007000a 0xe003806d000a 0x1c01384650e1d) (w 0xe00280030e22 0x35401388530c9d 0xc00280070716 0x1cfa006c00708ca)) (q (w 0x400640198d36 0x400c8003074a 0x3600183a5000a 0x66001803302b5) (w 0x11940c8400d801a 0x1c002801b8dca 0x185c00b400d801a 0x6a422980850f5a))))) (q (q (q (q (w 0x5e15d82350516 0x534003851b04a1 0x19b432881b301b2 0x18f42a18001002e) (w 0x340028003074a 0x14003801b0032 0x146c0c14001805e 0x1bba001c001000e)) (q (w 0xbf43dd832306b2 0x1aa002c30f119a 0xaa006c05307a2 0x1aa00bc46d08e6) (w 0x16c00683d1000a 0x1c00b8000800b 0x11d4078800f000a 0x1600180070002))) (q (q (w 0x762006c79f0041 0x1ac07f813505be 0x13bc20b896f118a 0x384009800909c6) (w 0xc0ab80d90002 0x3c422a800501ca 0xc003800108ea 0x4c0ea87e48007)) (q (w 0x14641e8830f0f4e 0xe00280d90006 0x1342002c0b70079 0x1c2398003004e) (w 0x9c387400f8002 0x400384730006 0x5e00383b90027 0x13c35880430321)))) (q (q (q (w 0x11b423a80271106 0x1c239800f035e 0x5c01480130002 0xe4c03540018006) (w 0xe28c81e1062a 0x5da003c0010631 0x68423f400f8002 0x1d4a009c25b04ae)) (q (w 0x1840484017880a 0x41c58037015a 0x41f580368033 0xd9421684d68037) (w 0x23d40b9820303f6 0x12cc1b8860f0616 0x8600080c0803b 0x4e2011c0010201))) (q (q (w 0x40de40258002 0xb600080dc8057 0x1f6a017c0010f9d 0x40f140318002) (w 0xde00081f2806b 0x84201dc00101dd 0x405a403d8002 0x116000824c8087)) (q (w 0x97a024c0010119 0x4058404d8002 0x14e0008242809f 0xfa02ac00104a9) (w 0x4005403f8002 0x15e00081848017 0x14202dc0010179 0x400840518002)))))) (q (q (q (q (q (w 0x4647b889c8003 0xb6202ec34d0ea1 0x1da02fc2b9027e 0x5b408b81710392) (w 0x1063f8804b0082 0x73413a8175009d 0x9c021803b020a 0x9e41b180408077)) (q (w 0xdb401d806b01b6 0xee0008049007a 0x11b43a281130779 0xa0431185cd131a) (w 0x101400b8759051a 0x5e2928145057e 0x5e00b846d0ce9 0x5c01389f70dd5))) (q (q (w 0x1cac239873c802f 0x1fea00bc027002e 0x12cc18a839706b2 0x1342b780170a32) (w 0x2c01a83f70122 0xa01ac0270086 0x2c1c5803b007a 0xe021803907c6)) (q (w 0x1f2400b83c51199 0x2c01a8003009a 0xe2c01580490086 0x137c38088a08007) (w 0xac00187310e9a 0x254c0044003804e 0x1c3c2398030802f 0xc018c067004e)))) (q (q (q (w 0x6432840038052 0x3641c5803d0f4e 0x1494125800b08da 0x3200cc2bb009a) (w 0x462006c0190092 0x36445f800b11fa 0x9c00687330002 0x11cc00540018062)) (q (w 0x437186eb001b 0x60148003004e 0x3c00080af0015 0x9c1384001800e) (w 0x663ab86ea8007 0xc6013806d03d9 0x5cc02b81c902e9 0xdb401ac991007e))) (q (q (w 0xdc01c88f50616 0x9c27884f3073e 0xe3417b8016806f 0x5e016839d09f2) (w 0xdb427d89050069 0xe447a830b12a6 0x1cf40138037002e 0xbc3a6802b0062)) (q (w 0x2c026800100da 0x69447a873c802f 0x3b4062825b033e 0x188c0ae80590b82) (w 0xf843d982bb0c6e 0x53c08680090802 0x235a016c02f0056 0xb432a83d9051e))))) (q (q (q (q (w 0x6400083b90e9a 0x5c000800b074a 0x2a00bc00f000e 0x5c000800308e2) (w 0x1ccc26887348003 0x1c0004003804e 0x5e01980018052 0x25fa00cc0270e1e)) (q (w 0x13b427885470046 0xe9400183e9003e 0x1cd4012855f0032 0x9c39880010846) (w 0x23d402980088007 0x402a8011033e 0x74c00e85b68023 0x154024802b00a6))) (q (q (w 0x44335802702b2 0x1cc415d846d0e56 0x64000800b00b6 0x1cca001c0270006) (w 0x340138003000e 0xc00b80668007 0x15c0f38174801b 0x84015812500a2)) (q (w 0xe243ae4011804e 0x14cc33a8637057e 0x42af83e9008e 0xefa00bc00f0dd6) (w 0x17040bd80130baa 0x33431185c70c16 0x4211889713f6 0x4e15d8525001a)))) (q (q (q (w 0x83c31b805911b9 0xf5414785a300c6 0x74c41080090caa 0x3c3758053000a) (w 0x154024802b0a4a 0x4c33a800102b2 0x2c00b804d0e8a 0xc00786eb001a)) (q (w 0xc3a64005800e 0x19a001c007000a 0x4019870f08de 0x74a002c0270006) (w 0x56401283e90092 0x4427e801a8013 0xc23a800a801b 0x1cac2358002801f))) (q (q (w 0x9c0078733002a 0x3c0a187328023 0x17a008c011004e 0x195433a89fb0b8e) (w 0x1425f80450012 0x2c10c8001001e 0x32002c0270006 0xa3c32a83eb02c2)) (q (w 0x1402e826904fa 0x4008800f0846 0x1c001800b0432 0x4238805a8003) (w 0x1380030016 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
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
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2693693 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1166 85),(R u63 Z2388 63),Z3840⟩,⟨(R Z349 u69 69),Z1504,(R u101 (R u85 Z2745 85) 101),Z3987⟩,⟨(R Z665 u69 69),(R u106 Z1755 106),(R u121 Z2973 121),Z4095⟩,⟨Z883,(R u100 Z2055 100),Z3327,Z883⟩⟩,⟨⟨(R u65 Z65 65),Z1217,(R Z2434 u127 127),Z3885⟩,⟨Z465,Z1541,Z2802,Z4010⟩,⟨Z720,(R (R (R u100 Z1865 100) u108 108) u116 116),(R (R Z3099 u108 108) u116 116),Z4135⟩,⟨(R u27 Z941 27),(R (R u106 Z2167 106) u108 108),Z3505,(R u27 Z941 27)⟩⟩,⟨⟨Z139,(R u121 Z1280 121),Z2541,Z3943⟩,⟨(R u106 Z504 106),(R u63 (R u27 Z1566 27) 63),Z2863,Z4031⟩,⟨Z781,(R u37 Z1913 37),Z3204,Z4154⟩,⟨(R u92 Z1029 92),(R u37 Z2278 37),Z3579,(R u92 Z1029 92)⟩⟩,⟨⟨Z286,(R u92 (R u76 Z1434 76) 92),Z2646,Z3966⟩,⟨(R u76 Z593 76),(R u92 Z1643 92),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4070⟩,⟨(R u76 Z816 76),(R u101 Z1998 101),Z3305,(R u76 Z816 76)⟩,⟨(R u85 Z1104 85),Z2359,Z3727,(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1170 85),(R u63 Z2401 63),Z3868⟩,⟨Z403,Z1512,Z2768,Z3992⟩,⟨(R Z670 u69 69),(R u100 Z1796 100),(R u121 Z2977 121),Z4099⟩,⟨Z901,Z2064,Z3337,Z901⟩⟩,⟨⟨(R u65 Z70 65),Z1226,(R u44 Z2453 44),Z3900⟩,⟨(R u76 Z488 76),Z1546,(R u63 Z2811 63),Z4014⟩,⟨Z747,(R (R (R u100 Z1869 100) u108 108) u116 116),(R u57 Z3112 57),Z4139⟩,⟨(R u27 Z956 27),(R u44 Z2177 44),Z3524,(R u27 Z956 27)⟩⟩,⟨⟨(R u76 Z175 76),(R (R Z1312 u28 28) u58 58),(R Z2590 u116 116),Z3948⟩,⟨(R u27 Z528 27),Z1587,Z2888,Z4037⟩,⟨Z793,(R u101 Z1936 101),Z3208,Z4158⟩,⟨(R u85 Z1060 85),(R u101 Z2311 101),Z3615,(R u85 Z1060 85)⟩⟩,⟨⟨Z293,(R u92 Z1438 92),(R u52 Z2652 52),Z3972⟩,⟨(R u92 (R u76 Z603 76) 92),(R u37 (R u1 Z1672 1) 37),(R u121 Z2933 121),Z4075⟩,⟨(R u76 Z822 76),Z2026,Z3309,(R u76 Z822 76)⟩,⟨(R u85 Z1109 85),(R u106 Z2367 106),Z3759,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1187,Z2413,Z3876⟩,⟨(R u1 Z408 1),Z1517,Z2790,Z4000⟩,⟨Z677,(R u100 Z1800 100),(R u121 Z2981 121),Z4126⟩,⟨Z925,(R u121 Z2102 121),Z3413,Z925⟩⟩,⟨⟨(R u1 Z102 1),Z1230,(R Z2482 u108 108),Z3909⟩,⟨(R u106 Z495 106),Z1552,Z2829,Z4021⟩,⟨Z771,(R u101 Z1890 101),Z3158,Z4144⟩,⟨Z981,(R Z2219 u108 108),Z3566,Z981⟩⟩,⟨⟨(R u76 Z181 76),(R u92 Z1326 92),Z2594,Z3954⟩,⟨(R Z534 u12 12),Z1606,(R Z2907 u116 116),Z4043⟩,⟨Z806,(R u101 Z1941 101),(R (R u63 (R Z3233 u59 59) 63) u64 64),Z4165⟩,⟨(R u85 Z1065 85),(R u101 Z2322 101),Z3663,(R u85 Z1065 85)⟩⟩,⟨⟨Z305,Z1470,(R u52 Z2660 52),Z3976⟩,⟨Z619,(R u101 (R u65 Z1698 65) 101),(R u121 Z2937 121),Z4084⟩,⟨(R u21 (R u1 Z836 1) 21),Z2045,(R Z3314 u127 127),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u21 Z1130 21),Z2371,Z3816,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1200,Z2426,Z3881⟩,⟨(R u65 Z446 65),Z1530,Z2794,Z4004⟩,⟨Z690,Z1811,(R u121 Z3039 121),Z4130⟩,⟨Z931,(R u106 Z2161 106),Z3488,Z931⟩⟩,⟨⟨(R u65 Z127 65),(R u57 Z1245 57),(R Z2487 u108 108),Z3916⟩,⟨(R u106 (R u76 Z500 76) 106),(R u27 Z1559 27),(R Z2853 u127 127),Z4027⟩,⟨Z776,(R u101 Z1896 101),(R Z3182 u64 64),Z4149⟩,⟨Z990,(R u44 Z2229 44),Z3574,Z990⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),(R (R (R u27 Z1365 27) u28 28) u59 59),(R Z2642 u116 116),Z3961⟩,⟨(R u76 Z545 76),(R (R Z1631 u28 28) u64 64),(R Z2911 u116 116),Z4048⟩,⟨(R u76 Z810 76),(R u101 Z1986 101),Z3301,(R u76 Z810 76)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2345,Z3719,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z334,(R u85 Z1490 85),(R u37 (R u21 Z2716 21) 37),Z3981⟩,⟨Z647,(R u100 Z1750 100),(R u121 Z2942 121),Z4088⟩,⟨(R u85 (R u65 Z862 65) 85),Z2051,Z3321,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u21 Z1144 21),Z2379,Z3829,(R u21 Z1144 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1167 85),Z2389,Z3841⟩,⟨Z400,Z1507,Z2753,Z3988⟩,⟨(R Z666 u69 69),Z1757,(R u121 Z2974 121),Z4096⟩,⟨Z894,(R u100 Z2056 100),Z3328,Z894⟩⟩,⟨⟨(R u65 Z67 65),Z1220,Z2435,Z3886⟩,⟨Z476,Z1542,Z2803,Z4011⟩,⟨Z722,(R (R u100 Z1866 100) u108 108),Z3105,Z4136⟩,⟨(R u27 Z944 27),(R (R u106 Z2169 106) u108 108),Z3512,(R u27 Z944 27)⟩⟩,⟨⟨Z141,Z1288,(R u52 Z2554 52),Z3944⟩,⟨(R u106 Z505 106),(R u63 (R u27 Z1571 27) 63),(R u52 Z2866 52),Z4032⟩,⟨Z785,(R u101 Z1932 101),Z3205,Z4155⟩,⟨(R Z1038 u116 116),(R u37 Z2291 37),Z3589,(R Z1038 u116 116)⟩⟩,⟨⟨Z287,(R u92 Z1435 92),(R u52 Z2648 52),Z3967⟩,⟨(R u92 (R u76 Z594 76) 92),(R u92 Z1645 92),(R u121 Z2930 121),Z4071⟩,⟨Z819,(R u101 Z1999 101),Z3306,Z819⟩,⟨(R u85 Z1106 85),(R u106 Z2361 106),Z3730,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1171 85),(R u63 Z2402 63),Z3873⟩,⟨Z404,Z1513,Z2770,Z3997⟩,⟨Z671,(R u100 Z1797 100),(R u121 (R u106 Z2978 106) 121),Z4100⟩,⟨Z903,(R u121 (R u106 Z2093 106) 121),Z3339,Z903⟩⟩,⟨⟨(R u65 Z71 65),Z1227,(R Z2459 u64 64),Z3901⟩,⟨(R u106 (R u76 Z489 76) 106),Z1547,(R u63 Z2814 63),Z4017⟩,⟨Z749,(R (R (R u100 Z1870 100) u108 108) u116 116),(R u63 (R u57 Z3118 57) 63),Z4141⟩,⟨Z959,(R Z2196 u59 59),Z3525,Z959⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),(R Z1313 u58 58),(R Z2591 u116 116),Z3951⟩,⟨(R u27 Z529 27),(R (R Z1601 u91 91) u127 127),Z2893,Z4040⟩,⟨Z797,(R u101 Z1937 101),Z3209,Z4159⟩,⟨(R u85 Z1061 85),(R u101 Z2313 101),Z3618,(R u85 Z1061 85)⟩⟩,⟨⟨(R Z296 u69 69),(R u92 (R u76 Z1439 76) 92),(R u52 Z2654 52),Z3973⟩,⟨(R u92 (R u76 Z605 76) 92),(R u37 (R u1 Z1677 1) 37),(R u121 Z2934 121),Z4076⟩,⟨Z823,(R u100 Z2042 100),Z3310,Z823⟩,⟨(R u85 Z1110 85),(R u106 Z2368 106),Z3762,(R u85 Z1110 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1193,Z2415,Z3878⟩,⟨(R u65 Z434 65),Z1518,Z2791,Z4001⟩,⟨Z678,(R u100 Z1801 100),(R u121 (R u106 Z2982 106) 121),Z4127⟩,⟨Z927,(R u121 Z2106 121),Z3427,Z927⟩⟩,⟨⟨(R u65 Z116 65),Z1232,(R Z2483 u108 108),Z3910⟩,⟨(R u76 Z496 76),Z1553,Z2838,Z4024⟩,⟨Z772,(R u101 Z1891 101),(R (R Z3179 u58 58) u64 64),Z4145⟩,⟨(R Z983 u91 91),(R Z2220 u108 108),Z3569,(R Z983 u91 91)⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),Z1339,(R u52 Z2601 52),Z3957⟩,⟨(R u76 Z539 76),(R Z1627 u28 28),(R Z2908 u116 116),Z4045⟩,⟨Z807,Z1958,(R (R u63 (R Z3234 u59 59) 63) u64 64),Z807⟩,⟨(R u85 Z1066 85),Z2325,Z3665,(R u85 Z1066 85)⟩⟩,⟨⟨Z308,(R u85 Z1475 85),(R u52 Z2662 52),Z3977⟩,⟨Z621,(R u101 (R u65 Z1703 65) 101),(R u121 Z2938 121),Z4085⟩,⟨(R u21 (R u1 Z842 1) 21),Z2046,(R Z3315 u127 127),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u21 Z1131 21),(R u106 Z2372 106),Z3820,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1202,(R Z2431 u127 127),Z3882⟩,⟨(R u65 Z450 65),Z1533,Z2796,Z4006⟩,⟨Z701,Z1817,Z3052,Z4131⟩,⟨Z932,(R (R u106 Z2164 106) u108 108),Z3491,Z932⟩⟩,⟨⟨(R u65 Z128 65),(R u57 (R u27 Z1248 27) 57),(R u57 Z2490 57),Z3940⟩,⟨(R u106 (R u76 Z501 76) 106),(R u63 (R u27 Z1560 27) 63),(R Z2856 u127 127),Z4028⟩,⟨Z777,(R u101 Z1898 101),(R (R Z3184 u58 58) u64 64),Z4150⟩,⟨(R u52 Z993 52),(R u44 (R (R (R Z2245 u12 12) u36 36) u42 42) 44),Z3575,(R u52 Z993 52)⟩⟩,⟨⟨(R u100 Z186 100),(R (R (R u27 Z1366 27) u28 28) u59 59),(R Z2643 u116 116),Z3962⟩,⟨(R u76 Z547 76),(R (R Z1632 u28 28) u64 64),(R u57 Z2924 57),Z4065⟩,⟨Z813,(R u101 Z1987 101),Z3302,Z813⟩,⟨(R u21 Z1077 21),Z2349,Z3722,(R u21 Z1077 21)⟩⟩,⟨⟨Z335,Z1496,(R u37 (R u21 Z2720 21) 37),Z3982⟩,⟨Z648,(R u106 (R u100 Z1752 100) 106),(R u121 Z2943 121),Z4089⟩,⟨(R u85 (R u65 Z868 65) 85),Z2052,Z3322,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1156 85),Z2382,Z3830,(R u85 Z1156 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 Z1168 85),(R u63 Z2392 63),Z3854⟩,⟨Z401,Z1510,Z2764,Z3990⟩,⟨(R Z668 u69 69),(R u106 Z1758 106),(R u121 (R u106 Z2975 106) 121),Z4097⟩,⟨Z897,Z2057,Z3331,Z897⟩⟩,⟨⟨(R u65 Z68 65),Z1221,(R u44 Z2442 44),Z3898⟩,⟨(R (R Z481 u12 12) u42 42),Z1544,Z2804,Z4012⟩,⟨Z723,(R (R u100 Z1867 100) u116 116),(R u63 (R u57 Z3106 57) 63),Z4137⟩,⟨(R u27 Z945 27),Z2170,Z3519,(R u27 Z945 27)⟩⟩,⟨⟨(R u76 Z172 76),(R (R Z1310 u28 28) u58 58),(R Z2588 u116 116),Z3946⟩,⟨Z512,(R u63 (R u27 Z1572 27) 63),(R Z2883 u64 64),Z4035⟩,⟨Z787,(R u101 Z1933 101),Z3206,Z4156⟩,⟨(R u21 Z1044 21),(R u101 Z2304 101),Z3596,(R u21 Z1044 21)⟩⟩,⟨⟨Z288,(R u92 (R u76 Z1436 76) 92),(R u52 Z2649 52),Z3968⟩,⟨(R u92 (R u76 Z599 76) 92),Z1656,(R u121 Z2931 121),Z4072⟩,⟨(R u76 Z820 76),Z2009,Z3307,(R u76 Z820 76)⟩,⟨(R u85 Z1107 85),(R u106 Z2362 106),Z3756,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1180,Z2409,Z3874⟩,⟨Z405,Z1515,Z2771,Z3998⟩,⟨Z672,(R u100 Z1798 100),(R u121 Z2979 121),Z4124⟩,⟨Z906,(R u121 (R u106 Z2096 106) 121),Z3341,Z906⟩⟩,⟨⟨Z87,Z1228,Z2464,Z3904⟩,⟨Z491,Z1548,(R u63 Z2815 63),Z4019⟩,⟨Z765,(R u37 (R Z1888 u5 5) 37),(R u121 Z3137 121),Z4142⟩,⟨Z969,(R Z2217 u108 108),Z3563,Z969⟩⟩,⟨⟨(R u100 Z177 100),(R (R Z1314 u28 28) u58 58),Z2592,Z3952⟩,⟨(R u27 Z531 27),(R (R Z1602 u91 91) u127 127),Z2894,Z4041⟩,⟨(R u76 Z804 76),(R u101 Z1939 101),Z3210,Z4162⟩,⟨(R u85 Z1062 85),(R u101 Z2317 101),Z3619,(R u85 Z1062 85)⟩⟩,⟨⟨(R Z297 u69 69),(R u92 (R u76 Z1440 76) 92),(R u52 Z2656 52),Z3974⟩,⟨(R (R u76 Z613 76) u108 108),(R u37 (R u1 Z1678 1) 37),(R u121 Z2935 121),Z4077⟩,⟨Z827,(R u100 Z2043 100),(R Z3312 u127 127),Z827⟩,⟨(R u85 Z1111 85),Z2369,Z3763,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1197,Z2417,Z3879⟩,⟨(R u65 Z437 65),Z1519,Z2792,Z4002⟩,⟨Z681,Z1808,(R u121 Z3027 121),Z4128⟩,⟨Z929,(R u121 Z2109 121),Z3465,Z929⟩⟩,⟨⟨(R u65 Z117 65),(R u57 (R u27 Z1239 27) 57),(R Z2484 u108 108),Z3914⟩,⟨(R u76 Z497 76),(R u63 Z1557 63),Z2839,Z4025⟩,⟨Z773,(R u101 Z1894 101),(R (R Z3180 u58 58) u64 64),Z4146⟩,⟨(R Z984 u91 91),(R Z2221 u108 108),Z3570,(R Z984 u91 91)⟩⟩,⟨⟨(R u100 Z183 100),(R (R (R u27 Z1363 27) u28 28) u59 59),Z2639,Z3958⟩,⟨(R u76 Z542 76),(R (R Z1628 u28 28) u64 64),Z2909,Z4046⟩,⟨(R u76 Z808 76),(R u37 Z1972 37),(R (R u63 (R Z3236 u59 59) 63) u64 64),(R u76 Z808 76)⟩,⟨(R u85 Z1068 85),Z2329,Z3668,(R u85 Z1068 85)⟩⟩,⟨⟨Z331,(R u85 Z1481 85),(R u52 Z2665 52),Z3978⟩,⟨Z622,(R u101 (R u65 Z1704 65) 101),(R u121 Z2939 121),Z4086⟩,⟨(R u21 (R u1 Z847 1) 21),(R u100 Z2048 100),Z3317,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u21 Z1133 21),(R u106 Z2373 106),Z3823,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1214,(R Z2432 u127 127),Z3883⟩,⟨Z455,Z1536,Z2797,Z4008⟩,⟨Z718,(R u100 Z1845 100),(R u92 Z3085 92),Z4133⟩,⟨Z933,(R (R u106 Z2165 106) u108 108),Z3495,Z933⟩⟩,⟨⟨(R u65 Z129 65),(R u57 (R u27 Z1251 27) 57),(R u121 Z2516 121),Z3941⟩,⟨Z502,(R u63 Z1562 63),(R Z2858 u127 127),Z4029⟩,⟨Z779,(R u101 (R Z1904 u69 69) 101),Z3198,Z4151⟩,⟨(R Z1010 u28 28),(R u44 (R (R (R Z2247 u12 12) u36 36) u42 42) 44),Z3577,(R Z1010 u28 28)⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),(R u92 (R u76 Z1432 76) 92),(R Z2644 u116 116),Z3963⟩,⟨Z551,(R u92 Z1637 92),(R u57 Z2925 57),Z4066⟩,⟨(R u76 Z814 76),(R u101 Z1995 101),Z3303,(R u76 Z814 76)⟩,⟨(R u21 Z1080 21),(R u106 Z2356 106),Z3724,(R u21 Z1080 21)⟩⟩,⟨⟨Z344,Z1500,(R u101 (R u85 Z2736 85) 101),Z3983⟩,⟨Z656,(R u106 (R u100 Z1753 100) 106),(R u121 Z2944 121),Z4090⟩,⟨(R u85 (R u65 Z873 65) 85),Z2053,Z3323,(R u85 (R u65 Z873 65) 85)⟩,⟨(R u85 Z1157 85),Z2383,Z3833,(R u85 Z1157 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u85 Z1169 85),(R u63 Z2398 63),Z3861⟩,⟨Z402,Z1511,Z2767,Z3991⟩,⟨(R Z669 u69 69),Z1765,(R u121 Z2976 121),Z4098⟩,⟨Z898,Z2061,Z3333,Z898⟩⟩,⟨⟨(R u65 Z69 65),Z1223,(R u44 Z2448 44),Z3899⟩,⟨(R u76 Z486 76),Z1545,Z2806,Z4013⟩,⟨Z724,(R (R (R u100 Z1868 100) u108 108) u116 116),(R u57 Z3111 57),Z4138⟩,⟨(R u27 Z954 27),(R u44 Z2174 44),Z3521,(R u27 Z954 27)⟩⟩,⟨⟨(R u100 Z174 100),(R (R Z1311 u28 28) u58 58),(R Z2589 u116 116),Z3947⟩,⟨(R u27 Z524 27),Z1582,Z2887,Z4036⟩,⟨Z791,(R u101 Z1934 101),Z3207,Z4157⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z2310 101),Z3614,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z291,(R u92 (R u76 Z1437 76) 92),(R u52 Z2651 52),Z3971⟩,⟨(R u76 Z602 76),Z1659,(R u121 Z2932 121),Z4074⟩,⟨(R u76 Z821 76),Z2011,Z3308,(R u76 Z821 76)⟩,⟨(R u85 Z1108 85),(R u106 Z2366 106),Z3758,(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1182,Z2412,Z3875⟩,⟨Z406,Z1516,Z2776,Z3999⟩,⟨Z675,(R u100 Z1799 100),(R u121 (R u106 Z2980 106) 121),Z4125⟩,⟨Z922,(R u121 (R u106 Z2100 106) 121),Z3412,Z922⟩⟩,⟨⟨Z88,Z1229,Z2477,Z3905⟩,⟨(R u106 Z492 106),Z1549,(R u63 Z2824 63),Z4020⟩,⟨Z768,(R u101 Z1889 101),(R u121 Z3138 121),Z4143⟩,⟨Z972,(R Z2218 u108 108),Z3564,Z972⟩⟩,⟨⟨(R u76 Z178 76),(R u92 Z1325 92),(R Z2593 u116 116),Z3953⟩,⟨(R u27 Z532 27),(R (R Z1604 u91 91) u127 127),(R Z2906 u116 116),Z4042⟩,⟨Z805,(R u101 Z1940 101),(R (R u63 (R Z3232 u59 59) 63) u64 64),Z4163⟩,⟨(R u85 Z1064 85),(R u101 Z2320 101),Z3620,(R u85 Z1064 85)⟩⟩,⟨⟨(R Z298 u69 69),(R u92 (R Z1442 u91 91) 92),(R u52 Z2658 52),Z3975⟩,⟨Z618,(R u101 (R u65 Z1692 65) 101),(R u121 Z2936 121),Z4083⟩,⟨Z830,(R u100 Z2044 100),(R Z3313 u127 127),Z830⟩,⟨(R u85 Z1112 85),Z2370,Z3764,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨Z35,Z1199,Z2421,Z3880⟩,⟨(R u65 Z443 65),Z1529,Z2793,Z4003⟩,⟨Z684,Z1809,(R u121 Z3028 121),Z4129⟩,⟨Z930,(R u106 Z2160 106),Z3467,Z930⟩⟩,⟨⟨(R u65 Z118 65),(R u57 Z1242 57),(R Z2486 u108 108),Z3915⟩,⟨(R u106 (R u76 Z498 76) 106),(R u27 Z1558 27),Z2842,Z4026⟩,⟨Z775,(R u101 Z1895 101),(R (R Z3181 u58 58) u64 64),Z4148⟩,⟨Z989,Z2222,Z3572,Z989⟩⟩,⟨⟨(R u76 Z184 76),(R (R (R u27 Z1364 27) u28 28) u59 59),(R Z2641 u116 116),Z3959⟩,⟨(R u76 Z543 76),(R (R Z1629 u28 28) u64 64),(R Z2910 u116 116),Z4047⟩,⟨(R u76 Z809 76),(R u101 Z1985 101),(R u63 (R Z3237 u59 59) 63),(R u76 Z809 76)⟩,⟨(R u85 Z1073 85),Z2339,Z3670,(R u85 Z1073 85)⟩⟩,⟨⟨Z333,(R u85 Z1487 85),(R u37 (R u21 Z2710 21) 37),Z3979⟩,⟨Z645,(R u106 (R u100 Z1749 100) 106),(R u121 Z2940 121),Z4087⟩,⟨(R u21 (R u1 Z849 1) 21),(R u100 Z2049 100),Z3318,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u21 Z1142 21),(R u106 Z2374 106),Z3825,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1215,(R Z2433 u127 127),Z3884⟩,⟨Z459,Z1540,Z2798,Z4009⟩,⟨Z719,(R u100 Z1848 100),(R u92 Z3091 92),Z4134⟩,⟨Z936,(R (R u106 Z2166 106) u108 108),Z3500,Z936⟩⟩,⟨⟨(R u65 Z130 65),(R u121 Z1271 121),Z2537,Z3942⟩,⟨(R u106 Z503 106),(R u63 Z1563 63),Z2859,Z4030⟩,⟨Z780,Z1905,Z3200,Z4152⟩,⟨(R u92 Z1020 92),(R u44 (R (R (R Z2249 u12 12) u36 36) u42 42) 44),Z3578,(R u92 Z1020 92)⟩⟩,⟨⟨Z284,(R u92 Z1433 92),(R Z2645 u116 116),Z3964⟩,⟨Z556,(R u92 Z1639 92),(R u57 Z2928 57),Z4069⟩,⟨(R u76 Z815 76),(R u101 Z1996 101),Z3304,(R u76 Z815 76)⟩,⟨(R u85 Z1103 85),Z2358,Z3726,(R u85 Z1103 85)⟩⟩,⟨⟨Z346,Z1501,(R u101 (R u85 Z2742 85) 101),Z3984⟩,⟨Z657,(R u100 Z1754 100),(R u121 Z2945 121),Z4092⟩,⟨(R u85 (R u65 Z875 65) 85),(R u100 Z2054 100),Z3325,(R u85 (R u65 Z875 65) 85)⟩,⟨(R u85 Z1158 85),Z2387,Z3835,(R u85 Z1158 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)

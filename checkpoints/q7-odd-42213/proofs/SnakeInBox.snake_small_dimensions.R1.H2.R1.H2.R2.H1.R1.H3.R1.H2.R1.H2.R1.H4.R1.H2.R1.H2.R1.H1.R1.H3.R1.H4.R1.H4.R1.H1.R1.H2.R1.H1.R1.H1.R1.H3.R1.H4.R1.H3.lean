import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 14228570196) (lf 155653) (lf 155653)) (lf 127005875364007) (lf 15638143175) (lf 140203907735727)) (node (node (lf 11611021453) (lf 15301697636) (lf 11611021453) (lf 11611021453)) (lf 16040452263) (lf 14027432081) (lf 141304358887647)) (node (lf 14429659287) (lf 855785096552530086) (lf 68725718556749) (lf 3211583)) (node (lf 999903581216882830) (lf 140200686117047) (lf 130307497435301) (lf 15771828248))) (node (node (node (lf 4630585349) (lf 15436611648) (lf 4630585349) (lf 4630585349)) (lf 101716705222823) (lf 12175328519692063703106) (lf 141303419363505)) (node (node (lf 7674566190327676371080) (lf 17047617648) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 91882494649641645491191824) (lf 1744981) (lf 141304224686305)) (node (lf 17593863946248) (lf 864792845495992472) (lf 16980353237) (lf 3260753)) (node (lf 10805780625) (lf 35738154827808) (lf 7584161893) (lf 14228414548))) (node (node (node (lf 2617434119) (lf 1597547) (lf 2617434119) (lf 2617434119)) (lf 1433773) (lf 14832771277) (lf 1859795)) (node (lf 1220629) (lf 8855301943827497320616) (lf 122610110881943) (lf 3318163)) (node (lf 14698373275) (lf 68723570860085) (lf 17114587355) (lf 83572547584016)) (node (lf 1351717) (lf 1630403) (lf 909419) (lf 2080803))) (node (node (node (lf 9731907719) (lf 15034138720) (lf 9731907719) (lf 9731907719)) (lf 11611185293) (lf 13893165199) (lf 2072701)) (node (lf 12147957909) (lf 32988905898004) (lf 15101272217) (lf 3260711)) (node (lf 990895282853200012) (lf 12953559213) (lf 9445746397716005191888) (lf 138548129792016)) (node (lf 125906229502117) (lf 125907840311429) (lf 139104396091597) (lf 12215287860)))) (node (node (node (node (lf 1106053) (lf 1884342) (lf 1106053) (lf 1106053)) (lf 8486285992611741450374) (lf 14027366537) (lf 9372026984762366017742)) (node (node (lf 13758734477) (lf 17047519332) (lf 13758734477) (lf 13758734477)) (lf 8781505959783715618958) (lf 16175079633) (lf 140203773386943)) (node (lf 12282159251) (lf 855784546461073558) (lf 15101305051) (lf 3195205)) (node (lf 53330676293657) (lf 12819325111) (lf 8707908163813707907236) (lf 11274616867))) (node (node (node (lf 11074084997) (lf 138551351017536) (lf 11074084997) (lf 11074084997)) (lf 6789194545579406164104) (lf 1925325) (lf 9445818464107210014896)) (node (lf 7674638256168252833928) (lf 106114751783057) (lf 5704810516) (lf 1157564759124345056)) (node (lf 101715631349909) (lf 1531963) (lf 192420910940238) (lf 3162463)) (node (lf 15100813457) (lf 141300197728433) (lf 132506789404901) (lf 15033720928))) (node (node (node (lf 11208351879) (lf 16913031292) (lf 11208351879) (lf 11208351879)) (lf 1532067) (lf 13758931085) (lf 16980549861)) (node (lf 29138736029701) (lf 12282405043) (lf 972895731106496662) (lf 3211529)) (node (lf 12684894363) (lf 68723570810925) (lf 17114587343) (lf 98965710602256)) (node (lf 55528894308389) (lf 55531042086981) (lf 1941613) (lf 105564391079976))) (node (node (node (lf 84122371432581) (lf 1925334) (lf 84122371432581) (lf 84122371432581)) (lf 8707709976289488437388) (lf 1712209) (lf 8389361724)) (node (lf 117110136316053) (lf 6936804533563976614036) (lf 14832853147) (lf 3195179)) (node (lf 10805764239) (lf 139100905971885) (lf 9445746397715736690848) (lf 92369177608216)) (node (lf 8412526040113757855906) (lf 15503843527) (lf 139104127590573) (lf 116560312827956)))) (node (node (node (node (lf 1204359) (lf 16912924796) (lf 1204359) (lf 1204359)) (lf 468400752277372964) (lf 1044949476048404616) (lf 1974385)) (node (node (lf 113809185431687) (lf 2080998) (lf 113809185431687) (lf 113809185431687)) (lf 62126769446959) (lf 8855446076609906966672) (lf 1153061708313116862)) (node (lf 14429642887) (lf 106115288719529) (lf 123709890928845) (lf 3342661)) (node (lf 1581217) (lf 140200551833775) (lf 131407277777063) (lf 1490979))) (node (node (node (lf 13221601413) (lf 1753155) (lf 13221601413) (lf 13221601413)) (lf 8560118009301034123400) (lf 1053962173398220994) (lf 9445818463007429755056)) (node (lf 10403094675) (lf 97318390276241) (lf 121510599237781) (lf 1157563658807279808)) (node (lf 7969822190145161576596) (lf 12819325083) (lf 123710025162959) (lf 3195245)) (node (lf 123708011454609) (lf 9445602264933595545776) (lf 132506789404841) (lf 1884323))) (node (node (node (lf 7305658333200028598407) (lf 123159530176596) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4094042157) (lf 6376005711) (lf 16443547829)) (node (lf 10182981059645083369476) (lf 12282388627) (lf 14564384981) (lf 3277077)) (node (lf 14832328845) (lf 12953559227) (lf 53332622934048) (lf 13087408144)) (node (lf 88255274414894044026257412) (lf 14295867589) (lf 68726792429645) (lf 14362673192))) (node (node (node (lf 10268778629) (lf 125359358771296) (lf 10268778629) (lf 10268778629)) (lf 7449468967) (lf 12396716465226540220432) (lf 139104127525053)) (node (lf 117110136283269) (lf 9002857884217955877012) (lf 9224371956933029675162) (lf 3326251)) (node (lf 10403111055) (lf 174826644299834) (lf 57731139018789) (lf 10201096216)) (node (lf 1368103) (lf 15503777927) (lf 9298240007368015970476) (lf 15436513332)))) (node (node (node (node (lf 1597587) (lf 116561118134336) (lf 1597587) (lf 1597587)) (lf 97318121824421) (lf 647245) (lf 508967238012370992)) (node (node (lf 927837190414786694) (lf 16913358972) (lf 927837190414786694) (lf 927837190414786694)) (lf 35737416572945) (lf 14698602707) (lf 141304359002305)) (node (lf 13745439023113) (lf 106115288703129) (lf 15101305037) (lf 3293515)) (node (lf 15100813465) (lf 35738221944865) (lf 1044962122311188646) (lf 1597475))) (node (node (node (lf 7231862348606289805445) (lf 15301640259) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 483373) (lf 6241755205) (lf 2007219)) (node (lf 12013723795) (lf 132503030833297) (lf 9002984002601856041108) (lf 3227907)) (node (lf 1269907) (lf 9224227824150620029082) (lf 15101321423) (lf 3342703)) (node (lf 1351843) (lf 9445602263833815416992) (lf 15638241449) (lf 16107044899))) (node (node (node (lf 22541666230281) (lf 15772319828) (lf 22541666230281) (lf 22541666230281)) (lf 12685025453) (lf 14966989007) (lf 16980598971)) (node (lf 12147925139) (lf 33538661720085) (lf 14564384921) (lf 3227941)) (node (lf 14832279693) (lf 16980091067) (lf 123710025113761) (lf 125353990062096)) (node (lf 99517145063557) (lf 14295801989) (lf 110016824868412175078228012) (lf 11275165736))) (node (node (node (lf 11342651529) (lf 131956428636256) (lf 11342651529) (lf 11342651529)) (lf 11879702671) (lf 132506252353743) (lf 9445872513899808129212)) (node (lf 100615582834835) (lf 105015777091735) (lf 68725718605909) (lf 3277117)) (node (lf 999887088542466190) (lf 12953575611) (lf 57181383196708) (lf 123155503644696)) (node (lf 100616656707719) (lf 8486466157489704943750) (lf 140203907735783) (lf 17047126068))))) (node (node (node (node (node (lf 286725) (lf 1753270) (lf 286725) (lf 286725)) (lf 127005875298439) (lf 14564253833) (lf 140203773452495)) (node (node (lf 13758505101) (lf 15772450916) (lf 13758505101) (lf 13758505101)) (lf 12819226767) (lf 132506252353741) (lf 141304358887615)) (node (lf 100615582834823) (lf 855785096552530070) (lf 12839492372788973043788) (lf 3277119)) (node (lf 1318945) (lf 12953575599) (lf 134705543946405) (lf 131951596797976))) (node (node (node (lf 4630683653) (lf 12885778496) (lf 4630683653) (lf 4630683653)) (lf 128104984289447) (lf 1695949) (lf 141303419347121)) (node (node (lf 7674638247921714299016) (lf 17047715964) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 106114751783081) (lf 51132995510293) (lf 141304224686273)) (node (lf 17593863929864) (lf 833265998702641304) (lf 16980353229) (lf 3293521)) (node (lf 12953329817) (lf 106115691421873) (lf 62129454227497) (lf 1753123))) (node (node (node (lf 10134560903) (lf 16107044931) (lf 10134560903) (lf 10134560903)) (lf 1532077) (lf 15906513101) (lf 1859763)) (node (lf 29138736029715) (lf 8855234388183685070992) (lf 122609976533143) (lf 3326211)) (node (lf 14698373275) (lf 35738221977645) (lf 140202699579599) (lf 9663963152)) (node (lf 29140078370853) (lf 1728707) (lf 1941739) (lf 2080931))) (node (node (node (lf 92919001325703) (lf 15302574180) (lf 92919001325703) (lf 92919001325703)) (lf 15906218149) (lf 16040845519) (lf 68726792364093)) (node (lf 14295441557) (lf 103916265447589) (lf 6376104027) (lf 3309863)) (node (lf 990895282450497676) (lf 139101174472877) (lf 8302034753247350751392) (lf 17046831120)) (node (lf 125905692565637) (lf 125908377182341) (lf 139104396091565) (lf 105565196386356)))) (node (node (node (node (lf 1204357) (lf 1491051) (lf 1204357) (lf 1204357)) (lf 1384489) (lf 14564237449) (lf 8855513644349823500462)) (node (node (lf 918828891648401540) (lf 1884267) (lf 918828891648401540) (lf 918828891648401540)) (lf 1450033) (lf 15101206673) (lf 1153061709118554334)) (node (lf 14429642899) (lf 106115288719541) (lf 139103053766869) (lf 3227973)) (node (lf 53330676293649) (lf 140200551866551) (lf 9003056068993060733092) (lf 11275624488))) (node (node (node (lf 13221568645) (lf 17047224384) (lf 13221568645) (lf 13221568645)) (lf 8560118009301034123428) (lf 1695939) (lf 8892402629997261095088)) (node (lf 1204243) (lf 132504104607919) (lf 50583239688212) (lf 1157564759124345024)) (node (lf 101715094446217) (lf 4228358203) (lf 123710025195735) (lf 3211615)) (node (lf 15101075617) (lf 141300197695665) (lf 15638257893) (lf 15301640227))) (node (node (node (lf 11208417415) (lf 2080835) (lf 11208417415) (lf 11208417415)) (lf 1053944579064430754) (lf 15906611405) (lf 16980549845)) (node (lf 46730922074117) (lf 12550840499) (lf 999917878962077846) (lf 3293449)) (node (lf 14832378011) (lf 11658630518499585720364) (lf 1843297) (lf 12214992912)) (node (lf 55528088969221) (lf 55531042021381) (lf 68727060930661) (lf 11274838056))) (node (node (node (lf 92918464454789) (lf 16107880560) (lf 92918464454789) (lf 92918464454789)) (lf 1433647) (lf 62128917192783) (lf 68726725247036)) (node (lf 12147925125) (lf 9002857885867424759972) (lf 16846151899) (lf 3244331)) (node (lf 12819112087) (lf 16980091061) (lf 9445746396616225063072) (lf 98966247473176)) (node (lf 8412490009117514285188) (lf 13893165191) (lf 130307497500845) (lf 14362771508)))) (node (node (node (node (lf 1335431) (lf 2080950) (lf 1335431) (lf 1335431)) (lf 468396903785332744) (lf 1044953874094915720) (lf 62129722499121)) (node (node (lf 11745239183) (lf 16107044971) (lf 11745239183) (lf 11745239183)) (lf 35737416605737) (lf 14430150867) (lf 1148555359906676926)) (node (lf 14429905047) (lf 106115288719513) (lf 139103322218709) (lf 3162443)) (node (lf 1843361) (lf 17114325175) (lf 131407143297191) (lf 1491107))) (node (node (node (lf 11074183301) (lf 1753283) (lf 11074183301) (lf 11074183301)) (lf 8560118009301034107016) (lf 5436448837) (lf 2056437)) (node (lf 12013707411) (lf 132503030833321) (lf 9003002018649834406084) (lf 3162371)) (node (lf 7969822186296669536392) (lf 16845889723) (lf 140202833862871) (lf 3309933)) (node (lf 1335331) (lf 9445602264933595545760) (lf 15638257833) (lf 1925155))) (node (node (node (lf 1122313) (lf 125358553464916) (lf 1122313) (lf 1122313)) (lf 7315267629) (lf 7449747535) (lf 16443416757)) (node (lf 10268876947) (lf 12550824083) (lf 119311441764505) (lf 3227927)) (node (lf 14832607387) (lf 139101174472891) (lf 53332622835744) (lf 116557896908816)) (node (lf 99517413531813) (lf 15369609413) (lf 68726792429613) (lf 123156577386536))) (node (node (node (lf 11342520453) (lf 15436873824) (lf 11342520453) (lf 11342520453)) (lf 7449600047) (lf 15101206735) (lf 9445872513900345131228)) (node (lf 1237015) (lf 9002857885867424645268) (lf 1810525) (lf 3309873)) (node (lf 12819062927) (lf 174826644299822) (lf 59930162274341) (lf 13087473688)) (node (lf 1324083581831888902) (lf 127008023109831) (lf 9298226494919463764140) (lf 12080472116)))) (node (node (node (node (lf 873787397950718084) (lf 14362869824) (lf 873787397950718084) (lf 873787397950718084)) (lf 101716168335525) (lf 745549) (lf 508966138500743216)) (node (node (lf 44533509398541) (lf 2080875) (lf 44533509398541) (lf 44533509398541)) (lf 62126769446953) (lf 14430134419) (lf 141304358904033)) (node (lf 18143619751945) (lf 101716973658265) (lf 16980386013) (lf 3342667)) (node (lf 12953329809) (lf 35738289143856) (lf 1071984270166769830) (lf 1335363))) (node (node (node (lf 1105927) (lf 15302418532) (lf 1105927) (lf 1105927)) (lf 876589) (lf 7315497029) (lf 2056419)) (node (lf 14161207443) (lf 106114751733905) (lf 9003002017000365523092) (lf 3252619)) (node (lf 1532059) (lf 1548349) (lf 17114603743) (lf 3252619)) (node (lf 1368227) (lf 1597507) (lf 16175145129) (lf 16107462768))) (node (node (node (lf 9739988966106397196292) (lf 131955623329876) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 11879686285) (lf 16040730831) (lf 17114816731)) (node (lf 14295408787) (lf 4026966052) (lf 15101272277) (lf 3309861)) (node (lf 846764701211852940) (lf 106115557138605) (lf 141302345474265) (lf 15436218384)) (node (lf 125906229469349) (lf 15369543813) (lf 139104396091621) (lf 131952670539816))) (node (node (node (lf 9731940485) (lf 138553498501216) (lf 9731940485) (lf 9731940485)) (lf 16040468655) (lf 123709085573265) (lf 9335178535360133824700)) (node (lf 118207768879251) (lf 101717107859607) (lf 53332555767885) (lf 3309885)) (node (lf 999903581619568790) (lf 140200686117051) (lf 59380406452260) (lf 125354526933016)) (node (lf 127005875314855) (lf 14564253893) (lf 132507192058063) (lf 12886392896))))) (node (node (node (node (node (lf 286727) (lf 15033876576) (lf 286727) (lf 286727)) (lf 6715398561535624495238) (lf 15637995657) (lf 140203773452463)) (node (node (lf 11610988677) (lf 131956697071716) (lf 11610988677) (lf 11610988677)) (lf 16040583343) (lf 123709085556881) (lf 141304358756543)) (node (lf 118207768879239) (lf 828762948696850582) (lf 123709890978005) (lf 3350935)) (node (lf 35736342700049) (lf 140200686117039) (lf 9003074085041039229124) (lf 138548666662936))) (node (node (node (lf 2508919334607006007301) (lf 15772155968) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 101716705222821) (lf 1679555) (lf 141303419314353)) (node (lf 7674638256168252850316) (lf 97318524493969) (lf 6174711876) (lf 141304224555201)) (node (lf 101715094462601) (lf 864792845495894168) (lf 9298167940976811344076) (lf 3277149)) (node (lf 15100813465) (lf 106115557171377) (lf 7047258153) (lf 1753251))) (node (node (node (lf 11208302727) (lf 16107724912) (lf 11208302727) (lf 11208302727)) (lf 1925293) (lf 14832738501) (lf 1728691)) (node (lf 46730922074131) (lf 8855301943827497287824) (lf 999917878962176198) (lf 3350935)) (node (lf 10805797013) (lf 68723839311925) (lf 14967038159) (lf 10939924496)) (node (lf 55528357437477) (lf 1859779) (lf 1958123) (lf 98967321215016))) (node (node (node (lf 10268778631) (lf 1884374) (lf 10268778631) (lf 10268778631)) (lf 15906349229) (lf 16040714383) (lf 8389492828)) (node (lf 99516071190661) (lf 101716973625493) (lf 14967087323) (lf 3326247)) (node (lf 990895282853150860) (lf 16980123837) (lf 9445746397716005191840) (lf 10200834072)) (node (lf 125906229436549) (lf 8412670172895966150788) (lf 132507057627309) (lf 12080144436)))) (node (node (node (node (lf 1335429) (lf 1925302) (lf 1335429) (lf 1335429)) (lf 26940786663433) (lf 1044953874766020804) (lf 9372026984762365821102)) (node (node (lf 9731956871) (lf 16108011632) (lf 9731956871) (lf 9731956871)) (lf 35737416622121) (lf 16174948497) (lf 1153061709118554302)) (node (lf 118209782145171) (lf 101717107974313) (lf 14832853205) (lf 3260741)) (node (lf 1319065) (lf 17114325179) (lf 9003074083391570215076) (lf 12080021539))) (node (node (node (lf 10000375941) (lf 14227767363) (lf 10000375941) (lf 10000375941)) (lf 8560081976655523119240) (lf 1794255) (lf 9445818464107209818288)) (node (lf 1543675923) (lf 132503030849681) (lf 121510599237843) (lf 1157564759124213952)) (node (lf 6789122479188201341064) (lf 12819341499) (lf 140202833862875) (lf 3318163)) (node (lf 106113677861009) (lf 141300197695649) (lf 128108608659625) (lf 15302156388))) (node (node (node (lf 13355901063) (lf 2080963) (lf 13355901063) (lf 13355901063)) (lf 1417261) (lf 15906480269) (lf 16980549813)) (node (lf 46732801155093) (lf 12148170899) (lf 999917328870719638) (lf 3326217)) (node (lf 12684845205) (lf 11658900734477227950124) (lf 53332555735073) (lf 105562780467216)) (node (lf 55528894275589) (lf 11953868503918561476612) (lf 62129722662989) (lf 13087604776))) (node (node (node (lf 9731907717) (lf 16913186940) (lf 9731907717) (lf 9731907717)) (lf 4228259887) (lf 62128917192781) (lf 68726725247036)) (node (lf 14295408773) (lf 9002857885867424759956) (lf 14967070875) (lf 3260715)) (node (lf 14966595735) (lf 16980091053) (lf 15504023779) (lf 12215058456)) (node (lf 8412526037914533249156) (lf 15503909063) (lf 139104127393965) (lf 123157382692916)))) (node (node (node (node (lf 1597575) (lf 12885450816) (lf 1597575) (lf 1597575)) (lf 468400752277372936) (lf 1044953874766020744) (lf 508967238281003088)) (node (node (lf 13892722831) (lf 16108052592) (lf 13892722831) (lf 13892722831)) (lf 62125695672361) (lf 14698586323) (lf 141304359002353)) (node (lf 118209782145159) (lf 101717107875993) (lf 15101305045) (lf 3195211)) (node (lf 10805780625) (lf 17114325167) (lf 1071984270166999238) (lf 12885426211))) (node (node (node (lf 13221666949) (lf 15033172035) (lf 13221666949) (lf 13221666949)) (lf 385069) (lf 6241787981) (lf 2007267)) (node (lf 14161191059) (lf 106114751766673) (lf 8117540287063797563540) (lf 3187075)) (node (lf 7969822190145161576584) (lf 12550824091) (lf 15101321431) (lf 3342701)) (node (lf 303139) (lf 9445602264933595480224) (lf 16175145189) (lf 1335403))) (node (node (node (lf 22541666164743) (lf 15436775508) (lf 22541666164743) (lf 22541666164743)) (lf 7315365933) (lf 7449862223) (lf 17114833147)) (node (lf 99516071190675) (lf 6863008549520194945170) (lf 15101272279) (lf 3277079)) (node (lf 14832377997) (lf 12685107381) (lf 53332488618016) (lf 14362476560)) (node (lf 95119098552453) (lf 13758931077) (lf 110016382146554406048989228) (lf 125355600674856))) (node (node (node (lf 10268844169) (lf 15033262176) (lf 10268844169) (lf 10268844169)) (lf 11879702695) (lf 16174948559) (lf 9445872513900345131196)) (node (lf 152833659912198) (lf 101717107957927) (lf 53332555817045) (lf 3178813)) (node (lf 14966841499) (lf 174826577149998) (lf 59380608049220) (lf 116558433779736)) (node (lf 100617059377319) (lf 118211393151111) (lf 1957999) (lf 131953475846196)))) (node (node (node (node (lf 1089541) (lf 123158187999296) (lf 1089541) (lf 1089541)) (lf 92919941079177) (lf 745551) (lf 141303419363565)) (node (node (lf 97316511015053) (lf 2081003) (lf 97316511015053) (lf 97316511015053)) (lf 62125695639569) (lf 14698569875) (lf 141304358904001)) (node (lf 17593863946260) (lf 106115288604825) (lf 139103053717709) (lf 3211601)) (node (lf 15100813457) (lf 35738289143840) (lf 1071983720075411622) (lf 1597603))) (node (node (node (lf 1543577607) (lf 1884227) (lf 1543577607) (lf 1543577607)) (lf 483375) (lf 7315628109) (lf 2056403)) (node (lf 14161240211) (lf 132504104607913) (lf 9003002018649834291348) (lf 3260675)) (node (lf 1794203) (lf 35738222026805) (lf 140202699612375) (lf 3187075)) (node (lf 1466531) (lf 565315) (lf 1080992019110461608) (lf 16912449571))) (node (node (node (lf 9740061023700435124228) (lf 138552693194836) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 15906250925) (lf 14966972615) (lf 17114816699)) (node (lf 117110136283283) (lf 4026966036) (lf 123709622493337) (lf 3326245)) (node (lf 990879889287708812) (lf 12953559221) (lf 141302345441489) (lf 9664552976)) (node (lf 125905424130181) (lf 125908377247941) (lf 132507057823949) (lf 138549740404776))) (node (node (node (lf 95117487743109) (lf 17047486560) (lf 95117487743109) (lf 95117487743109)) (lf 12819226791) (lf 15101206733) (lf 9445872510601273245884)) (node (lf 10268893319) (lf 100617327796375) (lf 68725987057749) (lf 3326269)) (node (lf 999903581619568782) (lf 106115691372719) (lf 486445941139210276) (lf 15436283928)) (node (lf 127004935774343) (lf 13356277897) (lf 132507192058031) (lf 1491011))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15302312036) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8486322024707362447522) (lf 14564335813) (lf 140203773255855)) (node (node (lf 13758472325) (lf 138553766936676) (lf 13758472325) (lf 13758472325)) (lf 16040452239) (lf 132505178579089) (lf 140204578824383)) (node (lf 118209782161559) (lf 855785096552431766) (lf 139103322218715) (lf 3178821)) (node (lf 53328528744465) (lf 17114341567) (lf 9003074085041039229092) (lf 17046896664))) (node (node (node (lf 10000343173) (lf 131954281152576) (lf 10000343173) (lf 10000343173)) (lf 97318121808009) (lf 1794253) (lf 9445818464107210014928)) (node (lf 7674638256168252850312) (lf 132503030849705) (lf 6174711828) (lf 141303419248833)) (node (lf 88520954912905) (lf 864792845361676440) (lf 1826911) (lf 3293533)) (node (lf 12953329809) (lf 141300197728441) (lf 7584161833) (lf 15033172003))) (node (node (node (lf 13355786375) (lf 16912449603) (lf 13355786375) (lf 13355786375)) (lf 1532079) (lf 15906480325) (lf 1126034062429536434)) (node (lf 46732801122323) (lf 8855301943827363070096) (lf 999917878962176150) (lf 3178761)) (node (lf 10805797005) (lf 68723839311917) (lf 17114587351) (lf 92368640737296)) (node (lf 29139809902597) (lf 1613893) (lf 2056427) (lf 12215189544))) (node (node (node (lf 11342520455) (lf 1753195) (lf 11342520455) (lf 11342520455)) (lf 15906218125) (lf 8781650092566125265038) (lf 8389492796)) (node (lf 117108257235077) (lf 134702591025317) (lf 16846135515) (lf 3162411)) (node (lf 14966595739) (lf 12685058221) (lf 9445746397716005126304) (lf 10939990040)) (node (lf 6641602578041397330052) (lf 14430101703) (lf 139104127590605) (lf 13087703092)))) (node (node (node (node (lf 1597573) (lf 16107618416) (lf 1597573) (lf 1597573)) (lf 26940786647049) (lf 972891882010476680) (lf 9372022478413690945710)) (node (node (lf 96216999387271) (lf 16913318012) (lf 96216999387271) (lf 96216999387271)) (lf 62125695688745) (lf 132506252353681) (lf 1153061709118423230)) (node (lf 12282159239) (lf 101717107974297) (lf 16980353243) (lf 3293509)) (node (lf 1319057) (lf 12819292335) (lf 9003074085041038983332) (lf 12080930868))) (node (node (node (lf 11074117765) (lf 14228676692) (lf 11074117765) (lf 11074117765)) (lf 8560118005452542083208) (lf 1794243) (lf 9445818464106941382832)) (node (lf 10134659219) (lf 106114751766697) (lf 119311307530389) (lf 1157564758318907584)) (node (lf 7969714099905612644488) (lf 16845873339) (lf 15101321435) (lf 3178861)) (node (lf 123708011454617) (lf 7121298999747529801888) (lf 16175145191) (lf 1884195))) (node (node (node (lf 13356032135) (lf 14363033684) (lf 13356032135) (lf 13356032135)) (lf 3288703013) (lf 8707854109071898083468) (lf 16443547861)) (node (lf 46732801122309) (lf 12550856883) (lf 123709622509781) (lf 3178773)) (node (lf 14832328853) (lf 106115557187765) (lf 53332622934096) (lf 9664225296)) (node (lf 88255274378863047984037892) (lf 11953940561512599404548) (lf 62129722662957) (lf 116559507521576))) (node (node (node (lf 92919001325701) (lf 2080982) (lf 92919001325701) (lf 92919001325701)) (lf 4228243495) (lf 62128917192721) (lf 141304224768189)) (node (lf 14295670933) (lf 9002839869819446395028) (lf 14698569883) (lf 3309867)) (node (lf 14966841505) (lf 1564735) (lf 1876069) (lf 105563317338136)) (node (lf 8412526040113556504708) (lf 14430036103) (lf 8855504637150434525356) (lf 125356405981236)))) (node (node (node (node (lf 1335443) (lf 13087801408) (lf 1335443) (lf 1335443)) (lf 468400752277356552) (lf 1044953874766004360) (lf 508967238281003056)) (node (node (lf 13892968591) (lf 16912449643) (lf 13892968591) (lf 13892968591)) (lf 62126769446957) (lf 14295916691) (lf 141304359002337)) (node (lf 1253401) (lf 106115288703145) (lf 139103322218701) (lf 3244363)) (node (lf 12953329817) (lf 1581121) (lf 1071984270166999206) (lf 12886237248))) (node (node (node (lf 13221798021) (lf 15033983072) (lf 13221798021) (lf 13221798021)) (lf 368675) (lf 7315529805) (lf 2007251)) (node (lf 10403111059) (lf 132504104607917) (lf 9003002018649834406036) (lf 3195139)) (node (lf 7969822190145161560200) (lf 16845856923) (lf 140202833862863) (lf 3285391)) (node (lf 319523) (lf 9445602264933327044768) (lf 132506789388457) (lf 1925283))) (node (node (node (lf 22541666164741) (lf 14227955796) (lf 22541666164741) (lf 22541666164741)) (lf 11879686309) (lf 14027448519) (lf 16980599003)) (node (lf 117108257235091) (lf 1482805) (lf 123709622509721) (lf 3293463)) (node (lf 14832607393) (lf 139100906021045) (lf 123710025212065) (lf 123154966773776)) (node (lf 125905692598437) (lf 15369674949) (lf 110016824881924623630434348) (lf 15436415016))) (node (node (node (lf 11342585993) (lf 15772418144) (lf 11342585993) (lf 11342585993)) (lf 12819243183) (lf 14027448465) (lf 9445872513900345000124)) (node (lf 10268893331) (lf 105015777091751) (lf 68725987057755) (lf 3195197)) (node (lf 855771900466610318) (lf 106115691405495) (lf 59380608049188) (lf 14362542104)) (node (lf 127005338443943) (lf 127008023044231) (lf 1648378493627121710) (lf 138550545711156)))) (node (node (node (node (lf 2483101701) (lf 125357211287616) (lf 2483101701) (lf 2483101701)) (lf 128104447402149) (lf 876623) (lf 132507192107185)) (node (node (lf 6493974569610265067656) (lf 138554572243056) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 62126769446929) (lf 8043744303020015894674) (lf 141304358772929)) (node (lf 13745371906056) (lf 864792845495992488) (lf 14832804045) (lf 3244369)) (node (lf 15101075617) (lf 35738289045536) (lf 1908841) (lf 14227767331))) (node (node (node (lf 2617319431) (lf 1925187) (lf 2617319431) (lf 2617319431)) (lf 10994736881380318609442) (lf 14027432133) (lf 2056371)) (node (lf 7748434236364146507923) (lf 132504104607889) (lf 122610110881991) (lf 3293443)) (node (lf 14698111123) (lf 68723839311931) (lf 14967070935) (lf 3219847)) (node (lf 1859747) (lf 1614019) (lf 893035) (lf 16912769148))) (node (node (node (lf 84122371432583) (lf 17047388244) (lf 84122371432583) (lf 84122371432583)) (lf 12684992677) (lf 16040714439) (lf 16846119099)) (node (lf 10268876933) (lf 3557064724) (lf 14564368537) (lf 3211559)) (node (lf 990895282853200020) (lf 139101174472885) (lf 141302345441441) (lf 131951059927056)) (node (lf 99517413499013) (lf 117111747289221) (lf 132507057823917) (lf 17047027752))) (node (node (node (lf 112709673787525) (lf 15436906596) (lf 112709673787525) (lf 112709673787525)) (lf 11745419407) (lf 16174948557) (lf 141304358985967)) (node (lf 12282175639) (lf 105015642742935) (lf 68725987057741) (lf 3162431)) (node (lf 999903581619536014) (lf 12953575607) (lf 130307497681061) (lf 10201423896)) (node (lf 100617059360903) (lf 14564335815) (lf 140203907735759) (lf 1597622))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbca452c0cd0239 0xd9c174c2e90c72 0xc0a453c0eb03be 0x76417448a98592) (w 0xe1412548ab81d6 0x16cc208437b86f6 0x22e224808a915b 0x112633e86330cf1)) (q (w 0xbb233cc0cd05b9 0x131233ec35d0632 0xa0418448af8a86 0xdb412583910d1a) (w 0x163a458c44906b2 0x165a2c4c5890c6a 0x18f4345458f8c86 0x12f431b84b49167))) (q (q (w 0x12f631e84b6896b 0x22d632586550ce5 0x56a45bc101098d 0x6a45cc13901b2) (w 0x132a45dc0f701fa 0x12e245ec53107ce 0x1b82078c0f107b2 0x66409a46e18e6e)) (q (w 0xde41c1824a917f 0x23060cb81348707 0x230e32a86990ced 0x19da462c73f0e29) (w 0x193446148c78caa 0x1a7c2b248c986be 0x4ba465c19f0a76 0x136443048cd8332)))) (q (q (q (w 0xfbc02848cf89c2 0x234e1c9830691a3 0x161246ac3930605 0xc543fd48d78b72) (w 0xc743e348d98f92 0x236646c831d8626 0x1db43b483110edd 0x7ec2cc48d991b2)) (q (w 0x166246ec3ed11b7 0xfb426448df87da 0x238e1e884b291c3 0x132a472c6550ce9) (w 0x23a62a388e787de 0x231a475c53311cd 0x63409648ed8d2e 0x23c6157824a91df))) (q (q (w 0x15aa479c3d10969 0xdbc1cf48f58912 0x23e62e4867a91ef 0x151c26548fb89e6) (w 0x1b0636086d691fb 0x1b5e31c863f0ce9 0x1084377872d0e31 0x18041254719847e)) (q (w 0x7e418248ff8b8a 0x240e16682ec9203 0xc0a482c3ef0035 0xd7c33b490786de) (w 0x1b1437849098c9a 0x7e418346f1847e 0xe041d9490b86fe 0xdac3268676921b))))) (q (q (q (q (w 0x244632c824a921f 0x1b4a45bc547116d 0x38c3f446d38e76 0x192c25b491381c2) (w 0xb2417649158a42 0xc543f049178ca6 0xc3c3e349198f8a 0x105218dc9190636)) (q (w 0x92a48cc413087e 0x1784224491b84ae 0x132248fc523123b 0x36c25a492187de) (w 0x2fa491c3d10a3e 0x249e16889258272 0x166a494c2d10035 0xdac176492b83f6))) (q (q (w 0x24be0fa8306925b 0xc0a1c5c38b0495 0xf04482493186fe 0x21840d7881a920b) (w 0x24d62e484489267 0x132a49bc52b11cd 0x191418249398a6a 0x24f632b84f09277)) (q (w 0x8fa49fc0b102ed 0x7f411846ef8dde 0x146c48749418b66 0x251622f860e9287) (w 0x7ec1f889290609 0x251e31c86729253 0x4fc27848b19162 0xaf41db4949893a)))) (q (q (q (w 0x1e9441988ba9297 0xc143c948bb8202 0x24b24a6c1bb037a 0xee2496c2c90c9a) (w 0x23ca4a7c1a306ca 0x1d409749518a3e 0x11a4029841692a7 0x255e03a813492ab)) (q (w 0x4da4acc29f0741 0xf5c2c5495b81be 0x257e32f864692bb 0x1a2a4b0c1c10421) (w 0x98c2f849638caa 0x8ca4b2c5850b16 0x259e2f8825d04c6 0x25a61ab83690495))) (q (q (w 0x1c5a4b5c63f0d25 0x143c27847178e76 0x179c2c2496d827a 0xb4c32c864692df) (w 0xd641b6824a92e3 0x1b0e36286c286b3 0x92a362c2cd017d 0xbbc176838904be)) (q (w 0x191a4b9c2c91152 0x3644814975859e 0x25de0e482109207 0xb3c12549798b46) (w 0x25f6075892c92f7 0xeca4bfc6570c8d 0x172c407498186ee 0x17942184983900e)))))) (q (q (q (q (q (w 0xf04317862908ae 0x18bc12e8626930b 0x262632e824a930f 0x1a4c5c5c90cc9) (w 0xec235cc6bb0d72 0xed235dc27d04ea 0x17ca4c6c27d04ea 0x263e314862f0886)) (q (w 0x4824c8c13b02f5 0x12644af499380b2 0x265e1a28668932b 0x19924ccc0f30239) (w 0x25ec181499b8876 0x12aa4cec1bb0402 0xb24175499f8182 0x268e0fb824a9343))) (q (q (w 0x1f124d2c13b02c1 0x8fa4d3c7c9132e 0x60c09146eb8dd6 0xd3e1a7824a9353) (w 0xd561b383550495 0x15044d5c13d09e1 0x126c4b849ad8cb6 0x25e614d8978935f)) (q (w 0xbb24d8c18f0151 0x33416f49b384be 0x26de03d8164936b 0x1a4dcc5e90b0d) (w 0x5ea359c6b50d66 0xdfc1d746b58272 0x26262e389889377 0x1a4a4dec1b51369)))) (q (q (q (w 0x149c2a849bf8a82 0x270e0cd83ae9383 0x1a324e2c2cf0671 0x66c3aa49c78caa) (w 0x272e02981209393 0x19924e6c3e30b15 0x6440b249cf8b96 0x274e1c9869293a3)) (q (w 0x57a4eac0c90245 0x20405249d78272 0x276e15c80a493b3 0x191a4eec3e30969) (w 0x24924efc49705a2 0xe34349492581b6 0x1fec0fd87c893c3 0x279603480a093c7))) (q (q (w 0x129a0bcc0b102f1 0x124c26349e78182 0xcdc19a864693d3 0x1084462872a866b) (w 0x1ec4f243378a52 0x231632e89e08e57 0xe824f0c27f0131 0xd6c1a749e58532)) (q (w 0x27ae29a8562869f 0x18a24f6c4570ac5 0xbaa4f7c62f0886 0x97433a863f04ae) (w 0x27ce04b817c93e3 0x92a4fac08102c9 0x96416149f78c0a 0x27e61db83b304f6))))) (q (q (q (q (w 0x27ee24c852b0989 0x27f6086849b0991 0x27fe31685910c61 0x28061c085330d1d) (w 0x280e1a883610495 0x1c22502c53b0d1d 0x281e38e87098e7e 0x90c16581eb05d5)) (q (w 0x13402783049413 0x28360e082e89417 0x165a507c45f0c19 0x9f41044a118ada) (w 0x132418283031416 0xaac1db4a13820e 0xee41be8a02942b 0x280c4c04a17876e))) (q (q (w 0x285c15b82ab0496 0x285e23e856a9303 0x41c4a64a198a2e 0x14c42b44a139426) (w 0x1c44ad4a1b88f2 0x28762e5866692b7 0xe0434685910601 0x28862e5857c943f)) (q (w 0x288e0f880f30609 0x289609a80270261 0xa22513c275076d 0xadc1254a298126) (w 0xecc1dc837706fa 0x28b610083009457 0xce2517c3770495 0xe041804a318276)))) (q (q (q (w 0x27a626789e89467 0x28d6013802905d1 0x812500c69f1401 0x28de13e82ff0096) (w 0x246a51cc5db0ce9 0x11c2cc491b84ee 0xbcc165891a9477 0x12e2179c3b905da)) (q (w 0xac2c54a3d81d2 0x194c2498a3c947f 0x1b0e3618006947b 0x1662520c5330995) (w 0xd3a521c56d0b52 0x289c1804a458556 0x16944424a2786fa 0x80c1824a478b4e))) (q (q (w 0xedc1be834e9493 0x24c0bf4a4b8772 0x293e04680a6949b 0xbba1c5c3910715) (w 0xc02528c65103ca 0xe443468a538502 0x9f41824a558caa 0x105252bc2c91152)) (q (w 0x26cc1774a5987e2 0x296e29984c69367 0x1a4a506c33b1419 0x9d41834a5d8bea) (w 0x29861c588a894bf 0xb02531c02f02c9 0x295c4b94a6584ae 0x299e1c088a892e7))))))) (q (q (q (q (q (q (w 0x25a2534c09508cd 0x1a32535c2c914aa 0xa7442d4a6d9312 0x12404f4a6f8ea6) (w 0x144c25b4a71808a 0x17741e9858494e7 0x29de13d898894eb 0x29e61b183530495)) (q (w 0x271a53dc3c70071 0x1a3253eca7904f6 0x15b42ca4a7f8c7e 0xdf452f83b69503) (w 0x2a0e12e858694bf 0x1a4434786011311 0x108438b870a950b 0x3fc46a4717879e))) (q (q (w 0x29145154a878592 0xadc1dc4a459496 0x18ec2c64a4b86b6 0x1a3a545c6731513) (w 0x2a364c4824b071a 0xbcc31f85c30ce9 0xbce1af83b305da 0x2a3e017826103d5)) (q (w 0x2782018c0310115 0x6ec51b408b8092 0x28de0dc8a8e93c3 0xb52103c1bb040d) (w 0x171430742d5837a 0x18262e286088c1f 0x182a1fcc3c107f1 0xf0c24f460b8b8a)))) (q (q (q (w 0xf961df83e4893f 0x81245ec4d51179 0x6ec10442058376 0x18362e2860c8413) (w 0x17c22f7c5c30bdd 0x170c2f945f18b86 0x7ae0dc81ea8be7 0x7b20f3c1b903cd)) (q (w 0x6e40f741ed8372 0x7a60dc81e883df 0x299a4a2c5c51289 0xc3c5434a678616) (w 0x28f62698a3c950f 0x283a48dc1b91235 0x38433e4a0f8b8a 0x17662df85d88cfb))) (q (q (w 0x17522ebc5bf0bad 0x6dc0f945d58b7e 0xf3e1de83ce83e7 0x17da1e6c3bd0799) (w 0x6d40e745f78b82 0x7460da81d0839f 0x242a475c4d511d5 0x444474490b821e)) (q (w 0x2506033894091d3 0x26e24aec64f12b9 0x68439549b98c92 0x273632789cc8e57) (w 0x27c2545c6491515 0x9144c249f186d2 0x259e2e18966848b 0x24a2124c2491411))))) (q (q (q (q (w 0xea453e49298782 0x22c632a88b08753 0x1a35fc6bf000d 0x1af400346b78d6e) (w 0x1af6373823e800f 0x8fa373c6e9047d 0x1c4c210423f8dda 0x1bb638a84208dd3)) (q (w 0x1bfa210c71b0841 0x1cf439446ff8e7a 0x1af639e86bc8e27 0x1bda374c73d0dd1) (w 0x1cfc39846f78e7e 0x1ade39f86b68e2b 0x1bb2373c73f0dcd 0x1cec36c46ed8e7e))) (q (q (w 0x1c2e39d870a8db3 0x1c82386c7370e19 0x1cdc003471b8e6e 0x8fe39b823e800f) (w 0x1c3a365c72d0d95 0x1cb4391470f8e5a 0x1c8e39687268e43 0x1b7235fc72d0d7d)) (q (w 0x1c1437246dd8e0a 0x1b3638286cc8dcb 0x6a37ec7050df9 0xf0c00d442b8856) (w 0xefe1df801a8787 0x6a382c7990035 0xeec00d47279082 0xf061e0801a8777)))) (q (q (q (w 0x6a1e2c3c50035 0x10bc00d4425884a 0x1ca63e6801a885f 0x6a396c83b0035) (w 0x205c00d4731905e 0x1cee424801a8e6f 0x6a39ec84d0035 0x20cc00d473f908a)) (q (w 0x1f363ff801a8f33 0x6a3b9c7730035 0x1f9c00d47ff906e 0x6e3a8801a8fcf) (w 0x10c200cc0190861 0x3c21847518f3a 0x5600a8430801f 0x1c12218c7b70ea1))) (q (q (w 0x1ed439347058366 0xeee3cd83ba8e4f 0x242a1e2c1bf0789 0x1e2c39447518622) (w 0x1cb63d6872c8e53 0x1cda398c7a10e61 0x1efc39d47378f2e 0x1cf63e1873c8e77)) (q (w 0x1e6239fc7bb0e7d 0x1e4c3e647998f4a 0x1dce3b387728f3b 0x1f9a3dbc7a90ffd) (w 0x1d1400d47cd8f1e 0x1f9e32689f08037 0xea23ffc99d060d 0x72416f43a38746)))))) (q (q (q (q (q (w 0x205e0e482da8753 0xbbc4d9802903d5 0x12241ed8416905f 0x3e41df48338b6a) (w 0x99433b48378206 0x8bc12b81ee9077 0x21060fe85b31282 0x1c62422c38b0605)) (q (w 0x15e42df82530876 0x17e431448498aee 0xa7c1cf484d8b62 0x1fd42d087ee9217) (w 0x22242d088a09283 0x201c2d0880e930b 0x214c2d0885a933b 0x28262d0888c93e3))) (q (q (w 0x29f649d81f90785 0x2622547c3c70ae9 0x1a342cb85df03ee 0x16dc2b685f9109a) (w 0x17e40fd8596909b 0x2a4e2db856d1523 0x29da54ac059042d 0xecc347869104b2)) (q (w 0x29de2a38387076e 0xeda54ac29d1529 0xe8e53c83a3070a 0xecc15482b5145d) (w 0xdf41db4a2f8772 0x28bc53c82a9152f 0x2a661e384ba945f 0x27a1d1c3a30765)))) (q (q (q (w 0xbaa54dc2770506 0x9241658a9d8066 0x1f9c13b824b0493 0xbce17983b90766) (w 0x15523f3ca3702c9 0x9744884a9f88da 0x1a3a488c4490cee 0x17d430b4aa18caa)) (q (w 0x2a8e47289c70b92 0xdbc19d8aa590be 0x62414d839f0742 0x2a9e30889f10c9a) (w 0xbce1af864d05e5 0x1554237819b0ea5 0x98c0f54aa98306 0x18fc17582ed0066))) (q (q (w 0x13cc555c4490cee 0x20641af82f31552 0x1e84326820b154e 0x7c41084aa790b2) (w 0x26841808aa98382 0x1bd41a64aad8592 0x2ab44004aaf8d7a 0xe7c1d0836f0676)) (q (w 0x2ac632681890536 0x926165824905d9 0x2ace15a82a90495 0x28dc10b80530151) (w 0x92a55ac20b0382 0xfb42664ab78102 0x1a6442f4ab98c7a 0x27c45538ab11032))))) (q (q (q (q (w 0x11b42104aa78c22 0x18fc33d4ab188d6 0x20404182f10bde 0x2aee3268165146e) (w 0x200255ec63d0991 0x2a9c40c8abf8616 0x1c36a80f49583 0x12439880ab000f)) (q (w 0x2a40538309005a 0x14c02b805501e6 0xbc40608123023a 0x11a42378753156a) (w 0xa6c0c4882d0f3e 0x186a016c2c906de 0xdd236ac55511f6 0x23ee19586e70e02))) (q (q (w 0x44c33d814f02f5 0x299412e82f10a8e 0xe5c326826b0582 0xb0632a82c906de) (w 0x2b0e2e781c50aed 0x1b5401682c111f6 0xc9435783a10caa 0xe5c0c4829b073e)) (q (w 0x82c2a581171582 0x215c3cf88530c9a 0x213c553861113e2 0xb060c78752805b) (w 0x195414d86d508de 0x60c1d686af1032 0x27c4326854b005a 0x28c2016caa70c22)))) (q (q (q (w 0x2b0632c88fb8596 0x2a9a562c3b51566 0x7145574aa7957e 0xe7c1b78aa4957f) (w 0x2a9c40c81890536 0x18444f8864d005a 0x27c614d83a0805b 0x129a016c36b0059)) (q (w 0x185a2a6c11b0a9a 0x842552c5bf0b82 0x25b2553c1b7036a 0x25b632b853f0932) (w 0xb3424d810b017d 0x2aca563c0d90272 0x2b263a5880d0f26 0x2b2e03d8ac70e59))) (q (q (w 0x2b361d582491565 0x32c0628041000d 0x2a9c0918121042a 0x2b460d3874a959f) (w 0xb34125808f0e79 0x2b4e44e87c30596 0x1cf432b80910029 0xbc40ac80d90cf6)) (q (w 0x20c04085ef15a6 0x2ad405480a700f6 0x2ab2048c89d0c9a 0x24c20acc37f0616) (w 0xb241858aad8226 0x2b5606084a895a7 0x1a6432681591025 0x26ee0c189ba82b3)))))))) (q (q (q (q (q (q (q (w 0x2b2256bc4f50949 0xecc1da830b1582 0x472560c183030e 0x2a82511c2111446) (w 0x2b143b14ad98a8e 0x69c56dc7c3113a 0x15442938aa10ec6 0x24d256ecab109ea)) (q (w 0x2b7e2aa861b09e6 0x212c2ba85c911c9 0xdca570c3bd1072 0x2b6a1b8c371047a) (w 0x204a1b9c64d1546 0x2b04551c37f070e 0x19540d387629583 0x129c27983730cee))) (q (q (w 0x15c02a86c3018a 0x11bc3268add159e 0x2b845518ac115be 0xc2c4d043738c9a) (w 0x2a9c55283729583 0x5662d38159005a 0x17d410a854d0c31 0xe4c184869303e2)) (q (w 0x151c3fd82c90226 0xdce32a81891036 0x844371826f03e5 0x129406285730d7e) (w 0x172433d84f3094e 0x151c349454d8c2e 0x153456ec5f515b7 0x1954567805700aa)))) (q (q (q (w 0xbc2570c36f0c9a 0x2b8e12580eb03be 0x4ec04680930e5a 0x63c563817b02fe) (w 0x201c2a382c90226 0x2b843d688830eb2 0x19541b986d508de 0xbc2570c36f0c9a)) (q (w 0xb24572c0c10382 0x20e43fe84a90af2 0x2b8c39b4ae7877a 0x5fc09d808d0126) (w 0x2b1c164839302f6 0x1fec2a38113031e 0xe7c3cb88250e9a 0x1b54573846f15c2))) (q (q (w 0x2b861b9864d0caa 0x149c37684f50aa1 0x9cc1ba86930e02 0xe4c2a6832b0bea) (w 0x206c401839f0742 0x15c02a8ae110c6 0x11ac2368ae7159e 0x193432a83730daa)) (q (w 0xb45528aa702b2 0x62441543738b4e 0xbc427989e68a9b 0x279e3268a651222) (w 0x21bc08982750611 0xb241b7809113ce 0x1d8c409839f031e 0x14c41587c3113a))))) (q (q (q (q (w 0x11a42378ae7159e 0xdcc357854d15be 0x169c308820b0a96 0xb60ac802d0c9a) (w 0xc2048c4fb153d 0x59425d8abb04ce 0x193429080ef0cf6 0x60c308820b0c7e)) (q (w 0x28dc17841598926 0x193429080ef02ca 0x5660c1820b02b2 0x1d5429080ef1575) (w 0x15361c38aa086e7 0xdca4f3c6990a8e 0x82c0c1818702b2 0x134425b41598c22))) (q (q (w 0x1484570c0ef153f 0xefa571c4930c9a 0x2ba616684c70222 0xbc455a825703d5) (w 0xf642a8852715d2 0x82c25b84b909e6 0xf32575c4d10926 0x2bb62ba85770396)) (q (w 0xbb40e080c11445 0xb241858a239342 0x2bc6571802c95df 0x2aba579c18f0e99) (w 0x63c3aa4af584aa 0x1934511437386e6 0xb440182c902b2 0xdca511caf10b4e)))) (q (q (q (w 0x1abc56f837388de 0xc2c308820b0a96 0x56457888031446 0x1b52511c5a7005a) (w 0x2bc4511865506e6 0x169c308820b02b2 0x12da016c02d0c9a 0x112c33b415981de)) (q (w 0x1b561f388ae86e7 0x1cda471c51d11c5 0x288e00780150032 0x1cf2016c36b0059) (w 0x2b7e44e800f002a 0x2bc603d806d0151 0x2a8257bc6990769 0x1845274af98d32))) (q (q (w 0x2bee27984a6949f 0x2bf6030808d11a1 0xed257fc5c90c29 0xc2c1d74b01870e) (w 0x2c1623b80a89607 0x2c1e03d806d001e 0x2c261f78a7100a1 0x201a585c30b0605)) (q (w 0x26ea586c81f15a6 0x2c0a4ddc8030616 0x2bdc4094b0386fe 0xa2c57bcb031546) (w 0x120403f80a8961f 0x12641e1806d001e 0x8242c984cd0936 0x1a4c046809504fe)))))) (q (q (q (q (q (w 0x151c1c9830902fe 0xf2c012407f8226 0x960e580570196 0x1fec32a82c900fd) (w 0x1d343cb88251056 0xa74145820b161e 0x2b4c3a543cb8536 0x2c4e14e8b118336)) (q (w 0x2c4c14d829d15e5 0x15dc3d543cb8796 0x6445794b13836a 0xf2e1e5802c962b) (w 0x206c1458b031005 0x206c3aa819b0536 0xb414d829d0796 0x1344263402d86d6))) (q (q (w 0x44c2a383cb8926 0x2c5e08a873c9607 0x15d2473c11111cd 0xef441c88470b96) (w 0x2c6e27e85549633 0x2c762e584fd0cc9 0x1aa258fc811100e 0x2c861dc83af0702)) (q (w 0x1ef4591c5cb0aed 0x2c82592c1b50f56 0x152c58f830b1622 0xb4145829d0c22) (w 0xc2c0d38b20963f 0x152c58f8a6f1002 0xd74016828b0c22 0x2c7e2408af094df)))) (q (q (q (w 0x5940ef844b04d1 0x2b2c125800f01d6 0x24c09e813b0e5a 0x5fc0bd808d012a) (w 0x2b2e56388830f5a 0x20a440f8b1d1031 0x29be016829b14de 0x2c32593cad31021)) (q (w 0x154a594cb27163a 0x2ac4210861908aa 0xb45944b2b954a 0x1c1c5764b29872e) (w 0x199427b86e9165b 0x172c30d846b08da 0x2ca442e8853165f 0x29bc552802d1632))) (q (q (w 0x77c01c4b298b4e 0x92c06083c700f6 0x4ec25384a50e76 0x5fc0bd808d0126) (w 0x2b1c089818f00a6 0x149c2378761159e 0x22643df85510aaa 0x2b0c1a64b319022)) (q (w 0x2cc427a8b2b0dfa 0xdbc195809105ae 0x20a40c483a1073e 0x207a561cb19110e) (w 0x29ea598c189163a 0x1294532872d0182 0x27413c808d094e 0x63c0298acb02fe))))) (q (q (q (q (w 0x201c5678ac70226 0x154429386110416 0xcec2aa846f0eb2 0x207c1cf836f0742) (w 0x2b0c27e8b31163a 0x13dc59542799632 0x11b413986f10cca 0x186c30b833f068e)) (q (w 0x172c0c483a1073e 0x9e442e88531032 0x29bc5538aa51652 0x9e62d3802d1632) (w 0x299614d8b271051 0x2b82537c3ed111d 0x13cc53dc4930ca6 0x29942e586651587))) (q (q (w 0x2c1c473872c964f 0x29ec268850d0a3e 0x149c56388830516 0x1d6433286130a9e) (w 0x2b0e5618183053a 0x184e33286130aa9 0x134430984f302b1 0xb45328b271586)) (q (w 0x184e13c84930ca6 0x1cec490c1111241 0x3bc56384b907b2 0x299626884930ca6) (w 0x85c2be80570799 0x2c9e5528b2e9587 0x54594c5450995 0xf64396811107de)))) (q (q (q (w 0x12dc25c850d0a3e 0x2b1c441849309a2 0x2994593865301de 0x2c6413c84a10c26) (w 0x29a13cc5a7005a 0x1e64203840b011e 0xb3425b84bb0496 0x20417886450596)) (q (w 0x69c0b28a3700f6 0x213c32980ef06ba 0x206c33284f309fa 0xa2c14e829b0eaa) (w 0x172c3d288690416 0x2c74593408f90c6 0x9e4431886d011e 0xb601685a71632))) (q (q (w 0x2bc2047c65301e1 0x203c3a5879d091a 0x3c65638ad30222 0x29c213cc3bd0949) (w 0x444165c8d10102 0x1cf41c18061011a 0x1a8c2468af1158a 0x22843e1889d0ec6)) (q (w 0x2392203cac706d6 0xa2c203840b8d32 0x61c0c1864d0b92 0x293c39b440786d6) (w 0x1d342468af1158e 0x60c1458407104e 0x1aca203c1870312 0x48410981b70082))))))) (q (q (q (q (q (q (w 0x16406580c50ae6 0x1c8423884a7094a 0x11442eb872f0e66 0x9e42aa8551086e) (w 0x2bc4527873a8c27 0x227c532cac7091a 0x60c0c384070ec2 0x101e14582530c26)) (q (w 0xe0c030808d0595 0x12345788ac50f3a 0x1d2c40687930d46 0x2b1c1b580f1101e) (w 0x61c0c180f195a6 0xdac0c88af68597 0x178c1bd8aa08c27 0x2c763518af78816))) (q (q (w 0xc92309c28b0c25 0x2c9e17482f10592 0x15409080410425 0x2c9c0e085769657) (w 0xdac30984a70182 0x1934203820b022e 0xe4c5504407805a 0x61c53287608c27)) (q (w 0x6445804a658306 0x228c598c69d165f 0x1fa599c89f06ba 0x44c0c784cd0c7a) (w 0x20444518a6f0592 0x2ccc41482990ec2 0x226453285510a4e 0x82c203889f0f7e)))) (q (q (q (w 0x175a203c28b005a 0x84a374c6e90e5e 0x16fc3744b3380ae 0x2cd61c183b48dd3) (w 0xb2c0c48ae31031 0xb2c532889e8597 0x2c0634e8b008597 0x101c145802d0595)) (q (w 0x2cde1f684c48597 0x2c3a59cc2530bad 0x1a8c2a64b0f86be 0x2c3c0cd875f0ec6) (w 0x641df454d8a4e 0x132c28583ef07ce 0x23c47184b70972 0x20343c9849309a2))) (q (q (w 0xbb2587c64d1002 0x34259dc2c90616 0x2c3a59ec6b30d9e 0x48406080f31676) (w 0xd7c2a680590246 0x153632685510a4e 0x804514c38f1451 0x216442a824b0bfa)) (q (w 0xf2c3a9885b0f42 0x2cfe34a8962961f 0x203c40488130bf2 0x217c34a86129683) (w 0x2d0e08983cb10b6 0x1c2438a8b3915d9 0x2d1622884710e3a 0x2d1421984370ae9))))) (q (q (q (q (w 0x8e0118122968b 0x48440c80f30795 0x15345a280590532 0x149c2aa8407005a) (w 0x203a2a6c2cb0aa2 0x204c4068793163a 0x2d161008968963b 0x22425a3c6951541)) (q (w 0x2d160dd889d168a 0x6ec2e2828112d1 0xec41ad8a849693 0x2d2e34e830b0702) (w 0x2d3608a810d0e75 0x124c26883cb011e 0x2d461008354969f 0x21742938b4f1021))) (q (q (w 0x101c16585510a9a 0x204c580880e8597 0x2a8c1ae83af0616 0x2bc40468736880f) (w 0xe4c563817f091a 0x1d3441587fb0226 0x6240c18407104e 0x149c145854d830e)) (q (w 0x2d4e2df8664969f 0x2d560db81b50425 0x1c8433285d108e1 0x1144150c2a10de6) (w 0x2d5e128866c8de7 0x1c6c23845d38ba6 0x2d66334834b0df2 0x12925adc55508a2)))) (q (q (q (w 0x8f45ad43c98792 0xf242aa85d30de6 0x1bbc39084708de7 0x2d4c334833f16b7) (w 0xcfc3344b5d88a2 0x2d765ae855496bf 0x1ebc2fc85af0c55 0x1f043dc8b130b92)) (q (w 0xa2c379828d16ba 0xf242aa84690ba6 0x15cc59580068de7 0x940628665094a) (w 0x26c091812116aa 0x155413c86f300b2 0x11442e982a0804b 0xf2c400409b8aaa))) (q (q (w 0x114416b8b588543 0x174433246f38aaa 0x26c11e86f28ba3 0x26e5a785d10ba6) (w 0x17442288b5316b5 0x11c211ecb5f0aaa 0x15e41e686f3940e 0xa3411e8003036a)) (q (w 0x174422885d30136 0x217a04dcb4f0aaa 0xf2c2e9c85b1662 0xa641e58818940f) (w 0x19a419d8a0696b3 0x3cc5ac80f30a4e 0x9404d80590242 0xb416b8527169e)))))) (q (q (q (q (q (w 0x20aa04dc2cb0516 0x153420382cb8a8e 0xa2c2a6c1890306 0x2d3e0e08b26940f) (w 0xb404d854d0aa1 0x2d04408409b8516 0x2d6602a80f49683 0x2d6e02b80cb0245)) (q (w 0x2bde326835f15ed 0x1b0a011c0570045 0x72c0918121015a 0xd7c59d46c3841e) (w 0xf2c42f4b5d8c9a 0xe4c2a3868e96c3 0x20ac3fd8b638caa 0x10cc1e64b659052))) (q (q (w 0x2da62a388a296cf 0x22743b1819b1669 0x16bc46f4b358f86 0x18ba5b5c8a11122) (w 0x1b0c5994b6d8bf2 0x1b0e39787350d66 0xc2c326835f1341 0x107420d84709667)) (q (w 0x5400c879c8837 0x13942258543001e 0xd7c46188e5163a 0x1fec409880d0c9a) (w 0x1a8c4074b1d9022 0x1ba25b7c8110ff6 0x21242bb8239087a 0x10e421e857c8473)))) (q (q (q (w 0x1ba60628502887b 0xb24424c1130611 0x2dce2498a9e96e3 0x140c392870d0799) (w 0x1c9625185748e1b 0x178c1c14aed95da 0x2dde31f867696eb 0x19341af8b7985e2)) (q (w 0x2dce3298b7296f7 0x1a644134b7d90ba 0x1a8c4504b7f8d2a 0x228a5bfcb7f1056) (w 0x2dfc44f88290d3a 0x2e0653d881896ff 0x2e0e185835d05d1 0x2dfc58e8ad316c9))) (q (q (w 0x2de63268b78970b 0x2da45c3c5f90d21 0x2e2644f88a3111e 0x1c325c5c65310b9) (w 0xb45c2470d8946 0x19341b582f0970b 0x16bc246862a971b 0x228c3b0888f0bf2)) (q (w 0x17245c68b8f913e 0x2e365a082c90516 0x16bc5c8c3ed0b29 0x2d0c5be4b938bf2) (w 0x13cc5a08b8d0e4a 0xe4c5c447258182 0x2ce45764b439146 0x11c438e87090e2a))))) (q (q (q (q (w 0x204c34a880e8e13 0x2d145a48ada95db 0xdbc57682c90612 0x2c9c19d866f073a) (w 0x12ea337c3970c9a 0x151c5a04aed8926 0x2d244e34b7d9026 0xe741b78309168a)) (q (w 0x2d0c1648b790676 0x1c925c4c0f316fa 0x304079866f16d2 0xb410581171712) (w 0x70414c809b09e6 0x83c09081230182 0x8e2337cb850312 0x1c242a9423989c6))) (q (q (w 0x1c2608e843d0472 0x1ccc36187230dd1 0x1074386857d1672 0x47402b820d0e12) (w 0x83621e8b2b0242 0x1c7438a8b390aed 0x7ca361c43d08e2 0x48c05686b70dbe)) (q (w 0x1b0c2a946b78426 0x123420842398472 0x1d8c2d783ed0d87 0x19ea36fc8a11122) (w 0xf1c36f865506d6 0x140c32684f30952 0x172459c87330e46 0x1d7c0c7807e8dd3)))) (q (q (q (w 0x1a5432a88950f76 0x1ba42be83c70dbe 0x1fe164843d0516 0x2e3c384c5c90aed) (w 0x1fe1458b4100fe 0x18ec32a8b4516d5 0x1c3632684490ce6 0x15f41e385470dbd)) (q (w 0x10f403f8b690dd2 0x271c5a4830880ff 0x19dc19d839d06de 0x15f41e386df0caa) (w 0x2d0c326870d0b92 0x10745be82c900fe 0x1adc02981190472 0x3cc59584f30416))) (q (q (w 0x62414c828d041a 0x8e011857880ff 0x26c016866f00fe 0x2b6203fcb850312) (w 0x172433941198d2a 0x83632686950caa 0x1ef43e087b91626 0x212c10685748473)) (q (w 0x1fc1de88471086 0x26c279802d0472 0x2b40118b3c80ff 0x16fc2bb420d8246) (w 0x10762498ae08473 0x2a62337ca7b1059 0x1ade329849301de 0x1ba60da879f0af2))))))))) (q (q (q (q (q (q (q (q (w 0x1c365b08a670541 0x2c2a392c5471025 0x1c343928a998592 0x3cc2798b811546) (w 0x83c27e8a070242 0x14a423885528e1b 0x2b861b38b0e940f 0x1a4c266859310a9)) (q (w 0x2c9c31986370ca6 0xa84164830915c2 0x1ab44ff4b0b96c2 0xc242a388a11122) (w 0x1c942a982c908d2 0x172458589ff8a4e 0xcfc1ce866706de 0x281c20f86bd0652))) (q (q (w 0x13dc27f86610a96 0x70427984fd0dd2 0x1b4438d8713072e 0x30405680d10d9e) (w 0xa34090812301e6 0x72c38681890532 0xb5c08b824f041e 0x34627e828b0416)) (q (w 0xb0220fc0ad1679 0x28dc173816515da 0xb2457083031616 0x134442a42c18542) (w 0xb9e02782030996 0xb04367c037077d 0xc2417381bb1616 0x1cc2160c2a10592)))) (q (q (q (w 0xb9c16080ef01d6 0xcfc1ce836f0612 0xa8416483970652 0xe74331857c8583) (w 0x1c043838375079a 0x1b4611c86e70d7a 0x19842a589ff0581 0xcfc1ce836f072e)) (q (w 0xcfc160c6670b92 0x45c00380ab0da2 0x19bc27f802d0416 0x2cac27984fd0dd2) (w 0x62401180f30312 0x1c065b988008047 0x1b4419f81130581 0x13cc27e86e909fe))) (q (q (w 0x30459e80ab0e02 0x8c090811d00ae 0xb410582d7022e 0x13cc27e86e90cde) (w 0xa3414981891656 0x1fc068828b0532 0x101a011c02d0136 0xa2c160cb811622)) (q (w 0x1b4402c820c8da3 0xb02106c6e905ae 0x2cac106812100b2 0x344011828b0a9a) (w 0x13cc03f84fd0cde 0x214a011c02d0136 0x13cc01184fd14f6 0xfbc06e872c80ff))))) (q (q (q (q (w 0x1344264808f096e 0x30454f409b8926 0x7aa068c493023a 0x1cb2106c4490bc6) (w 0x63c57880a7011a 0x2ac062812300a6 0x2cac57281228583 0x123416046d180aa)) (q (w 0x2d6c41c87ab000e 0x123451b89b08583 0x47402980c105e2 0x1d6436882c10242) (w 0x1934145820b0532 0x201c164888706d6 0x1a8c4be820c8583 0xb0440f830b1666))) (q (q (w 0xdac279820b100e 0x221c5718853110e 0x11245ba8ac4841b 0x207c3ac836b0d46) (w 0x8340c18189030e 0x1eb4279807f110e 0xb401188851106 0x1cb4268808e80ff)) (q (w 0x8362498115021a 0xb0640388530796 0x2caa374c0c5094d 0x1bac35f86d903a2) (w 0xdac36847078dde 0x2d7c443864d000e 0x220416b86e90e0e 0x6245ad88390f56)))) (q (q (q (w 0x1292368c8070592 0x1c7c23886e98866 0x47402a80c50d72 0x20e43d586d10242) (w 0x1144149828d0532 0x149c160818916b6 0xb060c485510aaa 0x2c32368c25316ad)) (q (w 0xb4011807f0582 0x1fe35e8b2c8047 0xe841cf832b154e 0x1a4c2fc86b08583) (w 0x17e434947078d1e 0xb9c1048ab90e1b 0x151c15082c90612 0x194c0778b268543))) (q (q (w 0xf2c42d42e790be 0xb9c2a3897d8542 0x9ac13782110382 0x82c08b80f30582) (w 0xdbc1d0833b072e 0xa8442d42c1873e 0x7041738b270ca6 0x9ac13782110226)) (q (w 0x474060870100fe 0xe5c10581170582 0xcac1b7833b154e 0x1fe1d08347073e) (w 0x1fc42b86b70ae9 0xe8427984ff0cc6 0xcac5538aae80ff 0x1c42150c39f0742)))))) (q (q (q (q (q (w 0x2cac56181f30dca 0x71412a8211087a 0x85a150c3a10542 0x12ca0e5c1cb00ae) (w 0x124c1e382c189a2 0x225c42b85750c9a 0x106c2a9443d8b7e 0x14a42a944ff89c6)) (q (w 0x13fc2818419086a 0x1bec389871b0e46 0x10661a686f50df2 0x10d624984d111c1) (w 0x9bc10a80590831 0xe7c19582d7046a 0x1fc21e82a10742 0x15da03fc4f305ae))) (q (q (w 0x2a9c55781c504aa 0xdd2150c4fd0656 0x8ec1a686f50dfe 0x13f419582d70542) (w 0x211c3268ae68477 0x12342d784108543 0x227c3b0888f14de 0x80c075873e8833)) (q (w 0x2c9c33b8695111a 0x1b7c20c864d0caa 0x12a407983c70612 0xb2405580c5023a) (w 0x1640e08b7d0d66 0x84437a805300aa 0x8d4137834d159e 0xb5c08b82a10476)))) (q (q (q (w 0x2a9c1cb84f30416 0xe7c195836f0676 0x1fc27e81cb0742 0x107a03fc02d0046) (w 0x85409081230082 0x3bc380423b954e 0x29ec42f42a19002 0xa8656982a08833)) (q (w 0x2e2a20fc4f31702 0x70410b443d8c9a 0x107e03f841e89ff 0x1cc2281c5f90b35) (w 0x2bc435bcac7011a 0x1b7e24682bf014e 0x2c9c51b8af302c9 0x1934279820b022e))) (q (q (w 0x16427e882906d6 0x7fc31289108dcb 0xf1c46880a70822 0x1e5c2548af3011a) (w 0x3cc3a6848d104a 0x36408e873707de 0x16437280c101d6 0xdac326882700a6)) (q (w 0x13cc27e87fb1052 0x3045a741ff805a 0x7fc372c123042e 0x45c414864d06d6) (w 0x7fe27e80230416 0x29c1da82830495 0x123415f86590bc6 0x1d2c568890f0892))))) (q (q (q (q (w 0x1e4c4078b6f1022 0x2ada141c35d101a 0xebc054837d06ee 0x1d840d3848d057e) (w 0x1bee44f87bf1132 0xc2c37d864d15dd 0xd7402980590506 0x2dbc5bc88108df7)) (q (w 0x30427f835d1706 0x13cc37d84ff8246 0x1fc011802d03fe 0x274203fc41f09fa) (w 0x7fe3518b7b146e 0x7fc3af81a71575 0xaac3a2824a83ff 0x6245c0441f857e))) (q (q (w 0x216c36f87528df7 0x1b7a37fc41d0dbf 0x1b7e02986ff0ca6 0x13cc150c2a10df5) (w 0x1f9c59346fb80fe 0xf9431284108dff 0x29c13a80831222 0xfbc24688d10142)) (q (w 0x1cdc046811100c2 0x19341b586ff01d6 0x20943a68829158e 0x60c08b88270f2e) (w 0x2992312c1870312 0x61c44f8761057e 0x7ac59982828e03 0x3ac35184490bc6)))) (q (q (q (w 0x14c450835d03fe 0x107c07842838416 0x243c2e185e30cb2 0x3c61ae86a30892) (w 0x3c43af8afd0e7d 0x85408f81f101e6 0x30407580d90506 0x60c1ae820b03fe)) (q (w 0xd7438081891186 0x1894380864d030e 0x1fc37d84a109fa 0x8c016820b09e6) (w 0x3c620e875280ff 0x3c20ffc1b90d9d 0x19bc11d8059031e 0x5fa141c2d70396))) (q (q (w 0x3ac08e80f30d6e 0x1bfc07880c101de 0xa0c293836f022e 0x154419d823b00b2) (w 0xe841cf81cb0cde 0x8c10582d71702 0x45c37240f180fe 0x209451142838416)) (q (w 0x10643868854883f 0xe7c2a8836f0a4e 0x18cc329885b1032 0x1fc011802d01e2) (w 0x1d4c0d386de81e3 0xb5c0e5823b00b2 0x107620e8419905a 0x10722e1c1c10af9))))))) (q (q (q (q (q (q (w 0x10760788023005a 0x3c420e86530831 0x1c7a078c023005a 0x129c23880c50d72) (w 0x106613c805500b2 0x1076141833b0cd1 0x11445ad83c90832 0xe841b588288793)) (q (w 0x2d6c20c82830676 0x154422883c90dd2 0xf260168aa70aaa 0x19be078807f0046) (w 0x85c25285730cc9 0x1ade2288b5b0832 0x854195826f157d 0x10641d0839f042e))) (q (q (w 0x114435b88971052 0x2d6c2aa85510dd2 0x19bc35cc64d154e 0x1fc011802d05ae) (w 0xe5c27f466f81e2 0x1ba422886b70832 0x2a9c5ad85550aa2 0xed4040837a8833)) (q (w 0x8c016841889ff 0x3c633780f100fe 0x2dc440782bf0e95 0xa8407844199546) (w 0x1cdc0798afc8543 0x2b1c06080eb023e 0x1b3e08d84a68cdf 0xc9439b811315f9)))) (q (q (q (w 0x2b1c0b282e900f6 0x12942b9866c8dbf 0x7c433786df0676 0x1b3c10b82150382) (w 0x60c10581170c4a 0x61c0c4874d0942 0x61c20c854c8c4b 0x1066367821503e2)) (q (w 0x15363b182bf1141 0x3c415084190c49 0x3c603f8023005a 0x30417481130649) (w 0xb9c4be80f3023a 0x9ac13782110382 0xcec1a3836f0dce 0x45c1d0839f16be))) (q (q (w 0x15442938aa70416 0xcec57542a196a6 0x194c334818f01de 0xa8440c87970e9a) (w 0x11c438e84690046 0x15542a884510ba2 0xa8602c802d00fe 0x9bc37586d301e9)) (q (w 0x2d4c553839f16be 0x48c05682150082 0x194c20e40418242 0x85c0e280411032) (w 0x1fc01182a1015b 0x2d9c21986f28543 0x15f41378af485cf 0xcac55382110472))))) (q (q (q (q (w 0x1c6c20d8528883b 0xd3437a86f90e26 0xcac228841d038a 0xcec141805905ce) (w 0x72c16b83a1073e 0x10f42aa855108a2 0x42c088842a8507 0x107c04783e70996)) (q (w 0x124c28e850b09a2 0xa0c40c87971052 0x8c01685510a4e 0xa0e150807f01e2) (w 0xca45648ad1080d 0xb5c2bc81c50696 0x2b4c37b8059072e 0xb9c238871d0cd2))) (q (q (w 0x154422881cb00b2 0x20b20e2c5550ba2 0x3cc16b823b0796 0x149c0e581c50242) (w 0x2dfc58e41218aa2 0xa862df8574838b 0x71656983970389 0x8c01682830242)) (q (w 0x1ae41e4412180fe 0x2392141c02d05ae 0xb9e32683690bc6 0x48403f80230505) (w 0x1ba435b81c48697 0xb455385550aa2 0xd2c090807f0046 0x70422280388243)))) (q (q (q (w 0x84439b841f00a6 0x13a40a78151042a 0x5ec0f88049012a 0x44c1c98b7102fe) (w 0x1fec165882b158e 0x61c0c4874d0306 0x926124824a838b 0x48407880230389)) (q (w 0x2c1c1df84b8838b 0x2b342688ac711d2 0x1a7444a87bb0ebe 0x3bc1ae84930ca6) (w 0x151457482f08697 0x123425c8adf156a 0x1d8c2688ac7160e 0x22843e1889d0a9a))) (q (q (w 0x3bc286851f0696 0x124c329820b06ba 0xf2615f8b008697 0x23c25c88e9077d) (w 0x1d14203c4d1158e 0x106e07784930ca6 0x106c1e487bb080d 0x3bc1ae84930ca6)) (q (w 0x1840888b088793 0x2b7c1df8081012a 0x2b1c59a8b070972 0x22742a6876309a2) (w 0x143428f83c90f86 0x124c329835d01de 0xd742e9434b8696 0xd2c42d8753057e)))))) (q (q (q (q (q (w 0xb420c81870306 0x71409080f100fe 0x3cc04d407f8046 0x1cb204dc65301a2) (w 0x2b1c5658af10222 0x188434940d1831e 0xae41568989150a 0x10402c875901a2)) (q (w 0x15542a884690a4e 0xcec3d684fd068e 0x6241d0839f06de 0x34634a88c68083) (w 0x10442940f18c9a 0xcec07888870136 0xf02090c1890742 0x131400a81c58032))) (q (q (w 0x143428f808f0daa 0x104429849309a2 0x154429388830f5a 0x1060c4812109e6) (w 0x149c0208b47110d 0x221409084f30aa2 0x6241cf836f005a 0x222403f881f0046)) (q (w 0x10dc332402380fe 0x2a1415b83b48083 0x48634e83870322 0x13f42a8852706ba) (w 0x26c429434b8f5a 0xf2646488870696 0x214c403820d14cd 0x2bdc443420d8696)))) (q (q (q (w 0x13cc2a88527041a 0x220c3d6869d0792 0x2042f18268841b 0x2214106888884d3) (w 0x2bc4527872c841b 0x1d6456382bf091a 0x8340c181870697 0xb403f88850046)) (q (w 0x1a4c4f084cc8047 0x83627e855080ff 0x3c44e3827d12d1 0x149c10688870d2a) (w 0x165431d864100fe 0x1eb410585030bf2 0x26c42988891106 0x21fc1f68a470b3e))) (q (q (w 0x1fa04dc0230b4a 0x165431d86411382 0x222410585030bf2 0x291c2cf809b09e6) (w 0x8c2d2887f07da 0x61c1a5881e80ff 0x169403f81830312 0x12ea011c023148e)) (q (w 0x15da03fc641151e 0x2d44401409b841e 0x26c10981c1164e 0x172403f859703e2) (w 0x45c2d785f90c56 0x194c3d288690416 0x1d54246828b01de 0x1694432881b0532))))) (q (q (q (q (w 0x16bc2fc85968137 0x84443281f1041f 0x198c593807f0382 0x3bc04d83a10676) (w 0x169440d820b022e 0xdbc4e3407f8ca6 0x25a419d8601073a 0x1fc43680f10d2a)) (q (w 0x1fe40d87a510d2 0x1a544b1860112d1 0xa4c11e409b81e2 0xd2e2a88299051a) (w 0x3bc1378961164d 0xcec1a38059047a 0xd2c1d0839f015a 0x149c04d886d015b))) (q (q (w 0x82c08b807f0aa2 0x1e8c3d2886910d6 0x194c25085a51036 0xa3414986ee80ff) (w 0x17f41008596847b 0xb403f886e8697 0x3c203fc02310c6 0xf2627e886d06d6)) (q (w 0x149c012809b10d9 0xb5c1e482830aa2 0x1e94434802d10d6 0x1fc42788630b4a) (w 0x1fe011886f0046 0x1e8c10581170159 0x12842d2881b0aa2 0xe2c401409b8ca6)))) (q (q (q (w 0x1a543d288691542 0x2b6436869505ce 0x149c016886b0136 0x218c03f84f30aa2) (w 0x94056409b8046 0xb5c04d884f0506 0x1544293802d10d6 0x218c2d2807f09e6)) (q (w 0x148443640258046 0x8c012886e80ff 0x26e1458b30804b 0xafc0d384ff02c9) (w 0x72c11d80590eaa 0x213c1ae80ef0136 0x21a416b84f30792 0x1a742d288310f4a))) (q (q (w 0x21ac1ae8b308137 0x1d52141c28b015b 0x8ec0568059057e 0x169425081cb05ae) (w 0x2a12056c83110d6 0x1a741c08b4b056e 0x2b435b884e8397 0x15442aa85d10506)) (q (w 0x218c04d85a50f46 0x543cc409b90d6 0x2b64348019001e 0x200a11dc4e50a92) (w 0x112c11d87a50396 0x19341af88c90816 0x26e435809b10da 0x21ba11dc0ef1675)))))))) (q (q (q (q (q (q (q (w 0x8c01680250136 0xd7415f89ba804b 0x6240c3881b0eaa 0xb4011886b004a) (w 0x9638183748047 0x17e426686410b29 0x1a4a016c5af07da 0x16544f0809b8c76)) (q (w 0xfb42fc8503005a 0xfbc08a84c88507 0x9264b4824886eb 0xf2634e837b1509) (w 0xadc155837b14d9 0xd7411d44078d3a 0x16bc141423b8ca6 0x16bc2fc89ee8507))) (q (q (w 0x1a742fc84070833 0x13442498b368837 0x2a40b480a2883b 0x10f61f6841482d3) (w 0x1ec05244ff8b5e 0x14a632c8674814b 0x2a844b182851519 0x540ff454d85ce)) (q (w 0x188633185508ba7 0x189644e801915bd 0x2352337c54710bd 0xaac12546b78226) (w 0x6e417546b9856e 0x19042cc46cf837a 0x13f440846d3899a 0xf9c1f781c48dbf)))) (q (q (q (w 0xbc451b815a838b 0x1074340859a8dcb 0x124c04746e787da 0x1ba61a383a0811f) (w 0x1312379c3ed0995 0x1bde1f386f58a8a 0x1be648c83e50825 0x16642ca82810409)) (q (w 0x1054015840c8df7 0xf961f2840c8dff 0xbb2380c0dd0971 0xa14305470d953a) (w 0xf54240840e8e23 0x454265471380da 0x126c1e1471b87de 0x1c7e16486b68e3b))) (q (q (w 0x1c8e30083950d19 0x1cb6077835505d9 0x20b239fc08d013d 0x1c3c399474584f2) (w 0x1e72399c5d5079e 0x7d4180475981b2 0xfb40fd85028f2f 0x14f426247ad8b76)) (q (w 0x1f9e0ec82328f77 0x199a412c5b11521 0x11cc2b44883868a 0xfe244ac539110b) (w 0xe041d1489988ba 0x29e435c8a968747 0x101a463ca2b06a6 0x11451d44078bf2))))) (q (q (q (q (w 0x25862ee8630921f 0x1f6a4bec107098d 0x102a4ddc7d50b42 0x180453c83b10c3e) (w 0x1a641d1461f938e 0xa042c982088747 0x1a644e349d1809e 0x231e35188c693ff)) (q (w 0x281e083893b0991 0x1552511c0650785 0xdec1d94a2b88de 0x60c4e04a3b9496) (w 0x29960c185509383 0x4b2536c65305d9 0x294a537c0df00d2 0x124c2644a53850a))) (q (q (w 0x2a4606c8728951f 0x29542c884630c15 0xe044ff861f1542 0x69c3a345919466) (w 0x181453f8a328c3f 0x12c1044a9d8402 0x17d41458616956b 0x2ae606684a6956f)) (q (w 0x12ca55dc25d0761 0x294c4c44abf8926 0x2b0e1c586910d1e 0x2b160cd8ab3075d) (w 0x1122564c2750411 0x6c45174acb8a26 0x2b360758a50945f 0x2a42547c115151d)))) (q (q (q (w 0x1b441d04a9181d6 0x12242b44acf868e 0x138c2534ad189aa 0x20e42d08b1895bf) (w 0xef406684a895c3 0x6ac29a8ad095c7 0xd1450e4ae58d4e 0x12cc01a84b695cf)) (q (w 0x9e627e827895d3 0x1582575c1890239 0x12d2577c48909aa 0x19da579c0ed07b2) (w 0xf5c41c4af586ca 0x2bf6247856695ef 0x180c580c3e90b29 0x2c262d28578960f))) (q (q (w 0x22da585c5f90d15 0x27b2586c49309a6 0x11cc2b149ed8a62 0x14dc3484b0f8a62) (w 0x3c1dd4b118bfe 0x7245844b198032 0xf5c25c4b09877a 0x2c2441c4b1d8c9e)) (q (w 0x2cb613181e69657 0x4c259ac3650891 0x1e40994b37832e 0x2cee2d5883c9673) (w 0x20b259ec53b0d21 0x15243484b418952 0x1bfc1f24b438bfe 0x19541b1867487cb)))))) (q (q (q (q (q (w 0x25725a2c5e90c92 0x11742644b498ada 0x6544a94b4b898e 0x2d3e14c839e92a7) (w 0x15a25a8c5110969 0x1342634b57833a 0xfd42654b61898a 0x2dae02584c887eb)) (q (w 0x1a3a5b7c1930ac9 0x238a388c68b0e22 0x124c26888e38c96 0xef456a812e96e3) (w 0x4bc1d6813295ab 0x2dd623a841696e7 0x29925bcc279108d 0x15144734a6589e6))) (q (q (w 0x15b40fe859896f7 0x2b8c4164b7d87e2 0x14d426a88e69703 0x2e1623e85629707) (w 0x2e2623e83d3081d 0x18c25c5c4890acd 0x1640914b8d857a 0x3a41eb84b4971f)) (q (w 0x22f449b8014972b 0x2e5e24b84b6926f 0x14a258cc0151631 0x20fc58c45298bb6) (w 0x2e6613b862c9633 0x4141f78b89126d 0x99c2f8493780ca 0x2e6e24b8b1c9713)))) (q (q (q (w 0x158a5cec56d0b15 0x14ac49e4b9f8a72 0x28e63248a389743 0x2e8e22c845b0d21) (w 0x166a5d2cb610781 0x64c2b14ba787da 0x2d5e29d8b569753 0xb6a5d5c0d70775)) (q (w 0x126c4704bad868a 0x19409283bb175f 0x39c5d5412580e2 0x121c04180a89757) (w 0x19541b58a389763 0x2ed623a862e9767 0x2ede318845b0c51 0x15522a6c6950a99))) (q (q (w 0x10aa4aac12312aa 0x137c5ca4bb980ca 0x2afe1eb8abe972b 0x2c644fe8bb90825) (w 0x1ff441f879b038a 0xb4406980be9773 0x131c1ba84ed0776 0x1ff40838bb90932)) (q (w 0xc0c0b7813489db 0x5be3fe8107098e 0x242c104836f0611 0x20540f3818b0482) (w 0x5bc189830f062a 0x16241dd82d10936 0xfb4421874f106a 0x120423e844307de))))) (q (q (q (q (w 0x41c20b841308fe 0x20f20b7c4ed0ffa 0x1941dd849b11c2 0x5be3fe810702de) (w 0x242a276c499098d 0x14fc2634bb98316 0xfb441e4bbb8932 0x5be0b780710826)) (q (w 0x16125a0c0e91681 0x18dc320858b165a 0x2ef62448416965b 0x2d020b7c16f1061) (w 0x8ba5a0c3bd0182 0x35c5cd4bbf83f6 0x2f0603281349737 0x6940984bc38206))) (q (q (w 0x5be59d816e978b 0x1ff45e3c1071061 0x19ec2e4861a9793 0xe843a7833b08de) (w 0xc223a7c1830342 0xe2c3ff4bcb8726 0x2f363fe883f0f36 0x5bc5e7c4d91061)) (q (w 0x2f4631c858a82df 0x19ca5e9c4e11069 0x192432a85db0d2a 0x2f5e0fd883c97ab) (w 0x1f945eccb090f95 0x2f6e3fe830f062a 0x12d4272851f1631 0x124c26384c908ba)))) (q (q (q (w 0x20c426987fd020e 0x4d453284b297bb 0x2eac50580470c72 0x131c264852717ba) (w 0x1ff408384d30926 0x5bc41c883117b6 0x2f7e1c0830697bb 0x1f945f0c07917b1)) (q (w 0x3044238133125a 0x41c1de84a904f2 0x24b64168bdb0ffa 0x169441e81fb0f95) (w 0x13644964bdb8ffa 0x5bc41c883117ba 0x122403c841697bb 0x16842d288430f96))) (q (q (w 0x2f7441a816f1072 0x5bc5f0883897c7 0x2f965e4813497c3 0x2f925e9cbdd17a5) (w 0x2f7441a8be1034a 0xc545ec4bd397a6 0x5bc41c87fd17a6 0x2f662cf8be297a7)) (q (w 0x2f86289864b0965 0xbba5f1c1fb0609 0x2f625f2c0e90ca6 0x2f665ee883509c2) (w 0xba41aa8bc714ad 0x1e6c5a085790382 0x5bc41c83bd107e 0x1ff45e987e5061e))))))) (q (q (q (q (q (q (w 0x2984425416f97b2 0x22fe08388be94c3 0x11e0228047140d 0x2b82503c3d702dd) (w 0x205a503ca070cc2 0x1f943e58817868a 0xc4c1878315102a 0x2f5c3fe4ae18ffa)) (q (w 0xdbc145839a9683 0x7045a083070456 0x2f4e3fe83bd0af2 0x24a446d86430609) (w 0x2f4c5ed883d07b2 0x1e6c58487cb0b76 0x281c421816f0ffa 0x194c4b94a0795c2))) (q (q (w 0x205450387e501d2 0x2b843fe883f0f36 0x1ff43a88baa940f 0x2b8441884d31672) (w 0x281e0d18a069673 0x4c409a80651755 0x20c2503cae1140e 0x281e5038bab89a6)) (q (w 0x1f925e9c3fd0265 0x1f2c5e980e91612 0x124c264816f1672 0x245a59ccae11756) (w 0x1ff41a287e51226 0x20c248bc33b0942 0x281c48b88151672 0x245e0b78af715c2)))) (q (q (q (w 0x1f2c18a8b41060d 0x1ff41eb88391612 0x212c3fe839302de 0x3a44d98a60940f) (w 0x281c3f282c9061e 0x192c3fe883f0f36 0x239248bc917108e 0x2f1c48b4a079576)) (q (w 0x13cc33d49178ffa 0x9e4252884714c3 0x180c12f8b190cb6 0x245c41683bd179a) (w 0x5bc1e985810b06 0xfb441845819096 0x15b42c085950b07 0x5bc3cd87fd106e))) (q (q (w 0xeec4fe88308b03 0x160c27085990406 0x160441a87fd0b07 0x15b42c145818ada) (w 0x2f3442545838ffa 0x20b45bc856d1372 0x5bc3cd8837122e 0x1ff42c188350b02)) (q (w 0xbba2c0c16f07b6 0x20f22c1c2c90ca2 0x1e409a45818b02 0x160659d85809577) (w 0xfb44968a411069 0x212c41e810709b2 0x24b648b87fd1062 0x2f122c0c5811072))))) (q (q (q (q (w 0x10fc58c4ae189c2 0x296c4f685630932 0x5bc26b8a410a66 0x1294279884b1062) (w 0x20b45e483bd034a 0x22c24f6c835122e 0x20fc3cd85db0d2a 0x49409748b18ffa)) (q (w 0x1d3c418883d09b2 0x20dc45888430536 0x5bc3cd865507b6 0xc543e58313102a) (w 0x129427984a90182 0x9e44238649077a 0x20b44f685810ffa 0x4964968839122e))) (q (q (w 0x212a3a7c26103cd 0x4fc05f4125824a 0x16542fd8b19093a 0xeec069812f07fa) (w 0x210c2cf82f50406 0x20f42b683d30b4e 0x169441c83db106e 0x160418a87cb024a)) (q (w 0x4fe0b7879b0ffa 0x20b42cc83fd15a9 0x20f42b6859f122e 0x169441c83db106e) (w 0x160418a87cb024a 0x4fc0b7879b0ffa 0xbb2092cbcf031a 0x76c2c1413f861a)))) (q (q (q (w 0x23243f2416f861a 0x9e457184f3108e 0x135441688350e8a 0x20c4092877109a2) (w 0x13445c042f59096 0x160609287711062 0x20de2d98073045d 0x45408681d30776)) (q (w 0xc3418083050716 0x7ec2c087e50592 0x20c43fe883f0f36 0x16621ddc83d1096) (w 0x15b42d582f11552 0x211c16480230c92 0x9e419d80c10fca 0x6241d084a915c6))) (q (q (w 0x13541f6882d106a 0x1f2c2d3829b09a2 0x20c43fe83bd0776 0x1dc417a8815107a) (w 0x15b401142f5824a 0x1eb45c988350f96 0x4943b887fd09aa 0x212c17a88431062)) (q (w 0xd141ce43bb907a 0x1f2c2b68b2a8b03 0xeec3f287ad1726 0x212c41e82f51086) (w 0x1cc217ac7fd1062 0x216400a800f0032 0x1e6e1c688fa8777 0xab4125898906aa)))))) (q (q (q (q (w 0xfdc38e48358572 0x23c238ec4cb098e 0x15b446d48398546 0x210e23b8a68907f) (w 0x211e34f819f14ed 0x21661b286a30891 0x1dca458c4fd0949 0x1e0400780150032)) (q (w 0x5e605781788f03 0x23c628384991741 0x23ee31e86971409 0x245e239847d0029) (w 0x92a496c38b138d 0x19dc3398265065a 0xc4c07f830693db 0x193c55f4a698116))) (q (q (w 0x1eee24c87ba94ef 0x8b2554c0750259 0x2afe03581d50562 0x2b5608384d70995) (w 0x20fa57bc5eb0b19 0x1194305483f8b5a 0x18fc5134287850e 0x1e340da8bac944f)) (q (w 0x2c6621f862a9613 0x2cae17680af0e09 0x2c4a59cc0eb0e09 0x2d063d58b3b8b96) (w 0x1ee25bcc1070991 0x4544804b419682 0x2e0627986689203 0x1eba047c4d1011d)))) (q (q (w 0x2a9c14d87b90b5e 0xc2c3c487951743 0x2e825d5c59f061a 0x14cc56a4ba18b3e) (w 0x16e42dd8b40978b 0x2f1e2cf8ba10f12 0x2caa5e4c5ab0f5d 0xd743ca4b2b8e1a)) (q (w 0x287c1044bcd978e 0x1ee250fca330d76 0x287c592c69d164a 0x167c5e68b2b0c66) (w 0x2eac519804b0cc2 0x2f1c3ca8a670592 0x50fcbc90f82 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,2435123352762583138308),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,657604719426961424),(17,1026920227352682521),(18,219906553888814),(22,9408924972110560551062),(24,108313439240333),(32,68725651415117),(35,65289927187904617560219783),(63,121510397911164),(69,113260906021007),(71,118211795656837),(72,508960089911697440),(77,1148548762098712766),(82,7674638256168252850309),(86,119861130412236),(104,9408979022454189686972),(120,9408979020803512697013),(140,1148557009375387838),(144,9408924967160811847842),(146,1253443),(159,73751411796522344006361236),(172,9003002018649834406069),(180,7674638251220450508936),(183,1031424932129874068),(188,999887088206897294),(226,70730204196258027511496836),(229,77077913330981370322133154),(231,10773348923201055662084),(232,10773348927599370608644),(243,810742502202318980),(244,1026919682631073957),(245,1026915284316102788),(246,1026919682362613892),(247,1026919682631049348),(249,161631296610310),(255,108312969494662),(258,819750800968704134),(259,1035927981531660455),(260,1035923583082487942),(262,563003286044188704),(263,1148550411634622630),(284,58830852235300),(285,117110941868213),(286,122105418783587037975224354),(287,14794766160564486242338),(290,633898146676441616215547707565),(292,42041784854066109434659410253152845986),(308,76473450268042321884119185),(316,68725986992195),(321,9408924972110560551080),(323,131957436235919),(336,58830852235332),(352,9003002018100078592196),(357,122609976475712),(362,837769598330101906),(371,9445881522748665536685),(372,846777897163456660),(377,42540427894171886084087061399695802528),(378,1777731),(397,101715093651496),(398,106115288473640),(410,1099002567986733211),(411,3911137635074283503682),(421,8892375605650314944687),(423,8633945525140149616802),(426,1053946228801650850),(428,1139539361270186146),(440,21341143103),(441,77380587633871627382005948),(442,972895731106373767),(445,9408893426020367302818),(449,1053948428495978658),(453,9408893424920318804130),(465,631425893227580087885358186656),(468,55528894308372),(477,981901280825409620),(479,887298196832829572),(480,896305396087570564),(481,950348591616016516),(482,124804368744580),(484,77077913385040509440196770),(485,122060220833942),(486,1459212463857246212),(487,1459221259950268420),(498,70126110225840185393381574),(506,8191327264457945694343),(508,1035945575865442438),(515,77077913385045457242562722),(517,9408979022453853921468),(524,9445881516150924878000),(525,77077913385045458048000162),(526,127008492937429),(527,981897982156210240),(528,15053020595190753755202),(530,923326993851793540),(533,932334193106534532),(535,986377388634980484),(536,119860593524899),(538,127008023158934),(542,8560329700476840444040),(548,1153060608667254972),(591,981902380739747986),(602,990910679573102740),(606,9261364524272049627284),(630,999919528296767638),(639,8892371093803612373128),(641,9408924972660920205478),(660,77380587606848379813331131),(678,77078356138430074877026466),(704,562985691710398496),(705,8449437548707872800916),(708,1062977070777794724),(711,1071984270166614182),(712,348491518001460445973745789183033238503586),(737,743153319124181060),(744,68726255485005),(745,70730204155725630730969234),(746,13429734148748914294828),(747,13429788193594314162220),(748,13429788191944442740780),(759,1080994217999302828),(760,1135039063399170220),(761,1135037413527748780),(763,201218077605934),(772,1144046262788341966),(773,1080995317645164718),(774,1144046262788145326),(775,1144045712428351662),(777,1153061709319749815),(783,869287097864093712),(784,4612176964119393968160),(786,139652608147660),(823,122609976639572),(828,46733271146521),(830,1098984424098644121),(857,14351864145614343290884),(858,999903581619536019),(859,1148536114828992690),(860,8892384591956164354210),(861,9445602263833815408807),(862,14352044302795457003554),(863,14942159955973048942596),(864,3318039),(865,8892375587506359509128),(866,7748447747163028619411),(869,3318025),(870,3350793),(871,1098981675520925859),(872,68725651152941),(873,70126220933327874010955926),(874,1148536666665402575),(875,1153060608666992819),(876,3252517),(878,3350821),(879,1135007168165814357),(880,3285287),(882,4949472500775113761823840770670740),(883,77682892794679637919309990),(884,562985690770808864),(885,14610298719827390726178),(886,14499618272979467206722),(887,14905446625006743552034),(888,15089914065743839068194),(889,1040453574210543766),(890,972895731106570438),(891,118761685926095),(892,70126110225840184721735812),(893,70126220951332925597876358),(894,3350845),(895,1044953874766020741),(896,73752444949314404689027219),(898,80273342496803),(899,631425591586592153365460287678),(900,130299108040740),(901,3252549),(902,9002857885867424759941),(903,3318085),(904,77380661420845722727334094),(905,972890232742617221),(906,3219821),(907,262473514794756239832709087236),(908,2150158270771006118241827568320546),(909,999917878961954951),(910,69823657410009289765077124),(911,1148536114828992693),(912,3318097),(913,1153061709118578863),(914,14967038134),(915,80273342496875),(916,756685010740740136),(917,936832844864536709),(918,604185469190854767206947209378),(920,954843394345042004),(921,33853944789819434383802372),(923,864771401797632064),(925,1134987379439861884),(926,139647775719556),(927,6493974569610130817159),(930,14227832899),(935,810740302977540228),(936,106115154387079),(940,819754647984062596),(953,684627416702812184),(960,981897982155882520),(971,7010591510958326538409),(972,117657543164036),(973,1148555356550946997),(974,100065357119620),(982,9408924972110090526889),(987,1008886589873487968),(989,1148538315999994054),(998,810728206269186100),(1011,70124486754715918167769221),(1023,70730683699002957085638806),(1035,563005483121025065),(1042,9408924972110828724393),(1047,604183654732200676539210301577),(1049,8892362091552226476165),(1050,77077913385017968378003601),(1051,8523224517305122979973),(1052,8633945523490613698722),(1053,77380587633871627382128813),(1055,1040457421293019305),(1056,571997213710776280842255786116),(1057,1071978770998018193),(1058,631420148985217471730276384918),(1059,9408852905718483189922),(1060,968378385771675814),(1062,5192928280801167231442936556495010),(1068,1139543212715376833),(1089,68726725025845),(1090,9445746397715736682656),(1098,1153045214162182304),(1100,1035950524204638342),(1106,382835107532316694),(1107,101167217877125),(1108,855785096552554646),(1109,846777897163497605),(1110,8523332619641111781512),(1111,9408812373322977894598),(1112,68725986992196),(1113,1153061708313116883),(1114,9445881522748330311893),(1115,1148536666665402521),(1116,846776246486589580),(1117,10268893316),(1118,123709488226454),(1119,68010047315137820840108168),(1120,7969862735735947444360),(1121,9408979022452780179644),(1122,140203706269883),(1123,626470506292979722898237571232),(1124,1148557007965921461),(1125,1148541614803321025),(1126,8302007694811517321352),(1127,14563876960),(1128,7932847631706153353351),(1129,1148519072331514006),(1130,1148519072331612310),(1131,9003074083391570215081),(1132,101709120864280),(1133,8560329705973257527465),(1134,8560329705974398378153),(1135,1044962122311327910),(1136,1040450275608510614),(1137,1139529467276443853),(1138,9445881522748867313852),(1139,122060287959175),(1140,140202229817479),(1141,1148541614467235975),(1142,9408979022453115945148),(1143,828746454143238280),(1144,1139534415481462938),(1145,990910679573176468),(1146,9445818456959310561440),(1147,105007722922016),(1148,9335178535359059820653),(1149,1148557008301613246),(1150,1148536666665304214),(1151,9408924976506190790818),(1152,7932928714643804070023),(1153,1098981675520925843),(1154,968383332164452484),(1155,828762948696719423),(1156,9445872513898734166197),(1157,508942496181780497),(1158,77380661164111953577566368),(1159,1044962122310688903),(1160,5192923329947815094563755007525026),(1161,84122639433780),(1162,1139529467276443796),(1163,1053966022494265479),(1164,1044953874564694152),(1165,1053947328648847525),(1166,9445872508950931939516),(1167,1153060609002676412),(1168,118761685926023),(1169,118761551667347),(1170,959382181297438867),(1171,945856537129287827),(1172,571988448998597585581366231172),(1173,8781695141206178586793),(1174,633902378470239620021729198242),(1175,7010591510958125162646),(1176,869295895434641558),(1177,963858841211764800),(1178,1153060607593250925),(1179,70730610069670243538772103),(1180,1013428677844189334),(1181,950360688727212182),(1182,9335052421375286984858),(1183,7010483406423381401742),(1184,1080989266974941236),(1185,1153060609606820021),(1186,1144045712428294318),(1187,9445872513899808129203),(1188,1126021967399051411),(1189,77380144655278989221634208),(1190,12349366422),(1191,9445872482560236716185),(1192,118761551667348),(1193,972861642219094161),(1194,574469467454236214166309511188),(1195,7969822190145161576593),(1196,508942496047562769),(1197,972878685320454277),(1198,1044961022799683748),(1199,9003029041896664555698),(1200,77380144830940816776732848),(1201,1153061709319880926),(1202,5111771407403575510474127448834244),(1203,623994324093810174514053849224),(1204,9335106447525834768546),(1205,1148548761762906291),(1206,16980336855),(1207,76473561146694288360972484),(1208,9335151503865019850899),(1209,604185468120939107331091906708),(1210,9224471039422762541239),(1211,3837377660034230853670),(1212,4169419059958408093734),(1213,8633900483645847994530),(1214,8191327264458147291289),(1215,9335151503865624019122),(1216,633898146528692004547632316576),(1217,1080989267109322861),(1218,139654084722793),(1219,9445818464106941382829),(1220,1148555905367113890),(1221,15905824860),(1222,9445602263833211363488),(1223,5192920853161189796119410466226348),(1224,999903583431557270),(1225,184665178586136593),(1226,9003029041897000100018),(1227,68725651284021),(1228,83015275585556),(1229,68725651382341),(1230,131956697645161),(1231,81919790981188),(1232,9002857885867559002276),(1233,70730683680981960566825122),(1234,990895284665188492),(1235,7084360464604760604712),(1236,88512363921416),(1237,1126021967399051474),(1238,140202498285778),(1239,9335151503865355395219),(1240,936845489248239752),(1241,9002839869819446468756),(1242,46732801245209),(1243,8117414157133011886213),(1244,9335097462319832473764),(1245,1080989266169634856),(1246,46732801237017),(1247,1148555359906652350),(1248,122606351818844),(1249,7121298999747529801873),(1250,9224227824150620070042),(1251,1153061709319880894),(1252,117660697501712),(1253,75318694191126),(1254,8560320698775009263749),(1255,68727060865116),(1256,131404995559591),(1257,1148555359906676919),(1258,238708374114467845),(1259,990895282853150867),(1260,7674638263316085088398),(1261,72845455256526777146785932),(1262,8449599696438547349637),(1263,9224471039422963835027),(1264,105014636109975),(1265,1040437078246555688),(1266,292766963879641105),(1267,140204712845505),(1268,1013431976379195542),(1269,8302025743849005645984),(1270,5192923331761572821935160869372066),(1271,9445818464106941358256),(1272,508942496047636512),(1273,8191286718315256610970),(1274,8117414164280642797713),(1275,77077839598069161934553250),(1276,5192891141994123632034088530215056),(1277,1013430327178879174),(1278,972895730301067411),(1279,1148557009173881022),(1280,9408965501208202059959),(1281,1053948428361777314),(1282,1153061709118447806),(1283,5192928284428424143503154749046957),(1284,131956831232101),(1285,896317493198864519),(1286,828761847171096613),(1287,1144046262788087982),(1288,1071984270167023782),(1289,4665489063924366747346849066451097),(1290,77380144655278989221683360),(1291,9445746396616225038496),(1292,9445872500154570481824),(1293,77380144799408473029337248),(1294,68727060865084),(1295,8597006996597537480739),(1296,4612194982366663966756),(1297,7785255666367503343748),(1298,7969822190145161576581),(1299,77380513590157164810723488),(1300,8781474434586324025489),(1301,508960090381090833),(1302,8523251547150365376687),(1303,5192923326925168382534466739126417),(1304,1126004373065261234),(1305,9408708773487305965734),(1306,846777897163235461),(1307,125355601207437),(1308,9445872513900143747260),(1309,42540468476324067326170671135197511840),(1310,968391031027835033),(1311,73753035317191151377784965),(1312,9408852906269715513494),(1313,1085494519158849702),(1314,5192893616363044901254205212475552),(1315,131956697014313),(1316,8523224525002509566087),(1317,77380144655275690485457056),(1318,8191210148874247389329),(1319,936845490254913671),(1320,8449437547608159715461),(1321,1076461478293684399),(1322,77380661434325732129390767),(1323,828762948898250902),(1324,8560329700476370092167),(1325,9408852906269715611798),(1326,1148555358832672879),(1327,77378373727311667563593878),(1328,9335178535360133562461),(1329,8117414159882596286597),(1330,121506840191070),(1331,1148524020133961878),(1332,62266801009150399167463567),(1333,5192928284428055190603983178080418),(1334,7859159753297432559764),(1335,6789122479188201316485),(1336,6494006103054195196039),(1337,76473561115161943271424148),(1338,9003096603039176081613),(1339,1031445275444175061),(1340,9335106449725394895010),(1341,120960709206197),(1342,522466313918402277334697787524),(1343,1153061708312854707),(1344,1071984270167023814),(1345,73753035317191152250495140),(1346,77380661380303427791585442),(1347,140200014946457),(1348,9261364533069014925476),(1349,77380587570812985120686244),(1350,77380661348778229326250146),(1351,7969961830873688367239),(1352,815243901531111464),(1353,9408924972111030050985),(1354,4169432557562009690129),(1355,77378373727311667630825632),(1356,869299193969549462),(1357,7047444454062500708488),(1358,633902377658380194606088642735),(1359,9003002018100078592148),(1360,1153061709319749822),(1361,1581247),(1362,62129588469808),(1363,57177826205731),(1364,6789122479188201341073),(1365,5192923329947593733634870962725032),(1366,968380035106267314),(1367,307041168527758110209454997538),(1368,123314603042287727034376258),(1369,8633945523490613641361),(1370,1035923583082487959),(1371,1076457625304793192),(1372,50583239565337),(1373,7969822195093433688214),(1374,1130522268155822230),(1375,8560068465856640852101),(1376,9002880406064719110308),(1377,5192928278685214803058177340702882),(1378,579414276066963901516975718545),(1379,14429888659),(1380,1035925232349929606),(1381,9445872506202488479932),(1382,1031425481885761669),(1383,563000535318634528),(1384,9445818456959444770976),(1385,118210453495989),(1386,8302034750497363517593),(1387,53332421550148),(1388,1153061709319692478),(1389,1148555359906619582),(1390,1148555358362910831),(1391,52232909922324),(1392,1013411081497002132),(1393,46733740908569),(1394,132506252402881),(1395,563012082606809141),(1396,9003002018649834406021),(1397,436884899660742676),(1398,9003002018100078477460),(1399,9445818456959444811991),(1400,936845490254913669),(1401,120960776315013),(1402,9445872513900345000129),(1403,73752924623204367514050724),(1404,1148557008100139198),(1405,14831755284),(1406,77380144799411771899379857),(1407,1067415241476603984),(1408,1071984270166999247),(1409,140202162692279),(1410,7637744768020833730696),(1411,1148545463832297679),(1412,98964435640355),(1413,9445881521099398504670),(1414,140202162692249),(1415,8302025743849005637792),(1416,9445881516150522241214),(1417,125351574175779),(1418,10805051408),(1419,9371914363979785453700),(1420,72846562344937562689806512),(1421,563003285440167968),(1422,1031443076219551892),(1423,923334691372802181),(1424,5111761499046045117776241871945888),(1425,563012082808430628),(1426,77682892884749979721990179),(1427,604172774547398091968487817364),(1428,972895730905170070),(1429,604171565474004530246322274339),(1430,70126147096801536703266948),(1431,1153061705292939440),(1432,1148550409084174512),(1433,1139516820879220900),(1434,1153060608667254977),(1435,7969862735735947444372),(1436,815233455969320995),(1437,8412278309694363967523),(1438,1153061708313141438),(1439,1148557009375576286),(1440,1080989263283945507),(1441,1153061708514320574),(1442,9445881522747860328621),(1443,1148557009375445182),(1444,1044962122512638116),(1445,972895731106570390),(1446,9298127387684947132540),(1447,292768063391268881),(1448,8302007727800557535380),(1449,8389484636),(1450,57177356394504),(1451,9445881507353825247377),(1452,10256574366312671887369),(1453,382828510462550021),(1454,1139516820879220884),(1455,68725651284027),(1456,999917878962176135),(1457,1153061709319692471),(1458,1153039714992750656),(1459,1459212464192790532),(1460,138553432137852),(1461,7969961829224420794503),(1462,77380661380308928101482672),(1463,1153045214564942040),(1464,139102651064525),(1465,77681453772958617790742664),(1466,8892375597402702774408),(1467,9445872510600199241907),(1468,7969961829224420925593),(1469,118761685901447),(1470,1044962122512277639),(1471,141295566585920),(1472,14832083004),(1473,15101255815),(1474,8302034753247350726816),(1475,9445881516150925017278),(1476,1135039063399170189),(1477,9445818456959444811936),(1478,77380144848956864553558185),(1479,184665178586120209),(1480,1071984270166999255),(1481,1148550411634622679),(1482,1031445275242569881),(1483,9003002018649833898131),(1484,77380144857966262831538351),(1485,1031443076219084947),(1486,9003056070092773687460),(1487,8302025743848535875744),(1488,128097467047971),(1489,1153061706366836926),(1490,549710667370013849059780083844),(1491,1071984270166909094),(1492,1013431976714764496),(1493,1049440430285299747),(1494,68723839246372),(1495,1040450275608019091),(1496,8892253978219376681096),(1497,9445881522748665929909),(1498,9445818464106941374640),(1499,9445818463007429746864),(1500,508960088569397265),(1501,120411020517526),(1502,8892375602351109079176),(1503,70126220762173494038659208),(1504,7969822190145161576583),(1505,7969822202790015082631),(1506,9408852905718818726041),(1507,128101493776419),(1508,15638241315),(1509,1148518522240155798),(1512,8560320698773868535972),(1514,1148557009375502556),(1519,9408708773487305867414),(1520,9335065929974743187652),(1521,8523224525002509721750),(1522,7859141737249454194841)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x88c1a78b250761 0x28cc5e48a1f03ea 0x2eac5e387950702 0x1ecc0d986610f82) (w 0x1f0250fc59f0592 0x1ef4599821f1466 0x87e164830d143e 0x1eba47bc8f70605)) (q (w 0x16d43dc4b258b66 0x1e242cf8aa70536 0x1c543644bab964a 0x15e421d805b0bae) (w 0xa645d587ab1626 0x6dc55382130536 0x8dc0da80050006 0x167c5928789143e))) (q (q (w 0xc33e87948007 0x287c3de864d0592 0x28e412440038eca 0x1a545358a5505ce) (w 0x193416487b30366 0x1a642c840058caa 0x1ee4553829b0f2a 0xb243d981b3000a)) (q (w 0x287c3de864d0b3e 0x8a002cb250f12 0x2a9c14d87b90b6a 0x167c002830b0f2a) (w 0x1f040018b250f12 0x1614e8aa68007 0x16446381af0ec9 0x6dc00282130f72)))) (q (q (q (w 0x1a945178743036a 0x87c3c487b30366 0x287c3de859f0616 0x1e52001c0030f4e) (w 0x1e22001c0031742 0xba2001c003164a 0xdfc3ca400586aa 0x7e406c8b3880b7)) (q (w 0x87e18682c9060a 0x8de0ec8027045d 0xbfc11b810f0e09 0x8de057830d0006) (w 0x8dc180804b1671 0xc34164821f015e 0x8de0ec8004843f 0x9dc38281d90455))) (q (q (w 0x7d452b8301021a 0xb2418689010006 0xb9e08987a28493 0x87c3d981b3046d) (w 0x8de3d1830d0492 0xcc412581d30009 0x8dc382849b017e 0x240412482e71152)) (q (w 0xb243d981b30f46 0x1d92002c21f061a 0x284210fca5701fe 0x294c51442378402) (w 0x92410087ae8493 0x84c14580590e86 0xb240da81b7154e 0x87e10f80050f12))))) (q (q (q (q (w 0x16943d782370f55 0xc1648a53043e 0x1eaa10fc0050f12 0x123411b862b0e12) (w 0xa643dc87430bfa 0x6d4553828b0536 0x1eac2fe82368493 0x9242d385a50f72)) (q (w 0x87c18587950f5e 0x87e00287890006 0x9263e08b930f45 0xf4c24d897f0031) (w 0x176c2c3858503fe 0x1eac2b6824885cf 0x169c3dc87af0b4a 0x164600287890493))) (q (q (w 0x6843a1829900b5 0x2a9c45480e1025a 0x6d40db821300a6 0xc3c00287890b22) (w 0x15b45c9405b81fe 0x2a6408a8b2a8baf 0x98c384c24b06ee 0xd3c18582c91582)) (q (w 0x1c560d9821f0f66 0x712463c6511625 0x20cc20a85630a56 0x13f43d384d50352) (w 0x19942798a7b0f3e 0x2c4c2ed85dd0f7a 0x1e5414d87b9091a 0x6cc2e488c70e2a)))) (q (q (q (w 0x14c55380030f66 0x16c3b280590e86 0x16440da81b70426 0x1c563d180050f12) (w 0x135410182e70d59 0x13fc5c985fb1486 0x18ac3d783ed0ada 0xa6c3dc848d0c62)) (q (w 0xb9e14587b30f2a 0xd3c56081e10e11 0x6cc32882e70616 0x1e2400182c90f66) (w 0x105a10fc21f000a 0x1e9c1e3848b09aa 0x87c3d580230af2 0x1643a187a30e2a))) (q (q (w 0x84c029805b0eca 0xc0da81b7154e 0xe2c880050f12 0x3c00a80190e09) (w 0x124c2688b1c800b 0x87e2fc89c680b7 0x13cc2e4833b0cf5 0x62c2aa861b0742)) (q (w 0x2e42173c29f08de 0x74c11544ff8ada 0x1c160c1839e8b23 0x1c26349863d0999) (w 0x2cea38ac4d50995 0x28523a1c7ab0b42 0x28ec525834f06f6 0xe0018790869f)))))) (q (q (q (q (q (w 0x2c22419c3811295 0xf5c25d48c78006 0x16b45a049018c9e 0xcec598494b8b62) (w 0x28462ff8bb492ff 0x28560fe83f10b31 0x161250fc0c105bd 0xb3c1804a298886)) (q (w 0x290e4de87649477 0x292e00189bd0f19 0x1a840d284e111e9 0x113413385ee91eb) (w 0x1e340da82de94ab 0x2a9e0608a6b8006 0xb6a560c63d0975 0x2c961da8b098676))) (q (q (w 0x4ba595c60114f1 0x11642b54b3180f2 0x122426d856a9673 0x2d061678a309677) (w 0x2e8629384690aa5 0x19a25d5c1890741 0x1ecc0024bb589fa 0x2ebe07d8bae800b)) (q (w 0x84a5e3c1010f45 0x14c18a87890492 0x3040db812f0262 0x1e440c681b514d6) (w 0x68c1da41b7978e 0x1e8c26c81b68427 0x9264de879e836f 0x2f1e001878d0a42)))) (q (q (q (w 0xc3c681b51611 0x2f3632a87c09793 0x19245e68b090ced 0x2f1c001878d036a) (w 0x15ea584c1b70eca 0x124c32584bb078e 0x29ac06080cd0f3e 0xc3c687a3036a)) (q (w 0x1eac5e484490b92 0x6dc3b28bc71612 0x29ae26c88e08af7 0x2a7e249864b153d) (w 0x133c5394b098a42 0x1ef2539c4930c96 0xd9448f457b8af6 0x2f26463857a978f))) (q (q (w 0x6cc32e86b91649 0xc3c681b50f66 0x2f243ca87910702 0x17e43d747b38f82) (w 0x1e441c087b30d1a 0x6443e08bc90f2a 0x24323d9cbc90f2a 0xcec3c887c10626)) (q (w 0x1e340da81a305b6 0x290c5e487950006 0x1d0a486c0030f1a 0x1ecc3dc84d1163a) (w 0x24343cf84930af6 0x6d416f80c10f46 0x20fa2bdc0030f1a 0x9243b2474387da))))) (q (q (q (q (w 0x1e5446387bc8493 0x136426882488f2b 0x926001878d0f46 0x1ece0378aa70265) (w 0x6cc083831514fa 0x231e3d1849b0492 0x1e7c4638a4b0ec9 0x1b9a463c7a30926)) (q (w 0x24363d1857b0b3e 0x24543de894b0dcd 0x7ec16f80c1121a 0x1f04124857b036a) (w 0xc3c688c70f46 0x1b9e3d78a4b0f3e 0x1e5634b869f0f29 0xb440fc87b30849))) (q (q (w 0x150c1818307000a 0xc5426386850a7a 0x231c3738765020e 0x9242bd87a30366) (w 0x1e542bd40058f82 0x1600287908367 0x1eaa0d9c1b30f81 0x169c2d287b90bae)) (q (w 0x1f0400287890f46 0x18843de457b8f5e 0x107448a8b130a4e 0x46c3cf8493163a) (w 0x1e8c0db8765137a 0x1ebc0d987a70492 0x6d416f80c105b6 0xc3c6857b16aa)))) (q (q (q (w 0x1dc2001c0050f12 0x11345c44005824a 0x49657180048237 0x87a0d9c6991689) (w 0x134453b41b58d2a 0x87e26f8b9a836f 0x2f1a124c4d9175d 0x1354587457b8d46)) (q (w 0x14a632485288c43 0x1742342c6951765 0x136449b45d18a02 0x1d961858a448dcf) (w 0x1cb23b8c0091081 0x1934555472d8ca6 0xd3e34e834e8f13 0x1ba23c6c6a5145d))) (q (q (w 0x9041634791852e 0x19c3b842c5858a 0x106e214841a858f 0x102214c3911539) (w 0xd437c40418a02 0x169443f46f98826 0x174e00c85d28ee3 0x5923cac1130ff5)) (q (w 0x73416f479f94aa 0x1e9e34b89628f47 0x11223d5c69b15f9 0x195432347af888e) (w 0x14540d5856a8f67 0x1ee6353848909b6 0x1ef603181f9045d 0x1f0608280fb0e79))))))) (q (q (q (q (q (q (w 0x13321fdc3fb096d 0x13e425248418932 0x14044cd84a4918f 0x24de302859a921b) (w 0x27da4a5c6050d25 0x2ce42b2499b8b8a 0x120c28c8566937b 0x27de2678be08907)) (q (w 0x28be18881fb1465 0x27ca09fc2c9027d 0xfb44fd49f3872a 0x121423d800e93f7) (w 0x184e34b86129487 0x291631a86410975 0x1afa359c0030d65 0xc37746bf8006))) (q (q (w 0x1bc600186f08ddf 0x1af2375c0030dd5 0xc11f46bd8006 0x1e0018006847f) (w 0x8f238cc0030e31 0xc557423d8006 0x292e06d87288007 0x29564318b4910c9)) (q (w 0xc1227fc5ab09fd 0x16b42cb4a778b1e 0x1f4253ec56d03f6 0x18aa54ec8630392) (w 0x1b1a553c26304ae 0x1eda359c05d0d66 0x21dc00c800f002a 0x178423f86268d8f)))) (q (q (q (w 0x148c287878090ef 0x180c27287809557 0x112c34c89ff1542 0xd7c326840b1192) (w 0x131a464c3870efa 0x592557c49b021a 0x1eba0b1c16302ce 0x2cac4ff4167888a)) (q (w 0x8c4014822a8f5f 0x251e31f894695c7 0x2bf6133826502c9 0x295a4d1c1bb1345) (w 0xc4c1814a57861e 0x1622587c645020e 0x8fc0124b1383c6 0x7f41fb8598804b))) (q (q (w 0x21140fa897a847f 0xc3c528497b860e 0xe2c3494a5181ca 0x2cae26f84b4964b) (w 0x112259cc3d901ce 0x13f42534b458a36 0x2d562d485969693 0x1612515c1871455)) (q (w 0x2ad41814b898b6a 0x67c0bf4ab58602 0x2ebe08381349737 0x4bc06f80d30781) (w 0x124c4fb4bb38342 0x192c2498ae893ef 0x2b6c44e4bc78a26 0x2f26164830095b7))))) (q (q (q (q (w 0x10525e6c6390601 0xe7a5e7c4d900ea 0x13e43324bd38312 0x2f661c98a0497af) (w 0x2a3a5edc1010995 0x81e1048207009e 0x13125b5c04f16d5 0x13441034bdd8a6a)) (q (w 0x1ce63788738840f 0x86611182190b11 0x1b8a111c4fd132d 0x173438c46e38d7e) (w 0x16bc31445cd8b9e 0x2fa601981e697cf 0x158a5f5c4fd1571 0x2fb628a8535099e))) (q (q (w 0x24925f7c6bd0e5d 0x249624b82d10212 0x158a4f5c4d513d5 0xa6c1cd4bf18916) (w 0x2fd618688a897e7 0x158a2c0c1890b01 0x44c4f4456389b6 0x1a9428d8b3493d3)) (q (w 0x277607689dc97ef 0xff620283fd0b11 0x2b6a202c5150969 0x171643485c50b8e) (w 0x22722e3c5470e0d 0x171640685c50726 0x2d3a406c4d91575 0x136459848698316)))) (q (q (q (w 0x11542288618913b 0x2b6e29d86129577 0x822598c6971541 0xe4c0bf804904fe) (w 0x2d3e29d81931796 0x6d2366c6cd00b9 0x1a144094bf98726 0x2f2a5fdc807101e)) (q (w 0x2ff640888a30592 0x5da5ffc6151125 0xd845424c018276 0x263418441218242) (w 0x192435283b51222 0xe544e3498d8b8a 0x2a1c4024c038c0a 0x301e0e88210980b))) (q (q (w 0x2f7a333c33f0ccd 0xa6c5524bdf8626 0x302e543880e9813 0x1dac3c288c90f0d) (w 0xc4c1c083029193 0x303e1018598981b 0xddc1be81bb0495 0x30462e28303060a)) (q (w 0xb82281c5af0a05 0x2dda609c1c30686 0x1424c6c98d0c92 0x17e45404b77811a) (w 0xc4c0984c158b52 0x30661a082da982f 0x1a4a60dc31905d1 0x1d3a60ec17f08ca)))))) (q (q (q (q (q (w 0xe0457c474f805e 0x6f40dd830095f3 0x15b42fc8b54983f 0x30861c0868e96ab) (w 0x1de2611c3131465 0x3fc5704c05980a 0x1dbc543882a95c3 0x309e30287a6984b)) (q (w 0x1662614c5a90b09 0x15b46144c2b8b56 0xdee2e2837a9853 0xe0a125c5c50495) (w 0x17143ff43838b8a 0x25ce2e289728fff 0xd624c7c5c5131d 0x17141aa43598b8a))) (q (q (w 0x25962e2896486ab 0x1d92501c5c51405 0x171448d47658b8a 0xe2e2e2838a9237) (w 0x25a253cc5c514f1 0x171454649698b8a 0x21162e28844951b 0xbca007c5c5001d)) (q (w 0x171448842f38b8a 0x2ace2e28ab29223 0x6200ac5c50029 0x17142a640198b8a) (w 0xf262e283c88a9b 0x1ae2396c5c50e59 0x17141a746b98b8a 0x101e2e28406869f)))) (q (q (q (w 0x26021d1c5c50745 0x17140e249818b8a 0x2b0e2e28ac2838b 0x2b12373c5c50dcd) (w 0x17143c64ac58b8a 0x27b62e289ec8f1b 0x20e2496c5c51259 0x171441a48398b8a)) (q (w 0x245e2e28916906b 0x174a521c5c51485 0x171459245d38b8a 0x268e2e289a2964b) (w 0x25ea3d7c5c50f5d 0x2d4c44b45c58b8a 0xc2c18c876c92f7 0x309661287fa985b))) (q (q (w 0x21f2617c6a70ec9 0x1f32602c7ed180a 0x308c3ce4c31801e 0x15dc506866c9847) (w 0x1b3c1794a0d8b96 0x17ba179c35f0c9a 0x3c433d844d15fa 0x643ce40f182ca)) (q (w 0x6439d4c33801e 0x11cc48b800f186b 0x1934078491788fa 0x209a078c36b0caa) (w 0x1dc2074c378322 0x30ee2d9840c9873 0x21e261ec3930601 0x30c261fc69f0d3a))))) (q (q (q (q (w 0xdea618c019002a 0x31061d983b9055e 0x16dc0eb85df0b0d 0x75c2ef85889887) (w 0x6ec61145b78b6e 0x5c0de800d0026 0x17161c985c49847 0x311600780190e51)) (q (w 0x311e1bd8839076d 0xee41d983771071 0x29e441c8a968773 0x2a321a9c3b906a6) (w 0xe5412543b98e46 0x2a36066876c8e47 0x19b254bc07b0071 0x16b45ce4c49868a))) (q (q (w 0x3c00a8c34973b 0xcf41a186ee986b 0x1de406687ec9897 0x6f40dc82ee989b) (w 0x3146143817e989f 0x314e3c180cd0fe9 0x2e724a5c3951295 0x1e5a62ac65103b6)) (q (w 0xd8462347978716 0xd4634f8c4106a2 0xd42620c2a5013d 0xacc12543518622) (w 0x311e2dd822d054e 0x92a611cc230745 0x5940af80810276 0x307c1a8415f86b2)))) (q (q (q (w 0x92a1a8c3810622 0xd4a1c4c38f0712 0x1dba62bc3110356 0x117c34548c99192) (w 0x19ea62cc3f908ba 0x3ac3b94c5b95fa 0x16ec3174c5d81b2 0xb445f14c5f8912)) (q (w 0x17e4159862898c3 0x546224c638b62 0x30ce00a8c32988b 0x2f8a632c3770495) (w 0x318439e4c678592 0x31ae32188da98d3 0x1efa5f1c5b317c6 0x92a636c1b91666))) (q (q (w 0x1a9462b4c6f8672 0x31961be8c6498af 0xe82638c4e11785 0x283c53e4c73849e) (w 0x11e42b34c75907e 0x260263cc6a118ef 0x26441254c7b8d4e 0xd6462d4c7d8712)) (q (w 0x190c184838f0712 0x2f8a62dc63b0c6a 0x1ae41da49299252 0x31fe08d803897c7) (w 0xf542074c818b12 0x149c52e4c8388fa 0x3216143817c94bb 0x165a4dcc1d71371)))))))) (q (q (q (q (q (q (q (w 0x26243cd4c878bfa 0xf1c252479b8496 0x322e2f4824a9913 0x3236070835505d1) (w 0x323e28485190031 0x185a648c3650fc5 0x1a4a649c61b08a6 0x146c5b74c958c0e)) (q (w 0x326630187a6992f 0x326e2ee83d30b11 0x321e12589a3190d 0x1a4a4b5c28712d5) (w 0x162264ec17f050e 0x327e2dc81dd07b6 0x8b24b5c96b02fd 0x327a541c1d71506))) (q (q (w 0x31fe0ee83db18fe 0x1cea505ca0b0781 0x2efa650c109021e 0x11842074bbf8b5a) (w 0x140427c87189947 0x2fbe5f785d48a03 0x25624c8c38d1321 0xe3c1844959830a)) (q (w 0x329e23f8630994b 0x1862654c6430b39 0x266c2c74cab88de 0x2df24cdc301059e) (w 0x2540534b7d8b72 0xb7c1a181ce995b 0xa9412541cf85ba 0xd644764caf8562)))) (q (q (q (w 0x152461948ed8a36 0xd6433b4cb18a82 0x2bae0668aea9967 0x230a0d9c1b306f5) (w 0x118c5504cb586ca 0x264a65bc6550d1a 0x61c5c74993830e 0x32ee14083069973)) (q (w 0x92a65ec5fb0b35 0x15c42544cbf9462 0x6d42f1838a8ae3 0x330e12f81e69983) (w 0x162a317c5fb0c5d 0x1662662c3db03ca 0x2edc2e94cc78096 0x161432b86b907a6))) (q (q (w 0x291c4dd45d38b0e 0x14a431d85d29377 0x174e2ed86491472 0x165a523c60513fd) (w 0x169c3e24bb78c0a 0x3e43ff4cc98fea 0x7745ce4ccb98ca 0x9ec3054b9d87b6)) (q (w 0x65c07f8a5e84f7 0x4ec32c89c4999b 0xd8c1bd8a46938b 0x16d42e94a4794f2) (w 0x333e1c18be28ba7 0x334631485fd14f1 0x32f2294c5290d71 0x178c6314cbd87d2))))) (q (q (q (q (w 0x92c4d18bb698c7 0x25be1e9896e976f 0x92a317c4750c5d 0x5042784cd38bc6) (w 0x335e31b863319ab 0x92a580c5fb1601 0x18044964b419682 0x19ea66cc35906da)) (q (w 0x1c8a66dc6570a1e 0x11dc050438d871a 0x24b6302892c8e47 0x337623985390ac1) (w 0x48a66fc0ff0269 0x338e02c8ce1830a 0x2d02645c6591915 0x2d0633d85e90712))) (q (q (w 0x33962f385230ce5 0x7ca673c5411889 0x322c22446e38dc6 0x3292645c3590cee) (w 0x97c2c64ca58402 0x312e1488c4a99d3 0x274a675c605046d 0x31461c980ff18a2)) (q (w 0x148c2408083089d 0x26da676c5e707a6 0x13bc24f49b781be 0xb3c4ba8339017a) (w 0xce626a89fa817b 0x294224fc53d1081 0x133c5e344ef8592 0x27ee1868c669083)))) (q (q (q (w 0x32f2528c5b51935 0xc543de4bc78b5e 0x27ce2a489f28f7b 0x2fb2604c5a71811) (w 0x6ac1a84bed8326 0x319e3288cc486a3 0x3392580c5af1601 0x151c2a64c9b8c92)) (q (w 0x1e6e1aa879a8a9b 0x20ca63dc1ab18f5 0x1cc63f48338d3a 0xd4e188835298ff) (w 0x336265ec0171995 0x19246454cc58d2a 0x25ce62789729917 0x17321dec3bd0e2d))) (q (q (w 0xe1c09045cd8b7e 0x1c5e3248b408243 0x240e326836b1205 0x308a419c3111065) (w 0xc4c65e4b418626 0x48634e81209847 0x283238bc3590e2d 0x6fc62d4c4f8b42)) (q (w 0x2a8461389ec98b7 0xdac28d8788984f 0x22560cc88948f13 0x19dc224865919a5) (w 0xfac2084cbd86b2 0x336631f83089997 0x29361c48a4d18f9 0x339623e8473001d)))))) (q (q (q (q (q (w 0x210a1b9c37311c9 0x17da421c5490c06 0x4f40bd45f78e72 0x33be02284108e73) (w 0x32562a483951929 0x224a391c0950e45 0x203a678c7d90b4e 0x2e7a679c7c70b4e)) (q (w 0x190c1814cf588e6 0x6d4631838a99ef 0x6fc4124c638d2a 0xc542e24c6398c6) (w 0x33ee087873c99f3 0x5400c800f0789 0x21fe504887e99fb 0x282632182cf176d))) (q (q (w 0x33fe0fd838b0602 0x1f3263ac28518e9 0xfc0f94d018212 0x36c24b8914807f) (w 0x43c0308b7683e7 0x32da48ac20307e2 0x291c4614b778702 0x341601984b49a07)) (q (w 0x24461da82a91221 0x192c32a883b1169 0x22d619e823c9077 0x341e0de81bb0609) (w 0x3426350869510f9 0x312e1ce8c4b073d 0x342e03d80ed02c9 0x4f40b88a430141)))) (q (q (q (w 0x290e04a817e82e3 0x16ac4ae4d0d8a72 0x11640534d0f8ada 0x92a22cc09502fe) (w 0x7744e6427784ee 0xf0446d4d118ada 0x31d453e4d13878a 0x23b441d892c94fb)) (q (w 0x5c241dc5130d2e 0x15e20b8c07b0326 0x14ec61345798042 0x275a476c6550d2e) (w 0x11ec1dd492d81b6 0xd0c63982e088f7 0x192c2908cb293af 0x19041fd8a44984f))) (q (q (w 0x5400c83be87f7 0x31ce1f183dd0862 0x244263ac1890739 0x59457e803118ca) (w 0x2fdc33b8ac106ca 0x14841b286a50356 0x12544d540318182 0x23b2560c5210cae)) (q (w 0x300c61348ed8a42 0x252400c4afd8caa 0x309e662891e9807 0x57a659c5ed0495) (w 0xa7c3a3415f831e 0x3e46304cc58536 0x2340504c61862a 0x10fc22d80148143))))) (q (q (q (q (w 0x19642f18cce887f 0x12ca667c6770892 0x3456325850b092a 0x192c2908191199d) (w 0x345e3228300999f 0xec2667c365199d 0x1eba68cc2bd062e 0x27b21bdc36306f6)) (q (w 0x2bd23d7c655072a 0x12ea57ac64b0a42 0x2c2a25dc58d17d2 0xe1c5a14be98a5a) (w 0x142c28e86c69687 0x144c26d8cdc9a37 0x3476239856099bb 0x347e26d847d0ac1))) (q (q (w 0x54690c4310785 0x7cc4ee863d1936 0x7ce2898c7317c2 0x288a5f0c5371931) (w 0x2ce425b812f092e 0x3dc1df4c9989be 0x137c64c84b501fa 0x3de07185211672)) (q (w 0x92a317c5af0c5d 0xc4c66642ad855a 0x9741c382129673 0x32461b58c908427) (w 0x2c7264cc29d0c35 0x293c3944ccd89be 0x4b2527c18f15e2 0x80449b4d2380be)))) (q (q (q (w 0x34966048892926f 0x226a605cc0b0fe9 0x12d2693c8230d32 0x3112694c4df01c6) (w 0x1612695c48108ee 0xf5c5954d2d8b56 0x34be18789729657 0x222a07bc64b01ed)) (q (w 0x2e32698c89b036a 0x1abc2244b8d8d46 0x1e42dc84169a67 0x2f5269ac3d709be) (w 0x17045ff4d378a42 0x63407b4bff8b7e 0x32b623b8cac81ef 0x1042667c6a3199d))) (q (q (w 0x25a269cc5b907ae 0xb2418683690f2e 0x27540e685788f2f 0x208c57c880a839b) (w 0x31d41b78c1e8af3 0x1e5e186833b0f2e 0x3040e989991089 0x1e5c09f89a10d9e)) (q (w 0x33ea09fc30d0592 0x842be46cf8212 0x86c184457d803e 0xf123cbc64319ee) (w 0x33a425d4999821e 0xbe01781e68977 0x1ebe34b87af11f5 0x2e3a47dc4951359))))))) (q (q (q (q (q (q (w 0x43c18449d58306 0x2cee0cf8b3a971f 0x33a623a847f001d 0x5f25f8c1a917e1) (w 0x1bea67dc45d08c2 0x16cc50a4d3b8c86 0x111c33d4a158c82 0x2e3e1018b8e9a7b)) (q (w 0x2f260fd830d1791 0x34fe0f283e30b19 0x164c6a0c45f0c15 0x18f466c84cd0502) (w 0x219a6a1c68f0d22 0x226c44588930f5a 0x29aa3d6c7d91016 0x13542624d45820e))) (q (q (w 0x92a6a4c5331a8f 0x19741a58595048a 0x101c346863b0cb6 0x9161c0869d0bf2) (w 0x33c42d087431101 0x167c122834b9126 0x31ac5174cf18f6a 0x13540118874945f)) (q (w 0xf1c0e4840d0fe6 0x16fc2b782a10aee 0x18f46a44c6b90ce 0x6dc42b4d4b9402) (w 0x225c4bd84f309fa 0xed453288c2836f 0x15e452386490a4e 0x352c43a81b71a4e)))) (q (q (q (w 0x2f3c3bf8c6b1102 0x28bc3ec829d0eba 0xe041cb87b507da 0x2ffc2348aa50516) (w 0x219c44d889319e2 0x41c3bf41b79016 0x7243f980231532 0x21d43ec88810aee)) (q (w 0x6dc6a585b30b56 0x33c41c085bf07da 0x202c433889b1116 0x1fcc53d8856836f) (w 0x25ec44184f309fa 0x219c2df8d31112e 0x175c1a545799046 0x2c2c31d8b928697))) (q (q (w 0x226c299888b0d36 0x15e24bdcd2510af 0x25ec43a8d250726 0x27ec41187d90af3) (w 0x219c44d888b14ce 0x226c2bc882292f7 0x72411c457990ce 0x6dc12285a91102)) (q (w 0x226c44587b50af2 0x16cc2cc42399016 0x1a242cd457987da 0x302441146d38da6) (w 0x80c393810d14ce 0x224c3ec8c670b32 0xfb42eb87430b56 0x226c44588810ada))))) (q (q (q (q (w 0x1d0c3ec472790ce 0xd2c39387f30472 0x219c44d888b1102 0x135461d434b9016) (w 0x215c5ff846907da 0x1c9e15083c71116 0x1ed40db85b10489 0x6de445880b1136)) (q (w 0x1d741f680771159 0x224c5ff846908de 0x21d4441889718c6 0xf1c0db88230e4e) (w 0x16fc11c87d90542 0xd2c40588671136 0x16943d641b79116 0x25ea11cc34b0b42))) (q (q (w 0x8e40db87f30226 0x13120dbc8671016 0x279211cc493099e 0x17ec54042a18316) (w 0x1c9e08383088697 0x185a3aec43b0ba9 0x2dba2d1c5cb0b46 0x25b442747ad8a0e)) (q (w 0xc4449747b59582 0x3fc1c787389017 0x5ec31b89ec90af 0x215c09e865709e2) (w 0x135c0cc80ff0f4a 0xd6242bc7ad0a0e 0x18dc4d5488b8f4a 0x195c44586771127)))) (q (q (q (w 0x225e01e81229117 0x222e4b685071115 0x7d413f8b9b064d 0xe3e1c783090606) (w 0x224e28386571125 0x33433b833b05b9 0x44c4a187eb0eee 0x24be32b89429137)) (q (w 0x24bc1c786451355 0x215c44588931136 0xe3e32b85070f6a 0xe3a42bc04f0611) (w 0x30821c7c6a50a56 0x14bc3da488b8a5a 0x9743d28c648f6b 0xd94189894f0766))) (q (q (w 0x3341d487d09127 0x1e94431877706a6 0x192444989090fd6 0x195c28383650cee) (w 0x1a941c78bf70356 0x195c1c78af5109e 0x1aec18043538d4a 0x31941d885290586)) (q (w 0xb241af86a503c2 0x31b4185878d1666 0xc2c3c4838f8cc2 0xf9c26246578d4a) (w 0x59c4de84308d77 0x27dc28983650356 0x1a943d287a1099e 0x7144fe83be8f13)))))) (q (q (q (q (q (w 0x27dc4208b7106ea 0x1e861a98493099e 0x218c1d4864b0061 0xc63d087eb0fa2) (w 0x11341dd853118f1 0x2fdc0d581650f3e 0x214c1d480c106ca 0x213c3e787e90a36)) (q (w 0xd4c32b87890062 0x2a2c1b1802e8063 0xf4c2f3844f0892 0x3472017c6a508fa) (w 0x1a9401783bb0a62 0x213c1a9851b09aa 0x2e92017c0310cae 0x7cc2988239155e))) (q (q (w 0x7ce24984cf1082 0x12ea11cc6a519b9 0x19cc565863b0c7a 0x8e463980ad0bce) (w 0x1924017851303e6 0x1a9432b87890062 0x1e2462b402f86a6 0x315a017c02f06a6)) (q (w 0x44c4a640318f4a 0xc6018831118ae 0x3040668b5d0fd5 0xbcc4ea875483e7) (w 0x1a94185838f0f1a 0x7cc01887d10f4a 0x2b211cc02f0eee 0x17a42f38c651a1a)))) (q (q (q (w 0x474079835317ee 0x1643aa87a50362 0x1f443bb81f30246 0xb7a179c02f0062) (w 0xbcc54e877703e6 0xbc11c87eb0062 0xe3e1d4886285e7 0x1d540798059023d)) (q (w 0x146c1b28911131a 0x218c32485e918ca 0x1fac3e887a50752 0x8e45fb82f30306) (w 0xbc018877703e6 0x135435d402f8d4a 0x14c444240318a62 0xf0c5ee41f389aa))) (q (q (w 0x5400c800f038a 0x6ac50c81f30862 0xbc26a83530d4a 0xf0c5bc80ac805f) (w 0x10c400c800f0782 0x31c450c851b137a 0x6bc1a986a509c2 0x1672017c02f0626)) (q (w 0x1eb211cc4c50c82 0x40409a42f38a56 0x135429a8c9686a7 0x143447d43bb8d4a) (w 0x180c1f985948977 0x45408683be8caf 0x1a26344860c8d4b 0x44c18482210605))))) (q (q (q (q (w 0x14cc59842218712 0x19ec32a86ae8d77 0x13c5aa47898892 0xfa41a5404f982a) (w 0xb4408680be8697 0xf0c26240bf8936 0x1ab4318478d8782 0xcec48982ec8f3f)) (q (w 0xa1453b47a185ae 0x1ffe12082010ffe 0xb72015c02b12cd 0x1bc6894841868a) (w 0xc540fd822f0f7a 0x6fc2cc47bd98c2 0x14f461841bf8376 0x142421848858a86))) (q (q (w 0x224e1a2839a8863 0x1e9a218c5190861 0xa6c2d1489b8a66 0x1cf445d88fc91f7) (w 0x4c00b800d0f32 0x5c3cc84d907da 0x1d9c3d88013001a 0x195434a8a388ecf)) (q (w 0x23f628c8b848f63 0x1c2623084650e11 0x227418f490982fe 0x144450b489d8262) (w 0x13de27b86649223 0x2f2a489c5050ac9 0x6ec0de892f8226 0x259e26d84b6929f)))) (q (q (q (w 0x3400b894f0f39 0x5c00687990026 0xdfc18440138026 0x4c3e1494f8226) (w 0x25ee0898a4c8027 0x4c1e183c11a8d 0x1364264498d8a6a 0x22ec00983c30782)) (q (w 0x263436381890f02 0x4c212842b085e 0x11246528358931b 0x151c2664947928e) (w 0x35224eac8bb1357 0x279600983c30782 0x27de2628ba1081d 0x1f343ce864d027d))) (q (q (w 0x3cc4d5413f914a 0x27dc26c8773027e 0xf0c1e083bf00ee 0xa6c3948bb90036) (w 0x2794363898d073e 0x4c21784250856 0xf0c1df82c0827f 0x134461c42c18026)) (q (w 0xb04279855508d2 0x1b1c4c683c1077e 0x10bc212842b13ca 0x4fc398864b0026) (w 0xa6c3948bb90036 0x2794363898d073e 0x4c21784250856 0xf0426884c8827f))))))))) (q (q (q (q (q (q (q (q (w 0x1cc2160c0130786 0x13341608527041a 0x1cec4c683c30782 0x109421589e50d8e) (w 0xb060898013085e 0xb0209fc79d027e 0x1eca160c79d0cc2 0x1cea3d9c2c90c9a)) (q (w 0xf0c3ce87b30582 0x2bb2160c013078a 0x1cc406086331702 0x1ac4111811d0d1e) (w 0x133407981010ee6 0xefc33083450a8e 0x1b1c4c683c30782 0x1094215839713ca))) (q (q (w 0xdbc3088013085e 0x4fe16087cd027e 0x1ece00984d10f19 0x1ecc4f2c8a50e61) (w 0x1ece16087cd131a 0x1cc24f2c64b13c9 0x47406080cd0972 0x3cc3d984c113ca)) (q (w 0x4c4c683c3077e 0xb043e6813f0e76 0x4c1e183c11356 0xf0c1e089d4827f) (w 0x4fc3b942c18026 0x1afa09fc73d0582 0x10d2062c0c50196 0x194c25942c18226)))) (q (q (q (w 0x1afe2a3873c8983 0x1afc26681130f39 0x1afe00983c30782 0x2b2398c08102b5) (w 0x1094215842f0d7e 0xb24323442f8026 0x101626e84048f67 0x2d824c6c53116c1)) (q (w 0x1a5c3d649d58a56 0x279624084108f5b 0x27de2068a2912c9 0x110c0f380290821) (w 0x25964b2858504c6 0x18d431d84451a79 0x299c0258a32942f 0x1e62514c2c90616))) (q (q (w 0x1e62517c0d501ca 0x29b251cc0f90206 0x1840504a4781d2 0x29b601b8d0494cb) (w 0x224a53bc1a71609 0x1c2c1e64a818536 0x42c088873c879b 0x3044167824a8e17)) (q (w 0xdd406d873c9517 0xcc26884931026 0x31ca54ec85f00b6 0x1c7426484e508ba) (w 0x118c2654aa58926 0x43458b4ac188be 0x2bb666386fa9597 0x2bd628f850d001d))))) (q (q (q (q (w 0x29b42888505001d 0x1c2c28a8a6c960b 0x29dc3b14b17899e 0x14343c386251326) (w 0x204c41581070a3e 0x13cc0798669068a 0x2cc429088a29663 0x1f7c3fc81e904ae)) (q (w 0xa458b887d146e 0x28de011878683d3 0x13445364a3d947a 0x1f7c01b8a3d03d2) (w 0x7b20f4cb1710fa 0x21f40f487c1146e 0x22420f4c7df162e 0x1e1c26987c191c2))) (q (q (w 0x1f7c24981ed0046 0x134e42f8a9d03d2 0x139422e851f0c49 0x124c53684c9098e) (w 0x2a740f484d309a2 0x14c426344d390be 0x23862678493160a 0x189439e853107e9)) (q (w 0x12e4288850501ba 0x23840f686530982 0x224206ec4cf0926 0x133c29a87c30e3a) (w 0x134c43e80dd006e 0x37642f8a9d03d2 0xdc38584930f81 0x291201bc85f09a2)))) (q (q (q (w 0x1cf42bc84e5015e 0xa4021821d0c4a 0x1034209847508fe 0x134421a83ed083a) (w 0x7a62cf89851122 0x228a0f6c6530e01 0x12e4325821d9646 0x148410e43f59142)) (q (w 0x124c0e084b31142 0x1fe450f83f4843b 0x124c0e0821d0ca6 0x13240218230843b) (w 0xfd62d883f703fa 0x14745658b4b0c49 0x345425c84b30066 0x1e7a260c4930c96))) (q (q (w 0x1444225844104ae 0x27ec272862503de 0xcc56584c71696 0x16c424984b90966) (w 0x2eb43fc44cf8982 0x70441584cf0ca6 0x228c44481e9043a 0x2b2c63444c18982)) (q (w 0xaf418883f515c6 0x22442d881fb0982 0x2224249821d1026 0x2a7406e803703d2) (w 0xde42f84d110be 0x37612a82530741 0x56a0f4c56d0b31 0x7b205bc0af016e)))))) (q (q (q (q (q (w 0x114423841ed892e 0x21ba10ec5550aa2 0x14ac2764037806e 0xfd628684b684a7) (w 0x158a202c0e30809 0x93c17044718a2a 0x2cc1e0424f84a2 0x1a6c5b642518066)) (q (w 0x624293820c8983 0x13f40208554899f 0x134e2f28ca68083 0x3a282c0fb0991) (w 0x268a0e2c1c507ce 0x26e42bc87cd135e 0x19242b68b9d047e 0x167c4a08cc90fe2))) (q (q (w 0x14c620e87f0847f 0x4ba1eec3dd16a1 0x27e4346456381be 0x11dc651872a8af3) (w 0x71426445e580e2 0x124c5b883cb0a7e 0x42c3c647018226 0x1f32385c71d0222)) (q (w 0x1f32395c115021a 0x111c015478d8dfe 0xae0ee85870b16 0x9ee346827b0761) (w 0x4823cfcba30ad1 0x11ac19b47c18a8e 0xd842fe898e8f87 0x11fc4b043619406)))) (q (q (q (w 0xaac53c852891c3 0x131c27586468a53 0x191a059c0af0166 0x12e42738aa50172) (w 0x193c24980b3096e 0x177461440b38ada 0x2e00580b28973 0x191c306824705a9)) (q (w 0x13ac442859d151e 0x124c5b58b6107ee 0x143457440b3884e 0x1e3c00580b30f9a) (w 0x2e2b6864f0926 0x30c4639851f0965 0x2e32784930016 0x124c00583f30de9))) (q (q (w 0x2e4c3fc400b89a2 0x1332005c00b0ada 0x102425a40b38226 0x44c0c8817a85ab) (w 0x109e26c897c8813 0x30c2275c3ed0fe1 0x1a4a37ac4730672 0x22cc4574961990a)) (q (w 0x22ce2ef8c28915f 0x17e443b88851615 0x8fc2cf86550d2a 0x187433b423f8fd6) (w 0x8fc3fc46778cf6 0x1a8c294423f8fe2 0x6ce0d98cb68a53 0x6ca43bc9e70ff1))))) (q (q (q (q (w 0x4044a941b38d32 0x34ec5ce842e92a7 0x191c02580b905fa 0x25bc6188499093e) (w 0x15b42d585990c06 0x1fac32483ed09fe 0xbf426640b98caa 0x2e43f842fd8c8a)) (q (w 0xa042cc40b98ff2 0x18341f6856d0b56 0x135449c46098c12 0x1a5c2458b569273) (w 0x122e3a487ed09aa 0x263e3f581130fc1 0x1fac0c481850915 0x173c56e86168917))) (q (q (w 0x1fcc00145cf8ff2 0x1e242918c308007 0x133434986370c06 0x9cc30b85470b92) (w 0xcac1f6849f0006 0xdbc35d85cf0676 0xe5c30883a1073e 0x1fbc3fc8655131e)) (q (w 0x19843f5823f0172 0x13ac26640038fe2 0x263c3f587f9110a 0x59c3408b908173) (w 0x16cc45684cd142e 0x2e424087f107da 0x1dc3fc898f0fd6 0xa7c3a4829b0f8a)))) (q (q (q (w 0xf0a0b3c33b0006 0xfb450a88ad07aa 0x1dc3c784810fe2 0xa7c3a4829b0f8a) (w 0x1fac0b3849b0006 0x1fc42d98656847f 0x190424c823f1862 0x1f143fc87eb02ce)) (q (w 0x31ba0b3c0030536 0x29c1ac8081028e 0x11dc38486070146 0x1a4c32284991862) (w 0x19543c788850172 0x1f1403b828b131e 0x1fac14f87490536 0x20c4d840a38ff2))) (q (q (w 0xdbc051848100ee 0x1d243e28167073a 0xc145829f0536 0x28e0388a228007) (w 0x126c0518563085d 0x1dac26c88b711d2 0x263c00181830916 0xe3f5878f0ff2)) (q (w 0x1fac00188770fc5 0x2e627587ea8007 0x32f42248cd719a5 0xd6448f8c310a1e) (w 0x2d1c59f82850f1e 0xc3fa87f90d2a 0x59e3f587f90a8e 0x2e43f580b30fc1))))))) (q (q (q (q (q (q (w 0x2e60b387eb0a8a 0x8fe2ff8543167d 0x2e43208b010fe1 0xe00187f502ce) (w 0x25ea05cc5a90695 0xfdc2644167831e 0xb4408683048697 0x19c1f58d388917)) (q (w 0x13ae07188cc8993 0xaa45598a031349 0x173e32d87108553 0x258a384c69d170d) (w 0x195434789ed050a 0x21de00187f68f8b 0x1a4a456c8ff1649 0xa1430644bf897e))) (q (q (w 0xf643528434919b 0x15b42d689b88d4b 0x230608088c091ff 0x9de196825904ed) (w 0x2992107c635041d 0xde4600497b8902 0x5da1bcc18f1566 0xb3c09d83090116)) (q (w 0x268e1f88c0e931f 0x165a4afc49d12bd 0xbb417b838b119a 0x1b124d2c2c9017a) (w 0x1b1616482ed05f6 0x80411b82850611 0x6453a89a4846f 0x1664184845f065a)))) (q (q (q (w 0x5c32882c90ada 0x126c24b863d0486 0x269624e80bb016a 0xb2419682f705d9) (w 0x17c4580801885ef 0xcb62c58587088e 0x2f4454835705c6 0x18f412186510ada)) (q (w 0x127405d849b092e 0xbdc4d285968177 0x19442b680b50176 0x283c53a80188177) (w 0x197c2cc859708be 0xb2405d86471312 0x91c00b86510ada 0xb9419640bd8486))) (q (q (w 0x2f436280af1152 0x1964197865f0666 0x90c05d8647066a 0x2ee32882c90ada) (w 0x161c13280d905e1 0x15b4100824b03c2 0x2ec00b86510592 0x161c2ef88cc817b)) (q (w 0x191c12582e50d0e 0x2d411b8309060a 0x5c32882c9015e 0x165c2cc845f0176) (w 0xbc205ac56d017a 0x19440f0858704ca 0x92c0848236817b 0x5c05d80b5017a))))) (q (q (q (q (w 0x268a05ac2c90ada 0x319c05a87990ada 0x268c1df40bb8ada 0x78405e858b006a) (w 0x2d432882c90ada 0x8de1fb8c0e817b 0x3c1ab85fb0be1 0x7fc1f082f10b0e)) (q (w 0x19442b683bf006a 0x162c0f286be806b 0x2f41258995006a 0x16642ca81bf0402) (w 0x8dc05a86510592 0x2ec1f6856d0176 0x7941f0858c806b 0x16ac01a40b58ca2))) (q (q (w 0x7841b482f0806b 0x147433d40bb8ca2 0x6fe1468024817b 0x7fe14882970049) (w 0x80632881e115ed 0x8de06c80eb085d 0x91e1898381075d 0x10bc101856d1855)) (q (w 0xb963a7844e84cb 0xc2418382c9064d 0x35c073842a85ef 0xcb6167891a81af) (w 0xcbe32783d71165 0x19b413684370e31 0x2b3c5af83a1073a 0x18ec32e8bb684db)))) (q (q (q (w 0x3f607e8d228667 0x79417682cd085d 0x1eaa19ac2e90ca2 0x4ec0be43578352) (w 0x10de34c8b76877f 0x346a227c69d1685 0x16b4688449d8a26 0xa1614286888a27)) (q (w 0x27a22cac1071471 0x14b43d646478a6a 0x6e60dc82508cb3 0x26da128c37d1015) (w 0x138444a437d8342 0x19b6324896e8cbf 0x34fa343c5111a3d 0x196c44546898ca2))) (q (q (w 0x1b1624c89d48d7f 0x14123d5c5b511c1 0x137427545058936 0x2f632580bc89d7) (w 0x23b22e9c6a30ba5 0x18dc3d747ad8c96 0x202e2a489088f5f 0x1bd2204c37f0811)) (q (w 0x150c45746f588fa 0x22560c78a4c9117 0xaa241dc64b1075 0x30c16f42a9834e) (w 0x227626c889c8187 0x23ca136cb5304d9 0x20e42c848af81b6 0x7ec5e4837718ca)))))) (q (q (q (q (q (w 0x3343fb43778026 0xc4411545918f0a 0xb945284839857a 0xf4c25c42e58bba) (w 0x1a6c32d8be89167 0x23b61c58a8491c3 0xe2a484c38b1475 0x9d42cb496f8026)) (q (w 0x10ba13ac63b1312 0x4f409c8995801e 0xf0c5bc879c934b 0x138c33449af8782) (w 0x16ac1ed858a89c7 0x15b42d588de9363 0x25ee041897a91bf 0x21924dbc0db172d))) (q (q (w 0x22424dccc970a6a 0x21924dcc9b90d2e 0x92a4dcc9b909aa 0x275632182cf1886) (w 0x132c4e989d11795 0x109c26c863d0c8a 0x1ce24f4c54701fe 0x27e62a089ed831a)) (q (w 0x158a489c52f1225 0x11141f2456380e2 0x145457943e5881a 0x283e47e81c493f7) (w 0x285609e850909e1 0x404379c4d90de5 0x254a50fc547142f 0x68c4c0495389b2)))) (q (q (q (w 0x77411949818626 0x1a741c3884c9447 0xf4c4f2484d857a 0x196c09e896093cb) (w 0x15e451382c292c3 0xe041db83b304b2 0x15e619d8ac48587 0x289e32d85410d1d)) (q (w 0x28de4e88cef0411 0x2db251cc5af07f1 0x2cc5764a3b8d3a 0x28f624c853f099a) (w 0xf5c4b24a4d8ada 0x1bfa4b2c56d1a1e 0x21ec26a8339122e 0x25963278964922f))) (q (q (w 0xb2407280d51415 0x3f60ca80fc9417 0x29b608284d91781 0x204253ac2c90609) (w 0x296a53cc8a3150e 0x2a1626b80fb0936 0x2192503c363140d 0x274425f4a8f806a)) (q (w 0x1ba614986e8897f 0x1136133844d0be5 0x14c22f9c3870e11 0x1862298c7f90a8e) (w 0x255a4e8c54f14ba 0x151c20e41ad835a 0x255e3f887e90fd6 0x14cc37a84d51751))))) (q (q (q (q (w 0x1fac27984fd0fda 0x2a762a3868a94bb 0x1fc44ab8a5d139d 0x2c6a43bc7f910ee) (w 0x2f5c5b349578312 0x10cc37787190e1e 0x129628084a48867 0x2ad21efc3df0969)) (q (w 0xae4156450194a6 0xae6319868a855b 0x83238cc4430b11 0x1d45d949cf8312) (w 0x2a962658a5d87de 0x2b76211842d0a49 0x1904596802912b9 0x10842ea8bd695c7))) (q (q (w 0x75441b44218e6a 0x20de3538b3a8bab 0x276a57bc58f0611 0x18e44ea49db8102) (w 0x1bd44fe878c93ab 0x234c3fc46f589aa 0x9741fe478d83f6 0x33fc0eb822b177e)) (q (w 0xff60fd883f0b5a 0xb1c67f85d51a01 0x1e3c3c683fd0b66 0x1b4a163c1fb0ff2) (w 0x4245e545d587da 0x1b4e0fd87f905a2 0x16cc4d186431795 0x1e3608787f903f6)))) (q (q (q (w 0x9cc22984a50fd1 0x185c30d83c707b2 0x30401c839f0cce 0x1fdc3f287f3023a) (w 0x2bda252c1850006 0xe7c30b836f0bea 0x25042e584a501e6 0x1fd40c28c9f0fde)) (q (w 0x1d24145825b04ba 0x1cc55f822d188e 0x1b4c3c687cd03aa 0x7ec3c78243049a) (w 0x1f8c00187f70b66 0xb1c18d876b0622 0xfb43f5425b8416 0x1faa18dc7f9126e))) (q (q (w 0xccc592892b0986 0x7ec2d98a090612 0x1fe43c7825b0716 0xa5c14884328667) (w 0x185c30a857508d6 0x1fbc37a85cb0fda 0x1fd43f5874307da 0xca419985f50bf2)) (q (w 0x1f943f9831b0496 0xc443f180030fee 0x1e3c12d85b3058e 0x7600e80090ff2) (w 0xc6e3fc85f90665 0x1d0c09f89410039 0x1fd43f58115021a 0xe2c50483090636)))))))) (q (q (q (q (q (q (q (w 0x1fe43c785b304b6 0xb1c18887e303f6 0x96e2d78244803b 0xb1e125898912e9) (w 0xfb4442847f0dfd 0x1fd414185af09a2 0x2e00587ef10ee 0x1f8c6a284cf0ed5)) (q (w 0x14cc12286410fda 0x1e3c14185af1726 0x1fdc3f4801d0ff2 0x28f4618431b8006) (w 0x28ac3a4806d13ca 0x1fe42b68b070ed6 0x1fbc2d586f50fda 0xfb4004801d10ee))) (q (q (w 0x136431b89f68653 0x15b41f6810714d6 0x1fb427e83290b56 0x1fbc2d583db0dea) (w 0x1fdc18d87f510ee 0x1fa4004800307da 0xca60898d428007 0xcce26685930d25)) (q (w 0xa219c6550d61 0x743f587f90016 0x2e09c80be8007 0x76250831b0fd5) (w 0xfb4266849b04c9 0x1fd443b87ef0a8e 0xc39587f9003a 0x14c43f440038fd6)))) (q (q (q (w 0x2a92001c7eb0006 0x2fe083801d89b2 0x11c2001c0030fe1 0x136c4fd42658326) (w 0x11c613685548637 0x2f8a252c63f097d 0x275418144bf8d46 0x1cc51144c384a2)) (q (w 0xe00187e0899f 0x18aa298c5ab12c9 0x14ec13246678bba 0x10b621685ce84cb) (w 0x22a22e7c4d5141d 0x200a277c4ef0b2a 0x9dc31646d3951e 0x31da37ac5e10892))) (q (q (w 0x6d4432472b8a6e 0x1d262d088628e87 0x2b42ac85570de9 0x23842fc8be11616) (w 0x155e32a87a5036a 0x156628385170159 0x521afc35f0005 0x34ba362c6c5131a)) (q (w 0xb4c51846f58c6e 0xad41c183be8ed7 0xff453e42b59566 0x104a1c1c1fb0602) (w 0xd2c21743bf8d4a 0xf7e28883de8697 0xff6164830f17c9 0x10ba352c53d0859))))) (q (q (q (q (w 0xd823c6c0ed01b6 0x2e0c2174361874a 0x14be2978a14874b 0x2bd21e5c10b0795) (w 0x1bde2178af30dee 0x134424988e70796 0x14f44a489048797 0x14542b2478f8cb6)) (q (w 0x15cc21d87328f9b 0x4bc032842e8e67 0x14f427645638ac6 0x1f8628888f289db) (w 0x2a5a3f1c3eb0819 0x126c50947e580da 0x289421782d10492 0x41c26c8a6d101a))) (q (q (w 0x26ec1bb887e8fd3 0x21aa1bbc30b0b3e 0x1d7a3f5c1970fd2 0x33465c82dd0af2) (w 0x1f6c43c837f0026 0xb240018931059e 0x15e63f587831262 0x1c0410386a914bd)) (q (w 0x4c26884351606 0x216c435837f060e 0x81e1cb8c370af2 0x2c822bcc4d10e01) (w 0xe8c2e282af1406 0x1aa21d1c2510026 0xabc1d783b706c6 0x94400983a31516)))) (q (q (q (w 0x203c1bf82070322 0x81c089886a840f 0x314c5a44207901e 0x2c0c4f3885b113e) (w 0xc2c189886b1142 0x81e4078879040e 0x24e21b1c30b0005 0x22341d1c3ed0226)) (q (w 0x454086842e8d53 0x203c354886a8e03 0x43c084842e8d53 0x81e35482068ebf) (w 0xd82354c2b709a5 0x30442a81650b5e 0xd863e788530752 0xd84066838f0fa1))) (q (q (w 0xb941b0c1ab0d4e 0x12241888519010e 0xbc57283d5001a 0xe3e0068c7b05ae) (w 0x1c45de8a391905 0xf54211800909c2 0xc0cf8c2e8fd7 0x1fac0068777071e)) (q (w 0x144441b438f95ca 0x3a1c7c38f0fd7 0x1a9c1c086bf1622 0x81c572838f10de) (w 0x1afc58880ac871f 0x1fb6353886f0702 0xc1a3b2c7650005 0x81a3f7c0450086)))))) (q (q (q (q (q (w 0x94c0e247ed8fda 0x1fc626a810d13fa 0x1fb61038ae50fd9 0xa3f0c4db0fc1) (w 0x42421247f38396 0x183a3fac7a5021e 0x94462f86a90b8a 0xc4415e85bb1252)) (q (w 0xd82128c4230d4e 0x280c300862d089a 0x6ac28c8c7b076a 0x12241c08a670006) (w 0x1a9c3d587a5005e 0xadc611820886c3 0x2ce41db8307084a 0x1a9c27083131786))) (q (q (w 0x11360cf837f04a2 0x1ae21b0c36110dd 0x1ddc1b082bf131e 0x9441bf819f089a) (w 0x1fac3fa84230f4a 0x81c1c787ed15ca 0xd86569800284a3 0x1e1211dc23b0005)) (q (w 0x16ec3f3438f94f2 0x13cc480444d857a 0x34642038ac88b8b 0x5b4533460f8762) (w 0x1ea443e834f0396 0x11343ef416d8616 0x1c3451a86510046 0x2a640838acb0f0e)))) (q (q (q (w 0xb24185886f06fe 0x81c128835d02da 0x28cc60f860e82db 0x5b41c0869d1452) (w 0xb24185820706ba 0x271425f416d8006 0xd941bf82070322 0x6ec42487a48397)) (q (w 0x6f61bf81cb037a 0x19e20e5c2230ff5 0x257c00c434f867a 0x227c111885a889b) (w 0x183e2a08738897f 0x1a9e685892d085d 0x3542ca8a49085d 0x28b206ac2c901ca))) (q (q (w 0xd5417646a98722 0xd2e380834a8e73 0xd2c21782031275 0x1f9e1c08a068697) (w 0x21b2011c0230005 0x1ce23f5c81b15ce 0x142400747398182 0x139467447ed8a32)) (q (w 0x166a272c6ff15d2 0x8a2fdc5fb07e6 0x10fc20a47f58446 0x10ba20ac4130b36) (w 0x4fc05647f7820a 0x145c00780150032 0x1fde3fb871c827f 0x1c763fb80fb0e39))))) (q (q (q (q (w 0xfd23fbc1011651 0xfa442143f5892a 0x1fe64878a5887d3 0x5f2406c4fd1419) (w 0x1cc241bc093072a 0x4e441b879b06aa 0x2043cd40d981b2 0xf02398c83702b6)) (q (w 0x1bfa41fc7ed191e 0x243c209484399ca 0x3c690485387e2 0x10c025841490ef) (w 0x221600a8994882b 0x238628c8c8f0a12 0x258a442c0191109 0x21da479c6030a86))) (q (q (w 0x148c442490f802a 0x147444249298a1e 0xb4c226450b8a16 0x1136111884e85a7) (w 0xe228ec47d1109 0x14b4442492b80d6 0x6c42b58565090a 0x15960d285688363)) (q (w 0x33522b5c515136d 0xa496c4990a7e 0x13cc59a493186ba 0x24e62a387de926f) (w 0x1f4249dc101166d 0x187c1da494193ce 0x185c30a828b08de 0x18b64c5862c8c3f)))) (q (q (q (w 0x22be28f84d1115d 0xe1c2a3810b0d69 0x178467346b58322 0x1a643c5837b0892) (w 0xd944dd861e86f7 0x311449b85c90bce 0x1f443ed86990a7a 0x2be44ff85f506f6)) (q (w 0xdee2798381086e 0x27f445784ed0389 0xdd45798729021a 0x1f4430fc49309a2) (w 0xdec3ee84fd0f9e 0xdee3e3878b09e6 0x1da230fc78b0c3d 0xc1c08b0f17d6))) (q (q (w 0xfbe1f789ab14ce 0x1f3c1f786b50e51 0x43439448af8c3e 0x2c8a457c8af022a) (w 0xcd40e087d506ee 0x2a4418582e90c22 0xc2e001816d06ba 0x68c08384d91449)) (q (w 0x1f1c1cb876911b2 0x22bc004830b1572 0xdec3e3861f0f9e 0xe403687468617) (w 0xf544da81c11456 0x1f6c00189a50e52 0x1da41f7814f02a2 0x2b4c35a87cf15ba))))))) (q (q (q (q (q (q (w 0x151c08984090242 0x152c3c58b0313d2 0xdec3e3830b0cc2 0x53c4a087dc829f) (w 0xc2e2a48ce6829f 0x1f421aec70d0005 0x152460e414f829e 0xdee2a48a4286ef)) (q (w 0x23820a7c14f0fbd 0x1a7c2b488cb1746 0xfbe1c3853b0356 0x1f4c1f784d50fa1) (w 0x1fda0a7c7df029e 0x1ca21f7c3e709b2 0x23c47384cb0216 0x16bc5d3408f89a2))) (q (q (w 0x2e3c1018ca88217 0x118c142461f87e2 0x9b6271826c850b 0x1b36558846f0d99) (w 0x1a32077c0ef0005 0xa386c6011732 0x5140bf40e181c2 0x151462241458302)) (q (w 0xb3616680028fef 0x5360a6827702ed 0xf7a457c6331511 0x289a1efc4dd01ce) (w 0xc6400148cb8726 0x37606e88828633 0x11ea441c08d13b1 0x217a23dc7b5090a)))) (q (q (q (w 0x146c0ce85670d2e 0x14ec42f419d88f6 0x41421a419d833a 0xd9e1b3800288f7) (w 0xa0efc1df0005 0x19f400141d383a6 0xbae1758002890b 0xa177c2ef0005)) (q (w 0x22a4001467d914e 0xbb617680028f6b 0xa1adc35b0005 0xbc400140e981d2) (w 0xba6174800285e3 0xa453c8b90005 0x3ac00148a99156 0x396072800281d7))) (q (q (w 0xa326c64d0005 0x194400146538ca6 0xc5e18b80028ca3 0xa0ecc1d90005) (w 0xc3c001430d861a 0xb261648002861f 0xa0edc1db0005 0x79400141e183c2)) (q (w 0xc9e16b832683cb 0xc82191c2d70645 0xb5c18f432185ae 0x79e16b81e6863f) (w 0xa0f7c2d703dd 0xdac00142e385c6 0xda61b4800286d7 0x269a455c9a10005))))) (q (q (q (q (w 0x25cc00148b985ae 0xd561aa8002926f 0xa4a0ca670005 0x26cc0014949950e) (w 0x258e4b4800292bf 0xa4b2cac70005 0x2a64001482f905e 0x15362a6800292d3)) (q (w 0xa4b9cb270005 0x250c001472d8e5a 0x1b9637280029287 0xa38fc71f0005) (w 0x2e54001497594f6 0x263656680029317 0x2cb2342c6850005 0x5bc001498f85ae))) (q (q (w 0x160e2c1800282df 0xa41ac8350005 0x2fec001499594ae 0x268e5fa80029343) (w 0xa4d3cbfd0005 0x30b400149ab989e 0x271661280029367 0xa4eac2d71899)) (q (w 0x315400149d998ba 0x1e6e3cd800293cb 0xa4f4c2d718a5 0x323400140f181e2) (w 0x1d663ac800293ef 0xa481c9030005 0x1a2400149fb98ce 0x1e863d080028d13)))) (q (q (q (w 0x22724ffcc1b0005 0x291c001489d85ae 0x1ece3d98002940f 0xa506c2d71985) (w 0xb5c3a741ed83da 0x283e51480028e9f 0xb922c8c2d70b21 0x2d400142e585ae)) (q (w 0x8061008002816b 0xa05dc0bb0005 0xcd40014237846e 0xd601a8002866b) (w 0xa509ca750005 0xb5c2984a1594f2 0xb5e16b8ae28a63 0xa505ca0b0005))) (q (q (w 0xff400144ef89de 0x35606a800287fb 0xa369c6d30005 0x28bc001438f871e) (w 0x1bd637a80029447 0xa39cc7390005 0x364001480d901a 0x1cc6398800281b3)) (q (w 0xa0acc1590005 0x842544003811e 0x1e640698c168043 0x6bc4ad8c710b2a) (w 0x6be2b689b0811f 0xb72017c02f1005 0x169c12849b1819e 0x1f4414581c7042e)))))) (q (q (q (q (q (w 0x1a7c1c08351076a 0x26c419d8803033e 0x21bc42780cf0042 0x186c22983bc838f) (w 0x198c1da828b0c2e 0x129c254833b09f2 0x3341d482dd121a 0x71c0cf88670b4e)) (q (w 0xd443e883810d3e 0x200c017886d109e 0x71e437880304a2 0x1ddc18988cf011d) (w 0x23e401854b038e 0xdfc1d9869f10dd 0x200c04783631262 0x147c442408f833e))) (q (q (w 0x30416e41c78a1a 0xe0434f879e86a3 0x33e416143b58a6e 0x14441ef81b10b2a) (w 0xedc35f8259110a 0xe0434f83b50766 0x184443784dd0626 0x21843d2808f04a2)) (q (w 0x1a420d8c3971266 0x1472128c6930866 0x704174425988e6 0xd544fa879a8587) (w 0xede529860a876b 0xe921dec4d50879 0xce421643df92ca 0x14cc2b48ad104b2)))) (q (q (q (w 0x10f62a38bda8867 0x16cc11c89e10d25 0x18f42658b070c06 0x8e61f684c50c82) (w 0x114e398883706a9 0xd5e296850906ad 0x11ce24984d10da9 0x19040738a0d0b19)) (q (w 0x1092073c4b3096a 0x1dca265caf301b6 0x2fb227cc767135e 0x2bcc1d2451188fa) (w 0x6228ec0db09aa 0xf642178c030a56 0x1b140188633096a 0x1444249851d096e))) (q (q (w 0x81c413401989aa 0x6628a80188063 0x12d628385170389 0x1a2a288c1930905) (w 0x204228ec65b0a7a 0x217443d886d0c8e 0x14b601a80228a57 0x14ba29bc60909fd)) (q (w 0x28fc54146098932 0xb4450483c103ae 0x1bd2305c56d0c72 0x2272323c97d020e) (w 0x1b1608086bf831a 0x2e2236ac6990fcd 0x1092398c3d30bba 0x1cd2212c0df01a6))))) (q (q (q (q (w 0x256c2ca46fd8dfa 0x1fe1a2807e8e6b 0x128427e808f10c1 0x1f9e2ca89408f3f) (w 0xaae34e82ab0761 0x20de2da8ce9082d 0xcec1a28b4510d9 0x271c13b8628913b)) (q (w 0x17c633885f08c53 0x22ec3cc806511dd 0xba417681e5059a 0x19c619d865101c2) (w 0x200a477c1e51175 0x160e0ed80e10b06 0x2192486c0091175 0x19444868799035e))) (q (q (w 0x243451182ef059a 0x288a477c8ef0ca2 0x1d4053812d011a 0x21ac3aa8195091a) (w 0xe844f8828b0532 0x23bc2c187d10ce2 0x3f607080fc814f 0x243647781831551)) (q (w 0x29c48680fd1445 0x384467813081fb 0x60c07e87550542 0x160c3e88671014e) (w 0x22ec09640a791de 0x27fc0f2879900ca 0x3842428931059a 0x65c053881b0ca2)))) (q (q (q (w 0x2192053c0a71036 0x206c43587a504b6 0x38c66640fd9006 0x4cc5b9831e84b7) (w 0x5ac18f8136859b 0xe209bc2cd070e 0x99e0f1858d04ce 0x31643498b25026d)) (q (w 0xb3603f881a826f 0x1904133813710dd 0x117406b83c10c9e 0x105c2d5845f07d6) (w 0x28c69a83d7081e 0x137c31e8493043e 0x17c417841378026 0x99c09b81e50d12))) (q (q (w 0xfac06b83c11656 0x1904322864f0846 0x137c20b85b5081e 0xf5c10f80130146) (w 0x35c28f890e81af 0xf5c694821f092a 0x4de22b800e81af 0x11d422b853110c9)) (q (w 0x87c24a8441121e 0xf5c694849301ae 0x110c22b890e84cf 0x193c2dc88d70826) (w 0x125432084df07ae 0x35c10f80130146 0x263c3368136882f 0x2f209bc6410826)))))))))) (q (q (q (q (w 0x243c285844301ce 0x2f624a863d0c9e 0x148432780e70cf5 0x32643aa40e78c7a) (w 0x39c2e487d110d6 0x167c2da80bd08ee 0x137c1eb8267026e 0x35c23480a30926)) (q (w 0x105c10f84950026 0x104c2d58864817b 0x262c220890f08ae 0x124c05180d7017a) (w 0x87c1eb8013092a 0x2c72051c25b09be 0xf5c039802705ae 0x108c45983f8817b))) (q (q (w 0x19c5ba801481af 0x12544c783c30e62 0x12cc4ee89b70c82 0x16d41eb864f0026) (w 0xf0c23a84c881cf 0x4c24b890f131e 0x1f8a09bc5b507ae 0x255210fc01508ea)) (q (w 0x1034246801b030e 0x36c1e087730f6e 0x4c09b8b1d0182 0x87c28a84f30146) (w 0x16d4073851f0a1a 0x2f441b413787ae 0xf5c073850d026e 0x27ec21540bd8b6a)))) (q (q (q (w 0xfd4320890f043e 0x4c0778951163a 0x2f40f685b50c9e 0x305401b40bd87ae) (w 0x2f41ff84a11a1e 0x19a406085c481cf 0x26b420f413785c2 0x1344073886483db)) (q (w 0x125448740e7817a 0x1344430421f892e 0x99e0338cca84b7 0x1a743d542d78856) (w 0xd1409b42e1857a 0x289c30e89be826f 0x114021830887eb 0x25c12543ff8822))) (q (q (w 0x17fc2a48467118a 0x1360268856882f 0x108e2ef81e10b11 0x96e05e84db04b5) (w 0xe341dc861d0d25 0x1dda185c7df0616 0xee605180bd09a2 0xc4426786cf0985)) (q (w 0x16d4009881318ca 0x10ae15e83d70b6e 0xaf4335833b165d 0x143461a44578d3a) (w 0x18c450885c908ae 0x16d4215869d05c2 0xb8615e84f301ce 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,67103316047939197859168296),(2,548888),(3,297250220998180868),(5,118209782120595),(7,119860593524869),(9,163),(10,119860593524871),(12,15101255893),(13,657604719426961424),(14,8191322731717636309137),(16,46730586431493),(17,1026874044844417049),(18,477416199010238508),(21,5111771407403501709985381642215557),(22,9408924972110560551062),(23,139103322161345),(24,16107044928),(26,127008962437172),(27,17047003220),(31,161631296610313),(32,563003285440143392),(35,65289927187904617560219783),(38,896320791733747847),(39,1148550411634647175),(45,125908511531156),(63,8154424768002230034485),(69,113260906021007),(71,123709421158593),(72,508960089911697440),(77,1148548762098712766),(80,7674566190327542120583),(81,15369674905),(82,7674638256168252850309),(83,1031441974761300020),(86,119861130412236),(89,999917328870719671),(90,8707894651364148551732),(91,846764701010518156),(92,132506655170767),(93,9335083923479846879284),(94,132506520846549),(95,8191322743263112405137),(97,29139474259987),(98,14942245541958624911366),(104,9408979022454189686972),(106,8523224525000831836212),(107,73753367358577883831918726),(108,77077212084472447358869556),(110,562985691106353184),(112,10268876852),(114,84122639835188),(115,132506520821969),(116,117108257234996),(117,10000310324),(119,14295408692),(120,77078356079875578978795572),(123,139102516428953),(126,140202094755904),(133,1085498367583903910),(140,1148557009375387838),(141,138554573168781),(144,1148550411030372514),(146,5704802357),(155,69218862431737566107967524),(159,76472860120873842840051777),(162,999903580948439182),(166,57128275853864432317931662),(167,12953387048),(172,9003002018649834405940),(175,9335043388883439091857),(177,1004423675800354956),(179,8191322743263783567505),(180,7674638251220450508936),(182,106115153920052),(183,1031424931324395572),(184,8301732974134400450693),(188,999887088206897294),(206,1139534415011127380),(214,7969862735735947444369),(215,1099005318040682629),(216,963876435411542112),(217,9408979014205570556066),(218,1148557009375518910),(219,107),(220,896314743211597958),(222,139101174423664),(223,32038932580275921021665321),(226,981902929958592674),(227,14832804046),(229,7084369448162636242997),(230,3837377660033156980741),(231,88255274473445787185610756),(232,10773348927599370608644),(233,95119098552372),(236,92919806599220),(237,125905424130100),(239,95118829854772),(240,125905692565556),(242,125905155432500),(243,774711505958502453),(244,1044962122512515238),(245,1026915284316102788),(246,77077138513694227227476032),(247,1026915284114505781),(249,1153045214095073440),(255,4169441577957216174129),(256,8449626711987856973876),(258,819750800968704134),(259,16107708528),(260,1035923583082487942),(262,563003286044188704),(263,1148552611329007782),(265,77380661362273086229291161),(268,8707894634869595381927),(270,101553901355201108105232400),(271,117112150016204),(272,64986515114355347831464098),(273,563003285440045109),(283,10000318516),(284,9408879931166081867983),(285,117110941868084),(286,14905446628855839596585),(287,1148557009375387855),(290,77077913376038257987870882),(291,77076142290422408846508185),(292,127008022667411),(293,102266259734690),(295,29140346839060),(296,77077876509567861988524222),(297,1013430327178879126),(300,15101280465),(301,132506520821856),(306,140202833780944),(307,8560226112736333209735),(308,76473450268042321884119185),(310,2535536436872205600239108391141408),(314,631425288912419899384035377314),(315,105016045478050),(316,68725986992195),(317,42540468498608802787177069223349813432),(321,9408924972110560551080),(322,131957436178623),(323,131957436235919),(336,436884902009708561),(340,8117436684477937098892),(341,77077913200375332196516015),(342,1085469776657268881),(346,67102504229050576308150414),(348,1153061708783010014),(352,127008023158967),(353,846777894947946533),(354,1080969475564830864),(355,631423172849414610433667858594),(356,12282388532),(357,122609976475712),(358,8154424768010752860213),(361,9003029034749436321939),(362,8117540287063730061449),(363,574467050008871253232602726532),(368,76171218997810991008850089),(369,103916265316404),(370,596756318056230483889422139445),(371,626473226744648405331644784657),(372,846777896022474804),(373,9002857885867223318580),(374,9002857885867223187508),(375,9002839868169239298100),(376,9002857882567748780084),(377,9445872500154771898583),(378,1777731),(379,58035449928501311942361238),(382,8191322751510859112615),(389,619042866167997438688924811304),(390,101717107875892),(391,101717107744820),(395,106115288604724),(396,106115288473652),(397,15101239429),(398,106115288473640),(399,864792845495894069),(400,864792845495762997),(401,833265997897203765),(403,864792844556238901),(404,77380661375799829842084023),(406,860288146155643045),(407,1085494519158972589),(409,5172633488774476053746941877870742),(410,8449455563653923258420),(411,3911137635074283503682),(412,127008694296791),(421,571993588077033591620754358404),(423,382841706414252057),(424,9999712309),(425,7969961814928219381896),(426,103915527094324),(427,1148550411231912081),(428,139100905914530),(429,106115557072948),(430,9002857885867223064628),(431,139101174472756),(432,118210453495860),(433,106115288719412),(435,12684992564),(436,139100905906228),(437,16980090932),(440,21341143103),(441,77380661434362020106969276),(442,972895731106373767),(443,9408965491310919418006),(444,7121240438656440869006),(445,9408771827179080302737),(446,990895282383364229),(449,594281042772502825494090424482),(452,105015642783906),(453,1148522920622260386),(454,140200551743650),(455,138546787024920),(465,127008694263991),(466,123709487726724),(468,55528894308372),(474,631415917375819353564583698484),(475,72544367756486159990448306),(476,132506520821784),(477,139103322169537),(478,8560329705424642769032),(479,4706091021635264702560020798390408),(480,896305396087570564),(481,950348591616016516),(482,124804368744580),(484,9408924967160811716770),(485,14899929301),(486,1787975236655292420),(487,1459221259950268420),(494,8449622214436684669076),(495,123709487611956),(498,70126110248360382821957830),(500,140203236384913),(503,14430101657),(506,9408965510005771690174),(508,1035945575865442438),(509,9003033546046249164948),(510,959367336950964276),(511,574467049676829871452112437383),(514,123709353918617),(515,9408924972108614082722),(516,999917327729746074),(517,9408979022453853921468),(522,70126220915314025257164935),(523,77077913267938673126899874),(524,9445881516150924878000),(525,9408924972109419520162),(526,127008492937429),(527,981897982156210240),(528,67793163363561775000773786327532978220),(529,8892375604548789968948),(530,923326994321678470),(531,999917328870596761),(532,77380661335251488196714671),(534,9445881515601102094555),(535,9798992004),(536,123709890871459),(537,9445881507353825304736),(538,127008023158934),(539,1148557007093506231),(542,1148536666665304217),(543,1076480171736342663),(548,1153060608667254972),(550,7896161295394677465141),(551,140203907473601),(553,631416521395998292612352188468),(556,62568921720526574835605640),(568,2535541388632694783153534759567392),(569,140202162692303),(573,1040449725718012039),(577,9445818456959444689056),(581,968375087236694163),(590,1139532216055480416),(591,1148538315932745878),(594,631415012194254306317853589671),(602,9335065932723656384674),(604,9003096602489420095684),(605,17114554581),(606,9261364524272049627284),(607,76171182027701718755057717),(608,77077913376038260135559344),(613,66498890031623878579757190),(617,9445818460806594298029),(625,68725852823612),(626,4949504700515868895135628879511685),(629,1013427024415604872),(630,1148538315999994006),(631,8449464570855526965300),(635,68726725288027),(636,7969961794035753451544),(639,130857387729111),(640,72241804080033096134967464),(641,1148550411634393254),(642,972895730300821651),(645,139103053717710),(648,1153054010859307213),(649,1040457422299537541),(654,1153061708313092311),(660,9335137994714264248482),(661,138546787385428),(662,8523219974115425591321),(663,137454054760658),(667,9372026980363983839438),(678,9408979020803176939572),(683,633902378470253129174162784417),(684,1139534415615672526),(689,7969714099905612644498),(690,9445746397715736690841),(693,1099002018633785491),(696,472933491915661332),(700,1139528917520408738),(701,139104395829441),(702,486445941138726917),(704,4612122903329531928601),(708,1062977070777794724),(711,1071984270166614182),(712,9297843628468399939605),(714,100615582834820),(721,4612194985665198686249),(731,1085493417432424617),(737,743153319124181060),(739,631425591586592153364990525630),(742,279807395833728110513388732462),(743,68010268689594547740885152),(744,68726255427661),(745,9335137994714264338594),(746,77077581330132535361192086),(747,1148550411634647255),(748,13429788191944442740780),(754,7969925792727800356997),(759,1080994217999302828),(761,1148550411634589889),(763,4095654608808867905580),(765,8892375605649576943782),(772,137454054760663),(773,347126566557038650425296722478902862430342),(774,1144046262788145326),(775,1148538314254712982),(777,1148557008301703351),(783,1071983717659369607),(784,1013430876867518624),(786,139652608147660),(788,5192928284428313665725987443679394),(790,77380144857950867520725084),(791,1153054011261837488),(803,67103352950426297189957684),(806,16980549684),(808,16443547700),(809,16443416628),(811,9408884439714182652111),(812,1148557008301678808),(815,140752589545625),(819,72846562326921515114274992),(822,1139538264443338957),(823,122609976639572),(827,76473782561672966346342588),(828,46733271146521),(830,101166680678452),(834,1148557009375502388),(835,1153045214564884685),(850,9445881515601102069975),(851,8117526762517664243846),(852,9408879910273146044591),(857,19948751844240868136501252),(858,140202162528403),(859,1148536114828992690),(860,1085473625552068770),(861,1148557008301646014),(862,1751958533056086060),(863,64986847173749877496774709),(864,3318039),(865,8892375587506359509128),(866,7932964742889389326389),(867,1008926177124515936),(869,3318025),(870,18777495616067495222806115129147572228),(872,68725651152941),(873,15369682996),(874,77078356151918331220648109),(875,1153060608666992819),(876,3252517),(878,3350821),(879,1135007168165814357),(880,3285287),(881,2435177404754204606468),(882,4949472500775003036319003790442548),(883,1031448024155627655),(884,562985690569449504),(885,1783483730447679532),(886,14499618272979467206722),(887,1819512527466643500),(888,1842030525603495980),(889,1040453574142926998),(890,7785350241959946649652),(891,7969961830874493370502),(892,70126110225840184721842312),(893,70126220951332925597876358),(894,2990397),(895,1044953874766020741),(896,118209782145156),(898,88515048620080),(899,631425591586592153365460287678),(900,9408924972110560370878),(901,8523395679932774629508),(902,77380661420846272885686447),(903,3318085),(904,77380661420845722727334094),(905,972890232742617221),(906,1013431976379072662),(907,76473782494107423305220258),(908,8560320689428623818916),(909,999917878961954951),(910,69823657410009289765101700),(911,1148536114828992564),(912,3318097),(913,932333093527847048),(914,14967038134),(915,7932955736241568268441),(916,756685010740740136),(917,77380661380305079072579744),(918,7859141735599918301236),(920,1099010815599329485),(921,4132561602806427197444),(922,7969822202790015082647),(923,864771401797632064),(924,73751264200047906827698197),(925,1134987379439861884),(926,139647775719556),(927,6493974569610130817159),(929,1148557009375379646),(930,14227832899),(932,125358687789161),(935,92370050850869),(936,106115154387079),(940,819737054791368756),(942,13429734148748914237484),(943,12282159236),(946,77380144655275139454468148),(947,1335320),(949,1126004373065261203),(952,126459138875433),(953,684627416702812184),(960,981897982155882520),(964,626471413208899039531325980860),(966,14295408774),(967,77077138554231571340345476),(968,563012080190726176),(970,118210386124864),(971,8375677594009993519254),(972,117657543164036),(973,1148513574035144756),(974,100065357119620),(975,963876431518736469),(976,73751264200036356721188916),(977,55528894136325),(979,1148557009174143198),(982,9408979015306290307234),(983,9408979012007419863202),(984,1148557009375502524),(985,9224471039422762508340),(986,855785096552300596),(987,1008886589873487968),(988,132506252386497),(989,1148538315999994054),(990,70126220757662197494333593),(992,1148550410560610466),(993,279806488991811971548044689474),(994,77380661434358720095813794),(998,9445746397715736731808),(1008,123709353992340),(1010,882795696851394693),(1011,9408708772935536508980),(1012,968375087236645017),(1013,9298122889030571696181),(1014,123709890871429),(1015,855785096552194183),(1016,8302003219251651166355),(1017,77077913330981370321977396),(1018,68913383840948187807686681),(1019,8228229759804418359336),(1020,8560329705974465691783),(1023,8560329682882506645654),(1029,9408807865323961450646),(1030,3732329835106637126115377539620916),(1035,563005483121025065),(1042,9408924972110828724393),(1047,604183654732187160241427783732),(1049,9408924951217222000800),(1050,9408924942419719495732),(1052,72846340790326953747202212),(1053,77078356093389130197033122),(1055,8302030241950000758918),(1056,68723839246356),(1057,8560302679978654875781),(1058,77075810226508334890238102),(1059,9408852905718483189922),(1060,968378385771675814),(1062,77077913371533558848757922),(1065,8560329705974465593479),(1068,1139543212715376833),(1076,436884902143926289),(1083,8043730788922128744582),(1087,131956832239721),(1089,7674638263316085088391),(1090,14631420108),(1093,77380661366789332052598982),(1097,562985691710398512),(1098,8191178622027722571921),(1099,144128933514870791),(1100,1035950524204638342),(1101,1148557009174143191),(1102,77379960331966626354667573),(1106,382835107532316694),(1107,846764700742025268),(1108,846777896357896244),(1109,9002857885867558862900),(1110,631424986791600399434116333730),(1111,1130533264211607716),(1112,68725986992196),(1113,1099010815733571789),(1114,122105418783588687511167017),(1115,1148536666665402521),(1116,7084306397767517249576),(1118,123709488226454),(1119,68010047315137820840108168),(1120,7969961819877632319624),(1121,9408979022452780179644),(1123,68725584339012),(1124,684615317376630808),(1125,140754602909879),(1126,1144046262788145343),(1128,7932847631706153353351),(1129,1148519072331514006),(1130,1148519072331612310),(1132,101709120864280),(1133,8560329705973257527465),(1134,8560329705974398378153),(1135,127008962699430),(1136,15101305038),(1137,1139529467276443853),(1138,9445881522748867313852),(1139,122060287959175),(1140,140202229817479),(1141,1148541614467235975),(1142,77380661380303427321823394),(1144,1139534415481462938),(1145,9445881522747994726607),(1146,1139543211977179289),(1147,55617340012327121138876448),(1148,9335178535359059820653),(1149,4612194985665198825513),(1150,1013431976446238880),(1151,1139537714687090857),(1152,1031445275242807444),(1153,139100570148916),(1154,968383332164452484),(1155,828762948696719423),(1156,77075920911479125554020514),(1157,508942496181780497),(1160,9445746394417000456352),(1161,9445746396066469290144),(1162,127005875118215),(1163,623991906020733451875566714976),(1164,1044953874564694152),(1165,105015844151461),(1166,9445872508950931939516),(1167,1153060609002676412),(1168,118761685926023),(1169,118761551667347),(1170,14295687315),(1171,945856537129287827),(1172,16980353230),(1173,59243600899285455870197893),(1174,1126020867820282043),(1175,1148536114761842854),(1176,12953559092),(1178,1153060607593250925),(1179,9002839870917078843444),(1180,122609976279080),(1181,7969961819877632319636),(1182,9335052421375286984858),(1183,7010483406423381401742),(1185,1153060609606819892),(1186,1144045712428294318),(1187,633901773380108981307044020374),(1188,140200014716980),(1189,1148555359436914863),(1190,12349366422),(1191,968380035039117478),(1192,118761551667348),(1193,118207768854673),(1195,4612122914325856264217),(1196,508942496047505425),(1198,1044961022799683748),(1199,9002839868169843277876),(1200,77077876473537965256589472),(1201,1139514621251829812),(1202,14429610036),(1203,9003024538846994514068),(1204,869299193969295412),(1205,631421964071222995438324154518),(1206,16980336855),(1207,140200551833772),(1208,9335151503865019850899),(1209,604172774547339542973503406132),(1210,120960709206068),(1211,3837377660034230853670),(1212,4169419059958408093734),(1213,112710680453255),(1214,8191327264458147291289),(1215,1148550409084076093),(1216,9445818439364641046681),(1217,1080989267109322861),(1218,139654084722793),(1219,9445818464106941382829),(1220,1148555905367113890),(1222,1031425481684066356),(1224,1148539963320828054),(1225,436871705521209361),(1226,824254949345116212),(1227,68725651284021),(1228,1022417730861678724),(1229,5172588922931881048809895034667170),(1230,131956697645161),(1231,81919790981188),(1232,1139510768799875124),(1233,855784545856962612),(1234,113263389139078),(1235,1134998375629815860),(1236,88512363921416),(1237,55616048501530842670792756),(1238,140202498285778),(1241,106115287646232),(1242,46732801245209),(1244,16980426977),(1245,131956697530473),(1246,9445746396616225054880),(1248,122606351818844),(1249,7121298999747529801873),(1250,105557411659800),(1252,117660697501712),(1253,75318694191126),(1254,8560320698775009263749),(1255,4612122919273994133529),(1256,5172633476378964512527236532404272),(1257,1148555359906676919),(1258,8264825944947502260245),(1259,292763115857379348),(1260,684629065969598488),(1261,8892267487368991350926),(1263,9224471039422963835027),(1265,1040437078246555688),(1266,1040457421158686772),(1267,140204712845505),(1268,8855121764102300934165),(1269,1013430876867526816),(1270,999919526551429270),(1271,9445818464106941358256),(1272,508942496047636512),(1273,1148531716178313370),(1275,6789185535631103828020),(1276,1148538314254655638),(1277,1044961022799028276),(1278,972895730301067411),(1280,9408965501208202059959),(1281,106115557081250),(1282,1153061709118447806),(1283,7859159753297231028276),(1285,60150848751894729076154420),(1287,1148524020133584948),(1289,828762947891413044),(1290,138548733771828),(1291,127008492937369),(1292,9445872500154570481824),(1293,77380144799408473029337248),(1294,68727060865084),(1295,140203236450457),(1296,4612194982366663966756),(1297,963854442897129524),(1298,7969822190145161576581),(1299,140754602909886),(1301,508960090381033489),(1305,9408708773487305965734),(1307,591805464962388550286618984615),(1309,77077913376038258994585776),(1310,70126220951344472684806312),(1312,9408852906269715513494),(1314,1022438075987951764),(1317,7859069662060277170216),(1318,70126220964855271566917800),(1319,7674638260566366494760),(1320,132506520756388),(1322,1044952775589658724),(1325,9408852906269715611798),(1326,65289927255447067098792081),(1328,9335178535360133562461),(1329,8117414159882596286597),(1330,936836693155217543),(1332,62266801009150399167463567),(1335,6789122479188201316485),(1336,6494006103054195196039),(1337,1139534415213011092),(1339,7637821338010592051336),(1343,1153061708312854707),(1344,4612194960923569856553),(1346,1148541614467260563),(1349,58337460022479383659036822),(1350,819738700769828885),(1353,9408924972111030050985),(1354,4169432557562009690129),(1357,7047444454062500708488),(1358,1153061709118554327),(1359,1139531666433941652),(1360,1153061709319749822),(1361,1581247),(1363,8892402627796626940069),(1364,6789122479188201341073),(1365,1139532215585275928),(1366,968380035106267314),(1367,999917878961954963),(1369,869296994543485073),(1370,69520245219352135872135336),(1371,1076457625304793192),(1372,50583239565337),(1373,508963938873499696),(1374,1130522268155822230),(1375,8560068465856640852101),(1376,1076479072627450006),(1377,633902377326298265033976938658),(1378,58337681405932864185581713),(1381,1144032515134251140),(1383,563000535318634528),(1386,8302034750497363517593),(1387,53332421550148),(1388,1153061709319692478),(1389,140204712927415),(1390,1135030266232471759),(1391,52232909922324),(1392,1013411083510292628),(1395,563012082606809141),(1396,9003002018649834406021),(1397,3579051192005664382998),(1398,70126220951332925597876375),(1399,9445818456959444811991),(1400,936845490254913669),(1401,120960776315013),(1402,121510330744965),(1404,1148557008100139191),(1405,14831755284),(1406,9445881522747994710178),(1407,1067415241476603984),(1408,132506655146191),(1411,1148545463832297679),(1412,139102651064468),(1413,9445881521099398504670),(1414,140202162692249),(1415,7933050317332106633369),(1416,9445881516150522241214),(1417,8707908163811694452869),(1418,10805051408),(1420,72846562344937562689806512),(1421,563003285440167968),(1423,923334691372802181),(1425,563012082808430628),(1426,77078245444448234050519202),(1431,1153061705292939440),(1438,1153061708313141438),(1440,9408978994412750373017),(1443,1148557009375445182),(1444,68725986992148),(1446,9298127387684947132540),(1447,77077507516117049700319382),(1449,8389484636),(1450,1148550411634647206),(1452,10256574366312671887369),(1453,382828510462550021),(1455,68725651284027),(1457,1153061709319692471),(1458,1153039714992750656),(1460,138553432137852),(1464,139102651064525),(1469,118761685901447),(1470,127008962322567),(1471,141295566585920),(1473,15101255815),(1477,9445818456959444811936),(1478,76473450484245892672528553),(1479,1040435979809603719),(1480,1071984270166999255),(1481,1148550411634622679),(1486,1099005318040723589),(1487,8302025743848535875744),(1489,1153061706366836926),(1492,1013431976714764496),(1493,436884902009765913),(1495,65289927187904618030112904),(1496,8892253978219376681096),(1498,68725986992188),(1499,631419546256495266526410383522),(1500,508960088569397265),(1501,120411020517526),(1506,9408852905718818726041),(1507,132506654990502),(1509,1148518522240155798),(1510,1103486374659940518),(1511,8560257638483614703761),(1512,8560320698773868535972),(1513,436884902143983641),(1514,1148557009375502556),(1515,68726725238869),(1516,1153061709118447799),(1519,9408708772936409096342),(1520,1148557008704381135),(1523,9445818464107210006704),(1525,563003285439946777),(1527,277331515939669825596911108140),(1528,1013431976714764433),(1529,508942496182009897),(1532,1148557009375518903),(1538,123151745187864),(1539,5922721126019523290836145675747332),(1541,1148549856643383348),(1542,9408708772937214402710),(1545,292763115857453076),(1547,65289115526649130328965268),(1548,68723436593188),(1551,104465954168995),(1555,77380661434357069687218338),(1556,9003096605238333579460),(1561,119860593524918),(1562,1135026966690889852),(1566,1148519072331612326),(1567,1157565304919687264),(1568,52896740328292604724740232),(1570,981897982156013608),(1572,563009333223759925),(1573,122105677222655503794348064),(1576,631424986754742959874925396121),(1581,626466274536057191738836697236),(1586,869299743725289634),(1594,436884902144081945),(1598,67102135280663800927486102),(1599,9298240002965606924421),(1600,5111761501465224958596606862622853),(1601,8302007723402040770693),(1603,596757225156504618829234905250),(1604,13221199957),(1605,9445872502353861918882),(1608,139100905013300),(1609,508966138500735024),(1610,140204511453359),(1613,1153060609606852813),(1614,631424986754742959875395158166),(1616,1135007721545826428),(1618,1040432131183337622),(1621,4169459613798484017169),(1622,932341890627543176),(1623,837766848812695697),(1624,140202699489462),(1625,9335119967121145446562),(1626,1148557009576755393),(1628,436871705521192977),(1629,8818399452329718177942),(1631,75564874335436931207626914),(1632,77078356138431724748464290),(1634,756683909819277361),(1639,1139543211171651746),(1640,42540427911505465924779328036943560866),(1644,1130507972356915350),(1645,1139544861982810300),(1647,7969822202790015082632),(1648,292747721016745992),(1649,292756517445337105),(1652,132505782591621),(1653,9408884439714383716527),(1654,139103590523025),(1657,131953610522729),(1658,1013430876934627488),(1659,1022421581367271574),(1661,932354537024651418),(1662,124809201172684),(1665,77078356151939224357576866),(1667,101167352012950),(1668,141304224686176),(1669,8117526762517664243845),(1671,127008962683044),(1675,950363987329343654),(1685,981899629007347752),(1686,9003074084491283415236),(1689,628950013370563932996767318204),(1691,1148557009375502549),(1696,1080995317645107374),(1697,633902377990552206066352316566),(1698,1040449725516931225),(1700,1148541614467727558),(1701,9408852905718818807991)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16d417085db1719 0x251420842e181ce 0x18c43138227054e 0x4dc3fd42278d5a) (w 0x89418042a79022 0x147c67e42198432 0x143410c862b0bfe 0x70411382a70716)) (q (w 0x161461485890c86 0x136c2da864f0026 0xf5c2db84ad01ce 0x86605e82e10a42) (w 0x30d413389250e75 0x89627984e70cca 0x143461a8137083d 0x193c00989df05ae))) (q (q (w 0x70415382250afe 0x17242ee81dd095a 0x39c29082e10432 0x4de1eb85b5017a) (w 0x10440a8815519f5 0x24941e280730072 0x143467e415184ce 0x546258838902a2)) (q (w 0x5444088c490ff5 0x17242ee813712ba 0x16dc17085210432 0x2f42da83d70026) (w 0x1a4a09bc4f301ce 0x32c41c68c330bfe 0x2c920a8c8130a1a 0x143467e85ff0a92)))) (q (q (q (w 0x544268886f0c76 0x25742c4863b0bbe 0x16d41eb801314a2 0x128401b8151817a) (w 0x1f744c9876082ab 0x188c07981690cca 0x18fc2c283030b92 0x23b4349809b064e)) (q (w 0x3c22f845d0792 0x35c0aa838b0a1a 0x79c00480290822 0x16d41eb864f0026) (w 0x13cc12d80e709a2 0x5443a780bd0146 0x2ad206bc3b9026e 0x55634e8683064e))) (q (q (w 0xeb402180b70789 0x10441bf8ab50612 0x190c0aa89450d5a 0x97c51b85850c62) (w 0x177c5898257154e 0x193c06b8241065e 0x39c26d85b507ae 0x5443a780bd0146)) (q (w 0x13444018521026e 0x134443740b7817a 0x13439d40d7817a 0x199461a8925082e) (w 0x193c3d989fb09ce 0xb2405e84ad09e6 0xf5c2da84230716 0x35c69b80b70026))))) (q (q (q (q (w 0x4de2ee85c901ce 0x1544293815708a5 0xa843c287610312 0x25cc19d81530cd6) (w 0x4dc31d857f0616 0x5bc009842302da 0x2dc06b8d370962 0x16d405e825b09e6)) (q (w 0x193c1eb80a30c22 0xbc20a8c5dd0b92 0x19ac09b833b0afe 0xb242e481511052) (w 0x35c69b84b102da 0x184405e84f3016e 0x325467e41378c9e 0x18ec3cd851f0a1a))) (q (q (w 0x108c32781370b0a 0x2dc00983d70b6a 0x134440140b781ae 0x2de05e80b701af) (w 0x7b206bc0d70179 0x60209bc3eb0ea2 0x226423081090162 0x2a4c09b83f90782)) (q (w 0x2c540bc40b18726 0x32e41e0889908c2 0xfd4185804d19fa 0x25742c4863b0c86) (w 0x210405881e71a1e 0x13442da83d70026 0x12bc06080b704b6 0x2c606b8393017a)))) (q (q (q (w 0x33f415f819b08b1 0x33dc1fa8761064e 0x25742c48cb90c76 0x28c1eb81e70fba) (w 0x32841c9825b0b6a 0x30d209bcd3701ae 0x4dc49284bb05ae 0x35c2da83d70026)) (q (w 0x30405880e71a6e 0x52058c0bd0806 0x12ec3b78773089e 0x2c43c28841124a) (w 0x34dc06080d70146 0x2c625d8780802b 0x15040f38cfd12b9 0x60c0f683c91066))) (q (q (w 0x12bc05b81231082 0x16d41eb841100a6 0x35c00a84170162 0x2f406080e70026) (w 0x50c45640b18146 0x4de32d854109e2 0x2c400a84171869 0x12bc09b80e71a6e)) (q (w 0x4c06b80b7017a 0x1e5c0578998802b 0x543988a5105ca 0x2dc07383d70c9e) (w 0x26a00ac0d70726 0x104400788990bfe 0x9c6878a5112ba 0x4dc00a80090066)))))) (q (q (q (q (q (w 0x13442da83d70026 0x2f425780b701ce 0x18c200ac0d70726 0x190c12b8aa702aa) (w 0xcbc2ef85850b12 0xf5c32782410b6e 0x35c07385b50146 0x1341ff4015802a)) (q (w 0x128401b895c804f 0xda019c0150b6a 0x9a00ac4a1002a 0x36c1e280278712) (w 0x16242ef80ed0c86 0xf5c0098033002a 0x5606b80e70b6a 0x1cc410f8b0110c9))) (q (q (w 0x193c00a8a451202 0x2dc05e84d107ae 0x125c01383c2802b 0x4c522890113f6) (w 0x16d421180b701ce 0x35c00a82c907ae 0x25a200ac01501de 0x1a6c58840278e02)) (q (w 0x2c600c87d08067 0xbc205bc1df05e1 0x2c343e840bd83c2 0x131c25282f681af) (w 0x151c08986b70166 0xc9c2c0836f0f8e 0x53c3e480d70ed2 0x124c05887d30fbe)))) (q (q (q (w 0x14fc3fb40b18fa2 0x119c04a874681af 0x1f4428f897481b7 0x35c0e2800281cf) (w 0x2c43e8878b01ce 0xc28689748007 0x342a001c0b10fa2 0x2c62908365034e)) (q (w 0x39e00185210fb9 0x2ba406b88e71495 0x134447180e7153e 0x124c00187dd0c96) (w 0x9642b040038fa2 0x39e080801c81af 0x19e41b540ed8a8e 0x196c30441378676))) (q (q (w 0x1ec07581648287 0xc4e787ce82a3 0x12640a0893c82a7 0x1a042f48c450496) (w 0x19243578789160e 0xd64645856d0cda 0x237c27f82810f16 0x1f5c2d5814f0fa2)) (q (w 0x187466d8c448283 0x322c1ac81410172 0x237c27f82810f16 0x16ac33686490fa2) (w 0x1fc20a0c7d70ada 0x103439486fb07a6 0x135412c88430ff2 0x16ac2b6878b0672))))) (q (q (q (q (w 0x27f437d415587da 0x1c6424840118022 0x34ac22d8ce90052 0x55e1ed86ff0826) (w 0x1ca4429843f0ff1 0x16ac2b6801102ae 0x460aa83ed09fe 0x1da40a981410fb9)) (q (w 0x1f4c3e4801109b2 0x1f5c0a787d102aa 0x16ac3e883ed147a 0x29320a0c7d70ada) (w 0x322a0a9c3ed0b56 0x55e3c583970d5e 0x55c0b4c14f0f91 0x19b462286570172))) (q (q (w 0x13fc14085ab0ada 0x55e0a9815511be 0x133432287391691 0x194401a8aed064a) (w 0x1f7427e814f1172 0x54c00884d902ae 0xfb40aa82810fa6 0x1e2c2d584ff11be)) (q (w 0x1f3c2b681410a4e 0x135c4be40118006 0x16141e384a88283 0xdbc1284153819a) (w 0x4b20abc54b1772 0x1c5a082c05f020a 0x39c3a3416d9296 0x1e2c0c4818b0ed2)))) (q (q (q (w 0x1f4400887d682df 0x25bc3808d428023 0x126c08684cc82f3 0x11441a2826c821b) (w 0x1d1c05f876883cf 0x8fc3ed846f1572 0x1f742878523188a 0x1f1c3e5878b03ce)) (q (w 0x4427985550aa2 0x1f3c3ef893902de 0x2ec0b340bf8006 0x11bc25387470182) (w 0x15543c586850fb6 0xc3e7801109e6 0x8040bc40bb8592 0x18ec2258445016a))) (q (q (w 0x1ac421687110a4a 0x1e6a05acadd006a 0x267c17841798f16 0x5e421181e1078e) (w 0x1084378826b06aa 0x2d7c05a86110b6a 0x2ec3ee8041159e 0x114405f86510592)) (q (w 0x24e40b785510aaa 0x15bc3e5878b0fb2 0xe5c2a5801109e6 0x1f1c00187cf0fbe) (w 0x1f5a008c1690fa2 0x1f4400887d302aa 0x136421e87de8023 0xd6205ac7d707da))))))) (q (q (q (q (q (q (w 0x11fc2f0891f0e1a 0x151c14187d68177 0x17fc44540bf8fbe 0x16f41f24155838a) (w 0x23840e2823902d3 0xc3c585190a12 0x14cc26a80bf0022 0x5be29984d51752)) (q (w 0x5bc12c83390fad 0x9cc19585cc82df 0xe8430d86191576 0x5e60c4855317a6) (w 0x5e4662896d1a55 0x155427e84f50fba 0x443ea87cb1376 0x1f240c480bf0fb6))) (q (q (w 0x1f3c0b787d3029e 0x11a405a87690006 0x7b606082f083c3 0x1f5c301815701b5) (w 0x1f4c05f87db03c2 0xf9c0a787c902de 0x293c05586b281b7 0x5e41458cc5053e)) (q (w 0x129c01e84f50d9a 0x33445281cd0246 0x443ea87cb0fb2 0x55e0c480030f9e) (w 0x154c30a84550dd9 0x13d402e86cd0d92 0x48c253803d0afa 0x3c20bcc091023a)))) (q (q (q (w 0x17240bc80c1031e 0x1934173867b0e8e 0x195406d8929026e 0x6243ea87cb0fb2) (w 0x26ec0ab80030f9e 0x5bc3e981e10022 0x2fc3ed814f0f92 0x1f0a06dc0b50ed2)) (q (w 0x172c4ab820d09ee 0x25ca078c1890122 0x5e406084a30b86 0x1544494867b0b92) (w 0x1934293854305ce 0x1f7432a813701b6 0x7844dd815701e2 0x1f240b787d30312))) (q (q (w 0x1f543e587d9029e 0x1da400187cf0022 0x1f7c05f87db016a 0x4606787a28007) (w 0x35a001c0030fa1 0x135429986970cb2 0x2fe283813e816b 0x1892067c5171239)) (q (w 0x135417981f31432 0x36e1dd886e81af 0x1d4a078c5e71109 0xe4c3c34137833a) (w 0x53e279862c827f 0x55e2d7848d154d 0x1db20b7c8df0eed 0x2e720b7c16f03f6))))) (q (q (q (q (w 0x1b7c40041798c92 0x15b42d689fa833b 0x16b43de819c83c3 0x7ce28981dd001a) (w 0x80605c892d001d 0x80210cc63310da 0x86427e884f0c66 0x342db85dd190e)) (q (w 0x16242b6858b09e6 0x80628981dd0b5a 0x3044ac892b0ea5 0x216c1a281dd1082) (w 0x5bc4f284fd1032 0x80408d851303e6 0x46e0ee85ad0b12 0x16b42b688dd0339))) (q (q (w 0xf6c08d886d0a26 0xe0c31c802a8237 0x15b40fd83111072 0xae0ee800d0b5a) (w 0x5e4289811b033a 0x217c111882a8237 0x144c409802b1146 0x12fc41341f382f2)) (q (w 0x79c55c885c8403 0x1d140c485550aa2 0x206c110822c83cf 0x79c3a6806b157e) (w 0x182c0b782011456 0x7ec3de802b104a 0x342d6856d11b6 0x46c0ee85130012)))) (q (q (q (w 0x31fa004c1f302f2 0x46c55c816f01be 0x18440bc85131002 0x21340e5402b8012) (w 0x2044400802b101e 0x144c00681f30012 0x3522004c1e102f2 0x304420402b87da)) (q (w 0x3d4000805c8237 0x28c10985ee82df 0x230c205844b0d32 0x3f430883650c96) (w 0x27241d94179872e 0x1ddc19183871456 0x13cc285843702f2 0x1a64105864b1186))) (q (q (w 0xe5c07e802f10c2 0x1924431417986ca 0x213c57d8cb50752 0x2d0440141cb82f2) (w 0x72c06687770346 0x31020bcc179109e 0x156447a41cb8126 0x206a0f0c6a10cbe)) (q (w 0x8ec42741e78346 0x21b407289ab0f3e 0x3f44018b410fce 0x206c18c80a710c6) (w 0xe5c053c86f03ce 0x7ce119800283cf 0x103a100c93105d1 0xbb2109c4470886)))))) (q (q (q (q (q (w 0xa10cc6350c86 0x38449d41db83b6 0x79e0f3831909b2 0xa110c4d91181) (w 0x8bc001406380c6 0x89e124842e844b 0x1b1a117c5470be5 0x101c4f78a3b1746)) (q (w 0xe1c346865b0f52 0x8ce2d7869d0bf2 0x42a12dc09b1725 0x14fc363425f8bfa) (w 0x195454e42678a8a 0x13a4220800e84db 0x5940ad8a770152 0x1ee03d83a70756))) (q (q (w 0x56e0c48bd910c1 0x307c18081f506a9 0x1df2141c30d0592 0x23410442a79292) (w 0x151c0b3817f0482 0x1b40b842bf8726 0x2d3a170c45305af 0xc3446a42e58592)) (q (w 0x2182172c2c905ca 0xe4c5e589a3057e 0xb2417287a90eae 0xa9c0c481850306) (w 0x1e6c1aa80b6857f 0xb960898860816f 0xc3414188a9085d 0x289c00742838726)))) (q (q (q (w 0x14ec34d80330a22 0x1fb423e856685e7 0x181c05b42f7801e 0x281459e863305ee) (w 0x2de075800d0a76 0x25c14481710589 0xa40f2879b0dca 0x3ac00682f103be)) (q (w 0x27cc16b82c483cb 0x7941aa80970512 0x25e00686330cfe 0x14542ad865102d1) (w 0x2140ef816512e6 0x1e6c1aa845b08be 0x3404b8c950d26 0x258405b839701d6))) (q (q (w 0x60c08b853b05e6 0xe4036875a801b 0x21c0b282e307aa 0xbec006800f0fda) (w 0x258407582830592 0x43c084842f05e6 0x62415f82e50a76 0xe4c0c182a7030a)) (q (w 0x20bc0b8875a801b 0x274c13f863302fa 0xc042808ab5131a 0xa0c21780eb001a) (w 0x14ec1c9810f0212 0x62415f82e50592 0x360c182a7030a 0x1ddc0c282e10ea9))))) (q (q (q (q (w 0x424009842f046e 0x14ec1c98b8f0226 0x340c182c901fe 0x44c0c48860801f) (w 0x25240898777001e 0x1fb43198376801f 0x2140ef816505e2 0xd5411b8139085e)) (q (w 0x14ec0dd817b18fa 0xe4c5c78ca51796 0x3400781830592 0x1ddc31985c6810b) (w 0x2aac3b981df05e2 0xdec04083b5114e 0x1de44ec818b0e82 0xd543cd8183072e))) (q (q (w 0x77c22287e4810f 0x229c3db80eb02a2 0x1d5c1bd80810d8e 0xd5404381850312) (w 0x2f2c30781bb0f36 0x2141c98b8f194a 0x3400781830592 0x384570400d9292)) (q (w 0x114182400f861e 0x26544fb40858592 0x60c072812d0052 0x3fc08b8767061e) (w 0x21449387b68053 0xc3c070812d0dea 0xa407f800f0306 0x21e1878aa8801f)))) (q (q (q (w 0x21c04289270035 0x62c070812d0dea 0x3fc1878183001e 0x6243ab400f8052) (w 0x62c3bc401b8e82 0x343c34029830a 0x21dc263400f801e 0x22f426a88fd1776)) (q (w 0x44c4b285351706 0x216006886f0306 0x624042800d10f9 0x1a84067400d801e) (w 0x2edc169879c801f 0x23fc5be866d160e 0x267467986490ada 0x2163c9859f1012))) (q (q (w 0x212043c65506e5 0x20244ce8cf30012 0x4043c9801c8013 0x109402f8a9a803b) (w 0x5d40b0815d06b2 0x34ca042c0830342 0x23404f8793029a 0x6840508443090e)) (q (w 0xdaa04bc05f0106 0x25c0b18105063e 0x27c0bb813b195e 0x4040d0805f011a) (w 0x21404185350a8e 0x1e4c4b685451866 0xdac0e5831e80bf 0x684537837d00d2)))))))) (q (q (q (q (q (q (q (w 0x4e43ce40978202 0x10940af815d012e 0x20c0d0879300be 0x17e4b685451866) (w 0xebc212812b0e7d 0x17c1b282a902c6 0x15146198083010a 0x744b681a10f26)) (q (w 0x143c619401d9006 0x7600e805f8a46 0x99a042c5bb0005 0xa400d40978a6a) (w 0xa600985d28037 0x1caa04fc18f12f5 0x136c48840a18d36 0x33e3298158816f))) (q (q (w 0x8e2072c431107d 0x135421941058a86 0x4b61c282aa8213 0x282a0a6c36d04d1) (w 0xc3c2774151861e 0x35618780d482b3 0x1c720aecd071515 0x17042fb41618026)) (q (w 0x5a62df8bee82c7 0x29720b8c3450f41 0x63c353417589b2 0x6ee0c882b482fb) (w 0x3620e5c6970aad 0x1c041a54017802e 0x77e0c7845281b3 0x18a20f2c18f0769)))) (q (q (q (w 0x32c01042398d2a 0x32e15780028043 0xa133c2b10005 0x75400142698566) (w 0x74e0e9800283ab 0xa13fc2a30005 0xaf400142838576 0xaae2d680028547)) (q (w 0xa157c5b90005 0x16cc00142b18b62 0xad618880028567 0xa15dc3170005) (w 0x1dc00142a5854a 0x1e603c800280ef 0xa037c06f0005 0x19c001406b80d6))) (q (q (w 0x7660ec800280cf 0xa15ec3150005 0x7d400142bf861a 0x7de0fb800283eb) (w 0xa0fec1fd0005 0x75c00141fb83f6 0x7760ee800283af 0xa039c0730005)) (q (w 0x7e4001421b8436 0x8ae115800283f3 0xa114c2290005 0x8b400142318462) (w 0x81610582048007 0x7aa104c20b0411 0x82c19241eb8416 0xb161058326845b))))) (q (q (q (q (w 0xc7a169c20b0645 0x7040f6420b8416 0xb5e0fd859883db 0xb8626c80790825) (w 0xb8e04280770d85 0xb963fd81f90e6d 0x49e093812903e5 0x812094ca7f0601)) (q (w 0xc3c503420584fa 0x7d4501427d8592 0xdfc4a68307075e 0x11c2179c2b50226) (w 0xbde2aa845109c6 0x154217dc4f7066d 0x7c16f42f785ee 0x10ba16fc0c9023e))) (q (q (w 0x1e4112430b924a 0x12241de430d857a 0x42c2fc88a28623 0x1754466831590da) (w 0x2d34086830908c6 0x1664321859b085e 0x2332086c86d07da 0x21b442480b30a8a)) (q (w 0xbe40ea8224862f 0xbe603985d512de 0xc0407988a5057d 0x62418b82f90612) (w 0x1e14321859b10ba 0xfb42cc86411a8a 0x319218ac86d062a 0xad4112830103aa)))) (q (q (q (w 0x20a418a8916862f 0x190c0868073062e 0x21b43df83ed0b32 0x99c03580a8821b) (w 0x194c178406b80fa 0xc560fc842e80fb 0x2f7c606863f0665 0x2acc58f4319961e)) (q (w 0x2644101808b085e 0x644405817f0d6a 0xfb405942038726 0x80c4a78645063f) (w 0x4f44058c350647 0xe4c3df84090322 0x1ac04c432596d2 0x15741fb83c102fe))) (q (q (w 0x2cc2af845f058a 0x1a4c1638141098e 0xb444a58707140a 0x336431c86430c8a) (w 0x1efc4698309134e 0x164c38a406b8726 0xc7c31e87070d26 0x2b52035c06b0726)) (q (w 0x26638386930b26 0xc7e1ca860504a1 0x129a193cc950f35 0xaec1d840c5818a) (w 0xd2e27e8c48865f 0x4c4097820b00f1 0x7741ed8c8086e7 0xe0e34a8c2686fb)))))) (q (q (q (q (q (w 0xe160fd82b51465 0x8021d3c08d0411 0x1fbc217420181de 0x34c21743ab99be) (w 0x41c09a8131008e 0x4c657a8af2808f 0x4c43dd850d0f1d 0xe44104413588e6)) (q (w 0x924168848b0606 0x1c403c8065085e 0x158a099c1070266 0x24a43c4400b8016) (w 0xfc40fe859a8493 0x15b40ee89cc875b 0xfb41df43b38556 0xe0401343b58566))) (q (q (w 0x92c1678316804f 0x894065827f03de 0x7be15981fb0462 0xc1c182832d0461) (w 0xc1c0fa824a862f 0xcb6422838b059e 0x25da1dcc5a512ed 0x9c614785a304e2)) (q (w 0x3e607c82d11819 0x7a60fd82ab03d1 0xc3c164817113e1 0xc5c1124171801a) (w 0xaae0fc8067051f 0x8ae18082770455 0x2074117c22f10e5 0xefe43c887d0777)))) (q (q (q (w 0xcba1e0c9e710c1 0x822197c2a3070e 0xadc484815d0096 0xec409682a30d72) (w 0x1104386404b8702 0x1784043867312c6 0x21ca096c64d0caa 0x1954430853d1616)) (q (w 0x1b1c1c188048763 0x218411f87a90762 0xad402543b190f6 0x2142fc83ac8097) (w 0x21b400987c0878b 0x18040fa812887ab 0x176c66880288253 0xc7403c82208053))) (q (q (w 0x14a42d480288443 0x13cc2e488588053 0x133218ec4ab0aea 0x61c08e80f30a7e) (w 0xc741e382e30ec6 0x2212171c499019a 0x191a18ec5170a0e 0x5ac520415182a2)) (q (w 0x4c05a84b509aa 0x9d20b5c1090d76 0x9d62fc84c1130e 0x21743c285910239) (w 0x78c1f088ae87af 0x196c44241e38bd6 0x14cc1f0c0330d1e 0xe9e04983a687cb))))) (q (q (q (q (w 0xfae48985391109 0x14ec1fac4db0f99 0xfb431f83b687ef 0x352c15a8a010d22) (w 0x31421dbc5330702 0x75c2c343f98a8e 0x10ba1ffc6490bd2 0x7ca031c06300de)) (q (w 0xc52037c25d04c6 0x22aa0eac31703aa 0x241c1ce425d83a6 0x151c1c98c9c84c7) (w 0x7e408a8a12862b 0xda412e4115857e 0xca212ec64d057e 0x1c7a18bc5470726))) (q (q (w 0x13f417b4329857e 0x743a542f7868a 0x202c3078884803b 0x624006876c86d3) (w 0x101e64d88848807 0xec643d86950761 0x2044205c2bd117d 0x103e542806309ae)) (q (w 0x2eba208c9b9111d 0x28744034417857a 0x135c205441f901e 0x1a5c32a89428817) (w 0x60c131442390da 0x41c0a084170c8a 0x2a1403184d7057a 0xc7422440638a66)))) (q (q (q (w 0x98e34d823f0bc6 0x2214125833111e1 0x8fc00782630c02 0x2212007c6bb1136) (w 0x98e34d8033144e 0x282198c5ff0c59 0x221423c85ff029e 0x1a6c0c985110286)) (q (w 0xc743e2414f8a66 0x10dc1b2827a8857 0x9ee1c086990caa 0xd96556811312d5) (w 0xe0413d8b690322 0x32c13f879a885b 0x24c41c38191075e 0x7ca1d7c0130576))) (q (q (w 0x280a218c32d03aa 0xe04094c04b0252 0x1a741cb88d90eda 0x1aec18b88108867) (w 0x211a21bc69f1546 0x1a7c18b443d8026 0x7431b82e6887f 0x136432a83ef116e)) (q (w 0x204200ec80f0ff6 0x1fec00e84438446 0x2ec442401d900a 0x195434a823f12da) (w 0x88c222c8110177 0x4c3fd8805003a 0x1e40c68416803b 0x7600e841789b2))))))) (q (q (q (q (q (q (w 0x17e11f805f17a9 0xf6c0e28505085d 0x13640eb858907a6 0x2a9c341830283af) (w 0x7cc23f84d30372 0x21fc37c8269038a 0xcb4276806f03ae 0xaf408382ab0266)) (q (w 0x4c00e859f1012 0x221200ec4d900f2 0x4041b984ed084a 0x136400983ef11d2) (w 0x40427688848373 0x32aa0ebc4d907de 0x63c18a4269853e 0xa7e3b687410226))) (q (q (w 0x1b2c010803d00b9 0x3344528c4b0246 0x6dc5dc829f0312 0xc540c7875a853f) (w 0x20242fa811304d2 0x151c14f836f0d26 0x10bc0fc88d0853f 0x70425483c70072)) (q (w 0x1c09c81470186 0x8401e81450302 0x48c18a828700a6 0x22941c9811313a6) (w 0x1e0c40789e90312 0x151c0928655053e 0x1ac418b844283f3 0x10ba0fcc1f9053f)))) (q (q (q (w 0x51c01c82e511a2 0x70425483c7028a 0xf400380ab0186 0x48c0c080530042) (w 0x274c0c18287114a 0x44c3588655062a 0x3342a383170726 0x4940fc87fb0ede)) (q (w 0x223a010c873003a 0xe600982230176 0x2ae3088b7f16c9 0xe43b780cd1692) (w 0x275442083b08073 0x740108039103a 0x1e2430380f0803b 0x25b40a581490e2e))) (q (q (w 0x19542a389d30c92 0x864e982870302 0x151c1c98113062a 0x21fc111888f0caa) (w 0x2d1c44740398026 0xe411185470726 0x7443988211012 0xe634b816a803b)) (q (w 0xabc27c80df06f9 0x45c26a841f0dce 0x103c1a2806300f2 0x1592031ca850072) (w 0x14cc03184890d36 0xdf2031c01d09aa 0x10bc15780730236 0x2b9c38d8aaf0ef6))))) (q (q (q (q (w 0x2ee3c1876d0f0a 0xe4c08988fd06d1 0x135429988110326 0x46e066884081e3) (w 0x135429980bb01e2 0x9644f540398072 0x1a6c0c985688177 0x135429980390912)) (q (w 0x6e201cc01d00c6 0x7403c81a50816 0x18840a1888480c7 0x64c29984d511fa) (w 0x18c3b780cd15f6 0x327200ec01d0072 0x17d413440398226 0x19bc0c789d30ea6))) (q (q (w 0x3c6358831680c7 0x218a00ec01d10a9 0xcec1a2886d0f62 0x52608d8778828f) (w 0x52e4368adb1005 0x6544fc837b1109 0x60612c856682d7 0x258a00ec01d10c9)) (q (w 0x1c04180835d03ea 0xafc12e884512de 0x203c0cac64d0592 0x20220fcc013113e) (w 0x1e2200ec01d0652 0x13d419b845515fe 0x3045a4425d89e6 0x7600e886484d3)))) (q (q (q (w 0x4c29981511789 0x14240aa888482a3 0x2bbc26a80130a32 0x8a20aac5330d36) (w 0x72114c2ff04ee 0x2042110c8030442 0x1a9420342779692 0x4c34c86550366)) (q (w 0xaae29e8884850f 0x192435280871109 0x21e00986990366 0x201454689e704ed) (w 0x2c8c16c8b488367 0x9de3c2877b143a 0x219411081b30039 0x23c0d581088443))) (q (q (w 0x88600e82210d3e 0xcb40ea80cb024d 0x136408387e90266 0xad4009807901f2) (w 0x1d6c14189c2824f 0x13f45da8a2b0676 0xe04103877d111e 0x54a099c287056a)) (q (w 0xc0c67b806f0c72 0x48c0798053065a 0x151c1b2406f823a 0x27543bc806f0306) (w 0xad41c080130266 0x7411082af024e 0xad45a4842c80df 0x9ec43f8277019a)))))) (q (q (q (q (q (w 0x1bc20b8873056a 0x1be110801d040e 0x1a7c6a583e7076d 0x2194110801d00de) (w 0x21e1af808680df 0x1be00e806f075d 0x69c041838706d1 0x1be03788548107)) (q (w 0x1e407c81070861 0xa8c0428433056a 0x18441cb80fd0026 0x19e400e880900de) (w 0x1a74404804b0676 0x2004009801d00de 0xe0415a81288097 0x1bc34e80130096))) (q (q (w 0x1a74197404b803a 0x74037804b1262 0x154c12e8554803b 0x44c035404b8122) (w 0x1eec26c876c80df 0x89a07cc66d110a 0xfb415982e107b6 0x1e12093c8df03fa)) (q (w 0x3e63bc822301f2 0x25c421781dd035d 0xffc442824b0932 0x15b4159866d0c92) (w 0x4a646f81f703fa 0x3e4094811b1021 0xacc2b68b07024e 0x246444240f987da)))) (q (q (q (w 0x1e426c87bb020a 0x1db4093c3ed0566 0x7cc2b98ab68267 0x19040e084a91722) (w 0x3cc00384cd0186 0x48c08e8053007a 0x201c0c480110e4a 0xfb4159880f100a)) (q (w 0x4cc4ce80cd0ffa 0x3e609380f90642 0x7ec16b8643125d 0xfb415980f90267) (w 0x3e409987fa81f3 0x74159801307da 0x19141ac8cbe81f3 0x26b42a0831f071a))) (q (q (w 0xffc3368929110a 0x88c583886d0caa 0x7415980130ada 0x200a0a9c0f910c2) (w 0x25bc4cd41a781f2 0xaf4186823104ae 0x6be0fd82b300f2 0x69c0d780f90eed)) (q (w 0xb1a0eac013003a 0x1814001875504ce 0x19142c781c105ce 0xc2406186390c86) (w 0x14c01e80f3000e 0x48c08e86550726 0x46c0c4886d039a 0x2184418886b10c6))))) (q (q (q (q (w 0x33400e81fb0026 0xc3a4886a8007 0xacc0d381d502a6 0x3e440d80f9003a) (w 0x126c20a83c28007 0xfb40158a411086 0x200a07cc4d50672 0xacc00180f9035e)) (q (w 0x6020a9c013003a 0x14ec0c987af0a5e 0x1a5c32a8be1017e 0x54c3bb811b10da) (w 0x7415980f910d6 0x3e440d80030026 0x7400982b30006 0x2fe34a826c8007))) (q (q (w 0x1a54660823911c9 0x2fc408411b8bf2 0xc2fc810b03f6 0x88c40240bf803a) (w 0x17e408581fb017e 0x42c4f1801d0006 0x2fe00e80030bf2 0xac40fd820f0235)) (q (w 0x74009886d1006 0x54c111886082a7 0x2fc40d80bf0006 0x261c1c6868c817f) (w 0x1a6c2fc848904ea 0x7400182b1017e 0x24a468140038026 0x1a6447980130c92)))) (q (q (q (w 0xe1432182d6817f 0x54c09381b282a7 0x7400182b307da 0x190c36a82c68303) (w 0xe142148bcd1a2e 0x1a641c082b503f6 0x280c3b5842e834f 0x7741f889890496)) (q (w 0x8942cc80cb04fe 0x8c20d7c56d0462 0x10bc16380730196 0xb442c783f10c0a) (w 0x54c5e68d170c86 0xe0415a81fb070a 0x7400982b31006 0x3e20a9c1810006))) (q (q (w 0x23c0c0c0130566 0x54e00e800302a6 0xacc2b68b070251 0x7f411b81e48253) (w 0x2c1c2cc86051252 0x7361f682b31722 0x47407987250999 0x75640287fb0312)) (q (w 0x166c2e486030491 0xbc40e0821b0aee 0x19040ea80c10432 0x4a440381cd0c86) (w 0x24173874b06d6 0x6543fd88050eda 0x7e400986550c9a 0x49c1f682b302a6))))))))) (q (q (q (q (q (q (q (q (w 0x4540864009803a 0xacc004881103f6 0x162a004c153003a 0x15b40ed86511912) (w 0x11b417d820c821b 0x4344c1855508d6 0x20143b68189033a 0x6dc3fe880f0ff6)) (q (w 0xbe4217410d8cc2 0x7ec24581150602 0x49c08682c9057e 0x54c00e80090566) (w 0x76411588aa8013 0x4542cb842f0c6a 0xb2415f81fb0916 0xbb41ae8758821b))) (q (q (w 0xbc40758758822b 0x190c1aa81150436 0x42c5c981f70c6a 0x17e4158810d078a) (w 0x54c00e80130012 0x19c039842e8013 0xafc0fd8c3c80cf 0x54c00e88030592)) (q (w 0x54c1d7800900e7 0x14cc34b842a8013 0x240c0801c821b 0x45658388848013) (w 0x4ca004c00900e5 0x200400e83ed0566 0x26004884f0012 0xacc03381af03dd)))) (q (q (q (w 0xad40fd838505a2 0xa2200ec0130702 0x7dc1ca8093054a 0x32ec59240738c0a) (w 0xe72049c2410722 0xbf2093c39f116a 0xc1c18186931a82 0x4ce0c683f88253)) (q (w 0x4cc0a9c18d0371 0x4a2099c655072e 0x44c2a380938126 0x4cc16288090726) (w 0x19541cb80090026 0xe5c14f412990ca 0x4cc111886c8267 0x2082094c8730252))) (q (q (w 0x206a0c0c12913ce 0x4a40c0819582f2 0x3c43fd41818012 0x604094881b033b) (w 0x33641d3808a835f 0x44c18a880b02fe 0x2acc19d82468117 0x303455482cf06a2)) (q (w 0x6e60d183130026 0x1d5414e846f13a1 0x3fc60681b90c7e 0x6e61c080090b4e) (w 0x73618981a30fd1 0x28ac58a85470115 0xe0427e81cd0efa 0x6bc4048865111e))))) (q (q (q (q (w 0x60600481810252 0xc20d7c0c7094d 0x2072094c1290302 0x4a443941818782) (w 0x7361c9808a8253 0x1a4c18482810411 0x14cc309404d809a 0x14cc0c981cc83ab)) (q (w 0x7560ea812883b7 0x27c41b781830115 0x75444783451502 0x24094888d0a66) (w 0x22c21f88208117 0x2272045c8090252 0xdbc30b8bf30b92 0xa6c3d38aa10bea))) (q (q (w 0x22c43241298d2e 0xc220eaca1f0117 0x1e2431b86390666 0x9442fa86170b92) (w 0x24a20eecaf90caa 0x2be412881dd0c06 0x24d20f9c39303bb 0x1814340861706b2)) (q (w 0xe0418c41f98bea 0xd045da41fd820e 0x44c575876c8433 0x32cc33d421b81e6) (w 0x63c49488851322 0xb9c46a874b07d2 0xfb426686370c8a 0xc7c32a896d06b2)))) (q (q (q (w 0x151c10d8221872e 0xb142d3808b0026 0xa7c00481d5072e 0x1914199421b872e) (w 0xe4c35b822591a6 0x1fec16287950457 0x8c62a3865513ce 0x204441481130649)) (q (w 0x24045821b0462 0x1984099421b83aa 0x4cc0d9819c8267 0x6ce0ea821b0cc2) (w 0x253c30182031109 0x127c31e86450d26 0xfb40d981130166 0x4cc2a3819d1546))) (q (q (w 0x22c009821b0cc2 0x151c089822a8167 0x22c32a83c1058a 0x75405988050012) (w 0x237c10183688267 0x44c1c986b10322 0xea44388547062e 0x2cc40289d50266)) (q (w 0x75404580090026 0x41c2a386f28167 0xe5c0a941338116 0x4ce05981330062) (w 0x1adc469859305f9 0x44c4e989e7058a 0x4cc40786550a8e 0x2cc0458009113e)))))) (q (q (q (q (q (w 0x198425f80308267 0x2ce05988790266 0x3e204cc0990e4d 0x2d207cc8070b56) (w 0x22c05acbe1063a 0x10dc03741338166 0x14cc04581331022 0x18fc112406f8166)) (q (w 0x3e4099c6b70226 0x2b9c1628a8106de 0x242998013072e 0xb4c21e87fa81f3) (w 0x22c03780f90746 0x1be0ea80090166 0x7544f488410061 0x2cc03780b5113e))) (q (q (w 0x7c45e5406f8116 0x17b433d89790c72 0x5b463e835910c6 0xe4c1bb8929063e) (w 0x16ac33640b38caa 0x100409740b58ada 0x14c62d85970b3a 0x7244bc821703e2)) (q (w 0x187c21280b510c6 0x24a444280b303f2 0x3fc1c989f906ee 0x5e432a808b0026) (w 0x169c0ca818d0536 0x1bc401806f0012 0x206c27e81b88167 0x21b440188610446)))) (q (q (q (w 0x218a059c06f0166 0xfa44bc89290e2e 0x200c012826b04de 0xa6c1a78c1317a6) (w 0x22c0098655032a 0x218465c875510ce 0x1bc0598777019a 0x2fac43640f98012)) (q (w 0x2184059877701f2 0x14ec09440b380de 0x24047881b0b4e 0x23f458380ac81f3) (w 0x15b44f684e10b56 0x23c07c87eb10c6 0x2cc0cc853b0116 0x200c037839301fe))) (q (q (w 0x2104436408b80de 0x1ddc066853b0252 0x2cc047881b0116 0x21ac03780090b4e) (w 0x1c94073406f80de 0x4c40282e70e96 0x1bc50a864d0caa 0x23da045c0090b4e)) (q (w 0xb24187800d020e 0x2414d808b015b 0x79c410808b80de 0x1c4c44240b380de) (w 0x13640b081050f76 0x285c05940e787da 0x1bc0f3808b0596 0x176437e834c8117))))) (q (q (q (q (w 0x1a4c2fa861704aa 0x2441cf836f0656 0x1df2048c29b13e2 0x8c3be40b38312) (w 0x22c05980910ade 0x195403780090b4e 0x246447854710e6 0x1c8c532806d085d)) (q (w 0x3254040c79b0102 0x1d3458a8ced110a 0x25944b6846908de 0x19542d380130096) (w 0x205400480230c9a 0x12e0378c911046 0x221464a84770101 0x2064b6865519da))) (q (q (w 0x60c0c3874d12ca 0x8c04380130096 0x1bc004808b1192 0x21e04881810122) (w 0x223a036c06d00f5 0x24a433d407b810e 0x17d430186170b92 0xcec1b7808784a2)) (q (w 0xe5c03d89f1073e 0x193400485a70536 0x2212048c65500de 0x19f4217809f07d2) (w 0xc7c4b2896d0f36 0x6e006801b045a 0x2400983970122 0x24603d808b00de)))) (q (q (q (w 0x60c0c380810e99 0x2fc116804b1206 0x244464852d0046 0x22c03780090026) (w 0x21a025c54700f6 0x27c419d83970caa 0x169c14d839f06de 0x4c1cb85470036)) (q (w 0x193403d808b0012 0x6e025818100de 0x1bc03d852d1021 0x22c00d878510f6) (w 0x7b456f401b8012 0xcdc012826f0422 0x114434786330c7e 0x155419d836f0a4e))) (q (q (w 0x1044f8839f0aa2 0x2d4c13c829b0f22 0x12e27e85a716be 0x1ac4025800d1011) (w 0x2400d8661072e 0x19840ce407b80de 0x1db44d9871e8103 0x20241b1871e810f)) (q (w 0x20c53840818102 0x444030808d00a2 0x2cbc036842f120a 0x77c09d8ab3158a) (w 0x1d2c134893112ca 0x4c0c38aa306c2 0x146043818300de 0x1bc00d807b0101))))))) (q (q (q (q (q (q (w 0x11bc073874c80db 0x79c358804b0aaa 0x13f4330800900de 0x34b2025c06d0036) (w 0x172c3bd856d0ca2 0x231c5eb83c70b92 0x1554228846d066e 0x13f4002877f0aa2)) (q (w 0x1bc00d806d0096 0xf1c2e48d2c8097 0x154419b88c717ae 0x1944235846d16a6) (w 0x8c3fe85550ada 0x24037804b0a5a 0x12e036801b09fa 0x1fea03dca1f00d9))) (q (q (w 0x100c028876f0a5a 0x6c036804b00f6 0x1c92025c00900de 0x151c0254051801a) (w 0x19841cb80f08097 0x1b41b0881c80db 0x3ac53182f080db 0x12c037806c80f7)) (q (w 0x6e02588050036 0x135c29988fd03ad 0x12e00d81990036 0x1b632883670179) (w 0x18f432d85cf1a91 0x41444240818a66 0x20e26a88fd0672 0xf7c442867d064d)))) (q (q (q (w 0x1a7c0e6822d0286 0x135408488fd0102 0x14cc004806f0026 0x22025c04b0036) (w 0x14cc0414081839a 0xcd2025c04b0036 0x64c0254083846e 0x18f4026401b8036)) (q (w 0x12e2998a5b1482 0x2b0c319835b06b9 0x1bc6054027804e 0x44c010404d8036) (w 0x20400986550726 0x21e43c180230a8e 0x3c4004801b00de 0x8600d880f009a))) (q (q (w 0x842968c0b0f05 0x6c43c806f101e 0x8600d82070012 0x320a026c4d702a1) (w 0xf0c44280f31396 0x41438d8aaf1482 0x13541f6802b0672 0x24009800d03b6)) (q (w 0x8402687830a66 0x9a015c01b00de 0x209c61f8a0106c6 0x1bc00982c90056) (w 0x84299854b0036 0x20a00dc01b101e 0x283c3bb80231262 0x218440d80a706c6))))) (q (q (q (q (w 0xbb4326886c8043 0x218c18780d5101a 0x14b401a833b0eee 0xa6c00688650742) (w 0x1bc40182c90042 0x2400d88610b4e 0x288c16182108043 0x1ed4180810303e2)) (q (w 0x1b6a013c2c9061e 0x198c02a81d1018a 0x23ec30b82150422 0xd1c012827304de) (w 0x2d6c211832b0536 0xcec1b780270eee 0x20c42d389f1073e 0x200c006829b10ce))) (q (q (w 0x1bc004808f1036 0x6c435801b0042 0x32741b681dc8037 0x60c1b7866f02ce) (w 0xa844f88bf30ea6 0x195414d88510026 0x2400d885b0b4e 0x19bc0318c9c8043)) (q (w 0x169c42e865506de 0x6c083800910b6 0xe7c0c183f8804f 0x2442d829b004e) (w 0x9e00d885d0caa 0xcec013866f03e5 0xa6c42881070042 0x6c42d85a710ba)))) (q (q (q (w 0x18c01c40218012 0xdbc42e86550cde 0x216c2d3829b17a6 0x882013c01b0012) (w 0xb14013866f0226 0x200400980210eea 0x169c42e839710a2 0x86004801b10b6)) (q (w 0x2b43ba852d10a9 0xa6c42888010042 0x8600d800910b6 0xe5c010866101e1) (w 0x24a010c01b1002 0x18fc189838103fa 0xda2013c107181a 0x44c0c881cd0646))) (q (q (w 0x6c1c080130cde 0x200401088190012 0x2b0408640218036 0x264025402b9136) (w 0xac42e8a8106de 0x206431e86370c8a 0x54408380270282 0x14cc42d801309ae)) (q (w 0xdbc09981da804f 0xe5c29982c51502 0x840138adb10ba 0x6c004885b1002) (w 0x29040728bf08057 0x135447588bd0ea6 0xc240f8821500b2 0xe7c1b781130a66)))))) (q (q (q (q (q (w 0xa6c01582c9001a 0x842d380270eea 0x6c004885b1002 0x9c21f8818804f) (w 0x86010801b1002 0x3844b284d90ac5 0x28941d54027831a 0x150409e81de8057)) (q (w 0x6c010884e8073 0x86006839e8037 0x12a41d484fb079d 0x12e00080c7035e) (w 0x223a026c74310d9 0x18e02686850bae 0x24bc30080490411 0x109c31e86450d26))) (q (q (w 0x41c0c6817f00d6 0x4645b488110f0a 0xddc465888480d7 0x1a541c180ff031a) (w 0x200c43687770caa 0x2d8a035c01300d6 0x16d45e8406f8d2a 0x2044443830319ee)) (q (w 0x7040a383c70232 0x9bc06183b90952 0x94079803d000e 0x22940918125058a) (w 0x6245d589d716b6 0x1ac08b834f019a 0x6dc1b7801b0762 0x6a040c009072e)))) (q (q (q (w 0x20e004839700d6 0x21e430854d10f5 0x20c04380630045 0x6c00480130102) (w 0x2ac07e406386de 0xf5441440818c22 0x2d944f383d48107 0x184403180fd16fe)) (q (w 0x175c43840638036 0x22e2eb8806810f 0x10ba047c22300c5 0x16a4675898903c6) (w 0x21ca048c707009e 0x6c2a38113005a 0x23c430808f100a 0x22e0458808811f))) (q (q (w 0x24e3be81590ee1 0x2665c986411a89 0x6c04980350ef6 0x2022049c0090b4a) (w 0x6c3b68101005a 0x1b7460340a78e4a 0x1144012842104de 0x8342b783470082)) (q (w 0x2eac0c48b5b1636 0x2d7c13c81b70fea 0x7c39940ab89fa 0x84410a8ad717ae) (w 0x94228826f066e 0x155456780410aa2 0x2d7c05580a7001a 0x2400d861104f2))))) (q (q (q (q (w 0x18c04781b709fa 0x1240a2806c803f 0x24bc13582090f36 0xcfc01285470226) (w 0xe8429687f5068e 0x22c164800d0126 0x4c0db801f0b4a 0x23c004836f0036)) (q (w 0x25243bb401f80c6 0x200c00d86110156 0x25243bd40498012 0x2192036c2a7006a) (w 0x1242d2806d0a5a 0x24031801f1006 0xd4438401f811e 0x220a024c5a510e6))) (q (q (w 0x82424682ad031e 0x85402c802d0eae 0x1e6c12181f10a8e 0x94089892f04d6) (w 0xcfc0248861180a 0xb2400683a1068e 0x23c00f8875100a 0x18c00d80090026)) (q (w 0x1df434e8980803f 0x175c40f402d9042 0x79c3b64049848a 0x27043b2406d8ff6) (w 0x6c009869d0fe6 0x1fec3928120811f 0x5ec09c80908127 0x1e54165818d06d2)))) (q (q (q (w 0x246049876f103e 0x24604885470e11 0x25dc10b826f007d 0x244016403f8392) (w 0x4c01f8beb0126 0x1b84330836f0036 0x2400f83710e06 0x1f04410403f80c6)) (q (w 0x167c2d280498092 0x240098093007e 0x24a01fc01f0036 0x2082048c01b0026) (w 0x24404789c50a5a 0x13f400f803f0012 0x6c30880fd00c6 0x8cc439403f803e))) (q (q (w 0x6c00f803f103a 0xfe08c888e803f 0x2d1c11f812d0555 0x10ec0b440638d2a) (w 0x22c43ae866a8127 0x3b43ad40a789fa 0x17e412d40ab8efa 0x196c2888884815b)) (q (w 0xcc34d85330d1e 0x2f628882628167 0x6c34d836f0a76 0x2cc00d401f803e) (w 0xe5c5e9806a8167 0x2fe004801b0762 0x234034c069085d 0x5c0bf816b1762)))))))) (q (q (q (q (q (q (w 0x100c3a58101106a 0x34402886900a2 0xe6c0c180bf068a 0x6c0048013073e) (w 0x20c00d4017803e 0x6c3088b7f15b2 0x6c05688208107 0x25fc33440ad802e)) (q (w 0xf2415b801b09fa 0x6c00980ad045e 0x5e2a380170106 0x195434a8b0b0155) (w 0x2042055c01b0026 0x21a405580ad8726 0x151c00f800917a6 0x2ae00b801b0762))) (q (q (w 0x20655180810035 0x276a055c0170156 0x79429281730882 0x38401c81df0482) (w 0x100c028874b071a 0xd14006880510d2 0x4c1cf839b0306 0xe6330801b0012)) (q (w 0x2a8c028c3930ff5 0x5c00f80ab0072 0x2d540278204802f 0x341a280be8073) (w 0xe7c1cd88030726 0x5c00d861101fa 0x2040414017803e 0x6c30880fd009f)))) (q (q (q (w 0xf9438284828103 0x20e299801b0d36 0xe6c19d800f0159 0x7c00d80130106) (w 0x56c1cf400f802e 0x200c32a81e10eee 0x1a6c00f800f10da 0xf82007c0170036)) (q (w 0xbaa041c5330d36 0x1974316822d1236 0xae427984d70c7e 0x17fc0508a1b0d16) (w 0x20c0a1888508f2 0x60c006833b0906 0x6c34d839f0736 0x224c29983970012))) (q (q (w 0x20e00f8017001e 0x224c04180211005 0x3f2007c01f001e 0x3c00d86110166) (w 0x3c0288017802e 0x22a007c0171546 0x167c00d80130092 0x3f400bc0090b4a)) (q (w 0x254a00fc01b0c22 0x24c458402181c2 0x2044024c2190696 0x15bc308880500be) (w 0x941a7806a80a3 0xa4c1468397036e 0xe5c0c4806a80bf 0x41c0ba8bce80d7))))) (q (q (q (q (w 0xf5c5ac81228107 0x123404187850b22 0x1b04387804b0b6a 0x1bc3b0806b024e) (w 0x6dc00983b100be 0xa3414980510532 0x12e00d8009001e 0x16d424680830291)) (q (w 0x15bc30880490eae 0x126149828d0532 0x14402483930095 0xa4c146801b0026) (w 0x10ba024c009001e 0x59c4ed8af1011a 0x12e2468965031e 0x18c408876116d2))) (q (q (w 0x3c14c828b0026 0x146004801b0092 0x15bc30889a11021 0x12400d80510726) (w 0xe64020821c80a3 0x1af4390872f014e 0x10627e8b5f0dde 0xa2c00985470095)) (q (w 0xa4c020804b8eae 0x6c308856f051a 0x201400780090532 0xa4c02480510082) (w 0x18440048299051a 0x15bc0db800f0036 0x2d24066802c8093 0xb6048801b0026)))) (q (q (q (w 0xb4048808f1041 0xeec024804f09fa 0x6a024c01b0092 0x4c2228393007e) (w 0x843a5403f8036 0x1c8410e800d0806 0x2d7c11185d1047a 0xa640db84fd0082)) (q (w 0x21cc010c293051a 0x6c3088009007e 0x23c4e2403f801e 0x146011806d09fa) (w 0x13c1dd8009005a 0x219400d8049007e 0xa641468040805b 0x221201fc4fd0da2))) (q (q (w 0x1a5411f851d0832 0x6c2fc800f0516 0x2e4c5b4809a8093 0x6c01680490bf2) (w 0x1260168049015a 0x1d541c581570299 0x124401804d10da 0xa2c00480130532)) (q (w 0x6c01685f9001e 0x3410e40498102 0x8f401087211006 0x1045af82230ba2) (w 0x13f414c828d0526 0x12e44424021836e 0x199a020c6330cb6 0x14f42a7888508d2)))))) (q (q (q (w 0x177c58c404d8a4e 0x196c4c48041110a 0x2441228ceb0e0e 0x2e402686610026) (w 0xb42fc84fd0b52 0x10600d800f0516 0x3f402083930071 0x2400780490042)) (q (w 0xe600d802d0c22 0x1dba020c7c1103d 0x2f9a026c7fb0132 0x26d42e4804d0d3a) (w 0x4c02081c90aee 0x3f401685f90516 0x2400780490042 0x14401c801b0c22))) (w 0x184400480210072 0x86024800f0036 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,9408794346271694823464),(2,548888),(3,297250220998180868),(4,17114497064),(5,65289927183388373549236372),(6,100609676443681),(7,140201960316976),(8,55531041890309),(9,163),(10,16175112405),(11,1148536116707401792),(12,15101255893),(13,17114726612),(14,9408879915220947345448),(15,140201960480832),(16,9408848400463614976085),(17,1026874044844417049),(18,477416199010238508),(19,118207768870964),(20,77380587593332083373121698),(21,534847527736942039470343110802),(22,1148544363850793045),(23,139103322161345),(24,16107044928),(25,1148550411231813822),(26,127008962437172),(27,17047003220),(31,2535578531065482733673296316211241),(35,65289927187904618030112900),(36,1148541064509882453),(37,5172611203737890333981491203547152),(45,125908511531156),(51,9799016488),(52,689131017068421254),(57,1148544910317723688),(59,9731907624),(60,10268778536),(61,73752592410659409078820916),(62,7859159749997756579892),(63,8154424768002230034485),(66,16175145000),(67,77077913371530811545518176),(75,122609976574048),(79,13758505095),(81,15369674905),(82,7674638256168252850309),(88,1139527816666292357),(90,139103724937421),(91,1153045213960839328),(92,132506655170767),(93,1013430877068910752),(94,9445881516150522364094),(97,29139474259987),(101,106114751766568),(103,990910679573217332),(104,9408979022454189686972),(107,9445877019147964702880),(108,69823436044559764602110084),(109,139654957113537),(110,562985691106353184),(116,117108257234996),(119,14295408692),(123,139102516428953),(126,140202094755904),(133,1085498367583903910),(138,9408884439714182676684),(141,631425893596731168533163466914),(146,5704802357),(152,118761551675525),(153,77077544396111991228793015),(154,9408825884671951413410),(155,1139534415010627600),(159,105015642619928),(165,140202833789052),(167,9408924968811555586173),(170,140203907621079),(174,7121271975400315388054),(175,9335043388883439091857),(177,499942443484299308),(179,8191322743263783567505),(181,9408758316379728429201),(183,84030084524244276837687302),(184,4949361075591410827854677457403945),(188,9408979005958292676649),(190,990909028627521670),(202,9408979005949635633193),(211,77078356093371535997550632),(214,7969862735735947444369),(216,963876435411542112),(218,1148557009375518910),(219,107),(221,8191223660772775305358),(222,139101174423664),(223,32038932580275921021665321),(226,981902929958592674),(227,14832804046),(229,77078356138428425811181729),(231,88255274473445787185610756),(233,95118829191208),(236,90718635196456),(244,1040457421293019176),(245,1026915284114505769),(247,4685801177438910023809953220173864),(250,100617059360808),(251,127005338427432),(253,127005875298344),(255,4169441577957216174129),(256,959372835851370548),(261,864792845494951977),(263,1148552611329007782),(265,1067471872701546632),(271,117112150016204),(273,563003285440045109),(275,1040449721691324548),(276,3874408231249658874001166062125096),(278,864792845495762985),(285,117110941868084),(295,29140346839060),(297,1013430327178879126),(300,15101280465),(303,1085494518219137190),(306,140202833780944),(312,37783101295547710209122345),(318,959370087005102132),(319,106114751782952),(322,131957436178623),(327,70124486763717618589302824),(336,436884902009708561),(337,132504104607784),(340,8117436684477937098892),(342,1085469776657268881),(344,132506789404712),(345,15638257704),(346,106115288719400),(349,106115287646248),(350,101717107744808),(351,101717106917416),(352,127008023158967),(354,864792843481686057),(356,12282388532),(358,8154424768010752860213),(362,8117540287063730061449),(363,8560329705973257527336),(367,29138736037893),(368,8560257632985922347048),(369,190088477613787477112328513237980545555422371584999449),(371,626473226744648405331644784657),(372,846777896022474804),(373,9002857885867223318580),(375,9002839868169239298100),(377,7932969247040316112936),(378,1777731),(379,37782510914149717935300640),(389,117110270378116),(391,101717107744820),(392,8892375605650248097928),(397,15101239429),(408,633902378027382639420001722460),(412,127008694296791),(425,7969961814928219381896),(427,1148550411231912081),(428,139100905914530),(432,118210453495860),(442,972895731106373767),(444,7121240438656440869006),(445,9408771827179080302737),(452,105015642783906),(455,138546787024920),(466,123709487726724),(468,55528894308372),(470,1071984270166253608),(471,140200684978216),(472,1148550411164024928),(473,1040457422299242536),(474,571993588077164196010753327144),(478,8560329705424642769032),(479,1008924521547956288),(482,1148550411633877032),(485,14899929301),(486,1787975236655292420),(494,8449622214436684669076),(501,77379554494590914934702240),(503,14430101657),(506,1153045214564884640),(507,1153061707440627872),(509,9003033546046249164948),(510,959367336950964276),(514,123709353918617),(516,999917327729746074),(520,15436882044),(522,70126220915314025257164935),(525,9408924972109419520162),(526,127008492937429),(535,9798992004),(538,127008023158934),(550,7896161295394677465141),(551,140203907473601),(569,140202162692303),(573,1040449725718012039),(577,9445818456959444689056),(581,968375087236694163),(590,1139532216055480416),(605,17114554581),(606,9261364524272049627284),(613,66498890031623878579757190),(626,4949504700515868895135628879511685),(629,1013427024415604872),(639,130857387729111),(641,1148550411634393254),(661,138546787385428),(662,8523219974115425591321),(663,137454054760658),(667,9372026980363983839438),(693,1099002018633785491),(696,472933491915661332),(700,1139528917520408738),(701,139104395829441),(704,4612122903329531928601),(714,100615582834820),(754,7969925792727800356997),(765,8892375605649576943782),(774,1144046262788145326),(791,1153054011261837488),(809,16443416628),(827,76473782561672966346342588),(835,1153045214564884685),(852,9408879910273146044591),(863,64986847173749877496774709),(864,3318039),(866,7932964742889389326389),(869,3318025),(873,15369682996),(875,1153060608666992819),(876,3252517),(881,2435177404754204606468),(884,562985690569449504),(885,1783483730447679532),(887,1819512527466643500),(891,7969961830874493370502),(901,8523395679932774629508),(905,972890232742617221),(909,999917878961954951),(918,7859141735599918301236),(922,7969822202790015082647),(926,139647775719556),(943,12282159236),(966,14295408774),(970,118210386124864),(972,117657543164036),(977,55528894136325),(982,9408979015306290307234),(988,132506252386497),(1008,123709353992340),(1023,8560329682882506645654),(1035,563005483121025065),(1053,77078356093389130197033122),(1056,68723839246356),(1057,8560302679978654875781),(1060,968378385771675814),(1090,14631420108),(1098,8191178622027722571921),(1099,144128933514870791),(1113,1099010815733571789),(1118,123709488226454),(1125,140754602909879),(1135,127008962699430),(1139,122060287959175),(1148,9335178535359059820653),(1150,1013431976446238880),(1154,968383332164452484),(1157,508942496181780497),(1162,127005875118215),(1168,118761685926023),(1169,118761551667347),(1170,14295687315),(1172,16980353230),(1176,12953559092),(1179,9002839870917078843444),(1183,7010483406423381401742),(1187,633901773380108981307044020374),(1188,140200014716980),(1192,118761551667348),(1199,9002839868169843277876),(1203,9003024538846994514068),(1206,16980336855),(1207,140200551833772),(1212,4169419059958408093734),(1218,139654084722793),(1224,1148539963320828054),(1225,436871705521209361),(1227,68725651284021),(1234,113263389139078),(1236,88512363921416),(1246,9445746396616225054880),(1263,9224471039422963835027),(1272,508942496047636512),(1278,972895730301067411),(1294,68727060865084),(1296,4612194982366663966756),(1322,1044952775589658724),(1328,9335178535360133562461),(1332,62266801009150399167463567),(1337,1139534415213011092),(1354,4169432557562009690129),(1361,1581247),(1374,1130522268155822230),(1381,1144032515134251140),(1395,563012082606809141),(1406,9445881522747994710178),(1412,139102651064468),(1464,139102651064525),(1469,118761685901447),(1471,141295566585920),(1477,9445818456959444811936),(1487,8302025743848535875744),(1493,436884902009765913),(1500,508960088569397265),(1501,120411020517526),(1507,132506654990502),(1509,1148518522240155798),(1513,436884902143983641),(1525,563003285439946777),(1532,1148557009375518903),(1545,292763115857453076),(1547,65289115526649130328965268),(1548,68723436593188),(1594,436884902144081945),(1609,508966138500735024),(1622,932341890627543176),(1628,436871705521192977),(1639,1139543211171651746),(1644,1130507972356915350),(1645,1139544861982810300),(1648,292747721016745992),(1649,292756517445337105),(1658,1013430876934627488),(1668,141304224686176),(1671,127008962683044)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x12a01cc56f010d 0xe443888170532 0xefc0048049001e 0x2184016801b0c22) (w 0x8601088050042 0x184400b81b7007d 0x3c01085a50036 0x200a00bc0490012)) (q (w 0x1240168223006a 0x220401f4017802e 0x169400d8611002e 0x124004800f0042) (w 0x218200bc021003e 0x842d28017010e 0x5e00d8009005a 0x7e00b81550035))) (q (q (w 0x53a010c0170296 0x2212016c00f0516 0x2e2c24184f30662 0x123c010869b0516) (w 0x7c3aa83570352 0x6c00780090532 0x3e00b853b002e 0x184407e802d0041)) (q (w 0x3e00d8017001e 0x23409c80690151 0x5ec0448487055a 0x5ac4c8817f112a) (w 0x1dd200bc18f01fe 0x3c42a401f9292 0x4cc00b82c48043 0xe5c009839d06de)))) (q (q (q (w 0x21741a282a10ea6 0x214400d802117f2 0x5a016c00f0012 0xb40c487750726) (w 0x4c1a282a10ea6 0x6c0108bf910ba 0x5e007800910a2 0x213c00b852d003d)) (q (w 0x3c00488510042 0x242a3884e8013 0x2f2004c00f1002 0x6c004869b0726) (w 0x3c40080090a76 0x113c20d88848013 0xe1c346865b0026 0x17e400488190d3a))) (q (q (w 0x26007801b0042 0x4d448289230389 0x4c23984d10262 0x2424984d1098a) (w 0xd140c489f0801f 0x3e2a3800e802f 0x105422084cb05a9 0xfb421a8413081a)) (q (w 0x7e00983d109a2 0x8606980df0e79 0x32c13f811302b9 0xe62bd8884805b) (w 0x25b4442854502cd 0xfe00985e70bd2 0x10631e836d0ce9 0xd4a024c013128d))))) (q (q (q (q (w 0x336c442404b831a 0xbca026c5db1166 0x94c05d404f8322 0xad4016804e80a3) (w 0xd041a486ea805b 0x2540e382a8809f 0x17e0098379013a 0x124c49283750ded)) (q (w 0x94c442406389a2 0xd62034c4d5117a 0x4c396406b8026 0x1be009838880db) (w 0x1eb2040c0131129 0x4c41d40838026 0x226009815e810f 0x3da045c01315f9))) (q (q (w 0x4c667408f8026 0x24e009870a8123 0x6ea04cc0130af1 0x4c482409b8026) (w 0x286009811a813b 0xed2053c0130451 0x4c0f740a98026 0xa600980288157)) (q (w 0x2692009c013034d 0x44c47388fd117a 0x6ac26a85350812 0x13340208080815b) (w 0x12449483f30a8a 0x18cc25e403f807e 0xad403380aa8083 0x20648a817c8093)))) (q (q (q (w 0xc2a055c25904c9 0xfec2cb40b38636 0x17e40fd8503041e 0x14840444085810a) (w 0x29a449f802a817b 0x3fc189837f182e 0x2fe23b88848057 0x19aa062c44d10c1)) (q (w 0xfa063c57705b2 0x206a01fc1130c92 0xb4404402f805e 0x32e0fa8300805b) (w 0x217a017c02f10d9 0x35606080cd14e6 0x386448800f10c9 0x204a072c0fd10dd))) (q (q (w 0x3ae40180e7801e 0x3b6451800f10d9 0x2082078c41110e5 0x3c40d402d805a) (w 0x3c43e40f79056 0xcf416e40f990c2 0x40e09b852a81fb 0x212a082c3b110f9)) (q (w 0x352084c831001e 0x3b408280d5801e 0xa63518028821b 0x47207ac0f505bd) (w 0xbc4304111912e 0x21bc46f8888805f 0x384075801303f6 0x122c024411981da)))))) (q (q (q (q (q (w 0x4c0fd886f0093 0x2c2442f411b856a 0x46c075412190de 0x3b407081190ade) (w 0x3c06d887c8233 0x3da017c0ed005e 0x4440b741198232 0x2002088c11d0246)) (q (w 0x7dc408874b017a 0x1e3440040bd83f6 0xeb42cd81fb017a 0x2ca05ec2b307da) (w 0x200c4308755122a 0x2f605e884f024f 0x49a081c10310a1 0x222093c103083a))) (q (q (w 0xb9c290875500e6 0x226041886080e7 0x1b2c0128bb90221 0x4a60c486ef0d82) (w 0x4b6444800f10c5 0x442094c0fd0251 0x1b0436580251216 0x3d2088c0fd0dde)) (q (w 0x10bc0e7803b0002 0xecc3af8cd913be 0x3ac0fd812d0ada 0x185c66c88f88003) (w 0x47c19d839901e6 0x1760c2805d05ba 0xec04c80b310c1 0x127400087a300ba)))) (q (q (q (w 0x17d414284630c96 0x184405e81270206 0x61407581fb01da 0x25b428d80ba8003) (w 0x1284001886f10fa 0x4440c180010007 0x1b2c36086d90252 0xe5c07e86ef0dd6)) (q (w 0x2182000c0ed01c2 0x192c043803b80e6 0x48400d800f0caa 0x3ac00080c1019a) (w 0x630880e101da 0x1abc00d800f00fd 0x172431c86d70cf6 0x185c0fd8cd90612))) (q (q (w 0x9cc19d80eb01e6 0x2f4c5d5811d06de 0xe5c308854b0312 0xfb4430405d8522) (w 0x19ec15985990a36 0x185c31c86430b92 0xdbc1398cd90612 0xe841cf80f30676)) (q (w 0x1ce0fd8291023a 0x118c04c80890c19 0xc05e81270206 0x18440398183030a) (w 0x3b402e826b072e 0x192c01d400381d6 0x6c00786550106 0xc06080cd0242))))) (q (q (q (q (w 0x46400080e101da 0x254444240018c22 0x25a001c5450a7e 0xe200dc41d16e2) (w 0xfb4048885f05c6 0xbc014862f025a 0x3b407b800f0546 0xc407080e516fe)) (q (w 0x24a433b40298002 0x21ac00788a08063 0x18d403580308073 0x17ec12f810b0c76) (w 0xfb407581fb05ae 0x342018c0e10562 0xdbc63a833b059a 0x21bc00481b50c96))) (q (q (w 0xc607083970062 0xc4406b80531351 0x3424082800f021a 0x72c1fb403b81da) (w 0x342401d886f0012 0xe41588031020a 0x401480e101da 0x2a44164001836e)) (q (w 0xfb44fe812500ce 0x1ff441e82f51062 0x14fc00f88848053 0x30a00fc41d0a8a) (w 0x48c01e80070ae2 0x1e00880cd023a 0x20ac07581e90235 0x38400783ed01da)))) (q (q (q (w 0x13442728aca8023 0xc61f68435083a 0xc442f8189000d 0x261409686350c82) (w 0x4407581e905ae 0xfb401480010b3e 0x1d8a003c0e1001e 0xef4029807719c2)) (q (w 0x35419c80f704b2 0x3b4003887d01b6 0x42cf800f01c2 0x15b405a8114800f) (w 0x1a5443585a1025a 0x242cf808b0976 0x1c432886d10de 0x1e3404240018002))) (q (q (w 0x7ec5e383c5038e 0x4625d80aa800f 0x3040668b0910a9 0xd0c5d580f08053) (w 0x223c014824f005a 0x190c03788488053 0xfb407581fb05ae 0x4014824d0566)) (q (w 0xb60e08a548053 0x245d5808710c1 0x206c4358343052e 0x21bc4b78013036a) (w 0x2194000824d1006 0x6014886d0052 0x1d2c0588921085d 0x2bc04c84d10926))))))) (q (q (q (q (q (q (w 0x3cc4c98b090f2a 0x2fa009c01b086a 0x15140bf401b8902 0xa627f853708ca) (w 0xc632480b90099 0x364389811300d1 0xf61d4812c8077 0x1d8c089819b0052)) (q (w 0x217c0668cb91546 0xbc0de86110026 0x4e075800f1056 0x9413789790259) (w 0x1abc1cf833d007e 0x3ac308829b13e2 0x3346718763072e 0x3c0db81890a96))) (q (q (w 0x1ac018803c804b 0x9401c85af0ffe 0x3340c4811d01e6 0x38407582c110be) (w 0x27f401d4025801e 0x1d8c012887d09aa 0xb0442f80cd19c6 0xfb40098397058a)) (q (w 0x3c00080e101d6 0x15c02a86e28027 0x169c10b82110186 0x960e18235052a) (w 0xb0442f80cd1825 0x3ac01281bd01ee 0x4c00780e10212 0x343a009c0ed0002)))) (q (q (q (w 0x2043aa40258382 0x48c19d82cd00b2 0x624437800913e2 0xbe2d780a08053) (w 0xb640408a950ea9 0x27c4014833b059a 0x169c43780090312 0x200c017886b0112)) (q (w 0x243258179032a 0x4c432800110de 0x2212000c01310da 0x17c6568177027a) (w 0x27c0878061011a 0x4e0c8837f02fa 0x142014c00910dd 0xbe26a81130326))) (q (q (w 0x3c43e801910bd 0xfd405b83ea8063 0xc1e5403b89b6 0x7c42f400389a2) (w 0xb200fc2b3001e 0xb61a08c19143a 0xad40fd88df0091 0xf400e886e807b)) (q (w 0x7607080f701d6 0x2eac63a802d03fd 0x314437800710d6 0x88c1a2854b003e) (w 0xacc00e80eb0002 0x217a003c1b701c2 0x67c01d401d8012 0x74430886f0d3e))))) (q (q (q (q (w 0x210c049401f8062 0xce426a83ed0a6a 0x1284004887d10de 0x38407b82b3003e) (w 0x14bc442402d800e 0x1f8467a8041043e 0xc60c9851509b6 0x20aa00fc01f01ed)) (q (w 0x304018403b8022 0xf600888a08063 0x1a2018c0310039 0xfe0c9811311fa) (w 0x4600c801110dd 0x265c279802f01d5 0x3e4008800910de 0x1e0008007005a))) (q (q (w 0x6626a8535007d 0xe4c34380331109 0xb634d853b1196 0x3aa017c0cd0061) (w 0x1284004886f015a 0xbc42080f7003e 0xb6a00fc54b0002 0x6fa012c865004a)) (q (w 0x6242c08bab01ba 0xbe0e48c19068a 0xbc072806301d5 0xe40db8015025a) (w 0x245f5885e802b 0xf3200ac015005f 0x13c06380c90872 0x9c42e583a91442)))) (q (q (q (w 0xc62d38a1d0392 0xb7406080030049 0x1d7c04d80a48007 0x71c1bd80950a92) (w 0x1d5425d801b0026 0x3ac551806310de 0x3dc65c80138322 0x2a54009401b8676)) (q (w 0xc19d801b05b2 0x6dc2508031025a 0x542d3801701ee 0x400f80f9005e) (w 0x3c3c34001800e 0x600080038eee 0xaf40fd80ff051d 0xacc03c8803000f))) (q (q (w 0xf6411340138002 0xacc1f6847b05c2 0x204a009c0010026 0x1e40098009000e) (w 0x21b2003c2b30002 0x1c4324013811e 0x540078890802b 0x12c0004007800e)) (q (w 0x1afa00ac0070416 0x10bc00080fb01a6 0x400a807100ca 0x2a00ac00109b2) (w 0x4005c107031a 0x29840764017802a 0xe8417b85510676 0x149c3b182990316)))))) (q (q (q (q (q (w 0x2af4109809f0c6e 0x221409583750e36 0x2dec023885f013a 0x63407180d301be) (w 0x1c08b80050042 0x40838bbb001e 0x3c07b887d002e 0x1600084d9002a)) (q (w 0x135c00586c50001 0xe92005c001000a 0x1400580d301be 0x6b401540058002) (w 0x65c1f780e70626 0x1400084d90202 0x2e0008013000b 0x213a009c0051005))) (q (q (w 0xa2005c0050016 0x2e002800b0942 0x2c1a282a1000d 0xf642f28130802b) (w 0x137c03a812f0b2a 0x543aa81a101c6 0xa400280130002 0x1cd460b4015800a)) (q (w 0x38c0d1831309be 0x218400a80e4802f 0x28c4314015800a 0x4002800b15ce) (w 0x5c40d4015802a 0x40028013002a 0x2e7a00ac0050052 0xf7425b821f08f2)))) (q (q (q (w 0x145407181a50c9e 0x1a00bc00109ba 0x2f2c3554007902e 0x1e6427589bd008a) (w 0x15ac2ca8645043e 0xf741f18017096e 0x137400388630c9e 0x198407184050a2a)) (q (w 0x6c440d81a50016 0x400980150a96 0x60028029000a 0x1600080ef00b5) (w 0x1b4a003c2bb0401 0x1a002c001000a 0x145406740078002 0x404013400b8002))) (q (q (w 0x2440940138002 0x41754005800a 0x5e00082ee802b 0x3ba00dc00105d1) (w 0x4329401f8002 0x9600082c88043 0x2522013c001126d 0x44af402b8002)) (q (w 0xc60008930805f 0x1b2011c0010045 0x401a40338002 0xe600083fc806b) (w 0x8ea01fc001071d 0x41b040418002 0x11e000830e808b 0x762024c00101d1))))) (q (q (q (q (w 0x4006404b8002 0x13600082be801b 0x9f2027c00103a5 0x41d740518002) (w 0x156000817080a7 0x1ea02bc00100f9 0xd407040018002 0xbc0f54005800a)) (q (w 0x1dec02a8806805f 0x7aa01ac005103e 0x594000805704c2 0x6002801f0042) (w 0xbe002802f002d 0x6ac000864512cd 0xc428a8021003e 0xc040fa80328003))) (q (q (w 0xc6012804d027e 0xc402480ff004d 0x32a013c04d0042 0xc602680250722) (w 0xc402680250065 0x224401380088063 0xc0407f813e804f 0x9401381fb060a)) (q (w 0xc40044027809a 0xcec00d40319122 0x4741ce804b0182 0x34026886f1596) (w 0xc14180836f01e6 0xc4026802503f6 0x1e3200dc0eb004e 0x5400b80a70086)))) (q (q (q (w 0x244b78021009e 0x7ec18283010036 0x3ac02680250062 0x7401b8006802b) (w 0xa2003c0151056 0x1c2508813008a 0x206a003c0151056 0x56003800f002a)) (q (w 0x1e00a8053000d 0x217c01b80391025 0xac00140158f0e 0xba00ac01501d6) (w 0xc6c11680178c8a 0x843dc801f0016 0x1a00dc00709b6 0x9e00a80050046))) (q (q (w 0xae013801110f9 0x6a013c02701f1 0xf40138015022e 0xac013802d004e) (w 0x6e00e8027007a 0x217c01b80390f0d 0xb62d380068057 0x11c02886a900d5)) (q (w 0x9401f88650006 0x9cc0b14003801e 0x172c19f86171926 0xd44f886e9073e) (w 0xa6c1cb802d0006 0xac00680210036 0xe00e800701d6 0x1c002802301f1)))))))) (q (q (w 0x740088003000b 0xc6c00b800a8007 0x8411684db003e 0x45c00e8001000e) (w 0x60038015004e 0xc00e803b004d 0x1284000801d0082 0x1400987868003)) (q (w 0x3aa001c0010052 0x401480030032 0x10012 0x0) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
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
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h28 h44 h59 h60 h64 h78 h79 h100 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u60 (R u59 (R u57 Z3000 57) 59) 60)
  have u51 := (R u60 (R u59 (R u57 Z3001 57) 59) 60)
  have u43 := (R u60 (R u59 (R u57 Z3002 57) 59) 60)
  have u27 := (R u60 (R u59 (R u57 Z3003 57) 59) 60)
  have u124 := (R u60 Z3052 60)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4054 u27 27),(R u1 Z5 1),(R u1 Z5 1)⟩,Z980,(R u100 Z1852 100),Z2841⟩,⟨⟨(R u78 Z287 78),Z4142,(R u78 Z287 78),(R u78 Z287 78)⟩,(R u85 Z1168 85),(R u100 Z2050 100),Z3245⟩,⟨(R u79 Z545 79),(R Z1389 u123 123),Z2346,Z3608⟩,⟨(R u79 Z776 79),Z1586,Z2586,Z3935⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4072 u51 51),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1020,(R u37 (R Z1888 u5 5) 37),Z2894⟩,⟨⟨Z401,(R Z4164 u63 63),Z401,Z401⟩,Z1206,Z2117,Z3304⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R Z1443 u124 124),(R u78 Z2374 78),Z3692⟩,⟨(R u78 Z814 78),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u60 Z2658 60),Z3996⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4093,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1060 85),(R u101 Z1933 101),(R u121 Z2942 121)⟩,⟨Z459,Z1230,Z2203,Z3326⟩,⟨(R u78 Z654 78),Z1507,(R u79 Z2424 79),Z3895⟩,⟨Z883,(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2716 21) 37),(R Z4015 u63 63)⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z4124 u43 43),(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 Z1108 85),(R u101 Z1997 101),Z3158⟩,⟨(R u78 Z497 78),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u100 Z2267 100),Z3503⟩,⟨(R u78 Z721 78),(R u78 Z1540 78),Z2482,Z3916⟩,⟨Z927,Z1757,Z2793,(R Z4034 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4058 u27 27) u51 51),(R u65 Z19 65),(R u65 Z19 65)⟩,Z985,(R u100 Z1857 100),Z2853⟩,⟨⟨(R u78 Z293 78),(R Z4147 u63 63),(R u78 Z293 78),(R u78 Z293 78)⟩,Z1180,(R u100 Z2054 100),Z3257⟩,⟨(R u79 Z550 79),(R Z1393 u123 123),(R u78 Z2359 78),Z3633⟩,⟨Z796,(R u79 Z1591 79),Z2590,Z3981⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4077,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1036,(R u101 Z1892 101),Z2907⟩,⟨Z405,Z1216,(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),(R Z3311 u124 124)⟩,⟨Z603,Z1447,(R (R (R Z2408 u15 15) u43 43) u63 63),Z3750⟩,⟨(R u78 Z818 78),Z1647,Z2674,Z4000⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4100,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1069 85),(R u101 Z1938 101),(R u121 Z2977 121)⟩,⟨Z473,(R u121 Z1265 121),(R Z2220 u123 123),Z3352⟩,⟨(R u78 Z700 78),Z1518,(R u79 Z2428 79),Z3901⟩,⟨Z898,Z1729,Z2753,Z4019⟩⟩,⟨⟨⟨Z178,(R Z4128 u43 43),Z178,Z178⟩,Z1128,Z2011,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z501,Z1335,(R u101 Z2311 101),Z3519⟩,⟨(R u79 Z755 79),Z1544,Z2486,Z3922⟩,⟨Z931,(R u100 Z1797 100),Z2797,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4063 u27 27),(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1011 u28 28) u148 148),(R u100 Z1867 100),Z2859⟩,⟨⟨Z333,(R (R Z4153 u51 51) u63 63),Z333,Z333⟩,Z1191,Z2061,(R Z3262 u123 123)⟩,⟨(R u79 Z556 79),Z1425,Z2366,Z3641⟩,⟨(R u79 (R u78 Z806 78) 79),Z1597,Z2627,(R Z3985 u27 27)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4083 u43 43),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1040,(R u101 (R Z1904 u69 69) 101),Z2911⟩,⟨(R u65 Z437 65),Z1220,Z2156,(R Z3316 u124 124)⟩,⟨Z614,(R u85 Z1487 85),Z2413,Z3811⟩,⟨Z823,Z1654,Z2680,(R Z4004 u51 51)⟩⟩,⟨⟨⟨Z139,Z4115,Z139,Z139⟩,(R u21 Z1078 21),(R u37 Z1960 37),(R u121 Z2981 121)⟩,⟨(R Z484 u14 14),(R u121 Z1277 121),(R u100 Z2251 100),Z3417⟩,⟨(R u78 Z706 78),(R u78 Z1529 78),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3905⟩,⟨Z908,(R u100 Z1749 100),Z2770,(R Z4024 u43 43)⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4133,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u21 Z1142 21),(R Z2034 u36 36),Z3204⟩,⟨Z505,Z1339,Z2325,Z3525⟩,⟨(R u79 Z761 79),(R (R (R Z1576 u15 15) u27 27) u63 63),Z2557,Z3926⟩,⟨Z936,(R u100 Z1801 100),Z2803,(R Z4043 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4068,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1016,(R u37 Z1873 37),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R Z349 u69 69),Z4159,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1199,(R u121 Z2102 121),Z3294⟩,⟨Z567,Z1432,(R u78 Z2370 78),Z3668⟩,⟨(R u79 Z810 79),Z1620,(R Z2644 u123 123),Z3990⟩⟩,⟨⟨⟨Z87,Z4087,Z87,Z87⟩,(R u21 Z1046 21),(R u37 Z1910 37),(R u121 Z2934 121)⟩,⟨(R u65 Z446 65),Z1224,Z2167,Z3321⟩,⟨(R u79 (R u78 Z645 78) 79),Z1496,(R u79 Z2417 79),Z3825⟩,⟨(R u85 (R u65 Z862 65) 85),Z1658,(R u100 Z2689 100),Z4009⟩⟩,⟨⟨⟨Z158,Z4119,Z158,Z158⟩,(R u85 Z1104 85),(R u101 Z1986 101),(R u121 Z3138 121)⟩,⟨(R u78 Z491 78),Z1305,(R u100 Z2258 100),Z3491⟩,⟨(R u78 Z715 78),(R u78 Z1536 78),Z2470,Z3910⟩,⟨Z923,(R u100 Z1753 100),Z2778,Z4028⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4137,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u85 Z1158 85),Z2045,Z3208⟩,⟨Z541,Z1373,Z2335,Z3602⟩,⟨(R u79 Z772 79),(R u79 Z1582 79),(R (R (R Z2565 u49 49) u58 58) u178 178),Z3931⟩,⟨Z970,Z1817,Z2837,(R Z4049 u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4055 u27 27) u43 43),(R u1 Z6 1),(R u1 Z6 1)⟩,Z982,(R u100 Z1853 100),Z2849⟩,⟨⟨(R u78 Z288 78),Z4143,(R u78 Z288 78),(R u78 Z288 78)⟩,(R u85 Z1169 85),Z2051,Z3246⟩,⟨Z546,(R Z1390 u123 123),(R Z2354 u14 14),Z3610⟩,⟨Z777,(R u79 Z1587 79),Z2587,Z3936⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4073,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1022,(R u101 Z1889 101),Z2900⟩,⟨⟨Z402,(R Z4167 u63 63),Z402,Z402⟩,Z1213,Z2135,Z3305⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R Z1444 u124 124),(R u78 Z2375 78),Z3694⟩,⟨(R u78 Z815 78),Z1634,Z2660,(R Z3997 u43 43)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4095,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1062 85),(R u101 Z1934 101),(R u121 Z2943 121)⟩,⟨Z462,Z1231,Z2214,Z3327⟩,⟨(R u79 Z660 79),Z1511,Z2425,Z3898⟩,⟨Z894,(R u101 (R u65 Z1703 65) 101),(R u101 (R u85 Z2736 85) 101),(R Z4016 u63 63)⟩⟩,⟨⟨⟨Z175,(R Z4125 u43 43),Z175,Z175⟩,(R u85 Z1109 85),(R u101 Z1998 101),Z3178⟩,⟨(R u78 Z498 78),Z1325,(R u37 Z2278 37),Z3505⟩,⟨(R u78 Z722 78),Z1541,Z2483,(R Z3917 u63 63)⟩,⟨Z928,Z1758,Z2794,Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4059 u27 27),(R u65 Z21 65),(R u65 Z21 65)⟩,Z989,(R u100 Z1859 100),Z2855⟩,⟨⟨(R Z296 u69 69),(R Z4148 u51 51),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1182,(R u100 Z2055 100),(R Z3258 u123 123)⟩,⟨(R u79 Z551 79),Z1421,Z2361,Z3635⟩,⟨Z797,Z1592,Z2591,Z3982⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4078 u63 63),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1037,(R u101 Z1894 101),Z2908⟩,⟨Z406,Z1217,(R (R (R Z2143 u44 44) u58 58) u170 170),(R Z3312 u124 124)⟩,⟨Z605,(R u21 Z1449 21),Z2409,Z3752⟩,⟨(R u78 Z819 78),Z1650,(R u100 Z2676 100),Z4001⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4101 u63 63),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1939 101),(R u121 Z2978 121)⟩,⟨Z474,(R u121 Z1268 121),(R Z2221 u123 123),Z3357⟩,⟨(R u78 Z701 78),(R Z1521 u14 14),Z2435,(R Z3902 u27 27)⟩,⟨Z899,Z1732,Z2764,Z4020⟩⟩,⟨⟨⟨Z179,(R Z4129 u43 43),Z179,Z179⟩,Z1129,Z2019,(R (R (R Z3182 u61 61) u64 64) u190 190)⟩,⟨(R u78 Z502 78),Z1336,(R u101 Z2316 101),Z3521⟩,⟨(R u79 Z756 79),(R u78 Z1545 78),Z2487,Z3923⟩,⟨Z932,(R u100 Z1798 100),Z2798,(R Z4040 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4064 u27 27) u63 63),(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1013 u28 28) u148 148),(R u100 Z1868 100),Z2875⟩,⟨⟨(R u79 Z334 79),Z4154,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1193,(R u121 Z2093 121),(R Z3263 u123 123)⟩,⟨(R u79 Z557 79),Z1426,Z2367,Z3661⟩,⟨(R u79 (R u78 Z807 78) 79),(R u79 Z1598 79),Z2639,(R Z3986 u27 27)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4084 u43 43),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1041,(R u37 Z1906 37),(R u121 Z2931 121)⟩,⟨(R u65 Z440 65),Z1221,Z2164,Z3317⟩,⟨Z615,(R u85 Z1488 85),Z2414,Z3816⟩,⟨Z830,Z1655,(R u100 Z2683 100),Z4006⟩⟩,⟨⟨⟨Z141,Z4116,Z141,Z141⟩,(R u21 Z1080 21),(R u37 Z1961 37),(R u121 Z2982 121)⟩,⟨(R u78 Z486 78),(R u121 Z1280 121),Z2253,Z3425⟩,⟨(R u78 Z707 78),Z1530,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3907⟩,⟨Z920,(R u100 Z1750 100),Z2771,Z4025⟩⟩,⟨⟨⟨(R u100 Z183 100),(R Z4134 u51 51),(R u100 Z183 100),(R u100 Z183 100)⟩,(R u21 Z1144 21),(R u100 Z2042 100),Z3205⟩,⟨Z512,Z1340,Z2329,Z3550⟩,⟨(R u79 Z764 79),(R (R (R Z1578 u15 15) u27 27) u63 63),Z2560,Z3927⟩,⟨(R (R Z962 u27 27) u51 51),Z1808,Z2804,Z4044⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4069 u43 43),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1017,(R u37 Z1875 37),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z369,(R Z4160 u63 63),Z369,Z369⟩,Z1200,(R u121 Z2106 121),Z3298⟩,⟨Z576,Z1434,(R u78 Z2371 78),Z3670⟩,⟨(R u79 Z811 79),(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2645 u123 123),Z3991⟩⟩,⟨⟨⟨Z88,Z4088,Z88,Z88⟩,(R u21 Z1048 21),(R u37 Z1911 37),(R u121 Z2939 121)⟩,⟨(R u65 Z447 65),Z1225,Z2168,Z3322⟩,⟨(R u79 (R u78 Z647 78) 79),Z1500,(R u79 Z2418 79),Z3854⟩,⟨(R u85 (R u65 Z868 65) 85),Z1659,(R u100 Z2692 100),Z4010⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4120,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u85 Z1105 85),(R u101 Z1987 101),(R u121 Z3143 121)⟩,⟨(R u78 Z492 78),(R (R (R (R Z1310 u25 25) u28 28) u58 58) u154 154),(R u100 Z2260 100),Z3495⟩,⟨(R u78 Z718 78),Z1537,Z2473,(R Z3911 u51 51)⟩,⟨Z924,(R u100 Z1754 100),Z2790,Z4030⟩⟩,⟨⟨⟨(R u78 Z284 78),Z4139,(R u78 Z284 78),(R u78 Z284 78)⟩,(R u85 Z1159 85),Z2046,Z3209⟩,⟨Z542,Z1375,Z2340,Z3603⟩,⟨(R u79 Z773 79),Z1583,(R (R (R Z2566 u49 49) u58 58) u178 178),Z3932⟩,⟨Z971,(R u100 Z1846 100),Z2838,(R Z4050 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4056 u27 27),(R u1 Z10 1),(R u1 Z10 1)⟩,Z983,(R u100 Z1854 100),Z2850⟩,⟨⟨(R u78 Z290 78),Z4144,(R u78 Z290 78),(R u78 Z290 78)⟩,(R u85 Z1170 85),Z2052,Z3247⟩,⟨Z547,(R Z1391 u123 123),Z2356,Z3613⟩,⟨Z794,Z1588,Z2588,Z3938⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4074,(R Z61 u130 130),(R Z61 u130 130)⟩,Z1026,(R u101 Z1890 101),Z2903⟩,⟨Z403,Z1214,(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),Z3306⟩,⟨Z599,(R Z1445 u124 124),Z2376,Z3746⟩,⟨(R u78 Z816 78),Z1643,(R u60 Z2662 60),(R Z3998 u43 43)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4096,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1064 85),(R u101 Z1936 101),(R u121 Z2944 121)⟩,⟨Z463,Z1233,(R Z2217 u123 123),Z3328⟩,⟨(R u78 Z698 78),Z1513,(R u79 Z2426 79),Z3899⟩,⟨Z896,(R u101 (R u65 Z1704 65) 101),(R u101 (R u85 Z2742 85) 101),Z4017⟩⟩,⟨⟨⟨(R u100 Z176 100),(R (R Z4126 u43 43) u51 51),(R u100 Z176 100),(R u100 Z176 100)⟩,(R u85 Z1111 85),(R u101 Z2000 101),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z499,Z1328,(R u101 Z2304 101),Z3506⟩,⟨(R u78 Z723 78),(R u78 Z1542 78),Z2484,Z3920⟩,⟨Z929,Z1763,Z2795,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4060 u27 27),(R u65 Z22 65),(R u65 Z22 65)⟩,Z995,(R u100 Z1865 100),Z2856⟩,⟨⟨(R u79 Z331 79),(R Z4150 u51 51),(R u79 Z331 79),(R u79 Z331 79)⟩,Z1187,(R u100 Z2056 100),(R Z3259 u123 123)⟩,⟨Z554,Z1422,(R u78 Z2362 78),Z3637⟩,⟨(R u79 (R u78 Z804 78) 79),(R u79 Z1595 79),Z2592,Z3983⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4081,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1038,(R u101 Z1895 101),Z2909⟩,⟨(R u1 Z408 1),Z1218,Z2144,(R Z3313 u124 124)⟩,⟨Z612,(R u85 Z1475 85),Z2411,Z3756⟩,⟨Z820,Z1651,Z2677,Z4002⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4102 u63 63),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1076,(R u101 Z1941 101),(R u121 Z2979 121)⟩,⟨Z475,(R u121 Z1271 121),(R Z2222 u123 123),Z3359⟩,⟨(R u78 Z703 78),(R Z1525 u14 14),Z2450,Z3903⟩,⟨Z903,(R Z1734 u36 36),Z2765,Z4021⟩⟩,⟨⟨⟨(R u100 Z180 100),(R Z4131 u43 43),(R u100 Z180 100),(R u100 Z180 100)⟩,(R u21 Z1131 21),Z2025,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z503 78),Z1337,(R u101 Z2317 101),Z3522⟩,⟨(R u79 Z757 79),(R u78 Z1546 78),(R u121 Z2516 121),(R Z3924 u27 27)⟩,⟨Z933,(R u100 Z1799 100),Z2799,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4065,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1014 u28 28) u148 148),(R u100 Z1869 100),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R u79 Z335 79),Z4155,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1195,(R u121 Z2096 121),Z3292⟩,⟨Z558,Z1428,(R u78 Z2368 78),Z3663⟩,⟨(R u79 Z808 79),(R u79 Z1599 79),(R Z2641 u123 123),Z3987⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4085,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1044 21),(R u37 Z1907 37),(R u121 Z2932 121)⟩,⟨(R u65 Z441 65),Z1222,Z2165,Z3318⟩,⟨Z616,(R u85 Z1490 85),(R u79 Z2415 79),Z3817⟩,⟨(R u21 (R u1 Z836 1) 21),Z1656,(R u100 Z2685 100),Z4007⟩⟩,⟨⟨⟨Z149,(R Z4117 u51 51),Z149,Z149⟩,(R u21 Z1085 21),(R u37 Z1972 37),(R u121 Z3132 121)⟩,⟨Z488,Z1282,(R u100 Z2254 100),Z3427⟩,⟨(R u78 Z712 78),(R u78 Z1532 78),(R (R (R Z2461 u44 44) u64 64) u176 176),(R Z3908 u43 43)⟩,⟨Z921,(R u100 Z1751 100),Z2776,Z4026⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4135,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u85 Z1156 85),(R u100 Z2043 100),Z3206⟩,⟨(R (R (R Z538 u15 15) u27 27) u43 43),Z1369,Z2330,Z3598⟩,⟨(R u79 Z766 79),(R (R (R Z1579 u15 15) u27 27) u63 63),(R (R (R Z2562 u49 49) u58 58) u178 178),Z3929⟩,⟨Z967,Z1809,Z2806,Z4046⟩⟩⟩,⟨⟨⟨⟨Z35,Z4070,Z35,Z35⟩,Z1018,(R u37 Z1879 37),Z2887⟩,⟨⟨Z382,(R Z4161 u63 63),Z382,Z382⟩,Z1201,(R u121 Z2109 121),Z3299⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1437,Z2372,Z3690⟩,⟨(R u79 Z812 79),(R (R (R Z1629 u28 28) u64 64) u160 160),(R Z2646 u123 123),Z3992⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4089 u51 51),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1050 21),(R u37 Z1913 37),(R u121 Z2940 121)⟩,⟨(R u65 Z450 65),Z1226,Z2169,Z3323⟩,⟨(R u79 (R u78 Z648 78) 79),Z1501,Z2420,Z3866⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 (R u1 Z1666 1) 37),(R Z2695 u124 124),Z4013⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4122,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u85 Z1106 85),(R u101 Z1995 101),(R u121 Z3144 121)⟩,⟨Z495,(R (R (R (R Z1311 u25 25) u28 28) u58 58) u154 154),Z2262,Z3496⟩,⟨(R u78 Z719 78),(R u78 Z1538 78),Z2478,Z3912⟩,⟨Z925,Z1755,Z2791,Z4032⟩⟩,⟨⟨⟨Z285,(R Z4140 u63 63),Z285,Z285⟩,(R u85 Z1166 85),(R u100 Z2048 100),Z3210⟩,⟨(R u79 Z543 79),Z1381,Z2341,Z3604⟩,⟨(R u79 Z774 79),Z1584,(R (R Z2567 u58 58) u178 178),(R Z3933 u51 51)⟩,⟨Z972,(R u100 Z1848 100),Z2839,(R Z4051 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4057 u27 27),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z984,(R u100 Z1855 100),Z2852⟩,⟨⟨(R u78 Z291 78),Z4146,(R u78 Z291 78),(R u78 Z291 78)⟩,(R u85 Z1171 85),Z2053,Z3252⟩,⟨Z548,(R Z1392 u123 123),Z2358,Z3632⟩,⟨Z795,(R u79 Z1589 79),Z2589,(R Z3939 u63 63)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4075,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1027,(R u101 Z1891 101),Z2906⟩,⟨Z404,Z1215,(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),Z3310⟩,⟨Z602,(R Z1446 u124 124),Z2382,Z3747⟩,⟨(R u78 Z817 78),Z1645,(R u60 Z2665 60),Z3999⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4099,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1066 85),(R u101 Z1937 101),(R (R u121 Z2945 121) u123 123)⟩,⟨Z469,Z1234,(R Z2219 u123 123),Z3351⟩,⟨(R u78 Z699 78),Z1515,(R u79 Z2427 79),Z3900⟩,⟨Z897,Z1712,(R u101 (R u85 Z2746 85) 101),(R Z4018 u27 27)⟩⟩,⟨⟨⟨(R u100 Z177 100),(R Z4127 u43 43),(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 Z1112 85),Z2009,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z500,Z1329,(R u101 Z2310 101),Z3517⟩,⟨(R u79 Z754 79),(R u78 Z1543 78),Z2485,Z3921⟩,⟨Z930,(R u100 Z1796 100),Z2796,Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4061 u27 27),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1001,(R u100 Z1866 100),Z2858⟩,⟨⟨Z332,(R Z4152 u51 51),Z332,Z332⟩,Z1189,Z2057,(R Z3260 u123 123)⟩,⟨(R u79 Z555 79),Z1423,(R u78 Z2365 78),Z3639⟩,⟨(R u79 (R u78 Z805 78) 79),(R u79 Z1596 79),Z2593,Z3984⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4082,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1039,(R u101 Z1898 101),Z2910⟩,⟨(R u65 Z434 65),Z1219,Z2147,(R Z3315 u124 124)⟩,⟨Z613,(R u85 Z1482 85),(R u79 Z2412 79),Z3810⟩,⟨Z822,Z1653,(R u100 Z2679 100),(R Z4003 u51 51)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4114 u43 43),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1077 21),Z1957,(R u121 Z2980 121)⟩,⟨Z479,(R u121 Z1274 121),Z2250,Z3412⟩,⟨(R u78 Z704 78),Z1527,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3904⟩,⟨Z906,(R Z1735 u36 36),Z2766,Z4023⟩⟩,⟨⟨⟨Z181,(R (R Z4132 u43 43) u63 63),Z181,Z181⟩,(R u21 Z1140 21),Z2031,Z3188⟩,⟨(R u78 Z504 78),Z1338,(R u101 Z2320 101),Z3524⟩,⟨(R u79 Z760 79),Z1553,Z2541,Z3925⟩,⟨Z934,(R u100 Z1800 100),Z2802,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4066,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1015 u28 28) u148 148),(R u100 Z1870 100),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R u79 Z346 79),Z4158,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1197,(R u121 Z2100 121),Z3293⟩,⟨Z565,Z1431,Z2369,Z3665⟩,⟨(R u79 Z809 79),Z1606,(R Z2642 u123 123),Z3988⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4086,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1045 21),(R u37 Z1908 37),(R u121 Z2933 121)⟩,⟨(R u65 Z443 65),Z1223,Z2166,Z3319⟩,⟨Z617,(R u85 Z1493 85),Z2416,Z3823⟩,⟨(R u21 (R u1 Z842 1) 21),Z1657,Z2686,Z4008⟩⟩,⟨⟨⟨Z155,Z4118,Z155,Z155⟩,(R u85 Z1103 85),(R u101 Z1985 101),(R u121 Z3137 121)⟩,⟨Z489,Z1288,Z2256,Z3428⟩,⟨(R u78 Z713 78),Z1533,Z2465,Z3909⟩,⟨Z922,(R u100 Z1752 100),Z2777,(R Z4027 u51 51)⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4136,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u85 Z1157 85),(R u100 Z2044 100),Z3207⟩,⟨(R u79 Z539 79),Z1372,Z2332,Z3599⟩,⟨(R u79 Z771 79),Z1580,(R (R (R Z2563 u49 49) u58 58) u178 178),(R Z3930 u43 43)⟩,⟨Z969,Z1811,(R (R Z2832 u51 51) u63 63),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4071,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1019,(R u37 Z1880 37),Z2889⟩,⟨⟨Z400,Z4163,Z400,Z400⟩,Z1202,Z2112,Z3300⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R Z1442 u124 124),(R u78 Z2373 78),Z3691⟩,⟨(R u79 Z813 79),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2647,Z3995⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4092,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1932 101),(R u121 Z2941 121)⟩,⟨Z455,Z1228,Z2201,Z3325⟩,⟨(R u78 Z651 78),Z1504,(R u79 Z2421 79),Z3868⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 (R u65 Z1692 65) 101),(R u37 (R u21 Z2710 21) 37),Z4014⟩⟩,⟨⟨⟨Z172,(R Z4123 u63 63),Z172,Z172⟩,(R u85 Z1107 85),(R u101 Z1996 101),(R u121 Z3150 121)⟩,⟨(R u78 Z496 78),(R (R (R (R Z1312 u25 25) u28 28) u58 58) u154 154),(R u100 Z2264 100),Z3500⟩,⟨(R u78 Z720 78),Z1539,Z2480,Z3914⟩,⟨Z926,Z1756,Z2792,(R Z4033 u63 63)⟩⟩,⟨⟨⟨Z286,(R Z4141 u51 51),Z286,Z286⟩,(R u85 Z1167 85),(R u100 Z2049 100),Z3239⟩,⟨(R u79 Z544 79),Z1384,Z2343,Z3606⟩,⟨(R u79 Z775 79),(R u79 Z1585 79),Z2574,Z3934⟩,⟨Z979,(R u100 Z1849 100),Z2840,(R Z4052 u27 27)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

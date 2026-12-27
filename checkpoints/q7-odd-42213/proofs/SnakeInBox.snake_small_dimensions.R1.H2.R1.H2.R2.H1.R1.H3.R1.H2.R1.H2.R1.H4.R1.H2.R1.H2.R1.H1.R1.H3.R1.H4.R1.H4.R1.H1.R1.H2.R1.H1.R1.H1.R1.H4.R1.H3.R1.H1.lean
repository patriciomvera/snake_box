import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309887) (lf 57349) (lf 57349)) (lf 15906218125) (lf 181425459019852) (lf 7584161833)) (node (node (lf 113811198713999) (lf 1490998) (lf 113811198713999) (lf 113811198713999)) (lf 11289668611578937106450) (lf 132506252353681) (lf 1974385)) (node (node (lf 6241624097) (lf 139653010145376) (lf 6241624097) (lf 6241624097)) (lf 16845889723) (lf 14967070931) (lf 7986798647)) (node (lf 96218610196615) (lf 35738221944865) (lf 53332622934096) (lf 141304358904001))) (node (node (node (lf 4630814725) (lf 3244363) (lf 4630814725) (lf 4630814725)) (lf 12819226791) (lf 15906513101) (lf 62129722662957)) (node (node (lf 3422724115) (lf 125355600674856) (lf 3422724115) (lf 3422724115)) (lf 103915996881045) (lf 50583239802948) (lf 132507057660081)) (node (lf 999903581216882830) (lf 8389140541) (lf 6510321741) (lf 17114833147)) (node (lf 26940786663433) (lf 1613893) (lf 6913040483) (lf 3293443))) (node (node (node (lf 2617434119) (lf 3228003) (lf 2617434119) (lf 2617434119)) (lf 35737416605713) (lf 14027448519) (lf 139104127590605)) (node (node (lf 5704425477) (lf 116560447045686) (lf 5704425477) (lf 5704425477)) (lf 531458844581478422) (lf 52232641470535) (lf 549504032302579762)) (node (lf 55528088969221) (lf 1564735) (lf 1826911) (lf 139105067180253)) (node (lf 101716705222793) (lf 56630687948871) (lf 9003074085041039229124) (lf 3293467))) (node (node (node (lf 9731907719) (lf 3195259) (lf 9731907719) (lf 9731907719)) (lf 97318390276241) (lf 12396644407632502292496) (lf 13503584177088541343790)) (node (node (lf 14429642887) (lf 123159530176596) (lf 14429642887) (lf 14429642887)) (lf 105565532897460) (lf 14564384981) (lf 9224480056518695862450)) (node (lf 810742502202318980) (lf 12953575607) (lf 15101321431) (lf 572024230805094462)) (node (lf 3288703013) (lf 13356277897) (lf 9076870068535266394310) (lf 3244331)))) (node (node (node (node (lf 1106053) (lf 3195205) (lf 1106053) (lf 1106053)) (lf 4228259887) (lf 1679437) (lf 128108608659625)) (node (node (lf 26940249612297) (lf 1835104) (lf 26940249612297) (lf 26940249612297)) (lf 12550856883) (lf 5704933395) (lf 62129722499121)) (node (node (lf 414348759649124364) (lf 139653278580836) (lf 414348759649124364) (lf 414348759649124364)) (lf 1548349) (lf 9224371956933029675162) (lf 17114783927)) (node (lf 127004935774343) (lf 292768064666468384) (lf 53332622835744) (lf 141304224555201))) (node (node (node (lf 13221568645) (lf 3178833) (lf 13221568645) (lf 13221568645)) (lf 16040452239) (lf 15906611405) (lf 68726792429645)) (node (node (lf 10403094675) (lf 139649252048936) (lf 10403094675) (lf 10403094675)) (lf 9002839869819446395028) (lf 121510599237843) (lf 9445818464107209818288)) (node (lf 6510092321) (lf 8389107757) (lf 8389369941) (lf 17114816699)) (node (lf 468400752277372964) (lf 1459221259950268420) (lf 1876069) (lf 3178761))) (node (node (node (lf 11208302727) (lf 3178861) (lf 11208302727) (lf 11208302727)) (lf 62125695639569) (lf 14966972615) (lf 1080994217999302828)) (node (node (lf 117110136283269) (lf 126456051843126) (lf 117110136283269) (lf 117110136283269)) (lf 100617327796375) (lf 423386199232135190) (lf 2007251)) (node (lf 10773132750418941878276) (lf 69823350956087) (lf 69825498701911) (lf 9445872513900345131228)) (node (lf 8560118005452542083208) (lf 14430101703) (lf 9003074083391570215076) (lf 3227941))) (node (node (node (lf 11342520453) (lf 1179664) (lf 11342520453) (lf 11342520453)) (lf 132503030833297) (lf 14027448465) (lf 132507192058031)) (node (node (lf 1270064576834265106) (lf 138552693194836) (lf 1270064576834265106) (lf 1270064576834265106)) (lf 1531963) (lf 1794139) (lf 16443547861)) (node (lf 30239724216359) (lf 17114341567) (lf 140202699612375) (lf 140204578824383)) (node (lf 3020201997) (lf 14564253833) (lf 9076870068535266164902) (lf 3178801)))) (node (node (node (node (lf 1089541) (lf 3162439) (lf 1089541) (lf 1089541)) (lf 7449468967) (lf 5436448781) (lf 16175145189)) (node (node (lf 2951695242168969052172) (lf 2064508) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 33538661720085) (lf 14698586323) (lf 508966138500743216)) (node (node (lf 10805764239) (lf 138554572243056) (lf 10805764239) (lf 10805764239)) (lf 4094124085) (lf 6510321755) (lf 2056315)) (node (lf 819750800968704134) (lf 106115691389105) (lf 141302345441441) (lf 1157564758318907584))) (node (node (node (lf 11074183301) (lf 3211615) (lf 11074183301) (lf 11074183301)) (lf 26941189333009) (lf 1695823) (lf 13429788193594314162220)) (node (node (lf 14161207443) (lf 117659824472116) (lf 14161207443) (lf 14161207443)) (lf 34638307680295) (lf 134704470204565) (lf 974931)) (node (lf 15100813457) (lf 106115557138605) (lf 139103053766869) (lf 68727732019293)) (node (lf 97318121824421) (lf 14295801989) (lf 57731139018789) (lf 3244303))) (node (node (node (lf 13355901063) (lf 3211631) (lf 13355901063) (lf 13355901063)) (lf 91882494649641645491191824) (lf 16040714383) (lf 69826572574823)) (node (node (lf 47832446984211) (lf 116561118134336) (lf 47832446984211) (lf 47832446984211)) (lf 9076653869361651925142) (lf 4353854987594686316566) (lf 2023635)) (node (lf 95119098552453) (lf 11732417495893935570990) (lf 12913153249393756520526) (lf 9335178535360133824700)) (node (lf 483373) (lf 14430036103) (lf 61029808365639) (lf 3162407))) (node (node (node (lf 95117487743109) (lf 105562780467216) (lf 95117487743109) (lf 95117487743109)) (lf 7084346957107568115856) (lf 15101206733) (lf 140203773452495)) (node (node (lf 119859250946194) (lf 126458199326806) (lf 119859250946194) (lf 119859250946194)) (lf 4228341811) (lf 6376087635) (lf 1040503)) (node (lf 56628540153895) (lf 12819292335) (lf 14967038159) (lf 9445881521099733975230)) (node (lf 11879686309) (lf 972891882010476680) (lf 7047274597) (lf 3227955)))) (node (node (node (node (lf 2483134469) (lf 3293511) (lf 2483134469) (lf 2483134469)) (lf 11879702695) (lf 7315628109) (lf 1080992019110461608)) (node (node (lf 7674638256168252850312) (lf 105564391079976) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 32988905898004) (lf 14698569875) (lf 141303419363561)) (node (lf 855771900466610318) (lf 4362575925) (lf 53332555767885) (lf 8523833435)) (node (lf 1384489) (lf 9445602264933595545760) (lf 9445746397716005126304) (lf 3195139))) (node (node (node (lf 1105927) (lf 3318163) (lf 1105927) (lf 1105927)) (lf 62125695688721) (lf 6375989319) (lf 132507057823917)) (node (node (lf 3556941843) (lf 131953475846196) (lf 3556941843) (lf 3556941843)) (lf 279253416822489110) (lf 9002984002601856041108) (lf 1007667)) (node (lf 29140078370853) (lf 864795044787683500) (lf 139103053717709) (lf 68727664771132)) (node (lf 101716705222823) (lf 125907840311429) (lf 468429893160960036) (lf 3293463))) (node (node (node (lf 22541129293831) (lf 3342703) (lf 22541129293831) (lf 22541129293831)) (lf 106114751783057) (lf 53331750412305) (lf 69826572574767)) (node (node (lf 12282159251) (lf 126456722931776) (lf 12282159251) (lf 12282159251)) (lf 106115288719541) (lf 9076770979996205891734) (lf 2056371)) (node (lf 125905424130181) (lf 106115691405495) (lf 140202833862875) (lf 69827243663423)) (node (lf 1532077) (lf 127008023044231) (lf 4353927054535982596134) (lf 3309863))) (node (node (node (lf 1216014783430647814) (lf 126453501706256) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 3959857203) (lf 123709085556881) (lf 1144046262788341966)) (node (node (lf 4093861909) (lf 125359358771296) (lf 4093861909) (lf 4093861909)) (lf 4501284810151336230938) (lf 4501428942933745877018) (lf 8523800679)) (node (lf 10846928735012546469894) (lf 1581121) (lf 1843297) (lf 141304359002353)) (node (lf 12684992677) (lf 1044953874766004360) (lf 7047274537) (lf 3162431))))) (node (node (node (node (node (lf 155653) (lf 3326271) (lf 155653) (lf 155653)) (lf 8707709976289488437388) (lf 1695949) (lf 13282160193960349040680)) (node (node (lf 11745222791) (lf 1572928) (lf 11745222791) (lf 11745222791)) (lf 12282405043) (lf 1728595) (lf 62129856946257)) (node (node (lf 4093812749) (lf 126459138850916) (lf 4093812749) (lf 4093812749)) (lf 12550824091) (lf 16846151899) (lf 7986667575)) (node (lf 127005338443943) (lf 292768064666468384) (lf 436900847076114464) (lf 141304358772929))) (node (node (node (lf 9463472261) (lf 3260747) (lf 9463472261) (lf 9463472261)) (lf 11745419407) (lf 14832738501) (lf 68727060930637)) (node (node (lf 3422740499) (lf 126455112319016) (lf 3422740499) (lf 3422740499)) (lf 6936804533563976614036) (lf 50583239802900) (lf 9445818464107210014928)) (node (lf 1318945) (lf 4094074925) (lf 8389402717) (lf 16980599003)) (node (lf 57727649128487) (lf 55531042086981) (lf 194620404039779) (lf 3318163))) (node (node (node (lf 4764917767) (lf 3309923) (lf 4764917767) (lf 4764917767)) (lf 62126769446957) (lf 14966989007) (lf 139104127590573)) (node (node (lf 5704687637) (lf 117659958689846) (lf 5704687637) (lf 5704687637)) (lf 105015777091751) (lf 47834326425623) (lf 2023669)) (node (lf 29140078338053) (lf 35738356244535) (lf 53332690034775) (lf 141304224653533)) (node (lf 6789194545579406164104) (lf 56630687883271) (lf 9003074085041039229092) (lf 3211553))) (node (node (node (lf 11342520455) (lf 3219847) (lf 11342520455) (lf 11342520455)) (lf 132503030833321) (lf 12396716465226540220432) (lf 13503584176538181550126)) (node (node (lf 14429905047) (lf 125358553464916) (lf 14429905047) (lf 14429905047)) (lf 101717040857256) (lf 15101272279) (lf 16980549861)) (node (lf 1026915284316102788) (lf 140200686117047) (lf 140202833862863) (lf 572024230804963390)) (node (lf 4094042157) (lf 14564335815) (lf 9076870068535266394278) (lf 3260715)))) (node (node (node (node (lf 1204357) (lf 3227973) (lf 1204357) (lf 1204357)) (lf 7449485359) (lf 5436448837) (lf 16175145191)) (node (node (lf 1771031555610981269512) (lf 1867876) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 12282388627) (lf 6107619411) (lf 508967238281003088)) (node (node (lf 414364153214615564) (lf 131956831289446) (lf 414364153214615564) (lf 414364153214615564)) (lf 35738222026805) (lf 1810525) (lf 16577781975)) (node (lf 127005875364007) (lf 35738289045536) (lf 53332488618016) (lf 141303419248833))) (node (node (node (lf 10000375941) (lf 3244369) (lf 10000375941) (lf 10000375941)) (lf 8781505959783715618958) (lf 14832738445) (lf 68726792429613)) (node (node (lf 12013707411) (lf 100067638165556) (lf 12013707411) (lf 12013707411)) (lf 9002857884217955877012) (lf 119311307530389) (lf 9445818464106941382832)) (node (lf 53330676293649) (lf 106115557187765) (lf 8389369933) (lf 16846119099)) (node (lf 468396903785332744) (lf 14295867589) (lf 59930162520133) (lf 3211529))) (node (node (node (lf 13355786375) (lf 3244397) (lf 13355786375) (lf 13355786375)) (lf 62126769446929) (lf 16040714439) (lf 1135039063399170220)) (node (node (lf 98966046916740) (lf 131953610063926) (lf 98966046916740) (lf 98966046916740)) (lf 105015642742935) (lf 531476438915366934) (lf 2007219)) (node (lf 10773348923201055662084) (lf 69823350956079) (lf 69825498701903) (lf 9445872513900345131196)) (node (lf 8560118009301034123400) (lf 15503843527) (lf 9003074085041038983332) (lf 3260709))) (node (node (node (lf 11342585993) (lf 92368640737296) (lf 11342585993) (lf 11342585993)) (lf 106114751733905) (lf 132506252353743) (lf 140203907735759)) (node (node (lf 12550627475) (lf 139652204838996) (lf 12550627475) (lf 12550627475)) (lf 4228358203) (lf 6376104027) (lf 16443547829)) (node (lf 25841275035655) (lf 12819325111) (lf 14967070935) (lf 140203773386943)) (node (lf 7315234853) (lf 14027366537) (lf 9076870067985174806694) (lf 3211569)))) (node (node (node (node (lf 1409359877) (lf 3211591) (lf 1409359877) (lf 1409359877)) (lf 4228243471) (lf 6241755205) (lf 132506789388457)) (node (node (lf 6493974569610265067656) (lf 2080894) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 32988906012708) (lf 14295916691) (lf 132507192107241)) (node (node (lf 12819112087) (lf 139654083887216) (lf 12819112087) (lf 12819112087)) (lf 68723570860085) (lf 68725718605909) (lf 8523849851)) (node (lf 1035923583082487942) (lf 141300197695665) (lf 9445746397716005191888) (lf 1157563658807279808))) (node (node (node (lf 13221666949) (lf 3244383) (lf 13221666949) (lf 13221666949)) (lf 62125695688745) (lf 5436465223) (lf 13429788191944442740780)) (node (node (lf 14161240211) (lf 123157382692916) (lf 14161240211) (lf 14161240211)) (lf 34638307680279) (lf 9003002018649834406084) (lf 974899)) (node (lf 15101075617) (lf 139101174472885) (lf 123709890928845) (lf 68726792364093)) (node (lf 101716168335525) (lf 15369543813) (lf 59930162274341) (lf 3211543))) (node (node (node (lf 13356032135) (lf 3244399) (lf 13356032135) (lf 13356032135)) (lf 106114751783081) (lf 8781650092566125265038) (lf 62129856897103)) (node (node (lf 47832446984199) (lf 117660629778496) (lf 47832446984199) (lf 47832446984199)) (lf 9076626847213796245654) (lf 9076798002144061571270) (lf 2023603)) (node (lf 125905692598437) (lf 96114251527134608856891438) (lf 12913288357932669026382) (lf 9445872510601273245884)) (node (lf 483375) (lf 15503777927) (lf 56631493189671) (lf 3211559))) (node (node (node (lf 94567664820356) (lf 116557896908816) (lf 94567664820356) (lf 94567664820356)) (lf 8855301943827497320616) (lf 16174948557) (lf 140203773452463)) (node (node (lf 2214813717) (lf 131955757547606) (lf 2214813717) (lf 2214813717)) (lf 4228341787) (lf 8255168603) (lf 974951)) (node (lf 56627600613383) (lf 140200551833775) (lf 17114587351) (lf 9445881521099197104318)) (node (lf 12685025453) (lf 1044949476048404616) (lf 57731273498665) (lf 3277107)))) (node (node (node (node (lf 4630618117) (lf 3342663) (lf 4630618117) (lf 4630618117)) (lf 12819243183) (lf 3984911095072614285324) (lf 1941613)) (node (node (lf 7674638256168252833928) (lf 116559507521576) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 99517816152213) (lf 981902380739747986) (lf 141303419363537)) (node (lf 999903581619568790) (lf 68723839311925) (lf 68725987057749) (lf 8523833403)) (node (lf 26940786663461) (lf 9445602264933595480224) (lf 9445746397715736690848) (lf 3227907))) (node (node (node (lf 1543577607) (lf 3342687) (lf 1543577607) (lf 1543577607)) (lf 35737416605737) (lf 7449731143) (lf 139104396091597)) (node (node (lf 5704425491) (lf 138550545711156) (lf 5704425491) (lf 5704425491)) (lf 531458844581576742) (lf 9003002017000365523092) (lf 811091)) (node (lf 55528357437477) (lf 1135012671898730676) (lf 1008927827197329612) (lf 563017030879117372)) (node (lf 101716168335497) (lf 125908377182341) (lf 486444291670442020) (lf 3326231))) (node (node (node (lf 1188959098322862084) (lf 3252619) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 132504104607919) (lf 62128917192781) (lf 69826438291535)) (node (node (lf 14429642899) (lf 131954281152576) (lf 14429642899) (lf 14429642899)) (lf 101717107974313) (lf 9076798002144061472918) (lf 1859795)) (node (lf 99517413499013) (lf 12953575611) (lf 15101321435) (lf 69827243532351)) (node (lf 1532079) (lf 1035945575865442438) (lf 4353900032388126785574) (lf 3326247))) (node (node (node (lf 9731956871) (lf 139647641436176) (lf 9731956871) (lf 9731956871)) (lf 3557187603) (lf 16175079633) (lf 1080995317645164718)) (node (node (lf 6241624091) (lf 126458870415456) (lf 6241624091) (lf 6241624091)) (lf 12819341499) (lf 14967087323) (lf 8523800663)) (node (lf 10847144907794660253702) (lf 35738356260913) (lf 53332690051153) (lf 141304359002337)) (node (lf 15906218149) (lf 647245) (lf 7584161893) (lf 3211583))))) (node (node (node (node (node (lf 155655) (lf 3350935) (lf 155655) (lf 155655)) (lf 1433647) (lf 1794255) (lf 132506789404901)) (node (node (lf 13892706439) (lf 1736788) (lf 13892706439) (lf 13892706439)) (lf 12550840499) (lf 5839167571) (lf 62129856946225)) (node (node (lf 6241624085) (lf 131956697071716) (lf 6241624085) (lf 6241624085)) (lf 16845856923) (lf 14967070875) (lf 17114783975)) (node (lf 100616656707719) (lf 35738289143856) (lf 53332622934048) (lf 141304224686305))) (node (node (node (lf 10000343173) (lf 3293515) (lf 10000343173) (lf 10000343173)) (lf 16040452263) (lf 15906480325) (lf 68727060930605)) (node (node (lf 3025491222364862709779) (lf 131952670539816) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 9002857885867424759972) (lf 46734747664404) (lf 9445818464107210014896)) (node (lf 4362346513) (lf 68723570810925) (lf 68725718556749) (lf 16980598971)) (node (lf 57727112224777) (lf 55531042021381) (lf 15504023779) (lf 3326211))) (node (node (node (lf 4765048839) (lf 3342691) (lf 4765048839) (lf 4765048839)) (lf 35737416572945) (lf 16040730831) (lf 139104127393965)) (node (node (lf 46732801122309) (lf 123157516910646) (lf 46732801122309) (lf 46732801122309)) (lf 105015777091735) (lf 52232641372183) (lf 2056437)) (node (lf 55528894341157) (lf 69823350956091) (lf 69825498701915) (lf 141304224522429)) (node (lf 8560118009301034123428) (lf 1468220762757849094) (lf 8707908163813707907236) (lf 3178789))) (node (node (node (lf 92918464454789) (lf 3309947) (lf 92918464454789) (lf 92918464454789)) (lf 106114751766673) (lf 15101206735) (lf 140203907735783)) (node (node (lf 118209782145159) (lf 126458065109076) (lf 118209782145159) (lf 118209782145159)) (lf 105565532897448) (lf 15101272277) (lf 16980549845)) (node (lf 1026919682631049348) (lf 12953575599) (lf 15101321423) (lf 572024230268092478)) (node (lf 7315267629) (lf 15638077639) (lf 8781695141208057757862) (lf 3309867)))) (node (node (node (node (lf 1204359) (lf 3293509) (lf 1204359) (lf 1204359)) (lf 4228243495) (lf 6241787981) (lf 132506789404841)) (node (node (lf 2951623176328392572936) (lf 1884262) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 12550824083) (lf 5839151123) (lf 508967238281003056)) (node (node (lf 10805797015) (lf 138553901154406) (lf 10805797015) (lf 10805797015)) (lf 4362575931) (lf 53332555817045) (lf 16577781943)) (node (lf 127005338427527) (lf 35738154827808) (lf 123710025212065) (lf 1157564759124345024))) (node (node (node (lf 11074117765) (lf 3293521) (lf 11074117765) (lf 11074117765)) (lf 1450033) (lf 15906480269) (lf 68726792233005)) (node (node (lf 14161191059) (lf 105565196386356) (lf 14161191059) (lf 14161191059)) (lf 9002857885867424645268) (lf 121510599237781) (lf 9445818463007429755056)) (node (lf 1297089473536073744) (lf 139101174472891) (lf 123709890978005) (lf 1144052860663316666)) (node (lf 468400752277372936) (lf 15369609413) (lf 55531981545509) (lf 3326217))) (node (node (node (lf 11208351879) (lf 3309933) (lf 11208351879) (lf 11208351879)) (lf 91880723694654925561987088) (lf 13893165199) (lf 1135037413527748780)) (node (node (lf 116558232961156) (lf 138550679928886) (lf 116558232961156) (lf 116558232961156)) (lf 7010591510958326464662) (lf 531472590289027094) (lf 2056439)) (node (lf 10773348927599370608644) (lf 69823216705591) (lf 69825364451415) (lf 9445872513900345000124)) (node (lf 8560118009301034107016) (lf 13893165191) (lf 1892455) (lf 3309861))) (node (node (node (lf 756683911430455428) (lf 98965710602256) (lf 756683911430455428) (lf 756683911430455428)) (lf 132504104607913) (lf 123709085573265) (lf 140203907735727)) (node (node (lf 14698111123) (lf 123159664394326) (lf 14698111123) (lf 14698111123)) (lf 4094124083) (lf 6241869907) (lf 16443416757)) (node (lf 56628003282983) (lf 140200551866551) (lf 17114587355) (lf 9445881521099734106334)) (node (lf 7315365933) (lf 14564237449) (lf 1908841) (lf 3309873)))) (node (node (node (node (lf 2483101701) (lf 3227975) (lf 2483101701) (lf 2483101701)) (lf 7449600047) (lf 7315497029) (lf 15638241449)) (node (node (lf 7674566190327676371080) (lf 98967321215016) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 32988906012692) (lf 14698602707) (lf 141303419363565)) (node (node (lf 14966595735) (lf 139654889193596) (lf 14966595735) (lf 14966595735)) (lf 8389107771) (lf 6241869909) (lf 8389615707)) (node (lf 1035927981128999046) (lf 7121298999747529801888) (lf 8302034753247350751392) (lf 3162371))) (node (node (node (lf 13221798021) (lf 3277151) (lf 13221798021) (lf 13221798021)) (lf 35737416622097) (lf 6376005711) (lf 139104396091621)) (node (node (lf 7748434236364146507923) (lf 125356405981236) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 30239992635415) (lf 8117540287063797563540) (lf 1007715)) (node (lf 123708011454609) (lf 139101174472877) (lf 139103322218709) (lf 68727664902236)) (node (lf 92919941079177) (lf 125908377247941) (lf 486445941139456068) (lf 3227927))) (node (node (node (lf 7305658333200028598407) (lf 3285391) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 97318524493969) (lf 1712209) (lf 62129856897071)) (node (node (lf 1252030384766599174) (lf 123158187999296) (lf 1252030384766599174) (lf 1252030384766599174)) (lf 9076653869361651826838) (lf 8191327264458147414166) (lf 2056419)) (node (lf 99517145063557) (lf 11732696719620923932718) (lf 12913288357382577635406) (lf 2089087)) (node (lf 163831125229612) (lf 127008023109831) (lf 61029808136231) (lf 3227943))) (node (node (node (lf 112159850864772) (lf 117657408552976) (lf 112159850864772) (lf 112159850864772)) (lf 1466419) (lf 14027432081) (lf 131407143362735)) (node (node (lf 4093911067) (lf 138552827412566) (lf 4093911067) (lf 4093911067)) (lf 8254906427) (lf 6376087579) (lf 974935)) (node (lf 56628540203047) (lf 17114325175) (lf 17114587343) (lf 9445881518900173848766)) (node (lf 11879686285) (lf 1044953874094915720) (lf 7584161895) (lf 3309875)))) (node (node (node (node (lf 2483200005) (lf 3162443) (lf 2483200005) (lf 2483200005)) (lf 11879702671) (lf 14027432133) (lf 68727060930661)) (node (node (lf 1204243) (lf 117659019165736) (lf 1204243) (lf 1204243)) (lf 103916265447589) (lf 1744981) (lf 141303419347177)) (node (lf 999903581619568782) (lf 4362575917) (lf 6510321749) (lf 8255135803)) (node (lf 22542605918217) (lf 9445602264933327044768) (lf 9445746396616225063072) (lf 3252619))) (node (node (node (lf 2617319431) (lf 3162467) (lf 2617319431) (lf 2617319431)) (lf 26941055115281) (lf 7449862223) (lf 139104396091565)) (node (node (lf 46732801122323) (lf 139650057355316) (lf 46732801122323) (lf 46732801122323)) (lf 531458844581576726) (lf 9003002018649834291348) (lf 811059)) (node (lf 29139809902597) (lf 1135012671898730668) (lf 1135030266232520908) (lf 68726725247036)) (node (lf 101716705222821) (lf 1026937276964839556) (lf 486445941139210276) (lf 3244315))) (node (node (node (lf 1188972292462395396) (lf 3162491) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 132503030849681) (lf 53331750395921) (lf 69826438291503)) (node (node (lf 118209782145171) (lf 138551351017536) (lf 118209782145171) (lf 118209782145171)) (lf 106115288719529) (lf 9076798001593970114710) (lf 1859763)) (node (lf 125906229502117) (lf 140200686117051) (lf 123710025162959) (lf 69826438225983)) (node (lf 12483674284) (lf 14027382981) (lf 4353927054535982366758) (lf 3162411))) (node (node (node (lf 11745239183) (lf 1376296) (lf 11745239183) (lf 11745239183)) (lf 3959873587) (lf 15101206673) (lf 1144046262788145326)) (node (node (lf 4093911061) (lf 131956428636256) (lf 4093911061) (lf 4093911061)) (lf 12685107355) (lf 16846135515) (lf 8523800631)) (node (lf 10847144912193109417990) (lf 35738356260897) (lf 53332690051105) (lf 141304359002305)) (node (lf 12684992653) (lf 745549) (lf 62129454227497) (lf 3244351))))) (node (node (node (node (node (lf 141838207991812) (lf 3178821) (lf 141838207991812) (lf 141838207991812)) (lf 3288719399) (lf 14631420108) (lf 15638257893)) (node (node (lf 927837190414786694) (lf 1753174) (lf 927837190414786694) (lf 927837190414786694)) (lf 12148170899) (lf 6107603027) (lf 62129856716849)) (node (node (lf 270233571573268492) (lf 138553766936676) (lf 270233571573268492) (lf 270233571573268492)) (lf 9224227824150620029082) (lf 14698569883) (lf 17114783959)) (node (lf 127005875314855) (lf 35738289143840) (lf 436900847076114464) (lf 141304224686273))) (node (node (node (lf 11074084997) (lf 3342667) (lf 11074084997) (lf 11074084997)) (lf 16040583343) (lf 13758931085) (lf 62129722466349)) (node (node (lf 10134659219) (lf 138549740404776) (lf 10134659219) (lf 10134659219)) (lf 9002857885867424759956) (lf 50583239688212) (lf 8892402629997261095088)) (node (lf 6509830161) (lf 8389107765) (lf 6241820749) (lf 17114816731)) (node (lf 216195324652584968) (lf 1459212463857246212) (lf 15436906723) (lf 3350935))) (node (node (node (lf 10134560903) (lf 3211625) (lf 10134560903) (lf 10134560903)) (lf 62126769446953) (lf 14027448463) (lf 1135039063399366828)) (node (node (lf 117110136283283) (lf 125356540198966) (lf 117110136283283) (lf 117110136283283)) (lf 101717107859607) (lf 531476438915366982) (lf 2007267)) (node (lf 55528894275589) (lf 35738356211759) (lf 53332690001999) (lf 139104127525053)) (node (lf 8560081976655523119240) (lf 1468229558850871302) (lf 9003056068993060733092) (lf 3195173))) (node (node (node (lf 9731907717) (lf 3342715) (lf 9731907717) (lf 9731907717)) (lf 132504104607917) (lf 16174948559) (lf 132507192058063)) (node (node (lf 1269787) (lf 131955623329876) (lf 1269787) (lf 1269787)) (lf 105565532881064) (lf 123159866687700) (lf 16980549813)) (node (lf 1368103) (lf 140200686117039) (lf 17114603743) (lf 572022031244836926)) (node (lf 4094009381) (lf 14027382921) (lf 9076843046387410583718) (lf 3326251)))) (node (node (node (node (lf 9798992004) (lf 3342661) (lf 9798992004) (lf 9798992004)) (lf 3154436111) (lf 7315529805) (lf 15638257833)) (node (node (lf 2951695233922430500872) (lf 1966192) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 1482805) (lf 14430150867) (lf 508967238012370992)) (node (node (lf 14966595739) (lf 139653412798566) (lf 14966595739) (lf 14966595739)) (lf 68723839311931) (lf 68725987057755) (lf 16577650871)) (node (lf 127005875298439) (lf 106115691421857) (lf 141302345441489) (lf 1157564759124213952))) (node (node (node (lf 13221601413) (lf 3342673) (lf 13221601413) (lf 13221601413)) (lf 35737416622121) (lf 8707854109071898083468) (lf 13429734148748914294828)) (node (node (lf 10403111059) (lf 116560312827956) (lf 10403111059) (lf 10403111059)) (lf 1499191) (lf 121510330671253) (lf 1007735)) (node (lf 12953329809) (lf 139100906021045) (lf 139103322218715) (lf 2072701)) (node (lf 468400752277356552) (lf 15369674949) (lf 59930430971973) (lf 3211535))) (node (node (node (lf 11208417415) (lf 3342701) (lf 11208417415) (lf 11208417415)) (lf 91882494582086001678942224) (lf 16040845519) (lf 1957999)) (node (node (lf 1237015) (lf 139650191573046) (lf 1237015) (lf 1237015)) (lf 9076653869361651925158) (lf 531476438915268630) (lf 2023651)) (node (lf 99517413531813) (lf 69823216672815) (lf 69825364418639) (lf 9445872513899808129212)) (node (lf 385069) (lf 15503909063) (lf 61029942616135) (lf 3326245))) (node (node (node (lf 3020038157) (lf 100065222246416) (lf 3020038157) (lf 3020038157)) (lf 132504104607889) (lf 132505178595473) (lf 132507191861423)) (node (node (lf 14698373275) (lf 125358687682646) (lf 14698373275) (lf 14698373275)) (lf 8254890043) (lf 8255152219) (lf 2023543)) (node (lf 30239321546759) (lf 17114325179) (lf 140202699579599) (lf 9445881521099734106302)) (node (lf 3984766962290204639244) (lf 1044953874766020804) (lf 62129454243941) (lf 3326257)))) (node (node (node (node (lf 4630585349) (lf 3260743) (lf 4630585349) (lf 4630585349)) (lf 4058562945784431820814) (lf 5167947789) (lf 16175145129)) (node (node (lf 7674638256168252850316) (lf 100066832859176) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 29140413874196) (lf 14430134419) (lf 132507192107185)) (node (lf 12819062935) (lf 35738221977645) (lf 8389369947) (lf 8389615675)) (node (lf 1035927981531652230) (lf 9445602264933595545776) (lf 9445746397716005191840) (lf 3187075))) (node (node (node (lf 7231862348606289805445) (lf 3293535) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 62126769446959) (lf 7449747535) (lf 132507057823949)) (node (node (lf 1220629) (lf 126455917625396) (lf 1220629) (lf 1220629)) (lf 34638307581975) (lf 9003002018649834406036) (lf 1007699)) (node (lf 1351717) (lf 139100905971885) (lf 139103322218701) (lf 68727664902204)) (node (lf 128104447402149) (lf 117111747289221) (lf 486445941139456036) (lf 3277079))) (node (node (node (lf 1122313) (lf 3309935) (lf 1122313) (lf 1122313)) (lf 132503030849705) (lf 62128917192783) (lf 69826572574799)) (node (node (lf 1252047976952643590) (lf 125357211287616) (lf 1252047976952643590) (lf 1252047976952643590)) (lf 9076653868811560468630) (lf 9076798002144061571222) (lf 2056403)) (node (lf 125906229469349) (lf 11732696719070832541742) (lf 123710025195735) (lf 69827243663455)) (node (lf 1433773) (lf 127007486173319) (lf 4353927054535982596166) (lf 3260711))) (node (node (node (lf 112161729912964) (lf 125353990062096) (lf 112161729912964) (lf 112161729912964)) (lf 3691421747) (lf 132506252353741) (lf 140203773255855)) (node (node (lf 6241394715) (lf 139652339056726) (lf 6241394715) (lf 6241394715)) (lf 8254873627) (lf 8255135771) (lf 974903)) (node (lf 56628540137479) (lf 17114325167) (lf 9371954918371161194702) (lf 9408965512754617893054)) (node (lf 15906250925) (lf 1044953874766020744) (lf 62129454243881) (lf 3326259)))) (node (node (node (node (lf 4630683653) (lf 3195211) (lf 4630683653) (lf 4630683653)) (lf 16040468655) (lf 14832771277) (lf 62129722662989)) (node (node (lf 1543675923) (lf 123156577386536) (lf 1543675923) (lf 1543675923)) (lf 101716973625493) (lf 51132995510293) (lf 132507057856689)) (node (lf 999903581619536014) (lf 68723839311917) (lf 68725987057741) (lf 13946306041455445753914)) (node (lf 57727112241189) (lf 9445602263833815416992) (lf 1859683) (lf 3260675))) (node (node (node (lf 4764803079) (lf 3195235) (lf 4764803079) (lf 4764803079)) (lf 62125695672361) (lf 6375989263) (lf 132507057627309)) (node (node (lf 3556941829) (lf 105565330604086) (lf 3556941829) (lf 3556941829)) (lf 531454995955236886) (lf 1761367) (lf 679987)) (node (lf 55528894308389) (lf 1135012671898681516) (lf 1135028616763703500) (lf 141304224768221)) (node (lf 101716168319113) (lf 1630279) (lf 130307497435301) (lf 3277083))) (node (node (node (lf 92918464454791) (lf 3187075) (lf 92918464454791) (lf 92918464454791)) (lf 106114751766697) (lf 62128917192721) (lf 13503521126143398363182)) (node (node (lf 12282159239) (lf 139650862661696) (lf 12282159239) (lf 12282159239)) (lf 106115288703145) (lf 123709622509781) (lf 1728691)) (node (lf 125906229436549) (lf 106115691372719) (lf 140202833862871) (lf 572024230805094494)) (node (lf 1417261) (lf 14564253893) (lf 131407143297191) (lf 3195179))) (node (node (node (lf 13892722831) (lf 1474612) (lf 13892722831) (lf 13892722831)) (lf 3691405331) (lf 16174948497) (lf 1144045712428351662)) (node (node (lf 6241394709) (lf 138553498501216) (lf 6241394709) (lf 6241394709)) (lf 16845873339) (lf 14832853147) (lf 7986798679)) (node (lf 100617059377319) (lf 35738356162593) (lf 53332689952801) (lf 141304358904033)) (node (lf 15906349229) (lf 745551) (lf 7047258153) (lf 3277119))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x245e1e08547098d 0x246646485f51195 0xb3616686d305a9 0xa8e15186cb0559) (w 0x1d8a16ac28305a1 0x1214265491b8e26 0x247e35b84a0923b 0xd9c0ee49218e6a)) (q (w 0x1adc3b1435d86ba 0x183c1f949238d62 0x133c35884c8924b 0x1d4c362874e8993) (w 0x1c1c2b784d2899f 0x176c35e82be8e9f 0x171436385ca8ea7 0xd3c0b482ba8b8b))) (q (q (w 0x1f143f0814b03aa 0x1e543cd87970f3a 0x178a2e5c6fd000e 0x1d82493c6d30dba) (w 0x1b5c3b649298ca2 0x1ae415e492b8da2 0x15942ad8406925b 0x1acc35f84ca925f)) (q (w 0x12f436484b49263 0x12f613b82bc896b 0x24ce37287210e91 0x135a49ac4850945) (w 0x1c4c39c49378e0e 0xaac0df82a69273 0x135436884da9277 0x136e2ae83c909ab)))) (q (q (q (w 0x24f606483b10971 0x24fe145828901e1 0x24ca3ebc8550fad 0x224444288830efa) (w 0x18d445a49419126 0x23724a1c8b91176 0x7724a2c8ff0266 0x175a1adc35b06ca)) (q (w 0x1df43a649478b42 0x19b411549498e42 0x228431a89329297 0x226c45288a9114e) (w 0x2536431881e9137 0x403c84010f5e 0x2546390874c929f 0x224c37683331291))) (q (q (w 0x254e44288831122 0x255619986e71291 0x1dec39083370e99 0x25661bb81dc92af) (w 0xb324adc5f50d1d 0xdd4168495d86ea 0xb74441495f8e12 0x179a4b0c88110fa)) (q (w 0xbdc0744963879e 0xf3c26c42f789ee 0x2596389875e89ef 0x1d7a4b3c277052d) (w 0xb7c44149698d6e 0xeac259496b90fa 0x25be389876092db 0x13524b8c7210e95))))) (q (q (q (q (w 0xd243b1497387a2 0x25de3bd895092eb 0x1d824bcc5f111f1 0x53c0ee497b8de2) (w 0x25fe36982a692fb 0x7724c0c7b301ad 0x83c15d498384be 0xeac25a420f8426)) (q (w 0x261e136839e930b 0x1d424c4c3410715 0x161a4c5c50b0c36 0x18d426745878a82) (w 0x1e8e3d187b8931b 0x1ee637386e5115d 0x2092457c6f10ec5 0x75420087e51072))) (q (q (w 0x264633681dc931f 0xa9a4c9c32d066a 0xe5a4cac0c7050e 0xf44007499784da) (w 0x266e199874c9333 0xc243a6499d8dce 0x41e08481070a16 0x4260ea87a70fcd)) (q (w 0x12923f3c70905a1 0xda408f499f890a 0x268e35e85b89343 0x1ed24d2c72503b9) (w 0x10741fb47b590b6 0x1e9c3dd49a787ea 0x26a60f881dc8f77 0x222a4d5c3d109b1)))) (q (q (q (w 0x26be44789ad8bf6 0x3a4d8c3490715 0x5fc16649b38516 0xdb61b681dc936b) (w 0x133a4dbc36105a1 0x1c643b149b98c36 0x26f631a86a29377 0x26fe36886df05a5)) (q (w 0x164a4e0c7230a11 0x1f940ea49c38a6e 0x271632887668fcb 0x271e30781890395) (w 0x16844e4c6510bad 0x18f413186ac9397 0x4cc2b389a0939b 0x273e36287709343))) (q (q (w 0xb4a4e8c9230995 0x9b40e549d38e1e 0xc9c39c49d58c2e 0x13f437049d78a46) (w 0x276e091838c93b3 0x1dda4eec50b0e71 0xd2415d49df8dae 0x92c1c649e18dfa)) (q (w 0x27961d785c693c7 0x279e09b813f1116 0xa524f4c72b0dc1 0x253442849eb8d7e) (w 0x27be32f89ed8802 0x1e6a4f8c7210ed9 0x1c3f089f390b6 0x171c0fd864a93eb)))))) (q (q (q (q (q (w 0xcdc0ee49f78b82 0x27cc41049f9865e 0x1ce24f9c401000e 0x25f415449fb8642) (w 0x27fe13b829293fb 0x16da500c85b1041 0x15242634a038d6a 0x19042e04a058df6)) (q (w 0xa3439286e0940f 0x282e13b82ba9413 0x1e9c3d24a0d8dfa 0x1e9e14380b48f4b) (w 0x283e25086bb0b69 0x1702508c2890dc1 0x6a2509c4a10742 0xa240ee4a15827e))) (q (q (w 0x28663898734942f 0x128a506c3491419 0x287628e8a1b8186 0x232a50fc703098d) (w 0x287a510c8c70c3a 0x18fc2034a1f890a 0x288e35586a50882 0x289635581f70d45)) (q (w 0x642513c6a30c9a 0x7720dcc2190372 0x189439b4a298e52 0x28b634287369457) (w 0x162a517c45f0b11 0x1e6c0034a3188aa 0x8641cb479b8f3a 0x1afc251479d8442)))) (q (q (q (w 0x8641cd4a33852e 0x1ae415f4a358442 0x28e624a89e8946f 0x1cd251dc10910b1) (w 0x285c1684a3d882a 0x2dc2534a3f8316 0x290e14182a49483 0x1d82522c18303b9)) (q (w 0x27d40ea4a478682 0x292635c829493eb 0xaea3f0c7e103a9 0x1adc39a4a4b8d7a) (w 0x1ad42da4a4d8946 0x20864108400949f 0x27f2528c32b03b9 0x1ce24fec6d905fe))) (q (q (w 0x29562508a538d6e 0xa9a52bc5410eed 0x190c2e14a5983f2 0x297635c876294b7) (w 0x1e563cb8795000d 0x16123cbc51d0945 0x33c2644a5f8a3a 0x295e3888a5694c3)) (q (w 0x1c9c531c56d0eed 0x299e2a0858494cb 0xc1a534c3a10941 0x1c843b74a6b8512) (w 0xb0435982b894db 0x171a160c3410573 0x187439a4a6f8776 0x29ce1ba877694e3))))) (q (q (q (q (w 0xa5453ac6b90e71 0x29e605b84ba94ef 0x29ee44e85491151 0x29f6249828b0dc1) (w 0x24d253fc36f0eed 0x2a0e0618a818a3a 0x13324bac6fd12e9 0x30c14a4a858e06)) (q (w 0x2a2624784d6950f 0xc0e18283030dc1 0xc1631283250e6d 0x2536200894d1061) (w 0x1ca453f4a8b8aaa 0x2a36111808694ff 0x131a547c2450719 0xcc45284a918d6e))) (q (q (w 0xcec0ec833e94a3 0x142c09185988677 0x2a4e2b08594867f 0x1a3254ac3a10969) (w 0x9c1fc4a978c36 0x2a6e24784b89533 0xa5c54ec6bd0b6d 0x2a862948934953f)) (q (w 0x10843524aa38186 0x1aec2eb4aa58d56 0xa92554c4cd154f 0x7dc3a586d903e2) (w 0x2ab603e80989557 0x128a557c6510ebd 0x1a4c1014ab18a52 0x16942f3469384ce)))) (q (q (q (w 0x12542ab84d29567 0x2ade24b84d8956b 0x1dc255cc70f01ba 0x2aee38783630abe) (w 0x176255ec5670ee1 0x218c4044abf8b42 0x1c4c29487389013 0xa140b182a49583)) (q (w 0x4dc1514ac383b2 0x2b1e225867c958b 0x2b2632d865d131d 0x178a565c6bb0bb5) (w 0x96c1ce4acd8b4a 0x2b4635a85d6959f 0x14dc569c4710b39 0x2b5e30d874a95ab))) (q (q (w 0xd6a56cc2a10b91 0x2b6e1cc839f04ce 0x2b0256ec5610b35 0x187439b4adf864e) (w 0x2b8e30e85bc95c3 0xd6a572c50b0969 0x2b9e1cc839f04ca 0x772574c07d0455)) (q (w 0xe7c1ac835f04ce 0x62c1674aeb8732 0x2bbe32785d695db 0x772565cacb0999) (w 0x1bc448d4af186b2 0x1c241b182ce95e7 0x2a2626f8a8895eb 0xa8a57bc3a10b71))))))) (q (q (q (q (q (q (w 0x178257cc025004e 0x1e0c55d4afb8c9e 0xb2c02781909577 0x18d43a54afd8442) (w 0x271637889c495ff 0x179a4d4c21b1351 0xa144d44b018096 0xab61cf82a7055a)) (q (w 0x259248ec6f51239 0x1b7415249a98ca2 0x1c142f34b038d8e 0x1b1c36e82a8960b) (w 0x184423d86aa960f 0x1e963d280069613 0x2942585c55f09a9 0x17fc4824b0d84b6))) (q (q (w 0xd7c5284b0f8c02 0x262588c39f073a 0xdcc1b64b1380f6 0x1bac0af82a886db) (w 0x2c5e11282ce962b 0xa0c16a822105a5 0x2bb63868aec9633 0x2b0258dc70d05a9)) (q (w 0xf4c1fb4b1d8612 0x296652c82a8963f 0xb3249bc55f126d 0x1a32590c1670682) (w 0xc245624b238ca2 0x2c963278776958b 0x24e2593c3211581 0x16842ed4b298642)))) (q (q (q (w 0x186c38887509657 0x21a4124888e965b 0xd8c38482d4965f 0x2cce03f84529663) (w 0xfda59aca290edd 0xe7259bc47b0c16 0x12da59cc13306b6 0xeb42e04b3b8a6a)) (q (w 0x87c5144b3d8c6e 0x2d062a08596967f 0x2d0e19a832d03b9 0x2ac257dc3bf15f5) (w 0x16942f04b458186 0x2d261e98b36968f 0x1dd43b8866d1451 0x2d36190890c9697))) (q (q (w 0x1c4415e83410ee1 0x28044054b4f8d72 0x2d461d48a018802 0x2d2a5a9c61d0c46) (w 0x1c143328a7f12b2 0x2c445868aea96ab 0xcc4133839e9623 0x1d2436a85c896af)) (q (w 0x7741b7877096b3 0xab41cc4b5b9452 0x1b343ba42ad8666 0x13454647738ee6) (w 0x136e27184da8eeb 0x255a546c2d91661 0x18c4e349578dce 0x279637489e4938f))))) (q (q (q (q (w 0x29ba52dc6e314b5 0x1be44944a6f8dd2 0x245e37f89169253 0x2aaa598c6e316b1) (w 0x1c3451f4aab866e 0x27f636289fc947f 0x2d3a573c12f15cd 0x1e840034b4f8d5e)) (q (w 0x1e663cc80068f43 0x752003c79f000d 0x1f7c0ea479f8fba 0x7563f181d48fbb) (w 0xa023efc7f10501 0x1fd414047e38fe6 0xa063fb82808fe3 0x10023f9c81d0801))) (q (q (w 0x208c20047f5903e 0x207641284008fef 0x168a200c8270801 0x21142d1481f9082) (w 0x209641f85a29047 0x168a413c8430b45 0x219c38f45a3907a 0x20fe430871e907b)) (q (w 0x1c7a420c8650e3d 0x217c3fc471f90ba 0x1f4642f87d08ff3 0x1e7a408c85f1021) (w 0x217c3f9479f90be 0x168e42f85a28fe7 0x1f1a38fc85f0e3d 0x218c3cc47c790c6)))) (q (q (q (w 0x1f7643187dc8f33 0x20923fac8630fe9 0x218c41f482590c6 0x1f2642d87c8907f) (w 0x202a3eac85b0fa9 0x216c40a480b90b6 0x1f7e42d87de902b 0x1f2a40fc85b103d)) (q (w 0x215440b47cb90aa 0x1e42a8006902f 0x1fda0eac85503a9 0x20e43e047f790aa) (w 0x203641c880c8f83 0x20b240cc8391031 0x20e441b482d9072 0x1e8641c87a0906f))) (q (q (w 0x200a40ec8391039 0x20143e74803900a 0x1f6e40287da8f9f 0x1fba3d6c8050f59) (w 0x201414047ef900a 0x20163738aaa8503 0x2a7a41cca3f0599 0x186c2e44843827e)) (q (w 0x142c36d88458e7a 0x215637484b50972 0xa4a42dc13f0b79 0x3a42ec13f1346) (w 0x12d4249885f8762 0x21863728535096e 0x11ec30883af07f1 0x11ec1d983f890c7)))))) (q (q (q (q (q (w 0xc641c648658c22 0x268e38685e690cf 0x158c2034a3f830e 0x7fc3a64a9f8ab2) (w 0xa9a5acc6491557 0x1b643948a59067a 0x2d7e13b829496bb 0x1a925b0c36d0fcd)) (q (w 0x2d963068b638cca 0x2d9e45c8651116d 0xaa25b4c24b0715 0x1b9c1418b6b82aa) (w 0x2d763628b5c96db 0x2dbe2f885fb1215 0x2dc64df8185001d 0x164a5accb590e91))) (q (q (w 0x10945ac4b7388d6 0x1b9449987210966 0x61c2f14b758a6a 0x7cc59f4b778cca) (w 0xe741cc87710ee6 0x2cfe383857306d2 0x2bc25bcc13f0525 0xe7c1cc825904ca)) (q (w 0x2dee1af839c95e3 0x2de25bec3a10975 0x1d825bfcae10d72 0x1b5438885eb0c9e) (w 0x2e0e184838c9703 0xa145c2c0310549 0x86c0ee8ac39586 0xab41cf8399100a)))) (q (q (q (w 0x2e1e40383a6855b 0x2e262db86b50e69 0x2e2e244848713e5 0x16e25c6c45b0b15) (w 0x2dc35d82a3026e 0x19225c7c4a70942 0x7dc4d24b9183f6 0x27d24d2c4cf0e9a)) (q (w 0x1dc25c9c16d02e6 0x193c3464b958e42 0xccc37382ac972f 0xc40fd8162855b) (w 0x1d3436c82a5054e 0x2b0c1534b99899e 0x9640ee4ac3850a 0x5c42ec4b9b84ca))) (q (q (w 0x26ea5cec5a10ca2 0x116c20049bb8a8a 0x1c6427c4b9f88ae 0x2e8e0b88abe9743) (w 0x262e2c5898b0d21 0x2d25d2c2470719 0x18ca5d3c49701b6 0x129a5d4c81d109a)) (q (w 0x9fc15e4bab882a 0xb6407189b6975b 0x1b024dbc70f0506 0x14342504baf8b56) (w 0x2ece2a285849763 0x15cc5ca4bb58a1a 0x2e525dcc707176f 0xda44674bbb8e0e))))) (q (q (q (q (w 0xb645214bbd86c2 0x1d2c2148648977f 0x2dc09b82aa9783 0x2f16392874c9787) (w 0x2e325e3c07b023d 0xda45dd4b8d8a32 0x2eca5e4c77d0ae6 0x109c03b4bb38a22)) (q (w 0x2f2e18e838c884f 0x16845e6c1710bb5 0x2f461b48772979f 0x2e725e9c3cd07e1) (w 0x10a43a64b9d8dfa 0x2f5e1e4874e97ab 0x1d7a5ecc53912d9 0xaea596c68b165a))) (q (q (w 0x5bc15f4bdb8d72 0x2f7e3be8b9497bb 0x1a2a589c0611625 0xda41cd4be18c36) (w 0x200c38d835097c7 0x2f9e16c839497cb 0xb425e3c0e1178d 0xd845f34be985b2)) (q (w 0x2fae21e868a97cf 0x2fb624784e109ad 0x2fbe38780e30ae6 0x25ca5f8c6510d15) (w 0x18742da497381c2 0x2fd628d858a97e7 0x2e225fbc3610739 0x1ffa5fcc61d0a36)))) (q (q (q (w 0x2ff61aa8bfb83aa 0x138425b4bff85d6 0x26ae07089aa9803 0x1ce2601c27d0d81) (w 0x301e18a8c058e2e 0x24f2604c7070eed 0x5b42ec493d8dda 0x82c3b04c0b8caa)) (q (w 0x82c3b34c0d8412 0x1df44b84c0f8412 0x304e32786a89823 0xa8c155828305c9) (w 0x1fcc4248630982b 0x2f6c6064c1783ca 0x2f8a5edc209040e 0x1e7c3f44c198f02))) (q (q (w 0x16f260dc2510fd3 0x1fcc4144c1d803e 0xd3415d4c1f88c6 0x1c2c1e784d29843) (w 0x30960f286309847 0x203a610c27d1841 0x309e00f83a70f4a 0x30a614182d9054d)) (q (w 0x27c2574c37115d1 0xdd45ca4c2b8ef2 0x30be3bc8bba985b 0x2d2a618c22513f1) (w 0xb641b183970662 0x1af42ed4c338f02 0x39406e800e986b 0x82410382b8986f)))))))) (q (q (q (q (q (q (q (w 0x30ee10482ba9873 0x283a61ec1e30e79 0x301261fc6290746 0x182c3534c41861e) (w 0x31162b988de9887 0x2afa623c0430bb5 0x2432624c20b040e 0xccc1554c4b8cca)) (q (w 0x313e2d085b6989b 0x128c25383a31715 0x10e421e85d698a3 0x1b9c1998c2898a7) (w 0x311e0208c469853 0xdd438385730ee1 0x237446f88bf0e42 0x315e20583a698ab))) (q (q (w 0xaea62cc5731229 0xbd41aa4c5b8682 0x317e33286aa98bb 0x3072630c5a10b69) (w 0xccc5214c1d8282 0x16f2631c2d90dce 0xb5a632c4130832 0x31a63878c6781c6)) (q (w 0xd6a600c48f1801 0x1b643a64c6b8c7a 0xccc637c2ab18db 0x4244274c718dce) (w 0x22ba612cc2518e7 0x236a63ac3450e36 0x244a63bc7790efa 0x31de63b88df0f0e)))) (q (q (q (w 0x244446e87811229 0x10642da4c7798ee 0x31be3738c6e98f3 0x178263dc6650ee5) (w 0x19943058c7d879e 0x1bcc2d08c4698ff 0x320e23f83f29903 0x2eda595c6f31655)) (q (w 0xe1a5dbc7070ef2 0x186c3a44c85861a 0x162421b875e990f 0xd141c34c898a96) (w 0x323652787369917 0x6aa5f4c28317d1 0x79461e4c8f803a 0x1ddc3328792987b))) (q (q (w 0x138427b4c918ee2 0x1bcc55f44f7891e 0x32561a087629927 0xe3264bc54109a9) (w 0x4dc2de4c998642 0x102c2078a0e8b7b 0x325e1df8c969937 0x1c6c3b04c9d819e)) (q (w 0x12e4211853c993f 0x328e33589f09943 0x1b9c19b863d12e1 0x291e3278a46994b) (w 0x11bc33383d508a5 0x2542653c57100fe 0x32a637389518ef2 0x32ae205840f1241))))) (q (q (q (q (w 0x32b640e884d0c5d 0x27d2657c8590cbd 0x146c2c24cb1863e 0xe6c63586ac9967) (w 0x32de38a8738996b 0x1f92645c30f1915 0xe2a65cc22f0476 0x62c2f14cbb8696)) (q (w 0x1bdc5d14cbd8cd2 0x33063bc8ca4997f 0xd8c61982671695 0xe5a619c7810e12) (w 0x197a661c2d906c2 0x33163b187650df2 0x17821abc7ff06ad 0xf3c33284dd0db6))) (q (q (w 0x1b543bb4cc78c16 0xf4407284d89993 0xdb43b84ccb8e1e 0x1c843bc8ca5199b) (w 0xd1438d8cc4999f 0x33163fa898f10a2 0x128207cc0f909f1 0x1abc3b24cd1890e)) (q (w 0xd745a547658ece 0xd7459a47678f02 0x2cd63c0826704b6 0x334e137812f0735) (w 0x9bc23f812f1969 0x10ec2ed4cb58f0e 0x1c042d085f31746 0x19945524ba382e2)))) (q (q (q (w 0x1e043328b350c16 0x13842478c2299ab 0x335e1df84d49847 0x8940ee4cd9819e) (w 0x1b5439285e70bc2 0x336e267874d0c7a 0x1d2a66ec4050a79 0x16bc39a4cdf8e4a)) (q (w 0x2d6a671c4a119c3 0x32945dd89f1044e 0x339e33485e899cb 0x7744fc863d0e95) (w 0x33ae291858499d3 0x33b63b686d50bc1 0x27ea677c3771695 0x151440e4cf18a46))) (q (q (w 0x121c5d84cf38a96 0x33d632787649763 0x257a5e6c7011799 0x18743484cf781c6) (w 0x33ee285858499f3 0x33f6133825b03b9 0x1372652cca506b9 0x179a67fc0cf077e)) (q (w 0x283a680c4dd0db6 0x101a681c51b0c3a 0x102c2da4d058792 0x3426063800e9a0f) (w 0x1cd2685c48f1279 0xc7c1c64d0d8e2a 0xfdc01483ee9a1f 0x344e1de83ee9a23)))))) (q (q (q (q (q (w 0xa9a68ac0c70971 0x5c40d44b85970a 0x3466113867a9a2f 0xfc268dcbbb13e2) (w 0x33c15c4d1d808e 0x39426a4d1f89aa 0x125c0074d2187a2 0x34961418cf69a47)) (q (w 0x28a40ee836f0edd 0x289a134c26904ba 0x14e44994a278cd6 0x1f404b4d278c76) (w 0x19b41bb876e9a53 0x9a613486aa9a57 0xe2a696c4af0555 0x314c2c44d2f9892))) (q (q (w 0x34c602283c498a7 0x18bc1d4880d1099 0x128c0f6801f1a67 0x18a41d189209a6b) (w 0xd1c0ba82ba9a6f 0x5dc15f4d398e02 0x10dc21985d69a77 0x25a629cc531a7b)) (q (w 0xb3a69fc0990046 0x15a42694d4182fe 0x31fe3838c7e9a87 0x17625bbc60d16ed) (w 0x1c4435a87770c9e 0x1cda6a2c6f30e72 0xebc0b14d478636 0x1c3db80d49a93)))) (q (q (q (w 0x26401180769a97 0x4a452f4023812e 0x353e1a483869a9b 0x15946a8c4650b35) (w 0x26a637c89a89aa7 0x29b26aac44907b5 0x1e143a44d578e12 0x356e0fd89709ab3)) (q (w 0x1d226aec5350969 0x33f45bd4d5f8c6a 0x2bae575832d1686 0x2cd26b0c61d1919) (w 0x277259ac7050cca 0x12458049dd8612 0x358e31b86ac9603 0x16d26b2c31b1ac1))) (q (q (w 0x17ec4524d678c36 0x1df45364d699142 0x2bae3c38aea9ad7 0xe626b6c54114bd) (w 0x299a6b7cb5706ba 0xec46a44a678246 0x338e3898ce29a93 0x132a6b8cb070b8d)) (q (w 0x201c1d44d738dea 0x17d45914d758f2a 0x263a6bcc61b1aef 0x1d8c21d86590e36) (w 0x12ea6bdc4c70eca 0x1c6c3b14d7d8922 0x360649382ce9aff 0x170a6c1c3091271))))) (q (q (q (q (w 0x170a6c2c63902ba 0x89c58b4d878b4a 0x362624784d8962f 0x34226c5cd490969) (w 0x13c0c94d8d8192 0x3646116868c9b1f 0x12ca557c6f9155d 0x2c5c5144d93891e)) (q (w 0x36561b687730ee2 0x12ca6cbca3107e5 0x362a6ccc4e5075e 0x366e1548d8b89ca) (w 0x133a6cec2190325 0x11ec3564d9f8a6a 0x368e4fc874a9b43 0x36962d085ef0b6d))) (q (q (w 0x369e18f8c3d0719 0x166a6d4c71312f5 0x128a6d5c4e308f6 0x1282278c4eb09e2) (w 0xb7c4c34dad8a52 0x9dc37b82bc930f 0x36c62d286e09b5f 0x12da6d9c31b16fd)) (q (w 0x1d826dac4b30066 0x9dc3604a2d945a 0x36e609485849b6f 0x1dca6ddc5491a99) (w 0x8a408f4dbd8cda 0x30c4cf4dbf8ee6 0x11ec27185929b83 0x371618c82949b87)))) (q (q (q (w 0x12042cc4dc784ee 0xf2c2f04dc98f0a 0x373638286711b97 0x373e38286650ed9) (w 0x300a6e8c129070d 0x1c2c63e4dd385de 0x375e2b187729bab 0x30c6e24dd98cd6)) (q (w 0x12e26eec2771bb7 0x1c2c26c4ddf875e 0x377e3748dde9bc3 0xa8a6f1c1fb02c1) (w 0x12ea6f2c15705be 0x159c3b945bf8b7e 0x37a62ba87729bcf 0x34446894deb8cd6))) (q (q (w 0x1c8419a874a9a27 0x17126f6c6430dc6 0x1b9459d4def875e 0x37c63908d2a9677) (w 0x93a650cca1096d 0x8b40e34df38fd6 0x9141c54df5826e 0x37e638989749bef)) (q (w 0x135a6fdc1310b35 0x19226fec4d300a2 0x38426e4dff884a 0x380e31a85c29c03) (w 0x381622a85410b25 0x34663b68d190ee1 0x2152703c5491bf1 0xa4c14a8137016e))))))) (q (q (q (q (q (q (w 0x2f663728bd89c13 0x24b2705c48f09c2 0x15c44b9492d8dee 0x33c63898cf09c1b) (w 0x357a707c1250715 0x6245824d5f8dc6 0x3262582c3d30b4a 0x25ca708c1250496)) (q (w 0x19446d44e138ac2 0x385e13686ac9c2b 0x1a8a70cc0b7133d 0xebc25a4e1b843e) (w 0x387e092838c9c3b 0x1aa266fc63519bd 0x8043254e218436 0x38962ad85089c47))) (q (q (w 0x171a713c4931bbd 0x15942ca4e298b4a 0x27062ab89c09c57 0x2bfa4cdc7891335) (w 0xd241c24aff8dc6 0x110c22287729c5b 0x12cc36b87489c5f 0x38c6372841d0842)) (q (w 0x38ce38583cf0bd1 0xaf2515c31f1455 0x37ea71ac2770692 0x91c3474dfb8ace) (w 0x38e618d82929c6f 0x1aaa08dc3410235 0x11143524e3b88ce 0x1de46f84e3d8d5a)))) (q (q (q (w 0x33963bc8ce49be3 0x38fe1d785a50b81 0x119c30883af07dd 0x19bc3524e418792) (w 0x26c609489b09c87 0x1aa2722c3cb07ed 0x146c2504e479c5e 0x2a1e13b8a869c93)) (q (w 0x135a6c9c3af1b25 0x15ac26b4e4b892a 0x1b6c2e04e4d892a 0x171c6f185c09c9f) (w 0xfe26f1c6c90db6 0xc6439e4e5188f6 0x395618c83869ca7 0xb5a72bc1870391))) (q (q (w 0x1e144c64e5986ea 0x397638782d69cb7 0x1c8431a87790e91 0x8443304e5f8dc6) (w 0x29ce3848a729cc3 0x398e29a86e50965 0x399629a877b1265 0x1652733c18705a5)) (q (w 0x142c3a84e698a82 0xa0c37582a89cd7 0x328e2b18ca29cdb 0xe1a737c2f50709) (w 0x1c2472c4e7185ea 0x39ce16d82a69cb3 0x39d616d81571cd9 0xfc273bc31b070d))))) (q (q (q (q (w 0x11ac5134e7980ce 0x348a513c77f0806 0x1c2c26a84d707b2 0x39ee10f867c9a47) (w 0x39f60ab82850549 0x72a4c1c2531305 0xb3a73fc18304ae 0x12142664e818e1a)) (q (w 0x112c02583da9d07 0xef2742c3ef07f2 0x17821dec033095e 0x13ac2004e878e0a) (w 0x1c2c27b4e898832 0x28463868a1089ef 0x3a2e1a6834f131d 0x5e2746c03502c1))) (q (q (w 0x3a3e2eb85db0422 0x2cca748c5a5147d 0x4cc60c4b3388d2 0x1e0c0998b3e9833) (w 0x2f406287a4967f 0x3a5628d8a549d27 0x270629784951381 0x3a5e2328471080d)) (q (w 0x1b2436b8ad90ea1 0xdb46ab4ad98db6 0x7fc17d81dc9aaf 0x70a74cc74d0e92) (w 0x364a74dc031004a 0x12546a14d938dd2 0x1c4c4eb4d438e0e 0x3a7e19287389d3b)))) (q (q (q (w 0x9dc13d80211a95 0x3a8624f82950532 0x17e448583cf1565 0x3a42559c5ed161e) (w 0x14cc4b64e918c12 0x3a8e36d86c712db 0x19ea752c1eb0e79 0xa4a114c22908a2)) (q (w 0x1332752c3251d4a 0x3a9e06982bf008a 0x2742754c433078d 0x2daa4e8c3490a92) (w 0x342a5b5c6ed0192 0x4a46754d0b89c2 0x55401281c899d7 0x3ab630e8b889d57))) (q (q (w 0x214a566c18b1599 0x39ac2504eaf902a 0x3ace4b484ca9d63 0xaa275ac5a518fd) (w 0x19243a54eb78dbe 0x57452d4eb98a6e 0x123c2708dde9d77 0x19943828a6c9d7b)) (q (w 0x3b063dd8b9e9d7f 0x3b0e30d83090ea1 0x162c348838d0a16 0x3b16125845f0256) (w 0x249a63ec5a518f9 0x15043b94ec7843e 0x1b5c26e4ec98c9e 0x2aba766c7771d97)))))) (q (q (q (q (q (w 0x148c2c54ecf8a82 0x3b4e38287709da3 0x331a76ac4e309a9 0x60c6734cc78e0e) (w 0x1bac1958e7c99cf 0xd745674ed785be 0x2b3e6b78b5714a2 0x35be37483af0975)) (q (w 0x179a71dc66b1c75 0x170276cc18907a6 0xa241674edb8842 0x29a62858a689dbb) (w 0x12ea4dcc3091371 0x2dc54a4edf8dae 0x3b860808580952b 0x167212ac2551559))) (q (q (w 0x15242c24aad8886 0x11ec272859c9dc7 0x10cc35b8a049dcb 0x1c345664ee79912) (w 0x3ba622a8588959b 0x2caa775c1f70c91 0x1bdc15f4b2b8be2 0x3bbe37b8a0a9ddb)) (q (w 0x3bc631d84770d59 0x3bce08280fd0b09 0x259a77ac7110ee1 0x10b47114ef78186) (w 0xef621183bc9c47 0x37b2709c4e31c25 0x1de475f4ded8efa 0x364e2708d929d7f)))) (q (q (q (w 0x218a751c4e51d45 0xb6c5b6486389ca 0x324e2f88c9296db 0x2dda640c5f11901) (w 0x1ba46cc4b778e0a 0x38c620f8e309b33 0x266a66fc6e319bd 0x183473f499b8dce)) (q (w 0x39062708e409cff 0x339a73ec6eb1cf9 0x13944304ce78c1a 0x2e762fb8b9c90c3) (w 0x2d724e5c5ef1395 0x17c46274b5d8e42 0x34de2928d369df3 0x2c42559c6011565))) (q (q (w 0x1dec5ba4b1185b2 0x333e3848cce96eb 0x2f6a66ac70519a9 0x1c1c68d4bdb8dfa) (w 0x2e663738b989a37 0x3292567c781159d 0x1bfc5544ca58f02 0x2fce2fd8bf29553)) (q (w 0x3a9a741c6f51d05 0x1b345c04ea78e06 0x33a63738ce89703 0x343a66ec40319b9) (w 0x1c246ca4efb8486 0x3ace37d8eb29b2b 0x366a648c7051921 0x1bf44e84d9b94b2))))) (q (q (q (q (w 0x179436785e893a3 0x17a62f98cbe8bcb 0x30fa4e5c6f91395 0x103464d4c3f8a4a) (w 0x32ae2928caa9937 0x366a65fc70719c9 0x17fc4814ce58dda 0x29c55b4d9b8bf2)) (q (w 0x3bf609f8966956f 0x100277fc14f18c5 0x16e2780c50d0a32 0x16fa781c5a1027e) (w 0x1d342678c6f0dae 0x3c1607188be8b7f 0x27d2781c5f11e05 0x824175809f188e))) (q (q (w 0xafc0d482970526 0x5c438082771416 0x6a40f182929e0f 0x3c1e0b882771e0e) (w 0x9dc7838013052d 0x51c14b4f078356 0x3c2e3bd89f09e13 0x2132786c171057d)) (q (w 0x1094267484d905a 0x3c4623d85989e1f 0xaea616c7091859 0x1762789c2eb05da) (w 0x82c1048a4b9496 0x1c843be8ed29e2b 0x1c8438486e09da7 0x18f419b84ce9e2f)))) (q (q (q (w 0x3c6e29b84069e33 0x3a645a54f1d8a5e 0x15644f8866d03fe 0x25dc3a4863b080e) (w 0x3c7e3908ca31e3a 0x3c8623d84e50b25 0x154a791c5ff1151 0x162a792c7f51062)) (q (w 0xf7c25b4f278a16 0x1372794cd8d0976 0x1282795c707092a 0x1e946ba84010a26) (w 0x34413f82be9e5b 0x149451e84a09e5f 0x1ce400f8cb09e63 0x532658c4a30942))) (q (q (w 0x1f140a64f3383c2 0x3cde093858a9e6b 0x3ce637886f7119d 0x2b8279dc6730eed) (w 0x2ab42cb4a039406 0x1c1c2af84dc955b 0xd8416e82cc9e7b 0x81c108868e9e7f)) (q (w 0x3d0e1b48abc9e83 0x1a2c34781e51751 0x39ce1418e729e8b 0xaf415d804101ad) (w 0x11c02584d49e8f 0x158406d8d229e93 0x18844c7400b8016 0x3d2e2dc85b7082a))))))))) (q (q (q (q (q (q (q (q (w 0x3d3638583cf1569 0x1d7a73cc3b11cf1 0x1d827a7c7190a9a 0x206c1e3492d925a) (w 0x15342a7898e9ea3 0x11e423684069ea7 0x3d563bd8c2c88f3 0x3d5e36386db0975)) (q (w 0x3d662c4840d0b09 0x5ea359c6b314b9 0x232252ec7a10fb2 0x31f27adc8c70be2) (w 0x9044c74c7d8c0e 0x18242f14f5d983e 0x21a27afc5a5030e 0x3a4c2004f6180d6))) (q (q (w 0x7ec0f886a69ec7 0x3d9e3ca87a89ecb 0x52c7b4c7a10f99 0x1f843ea81789ed7) (w 0x3dbe2a787649edb 0x3dc631d84730d45 0xe1c1c683431971 0x2be4143800e9ee7)) (q (w 0x25ac4cb4f75854a 0x160a7bbc37910fa 0x1634403888918ae 0x1dcc3ca8c510a82) (w 0x2e8c2ed864f0786 0x221c05b8f2f0bd2 0x1b9c36987070556 0x48c2d085f30a16)))) (q (q (q (w 0x101a7bcc1710de6 0x35ac7bdc4fb089e 0x30444aa84290ece 0x330465283330dce) (w 0x221425683ee9efb 0xe6c628869f0d42 0x176c7bc83bf0786 0x2dc1de85b51746)) (q (w 0x3be409b81410556 0x1c1c440888702e2 0x3df436986ef0e12 0x3ddc44685f30b42) (w 0x142c3be8ca51d7e 0x1b9c608861b12aa 0x101a1dec88b0666 0x35ac5ca867109f6))) (q (q (w 0x2554214877d0e0a 0x1a7e19986e71822 0x1df46b58f7b1729 0x1b9c60889550852) (w 0x116c5a846a18666 0x48c2c584a1122e 0x19241cd80c10b52 0x19ec0eb821f126a)) (q (w 0x101c274888d111e 0x2bfc1de4c51890a 0xef619987210efa 0x14c44448c511109) (w 0x142c19984070a5e 0x15e429d4c518852 0x1af42ec4ca5893a 0x3dee0b88f79857e))))) (q (q (q (q (w 0x5c40d48bc30945 0xe641cd896b045a 0x121465288890266 0x142c19986e706f2) (w 0x223c2fa86d30852 0x223c30d8d909787 0x1af426282be994b 0x5c42ec85dd0b0a)) (q (w 0xe5c1cd896b0246 0x221429a8889194a 0x193c62884051786 0x3044285877d06f2) (w 0x220437783330dce 0x255438388870e12 0x1a841de888f0bea 0x101a1dec69f111a))) (q (q (w 0x1dcc27d869f8aea 0x2554214877d077a 0xda419986e71822 0x1c3c06e84d6877b) (w 0x18d435646a1892e 0x2f0e2118f0e8ddf 0x1d2c26787230a75 0x329609f829698a3)) (q (w 0x222a4c9c9931ad5 0x1b2c30d861d0b92 0x9c0e24f0f8dba 0x1bcc4874f7d8396) (w 0x747b54f7f8de2 0xe6a7b5c293052a 0x1a2a7c0c1ff03ee 0x3e0e32b875f086a)))) (q (q (q (w 0x3e160eb81db0671 0x290a0eac1d506ad 0x150c410435785b6 0x1bec4dd4f878a8e) (w 0x3e2e105865e9f13 0xb345b0817f142d 0x14a40618a7696c3 0x3e3e1b687769f1b)) (q (w 0xfc2733c70d1ccd 0x3e461d884b5004a 0x3d7a5b5c2db16d5 0x146c2514f938e1a) (w 0x3e5e1938b5e9f2b 0x2a827ccc6050bc5 0x20541e34f9b816e 0x5c415d4f9d9042))) (q (q (w 0x3e860b881ac9f3f 0x3e7e37982771f3d 0x17027d1c0d313e5 0x335c2ee4fa58c22) (w 0x3e9e312898e99af 0x363e1678d8f05a1 0x47a7d4c7050edd 0x1e947a84fab809e)) (q (w 0xb5c1df8a609ea3 0x3ebe38685eb1f5b 0x3ec62e18e8d0b81 0x2d7a7d9c75b0d81) (w 0x3442654fb5816e 0x35ae3828d6a9f6f 0x3a7dcc3210709 0x1332019c0330152)))))) (q (q (q (q (q (w 0x149c4104fbb9a96 0xe2a7dec79b0a2a 0x1acc15d4fbf8252 0x1b942478db49f83) (w 0x26fc26b4fc38a6a 0x2bde57b84ba937f 0x263a7e2c50b0941 0x4a41c64fc7868e)) (q (w 0x3f2e14182ce9f93 0x2cac7e6c4c50571 0x79c0f685b69f9f 0x3f4e10a898e9fa3) (w 0x3f5613c827b1725 0x27827ebc0e309a9 0x30d637c8171186a 0xb9a7ecc7a51035))) (q (q (w 0x26027edc2cd0506 0x4f40d749818f32 0x3f7e3bf86a29fbb 0x2b2a7b3cf6700b5) (w 0x1f82565c3c301a6 0x3f8e0a48fe18f92 0x3f9638a85130e69 0x3f9e38483751579)) (q (w 0x3f026f3c3411bcd 0x2f46a54fe98a82 0x30d47e68fc09fd7 0x3f360b883490df2) (w 0x36927f6c655131d 0x1cda7f7c61d027e 0x143c5644ff18e26 0x3fd609b82989fe7)))) (q (q (q (w 0x13527fbc4830945 0xc40b04ff989be 0x3ff628785809ff7 0x1d7a7ffc2790525) (w 0x1652800c54b0cb6 0x3342801c56109be 0x17540d550058a26 0x4ec11d81aea00f)) (q (w 0x5041d285b8a013 0x5cc1e18b2aa017 0x30063728c00a01b 0x2a4a807c345193d) (w 0x9fc3604a9389c6 0x31f63858c7ca023 0x6b2809c0fd1271 0x5bc3cd5015841a))) (q (q (w 0x91c1c250178fc2 0x1c542758734a033 0x1c5c1898736a037 0x407e1a08772a03b) (w 0x133a810c5b30525 0xb6c16a50238612 0x409e0f1898ea04b 0x2fda814c3a1133d)) (q (w 0x14842c54bf785ba 0x11f42cc502b88b6 0x40be1a08386a05b 0x188c39a840d0d15) (w 0x1c3c0718a88881b 0xd2c1a287e4a063 0x19445688928a067 0x40de6408e82a06b))))) (q (q (q (q (w 0xb5a81cc4851e61 0x3fc1c3503b8e1a 0x40fe21d8400a07b 0x1772820c7db02f1) (w 0xc8439e504382ce 0x411e18d8f8ca08b 0x1762824c1291eb1 0x1944557904b8d6a)) (q (w 0x413e094858aa09b 0x2b2a828c0d30f35 0x8542ec505382ee 0x66c1495055841a) (w 0x415e13b83851416 0x41667a380070f6d 0x3c1e09f85a11e0d 0x37da82dc3091ba1))) (q (q (w 0x1afc50e4df78256 0x10ec347505d9bb6 0xe2c0808384a0bf 0xfc02281aca0c3) (w 0x14543fa5063878e 0x121426390631026 0x224c3ae8e0ea0cb 0x13c43f9882908c2)) (q (w 0x1a34348843720ca 0x129420986f5048e 0x1a3a832c4850946 0x40ca833c43d086a) (w 0x41ae1c69069863a 0x1a3464d86211ea5 0xd141a5875d0d1e 0x41be2b38f54a0db)))) (q (q (q (w 0x417a838c021035d 0x1e9440d90631d52 0x1bd448e84c70086 0x3f41c2505f890a) (w 0x10e426650738716 0x3f667ec8ea8a0eb 0x1e9283bc24720e5 0x1dec5ca507981a6)) (q (w 0xea42758cd0a0f7 0x3a0a83ec80f0802 0x5cc1e181ad0076 0x1341118192a0ff) (w 0x31e42505081823e 0x1c2478f4c798746 0x23e448389090dce 0x10ec4b24f1f918e))) (q (q (w 0x40da841c54f098e 0x11ec27350378786 0x131a842c3f507e6 0x1dfc3b950879d52) (w 0xdd475f508986ea 0x153c7c58c9ea117 0x1f84846c6f52066 0x32de2898cb6a11f)) (q (w 0x182c332877f04d1 0x18ac39b426988f6 0x5c479789f2a123 0x22fc83788dea127) (w 0xbc43f8509591aa 0x6bc103817ca12f 0x153c84a50998356 0x427602281aaa137))))))) (q (q (q (q (q (q (w 0x427e19987891731 0x3d3a769c3691da5 0x7443f850a18dea 0x1c443af50a3829a) (w 0x1e1437750a58ea2 0xa0c72c50a78c22 0x1cda854c8cd122a 0x73c0be50ab8e2e)) (q (w 0x4264799814d035a 0x42be3ed9098a15b 0x1d82858c40b0b15 0x3d42859c71b0baa) (w 0xd247e682b902de 0x121437a84cd0872 0x3e8479981aaa16b 0x1e847a887cd02e2))) (q (q (w 0x6ac79981aca16f 0x42ee00b8d74a173 0xd2449685d50571 0x1e647a888310aa6) (w 0x41ac1c550bd8872 0x31d485fccb920d7 0x22cc83788bca183 0xa62861c8ab1176)) (q (w 0x431e09f90c58632 0x43264b2843b131d 0x1002865c7a10fe1 0x15342a787132072) (w 0x433e2058d74a19b 0x434618b81450531 0x22bc3b284ef207d 0x421281fc7a12066)))) (q (q (q (w 0x28d416b50d38c16 0x1d341cd86cd134a 0x432286ac6e30f12 0x43264b28af3042a) (w 0x16c1c290092065 0x32e486081250202 0x31d4200881d0f5a 0x1e14832888ea1af)) (q (w 0x142c852874d0c36 0x22243aa84850946 0x419637a875f0e22 0x22040c582832075) (w 0xd04832834913f2 0x10ec1e08f6f111a 0x33c44886e721ae 0x131c02184a30826))) (q (q (w 0x12941d2891d0dea 0xc7c848503b890a 0x40ec38990c920cb 0x131c43f888318ea) (w 0x128c25284130dea 0x4ec0d4503b890a 0x128c28a903aa123 0x41bc440503b890a)) (q (w 0x29b286cc0d121af 0x436e382867306ee 0x1e9420083c1111a 0x1dec4bb89f921b2) (w 0x1bd426380430dce 0x1dfc78850dd890a 0x43865508890a1bf 0x21fc444889321ba))))) (q (q (q (q (w 0xe94209850b123a 0x128c252903b0a2a 0x66c55f503b890a 0x91c60b86611df2) (w 0x182c23d83eea1c7 0x439e3c28912a1cb 0x1c14332856713e1 0x197413e87e4a1d3)) (q (w 0x3be42f486c10276 0x18ec44750eb8b42 0x10c421d868b080e 0x204c8758f511d52) (w 0x220406887990f42 0x1c4439182d90c36 0x266c84f8893099e 0x22443c483bd0666))) (q (q (w 0x10c37a887f1112 0x131c48e909f8b52 0x43b61d284850dea 0x128c285903b1542) (w 0x1b0281dc485094a 0x13bc7a783c70ba2 0x49402d43ff87fe 0x2d441e090c1215a)) (q (w 0x20443e787ad07fe 0x201c407880d0fa2 0x104c6ba83a90146 0xffe37a84c70086) (w 0x104c1ff80d11ae9 0x121437a84c70086 0x184435643ff923a 0x429a856c6350fa3)))) (q (q (q (w 0x91c434888f08fa 0x840d7822d048a 0x222444883ff002e 0x17540be43ff9116) (w 0x10040f587db0352 0x8ec18f843b0e6e 0x25946fc8713039e 0x31d41ff85132192)) (q (w 0x1bd426380430826 0x6ba0bec91d090a 0x43744478021048e 0x1c8428a90bb1abe) (w 0x142c44890d90ef6 0x1bd426380430826 0x222443f891d090a 0x5f60be88931116))) (q (q (w 0x5f21ffc559080d 0x121425184a51542 0x17ac0998a3482fb 0x2abc3af888d0c9e) (w 0x2634321888f03ba 0x1b543888725099e 0xccc4cd87890d9a 0x121437a84c7077e)) (q (w 0x848038f9c946b 0x259421d8b51002e 0x142c51a88910a26 0x1bd426380430826) (w 0x222c43f891d090a 0x224c4aa90e0a00f 0x22240be8883200e 0x128c28584a510fe)))))) (q (q (q (q (q (w 0x33d42f2417d890a 0x401e15a86c099eb 0x22e43bd87211abd 0x22cc45d88bd116a) (w 0x174c8578822a14f 0x1e8c06a50af8356 0x43660a681a88f47 0x6aa870c30f2155)) (q (w 0x42ec0b88d750042 0x43c640683a8a1df 0x1e241cf50f38f9a 0x40ec0be50f58666) (w 0x40ee3d2903e82fb 0x40fe1e0816d131d 0x438a848d0910fc1 0x8bc40e8f9d10ae))) (q (q (w 0x21041778e6ea1c7 0x1ad40cd85b69cdf 0xe0413e82f90576 0x1b0287bccb906fe) (w 0x16b43f2838505de 0x6bc0b482b7056a 0x402431890f7035a 0x1eec00180d4a013)) (q (w 0x14342098f0116a2 0x41c600b9070a1ef 0x21fc44883bd1125 0x128c28e817ca1f3) (w 0x2c844e2417d890a 0x63c2f350fba09a 0x1c4464a82d0a1fb 0xd7c0ee4c958d9a)))) (q (q (q (w 0x440616890ff86b2 0x133c637861b0b79 0x3ef60608fbc8b7b 0x352a647c013191d) (w 0x131c021809f0182 0x5f448e84852207 0x1bd488151058dea 0x6ba881c91d090a)) (q (w 0x3ef2883c013003a 0x27c1a487650876 0x247424284c70086 0x220c88291098dea) (w 0x1e8c65c510582fa 0x352c021809f220e 0x222486e88928f47 0x4ec1e08822a1bb))) (q (q (w 0x6a43608fbd0fc2 0xd1c15982b71082 0x3fc24283830686 0x1e942948515020a) (w 0x27c06087a10f36 0x142c86e42b38086 0x247406085270a2a 0x5f488285291122)) (q (w 0x1e242de888a8707 0x43761998889146a 0x4416219843b0d15 0x127c28580b721b9) (w 0x5f41c185291122 0x38b406a50dd851e 0x31d48608cb901fa 0x352a860c09f1106))))) (q (q (q (q (w 0x1bd4263910b8086 0x100438c90eaa21b 0x6ac1d185b31ea2 0x1f343d284a12172) (w 0x5c47a850eb8f42 0x1e643d990c0a21f 0x128400f809f0f42 0x1214263804321ba)) (q (w 0x1bd4147817d123a 0xca410a87e0a183 0x2b044b28af3180e 0x4436242910c9583) (w 0x30a44405111923a 0x28d484f888a9853 0x7c37a84c7123a 0x5f424290dd0942))) (q (q (w 0x222439790c1051e 0x427e11887e0946b 0x43ac15d805b04fa 0x443c3cc87ab0f36) (w 0xe6c1a0835b03be 0x3c408d50eb845a 0x9d414282870576 0x443c0d481370556)) (q (w 0x101c218856521d6 0x4cc51a85370a5e 0x7c06788890f12 0x131c02190dd0942) (w 0x247404f84850dea 0x430461483330dce 0x46e147817d016e 0x46c37a8ac11121)))) (q (q (q (w 0x131c00f80430f36 0x1bd448e809f0942 0x4374147817d090a 0x4e418b82988237) (w 0x6bc1bd86b2946b 0x5c01082970532 0x40ec13d8dda9583 0x12942098a351582)) (q (w 0x3fae0628feaa183 0x28d42098ac12075 0x10c3d14ac1894a 0x3d423d1cc75013e) (w 0x128421d903b803e 0xd247e691090eca 0x5f4456809f0f46 0x1bd426380430236))) (q (q (w 0xa623d1c91d090a 0x100286ec13903c6 0x1d943b1843b0e32 0x169430385c6a1d7) (w 0x2d42884c6e30742 0x3d3e1e086511e9e 0x236c7a7910911b1 0x376c37a88d71cb6)) (q (w 0xa5409b813f0612 0x131c888827b052e 0x1294209850b0dea 0x35d2884c4850946) (w 0x3444b39113827e 0x247437a84c70086 0x121425184a50826 0x442486088d4a22b)))))))) (q (q (q (q (q (q (q (w 0x24742638043222a 0x430624284a30dea 0x1f54884caaf2131 0x81c72d87e111b6) (w 0x1ae413c830903c6 0x6bc0d588d511ae 0x2b044b382970532 0xc09e83a5002e)) (q (w 0x128c252850b2182 0x247424284c70086 0x30c3d14ac18dea 0x21fa3d1c7a31582) (w 0x7b4318411b8236 0x2b0609f88430532 0x222c86a86e318d9 0x4fc18483610266))) (q (q (w 0x33c13d8297052a 0x1f4c8844c6d8f12 0x81c72d87dd111e 0x1ae413c830903c6) (w 0xa640d781ab1116 0x4f41d28017052e 0x10c4408c6d2222 0x129448e86f5098e)) (q (w 0x1f4e24284a30a16 0x31b64b3813d2229 0x3d9a3e9c0c30fa6 0x43060d780918122) (w 0x435613b81390b95 0x1e8a884c26f0735 0x43523d1c11b0fa6 0x1e8c44447d3827e)))) (q (q (q (w 0x144c18990c88f47 0x131c13d82951122 0x128c25284130dea 0x145481f50c9890a) (w 0x43743f087d52132 0x6bc13c90d5840e 0x4f400b82970356 0x247437a84c70086)) (q (w 0x121425184a50826 0xa5c09c90c8a1bb 0x3fac86e911104f6 0x247424284c70086) (w 0x1ec02a50c98dea 0x43240618c6ca1bb 0x21fa08dc7a30236 0x10ec40e47a39852))) (q (q (w 0x1ae4359875f212e 0x3aa45ce846298db 0x49c219840b1aea 0x206c41784a10b02) (w 0x10c3d2851d14be 0x27c24286f5098e 0x3e2a417d103123a 0x42440e823f10ae)) (q (w 0x1d8c875843b0e36 0xadc0b885190eca 0x6ac2508bb1181e 0x4c00f801d220e) (w 0x24740be9103105e 0x46c37a8485098e 0x1c6c1758762905f 0x121450e882ea193))))) (q (q (q (q (w 0x1694743411b8236 0x2422417c6050cca 0x444646388f920de 0x444e209813d2225) (w 0x14540d4903f20bd 0x1ccc31887e10466 0x213c6ba88431fa2 0x129420987a50f36)) (q (w 0x1bd426380430946 0x1af414c891d090a 0x6ba318c29704f2 0x18c400b81ab21aa) (w 0x104c889829704f2 0x131c02184a3094a 0x18c648e84850dea 0x1c7c82fc8270d81))) (q (q (w 0x2d44403880d0782 0x2d1428a83110752 0x9ec14b8295027e 0x129420986310006) (w 0x121437a84c70946 0xb5a318c11b02fa 0x8cc3f0471f8e12 0x144c41050d5847e)) (q (w 0x8f484f51138a4a 0x18d430885c4a13f 0x81c7b381aaa22b 0x445e3cd87e1213e) (w 0x429a7ffc3131ffd 0xe0e08d850b0706 0x429e38b83150e75 0x2f2a048c0910359)))) (q (q (q (w 0x27c6a54bcb8476 0x18c68818630a233 0x446e0d481690fc1 0x128c25284131ae9) (w 0x13bc177883ca23b 0x31409e896689df 0x121477e911ca23f 0x84c03c5121a23e)) (q (w 0x128420a873ca247 0x44963cd91131e5a 0x34c06880c32241 0x240c2b38b54a243) (w 0x42a893c909120a 0x42dc0748f67024a 0x12846ba83fb07fa 0x1ef424286f50566))) (q (q (w 0x44a606980d10f36 0x3d0a895d0f91105 0x44b645988b70e0a 0x247489090ed1105) (w 0x19842f450ed8c62 0x44be3d288591ea2 0x44c615d82f50d81 0x44ce13e819b0b5a)) (q (w 0x22248768f1d1121 0x16cc07c873aa1db 0x5c484981a90e2a 0x44d637a84c71ea2) (w 0x16cc0b490a70fc1 0x44de0d781ad0276 0x15c44690d3111d 0x127489a83c1226e)))))) (q (q (q (q (q (w 0x1bd426383bf097e 0x247406980d10f36 0x14a425083a1187e 0x312489750d3890a) (w 0x3064447512f9ea2 0x4b408551359126 0x105c0f39128a26f 0xd0c6ba81a90fc2)) (q (w 0x41cc25082b7068e 0x1e6c24286f50566 0x131c89580d301a2 0xace48e84850dea) (w 0x42dc25083fb1ae9 0x9141238f670706 0xacc06980d106f2 0x1bd4263912102fa))) (q (q (w 0x46c318891d090a 0xaec179810a8567 0x22484f827d1e26 0x3d4485b81711ece) (w 0x127c6ba83fb082e 0xacc89540898f36 0x18c408d891d2242 0x32dc38a80f88567)) (q (w 0x436207cc529090a 0x418c89281710652 0x12846ba808907f6 0x44840be82b30a52) (w 0x206c24286f5098e 0x3443d087cd0f4a 0x226318891d01a6 0xadc1a383432121)))) (q (q (q (w 0x2243cd912b20e6 0x34c08d912102fa 0xace318891d01a2 0x1a143f091331df1) (w 0x44bc2f48c49047e 0x4022179c79b1ea2 0xd0c186838701e6 0x9141238cb91ece)) (q (w 0x43b43d2884f0f42 0x2241d182f30862 0x131c08d912102fa 0x34406984850dea) (w 0xace1598631123a 0x41407f8f732255 0x5f43d082b30942 0x34c242811b2242))) (q (q (w 0xace318891d01a2 0x10ec219868f21a5 0x34406987a50802 0x131c69b80f9123a) (w 0x1cd21c1c4850dea 0x402615d8c498d72 0x445c0b482090b66 0x435484f8cb91836)) (q (w 0x12846038383187a 0x1e8404482b30a52 0x5f406980d10f36 0x247424286f52242) (w 0x44840be80c10c62 0x3f72044c631123a 0x236a159cd752176 0x2a0c0444383a22a))))) (q (q (q (q (w 0x3f7628e80888c63 0x4246021801f2231 0x42dc2c181271ecd 0x42446ba83fb0816) (w 0x1284263801f0086 0x121437a891d013e 0x3f74318817d0112 0x3d9c1798fa08b07)) (q (w 0x160409384331d52 0x1e9440d91030b0a 0x46c7ee84a1074a 0x5f404f85830112) (w 0x1bd426380430c62 0x2e52044c91d090a 0x232c321870906da 0x1b8c3908d5f0e92))) (q (q (w 0x1dec3bc88fc8237 0x1504888811b02fb 0x32e2179c8910a16 0xbcc251458384f2) (w 0x160c14b42f3890a 0xc000813d0566 0x287417942b396a2 0x3fd459842f3890a)) (q (w 0x396c3c286318612 0x18c44c64fdd8c6a 0x207415946318c6a 0x244c7ee89010a8e) (w 0xe8417989151212 0x1294278850b0826 0x2642159c4850946 0x1b3c5a589f105f6)))) (q (q (q (w 0x184488a85c103f2 0x1c8457f86350dc6 0x22406182b285e7 0x3f7601f909c8567) (w 0x1334020803b0355 0x30c8634fdd9fba 0x160c1c242b38566 0x207481983191bb6)) (q (w 0x129451a84130b07 0x153424280c30946 0xace15980890a9e 0x224484ec6311115) (w 0x244a85bc3a118ee 0x42dc48889050236 0x121425184a50a16 0x42de0618c770a82))) (q (q (w 0x434e3c2878711a9 0xe84448888f213a 0x30c25184a50a16 0x427624290b70a92) (w 0x2b04425c79b1095 0xa5c63283a504f6 0x30c09f84a3094a 0xacc84e813f1fba)) (q (w 0xace24286f50112 0x20c42bd85830aa5 0x104c5d487f50d22 0x128c25284f1146a) (w 0x1a422c1c24720ce 0x2d44560c40b082a 0x42de86b8892a13b 0x22424280c30b05))))))) (q (q (q (q (q (q (w 0xd8c5ef45838566 0x231c46b90d78e12 0x4364371874ca1b3 0x2e4c2ec50d98e42) (w 0x4e435e827b04f2 0xa6414a88c9027a 0xc2438487050c9e 0x224c86c8bdf0ee6)) (q (w 0x22442a09095177a 0x1e2448050d98a16 0x440e84a877d21db 0x245446e878311fd) (w 0x121425190d92206 0x1df43bd88d4a1b3 0x440c87688dea207 0x436606190d8a1db))) (q (q (w 0x4362881cc2d117d 0x22424286f5143a 0x253c04750d98b06 0x2cbc32c80170036) (w 0x11f47a28b5110d2 0x2224099859908aa 0x15342a486810a82 0x2222890c8830a9e)) (q (w 0x104c89088830f12 0x121425184a50a16 0x436404485490b06 0xace44880c30566) (w 0xe94744827b0f49 0x128c2528843052e 0x10e47dd4583827e 0xa5c2c183a504f6)))) (q (q (q (w 0x30c09f8485094a 0x1bd4159813f1fba 0x292159c089090a 0x3ec88e858381a2) (w 0x9dc14a8ea7223e 0xafa7ddc4850946 0x235a86cc4c5221e 0x19947d443838706)) (q (w 0xacc0618fbaa21f 0x3bde09f8ef69f77 0x1772159c2b31f76 0x19947cc4fbb82da) (w 0x1dc27ccc7050b4a 0x1332890c70906c6 0x10043db843901aa 0x3142428e93000e))) (q (q (w 0x2d141595125817a 0x5c42ee42b3890a 0x154c85984cca253 0x20c43d986f501aa) (w 0x20743ec90990fea 0x3d1412850b38356 0x13341c3808d0baa 0x43dc2bd857d129e)) (q (w 0x7440e982ed2166 0x425c0d581af2132 0x8400b801b0fe2 0x1fb440383a90006) (w 0x1bd440e87f30fb2 0x128c252841309e2 0x1f5c84c401b890a 0x352c3db8021002e))))) (q (q (q (q (w 0x13342eb80a301aa 0x1bd400d8439087a 0x6e24284a50d7a 0x3f7487887cd2145) (w 0x104c00d80050002 0x121437a84a3094a 0x3c9200dc2b30112 0x46c449408d8826)) (q (w 0x5f487389008237 0x444471b811b8236 0x23421a843d1122 0xe2a046c50b0a82) (w 0x49483541d3a0d2 0x40cc64f47b7848a 0x133411d8cb90baa 0x35484c81af0356))) (q (q (w 0x1f640018021002e 0x1d5c328905e8faf 0x1ecc3eb8b508fdb 0x2342a7881d0fea) (w 0x104c04484f10dea 0x23624284a3094a 0xec02090f32171 0x1f5e0008439099a)) (q (w 0x2d424a7c00116a2 0x129427884a30826 0x266c4444f45890a 0x220c43f86c10e22) (w 0x5c06a84cd215e 0x1ecc7a280030042 0x1bd4209894f0fea 0x129427884a30a16)))) (q (q (q (w 0x253c0468891090a 0x129427884a30826 0x121404482b30036 0x43e484d401b8dea) (w 0x23400d854f1122 0x12942788413129e 0x22424286f50946 0x444200dca810566)) (q (w 0x3fc1c6408d8236 0x234123811b820a 0x3c7a046c50b0a82 0xe840be888f05e6) (w 0x3c7e44988912186 0x1c14464907f1ae9 0x2ec8398341157a 0x1c84444877b20de))) (q (q (w 0x91c4498ac1003e 0x121404684a11e3e 0x4482046c8910a82 0x22f445588ad0e42) (w 0x3c7e61488829583 0x224404690ed1582 0x4272046c0b70a82 0x46c2504f45a20e)) (q (w 0x2d4208dc2471e8a 0x1b542e0505f803e 0x18d46af861120d3 0xe84373888b111e) (w 0x19bc36a8da2a0d7 0x184423d86a30b82 0x222c44784070c6a 0xe84373906b0a5e)))))) (q (q (q (q (q (w 0x15342a7905f0812 0x1e144474da39112 0x368e6d1906b9112 0x21a283fc0bb1f79) (w 0x4c4184838d048a 0x223c7888e5b0246 0x1214250850b1116 0x368c83585411112)) (q (w 0x121408d887f011a 0x236046854f0a9a 0x23405b8f1f10fd 0x6c15980891122) (w 0x15ec7a284a0811b 0x193c45c8e37048e 0x2f7c3bb8779115a 0x1c843848375185a))) (q (q (w 0x150424288bd1156 0x46e2a185490a8e 0x417c2bdc40b209d 0x368e24f85430a8e) (w 0x368c72dc51d0941 0x2dc08d8f1f090a 0x22b43be8ac08237 0x46c4484ac1917a)) (q (w 0xacc044801b011a 0x1c143398f0a8037 0x242c08dc9f9011b 0x1d240ff91271abe) (w 0x368e37387210e9a 0x368c47c8d5f11f9 0x17026d1c72102fa 0x169431a8f118c0a)))) (q (q (q (w 0x368c484890f1226 0x91c8334f1f8dce 0x10e421e91291e3e 0x2eb278fcf250a82) (w 0x423465c4bad81a2 0x5c0d7823b048e 0x100442b87a50042 0x153c37a894f103a)) (q (w 0x3c7c1a48fcd175a 0x236278fc3a10dea 0x1b9c4aa89770236 0x255446a411b9126) (w 0x10f4894811b1202 0x46e2a08f250872 0x3d1613f8fb31759 0x1d2446b863511b5))) (q (q (w 0x13327d9c6e7133a 0x5c0d583c7056a 0x3d1436087a50042 0x413e2a78485104e) (w 0x1e9401080170355 0x434c447506b9e5e 0x6bc11f8fb39f66 0x1e947a98021002e)) (q (w 0x413c7a287110e36 0x41ac0b48171104e 0x20743fa84011026 0x46c2a78485129e) (w 0x13c437a887f1e3e 0x128c25284130a16 0x42e208dc891090a 0x413e0b78f1f807e))))) (q (q (q (q (w 0x34c0b78f1f0999 0x58278fc7c70f32 0xacc43f508d8c86 0x426e1238690a133) (w 0x204484ec171078d 0x1f3c403904f20d6 0x41f61fe907d0752 0x1dca851c01f0dea)) (q (w 0x176c32786bd18b6 0x35d2857c1712252 0x428c266809f01a6 0x22424286f507fa) (w 0x1332851c01f0566 0x140688f2f213a 0x20c441a8f1f102e 0x121437a90a30aa6))) (q (q (w 0x427600f82b30112 0x1f5c266809f1ae9 0x4274851c3fb0872 0x46c24286f5003e) (w 0x427604482b30036 0x13ac21c85271e49 0x20c40608f1ea167 0x133404f84eb0aa6)) (q (w 0x121437a84a12166 0x368c44950d38236 0x10d421e91291c6e 0x128428590b321a6) (w 0x150424286f5213a 0x426404482b30036 0xd245d690b49b47 0x8ec84750998dea)))) (q (q (q (w 0x1e6c3d09073045e 0x214484c80d320ee 0x2eb4242801f1e3e 0x41de7e686f50692) (w 0x1284082c1052079 0x46c242834920ee 0x41de83e8552a07b 0x179a847cf1f1062)) (q (w 0xff41d4509d8c0e 0x1e94418880f0aa6 0x133404f80d31e3e 0x40f46d18890a167) (w 0x368e04482b30036 0x7c05d8485211d 0x428c00f84852166 0x3c4281ec01f090a))) (q (q (w 0x22e43718f118b4a 0x250e45a88b71286 0x30e484f81e11835 0x413c831827d0f92) (w 0x204c81d8ea71fba 0x423e00f84851e3e 0x209c851c819078d 0x121484780051e8a)) (q (w 0x4352859c4c50a9e 0x413c831827d0f92 0x40ec85ac8131d4e 0x434e00f84851e3e) (w 0x435440e86270d19 0xd34413881f0fc2 0x2eb47a281690eba 0x121485990d31e5e)))))))))) (q (q (q (q (q (w 0x46c81e854f0a9a 0x255489646278dea 0x224c39090ed1106 0x368c81e84a10a16) (w 0x1bd404482b30236 0x12140cc872f0036 0x2b2c21c8fbc9e8b 0x3d140b890af1e5e)) (q (w 0x43b4449903d0942 0x368c2a086f5090a 0xacc397801b0236 0x3ef27a2c1990112) (w 0x1bd4266809f01a6 0x3d142a782b30236 0x1cbc00d84a10112 0x300a7dec4850332))) (q (q (w 0x20643f288250e36 0xf1c61c823f1026 0x3d4281ec001220e 0x40f681e8f1f216a) (w 0x197c36082b11259 0x3ecc41288570e22 0x6ac61c88131032 0x4c00e9107078e)) (q (w 0x7843f04fb38002 0x418c13e87c91872 0x204c7538fdd209e 0x40f47d98f1f1ea2) (w 0x142c7a2854f0dea 0x3ef426284850942 0x1cbc00d811b1b46 0x2ec0cc80890566)))) (q (q (q (w 0x1cbc00d82b30236 0xacc43f81990112 0x9f486a4fb38332 0x1fb634586910fda) (w 0x3d9c0d08c21213d 0x78c89b41a18f36 0x1c6c17b9117213e 0x68485c82b50d82)) (q (w 0x1c3df879b1e66 0x7ba610c7950f8a 0x1e43f290c101fa 0x1d6c15d8169033a) (w 0x6763d086c10e36 0x6a409b8c4d0705 0x31363738275056a 0x1e4085808f0259))) (q (q (w 0x6b42e5816903ce 0x67438d82f7035e 0x1fb46108c4d0d82 0x10042058415082e) (w 0x1e9424f83a1016e 0x1c3df87a10f36 0x1fb203cc01f013e 0x250c200840b082a)) (q (w 0x1ebc3e1882300f2 0x3c7c3d2879b0f42 0x189c266809f01a6 0x12147d983a1003e) (w 0xacc00d811b0dea 0x153c2a6872f1b46 0x1e60cc80891e8a 0x436415d875d2251))))) (q (q (q (q (w 0xe0c19982ab04ea 0x6843f681a9026e 0x1b9c200840b082a 0x153405b8da3090a) (w 0x41ac1d08f450a9e 0x1f1485c87a10f36 0x1bd47978acb0f2a 0x46c00f807902e2)) (q (w 0x1cbc00d80890566 0x664159887f0332 0x4b683f84a0811f 0x1e40b88acb011e) (w 0x121408d8f450a9e 0x6c15980890dea 0x44c203cc1990e5e 0x3134360408f84fa))) (q (q (w 0x3d9c047883d213e 0x1e6c3d2872f2172 0x6ba0cec7950f8a 0x42c0938f6704a2) (w 0xbdc0e882ef029a 0x5a415a86c1107a 0x1efc3d2872f033a 0x1e3ca87c5000e)) (q (w 0x1a2c348820b0cc5 0x102c20a8417000e 0x40ec4118401099a 0x150c2a485470f4a) (w 0xe8405b808900f2 0x3c7c42887eb093e 0xacc397801b003e 0x1e37a84850332)))) (q (q (w 0x34c26690d3211d 0xacc37a8485000e 0x1e42a3872f0036 0x22da003c1990112) (w 0x67645688bd1da6 0x200c0d0cc5d0d81 0xf1c409881b104a 0x3cbc5d684cd02d2)) (q (w 0x1c00280d10142 0xacc37a8485033a 0x151c397801b0a82 0x66404480790a92) (w 0xf 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,42038944989866738624131243335523573781),(5,1040455223477985427),(13,415985333737669000999305920553),(17,62871669684270893737582734),(25,108312298430598),(60,76468395463805372021252137),(68,6198574434810541547561),(70,9408979015306290380975),(71,4353872999242873102374),(72,141570757892725433503970415326413419757572),(124,4612109406825978961941),(130,51131653275669),(131,633901773896676258801437016076),(132,224854020571180),(141,168797335985209355352089722337923185319956),(150,3136315830585585213446),(190,1157565308946219104),(206,76472749255711231345950772),(208,6450118250518058720444866258944046),(220,833265998501306502),(233,14905541204448215695392),(234,4648863265240792809516),(263,531454995955310607),(276,131957436235919),(298,7674633757517434462344),(308,9408947495606859604113),(320,15089697890763104739346),(337,846777897163456660),(342,633901773084789919550507647136),(345,6198574430962116370473),(348,34088551759894),(352,105007051751446),(358,855785096552431766),(362,9076653869361651949718),(377,77380661434357071298150596),(379,155039394127890),(385,9076897086833086128283),(386,563017031214342189),(413,138551351550132),(415,9445746397715198877729),(427,9002857885317668872356),(429,12953575596),(430,140200686117036),(438,140200551833772),(478,140204712665269),(511,1148541615004565708),(512,224306412503116),(518,4612235519711716900941),(531,108313439215748),(572,123709689569425),(602,990910679573102740),(606,531458844581601302),(612,51682885550102),(615,1153060608667254972),(618,999917878962077846),(621,123709488226454),(631,15053110685878018875453),(632,52232909922324),(635,127008023158934),(701,436899746557763649),(705,26297162090371741957390355),(707,1004356049392238624),(721,213861857525859),(734,5192923322692562900758818080989252),(735,5192923329947630627136762545610900),(738,1062977070777794724),(754,1071984270166769830),(756,495452590638030889),(792,633901773564567414845756317716),(841,596759340850327303037004316812),(847,140202699604172),(848,999917878961954963),(857,69825297104947),(887,77380587593332633129058480),(911,9408695262138332397718),(935,9408812373322977894598),(937,35667149065308140458000406),(946,69826371108926),(947,9408947495606255362220),(953,1153061708313116862),(954,113260906021007),(970,213856219611140),(971,53332018872340),(972,216055242866692),(973,218254266122244),(974,9445602263833815408807),(975,213858904293420),(976,222652312633348),(977,1139516818529370164),(978,224851335888900),(979,7748447747163028619411),(982,3350793),(986,3252503),(987,1819524072808456209),(988,139104663273524),(989,3350807),(992,3318043),(995,3219749),(996,3252517),(997,3285285),(999,3350821),(1000,9445818463007228428464),(1001,2576009637333004807194080471728132),(1002,3252519),(1003,1315885540795222867401556191796951071764848647),(1005,3350823),(1006,216057927548972),(1007,14646976032994075500562),(1008,217707194990636),(1009,14757656497436332810258),(1010,222105241501740),(1011,9408695262688423854230),(1012,167679415926828),(1015,3350833),(1016,14905230450026009223186),(1017,213861052039244),(1018,216060075294796),(1019,220458121805900),(1020,3187007),(1025,3350847),(1026,9445872477612233072813),(1028,3219781),(1029,3252549),(1030,3318085),(1032,3187015),(1034,3252551),(1035,3285319),(1036,3318087),(1038,222657145061452),(1039,218259904036963),(1040,217709342736460),(1042,216060880781411),(1043,222108194734179),(1046,3318097),(1047,1148550411634647238),(1051,3318111),(1052,8523251547150365327510),(1054,15053110685878018850874),(1055,14499708363666732302394),(1056,14905536733288342437946),(1057,3984965149811403989012),(1058,604183958513249628683049336892),(1061,200662080077828),(1062,2990417),(1066,567041827846159126976353247292),(1069,3984965149812410720297),(1070,3837377668281373466665),(1071,117111210000518),(1072,1139534415078260870),(1073,1085493419378909320),(1074,8892362091552226476165),(1075,35737685065760),(1101,5192841602931646757680385245216808),(1111,69827176415294),(1163,463924093772251215),(1164,1080990366620786742),(1165,572025880072405054),(1166,51682885672982),(1167,67626139820100),(1168,563009333223923780),(1169,69825297276990),(1170,8523332619641111781512),(1171,1071984270166614182),(1172,572024230469492798),(1173,1153061708313116883),(1174,4686004479955556556822),(1175,15101321420),(1176,51682885394454),(1177,9445881522748330311893),(1178,50583374045204),(1179,9408852906269715611798),(1180,69827377725500),(1181,73751411787513494880026761),(1182,972894631594729605),(1183,119859049816219),(1184,8707854063986484609088),(1186,1134995625105686592),(1187,4353927054535982620742),(1188,9408979022452780179644),(1189,77077913186856835860447374),(1190,192970331111500),(1191,1315885540795222874830707695464215449885286407),(1192,9408979022454189686972),(1193,8117382613242311508032),(1194,1148557007965921461),(1195,9408979012007419617453),(1196,140200551858348),(1197,508967237945262128),(1198,1148519072331514006),(1199,1148519072331612310),(1200,101709120978984),(1201,9076843046387410722982),(1202,572025880072536158),(1203,30240126828564),(1204,572022031244836947),(1205,101716972797992),(1206,9003024536647971258573),(1207,572025880072536126),(1208,9445881522748867313852),(1209,122060287959175),(1210,572024229194113079),(1211,9408979022453115945148),(1212,1026943867390058592),(1213,69827176546366),(1214,837769048171552933),(1215,9113790554088039424148),(1216,387322213545590788),(1217,106115355779241),(1218,990910679573176468),(1219,77380144655277889508679840),(1220,105007722922016),(1221,42041906573270440252408935167459459104),(1222,9445872508951536042172),(1223,3320765255823988736044),(1224,1148550412171165868),(1225,77078356160951919358492861),(1226,9002970478057333629075),(1227,77380144655278989490192553),(1228,118210855846020),(1229,9335178524913699397813),(1230,9445872513898734166197),(1231,47834460618772),(1232,1148541612990840974),(1233,8560329705973257527462),(1234,77380587606836832189685934),(1235,1044953874564694152),(1236,572025879736934494),(1237,1108004270019068039),(1238,15301746793),(1239,16107995241),(1240,572010483352526896),(1241,100617327526020),(1242,7010591510958125162646),(1243,118210453495989),(1244,1153060607592603709),(1245,572022030372397118),(1246,77380587593335931865440464),(1247,609133602681357522099328303254),(1248,1139534415481462938),(1249,77380587521269540660576461),(1250,572019281996005438),(1251,1040432680804884615),(1252,38387748713329811161628742),(1253,572019281996062790),(1254,77380587593332631719485609),(1255,9445881518900643610814),(1256,4685909891719199383574),(1257,7932928714643804045462),(1258,8892199939422498898056),(1259,68727664812085),(1260,74357940935342691024781490),(1261,88515048603696),(1262,121508719468666),(1263,9408947493956988068030),(1264,571992890495352870),(1265,508942496047562769),(1266,1044961022799683748),(1267,73753035303673198220222501),(1268,74357940935341590908985522),(1269,45633759518740),(1270,201766424133708),(1271,33854018585810625662386222),(1272,9445881522749001547998),(1273,3320765255821304053764),(1274,2140029502323630850052),(1275,623995533130310267332200071364),(1276,139100905971886),(1277,68727664771137),(1278,75867068878839691840135316),(1279,32989040255012),(1280,178676679950412),(1281,37783101313563761207377956),(1282,572010484829143110),(1283,76473561146694288360972484),(1284,76473634987712128386293907),(1285,531458844581601318),(1286,571992890495377446),(1287,3984965149814021595204),(1288,75566866777478066511241399),(1289,604186074354943536038968729682),(1290,3837377660034230853670),(1291,100617327853740),(1292,69827377856604),(1293,50583239802933),(1294,53332018872373),(1295,423386199433461815),(1296,8855464076159572877366),(1297,633898146676441616215547707565),(1298,9445818464106941382829),(1299,77078319244940828349309135),(1300,140204578291884),(1301,563017031214440493),(1302,314474553411886587853815644209),(1303,508960090515308561),(1304,114905475416096),(1305,414377898519330836),(1306,292763115857453076),(1307,554007629043908630),(1308,74357940935341591244529842),(1309,201764276387884),(1310,563017029805252677),(1311,8560329705973257527465),(1312,81919790981188),(1313,9002857885867559002276),(1314,1040433780048076967),(1315,1076465322825826422),(1316,67623992074260),(1317,35667370430758767011749926),(1318,563009333223923732),(1319,554002134774620228),(1320,106115557138606),(1321,68725651431484),(1322,563000536661000252),(1323,9408947493954839863391),(1324,9002839869819446468756),(1325,9335097462319832473764),(1326,30829305680793252013326340),(1327,53332622876704),(1328,83019436843078),(1329,9408965512754617868478),(1330,1148553160883396798),(1331,122606351818844),(1332,121509256011858),(1333,9224227824150620070042),(1334,9445881522749001547966),(1335,8560320698775009263749),(1336,563017031214735452),(1337,1148555359906676919),(1338,68725651243059),(1339,563000534983155732),(1340,9003002017000365522965),(1341,9371909852130196578344),(1342,75566940623001156706558099),(1343,1148553160883421371),(1344,53332153114644),(1345,53332153114677),(1346,391858252256043030),(1347,46733271162933),(1348,9076811516241478590614),(1349,4649007398023202455628),(1350,1148524020133961878),(1351,292766963879641105),(1352,554007631661555782),(1353,1013430876867526816),(1354,990910679572062229),(1355,1067415241476603952),(1356,8560262142083107954821),(1357,9002984003701568995476),(1358,486445941139071012),(1359,140202833862860),(1360,68725315903508),(1361,68725315903541),(1362,9445818464106941358256),(1363,4353927054535982473286),(1364,4058752127208035762198),(1365,77380587633871627382128813),(1366,9445746396616225054880),(1367,572024230469492830),(1368,68725181661204),(1369,9076879066384309231657),(1370,9076811514592278274246),(1371,9076770979995400183955),(1372,972895730301067411),(1373,9408965501208202059959),(1374,9445881521099733999806),(1375,4353927054535982620710),(1376,76472749255711228795732020),(1377,73752887558569537844977832),(1378,828761847171096613),(1379,1144046262788087982),(1380,38387490413869084560539692),(1381,35667149065317486306836487),(1382,8781695141208258961583),(1383,9408924951217289207968),(1384,4538430527368699109446),(1385,9445746396616225038496),(1386,9445872500154570481824),(1387,9445872513900344737901),(1388,626468994951359375908892221589),(1389,9445818439364976771232),(1390,9445746394417134698656),(1391,69827377668149),(1392,563017031214735420),(1393,4612194982366663966756),(1394,972894630654935133),(1395,1153027620096901265),(1396,8781474434586324025489),(1397,9335137974922451017888),(1398,8523251547150365376687),(1399,8818075149170713051206),(1400,77378373745326616365760657),(1401,69827377741886),(1402,9408708773487305965734),(1403,4949452701291341344343972727504932),(1404,846777897163235461),(1405,9076843046387409870919),(1406,105014636109975),(1407,9445872513900143747260),(1408,9076843046387410083975),(1409,1022420481855627428),(1410,9408884439714383601799),(1411,1022418282630906004),(1412,9445818464106740195504),(1413,9408852906269715513494),(1414,1085473625753428145),(1415,131956697014313),(1416,9445818439364641202336),(1417,936845490254913671),(1418,8449437547608159715461),(1419,9076874545743393079471),(1420,9076626847213997645974),(1421,8523251547150365401238),(1422,103912372674645),(1423,8560329700476370092167),(1424,828762946816958503),(1425,4685981960860727042096),(1426,9408965512753543889007),(1427,69827377668161),(1428,69827377725505),(1429,56631627399206),(1430,344406301240456781604946178421155097722960),(1431,131951059410985),(1432,77380587570812985120686244),(1433,1071978770998018193),(1434,1148550411634352305),(1435,8892371098751481725064),(1436,9445746381770670342316),(1437,9335065929974743187604),(1438,9003096603039176081613),(1439,1148541614467588280),(1440,9445746396616224669791),(1441,139101174472878),(1442,68725181661237),(1443,9076870068535266418886),(1444,8892371098751481217159),(1445,77380661402831873436532908),(1446,1135033556780195901),(1447,77380661402821421431185430),(1448,3689754181594427990020),(1449,37783101318059662709923844),(1450,9445881516150925017260),(1451,77380144655275690485457056),(1452,633901773896676373164203933900),(1453,9445881518899099713708),(1454,9408969986663807099028),(1455,32989040254996),(1456,77076031591943567811354774),(1457,77380661380311127192035504),(1458,77380661380311127124476073),(1459,8855473082259450224692),(1460,508942496181780497),(1461,7859137233649826865285),(1462,9334876759545986842757),(1463,131956831232101),(1464,63777626210742464689619076),(1465,77380144799411771899838671),(1466,631425893449098665299034153170),(1467,9408924972110828724393),(1468,454896551270432809),(1469,77378373727311667630825632),(1470,9003002017000365129797),(1471,4612194980714644938793),(1472,75868618468384028733915198),(1473,103908211294240),(1474,9002857885867424759941),(1475,1747442840008957956),(1476,4612172464368527310884),(1477,3136320334185749331972),(1478,508960089911697440),(1479,465521072037195040879723323460),(1480,1080994217999302821),(1481,31131979875570177766735876),(1482,9445881522749001416894),(1483,1076422440597127216),(1484,633901773084911518939671339176),(1485,106115355779217),(1486,4685981958111746252841),(1487,1837530776884428881),(1488,4685896383670841393178),(1489,463926292258414633),(1490,508942496047636512),(1491,968371786755506323),(1492,37480722248671019093557292),(1493,490942942623146004),(1494,531472588946726931),(1495,36876591420795475506798642),(1496,53332421550148),(1497,69825498669088),(1498,572010485097603104),(1499,1148557009375387838),(1500,1153061709319692478),(1501,9445881522747390746814),(1502,106115690905654),(1503,9002880406064719110308),(1504,5192923331761572848961158693486764),(1505,1153060606586691772),(1506,9445872510600199241915),(1507,8191322747111268819079),(1508,140204712845505),(1509,35737148137504),(1510,3837386691973973729321),(1511,35667149065325183895003177),(1512,1153061708313116865),(1513,7969930302377627287687),(1514,77380587633871627382005948),(1515,1148536666665402575),(1516,1139529467276443853),(1517,69822679752751),(1518,4353679326865501896711),(1519,9408979023552426025150),(1520,1067415241476603984),(1521,9445881489759759892640),(1522,123617351082568498106777646),(1523,7121289989799294664864),(1524,9076667383459068944534),(1525,4169450606599095320655),(1526,1108007568553975958),(1527,140202162692279),(1528,4685981960860727042128),(1529,563012082607079492),(1530,563003285440167968),(1531,9445602261084499419296),(1532,37783101295547713162223652),(1533,175375997321260),(1534,4648867771589467684908),(1535,4648867771589669011500),(1536,1139531666433941652),(1537,4501537032622733484087),(1538,68725651243067),(1539,8389361723),(1540,9408965508355497582782),(1541,35667481111223211684913193),(1542,572024230804594735),(1543,572022030170726447),(1544,9408979022453853921468),(1545,9445818463005818880111),(1546,73751559392992931148497044),(1547,37480832969667857997201457),(1548,9408924968810079289520),(1549,33852284393686771224117264),(1550,3984965149810598518789),(1551,4132476041012858945552),(1553,127008492937429),(1554,307042983687456031321362907180),(1555,3099395315889445421062),(1556,1139516820744732726),(1557,9408979023553701462238),(1558,1153061709319749815),(1559,9408979020803647135934),(1560,1139542110049312935),(1561,9408924967160811806901),(1562,38387232159441056772317225),(1563,118209782145156),(1564,30239858483222),(1565,4353679326866038972454),(1566,68725651152941),(1567,563007134804648013),(1568,68725651284027),(1569,8892402629997193986224),(1570,1004420927289540672),(1571,4353900032388126400519),(1572,68726725247027),(1573,9408974517205159870566),(1575,486445941273698340),(1576,633901773675279406685503455420),(1577,35667149065323536439697440),(1578,77379185420048368298098742),(1579,1459212464192790532),(1580,1135029716073300092),(1581,860252403705200678),(1583,77380661380308928101482672),(1584,486445941273698372),(1585,1139516820879220900),(1586,468429892825489444),(1587,9076766462650871070886),(1588,968378385771675814),(1589,1139543212782264511),(1590,21103887990178701400275668162767642642),(1591,77380587498732848476881044),(1592,77380587498735597255950484),(1593,200664764760108),(1594,69825297129531),(1595,1157494381789184064),(1596,3837377684775725842509),(1597,9445881516150925017278),(1598,130857387729111),(1599,1148550411634622679),(1600,56631627014151),(1601,8892375587506359509128),(1602,35738289135648),(1603,9445872513900345000045),(1604,4686022498754461556768),(1605,572025876515348512),(1606,4612172464368527114300),(1607,468396903785209861),(1608,631425591586592153365460287678),(1609,60480052568102),(1610,621501517061273225124660559966),(1611,972895727079120967),(1612,68723839205408),(1613,468429892288651341),(1614,972895723387936791),(1615,572022031244574779),(1616,623995532539951399431013286036),(1617,77380661434359820882550991),(1618,454892702778335252),(1619,1085494518219399313),(1620,9408979020803512697013),(1621,68725181653069),(1622,33853944789827131569438764),(1623,15053047628335000698926),(1624,20771662115917615945649282286008549382),(1625,563003286044188704),(1626,9335137996363531780241),(1627,68725584339004),(1628,1819489987478298665),(1629,571992890025566240),(1630,74357830281905344559374511),(1631,9408979020803647135925),(1632,1148557009375109293),(1633,9445602263833748349104),(1634,2576143346645639595222488381243436),(1635,9408924972110560551062),(1636,9408947493957323702462),(1637,972895731106373767),(1638,77380661420849020725026988),(1639,9408979020803646873781),(1640,50583642480708),(1641,9445818439365111021713),(1642,1148550411634450625),(1643,4503229787092939477388713362513958),(1644,999917878961037335),(1645,42540427923887284501318277863484997820),(1646,138553499295951),(1647,9445872508951535780027),(1648,4612235515313066311749),(1649,38388006931716396070641746),(1650,557139516457641665558668968084),(1651,9076883578782177681577),(1652,77380587633869974691815598),(1653,68725987065921),(1654,633902378211985201893505482950),(1655,77380661402831873436410028),(1656,69827377766465),(1657,1824027674583752780),(1658,70126220825214540153864254),(1659,1148536114828992690),(1660,4612194982366664065072),(1661,121502545199136),(1662,132504104681649),(1663,9076798001593969074199),(1664,609136625549340423124380074134),(1665,37783101295547713162223684),(1666,119861197504711),(1667,3984965149814424215629),(1668,959366236432547972),(1669,118211795656837),(1670,68726725247067),(1671,562985690770808864),(1672,1044953874766020741),(1673,70126110225840185393381574),(1674,73752444949314404689027219),(1675,3837386668332997222436),(1676,633902378359595187678180262094),(1677,633902378470248625024578281678),(1678,7969930297429825085575),(1679,67103352950434537419497510),(1680,999917878961954951),(1681,8523395679932774531204),(1682,1148536114828992693),(1683,9445881522748665798861),(1684,7674638264415596716172),(1685,9445881521099734130863),(1686,604181540181999570305777287332),(1687,292185285143143903719556767776),(1688,1468220762757849127),(1689,33853944789819434383802372),(1690,2271899776764091374508365482336317),(1691,68726255427661),(1692,463906499438460975),(1693,4353895502396998729735),(1694,4353900032388126875727),(1695,7674638256168252850309),(1696,74355948497810652570968233),(1697,1148538315999994054),(1698,42374132388109497791028127430919815206),(1699,563017030878896181),(1700,959375034069352613),(1701,243207025469734916),(1702,53332622876737),(1703,571992890830938144),(1704,9445746397715736682656),(1705,1153045214162182304),(1706,1035950524204638342),(1707,9445881522748464226476),(1708,76473782561672966145056988),(1709,77380661434358717813727397),(1710,9335065929974743072916),(1711,9445872513900143747292),(1712,4612194982366663966780),(1713,77380144830940816776732848),(1714,37783101295547711215902773),(1715,1067410293070250052),(1716,1080989266169634856),(1717,9408979019154983493822),(1718,122602056753184),(1719,1031445275242807444),(1720,604184865318294815096062640276),(1721,51682885648406),(1722,3689691126247949647876),(1723,572019282331623472),(1724,1067422938259316784),(1725,21103888037221632335520640290787934252),(1726,9003002020299101733012),(1727,572022030170832955),(1728,609138438975003851867372839078),(1729,103912372674652),(1730,73753367372096930460377261),(1731,9003074085041173471396),(1732,9076770979996407218326),(1733,68010194880076613185478804),(1734,117110136283270),(1735,609136019573626447386241253544),(1736,797199263834407016),(1737,125908847091925),(1738,77380661294714143680905388),(1739,70125003331081981381017632),(1740,1031448024491663570),(1741,126459138875433),(1742,1035925232349929606),(1743,9445872506202488479932),(1744,9445818463007429894320),(1745,3407751853978984496719812339703849),(1746,508966138433806372),(1747,563000535318634528),(1748,69827377872958),(1749,9445818456959444770976),(1750,68725181661252),(1751,34088551882774),(1752,75566940623003906559590578),(1753,4612194980714980483113),(1754,9003002018649834406021),(1755,4501537032622733451317),(1756,53332622934081),(1757,572010484829167681),(1758,9445881516150320775343),(1759,77380661294717441678770326),(1760,47834460618805),(1761,9445818456959444811991),(1762,35737685082132),(1763,35737819324436),(1764,76473450434700800018350225),(1765,9076870068535266394319),(1766,1148545463832297679),(1767,9445881521099398504670),(1768,53330676531260),(1769,4353872999243007352887),(1770,1071984270166999255),(1771,9445881514501254799550),(1772,9445881516150522241214),(1773,46733606690866),(1774,46733606707253),(1775,1031443076219551892),(1776,8523368657784919343254),(1777,70126147096801536703266948),(1778,8449478083853298245780),(1779,1153061708313141311),(1780,1153061708312993982),(1781,1153061708514320574),(1782,1148557008569901229),(1783,1062977070777933988),(1784,1148557009711145135),(1785,118478862613607843522478096),(1786,8560050449806849876005),(1787,436884902143926289),(1788,572025878461554743),(1789,9445881507353825247377),(1790,9076798002144061571207),(1791,1080994217999245484),(1792,9076798001593970114695),(1793,76473561187228334476247204),(1794,9445746396616224137297),(1795,4686035998007800373303),(1796,567041827846159105529970335794),(1797,139102651064525),(1798,118761685901447),(1799,35738289045521),(1800,68727060570129),(1801,15101255815),(1802,572025879736934462),(1803,77380144848956864553558185),(1804,81919455436868),(1805,77380144848956864553427119),(1806,1031445275444158612),(1807,35738154827793),(1808,77380144857966262831538351),(1809,138554573168781),(1810,9224385467731911786650),(1811,1031443076219043987),(1812,9003056070092773687460),(1813,8302025743848535875744),(1814,571992890830938160),(1815,1153061706366836926),(1816,9445872495206566863053),(1817,1071984270166909094),(1818,4686004455216075153430),(1819,4169459613797343305769),(1820,562985691106394148),(1821,9445881516150992003248),(1822,9445818463007429746864),(1823,9003074085041173471445),(1824,1085493418707820751),(1825,77380144848956864486310063),(1826,8560329700476370673800),(1827,633902378027517763353822347440),(1828,563003285440184388),(1829,9076798003793396162710),(1830,1108005919353659542),(1831,9003074085041039106244),(1832,8892375602351109079176),(1833,563009333223759925),(1834,35738289086496),(1835,70126220762173494038659208),(1836,1148518522240155798),(1837,53332018872388),(1838,7932955736241568268438),(1839,1148557009375502556),(1840,13503584177088541343783),(1841,9335065929974743187652),(1842,1148557009039925461),(1843,8523224525002509721750),(1844,8302025743848535490655),(1845,9335178535360133562461),(1846,8449437548707872800916),(1847,122106156919098101251711024),(1848,553978492321488928),(1849,9002857885317668872340),(1850,1031424932129874068),(1851,562985691710398496),(1852,7969952820925654245509),(1853,1144046262788145329),(1854,8449455565305607004329),(1855,8892371076208741654664),(1856,8523251547150365376678),(1857,47834460635158),(1858,72241878047170970334658756),(1859,9408911461862038323398),(1860,1837528577726980174),(1861,38386715538020300621275180),(1862,887308094182588581),(1863,5963320608758734235036160794886150),(1864,1040457421293019305),(1865,1842018980395655174),(1866,563003285440069692),(1867,15101280465),(1868,77380587633871626241040558),(1869,6789194545579406041221),(1870,69827377766453),(1871,563017029805056045),(1872,28110661563314022130049030),(1873,124809670992077),(1874,563000534513369133),(1875,391858251249369095),(1876,1468229559052197894),(1877,70124486754712069675851909),(1878,4612194982366664163364),(1879,3006791),(1880,626473226745202394264494555204),(1881,572017632124526614),(1882,1148550411634647255),(1883,9002961468658854166676),(1884,42540427933790804778689814218281549996),(1885,9335097462319832539309),(1886,125908511531156),(1887,1148557009375518910),(1888,1256566424953634897),(1889,9335178535359059173437),(1890,626473226744648405331644784657),(1891,8560329680133324923046),(1892,1153061705090981983),(1893,9261373532570748764310),(1894,631423777755100336306609701014),(1895,1004372544080191591),(1896,68725986951200),(1898,1013431976379072662),(1899,1031430430090764457),(1900,9076843046387410346119),(1901,73753035317191154398240964),(1902,9076653871010986516646),(1903,9261364524271848161428),(1904,436900846270652449),(1905,572010485164728352),(1906,9445818456959310536864),(1907,38387748641262869798314016),(1908,114905475432480),(1909,1080994217999302833),(1910,30239925518358),(1911,34088551882790),(1912,77380587593332632860598448),(1913,53332622680085),(1914,9445881518899099844731),(1915,454910295300022313),(1916,59380540940324),(1917,563012080190726176),(1918,454893802491289620),(1919,9334921796642577686697),(1920,1837521980522930254),(1921,463926291520200745),(1922,968379483134885942),(1923,31435871794153345201283110),(1924,454892702778163205),(1925,9408979023553500029150),(1926,4353895502396998885398),(1927,7231929911395786563693),(1928,9003096605238333579460),(1929,531458295094239270),(1930,35667149065299893718212646),(1931,77078356151936474907336882),(1932,9445872508950931742893),(1933,1139534415615705294),(1934,139103322218702),(1935,534943489022271305158343104555215197716484),(1936,9445818456959444811989),(1937,1144006672785416293),(1938,4649011904371877331020),(1939,121502545084448),(1940,73752592523266994566766726),(1941,9408839397120100843670),(1942,2535548814157015163209898149330948),(1943,531472588476825619),(1944,563017029335531597),(1945,10773348927599706152964),(1946,14315123789751604518916),(1947,53332488618001),(1948,17047142519),(1949,77078245480481981489201327),(1950,9408852905719624155286),(1951,869295344739205270),(1952,508963937866604583),(1953,9445881521099733999809),(1955,84024698282161779601981458),(1956,999917878961578119),(1957,2292169807269803029477903456124964),(1958,1040455223679320279),(1959,21103888037224352787549651381751685124),(1960,3763487110841554223108),(1961,38386900045993434027507756),(1962,1148557008301703351),(1963,1022438075987951764),(1964,53332622811168),(1965,1035953270835454006),(1966,2271852729299684337512623165022254),(1967,9076870067985376010409),(1968,11342520336),(1969,27203967239144242988359686),(1970,8892402627796626940069),(1971,81073589989720068),(1972,161079661477892),(1973,247606143699950350403966746630),(1974,17531416839961858464342022),(1975,572017631654699070),(1976,9445872508952140120269),(1977,14905261978522136944672),(1978,73751411801025942693945478),(1979,77380144655278989490167848),(1980,35667370430758766541848598),(1981,35667370430758766541873174),(1982,8560118009301034123397),(1983,17047535735),(1984,9445800424966601416864),(1985,38387896309805347112812623),(1986,105565801316527),(1987,1783478785128718412),(1988,572010485097619518),(1989,13503521126143398363185),(1990,68725181481013),(1991,77078245480485829779841196),(1992,8117540287063663362181),(1993,1071983720276615337),(1994,563003285440184340),(1995,68723168157716),(1996,1148550411634647206),(1997,81922005590101),(1998,3763541157889266212870),(1999,463904850171043881),(2000,3837386668332997222408),(2001,222855504085979446974875844612),(2002,9003096605238199337156),(2003,309519165997544756920166334510),(2004,9445881521099197178046),(2005,8191210144476200812679),(2006,609126650398519927660924878935),(2007,4827785482278566801817606686490711),(2008,604186074354943536044875022504),(2010,81917643251765),(2011,4353854987594686193683),(2012,68723839320112),(2013,35667370430758767548555305),(2015,53330676531248),(2016,4686004471159463534630),(2017,9335065929974877429893),(2018,121501739794500),(2019,222852783929048802568889098284),(2020,53330676514864),(2021,9076653869361651949734),(2022,38387232159450402621153321),(2023,31133566525269388095316006),(2024,468429893160902701),(2025,33551012259561783922475052),(2026,31131795439656287464644612),(2027,999917878962077879),(2028,3763500621640436334596),(2029,58035449928507359390646422),(2030,35667148993257142550298631),(2031,77077913403062607148753104),(2032,161082346160172),(2033,17531343052985563626119172),(2034,68726725238869),(2035,1153061709118447799),(2036,8227819878902483312678),(2037,3136189716049103593478),(2038,279808000370424894123485380652),(2039,4612194981816908029993),(2040,69827377856572),(2041,2576175538225075449395465706487852),(2042,90713736257556),(2043,116004651442196),(2044,8302034750498370273430),(2045,810742502202318997),(2046,563003286044237904),(2047,68723436593188),(2048,4686022498754864357455),(2049,8302025743299115614368),(2050,68725584339012),(2051,36876591371245432433074199),(2052,37783285780997898615840806),(2053,3837377684775725506565),(2054,463926292795170823),(2055,572022031244599355),(2056,4501537032622733451283),(2057,572025878327074837),(2058,3837206520499544596488),(2059,143617668984422448746939432964),(2060,508942496182009897),(2061,68726725271643),(2062,68726724976693),(2063,1153061708313116735),(2064,4021845109568224796722),(2065,1153060608667254845),(2066,9076653868811761819798),(2067,27203708975711765798461486),(2068,108307734503444),(2069,62128917159968),(2070,9445746397716004733073),(2071,105007723020320),(2072,1013431976379195575),(2073,1819524072808636460),(2074,38387748713329811161399358),(2075,463926292795531271),(2076,563017029469773901),(2079,2089311044680134223620899460161575),(2080,15089679871965743341574),(2081,6161744005855139651654),(2082,68726725247041),(2083,68725181521973),(2084,53332622811201),(2085,4538430527368699109414),(2086,38387748713329811161595942),(2088,14647106637931078631428),(2089,4353900032387388465159),(2090,4353900032388126728239),(2091,35665710034617308832768041),(2092,292179843464115450011937980420),(2093,103910358917182),(2094,53332018733109),(2095,3689754181594427990037),(2096,51131653275696),(2097,98531291680769657035685929),(2098,563017030409134125),(2099,508963938873499696),(2100,9261364533069216522436),(2101,8295797713178085907367099583741958),(2102,21103786602892809174683443593027772464),(2103,140204712927415),(2104,468412297619251205),(2105,35738289045525),(2106,4353859491194313760790),(2107,17576657325142886343519248708821324027247637131010670095310852),(2108,15089828495700107870212),(2109,9408979023552627589310),(2110,88307583796793063922856492660020708091660535710687236),(2112,69521425837986203972141206),(2113,4686036009552672604239),(2114,72846340884918490786988168),(2115,807172572689305748030863581190),(2116,9408924975959052632247),(2117,1148557009375518903),(2118,76473302878739515617616004),(2120,319793510318530581),(2121,19608202248872189333364267682101248004),(2122,9334917261701163778102),(2123,14905252968024146075666),(2124,21103604038919223993110154757191942148),(2125,4169450606598088564777),(2126,9076838541688271585446),(2127,1783457341564592145),(2128,69826371084375),(2129,1824013929413140486),(2130,5132053815797784654234915712122974),(2131,68726725247035),(2132,76169005104756330836492342),(2133,68726724984891),(2134,9445872508951535943856),(2136,436899746557763616),(2139,139103321440310),(2140,722988418703555085364703068164),(2141,3689691126247949672454),(2142,160629229849684136759999341716314108510212),(2143,14905541204448014311456),(2145,6641395388264651079732),(2146,35737684967444),(2147,454899300049428500),(2148,572022030170824763),(2149,17531416866987303042596868),(2150,15053115190025522962517),(2151,3689713644246086500356),(2152,454899300049461268),(2154,1783487578738401321),(2155,1148557008100139191),(2157,1153061709319823535),(2158,7305658333200229924999),(2159,9408924968812025708704),(2160,68726725025851),(2161,11510708200813728578863174685981985821720020590598),(2162,8892371098751481725124),(2164,9445881522748665946337),(2165,123315119605163336223219774),(2167,2109625644653816218670690182774790),(2170,76472859994754359898800288),(2172,106111328813108),(2173,3732416498465690047217109010538590),(2174,74357498236005667501957255),(2175,106115691372716),(2176,74356059178275094828253334),(2177,77380661434346623453364278),(2178,508966138500735047),(2179,468400752277233669),(2180,77380144655278989489995921),(2181,319785261900906500),(2182,28412966877248267751669764),(2183,9445881521099398504638),(2184,9335079391288017813558),(2185,1783494178157273166),(2186,1139543212245418148),(2187,2109514214635295616627473402347524),(2188,243207025671061508),(2189,980479945325401194999694303268),(2190,30226281806164425760096260),(2191,382836208453361669),(2192,9445881521098123124919),(2193,1216014784571498502),(2194,19608039989595360378255292587074297862),(2196,35667370430758767548620841),(2197,69277554573364),(2202,8301904131263285936240)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x198435e82150575 0x9460b891290bb6 0x10042058f371ecd 0x22403c85430a8e) (w 0x1f1485c906b093e 0x1bd47978acb0f2a 0x6c00f81710566 0x396c00381990e5e)) (q (w 0x12143cb8079090a 0x42c4200400780f2 0xad600f87a50252 0x102c2c5837f20c5) (w 0x5bc4a784cd0572 0x3c7c40982b501a6 0x6c15986f5090a 0x2242a185470e5e))) (q (q (w 0x127c03c80070332 0x20fc36042ef803e 0x204c1e3437f904a 0x2eb4266834306fe) (w 0xbbc00280d10142 0x1cbc00d86f5090a 0x1e42a185490a8e 0xbbe00381990112)) (q (w 0x21041c582b10d81 0x396a158cdd31972 0xbbe03c848505de 0x209c7b982b120d5) (w 0x1464780881d129e 0xbbc25184a50afa 0x6c15986f5090a 0x150c2a485470e5e)))) (q (q (q (w 0x1e400381990112 0x1284867858a8563 0xbbe647851d0252 0x128c252851921dd) (w 0x5c47978acb05de 0x6c03c80070562 0x66437a84850e5e 0x2840d08bac800f)) (q (w 0x7c83587a502d2 0x207c4a780799006 0x15242a384011f0e 0x3f42c541a18a86) (w 0x105444882b18e7a 0x68424f80070816 0xacc04486f5090a 0x105415841a18332))) (q (q (w 0x6c82f82b18816 0x2242a185470342 0x5320d0c49f0332 0x68472d42ef83d6) (w 0xbb43f141a1890a 0x1f143e585a30d82 0x13cc80d8cb705de 0x1400f801b20be)) (q (w 0x22415987d71fba 0xbbe37a84850332 0x28440385a30d81 0x417c2798f2d0752) (w 0x6c04486f5090a 0xdfe177801f0332 0xbbc1bf911920e9 0x1bd40cc801f0112))))) (q (q (q (q (w 0xec85c42ef890a 0x418c266804106ff 0x13321c1cfdd1e66 0xe0c88c8417878e) (w 0x20c441a87c7102e 0xff420a8a190aa6 0x1bd424282ef07f6 0x66400d82b30112)) (q (w 0x2202177c01f093e 0x68417745a385b2 0x664242801b1b5a 0x253c83e84cc85df) (w 0x22437a848501a6 0x172e6ba81990566 0x2ec2e587d71ae9 0x22415986f5090a))) (q (q (w 0x172e00f82ef0332 0x209440b838300f1 0x20c441a883b0f8e 0x224203cc01f0aa6) (w 0xff420a80791432 0x1bd424285cb07f6 0x1c0cc82b30112 0x36b424f82ef0342)) (q (w 0x1e60038891090a 0x1cf20d0c7171805 0xac45a842ef81fa 0x66404485430a8e) (w 0x1214724801f0a36 0x4dc11681a88563 0x22421c1c2a3072a 0x1332158c0070562)))) (q (q (q (w 0x1e641e1817306fe 0x30cc447437f8f8e 0x2242a088931102 0x4cc44445cb8332) (w 0xc245c983828c4f 0x406c65b8c070c4a 0x2dc04485530b96 0x3041bf88310a52)) (q (w 0x121437a82b30176 0x6643138bbd0b46 0x1f5c88c84cc86ff 0x220a1c1c3fb0872) (w 0xe0c158807906fe 0xacc06085290942 0x121437a81990112 0xdfe0cc82b310fe))) (q (q (w 0x153c389903920bd 0x14a4250837f0a9a 0xdfe0cc8089090a 0x301c15d865506a9) (w 0x176c21e86bd04a2 0x41da128c1712252 0x1fec15882510872 0x433478f88511062)) (q (w 0x14a425080890f4a 0x2b2c0cc82b3191e 0xdfc03c81711e5e 0x1c44884850dea) (w 0x24d203ccaa1000f 0x1e5c08d42518a36 0x22424280790036 0x1e00381990566)))))) (q (q (q (q (q (w 0x35d200dc0df0599 0x32dc39e8415129e 0x30429483210942 0x22437a84850176) (w 0x1e600381990566 0x2a8208dc3470fc9 0x253c15a407980f2 0x128c250840b0176)) (q (w 0x1214094851d0b16 0x150c2a382b30dea 0x66403c8da30112 0x8c460f4007800e) (w 0xec26640798466 0x162c03c9063035a 0x263c39e816b01fa 0x40347ee813b0b66))) (q (q (w 0x150c7c388150f36 0x1e637a8c070a8e 0x18745c48ac50e79 0x3f7486586c082d7) (w 0x13cc80d85b30b56 0xc2489a88828463 0x6b439e868b045a 0x3f74020803b0b66)) (q (w 0x10f426688892232 0x8c47928439086a 0x66404482b300f2 0x1c61f80c10176) (w 0x1bd460384850942 0x28641408bae80f3 0x301c03c8713219a 0x22437a84850942)))) (q (q (q (w 0x2ec00381990566 0x1cc45d74079926a 0xa0661988808463 0x1f8203cc52900f1) (w 0x1e6c83981a9041a 0x16cc3158fdd222e 0x128439e80bb0182 0x14a41908c071542)) (q (w 0x1e400386f5090a 0xac635c873680f3 0x6841bfd1172235 0xe0e3cd85ab0c56) (w 0x1cea1bfc79b06fd 0x16dc1bf86b50652 0x1bd47ee8383214e 0x16cc80d882086ff))) (q (q (w 0xdfc3cd8089187e 0x128455880bb0182 0x1c24281990a52 0x14a439e438380f2) (w 0x24410490088b97 0x10fc2e580fd0206 0x1f840b48383086a 0x68409d80890f36)) (q (w 0xdfc2d986f50b5a 0x66455880bb0182 0x1e429484850942 0x31247534091800e) (w 0x3041bf85b30122 0x14a455884a10176 0x1e60038079090a 0x220c43f8c291121))))) (q (q (q (q (w 0x1e40cc82b30123 0xdfe24284a3016e 0x140689093082d 0x418c10487e48707) (w 0x133413e82b90276 0x3a9c0b78fdd201a 0x20541c1879b01a6 0x151c2a18f87103a)) (q (w 0x1e489543838dea 0x3d4a20bc1990566 0x9f415c813b069e 0x34c753816f1fba) (w 0x15342a788210f36 0xe941d180bb082e 0x12141bf84a30942 0x1c0cc80890dea))) (q (q (w 0x105e56088ba86ff 0x424a21fc51d06fd 0x2e8c8068c792016 0x1c37a84850b42) (w 0x1cee03c88908e63 0x101a3d7c43f1111 0x133c391842108ca 0x1ebc3c4899b0b32)) (q (w 0x142c2a0873b0666 0x10fc044862706fe 0x664159887f0332 0x39bc360437f9106) (w 0x2848718f9d0b42 0x1bd488c82b5099a 0xc34738443f903a 0x425c64247af9082)))) (q (q (q (w 0x4a43d786c10fbe 0x10fc0028fdd0b5a 0xe941d18f87103a 0x1bd424284a30942) (w 0x151c03c80070566 0x66404485430a92 0xe0a21fc51d06fe 0x121425083a50746)) (q (w 0x10fc0cc80070112 0x42dc44443838a3a 0x3e3c58b89f8887f 0x1cec1c1843e8f5f) (w 0x9743348ae8887f 0x426c4fc888f0316 0x4dc2d9888d182a 0x11844348fdd201a))) (q (q (w 0x1b9c05d87b70f36 0xde437a887f1102 0x20a440e8821074a 0x12841d1854f0fe6) (w 0x2dc21f88910a9a 0x1c242837f0946 0x22415980790706 0x1c2466640798332)) (q (w 0x91c836906084bb 0x21a40988dc9111e 0x2224293881d0f6e 0x142c1c180070a82) (w 0x2242a7807909d6 0x1cec1bf843f0332 0x193c2f4888c80f3 0x10fe5ca87730e0a))))))) (q (q (q (q (q (q (w 0x27e40ee8d5b1829 0x1dec21f837706de 0x21fc44488930dce 0x1c04485410566) (w 0x1cec03c838306f2 0xdfc24284a3016e 0x33045aa47b78332 0x10f471b88fd02fa)) (q (w 0x3f3a0becf25086a 0x17a40b8864f203e 0x1504293817c8f7f 0x22cc47d890109d6) (w 0x10fc1bb8b5a82fb 0x22343bd89570e0a 0x1cc40be887f1126 0x1cec3db850b09d6))) (q (q (w 0x1c04485410566 0x1e41c1819906fe 0xe8c7d1909882fb 0x153c2a68007074a) (w 0x5f41a48bad0112 0x1bd403c819906fe 0x128408284a4800f 0x1e40be8349000e)) (q (w 0x21f4003c48506fe 0x1cf40f3814880f3 0x2942044c61d17f2 0x1e043b98f770cda) (w 0x20843e48089111e 0xda472483a50746 0xa3c44188931122 0x1c24285470a86)))) (q (q (q (w 0x9b45fb40898a82 0xe64195898282fb 0x189c1b48783073a 0x25ac44188931112) (w 0x1e400380890567 0xe8c7538f628113 0x21fc724825104ee 0x21fa1bfc4851122)) (q (w 0x2242428891168a 0xe0e13b8ea68113 0x406c792843517d5 0x2d5c59c443f8c3a) (w 0x2d42398c78b04da 0x2d4c177473b971a 0x3c3c39e47b7803e 0x55c37583090552))) (q (q (w 0x1cea3e1c88b1bca 0x7c2a185470f6e 0x35c23dbc4851c92 0x222c0ab86130dd6) (w 0x39241d087b7111e 0x2dc03c82df090a 0x22424284a31122 0x1ede16f87c28113)) (q (w 0x22403c80070565 0x1f0e061887e8113 0x3daa044c9350112 0x18e42e247c79d4a) (w 0x22f23e5c61302a6 0xc2442247d78186 0x1f7e37582a3160e 0x1f7a044c0891105))))) (q (q (q (q (w 0xdb45a547df82ae 0x1cbc87c47e38e12 0x121425180c30fdb 0x1c9475c40898112) (w 0x20144c189a51dae 0xccc87a898704a6 0xd644c148058dce 0x2dea40fc39f0732)) (q (w 0x207c1968b431306 0x2260448882903f 0x36f2411cd2b16b5 0x20c64fc882986ee) (w 0x330441186d3054e 0x25fa41ac6e70e42 0x26443bb483b8d86 0xc1a41fc6d9050a))) (q (q (w 0x2d840ee8289021a 0x222c81b888c9083 0x3a124a1ce93108b 0x324434cc7770d32) (w 0xde43c983a1129f 0x25fe24e84bf09ce 0xe2c3cd80d31871 0x266e37a8347175a)) (q (w 0x253a560cda70fc9 0xe8441f82a70d8a 0x253e41d83790f26 0x78c753827d0211) (w 0x2eb41c583870f36 0x10044cd894f0682 0x1154205857f1f0e 0x15e42a086f5097e)))) (q (q (q (w 0x121425085430a8e 0x11fc30b83f8929f 0x162c095886900d6 0xfe2562c4a10742) (w 0xdb416781b5036e 0x11544a788810506 0xa8c41d814f158a 0x128400f83a1016e)) (q (w 0xde43c98935090a 0x127425f84e700f2 0x9dc3e341b78af2 0x21fc18d8383017a) (w 0x1c440889106fe 0x121449a85430a8e 0x1b646a08a2886ff 0x1f1e22a870912fe))) (q (q (w 0x1b545bb894310fd 0x10043e387cb12fe 0x1e4c1d084550816 0xdd4562870906f2) (w 0x150c2a3854106fe 0x1e4c49a84850942 0x12fc273807906f2 0x307a3e3c579093a)) (q (w 0xe1c1a187e50482 0x24d400f899b071a 0x1214250840b103a 0x61c4fe86988483) (w 0xe8425f82cf02fe 0x40bc384828308aa 0x15fc7c382411102 0x6dc56283090816)))))) (q (q (q (q (q (w 0x150c2a385410f8e 0x24d424284a1016e 0x1e41bc87930d02 0x15e424e84bf09ce) (w 0x9066208ac0836f 0x2074440899b1122 0x151c205857f1f0e 0x1214250801f0a86)) (q (w 0x121449a82db158a 0x127425f84e700f2 0x211489246998af2 0x25fc36a8b7710fe) (w 0xde43c985410dea 0x2d423e3c709055e 0x115420587c70b52 0x128400f85430a8e))) (q (q (w 0x24d41ba8079090a 0x15e43c9869905c2 0x139c5628379036e 0x121425f849d00f2) (w 0x6de1bc85790f26 0xad234cc99b0481 0xad6266809f01a6 0xe1a3e3c5b30295)) (q (w 0x906120838d0412 0x1a620dbc1b70111 0x207444888810252 0x7c2a185471f0e) (w 0x222a34cc4850942 0xe841d188910fbe 0xdd44e78a588fbf 0x1a6414187091b2a)))) (q (q (q (w 0x128405b85410fbe 0x6dc0448935090a 0x1ae414947df80f2 0x2243ef837e908b) (w 0x224418d873886ff 0x1dc4388894390fe 0x1f7c1bf870906ea 0xdfe0db80890a82)) (q (w 0x1214250857b0d31 0x1e22bdc089126a 0xdfc449469985b6 0x3bd21bfc57b0d32) (w 0x250c1ba81b70e12 0x15ec04485411126 0x9a444741b786fe 0x3c941908cb684d3))) (q (q (w 0x128420a904486ff 0x18546b8457b890a 0xea421f82688fbf 0x175c434888d0e0a) (w 0x201c12086b5024a 0xc843ca87a10e72 0x133404f80d31112 0x7c0448439087a)) (q (w 0x24d424286f50942 0x2240db888106fe 0x9a6044857b1126 0x42f21bfc6091c51) (w 0x9a4448443f8786 0x15ee2e9817a84d3 0xc2e18583170fc9 0x368218bc0c31175))))) (q (q (q (q (w 0x53c13182a303fe 0x223c30b877f1b2a 0x2224449888b02d6 0x150403c8e750506) (w 0x1a6449a80b7036e 0xc6c810426984d2 0x250c43f86b91ca6 0x121413480890942)) (q (w 0x1714304888c9177 0x10e421e81370bae 0xc6c792861b0526 0x222c35c86b51ca6) (w 0xe840db894310fe 0x121437a80890942 0x6de45d807904d2 0x6dc20a8e5310fd))) (q (q (w 0x9a404484850942 0x6dc2798942836f 0x1ce20dbc2690112 0x6dc4484269908a) (w 0x223c7628868836f 0xfbc1f8861700d6 0xefc094858b08aa 0xe8444987210dce)) (q (w 0x151c2a184e7056a 0xad637a84bf0af2 0x19cc30d89f912e1 0x1c144478f0b0d16) (w 0x10f44a3888d106a 0x1b9c2a08439086a 0x18843f044e78ef6 0x27e409b82050b6e)))) (q (q (q (w 0x9d413e82a70552 0x168481b86c10f36 0x22ee37386f5090a 0x19cc3388f1b1d31) (w 0x250e3828f0b172a 0x20d444788bb111a 0x139c79284e909e6 0x1c8437385410dea)) (q (w 0x22243bd801f016e 0xe8c15a80bb1126 0x6dc24e80790942 0x139e24280890946) (w 0x223c4fc8ad70d15 0x1c1478586650ce6 0x10d421e8947111a 0x1c8437385410872))) (q (q (w 0x8144fc494f8ef6 0x186c31089710fca 0x494230497f8dce 0x79c0f0810b0d22) (w 0x25fc2db814903d2 0x1e8413e882b0f8a 0x40dc360879b0f2a 0xa3c00386f50b42)) (q (w 0x2ec25083a3003e 0x2e52230c4850946 0x3d4438280450582 0x19b44fc482b911a) (w 0x7060e0893b0d56 0x9d430b847b210a 0x168423086c1111e 0x12741df84c51056)))))))) (q (q (q (q (q (q (q (w 0x1e43738541097e 0x12841d0801f016e 0x121425180bb0ef6 0x24ee37a8889129e) (w 0x250e3bd87211285 0x251c59584611cc1 0x1e6c4298943111a 0x13d449d84cd01a6)) (q (w 0x253c79284e909e6 0x22243bd80bb09ce 0x150437a849d056a 0x224c03c81b70dce) (w 0x12841d184a3003e 0x70215ac4850112 0xad444041c18dce 0xad4094873a856b))) (q (q (w 0x121425084a3003e 0x118604485430a8e 0x139e30986350b89 0x150437a843f1055) (w 0x121425084a3003e 0x6dc444877b0112 0x35d221fc4c51126 0x13a44a1888d0786)) (q (w 0x6dc2a0843f07fa 0x1284251801f1126 0x2d6a21fc889090a 0x190c2038f0b0cee) (w 0xaac3a585370da6 0x1dec39086e712ee 0x13d6320840689e7 0x1dcc36786770b92)))) (q (q (q (w 0x13cc4fc8377172a 0x1e6c419855309d2 0x1bd421f84cd01a6 0x7c05b86e70a82) (w 0x2ec44988890ef6 0xe84273888f08c2 0xad444581570942 0x220425181b700f2)) (q (w 0x212c319443f890a 0x1334345824301a6 0x10e421a843d20ce 0x223c05d843f07f6) (w 0x128400f83a109ce 0x220444581570946 0x1cbc04486f5090a 0x22615a8079036e))) (q (q (w 0x2dc7398a590f5d 0x224c3908709126a 0x1a6414180790dce 0x2260db85410112) (w 0x448c1c681030115 0x47a0dbcb690496 0x1c141b787730452 0x36fa15acb5b03ba)) (q (w 0xddc3b9443f86ee 0x154e0ab87de88c3 0x128a179c77905e5 0x22624280890f86) (w 0x1cee38283771e75 0xad23d7c64f0ee5 0x117c43442b5887e 0x1f0c49a47df8b16))))) (q (q (q (q (w 0x1de44188ca89057 0x20ce28e80889063 0x212e04485291121 0x1dec4478be10e91) (w 0x10d421e88891062 0x142c2a085271e4a 0x1b9c390808909d6 0xdfa293c8331096)) (q (w 0x3a0a425c6eb02ae 0xdb46a04853819e 0x149e293887e9277 0x7724a7c1870451) (w 0x71c4cdc25704c6 0x20cc44449cf8c2e 0x27f685b88909067 0x15e44a281332129))) (q (q (w 0x1dcc38282289583 0xda43bd89a117be 0x1dca562c8cd117e 0x1e0c79f89a1129e) (w 0x42524a7c8dd06ea 0x437c562894f21ae 0x20ca4a7c5791582 0x20ce044852913fa)) (q (w 0x229c44b90d71131 0x15ee2bd86c09583 0x1f1436085ad0295 0x160c3d28795107a) (w 0x8418880fb0646 0x14a44b38295094a 0x20cc1c182770186 0x1c37a84850a4e)))) (q (q (q (w 0xd5a044c08909d6 0x772293c6eb02ae 0x3a3a1b5c37106d6 0x22444948338b42) (w 0x94c12f88408113 0x1eda41ec363072e 0x48c567888f02d6 0x392465980b70742)) (q (w 0x44ac4b5851b04a2 0x1c242887f1106 0x35342428a1d00f2 0x13bc36042518112) (w 0x27e2277c7a50b5a 0x3dc43a586ad043e 0x1ede373863b08e6 0x1aa2420c56d0d3d))) (q (q (w 0xcbc4fc899b0cda 0x18ec3a4874b083e 0x13ba562c6e70e42 0x129414b82951e12) (w 0x604041805489df 0x4ae0958a2e9597 0x2b5e26380431fd5 0xdb2574c1f9099d)) (q (w 0xacc43f4b07944a 0xace128800700f2 0x33c440828312bd 0x257e43f8089123a) (w 0x22025a9c71509f1 0x257c43f8b618d32 0x22343bf8dce92bf 0x20840b583c1111e)))))) (q (q (q (q (q (w 0x2d7439e84151aea 0x30419080f90f36 0xde425184a1016e 0x121437a84c710fe) (w 0x159c06980d10a52 0x257c1288889123a 0x21a25aec0890566 0x48c098838d0496)) (q (w 0x255c4bb82b50612 0x223c3bd86e70ace 0xad4091810a96d3 0x3be40ef831d03d2) (w 0xbdc69c897f0fc2 0x22ec41086b90e3a 0x20d406084a10746 0x1ef424284a3016e))) (q (q (w 0x42c2a9888a8217 0x250c203888d0862 0x223c5b4852f0a6e 0xe8441a879b0f42) (w 0x128c25080b70182 0x1b9c2b38079090a 0x20c45b4410b8ef6 0x224408581e98a16)) (q (w 0x344067887f16ba 0xacc48e856701a6 0x944044895f1112 0x1ac492888c8217) (w 0x208443483c108fa 0x1cf41208415024a 0xc8407c879b0f42 0x128c25080c10742)))) (q (q (q (w 0x1bd426383bf00f2 0x34c0688529090a 0x257c1288889123a 0xfca07cc0890566) (w 0x101c23586170382 0x20c4411852f0da6 0x159c4478ac51982 0x7063bd8721077e)) (q (w 0x48c09881b710d1 0x3be4279888a836f 0x53c4b881490c36 0x10fc15a89f903be) (w 0x2234218805d036e 0x14bc29b8943080e 0x1f140e0868116d2 0x1e643ca87b10f56))) (q (q (w 0x2dc06083a10f36 0x1c24284a30942 0x21fc373856700f2 0x3e444881e90ef6) (w 0x34c06880cf10fe 0x159c24286f5098e 0x257c44482b3123a 0x17608582510112)) (q (w 0x3e623d86170d55 0xa5c27780212239 0x6de12888888217 0x8439b85b32239) (w 0xa6425286b904f6 0x128a0e0c485052a 0x172085c4a50216 0x159c4a741e99546))))) (q (q (q (q (w 0x128c28581e9019e 0x30c044891d090a 0x7a602e81b700f2 0x3443e18b450215) (w 0x7a413b8383123a 0xa3c04486f5090a 0x3fac0e0410b80ba 0x6da0e0c0430636)) (q (w 0x1bd426381c113fa 0x42c2428089123a 0x3774085408980ba 0x1a9202ec08900ba) (w 0x226306866504c6 0x224a085c3191d41 0x1954347405d80ba 0x7061418e66836f))) (q (q (w 0x7a61a382370715 0x183c73386dd147d 0x94612588668483 0x3cbc5d6820d02f5) (w 0xbde06087a48567 0x152428d90131965 0x48c517888e887f 0x17c1ca878710d2)) (q (w 0xe5c041818100aa 0x260c0ee800f06b6 0xa14143814f02aa 0x1b9c19982a70546) (w 0x220c4b5843f1122 0x1e400380b710fe 0xefc2a4891d019e 0x1e5c242805d140a)))) (q (q (q (w 0x127c571405f890a 0xa8c445813714e2 0x223c58e80b71bca 0x1c4c44486270e62) (w 0x220c02e805f00f2 0x25aa041c87f1542 0x20c21fc87f000e 0x22443c488048107)) (q (w 0x3e2277c6271112 0x13ce13686171d0a 0x1e402f808309dd 0x20e0c2801a80bf) (w 0x17e43f805f1105 0xafc3ad834f0af5 0x10fc02f44ef857a 0x1b042e8882680bf))) (q (q (w 0x432485582f10462 0x26d2118c7130ebe 0xbc619b89f906d6 0x10fe3c48133103d) (w 0x3b5c30a89830399 0x97c1ad455382ae 0xcb44c18b3884bf 0x428c3ec457b866a)) (q (w 0x844022817b82f6 0x133449682b90baa 0x1741a4854f090a 0x5ea398c6f5000e) (w 0x3f0421d85d50422 0x10c00383490eca 0x247437a8485098e 0x37c007417b80ba))))))) (q (q (q (q (q (q (w 0x1fc23d8c0d90f57 0x28642d586c10142 0x7c24f8b511882 0x12146d6881d0e26) (w 0x2a842a7854d0dea 0x174389805f2072 0x1ef606c800e8143 0x27e41b58083136a)) (q (w 0x1b9c5b68e7314b2 0x1a643f8c2831122 0x28603c80a11102 0x222c4468c811065) (w 0x2eb417b90cc900b 0x28439880d30692 0x2a8402e805f0dea 0x223c5f8888c85ef))) (q (q (w 0x18542e391150b4a 0x102c20a888b02ae 0x7c3d284010746 0x121409686e70742) (w 0x2eb42a7854d00f2 0x17406986f50692 0x17c39882f71122 0x2724446412d8142)) (q (w 0x44542cf85a5111e 0x222c0ab86150b8e 0x104c20087a5074a 0x4b449a84a50742) (w 0x34c17b88910dce 0xd245d68731098a 0x1bd402f84850142 0x1742a7854d00f2)))) (q (q (q (w 0x4b6328888e8143 0x5fc0bc89cf1926 0x2e1419789f9040a 0x2740668155004a) (w 0x220414183c70f4a 0x3aac06642f78dce 0x9040c3860f014e 0x100417b8b509047)) (q (w 0x1fd4409881d0fb2 0xbc6178852685ef 0xe94066888b014e 0x2232413c49d0022) (w 0x153417b88230786 0x13341df88810a9e 0x209c37a8485093a 0xbc440248239102))) (q (q (w 0x208c06784c51cce 0x220444882830d32 0x20743ec80070dea 0x3e6c02e854f0a9a) (w 0x2dc25289350826 0x1d5c80342f1890a 0x169444685d70bb6 0x1bac0ab85c70b3e)) (q (w 0x1e941d2888b0c2a 0x1cc45d684c501a6 0x104c20082f10692 0x2dc49a84a50742) (w 0x1bd402f84850142 0x1742a7854d00f2 0xbc632c87608143 0x32c2398c14f06d5))))) (q (q (q (q (w 0x3541a587b52226 0x10c63a871315e6 0x247437a8485098e 0x1214252809f00ba) (w 0x1a640e04757923a 0x1d5a402c881111a 0x121426389650876 0x1fc23abc6f500ba)) (q (w 0x1a6424284a5016e 0x2843ab80791102 0x127c658475780be 0x28c6364823813e) (w 0x144c7ce85d10d82 0xd2c21d8823126a 0x1c4c57989652072 0x1214263804318ea))) (q (q (w 0x17402f891d0dea 0x121484884c68ba3 0x2843ab86f5123a 0x17443f880789047) (w 0x20ce44087570142 0x20cc44088271121 0x24742e8910d00f2 0x209e5b087570142)) (q (w 0x1684360871905ed 0x223c0ab911485ef 0xf0417b8f4f1116 0x224440286990fe2) (w 0x209c00180a31102 0x33c03c8007093a 0x1bd424284c70086 0x2842e883a1123a)))) (q (q (q (w 0x17441189350826 0x17c050817b0eae 0x3a445638f5e80bf 0x17c43f40a18e1a) (w 0xe12051cdc100bf 0x220a0bdc7611f16 0x237217bc891087e 0xe122e8c78b0f0a)) (q (w 0x40cc7a98699981a 0x2a8c02f4757a1a2 0x7ac01087c6900b 0x1f1e18d87370532) (w 0xea2411c6590d19 0x1ae413c80210eae 0x1bd418c8ddb0532 0x201c40e849f00be))) (q (q (w 0x15342a784130fe6 0x258417b475780ba 0x152400387571112 0x20ac40280a300ba) (w 0x1e4440805f051e 0x3143cd91128147 0xbde25284a1017a 0x1fec11887c706a1)) (q (w 0x444c3fa881d0f92 0x1c4c81c849f0a26 0x259421d82f7042a 0x121437a84c70086) (w 0x2f406289f48463 0x24e42518e9f2192 0x259402182150462 0x1c4c579891d098e)))))) (q (q (q (q (q (w 0x17400386f5090a 0x1292118c0a300be 0x1bd4242891d15ae 0x41a217bc0a300be) (w 0x357c30986350dc6 0x42e021810a8eaf 0x121437a84c700be 0x5f23e3c0a3123a)) (q (w 0x15e448889450ba2 0x5f644182dd087e 0xd422e8c20d17c9 0x1c6c3e4c7dd0ff6) (w 0x1d7c3b28c0f03ca 0x10cc21d91050d1e 0x220c16e90fb1f3a 0x10c3e3851502fa))) (q (q (w 0x121448e80cf098e 0x8c4051805d0dea 0x222a0bec2f70826 0x1456448888f0eae) (w 0x5967be81650389 0x121437a810b098d 0x1e1c1cb410b923a 0x43ec5a188fd04da)) (q (w 0x9041b088fb136a 0x33c47f88d505ba 0xefc17b810b0a3a 0x17c48e8485098e) (w 0x174051823102fa 0x1f54410410b8dea 0x42c440417d82f2 0x28c56b891c8217)))) (q (q (q (w 0x42c24284a30dea 0xf1a03cc07900be 0x1d6c40c86c10ba6 0x13bc15f82bd0fb2) (w 0x27ca051c54f098a 0x129414b84130042 0x1f841a790ea8217 0x840f387a50f36)) (q (w 0x104c75082972192 0x1f0c0854231893e 0x153c05184cd01a2 0x17400386f50a9a) (w 0x12141c18277051e 0x3702003c05f00f2 0x287c48e80d10462 0xe0c13b86f5000e))) (q (q (w 0x1e402f805d090a 0x1e02f84851436 0xe6a02ec34d0fc1 0x388c01b405f99fa) (w 0x150459240378b8a 0x28e0a98a5a80f3 0x1aa2085c6690bc5 0x1d1c12b82318cde)) (q (w 0x15b43b9424193f2 0x13be3c28d5e85ef 0x170a2e9c65115a1 0x7723adc6350c26) (w 0xefc26847c794b6 0x39f458187c689a3 0x7240e6821913f2 0x1f665278a708f8f))))) (q (q (q (q (w 0x3a6a3e3c1570f8d 0x30344114805832e 0x20ae0f0868c904f 0x20ce73f83e919cd) (w 0xa9c151828512f9 0x22ee0ba85d8906b 0x188c7d346558caa 0x1a4421b868c924b)) (q (w 0x250e6778b5a926b 0x3c2a120c46b0481 0x2c224a2c6710e0a 0x17124a7c66d04ae) (w 0x266a4afc637075a 0x13ec29d497d86de 0x1a624e4c42912ff 0x8dc41146998696))) (q (q (w 0x286e4e5888c93fb 0x1a4250fc64f0bc9 0x1dda527c455045a 0x1712551c11f0452) (w 0x2b5e30a81590766 0x2c7636186cf0b8d 0x65a592c3431f8d 0x7340e48b5d8432)) (q (w 0x1494289898e96c3 0x2db61068bfe96d3 0x31cc3174b77857e 0x2ebe843858096f7) (w 0x2841b8c37105ad 0x11dc2ce4be5830e 0x2fc623986ac97d7 0x2fde02b83bf07e5)))) (q (q (q (w 0x27ce1e183c113e5 0x287a0bbc17713e9 0x117c3474a1f877e 0x447401084a49807) (w 0x18545824c0f852e 0x308603f8098960b 0x2f92614cfe10295 0xf0c5424be58e1a)) (q (w 0x46e1a1811a950b 0x1b8c27786d50eb5 0x30e612989a489df 0x772626c64312e1) (w 0xb5c36e82890216 0x20f262ec70d06d6 0x20f616e881f0e42 0x4cc1cf825f0731))) (q (q (w 0x1f4e09e87d284bf 0x2692542c0d31509 0x8b40d74c6d8436 0x133c30d885a98e7) (w 0x132c06790fa98f3 0x4fc2db4c818df6 0x37b41ae4c858b42 0x1dbc2278b949963)) (q (w 0x142c4d24ccd8e42 0x1c945e089a499df 0xe6c5cd825904ca 0xe741968b9a9783) (w 0x2bc61b0812f15e2 0x3506167879d1b1d 0x210a6adc2250599 0x2d6a4dcc2991372))))))))) (q (q (q (q (q (q (q (q (w 0x2e541bb89f9189a 0x313633385e496b7 0x9526b8c63d06b9 0x18f41b64d8f80d6) (w 0x31ac1cb4d959d7e 0x35c44b84c6b8e96 0x199c3554d719d7e 0x36fe22b85809b47)) (q (w 0x1b8c2e0908d0b8d 0xecc0af85c69b83 0x374e33384069b93 0x99c57f86a50e46) (w 0x17041d68e8d066a 0x1b8c2d286350b86 0x17fc300888b111e 0xe6a6f2c5ed10fa))) (q (q (w 0x2734334835b1686 0x2224313847b01f2 0x26926f6c26d1506 0x6f4129837f14d2) (w 0xa520dec6e30736 0x189c0de83090f86 0x258413b835b1506 0x16940518199090a)) (q (w 0x37b444785fb1116 0x17b4446828f1bca 0x15ec12f41bd800e 0x37940de8a831112) (w 0x6f6003828f111a 0x128c5d78e931035 0x101a12fc6f5090a 0x1c8c67e83ad1c7a)))) (q (q (q (w 0x1b8c701457b8b82 0x29a65878d689037 0x267c1d08ff50b8d 0x37b64c181ca9ad3) (w 0x2bfc66f86d50af5 0x24222bdc6350dc6 0x18044894e039e46 0x19cc6b54e239152)) (q (w 0x23f42fd88f89ad7 0x38f633985e29c53 0x15ec730c5ff1115 0x2252733c5ed10fa) (w 0x1a737c8b50bfe 0x18044474e679cce 0x180444a4e7190fa 0x399c7384e7d9172))) (q (q (w 0x19a43524e67800e 0x39f45a1863519fa 0x399c19683331cde 0x399e0de80070bda) (w 0x2672737c51d1dc5 0x77420387250a5e 0x3e44e686670cd2 0x39bc444847b1de2)) (q (w 0x21fc13689870246 0x399c0de80070bda 0x260c52281c4930f 0x169476b81570146) (w 0x21fc4b589af0147 0x6f44c381990bda 0x21fa4c3c0071cce 0x6f44c38e678666))))) (q (q (q (q (w 0x27244b84987911a 0x6f44c3912a9393 0xb7c05141bd8e5e 0x261e50e88fc8147) (w 0x27c06080431fb1 0x128c502891d0b02 0x247628e8549090a 0x1df4711878911fa)) (q (w 0x247444f4e6f8f0e 0x39f43008e6e9cfb 0x1e1c3be8e230f12 0x228c300890a9cdf) (w 0x6f473780069cfb 0xecc0ac837e9cdf 0x2224541887e9cff 0x28c0de87891d1b))) (q (q (w 0x39bc0de8787135e 0x160a051c0070bda 0x128c607829501f6 0x3a9c13b84850186) (w 0x28c44640fb84ee 0x223c2bd888a8147 0x160e00385ed037b 0x17c42c18787111d)) (q (w 0x160e05180070bea 0x18d46d08a831111 0x21f4447888b1306 0x160c19680070bda) (w 0x1c2f885f50bf2 0x160c199887f0146 0x1e244c388b8981f 0x1c2fa8c0f0f0e)))) (q (q (q (w 0x28c24285830666 0x142c36a8a128147 0x1b8c31a898d15fe 0x261e1e585e48b07) (w 0x61c77f90ff1d01 0x35aa509c2df0506 0x303e5a1833506ba 0xfc22bdc6110af5)) (q (w 0xb7421f4d6b80ae 0x39be77f90fe887f 0x17a747c47b2159 0x30e41cd4e9b86b6) (w 0x259c2d8899e9873 0x19a407c4e9f800e 0xb740bf816481f3 0x24142fa890282cb))) (q (q (w 0x3aae28586309d43 0x220a75cccdf19f9 0xf2c62640a38146 0x22631e8088989b) (w 0x1c140ee8a451c79 0x281e1d68a069c7b 0x119c6d14ed3880e 0x3bc64208dce9b47)) (q (w 0x772429c85305ad 0x32f42678ef58c7a 0x3bfe3a686d50e4a 0x1a92780c36f03b9) (w 0x372a787c63d03e6 0x8643524dcb8cce 0x313e2f98c4e9e37 0x3c6a78fc66f0d45)))))) (q (q (q (q (q (w 0x7c42e14f1b844a 0x59c50f4f239f62 0x1d7c1a28ac89e4b 0xdbc4ac4f2d8ec6) (w 0x1c9465e81dc92b3 0x18146c34f338daa 0x3cee50e88f89b0f 0x164a7a2c67b14d9)) (q (w 0x8741394f4f8aca 0x20e27afc09b012a 0x11642c44f6386d6 0x3dde3d0830a9ee3) (w 0x30b27c3c5411859 0x15b42034f8b9082 0x3e8e3e982929f37 0x3d127d3c42116b1))) (q (q (w 0x142c74c4f45999a 0x3ef617d83389f67 0xdc27d3cfa70e91 0x2ba452d43718316) (w 0x8dc1854a5b8c86 0x3f1e3388a7295d3 0xa4a7e7c6531fd9 0x1c341b84fd98272)) (q (w 0x2cc283849a86e3 0x2ce1448a11060e 0x3d32017c02f084d 0x15a4795442789c6) (w 0x141e1418b6a8937 0x7025b5c4df1f85 0x18444af41c185b6 0x31363058c4c92bf)))) (q (q (q (w 0x3d0a651c77b1945 0x1c0c7974f2b8f06 0x3d0e37889649e5f 0x1d6a5d6c7031759) (w 0x1bf471a475b8dc6 0x37263758dc89c6b 0x32f2747c7851d1d 0x182c6e54cbd8e1a)) (q (w 0x32fe2b98cbe9b97 0x3e82612c1e51849 0x1c247c74f4d8bf2 0x34063858d009f1f) (w 0x44a24dfc70f137d 0x1be48004fa18e02 0x154e16f85529f87 0x1952562c7791589))) (q (q (w 0xb7440f46558e02 0x253e3bf894e903f 0x6a2794c6ed1e51 0x1bf47e04fe18bfe) (w 0x3fb638190529f83 0x1fc241fc6d3107d 0x1be482647f185b6 0x3c560ba8f149feb)) (q (w 0xaca64ac6d91929 0x17cc6424005800a 0x20f63be883c8567 0x24b2120c7850481) (w 0x1be4796492d8de2 0x35ee37d8d7a990b 0x3e3201fc03f2175 0x1c0478a4f2d864e))))) (q (q (q (q (w 0x1638180049e2b 0x3a620b5c5fb02d5 0x33a2046cb95011a 0x1c841bb8f8d86de) (w 0x22242b38b5aa003 0x2d060918b4096b7 0x401e2ad852f0b25 0x3bd2809cf690291)) (q (w 0x3bd63a684cf0e4a 0xe7a80fc3411f3d 0xb5a775c74b1dd6 0x1dca810c6cd0db2) (w 0x25f63358e3b12fa 0x19f2817c6d50ea1 0x2b2c1fb85e5088e 0x1561e9818900aa))) (q (q (w 0x142c1d090690ea1 0x28945998270888f 0x3d42138c3cb1b46 0x1a32565c6570ca2) (w 0x3abc32f503783da 0x436c7c68ebe8cbf 0x25c2757c7790e42 0x17dc0d44bd597aa)) (q (w 0x28ee51d8662a077 0x31346d182190321 0x13ec3b9503d8c16 0x1edc352853b0436) (w 0x19b46af86350c22 0x1de43908aff13f2 0x411606188b68f6f 0x352a826c3bf1ad5)))) (q (q (q (w 0x2aa655485dd0082 0x72a6c7c47f1b1d 0xcbc4fc899b02fe 0x20d20e5c6e71ce6) (w 0x17c44514e7393f2 0x128a827cd9b1142 0x17b4242899f088e 0x17e447d4447800e)) (q (w 0x17e4446489f913e 0x227a830c87d20a7 0x398443e50679b76 0x17d42fc88a4a0d3) (w 0xefc10d8852a0db 0x62c33485e50d56 0x214e38680070bda 0x243a83ad069000d))) (q (q (w 0x292283bc8a90bf2 0x1d7c3b28feb06fa 0x10c219843b0b12 0x12142a484cb140a) (w 0x14347ce4a498dea 0x132c021825f0a32 0x281452486f5090a 0x1d9212fc4850a92)) (q (w 0x15245028fc11e4a 0xe843eb899e8a1b 0x169400385ed0b82 0x3b4a524c6e30c6a) (w 0x3b4e2d286e31b96 0x1c8c792cdcb080d 0x1b8c758507d8d9a 0x19b43514eb18c6a))))))) (q (q (q (q (q (q (w 0x1edc57f847b13f2 0x41fe31a87210ef2 0x17b406183191ad1 0x156c2cb4d69800e) (w 0x119471550858a5e 0x421e1a4850c9c57 0x17b47918b631491 0x169431a86e3000e)) (q (w 0x3ccc7584b63a0ea 0x17041d08ebb13f2 0x32f438686350dc6 0x1de45b14f238b4a) (w 0x2402524d0751492 0xe845248e5b0f6e 0x121424e85a50b82 0x18d437180070bda))) (q (q (w 0x10c86747b7a0ea 0x132c2638581013e 0x7c1d082f30a82 0x397c28584a30942) (w 0x12143db889f20ee 0x41d42d480070dea 0x1b343918ed28f6f 0xe846c381f91d62)) (q (w 0x18d437185a50b82 0x121400385ed20ea 0x24762e6891c913f 0x2314524c3490209) (w 0xe844cf84a1123a 0x3ec479187b70b82 0x18d437185a5113e 0x1c2f680a320ea)))) (q (q (q (w 0x1b74168489f890a 0x227c833491d8d9e 0x1ede05187b7000e 0x14dc44fc66b080d) (w 0x11ec72f86a30a5e 0x1e1431a85ed20ee 0x35642978dd296c7 0xeb423d907d0d46)) (q (w 0x17b45b185a50b82 0x41d431a86e3000e 0x3ec25b1c7b70f0a 0x396e2d28d8703f2) (w 0xd0409182fd0239 0xe141c681dd089e 0x7cc10f867f08a2 0x11ec74786a3045a))) (q (q (w 0x18d437185ed1cb6 0x396e18487550f0a 0x27e423d8e1b1d1d 0x1e145b185831cb6) (w 0x121483a86350f6e 0x160e00380a30bda 0x16943718d690145 0x1214843825e8f6f)) (q (w 0x3a12fc0070bda 0x160c7384b6387a6 0x2a0c45e4583800e 0x2a0e84589012116) (w 0x1de475f808906d9 0x233c3eb8e9e8113 0x38f26b4c909117a 0x15b470dc99b1446))))) (q (q (q (q (w 0x19946e7836f1d0e 0x35a439087791d7e 0x2a0c2c180070bda 0x77431e8b649c7b) (w 0x3afc6f8836f1336 0x2a0c2c18d690ef2 0x3a0a4cdce3d0d9e 0x317451f80cf077e)) (q (w 0x2a0e00385ed030e 0x2a0c18486c71dfd 0x142c46782990e1a 0x267c2518e9f0b62) (w 0x22f423d89cd0fae 0x1c2f684851212 0x43a44cd87850b06 0x243a3ebc99b0f0a))) (q (q (w 0x408a4cdc9090be2 0x16c420382990c76 0x267c251850b1e76 0x333415780071fd6) (w 0x10c2b6870906ea 0x30b42a084cb098e 0x16c637a84850ef2 0x22d645a85f1116d)) (q (w 0x17c446490451d3d 0x3cec00388b516cb 0x22d44cd84850b62 0x23ea2d8c0070fae) (w 0x2d94003497992f2 0x2d9407d911096cb 0x15e44cd848520de 0x1c3eb88b50b62)))) (q (q (q (w 0x173412f888881f7 0xb5c1a087648b63 0x179c2f286dd0c9e 0x281426583bf019e) (w 0x22cc3ebc5490e1a 0x1c2f686f5090a 0x16ea2d8c5b1030e 0x1ad41d184a11d12)) (q (w 0x3dbc3b082910802 0x84471690a10eca 0x3147498a5d17b6 0x283474f8383175a) (w 0x121412f88c50692 0x22ca12fc6f50b9a 0x231a1c1c8ab210e 0xe0c12f88f9210e))) (q (q (w 0x16c400385ed090a 0x28c07d85830332 0x101c17e850881f7 0x214c31d81dd125e) (w 0x1b7436d8eff1ab2 0x3c745418f330d8e 0x61c23d8c4d139a 0x160c00385ed0e1a)) (q (w 0x3a7a07dc0fb0f0a 0x21fc07d88810f86 0x17c444640fb9116 0x222c00380fb04bf) (w 0x281488584ca81f7 0x1ab217ec549210e 0xe0e1c6822d1462 0xe8414c813709cd)))))) (q (q (q (q (q (w 0x121422384a50612 0x111e31a86e30b06 0x111a2d8c5cf098d 0x3ee43f80fb0186) (w 0x101a223c0891125 0x2b146ab844f0a02 0x3c5c6608779199e 0x39ca280c5a71336)) (q (w 0x3abc07d45bb8dce 0x97c44548539126 0x214e003885304bf 0x214c459cdbb1111) (w 0x37c444948538146 0xe843678eb113f2 0x55c3ad86d509ce 0x160c42980fb090a))) (q (q (w 0x160a273c0a31166 0x1b9c2804447888e 0x1c07d84470506 0x3ecc25144478b06) (w 0x3a0c1df8ce71702 0x1e1437386f5090a 0x704067870d09ce 0x61c1418e810682)) (q (w 0x14062c180fb05b6 0xefc05b8ce70b75 0x1c340678e830a02 0x160c07d82db0382) (w 0x2f140ee4447888e 0x97a280c6e713f2 0x3e2223c007088e 0x3c6407cc50104ae)))) (q (q (q (w 0x160c24284a30a16 0x214e273878501f6 0x1c846e78ac5153d 0x41ca459c7851126) (w 0x14dc2038da3045a 0x273407c87850a5e 0x22cc440834908f6 0x160c00385ed10a6)) (q (w 0x28c273878501f6 0x3e6003825f088e 0x1b5457f8241080d 0x13bc3ad852f0a6e) (w 0x139c3c280f902ae 0x3a8207cc58301f6 0x1b1c3a640fb96de 0x3e44d742418daa))) (q (q (w 0x89c0504447800e 0x22e42fa88b68143 0x25dc05082d689cf 0xa6414b830904ea) (w 0xe84285837f026e 0x3e4242899f0946 0x61c3868f930dc6 0x3a441df8e83019e)) (q (w 0x3a343e184470b06 0x1d544d98be48143 0x2848618e7f07a6 0x3a441df8e83019e) (w 0x1b8c07c85830e5e 0xabc7468579088e 0xdfe07c888e8143 0xdfc277c5f51119))))) (q (q (q (q (w 0x28600380a106ff 0x1d6e43f87b7088d 0x1d6c2738ddd1231 0x28c05080f9000e) (w 0x284814884a8143 0x2202273c583088e 0x22223adc0b71cea 0xe8424284a10a3a)) (q (w 0x160c05084471096 0x13be277888e8f6f 0x3e607c87b7000e 0x12140518a490941) (w 0x139c3ad884b0742 0x28e2c184470142 0x224c3bd870516b5 0x3e405185790dc6))) (q (q (w 0x1c1bf84470142 0x28e09f89b88143 0x207475484ed098d 0xc46ae40f99032) (w 0xebc4f284e51b82 0x101a1bfc5a50c0e 0x4372223c5310a72 0xd8c66644e780c2)) (q (w 0x15042a4819c89db 0x152486b8892833b 0x49c43445838a82 0x25223dbcaf10eb7) (w 0x19a43554853981e 0x22d601884b49167 0x269248cc3bb14de 0x244a497c39b04b2)))) (q (q (q (w 0x182c77f49a59f0e 0x152464a49b38e1a 0x1c8455589329373 0x1e945cf4a498dca) (w 0x3d44502848b1507 0x2a7e2a4858908ae 0x1c9450884a907dd 0x2e6c2d283af0c0e)) (q (w 0x2aae372839b1782 0x16045d7848b173d 0x63c1e984e6958b 0x2bc613a82d689cf) (w 0x15242648acb1d65 0x1d240ff8f6296b7 0x4fc4454b658e9a 0x7e414c8d8716df))) (q (q (w 0x2e0631e87510612 0x1d9411784371989 0x20e41a0838b1376 0x2d943c886811702) (w 0x16142c48f590a16 0x1bd444985491372 0x28444286e50af2 0x29224dcc883146a)) (q (w 0x373c1b6854119f6 0x219a5b2c7211d7e 0x2d945c0c88f048e 0x2d96050888510fa) (w 0x2d965b287791701 0x4a4441887d1372 0x10ec7e949b99106 0x1324759848b1246)))))))) (q (q (q (q (q (q (w 0x152463a8f590996 0x2d944494b818dea 0x33c094887d1702 0x220c1738a351372) (w 0x2bc24dcc87d10fe 0x2d0c14a90ff0316 0x28d63868309066a 0xb5c321818b03b9)) (q (w 0x1d8c42183411116 0x1c44392861b1ce2 0x1d3426789b30db2 0x4292578c70d10fa) (w 0x2a7a5b2c61b0d06 0x4435f827b1fba 0x181c4f38dc1052e 0x210c44585a5075e))) (q (q (w 0x1e1c738888f16ca 0x142c429889315e2 0x221437285850b12 0x21f44dc8a350b06) (w 0x21fc05085cd0dea 0x21a41b09108975f 0x2aaa5e2c123024e 0x117c1e5886906c2)) (q (w 0x14e42c0840708aa 0x1bd4578850b0a62 0x223c09185830dca 0x2844428a35178a) (w 0x2bc627684469557 0x1c3455588931292 0x28d405088850dca 0x6ac2d28b6e9557)))) (q (q (q (w 0x264007805714fa 0xb440b383931a7e 0x139c08c893f05ae 0x117c434807f06c2) (w 0x14e42c0840708aa 0x1c34285873f0a62 0x160c05088850dca 0x4663c3888f0246)) (q (w 0x210c14c8b651dc1 0x3f746a54393827e 0x4435f827b09cf 0x181c4f38dc1052e) (w 0x1b9443e887f075e 0x222c2d280a1110a 0x223c44981190726 0x2aac3c3877d1ce2))) (q (q (w 0x21fc0678a35175e 0x1bd443e88850dca 0x22044dc85830142 0x248c8648fd28233) (w 0x10cc42988931d66 0x16147ac85890a16 0x122c05088850dca 0xb1c84e43938996)) (q (w 0x169438687b71556 0x193c30385e08e7f 0x1cfc3be88931d66 0x4fc44585a50726) (w 0xefc14b82950272 0x160c08c84c91262 0x21f4440870d1372 0x32ea08cc6f510fe))))) (q (q (q (q (w 0x2ba41c54393845e 0x210a39fd033070e 0x181c4f2493f8bfe 0x31b41cf49b98b4a) (w 0xdfc445439f8732 0xc241bfc299027e 0x2841bf888493cf 0x21f443f81191112)) (q (w 0xdfe43f88830632 0x112422086270b31 0x101c0c586750bd6 0x222c321864103ba) (w 0x1c943918e711086 0x9043a689b30c36 0x1c3443e887f1b3e 0x222429a86e50f12))) (q (q (w 0xdfc4f380a1110a 0x21f444088851112 0x466050811910fe 0xa621bfc21b03b9) (w 0x45479049e79bea 0x36d45b14a359dca 0x1b7436f828b147e 0x2aae1219032947f)) (q (w 0x2ba62d2815914dd 0x193c2f289271f59 0x1adc491875f0682 0x1f5e38685490fae) (w 0xb141b581511cad 0x2d8e06f80d9001e 0x317416b8a471e1d 0xc743f24a478e1a)))) (q (q (q (w 0x2aac1c64b6f861a 0x122c5d04aab870e 0xc8c3f24ba18a9a 0x33c79f4baf8622) (w 0x20f6607883c978b 0x2f7c5f2c5391081 0x233c5de870510a6 0x2f6436b8d5897bf)) (q (w 0x159c0464bd98c76 0x23639087050ef6 0x1cfc55581cf0615 0x1cfe3728bde8617) (w 0x1525efc6bf1b89 0x15630780df00c6 0x16541fb854109a1 0x494434847d00d6))) (q (q (w 0x48c29a86f517be 0x28444284e50c1e 0x4dc7b081c689a3 0xe3414c822d0496) (w 0x183c44781870632 0x46443f84d11102 0xd0451a82d697bf 0xc242728a3f070e)) (q (w 0x2f7c3c2860d1dfe 0x1b9444081870e1a 0x134405088850a6a 0x1346441811910fe) (w 0x398c20380331c49 0x178c36a86db1d46 0x38ac02a867d10c2 0x183c2728a3f06e2)))))) (q (q (q (q (w 0x1b940c3870d0246 0x33c05088850a6a 0xd0472a40558eaa 0x183c2728a3f05ae) (w 0x22040c3870d00aa 0x14d443f86e50232 0x15606780a1110a 0xa5413a86b9148d)) (q (w 0x183477f83090dea 0x61c38680550f0a 0x21fc37281191102 0x33c05088850a6a) (w 0x28d614482d680ab 0x25dc524833906da 0x33c02a88930ef6 0x61c386853509a2))) (q (q (w 0x221437281191102 0x1f5a02ac8830142 0xa52268c1870c1e 0x279c1c64a3f84f2) (w 0x3b14434806b0632 0x1c843728187135e 0x183c4408089111e 0x279e53e800e8113)) (q (w 0x1c342d28ae9160a 0x4a40448a478c1e 0x220426888930e42 0x1bd405088850dca) (w 0x1bd426840899112 0x220c02a808889a3 0x3a0202ac87f0232 0x193c1a085eb0dba)))) (q (q (q (w 0x13247598923077e 0x160c044c70d0996 0x1bd40c3843f1112 0x2f1441e889305ba) (w 0x464440818700aa 0x46623e83f880ab 0x21fc02a8dc71105 0x222c7848a5c887f)) (q (w 0x1d8432180410422 0xd6c50582bd175a 0x1c440cc8c390682 0xe7c3a684cf05c6) (w 0x1c0c5af86270612 0x22143728277055e 0x101a1cfc87f0142 0x189c6a9908515aa))) (w 0x224a52ec7890af2 0x1e2429a8853073e 0x221437285cd0af2 0xe7e21f80550142))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,10847144930335655264275),(3,6980034645),(5,1040455223477985427),(13,855785096552431751),(17,62871669684270893737582734),(23,13221855373),(25,108312298430598),(27,5111761501465224958596606862622853),(31,3689691127350883926025),(42,9335092931772841115668),(46,14610393298168948572204),(47,77380144655278989490208928),(60,9408965512751395758175),(65,855785096552456327),(68,4685692235692474026296764409765910),(70,9408979022453518639324),(71,4353872999242873102374),(72,666600918867165236),(80,16979255381),(81,633901772789241148365995319316),(89,41543324348218522390642658449754120375),(124,67294560863512778165330033480385003526),(125,131956832239721),(130,51131653275669),(131,633901773896676258801437016076),(132,224854020571180),(133,74357830281905344559308966),(140,8560302678877800636552),(141,1819489987813892140),(149,508960090515578897),(150,131949919068263),(178,4706083587042524787242653369860265),(181,55617266090229096805867612),(187,255033179546521786635035754500),(189,60814756975272601977334515503026651196),(190,222852783928999253625931096070),(206,626452065303857769845063417908),(208,4612217497064990793783),(219,4169432591649823129647),(220,833265998501306502),(222,77380587552778793253732452),(224,1040432131384615062),(229,5132046386947294934277022154915976),(233,14905541204448215695392),(234,4648863265240792809516),(244,508942495712141344),(263,531454995955310607),(276,131957436235919),(280,77380144848943670346776751),(288,1153060608063275196),(296,508942495577800721),(298,7674633757517434462344),(302,9445881521098123042988),(303,15436906601),(308,563000534983155748),(312,348489191548201966848150176520917306687656),(320,9408924967160811790390),(337,846777897163456660),(342,633901773084789919550507647136),(344,68726724984883),(345,486445391383273513),(346,77380661375799826956157078),(348,34088551759894),(352,105007051751446),(358,855785096552431766),(362,9076653869361651949718),(375,563009333223497749),(376,4686022498755535159343),(377,9408979020804116955332),(379,1153061708313092286),(382,38552297428853440719303766499781656580),(385,9076897086833086128283),(386,563017031214342189),(389,14905541230836763238432),(395,1135006070466060309),(413,138551351550132),(415,9445746397715198877729),(427,9002857885317668872356),(429,12953575596),(430,140200686117036),(437,12819292332),(438,140200551833772),(440,1040432131183337622),(447,105015844151468),(449,5192893616968946265236065999093792),(457,571992889958408224),(463,9335092956518094135316),(478,140204712665269),(511,1148541615004565708),(512,224306412503116),(518,4612235519711716900941),(523,67102024384000181699788852),(531,127008694296791),(543,9335092938376152277012),(547,139103053717710),(560,1153061708313116847),(572,123709689569425),(589,1148538315932745878),(602,990910679573102740),(606,531458844581601302),(612,51682885550102),(615,1153060608667254972),(616,8523220013702877814871),(618,999917878962077846),(621,123709488226454),(627,19608222523852640706446539721904635908),(630,77380661434359818600587447),(631,16108011625),(632,52232909922324),(633,42540184495352216104079571086353113257),(634,1139541013222342862),(635,127008023158934),(640,9445872497403442348204),(643,959367338091946117),(646,574473998380409084108373213239),(650,77379369905527143403487332),(659,1031427681043259561),(681,1031430429688012936),(701,9445872508951535820988),(705,9334921796636939903063),(707,1004356049392238624),(721,106115288703030),(728,35667407328750516205969490),(733,9334881263145949929620),(734,5192923322692562900758818080989252),(735,5192923329947630627136762545610900),(738,1062977070777794724),(741,68726725189692),(744,123617351082568498106777639),(745,38387933203293494263472198),(754,1071984270166769830),(756,495452590638030889),(787,12953329760),(792,633901773564567414845756317716),(810,4169432591651031146543),(815,12064675088394053337134),(841,596759340850327303037004316812),(844,4686022498752313917487),(847,140202699604172),(848,999917878961954963),(857,69825297104947),(887,77380587593332633129058480),(911,9408695262138332397718),(920,860288146289795237),(925,1148555359436914863),(927,76473081445760184829853750),(935,9408812373322977894598),(937,35667149065308140458000406),(939,77380587593330983257538729),(941,9664471073),(946,69826371108926),(947,9408947495606255362220),(953,1153061708313116862),(954,113260906021007),(970,213856219611140),(971,53332018872340),(972,216055242866692),(973,218254266122244),(974,9445602263833815408807),(975,213858904293420),(976,222652312633348),(977,1139516818529370164),(978,224851335888900),(979,7748447747163028619411),(981,100615448576132),(982,3350793),(983,1153061707239112815),(984,12282159236),(986,3252503),(987,77380587377133459648290849),(988,139104663273524),(989,3350807),(990,100615448477828),(991,5192928275054046645277593252061225),(992,3318043),(993,12080291861),(995,76473118411300978417803400),(996,2361467000100808409132),(997,1085493417432424617),(999,3350821),(1000,9445818463007228428464),(1001,314454301432251563378183651334),(1002,3252519),(1003,574474000446755190730780319831),(1004,37783101313563761207640132),(1005,3350823),(1006,216057927548972),(1007,648580475258634272),(1008,217707194990636),(1009,9445881516150320717996),(1010,222105241501740),(1011,9408695262688423854230),(1012,167679415926828),(1014,139101173956660),(1015,3350833),(1016,824258248953725052),(1017,213861052039244),(1018,216060075294796),(1019,220458121805900),(1020,3187007),(1025,3350847),(1026,4665409825786960047547857780129925),(1028,3219781),(1029,3252549),(1030,3318085),(1032,3187015),(1034,3252551),(1035,3285319),(1036,3318087),(1037,9335137996365948010660),(1038,222657145061452),(1039,9445872482560169549984),(1040,217709342736460),(1041,4685981960860726591535),(1042,216060880781411),(1043,38387896309805347112812591),(1044,1153061708514443439),(1045,4169459615997977010213),(1046,3318097),(1047,1148550411634647238),(1048,9408979020803647176885),(1049,74357830277394045531971753),(1050,73751411801025943365296276),(1051,3318111),(1052,8523251547150365327510),(1053,1112492474403037332),(1054,9408979015304142577833),(1055,77077913330979720920457388),(1056,17114587340),(1057,3984965149811403989012),(1058,67623992074276),(1061,1040457421158785193),(1062,2990417),(1065,9408979022453518598337),(1066,567041827846159126976353247292),(1069,3984965149812410720297),(1070,3837377668281373466665),(1071,117111210000518),(1072,1139534415078260870),(1073,1085493419378909320),(1074,8892362091552226476165),(1075,35737685065760),(1101,5192841602931646757680385245216808),(1103,1148550412171428044),(1111,69827176415294),(1113,77380144830941916288123055),(1114,8117540287062857785477),(1117,35667370430758769427669039),(1163,463924093772251215),(1164,70126147164368727669645445),(1165,572025880072405054),(1166,1022421581367271574),(1167,67626139820100),(1168,563009333223923780),(1169,69825297276990),(1170,37783101318059662709833774),(1171,1071984270166614182),(1172,572024230469492798),(1173,1153061708313116883),(1174,572017629976780822),(1175,5192923329947298464133601450786961),(1176,51682885394454),(1177,9445881522748330311893),(1178,508966138500735024),(1179,9408852906269715611798),(1180,69827377725500),(1181,631423775762676315618001911977),(1182,972894631594729605),(1183,486444288650321940),(1184,8707854063986484609088),(1185,9445881518900375175340),(1186,9408979015306290381007),(1187,4353927054535982620742),(1188,9408979022452780179644),(1189,77077913186856835860447374),(1190,192970331111500),(1191,9408924971011249922217),(1192,9408979022454189686972),(1193,8117382613242311508032),(1194,1148557007965921461),(1195,9408979012007419617453),(1196,17114325164),(1197,508967237945262128),(1198,1148519072331514006),(1199,132506520756388),(1200,101709120978984),(1201,9076843046387410722982),(1202,572025880072536158),(1203,30240126828564),(1204,572022031244836947),(1205,101716972797992),(1206,9003024536647971258573),(1207,572025880072536126),(1208,9445881522748867313852),(1209,122060287959175),(1210,572024229194113079),(1211,9408979022453115945148),(1212,1035953273654026336),(1213,69827176546366),(1214,77380661380308927497494697),(1215,1008928926910283980),(1216,387322213545590788),(1217,106115355779241),(1218,990910679573176468),(1219,1071984270166843558),(1220,105007722922016),(1221,42041906573270440252408935167459459104),(1222,9445872508951536042172),(1223,3320765255823988736044),(1224,1148550412171165868),(1225,77078356160951919358492861),(1226,9002970478057333629075),(1227,77380144655278989490192553),(1228,118210855846020),(1229,1144040764491153513),(1230,9445872513898734166197),(1231,47834460618772),(1232,1148541612990840974),(1233,8560329705973257527462),(1234,77380587588802088553807967),(1235,1044953874564694152),(1236,572025879736934494),(1237,1108004270019068039),(1238,15301746793),(1239,16107995241),(1240,572010483352526896),(1241,633901773675301928532467744951),(1242,7010591510958125162646),(1243,118210453495989),(1244,127008962683044),(1245,572022030372397118),(1246,77380587593335931865440464),(1247,67103352950426848959185046),(1248,1139534415481462938),(1249,77380587521269540660576461),(1250,572019281996005438),(1251,1040432680804884615),(1252,5192928284428424283132887354212540),(1253,572019281996062790),(1254,77380587593332631719485609),(1255,8892168405978568753288),(1256,4685909891719199383574),(1257,7932928714643804045462),(1258,8892199939422498898056),(1259,68727664812085),(1260,74357940935342691024781490),(1261,88515048603696),(1262,121508719468666),(1263,9408947493956988068030),(1264,571992890495352870),(1265,508942496047562769),(1266,1044961022799683748),(1267,619044377583625475740123840644),(1268,74357940935341590908985522),(1269,45633759518740),(1270,201766424133708),(1271,33854018585810625662386222),(1272,9445881522749001547998),(1273,31133160660864922755940356),(1274,2140029502323630850052),(1275,623995533130310267332200071364),(1276,139100905971886),(1277,68727664771137),(1278,4685981960860726730799),(1279,32989040255012),(1280,178676679950412),(1281,37783101313563761207377956),(1282,572010484829143110),(1283,9335151507164830122189),(1284,76473634987712128386293907),(1285,531458844581601318),(1286,571992890495377446),(1287,3984965149814021595204),(1288,75566866777478066511241399),(1289,9335092938926110187689),(1290,3837377660034230853670),(1291,100617327853740),(1292,69827377856604),(1293,1035897740867706950),(1294,53332018872373),(1295,1044962118283944007),(1296,8855464076159572877366),(1297,633898146676441616215547707565),(1298,9445818464106941382829),(1299,77078319244940828349309135),(1300,140204578291884),(1301,563017031214440493),(1302,314474553411886587853815644209),(1303,508960090515308561),(1304,114905475416096),(1305,414377898519330836),(1306,9076653871010919268502),(1307,554007629043908630),(1308,74357940935341591244529842),(1309,38085258954455229361668140),(1310,563017029805252677),(1311,32989308690452),(1312,81919790981188),(1313,9002857885867559002276),(1314,1040433780048076967),(1315,631424986902321419914533331113),(1316,9445881522747256512685),(1317,35667370430758767011749926),(1318,563009333223923732),(1319,941349636483678312),(1320,106115557138606),(1321,68725651431484),(1322,563000536661000252),(1323,9408947493954839863391),(1324,9002839869819446468756),(1325,77380587552798587014054061),(1326,139103322177729),(1327,53332622876704),(1328,83019436843078),(1329,9408965512754617868478),(1330,1148553160883396798),(1331,122606351818844),(1332,131956697530473),(1333,9224227824150620070042),(1334,9445881522749001547966),(1335,8560320698775009263749),(1336,563017031214735452),(1337,1148555359906676919),(1338,68725651243059),(1339,563000534983155732),(1340,9003002017000365522965),(1341,9371909852130196578344),(1342,75566940623001156706558099),(1343,1148553160883421371),(1344,53332153114644),(1345,34155733477832071730741252),(1346,463918595878346759),(1347,46733271162933),(1348,9076811516241478590614),(1349,4649007398023202455628),(1350,1148524020133961878),(1351,292766963879641105),(1352,554007631661555782),(1353,1013430876867526816),(1354,990910679572062229),(1355,1067415241476603952),(1356,8560262142083107954821),(1357,9002984003701568995476),(1358,486445941139071012),(1359,2576145824943828100137532698705924),(1360,68725315903508),(1361,5172633493308612027649046307143830),(1362,9445818464106941358256),(1363,4353927054535982473286),(1364,2393596711475411624797450281304068),(1365,14905541230836763295776),(1366,9445746396616225054880),(1367,572024230469492830),(1368,68725181661204),(1369,9076879066384309231657),(1370,9076811514592278274246),(1371,9076770979995400183955),(1372,972895730301067411),(1373,9408965501208202059959),(1374,9445881521099733999806),(1375,4353927054535982620710),(1376,77077212111474248343011368),(1377,73752887558569537844977832),(1378,67797240142749505151978916912420282374),(1379,1144046262788087982),(1380,38387490413869084560539692),(1381,38387564236863727164506116),(1382,8781695141208258961583),(1383,9408924951217289207968),(1384,4538430527368699109446),(1385,9445746396616225038496),(1386,9445872500154570481824),(1387,129757741392005),(1388,626468994951359375908892221589),(1389,9445818439364976771232),(1390,9445746394417134698656),(1391,69827377668149),(1392,563017031214735420),(1393,4612194982366663966756),(1394,972894630654935133),(1395,1153027620096901265),(1397,9335137974922451017888),(1398,8523251547150365376687),(1399,8818075149170713051206),(1400,633902378470275641673936019639),(1401,69827377741886),(1402,9408708773487305965734),(1403,4949452701291341344343972727504932),(1404,846777897163235461),(1405,9076843046387409870919),(1406,105014636109975),(1407,9445872513900143747260),(1408,9076843046387410083975),(1409,1022420481855627428),(1411,633902378027517761154866208951),(1412,9445818464106740195504),(1413,9408852906269715513494),(1414,1085473625753428145),(1415,131956697014313),(1416,9445818439364641202336),(1417,936845490254913671),(1418,8449437547608159715461),(1419,9076874545743393079471),(1420,9076626847213997645974),(1421,8523251547150365401238),(1422,1112516666678870180),(1423,8560329700476370092167),(1424,828762946816958503),(1425,4685981960860727042096),(1426,27203708975713965157310508),(1427,69827377668161),(1428,69827377725505),(1429,56631627399206),(1430,344406301240456781604946178421155097722960),(1431,131951059410985),(1432,77380587570812985120686244),(1433,1071978770998018193),(1434,1148550411634352305),(1435,8892371098751481725064),(1436,9445746381770670342316),(1437,9335065929974743187604),(1438,9003096603039176081613),(1439,1148541614467588280),(1440,9445746396616224137249),(1441,139101174472878),(1442,68725181661237),(1443,9076870068535266418886),(1444,8892371098751481217159),(1445,77380661402831873436532908),(1446,1135033556780195901),(1447,77380661402821421431185430),(1448,3689754181594427990020),(1449,4612109407376003186714),(1450,9445881516150925017260),(1451,77380144655275690485457056),(1452,633901773896676373164203933900),(1453,314470925711950878661633163268),(1454,1035927981732978822),(1455,32989040254996),(1456,574473698252265855907775185030),(1457,70126220793698691430146184),(1458,42041784819391696973260031545483968593),(1459,8855473082259450224692),(1460,37782363340203724858834988),(1461,1139534415213011077),(1462,4648867771589668995111),(1463,222105711386670),(1464,63777626210742464689619076),(1465,77380144799411771899838671),(1466,631425893449098665299034153170),(1467,2555875783254519501499401249325078),(1468,454896551270432809),(1469,33853944789819433645621292),(1470,9003002017000365129797),(1471,4612194980714644938793),(1472,38386973832963680612122646),(1473,103908211294240),(1474,9002857885867424759941),(1475,1747442840008957956),(1476,4612172464368527310884),(1477,3136320334185749331972),(1478,508960089911697440),(1479,465521072037195040879723323460),(1480,1080994217999302821),(1481,31131979875570177766735876),(1482,9445881522749001416894),(1483,1076422440597127216),(1484,633901773084911518939671339176),(1485,106115355779217),(1486,4685981958111746252841),(1487,1837530776884428881),(1488,572007736318550042),(1489,463926292258414633),(1490,508942496047636512),(1491,968371786755506323),(1492,37480722248671019093557292),(1493,490942942623146004),(1494,47832917008403),(1495,222105442885678),(1496,53332421550148),(1497,69825498669088),(1498,572010485097603104),(1499,1148557009375387838),(1500,1153061709319692478),(1501,9445881522747390746814),(1502,106115690905654),(1503,9002880406064719110308),(1504,42540427918934314938566133290661838993),(1505,1153060606586691772),(1507,8191322747111268819079),(1508,140204712845505),(1509,35737148137504),(1510,3837386691973973729321),(1511,35667149065325183895003177),(1512,1153061708313116865),(1513,7969930302377627287687),(1514,77380661434362020106969276),(1515,1148536666665402575),(1516,626471413245742985883552489677),(1517,69822679752751),(1518,4353679326865501896711),(1520,1067415241476603984),(1521,9445881489759759892640),(1522,1148557008167477461),(1523,7121289989799294664864),(1524,9076667383459068944534),(1525,77380144799410672119685280),(1526,1108007568553975958),(1527,140202162692279),(1528,9445818463007429730480),(1529,563012082607079492),(1530,563003285440167968),(1531,1044949475913162761),(1532,37783101295547713162223652),(1533,175375997321260),(1534,4648867771589467684908),(1535,4648867771589669011500),(1536,1139531666433941652),(1537,4169459613798484017169),(1538,68725651243067),(1539,8389361723),(1540,9408965508355497582782),(1541,35667481111223211684913193),(1542,572024230804594735),(1543,1148557008704118973),(1544,9408979022453853921468),(1545,9445818463005818880111),(1546,73751559392992931148497044),(1547,37480832969667857997201457),(1548,9408924968810079289520),(1549,33852284393686771224117264),(1550,3984965149810598518789),(1551,4132476041012858945552),(1552,7674777876553801015432),(1553,127008492937429),(1554,37480832969660160073408558),(1555,3099395315889445421062),(1556,30225285519868054475153412),(1557,9408979023553701462238),(1558,1153061709319749815),(1559,9408979020803647135934),(1560,1139542110049312935),(1561,9408924967160811806901),(1562,38387232159441056772317225),(1563,118209782145156),(1565,4353679326866038972454),(1566,68725651152941),(1567,563007134804648013),(1568,68725651284027),(1569,8892402629997193986224),(1570,1004420927289540672),(1571,4353900032388126400519),(1572,68726725247027),(1573,9408974517205159870566),(1574,132506654990502),(1575,486445391383175204),(1576,633901773675279406685503455420),(1577,35667149065323536439697440),(1578,77379185420048368298098742),(1579,1459212464192790532),(1580,1135029716073300092),(1581,860252403705200678),(1583,77380661380308928101482672),(1584,486445941273698372),(1585,1139516820879220900),(1586,468429892825489444),(1587,9076766462650871070886),(1588,968378385771675814),(1589,5192923331761572853445514652745904),(1591,77380587498732848476881044),(1592,77380587498735597255950484),(1593,797194311400980488),(1594,69825297129531),(1595,1157494381789184064),(1596,5192923322692562553955805833895977),(1597,9445881516150925017278),(1598,130857387729111),(1599,1148550411634622679),(1600,3732416491513850012543034375987282),(1601,8892375587506359509128),(1602,314473646016437503046470606892),(1603,9445872513900345000045),(1604,4686022498754461556768),(1605,572025876515348512),(1606,4612172464368527114300),(1607,468396903785209861),(1608,631425591586592153365460287678),(1609,60480052568102),(1611,972895727079120967),(1612,68723839205408),(1613,468429892288651341),(1614,972895723387936791),(1615,572022031244574779),(1616,623995532539951399431013286036),(1617,9408979023553701355727),(1618,454892702778335252),(1619,1085494518219399313),(1620,9408979020803512697013),(1621,68725181653069),(1622,33853944789827131569438764),(1623,15053047628335000698926),(1624,1148557008569901247),(1625,563003286044188704),(1626,9335137996363531780241),(1627,68725584339004),(1628,1819489987478298665),(1630,8892375605650314944687),(1631,1148557009375387829),(1632,1148557009375109293),(1633,9445602263833748349104),(1634,2576143346645639595222488381243436),(1635,9408924972110560551062),(1636,9408947493957323702462),(1637,972895731106373767),(1638,9445881522749001294014),(1639,9408979020803646873781),(1640,50583642480708),(1641,9445818439365111021713),(1642,1148550411634450625),(1643,4503229787092939477388713362513958),(1644,999917878961037335),(1645,42540427923887284501318277863484997820),(1646,138553499295951),(1647,9445872508951535780027),(1648,4612235515313066311749),(1649,38388006931716396070641746),(1650,557139516457641665558668968084),(1651,9076883578782177681577),(1652,77380587633869974691815598),(1653,68725987065921),(1654,633902378211985201893505482950),(1655,77380587606819239265419357),(1656,69827377766465),(1657,1824027674583752780),(1658,70126220825214540153864254),(1659,1148536114828992690),(1660,4612194982366664065072),(1661,121502545199136),(1662,132504104681649),(1663,9076798001593969074199),(1664,70126220933327874010955926),(1665,37783101295547713162223684),(1666,119861197504711),(1667,3984965149814424215629),(1668,959366236432547972),(1669,118211795656837),(1670,68726725247067),(1671,562985690770808864),(1672,1044953874766020741),(1673,70126110225840185393381574),(1674,73752444949314404689027219),(1675,3837386668332997222436),(1676,633902378359595187678180262094),(1677,633902378470248625024578281678),(1678,7969930297429825085575),(1679,67103352950434537419497510),(1680,999917878961954951),(1681,8523395679932774531204),(1682,1148536114828992693),(1683,9445881522748665798861),(1684,7674638264415596716172),(1685,9445881521099734130863),(1686,604181540181999570305777287332),(1687,292185285143143903719556767776),(1688,1468220762757849127),(1689,33853944789819434383802372),(1690,2271899776764091374508365482336317),(1691,68726255427661),(1692,463906499438460975),(1693,4353895502396998729735),(1694,4353900032388126875727),(1696,42540285907390561996526975170991505576),(1697,1148538315999994054),(1698,42374132388109497791028127430919815206),(1699,563017030878896181),(1700,959375034069352613),(1702,53332622876737),(1703,571992890830938144),(1704,9445746397715736682656),(1705,1153045214162182304),(1706,1035950524204638342),(1707,9445881522748464226476),(1709,8818399452329718177942),(1710,9335065929974743072916),(1711,9445872513900143747292),(1712,4612194982366663966780),(1713,77380144830940816776732848),(1714,37783101295547711215902773),(1715,1067410293070250052),(1717,972891882010476553),(1718,122602056753184),(1719,1031445275242807444),(1720,633902378470266645471005515964),(1721,51682885648406),(1722,3689691126247949647876),(1723,572019282331623472),(1724,1067422938259316784),(1725,2576145822525718206518734099038252),(1726,9003002020299101733012),(1727,572022030170832955),(1728,609138438975003851867372839078),(1729,103912372674652),(1730,73753367372096930460377261),(1731,9003096605238333579428),(1732,9076770979996407218326),(1733,68010194880076613185478804),(1734,117110136283270),(1735,1085463728806428817),(1736,797199263834407016),(1737,125908847091925),(1738,9408979020804653899959),(1739,70125003331081981381017632),(1740,1031448024491663570),(1741,126459138875433),(1742,1035925232349929606),(1744,9445818463007429894320),(1745,9445818460808339382448),(1746,508966138433806372),(1747,563000535318634528),(1748,69827377872958),(1749,9445818456959444770976),(1750,68725181661252),(1751,34088551882774),(1752,75566940623003906559590578),(1753,4612194980714980483113),(1754,9003002018649834406021),(1755,4501537032622733451317),(1756,53332622934081),(1758,9445881516150320775343),(1759,508960090515800143),(1761,9445818456959444811991),(1763,35737819324436),(1764,1044961022799421573),(1765,1108018014988288207),(1766,1148545463832297679),(1767,9445881521099398504670),(1768,53330676531260),(1769,1085498917339742412),(1770,1071984270166999255),(1771,9445881514501254799550),(1772,9445881516150522241214),(1773,46733606690866),(1774,46733606707253),(1775,1031443076219551892),(1776,8523368657784919343254),(1777,70126147096801536703266948),(1778,77380587548275193089949801),(1779,1153061708313141311),(1780,1153061708312993982),(1781,1153061708514320574),(1782,70124818818631641123307656),(1783,1062977070777933988),(1785,118478862613607843522478096),(1787,436884902143926289),(1788,572025878461554743),(1789,9445881507353825247377),(1790,9076798002144061571207),(1791,1080994217999245484),(1792,9076798001593970114695),(1793,1144039660952993897),(1794,9445746396616224137297),(1795,4686035998007800373303),(1796,567041827846159105529970335794),(1797,139102651064525),(1798,118761685901447),(1799,35738289045521),(1800,68727060570129),(1801,15101255815),(1802,572025879736934462),(1803,77380144848956864553558185),(1804,81919455436868),(1805,348491517758056674844917771386238482727081),(1806,1031445275444158612),(1807,35738154827793),(1808,77380144857966262831538351),(1809,1144046258022760553),(1811,1031443076219043987),(1812,1080989269927731296),(1813,1013430876934627488),(1814,571992890830938160),(1815,1153061706366836926),(1816,9445872495206566863053),(1817,1071984270166909094),(1818,571992890495377430),(1819,4169459613797343305769),(1820,562985691106394148),(1821,9445881516150992003248),(1823,9003074085041173471445),(1824,1085493418707820751),(1825,77380144848956864486310063),(1826,8560329700476370673800),(1827,633902378027517763353822347440),(1828,563003285440184388),(1829,9076798003793396162710),(1830,1108005919353659542),(1831,9003074085041039106244),(1832,8892375602351109079176),(1833,563009333223759925),(1836,1148518522240155798),(1838,7932955736241568268438),(1839,1148557009375502556),(1840,15301681193),(1842,1148557009039925461),(1843,139101174472756),(1844,8302025743848535490655),(1845,9335178535360133562461),(1846,8449437548707872800916),(1847,9334921801040758481065),(1848,16107503721),(1850,1031424932129874068),(1851,562985691710398496),(1852,7969952820925654245509),(1853,1144046262788145329),(1854,1080990365681262694),(1856,8523251547150365376678),(1858,72241878047170970334658756),(1859,9408911461862038323398),(1860,1837528577726980174),(1861,38386715538020300621275180),(1863,1139543212245655728),(1864,1040457421293019305),(1866,563003285440069692),(1867,15101280465),(1868,77380587633871626241040558),(1869,77380144655277889844248736),(1870,69827377766453),(1874,563000534513369133),(1875,391858251249369095),(1877,633901773564567401644704571412),(1878,4612194982366664163364),(1879,1148557009375518901),(1881,572017632124526614),(1882,1148550411634647255),(1883,9002961468658854166676),(1884,77380587593330981445533873),(1885,9335097462319832539309),(1886,125908511531156),(1887,1148557009375518910),(1888,1256566424953634897),(1889,9335178535359059173437),(1890,626473226744648405331644784657),(1891,8560329680133324923046),(1892,1153061705090981983),(1893,9261373532570748764310),(1894,631423777755100336306609701014),(1895,1004372544080191591),(1896,68725986951200),(1898,1013431976379072662),(1899,1031430430090764457),(1900,9076843046387410346119),(1901,73753035317191154398240964),(1902,9076653871010986516646),(1903,9261364524271848161428),(1905,572010485164728352),(1906,9445818456959310536864),(1907,38387748641262869798314016),(1908,114905475432480),(1909,348491185633614272747026863485177120096416),(1910,30239925518358),(1911,34088551882790),(1912,9445881521099398504652),(1913,53332622680085),(1914,77380587606848379209351342),(1915,454910295300022313),(1916,59380540940324),(1917,563012080190726176),(1918,454893802491289620),(1920,140200551760044),(1921,463926291520200745),(1922,968379483134885942),(1923,31435871794153345201283110),(1924,454892702778163205),(1925,9408979023553500029150),(1926,4353895502396998885398),(1928,9003096605238333579460),(1929,531458295094239270),(1930,468430989786751023),(1931,77078356151936474907336882),(1932,9445872508950931742893),(1933,9445818463007429484711),(1934,139103322218702),(1935,77380144848956864553672879),(1936,9445818456959444811989),(1938,9076883578784057082060),(1939,121502545084448),(1940,8117526774614909689990),(1941,1148555360443572417),(1942,8389304373),(1943,47832447107091),(1944,563017029335531597),(1945,626473529050466816413817823404),(1946,14315123789751604518916),(1947,53332488618001),(1948,17047142519),(1950,9408852905719624155286),(1952,508963937866604583),(1953,69827377872990),(1954,633902378470275652120437309614),(1955,84024698282161779601981458),(1956,999917878961578119),(1957,2292169807269803029477903456124964),(1958,463901001410486280),(1959,9445746396616225063119),(1961,38386900045993434027507756),(1962,1148557008301703351),(1963,1022438075987951764),(1964,53332622811168),(1965,1035953270835454006),(1966,2271852729299684337512623165022254),(1967,4868293345967529398097962876371080),(1968,11342520336),(1970,8892402627796626940069),(1971,81073589989720068),(1972,161079661477892),(1973,247606143699950350403966746630),(1974,17531416839961858464342022),(1976,436900846203306001),(1977,14905261978522136944672),(1978,73751411801025942693945478),(1979,19647295310230786880356356),(1980,35667370430758766541848598),(1981,35667370430758766541873174),(1982,8560118009301034123397),(1983,17047535735),(1984,9445800424966601416864),(1985,38387896309805347112812623),(1986,105565801316527),(1988,572010485097619518),(1989,1153061709319602359),(1990,633902378470293667066085286062),(1991,9408965508355497320620),(1992,8117540287063663362181),(1994,563003285440184340),(1995,68723168157716),(1996,1148550411634647206),(1997,140202699505868),(1998,3763541157889266212870),(1999,463904850171043881),(2000,4058752127206894788649),(2001,2576014589999930154452790685089798),(2002,9003096605238199337156),(2003,633901773896676373164203933905),(2004,9445881521099197178046),(2005,8191210144476200812679),(2007,4827785482278566801817606686490711),(2008,604186074354943536044875022504),(2010,81917643251765),(2011,4353854987594686193683),(2012,68723839320112),(2013,35667370430758767548555305),(2014,864796144500637868),(2015,53330676531248),(2016,572008833883758630),(2017,572024229798355023),(2018,121501739794500),(2019,9408965504507206820023),(2020,53330676514864),(2021,9076653869361651949734),(2022,38387232159450402621153321),(2023,34156250045217882449068076),(2024,468429893160902701),(2026,31131795439656287464644612),(2027,999917878962077879),(2028,270245118056177705),(2029,58035449928507359390646422),(2030,35667148993257142550298631),(2031,77077913403062607148753104),(2032,454889953395261476),(2033,17531343052985563626119172),(2034,68726725238869),(2035,1153061709118447799),(2036,8227819878902483312678),(2038,468430991934283783),(2039,4612194981816908029993),(2040,69827377856572),(2041,2576175538225075449395465706487852),(2042,4685981958661636603942),(2043,116004651442196),(2044,8302034750498370273430),(2045,810742502202318997),(2046,563003286044237904),(2047,68723436593188),(2048,9445881522748665618613),(2049,8302025743299115614368),(2050,68725584339012),(2051,9445872500154771898576),(2052,37783285780997898615840806),(2053,3837377684775725506565),(2054,463926292795170823),(2055,572022031244599355),(2056,4501537032622733451283),(2057,15717659148632992979664900),(2058,3837206520499544596488),(2059,143617668984422448746939432964),(2060,508942496182009897),(2061,68726725271643),(2062,68726724976693),(2063,860244157368016937),(2064,1130507972356915350),(2066,9076653868811761819798),(2067,27203708975711765798461486),(2068,108307734503444),(2069,62128917159968),(2070,9445746397716004733073),(2071,9335151509363719110844),(2072,1013431976379195575),(2073,1819524072808636460),(2074,38387748713329811161399358),(2075,4169459613796068098093),(2076,563017029469773901),(2077,4169428057811008667684),(2078,77380144826425120776323206),(2079,2089311044680134223620899460161575),(2080,15089679871965743341574),(2081,6161744005855139651654),(2083,68725181521973),(2084,53332622811201),(2085,4538430527368699109414),(2086,972891881875234825),(2087,126459139391593),(2088,14647106637931078631428),(2089,15435898921),(2090,4353900032388126728239),(2091,35665710034617308832768041),(2092,292179843464115450011937980420),(2093,103910358917182),(2094,53332018733109),(2095,3689754181594427990037),(2096,15436415081),(2097,98531291680769657035685929),(2098,563017030409134125),(2100,15302197353),(2101,8295797713178085907367099583741958),(2102,131952670482535),(2103,140204712927415),(2104,468412297619251205),(2107,1144040760464621673),(2108,15089828495700107870212),(2109,9408979023552627589310),(2111,77078356138428975835414709),(2112,69521425837986203972141206),(2113,4686036009552672604239),(2114,9445872500154771898528),(2115,574473998380409084108373237815),(2116,9408924975959052632247),(2117,1148557009375518903),(2125,4169450606598088564777),(2127,1783457341564592145),(2128,69826371084375),(2132,76169005104756330836492342),(2133,68726724984891),(2143,14905541204448014311456),(2146,35737684967444),(2147,454899300049428500),(2148,572022030170824763),(2154,1783487578738401321),(2155,1148557008100139191),(2157,1153061709319823535),(2160,68726725025851),(2162,8892371098751481725124),(2172,106111328813108),(2174,74357498236005667501957255),(2175,106115691372716),(2176,74356059178275094828253334),(2177,77380661434346623453364278),(2179,468400752277233669),(2183,9445881521099398504638),(2186,1139543212245418148),(2188,243207025671061508),(2191,382836208453361669),(2192,9445881521098123124919),(2197,69277554573364)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf2c5228645080d 0x1d7c32785e10bc6 0x1b3438887250e46 0x183c3a684cf0482) (w 0x9ac0358c208c8b 0x48c093845510d2 0x14e42c28581080e 0x1b94322850b0a62)) (q (w 0x22242a480a1110a 0x2ba64dc888a8c8b 0x2214322887d1dfa 0x259c09b843f0142) (w 0x1c0c1cf8b5f0612 0x111a582c05510fe 0x2f161b48853199a 0x1b9458288930e0a))) (q (q (w 0x2c1621f80a1110a 0x14362a489230a19 0x34c15f80450991 0x1f540024bdf8e06) (w 0xd3c3f287e10f42 0x3bf443e860f0a1a 0x26e44458f0917be 0x1df444985492192)) (q (w 0x4dc5af81e7160a 0x10fc1cf888912ce 0x28444287030b9a 0x1602a887f04ee) (w 0x2ab42ce8e31080d 0x14d42bc8627210a 0xe7e2728e1c80ab 0x101a044c0cf0111)))) (q (q (q (w 0x61c3eb43b5876a 0x143221fc60d0df6 0x91c0e947d58692 0x14d404641d39556) (w 0x2a5e10a8a96955b 0x373c6958be51d31 0x1c1439087791d7e 0x9461288868960b)) (q (w 0x101c71581230262 0x357444184910756 0x223c2728a5d096e 0x1b9443f8005016e) (w 0x28444288890a6a 0x1b4436d8b0094bb 0x218430584b71692 0x1405b8a5d09ca))) (q (q (w 0x221444485350dca 0x44645ad4a5d8142 0x4dc09f8ae896b7 0x1afc779829295d3) (w 0x39c45ad8ae91fba 0x152437d84d110fa 0x2e405f82af111e 0x21fc442889314ba)) (q (w 0x3eda268c0a1000a 0x3fc5624b5b891a 0x1e643d28a9f1026 0x9dc5ef8b5b017e) (w 0x1bec2e684d11102 0x224c52e888f0a92 0xa4a268c00510fe 0x1bec18c82fd0d7e))))) (q (q (q (q (w 0x14e46d1840685fb 0x6a44d9822d0a62 0x1b943c38de51686 0x21fc43e8ae90c16) (w 0x2fc05c82fc9367 0x10fc43e8ae90c16 0x26cc44180a1110a 0x182c3eb81670316)) (q (w 0x2844428005087e 0x273a17ec87f0df6 0x4dc35585e507ce 0x2d0c1498a450cd2) (w 0x19141848335065a 0x1e1c30586fb04da 0x96c677858487cf 0xc241cc83970246))) (q (q (w 0x21f41718ae90526 0xd24441878707ce 0x9dc305850d0682 0x152426882fd1102) (w 0x22143728a5d0af2 0xbf643f88930142 0x282a1ccc0fd16f1 0x2ab21f3c34f02d2)) (q (w 0xbf405088850dca 0x105440683a689a3 0x9e42dc85b70fca 0x71c09b82930d7a) (w 0xe1c11682090486 0x2fc18c8129071a 0x220c762886900d6 0x20f40c3888b135e)))) (q (q (q (w 0x2214372860f148e 0x143644787210142 0x35cc2668547078d 0x1ea4246809f1022) (w 0x6bc01e805b1ece 0x3b1412391070352 0x2bc4429448d8dea 0x16e638286e50efa)) (q (w 0x21f47388ae90919 0x1734447850d091b 0x21fc39086e5000a 0x16e444184d11112) (w 0x422c050888505fa 0x3d840e6450d85fa 0xe3409b822d0496 0x183c18c81290526))) (q (q (w 0xb84246888f10fe 0x1b9400285cd06f2 0xbf439080a1110a 0x220413b84d11112) (w 0x1236447887f0a1a 0x2214372877d1789 0x3742286c7050142 0x123475f83190682)) (q (w 0x1344444850d1106 0x426a246c2fd10fe 0x1d242ce861b08aa 0x91c125886a89a3) (w 0x167603d80948a1b 0x107620e8445080d 0x2172322c0d317b9 0x2a745bc47a98612)))))) (q (q (q (q (q (w 0x2df2408c13f0faf 0x28c42e883d816e 0x2a5414c49b38dca 0x32ba4e7c13f10ba) (w 0x18f474d4a478212 0x29763a684cf0e4a 0x2ebc05c80bf0f41 0x2a763718d86952b)) (q (w 0x7ba54fc27716f1 0x1c24276406f80de 0x13b618c8b7883df 0xebc3088e4f1bbd) (w 0x3c22556c6e50c6a 0x9ec6134af1817e 0x12442594bc58532 0x26d25eec6e50a62))) (q (q (w 0x435c16e8f45022a 0x2f961b48709103e 0x35c200cc0190295 0x1f44a54c21981e) (w 0x30e613b8f0c9297 0x2d0c20385311291 0x3176372866d0cd6 0xda462e88410ee5)) (q (w 0x14c42034c5d9a4e 0x1d34077833898db 0x1b4429885091492 0x1b946f58771080e) (w 0x32563908d271082 0x25c40f984670d51 0x774203863d0cd6 0x325474c836f0a62)))) (q (q (q (w 0x1b9462e88411052 0x32566938721051e 0x11be43d846f0d51 0x32be330906b10b1) (w 0x2bda41ec83d10b5 0xe5a57bc4830d76 0x161a65dc26d05be 0x193c407877318ae)) (q (w 0x16d47f685e920d6 0x1bd40b88ef90282 0x22e22c3c5a10be2 0xa921decc5d077a) (w 0x1722677c2df029e 0x1b646774d2b9a5a 0xb7c65d8c6b06b6 0x224a635c33304da))) (q (q (w 0xdbc6f54cef877a 0x264a674cce9080e 0x1aa24c9c33506ba 0x110e221863d03e6) (w 0x3a6243bc45f10ed 0x28121bbc72106ee 0x1b5457f4d2d8d7e 0x1d5c39183b49a7f)) (q (w 0xe8442d47579abe 0x12ec05b86309a97 0x3fec25d46318dca 0x33f41184d598b92) (w 0x3e2a118c32d1686 0x110c4f84d699a4e 0x110e33587091aae 0x1ba6b8c5591b9d))))) (q (q (q (q (w 0x2e140b1406f847a 0xccc1418c6305b2 0x8f62ba882882c7 0xccc3728b7d0b79) (w 0x243a2dec99d0dae 0x33921b8c0cf06e2 0x2df629a8b3b0dbe 0x37aa631cb431de9)) (q (w 0x390c5a14ce586d2 0xd9c6eb4d9f84da 0x37063278de89b77 0x399427a84911b31) (w 0x19dc6dd4dc58a6a 0x1b9429a89771686 0x6341eb85ea9b77 0x2e4613418d8cea))) (q (q (w 0x16d40508b5f1fda 0x19ec3b943d78b42 0x32a6ebcf851f7a 0x11c42c94de5814e) (w 0x19fc3544df189ca 0x38762358f4e9beb 0x14024a2c5631289 0x5c47834e259e32)) (q (w 0xf2c04284529c57 0x2f145bc4085a07a 0x8f47804e318612 0x38c44b84e3d9bd6) (w 0x3c0c77c84150c36 0x38c6050813f201a 0x1c8477884ed1145 0x3bc44814e439a4e)))) (q (q (q (w 0x349c39082771c86 0x32e47ee87a09c87 0x1afc13c827b003e 0x4fc5bc885d0532) (w 0x3e32727c6f50bfe 0x33a272ac7731052 0x210441888290a62 0x20a66938721116e)) (q (w 0x101c298856d1061 0x3952674d0011bd6 0x22a272ac7211082 0x219a276c27709da) (w 0x395e09483191c9e 0x33be46f868119dd 0x1fc354863d0045 0x101c434866704de))) (q (q (w 0x398e2d182ac9cb7 0xe2a739cb6f1ee5 0x39fe7398347045e 0x3a0e5d9881d217d) (w 0x31e2746cb6f0719 0x3d642c28c270a16 0x2d6c07e8c798142 0xc2477e86f50bfe)) (q (w 0x3a6e62e88d89d27 0x243a74fc7211b9e 0x3a4c2a08e9f05fa 0x9dc7158b790c8a) (w 0x1f5a749c6f50bfe 0x1d3449983090c36 0x1f5e390813f0dca 0x3afc3328b07117d))))))) (q (q (q (q (q (q (w 0x115474d860b1842 0x38c43eb850b0b02 0x1ea23ebc5ff0dca 0x3f7404f8c79184e) (w 0x28c05b8af71ae6 0x2847ac85850a16 0x4fc37a85ff0dca 0x1f5e3eb88928f53)) (q (w 0x373c88190d71191 0x150444987211c62 0x1f5e3728e930fae 0x1f5c67783bd1159) (w 0x20c21dec87d0d02 0x33a23ebcd271082 0xa3c6778af79a4e 0x3b7a1dec3bd184f))) (q (q (w 0x1b940518749016e 0x9bc60990a098f3 0x1a040938869183e 0x142c2c08d3d08aa) (w 0xe8430d841518f2 0x22342d08f03189e 0x1bd42ff875505fa 0x15243d4813f051e)) (q (w 0x313c44647a99106 0x101c745818d0276 0x18ec6448763001e 0x31c0648bb30c36) (w 0x90436687110e46 0x26742de8501099e 0x142c43f83331e32 0x17fc2a48f590b0a)))) (q (q (q (w 0xd047e045bd8dea 0x21a44468cd302e2 0x115409181271cb6 0x142c29885390b02) (w 0x48c43f833314ba 0x220c2a486e50b7a 0x1ba2dec87d0f52 0x168c5cc406f8276)) (q (w 0x1614285887f0666 0x398c43f499d8a92 0x21f43d4899d0246 0x222c1de88830b7a) (w 0x38ac43e43bd9112 0x13b62768e430be2 0x16f64548d69112d 0x13b61de84ed1cae))) (q (q (w 0x1c846f5823d1f19 0x22a457b8894847b 0x17a45d186608f53 0x193c17b499d90a2) (w 0x22dc6f585e9080e 0x22f46938b0506ee 0x32bc2da42f78dca 0x40340b885e91746)) (q (w 0xd1c75f88290b42 0x17fc34086f50682 0x32a430d83091ba2 0x1ea444982f71266) (w 0x373c3df882885ef 0x142c6dc87210a82 0x117440e8e7286ef 0x2ccc15c887b068e))))) (q (q (q (q (w 0x2cac32783bf098a 0x10c409481710bd2 0x2123dfc5430a82 0x15043df890f1ba6) (w 0x4a423385850b16 0x14c429c8377080e 0xabc3d482f70a16 0x110c7cd8c2c810b)) (q (w 0x193c72a42f79156 0x20a4627819b157e 0xe1c1c683411d7e 0xc24499861b0bfe) (w 0x1c84372874d05ee 0x101a17bc1291a4e 0x150461688ab047a 0x142c29881290b0a))) (q (q (w 0xbde37a8d2705ee 0x10cc4a383710991 0x2dbc5474371886e 0x14441b8881d183e) (w 0x1bd42c485851eb2 0xdc610281290bfe 0x66e627819b1925 0x66c487860b1165)) (q (w 0x91460b887b08fe 0x2dbc330838d045a 0x1a043fa881d10a2 0x182c65e4377840a) (w 0x16d42cf85a1121e 0x14842c5840b081e 0xdc42a3854306ee 0xdc609485ff0d02)))) (q (q (q (w 0x37dc1c6905516dd 0x4a440e8c1f048a 0x102c20785b486ef 0x1ea62ff85a106ee) (w 0x243c3058dd304e1 0x151c2a184550f52 0x16142c584070a82 0x389428585310a72)) (q (w 0x22f4141812906e2 0x2142de82f7119e 0xde4340872f09da 0xf1a042c6f5077a) (w 0x1754108843b0cbe 0x1d9435982bb140a 0x27441a480d31246 0x3b9a138c5490dea))) (q (q (w 0x3d6474182f78dea 0x13b663a83718b12 0x214094887d0a92 0x216444888b077a) (w 0x368a1deccb91d19 0xebc6ac45bd8c16 0x1b5436b83350666 0x18d43728d5f131a)) (q (w 0x1ace64a88928cbf 0x1acc4568c5d1179 0xd347d146b3984e 0x1ea613b864516b6) (w 0x357c36b83af0c61 0x115430886a28c63 0x197e32f88828f7f 0xa4c3228d7f0fa5)))))) (q (q (q (q (q (w 0x1ea613b8b5b0f52 0x14e42988231080d 0x193c75c86a88463 0x8c457f87110ebe) (w 0x8a118c5490c6a 0x220a0fec09703fa 0x160422a86f50462 0x1acc2a4865f0a16)) (q (w 0x8b43544231810a 0x197e2c4838d08aa 0x1b9459882a10975 0x8b4122846e8d67) (w 0x1acc1da866f071a 0x226c45e8e250252 0x18d42d486810e5e 0x357c39186d71cbe))) (q (q (w 0x197a237c98d0612 0x1bd43af864f0252 0xc246af87110c6a 0x18c42378549131a) (w 0x11543e8446f8142 0xc641c6858b045a 0x11bc28586350252 0x197e2a48db88c63)) (q (w 0xe1c11683411c8d 0x22f4203866b071a 0x27e2359c3090c6a 0x28c435447d18cde) (w 0x101c3e8838d045a 0x14c428586350d66 0x11bc31883090a72 0x19bc3df858a8d67)))) (q (q (q (w 0x22f4695815d03ba 0x25c436a86d9080e 0x4a43598aff19be 0x14c428586350dca) (w 0x197c318846f0a72 0x214118846f0a16 0x144450040859112 0x15042c2858918ae)) (q (w 0x314c2da81471582 0x228c2d08ef907ae 0x2264454889510a6 0x1b94050872f1142) (w 0x186c53483090dea 0x8c60ff86490812 0xf5e18488111115 0x18c630d846f94d2))) (q (q (w 0x8c4318872f2255 0x197e5cd8d288463 0xcb45a1812710d6 0x21b2337c1231132) (w 0xcb45a181270cbe 0x19bc318865f915a 0x10b421082310246 0x25a118c1ff0c92)) (q (w 0x18c65cd807d025e 0x28bc1968b4310d6 0x1ace2a488a51132 0xcb45a1863110d9) (w 0x11bc45c88ad145e 0x10b4210861b0d66 0x8c42a481ff0c92 0x19bc1eb865e8463))))) (q (q (q (q (w 0x108421682310246 0x29a430d81ff0c92 0x22a44d988bc8463 0xbf445143d79212) (w 0x2d9a210c8a5155e 0x26cc445446f85fa 0x1d7c210846f0612 0x1b5c38883d70a92)) (q (w 0x1b9411889330e92 0x8c653483090dea 0x11821ebc28f2255 0x1cbc1eb44218a82) (w 0x35dc328819a87af 0x197e19988828c63 0x37a2118c0850462 0x8a337c3670cee))) (q (q (w 0x21ac040cb9b0102 0x1604091812708aa 0x2d0c3378a7b0b0a 0x2264223832d066a) (w 0x19be29c850b097e 0xd74359c6770ee5 0x3d2a1aec3351686 0x2d0c35e8279040a)) (q (w 0x22f4489813f16f2 0xc24203835d1212 0x2de413b91028f7f 0x1efc46b88ad11be) (w 0x15042a485470a86 0x15d41ae47bf8612 0x24c405f84e68fa3 0xa6435f827704f6)))) (q (q (q (w 0x22f43e9c13f16f2 0x1bd420387d11212 0x1f4c45648538612 0x7c27347d391ae) (w 0xa6435f827b1262 0x1ea442e813f16f2 0xcb40408b4289cf 0x117c4368081866a)) (q (w 0x21da436c4551172 0x21b427389050102 0x11543e98853080e 0x1efc2c285810246) (w 0x1182040c3090dea 0x202230c6771082 0x14c429c866f0cbe 0x21453482310a16))) (q (q (w 0x8c60918be28103 0x28a273c3910131 0x44ac051c6e5107a 0x1d34484861b0dae) (w 0x1b943978949099e 0x19241b48f808cbf 0x224c09186e512e2 0x2e43d247bf8b0a)) (q (w 0x102c35d84011fba 0x24fc42d85b7183a 0x150c2a386f5027e 0x20f617183968fa7) (w 0x435c32481f706d2 0x139a429c54112e2 0x4bc0d78bc100ae 0x21ec3448ae700fe)))))))) (q (q (q (q (q (q (q (w 0x22f409f845f0fa6 0x214c4848913080e 0x3baa273ca6908aa 0x48c39090d705c6) (w 0x9dc1cc8efc90a7 0x49c43d8bc1177a 0x48c4298909117a 0x1efc2a084e70b16)) (q (w 0x14e4298850b0dca 0xf5c534887d0cbe 0x16143e9858a8733 0xf5e408893f01fa) (w 0x240a1ccc3991105 0x1d544828aaf05fa 0x139e3a687110a92 0x1d5427380a308dd))) (q (q (w 0x1d7c36b84cf0c36 0x1c442a486f514d2 0x21a2051c6e50e9a 0x1524237c88f145e) (w 0x139c097892e89cf 0x12ec0fd8d4889cf 0x47232fc6e518e2 0x192410e84030aee)) (q (w 0x48c7c0839b03ba 0x197c06384e701e2 0x1c8c05187630682 0x1d3436b87110e4a) (w 0x1bd437284bf099e 0xe642a4875510fa 0x1922051c0850102 0x35ec45c40f19f02)))) (q (q (q (w 0x16dc2da813f0816 0x116c6bd411d9246 0x19240ef811d120a 0x1c4435a874b0c36) (w 0x15243b189bb1246 0x1234096888c823b 0x1d2c388875f025b 0x48c08e834101e2)) (q (w 0x152437a85850b02 0x25c03f840681e3 0x1d8c388874b0402 0x2f041a0839106b6) (w 0x48c22a82ad0eb6 0x14e407885850b02 0x1b94051850b0a62 0x152443e8a690dea))) (q (q (w 0x20604280810732 0x16dc2da814118ad 0x20548318a050d76 0x2ecc34388211016) (w 0x18c42a485891eb2 0x20604088828147 0x91c4828e4f1171 0x4761c6887d01e3)) (q (w 0x30c404b81151cb1 0xa0c6ab8c2d00fa 0x2074216811b112e 0x1c84499851116b2) (w 0x27e4121850d08ae 0x8b437288a51152 0x223a04bc455066e 0x16247ac8097048e))))) (q (q (q (q (w 0x4741c683870b0a 0x25e04280810612 0x2d6444b84091649 0x22a41218721185a) (w 0x66c4854201914a 0x1dcc86d861b0c9e 0x241448989f91266 0x151c2a18201048e)) (q (w 0xd0408e80970a82 0x204372838d070e 0x2040948309010a 0x263c1a18896812f) (w 0x22a4121845b185a 0x27e208ec209114a 0x3c448984070d66 0x151c2a1811d048e))) (q (q (w 0x16142c583410a82 0x4a4184838d070e 0x25c28585310a72 0x207204bc0850102) (w 0x2aac34380f1a142 0x3a0c452411d871a 0x16247ac82f7023a 0x25c094854918ea)) (q (w 0x25e04280810612 0xe2c1c3823716dd 0x116c44b881d0236 0x16142c58c2d0a86) (w 0x10c40ef81290aea 0x10a428584470c92 0x1b9439089710e9a 0x10c502411d914a)))) (q (q (q (w 0x40cc4c780f90916 0x62c0ee81df1702 0x193c45188971f5e 0x1d7c55789750682) (w 0x1b6438887250ec6 0xbdc3a6824113fa 0x16247ac850b16ca 0x3e663a86f50b0a)) (q (w 0x4744548a7b0252 0x29a437284bf114a 0x161c382890a823b 0x2dc60a419b8ee2) (w 0x1f0420880e9020e 0x8bc1868b6f131e 0xd041c58387175a 0x1f4c46588b90336))) (q (q (w 0x10c42a08543134a 0x16142c581df03f6 0x142c2988649080e 0x25c43a6861b0852) (w 0x28448289130e42 0x47453483790dca 0x144440e8b6e81d3 0x133c30d868d042a)) (q (w 0x16247ac850b08ae 0x91c1c5838d0b0a 0x85440e83bc820f 0x186c84d868d08b6) (w 0x224a0cdc247099e 0x854346861b12e2 0x116c12386e5131e 0x1a32100c5470a86)))))) (q (q (q (q (q (w 0x2ea44c7821d842a 0xbac18e8200855b 0x150c0cd850b0b16 0xe2c17581070a8e) (w 0x29a40748247071a 0x2072074c129023a 0x41e7ac81d31766 0x152463a83710239)) (q (w 0x20404b812901d2 0x29e45af4081810a 0x355c53688970da2 0x2dc14c40978dca) (w 0x93424881e10976 0x193c33b868d080e 0x2e7c1d787ef012e 0x16142c4851108be))) (q (q (w 0x81444c8cb10dca 0x25e49986410c36 0xa4c05c882b1ed5 0x9dc5af8fed0c9e) (w 0x25c2a08ac10ee6 0x41b433789330c36 0x32c460788951146 0x22a45a183350666)) (q (w 0x16a439788a51132 0x21444740978612 0x191405f87a481d3 0x1bd45ad827716be) (w 0x355c5cf8881023b 0x1624184868d0c9e 0x1444499861b1492 0x2e7a0cdc6010b0a)))) (q (q (q (w 0xba44c7411d823a 0x15b427a41d38672 0x74c440825d03de 0x8fc4998a490e42) (w 0xc240cd811d0466 0x14442c484571eb2 0x1fb4456419b8b0a 0xba609781fc8403)) (q (w 0x9720cdc19b0401 0x66a100c8bf1082 0x224c050872f12a6 0x8fc5e881d28337) (w 0x1a44290864f0416 0x74e300858b0d16 0x191405f80b91505 0xdc637a827716be))) (q (q (w 0x8a4174cb9b05d1 0x1cfc437832d0ee6 0x117c1b888bf177a 0x151c18481d308aa) (w 0x1504390825d0a86 0x3e842628f7883a7 0x5c43b9864f0733 0x22b40ce84171962)) (q (w 0x180437a872f03a6 0x5c41cc419d8a82 0x436c21088d90c9e 0xccc197910303ba) (w 0x24cc30d8641033a 0x150430086f51492 0x25c074819b1126 0xdc20cdc0850102))))) (q (q (q (q (w 0x16142a1858b0612 0x74e1ae8406833b 0x11844fc435da206 0x74c1b8c8ad080e) (w 0x16142a0835d033a 0xcb403f82e8833b 0x67446f840710f6 0x14e42c5845508be)) (q (w 0x3a40cd850b0a62 0x25e0408085012e 0x1c747cf90550fc9 0x122c27c8ac50d6a) (w 0x3cc07f8581023a 0x1e943d0813916be 0x4f45ad87991026 0x180413b86450526))) (q (q (w 0x407c3b9411d8dea 0x1a44327820b0cc6 0x151c2bf88570d16 0x2e408e87a10a82) (w 0x4f437a864516be 0xc2430082770526 0x3e6a08ec9330c36 0x1c84440825d03de)) (q (w 0x1c8408e82011492 0x44ac49986411492 0x111a08ec8930e5e 0x7cc139419b8fa2) (w 0x3e7c38288d8833b 0x38bc222834113e2 0x1fc1ae819d03fa 0x101c09388711082)))) (q (q (q (w 0x214147819b1f0a 0x66e29c85310246 0x66c1b8869f03a5 0x47444985390a62) (w 0x21f407480970102 0x193c6c8839a812f 0x15044358773025e 0x4762c5858508be)) (q (w 0x8c41168dc10d19 0x1c14451906d023a 0x186c2858447199a 0x22a465889711292) (w 0x47637288a51132 0x193c346822d1079 0xa3c0cdc3690ee6 0x220c30085850a82))) (q (q (w 0x16142a0825d111e 0x33c786419d8e42 0x15d415a82771216 0x7bc66688cb0e0a) (w 0x48c46d84071962 0x1a7c12e819a83a7 0x25c432086430c36 0x1b94390874d0a62)) (q (w 0x8c1b78e2e8337 0x21c413981dd00fe 0x66c203812708c2 0x67409181d30c02) (w 0x21408e86f5051e 0x25c432086430c36 0x1d34298850b0102 0x44ac04b86e50e42))))))) (q (q (q (q (q (q (w 0x3d9a04bc8930e5e 0xbd41a8411d807a 0x2aba0cdc9c5155e 0x10044e28ff50ba2) (w 0xa4c09e9118833b 0x1ae435a8c47052a 0xbf4446875f1d66 0xc242a48755025a)) (q (w 0x1ea444786010666 0x74e18485490dea 0x21fa0f7c711190d 0x25c199887d03a6) (w 0x1adc64041d3810a 0x74c4414201955e 0x2dc00288a283a7 0x1b5c3888d6f155e))) (q (q (w 0xa3c2c2850b0e9a 0x139a002c5490dca 0x1d3438887630682 0x1bd437285850a16) (w 0x74c04b8549010a 0x117c12486908463 0x1c44557888c8493 0x200c0cd425d8e9a)) (q (w 0x42841068171173e 0x22340968ff5138a 0xbf412e850b0b02 0x4b62a487550dca) (w 0x3c0c6c18d080d 0x197c139c0c70192 0x1b3436b87230a02 0x90412e86430c82)))) (q (q (q (w 0x152437284cf0e9a 0x223c43e8601025a 0x20404b81d3010a 0xad60b88ff484bb) (w 0xfcc011805718e5 0x181c1e5813702ba 0x101c1d7807f1372 0x48c2a482b5111a)) (q (w 0x2b9c22a85a30047 0x14c429c875b0b02 0x1804096825d0a16 0x204042888f10fa) (w 0x8c40e980970a92 0xbdc40e407f9106 0x40cc2c48f591766 0x15241c683870476))) (q (q (w 0x1fc5d2887c812f 0x1fc09480e90612 0x1a347648584825b 0x25c43a6861b0a16) (w 0x1b942df41d38e42 0x97610a81d48463 0xe2c1a081d31125 0x21f409486e5048e)) (q (w 0x74e074812d00fe 0x1d342d28dcd088d 0x388c83687211cfa 0x21437281d30bda) (w 0x3e20e9c12d0102 0x3e609485490dca 0x1404366872304e5 0x1694372874d0462))))) (q (q (q (q (w 0x1524002889519f6 0x17044dc81fb140e 0x4a41d786e50b4a 0x3e42f6906d1cfa) (w 0x162422b8106800b 0x74c00281290a92 0x20403f812d01d2 0x35da002c889010a)) (q (w 0x3dea03fcaaf03de 0x130c75940818ca2 0x21632889cb1902 0x3a60b1826517cd) (w 0xe341c382430235 0x2dbc54b875081f3 0x1e1c44141078612 0xa6208dc579000a))) (q (q (w 0x2172080c10101fe 0x4b609f8b79178a 0x24c406a84f91d81 0x3bf435c86bf04f6) (w 0x4b407e80f5194a 0x1a2450a81af007a 0x4042c083d708b6 0xbac81f403d827e)) (q (w 0x3fd44e28621025a 0x2ecc31889cb201a 0x224c01e888d1eb2 0x28414782fd111e) (w 0x8cc11f898e807b 0x28c3af868d0e36 0x2ecc28582f716ca 0x2847ac85850b12)))) (q (q (q (w 0x2d6c83c40a38dea 0x3544988bde81ab 0x40637a8b5b0f4a 0x1aec491834d1e95) (w 0x40a08f9d140a 0x62008b9d0202 0x2074c33301d1 0x2cb20b1c6590cae)) (q (w 0x422b85810a16 0x1bd40b18765069e 0x116c29085808003 0x1a1c0a081a882c7) (w 0xadc2c080431596 0x42842888a050996 0x2d6c000848b1f12 0x48c3ad80e91102))) (q (q (w 0x1bd443f83330146 0x1df401e87ed02c6 0x222c4418a69111e 0x224c3be88828003) (w 0x4051c549007b 0x194c1e089468003 0x74e17b858881d3 0x1443e811b0001)) (q (w 0x13b2000c6e50af2 0x224a0f7c8930252 0x143bc81ef0a92 0x7be000887d0af2) (w 0x2e941c5881d020d 0x1444447824708ae 0x3d642c285890a16 0x101a083c1290bfe)))))) (q (q (q (q (q (w 0x14e4440888d1f8e 0x1a3430d87510a62 0x39fc10682151926 0x151c2a0881d131e) (w 0xc3418e838b0a86 0x91c2ff8ba50612 0x223c39081290dca 0x41e3728721020e)) (q (w 0x1e44083902b111d 0x15e4002812903de 0x643e800106f2 0xc741c98bb31989) (w 0x4a42a4809703a6 0x41e2a49048812f 0x66a000c0011115 0x66e7fa89c5041a))) (q (q (w 0x3aca0f7c64f0d4d 0xad40cd4231856e 0x162422b87f70ffe 0x3e72132c5850a22) (w 0x9ce26384cb0086 0x2c6c0d482b71101 0x26e4246829f026e 0x1324067888d1ade)) (q (w 0x1d7c1a0868720c6 0x204c35b84831246 0xf413287f504e6 0x223c285851108ae) (w 0x28c37a85850b12 0x42bc80050236 0x40ac63b403d90fa 0x1cbc01e8f590a92)))) (q (q (q (w 0x236201ec579000a 0x1b943c386351c7e 0x17b42fc8e710147 0x15e4002887d007a) (w 0x11a4203403d8002 0x672132c4750237 0x194415a89172142 0x6762a48aaf0d6e)) (q (w 0xe540308a4f0b39 0xba6063829f001e 0x8e3ad811b0045 0x24401187431af9) (w 0x1dc1ad861b05d2 0x1704503828f0666 0x181c246815f02ba 0x67444685a51372))) (q (q (w 0x224c1d7854902c6 0x1cbc3ad888f10fa 0x1e1c3be81230dca 0x1de30385c08047) (w 0x42bc80230009 0x39c2011c883007a 0xf62bc80050f0e 0x18042fc80a311b5)) (q (w 0x8c2f6803d1132 0x8e0008579000a 0xf62a185110b09 0xc340848ba90439) (w 0x2e7c22b838b063a 0x3d642c48247174a 0x243c62983768123 0x170404b859f0b4a))))) (q (q (q (q (w 0x1de431a861110fa 0x16247ac83af111e 0x15e400286f50dca 0x28e011803d0002) (w 0x223c2a487791125 0x28e2bc80050146 0xf4397809110f9 0xc7418682ac8123)) (q (w 0x21f41238ba50716 0x28c81580910a8e 0x42d4872f007a 0x24601181290046) (w 0x169483b8107012d 0x21f42f683af0b82 0x1a0404880230dca 0x18d42bc80050ef2))) (q (q (w 0xa6c6b740978002 0x124420340a38dc2 0x37343a180a3020f 0x26e42468a070b82) (w 0xebc39085a50e0a 0x25c83687911cfa 0x42bc80050dca 0x2442f6802306f2)) (q (w 0x3e244918d7a8003 0x1aac3348c62800b 0x16242c284550a16 0x1e1c62e40238f0e) (w 0x16142888b9e8123 0x2f6c41140978b12 0x2d7c0a18baf1752 0x40405f8af112ce)))) (q (q (q (w 0x9dc5d98097103a 0x3d7204bcf5903a6 0xc6443383870412 0x7a45b740a39766) (w 0x385a08dc81d01f2 0x2fc5af41438f0e 0x77c002419d8632 0x248c0ef8d7a800b)) (q (w 0x1d5a10ec34106b6 0x1a9422a84451e4e 0x184c3c3826d0286 0x33c6b9429b8c6a) (w 0x3460689050855b 0xe0a07ccb6f01f1 0x1de457f850b0612 0xba631a87211cbe))) (q (q (w 0x391217ac77d17a1 0x185c4be42f788d2 0x1f7422e8df286bb 0x40ac08d436f9eba) (w 0x223c62e888286e3 0xdde3aa872f18ee 0x4bc03582551685 0x142c44188691292)) (q (w 0x16242c2845508be 0x142c30d89408707 0x2621ccc58b0d16 0x21a4097826b00d6) (w 0x8a41cc845508be 0xe0c2a082f50c9e 0x1b94050872f1106 0xa3c24687550002))))))))) (q (q (q (q (q (q (q (q (w 0x35f217ac3770d02 0x24c203802f0a62 0x1f405b847508d2 0xcd45a18b5f04aa) (w 0x9ac035839b0612 0x220c3ad877d06d2 0x417a81230dca 0x24e3aa872f2256)) (q (w 0xd0c0f08fed13e9 0xa4c44680b9068e 0x67418c8b5f070e 0x123413b812910ce) (w 0x1f5a0cec093051e 0xf41b842558ef2 0x954447845705eb 0x24c2c485850a16))) (q (q (w 0x31b212ac19d10fe 0x1de46938831047a 0x8f417a888e847b 0x21fc12a85410a8e) (w 0x24c094819d0126 0xa6c578888a8127 0x25c200888f0202 0x74c000872f1766)) (q (w 0x24c44985491eb2 0x1e1c635409784ee 0x9ac10e83948203 0x404447846f025e) (w 0x21fc199896b1766 0x6643728f59012e 0x224c2a488830002 0x2d0c65a40978126)))) (q (q (q (w 0x48c30b875b1b1e 0x194411889c4833b 0x22340ce888f1fea 0x1524000828f05fa) (w 0xd6a10ec0931126 0x9ac1ca8341000a 0x404447875b02c6 0x87443f833312d6)) (q (w 0x48c00081990dca 0x224c2a48883012e 0x183c84340058126 0x1d9426385d5111a) (w 0x15241a48fc11246 0x24c00086f51126 0x2445f24005800a 0x220c00085b90efa))) (q (q (w 0x318c4e681648123 0xa6c3c3826d0c2e 0x80444740938dca 0x11542858093012f) (w 0xbf444685890b0a 0x224c4418583051e 0x40cc89610122 0x223a049c0051102)) (q (w 0xb34023808513aa 0x149c007888b030a 0x39bc28380c7111a 0x21fc3d18a130666) (w 0x24444988830b06 0x2204000819912c2 0x2bac04b4163800a 0x24c17e8123111a))))) (q (q (q (q (w 0x2444498163051e 0x6644b088830b06 0x24600288810002 0x3ef4203856d1729) (w 0x349c4a88a490886 0x24e38486e50ef2 0x2e405f89f31551 0x8dc3f28279052a)) (q (w 0xc6440e86870486 0x115c37a803d10ce 0x18541d783f2812f 0x24c04b888e82c7) (w 0x22341bc80051102 0x16247ac828f091a 0x24e04885850a16 0x74c7ac80a30b11))) (q (q (w 0x1944078409798ea 0x224c0e980970616 0x12344468f590126 0x1f1a049c091051e) (w 0xab45b840978c2a 0x169c53e8f170906 0x1c2439080010dca 0x27e2051c0051102)) (q (w 0xa0c16d83371276 0xdb474040f18e12 0xd5c051814f030e 0xb6c37280f10a4e) (w 0x220414180010a0e 0x34242dd40a3800a 0xb6c16689b5030a 0x20c3de41658a0e)))) (q (q (q (w 0x59628382db02ca 0x3d74564831d0711 0x245c32e85891eb2 0xd047c489230eca) (w 0x40488c7502ca 0x28c44980051102 0x22320e9c09310fe 0x444781d3087e)) (q (w 0x28c44980051102 0x222a0e9c09310fe 0x21a40358097010a 0x222042c2db0256) (w 0x21444681c1030e 0xb6c051889303a6 0x437a809310fe 0x21604880051102))) (q (q (w 0x22635d84c10bad 0x1a2c7a090411d11 0x8341c540938b16 0x2e7c3ed8179046e) (w 0x2f842e040938126 0x58c30a83af08aa 0x2afc2ec888b0b3e 0x1bd41df83c30126)) (q (w 0x25e2a185470332 0x13342ee80410125 0x21a40358089012e 0x1b94246888d1d8a) (w 0x24400081990dea 0x29cc32785430a8e 0x30b43bc888f0e42 0x224c00288810a82)))))) (q (q (q (q (q (w 0x3422044c0850a92 0xb6c28387f10106 0x152444983750112 0x2204000872f010a) (w 0x160488129000a 0x26e2041c61513c9 0x11cc636408582ae 0xebc0a18d9f0a2a)) (q (w 0x1e1c12f81bd0c6a 0x17c42fa85cd0e5e 0x22600080050bda 0x220a048c5f5111d) (w 0x22600280910112 0x224048c48d1119 0x17b4174825e8113 0x223c2e68089000a))) (q (q (w 0x24e04880050bea 0x17344cd82711eb5 0x9c444940978bea 0x22400285f51102) (w 0x9c448740898126 0x22404840939192 0x2463bc8af68113 0x28e0ab83af2229)) (q (w 0x1b94051810111ad 0x40600285f10002 0x1400080a3012d 0x24604480910202) (w 0x44ac13685490045 0x1b94397888d1106 0xa3c00285ed0002 0x20a2011c0910112)))) (q (q (q (w 0x25e1478eaf0ef2 0x224a049c6810125 0x24c00285ed0faa 0x8c0488089012e) (w 0x2c0c04140239102 0x2460ab833305be 0x17342fa80fb11b6 0x236404880fa8127)) (q (w 0x12042c0850126 0x13bc0024091935e 0x2440ab89b90127 0x8e04480230002) (w 0x8c000819d1105 0x24c044c0230252 0x2460448090812f 0x25c04880850919))) (q (q (w 0x4a404480050002 0x97c00240238046 0x389412b88b2810b 0x24740d982d68113) (w 0x1ec4048c6dd0d9e 0x1f2c88a85c106d6 0x17b437283af15ae 0x21431a8023000a)) (q (w 0x25e24680858002 0x12e2051c7ab0381 0x16ec4198ce707c2 0x28c24980c70396) (w 0x141c16d870d0dca 0x21400285ed012e 0x21604980010046 0xd5c0e2821b13f1))))) (q (q (q (q (w 0xa0c740873105b6 0x17b4372848d05b6 0x8c0428187000a 0x55c24640018002) (w 0x444440059372 0x14d43728bd88003 0x401c203402389ca 0x11ec01187851c3a)) (q (w 0x4011c53509ca 0x24e6dd8dc4810b 0x5b438d823f17f5 0x3fd4557807f0336) (w 0x134418489da812f 0x28e123872112ee 0x1a341c2864f1bcd 0x39944bb861b0612))) (q (q (w 0x91c29a86e51126 0x4ae807903e8203 0x220a080c77b0201 0x220a02ac4e500aa) (w 0x15602a81798f12 0x194403f8e051c6d 0x91c37280a31126 0x41b429a84e5111e)) (q (w 0x21443e800100aa 0x188430f812a80ff 0x35dc4e58abf2142 0x41b437a88930ca2) (w 0x91c000877b010a 0x1fc447888b10fa 0x28e042800100aa 0x4ae1fc804b07dd)))) (q (q (q (w 0x25a049c0931105 0x11542c98541056a 0x24c44986510d16 0x41b437287490c36) (w 0x14d46cc86d709ca 0x3fea049c179111e 0x186c2e4875103f2 0x1b9414788931aee)) (q (w 0x2b6204bc247075e 0x25c449887f1af2 0xebc1cf888f048e 0x14d46cc86db0dae) (w 0x37c16b40938126 0x1fc3bd8092812f 0x21443e80010146 0x4cc772407f911a))) (q (q (w 0x15602a80008127 0x1a2c7a0861f02f9 0x5e6262892c8147 0x5f64e584c51389) (w 0x19444e581791389 0x2d642018dd682f3 0x1dec4bb8a490ace 0x66e29a86e50e42)) (q (w 0x224c1a4817d1c69 0x222c1bc828f0336 0x37c45ac417d911e 0x224c390877b0ace) (w 0x66e29a86e50692 0xe140f080212025 0x186c1848da518c2 0x14d43728e6512ee))))))) (q (q (q (q (q (q (w 0x6740bc8892833b 0x223c0be819b175a 0x6647f6888b0046 0x8e02a800100fe) (w 0xdb47a280f11f09 0x1dec38489771492 0x1fc37288811126 0x429a805506f2)) (q (w 0x21fa078c0850046 0x5947b68f4b028a 0x6641a083450696 0x3b0c6bb41659102) (w 0x4c4434824b0712 0x1c442a085950246 0x11540b28929138a 0x2afc85083c30146))) (q (q (w 0x1bd437289cb01d2 0x19442d085350332 0x3c4445888f09ca 0x15403f8023010a) (w 0x101a011c25f0002 0x32a051c46708e6 0xe7c36d84931232 0x14d427286151b32)) (q (w 0xa3c011807f0002 0x366436d808281e3 0x429a887f02ae 0x8e011807f01e2) (w 0x223203fce9707f1 0xd6453540238046 0x3c624680228107 0x1b6c368860f1db1)))) (q (q (q (w 0x1d445c882aa82cb 0x21840c689f882f3 0xb5c088822a82fb 0x223c08088928223) (w 0x7d4017410190fa 0xbe04c809507e2 0x12441d5817d02f1 0x1b4436b86df0db6)) (q (w 0x14d43728b3b1aba 0x32f44fc409589ca 0x362c36d82e518de 0x182c2728b3b16fa) (w 0x2663c285351e32 0x11f403d8061005d 0xbe091812510d2 0xa0c04bc18f012d))) (q (q (w 0xd041a488810e1a 0x3c1e9802f0716 0x40404a80c70192 0x139443e888f048e) (w 0x40788023010a 0x11ec044402f80aa 0x3f2a02ac60f0f0a 0x2160c382db0e1a)) (q (w 0x3574249816510bd 0x71a044c4e51676 0x2dd473d89c7053e 0x5941fb85e508ca) (w 0x1541e9818900c6 0x22406380c9001e 0x156272860f0a6a 0x401180f1005e))))) (q (q (q (q (w 0x17941e98d8c805f 0x19a404c86ab0432 0x3b9423d8e250266 0x17b429a8a690f0a) (w 0x401780f100aa 0x87c0e3402f8046 0x29140ee8b01124e 0x1b4c1438285001e)) (q (w 0x3a5c1e983ee80ab 0x362c5ee80c7001e 0x57c000853509ca 0x1704002864301e2) (w 0x16944dc83af0c0e 0x63728023005e 0x177c002c44b0cf5 0x1b5c81084dd044a))) (q (q (w 0x8e38487710ee6 0xbe2af84e309a5 0x32f42f08a2303b9 0x3ea436a87270e52) (w 0xd8c3c08665166a 0x2aec36b802e8113 0x1dac2f240958e1e 0x32458a40999a02)) (q (w 0x40628d873881e3 0x59624784df09a5 0x26fc1a085410ec9 0x199c5a34179859a) (w 0x63636484d282fb 0x66e1a080e305a1 0x6a20cec9eb0945 0x5a480b41b3802a)))) (q (q (q (w 0x72e30d8d46837b 0x74e2ad852d0b29 0x1a320fac4150c5d 0x642100c61d0bfa) (w 0x86e2f185e100a6 0x2d5c56d8b0d1671 0x8ae3bd8d1a843b 0x1ee2118cb830e99)) (q (w 0x239c125823110ce 0x4468887308f6 0x8c629787230142 0x3a11ec9e311e5) (w 0xf947258b1d02be 0x90e70984d507ba 0x90c469823d10e9 0x48c118847b1f4e))) (q (q (w 0x3b418485930262 0x4cc0778339021a 0x1d343a481ff0b2e 0x8f2121c7230a5e) (w 0x234c43a824b88f6 0x1d3418482431382 0x48c09982310e46 0x14bc2c985970262)) (q (w 0x22c418c824a8487 0x43426b88d310ea 0x1b0c36486e70a12 0x4cc09882310486) (w 0x165c09185930e46 0x444242318a5e 0x92e05088868487 0x221a12ac4e3110d)))))) (q (q (q (q (q (w 0x4c4816427181c6 0xab602982d68537 0x134a174c5592241 0x32c59d42f58792) (w 0xbf624784df16d6 0xb741c789b51685 0xce637888f68617 0xbd62ae84e305e9)) (q (w 0x1a841abcd11001d 0x138c23283c91a42 0x15746a843718aba 0x1b6c2f5437789c6) (w 0x134a1c1c70b09a6 0x1c1c78543898db6 0xe6613b8eec871f 0x6321dec5570461))) (q (q (w 0x1c1c017418d8d86 0x19c41ea8e86805f 0x189430e8f6a8787 0x259450f84c687ab) (w 0x369c62087e087af 0x1c1c2af907a87bb 0x20bc0298f9887c3 0x1c2c1e5817c8823)) (q (w 0x105e1928fd882fb 0x307a210c61b0e79 0x2d2216c235046e 0x2d624b828b01ba) (w 0x10fe36986df09a5 0x110e46180a11181 0x1186084884f0c65 0x2492144c28919f9)))) (q (q (q (w 0x148c60387390e2a 0x1ae40e585c488df 0xc6c14c8295026e 0x28400088e08397) (w 0x13062b4840688eb 0x20543f044c38ade 0x23c3ee44c9878a 0x13461e28b8b1026)) (q (w 0x4ec62781e50351 0xafc13e87dc89cf 0x13443308c4710a2 0xe12268c0070dee) (w 0x18d454e44ed8636 0x14064a6855089eb 0x24b21c7c55f071d 0x91c100450d8692))) (q (q (w 0x12d4285873c8a23 0x3f5228ac3a10b66 0x4a46a74539803e 0x1c843bc8afe8aa3) (w 0x140632d85008aef 0x9dc05e80c520b1 0x160e21c898e8aff 0x1c1c22684511d99)) (q (w 0x1224251444d823e 0x16762998ad28b0f 0x28622dac7e90499 0xd3464f45b98a46) (w 0x176469885d68b77 0x174628e8a328b7f 0x34322eac5230e79 0x146c52645eb8a1e))))) (q (q (q (q (w 0x18c60998adc8bfb 0x2ac2319c52d0b2d 0x197e294864994a6 0x1c4c1a48a2d1c59) (w 0x19be23e8a928cc7 0x16fa33bc71314e1 0x17dc15a4691902a 0x1a7e37684b2856b)) (q (w 0x2112359c0b715c9 0x1c761828325028a 0x263a398c28f0195 0x145c18a8329104e) (w 0x37f239fcae10a56 0x155c6fe47438aba 0x1ca470d8e868e9b 0x199430686d50e4e))) (q (q (w 0xcf2394c77f1b9e 0xcf617d81d706ce 0x27da3abc77b0461 0xca439b47659db6) (w 0x2bd23b5c109124a 0xa0c16c8a8d009e 0x28647c1873e8f23 0x34ba39fc61d0e26)) (q (w 0x2de23d1c5a120aa 0x1ad439c47a594ea 0x145c295898e8f53 0x20d23d5c3150652) (w 0x22d23dcc2a71d8e 0xebc6f147bf806a 0x91c81d47c19bbe 0x13b612384ec8f8f)))) (q (q (q (w 0xe9a3e8c6b915c1 0x9dc71c47d39016 0x1f5e50b91008fab 0x13523edc53313ed) (w 0x16023f4c44b089e 0x14b420345558aaa 0x1fc63df87ed8a66 0x2faa3fbc6ed1a29)) (q (w 0x16944d148038a66 0x1fde24987f69023 0xfca411c3130379 0x1cf2414c3d300c2) (w 0x118a415c3290c4a 0x20ce2c58585086a 0x387a41acb770579 0x1ea241ec2450642))) (q (q (w 0xe8475547a98a16 0x392a420c4a50946 0xf3c87248458aae 0x124c06384b690a7) (w 0x2ac00748578dda 0xc846a740ab8062 0x219e3bf8c5e90b7 0x21ae28d8cab0b15)) (q (w 0x1ce231fc63f17e1 0x166a436c4f901ea 0x1a443f0486f8226 0x15ac68284d88d23) (w 0x38c2478e0b17da 0x38406d800e89b3 0x2406548719a46 0x21ce23b84068197)))))))) (q (q (q (q (q (q (w 0x18846bb81e11b49 0x21ee13e81bc90ef 0x6e2144c289072d 0x6e62f085e300a6) (w 0x1bd47a18afb098d 0x225e2398d62912b 0xd6638783591469 0x226e12d8b431d71)) (q (w 0x3c42451c3ab080d 0x15ac20348a58c6e 0x16e630d85b89157 0x1372456c22d0d4d) (w 0x12d2458c0e30e1e 0x107c29e43eb87d6 0x22d638487669167 0x1afc24481bd057d))) (q (q (w 0x22e63c08dce916f 0x1114220892b0e9d 0x1d3e31c8f108883 0x34ea46fc5a117e5) (w 0x15c420348e7988e 0x1e1c44d49058ad6 0x1c1c6588ccc9137 0x4bc03e81fc923b)) (q (w 0x417c25141fd84b2 0x1df448e42598942 0x1b7c16484dc923b 0x134c1df85d68593) (w 0x179a493c4830d76 0xf3c2d28607044a 0x19e633c867d0e16 0x8aa23ec47d1bf5)))) (q (q (q (w 0x9f417c422b8abe 0x24a63838c2a85f3 0x5f2496c66b0ade 0x1c1c3b3417d8c0a) (w 0x24ce1ec8de0925f 0x1c3c14580dd05a5 0x18c1e681629277 0x25067e88fe282c7)) (q (w 0x2e9a4a4c533080d 0xc7c1a840eb81d6 0x259410a90c9131e 0x207440087130ec6) (w 0x200e3c5880286a3 0x1422065c00d0195 0x1422019c4b30066 0x78c1c5494d8d8a))) (q (q (w 0x3b60768ba692a3 0x254e4e28b211fe9 0x31ea4bac7271a31 0x1de469349778f02) (w 0x3a6411389f092fb 0x1de44c6c7210ee2 0x26447c7499b8dca 0x19f6113867c9323)) (q (w 0x26961d88c3709ed 0x944d9c047001d 0x239c1ea49b5814e 0x2e439c873d0d6a) (w 0x9dc37b85f516be 0x7cc1bf43d5864e 0x1ae420b437f85f6 0x1bd419c49bf9456))))) (q (q (q (q (w 0xefc8218c668673 0x38c26b84d50dbe 0x1c341e990fc9383 0x192c27e8f249397) (w 0x17040ae84bb0852 0x26e424980c714fa 0x3c375870d075e 0x12ee2d289cb1b92)) (q (w 0x37524e6c49913b1 0x18044cf88f5172e 0x237405b88a7048e 0x2efc15585271222) (w 0xe8430d81ff0c72 0x16940ae85c70b86 0x12ec47486eb0506 0x12644f444bb8c0e))) (q (q (w 0xdb433e85e2914f 0x1c3405982a70586 0xb1c3d349d18506 0xb5a3d3c283054e) (w 0x1c340c58acd044e 0x101c59e89d0844f 0x268c16b844b05f6 0x1bac14185a50e1a)) (q (w 0x125c24986d703b2 0x274624c80b1015a 0xa0c17d82c3054d 0x1094792864a8587) (w 0xa7417dc5c70b86 0x1c340598b1b065e 0x1b5c0ec86eb0b4a 0x126405884970926)))) (q (q (q (w 0xb0c4e885e28163 0x169438680ad0162 0x2cf420340b18dd6 0x268c2f1844b158e) (w 0x2c43708a290e56 0x1bac38685a50506 0xbea059c1d903b6 0x1e9c0538b1b053e)) (q (w 0xbfc39583010166 0x2c437083030e4a 0xa0c2d2870d03b2 0xc8446840b18dd6) (w 0x1c4439b87350a52 0x31c05684bb0dc2 0x186c0ff82ab177e 0x7740ae8ebb0b86))) (q (q (w 0xa0c2d2870d0316 0x19f2059c0b10dd6 0xa7c3b485c30c72 0xb5c16986e103ba) (w 0xa0c05380ad044e 0x268c22580b10dd6 0x1c342d280b30bc6 0x170c0ff82aa815b)) (q (w 0x89a059c6eb02ba 0x2b405981dd01b2 0x2b614185a50162 0x16944e58dc9001d) (w 0x150414d40ad815a 0x1bac6c240b18a16 0x57c537800e8167 0xc8444141ff801e)))))) (q (q (q (q (w 0x57c1dc85c8844f 0x181c056429b8dd6 0x25e3868096815b 0x43fc528815d177d) (w 0x92c442429d8dd6 0xa7e1908ba48497 0xb0e24880cb0971 0xb4e56381db0e59)) (q (w 0xbee243851316a5 0xf5a17fcfdb05ad 0x3d0c2e7888d030e 0x1c24285ed098e) (w 0x13ac4f743018dea 0x1d841058685087a 0x10643788385115e 0xc6c49c87131a8e))) (q (q (w 0x1ba41d7874e8417 0xeac23983f88607 0x824207898e865f 0x31041c683870e7a) (w 0x10644f642099b4e 0x1bc449c873702f6 0x1c4c39c84eb0e26 0x5ee6d48af3087a)) (q (w 0x5ea1dcc6e91b61 0x79439b43d78642 0x64224cc31f070a 0x114c386804d0446) (w 0x39f2026c5e10bca 0x1e046724453a0da 0x173e37689948977 0x1d5a2f0c5612061)))) (q (q (q (w 0xa34075467d8ab2 0x1a163718a0681d7 0x25b2395c5331be1 0x1c9c174472d89ca) (w 0x1d3624a874c85d3 0x225a337c1310cdd 0x138c429474f8c22 0x16ee37e85ba8eaf)) (q (w 0xa72220c56f0881 0x1df4610429d86be 0x15ee3c3857a86bf 0x19123b4c78718c5) (w 0x1bfc07446458e06 0x226384808881d3 0x3cca226c5750899 0x184483f47a78d9a))) (q (q (w 0x35638180d490a7 0x139a10ec78b0439 0x1be481a44e78be6 0x22be3808f78912f) (w 0x249a473c70111cd 0x17cc71549278d62 0x2062fb80808be7 0x198a39fc5fb0e7d)) (w 0x10b47ae46638de2 0x13bc3c58b08885b 0xcc45288a45044a 0x4b6ced71306)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16980287575),(2,1080995317645107374),(3,6980034645),(5,1040455223477985427),(12,10773348923201055662093),(13,855785096552431751),(17,633902377990552206066352316566),(23,1148541614467727558),(25,41543324325933788479261859339272626310),(27,5111761501465224958596606862622853),(30,53332421566496),(31,3689691127350883926025),(38,4827787959671130988326630935019688),(42,4706091024656324719862899564380292),(46,14610393298168948572204),(47,77380144655278989490208928),(55,3984951616471996637201),(59,9003074084491283415236),(60,9408965512751395758175),(63,8560302679978654859400),(64,38387748713329258184122390),(65,9224241334949502181530),(66,1040435979809628329),(68,9408924972660920164535),(70,9408979022453518639324),(71,4353872999242873102374),(72,8375677594009993519254),(73,9445818456959310536897),(74,9408852905718818807991),(75,1040435979809603719),(76,631419546256445733528854118550),(80,16979255381),(81,16175022289),(85,98417364869254),(86,127008962437301),(88,1153045209396535389),(89,8892375604550803300525),(90,968374535534575763),(101,12080816263),(104,1787976884513071108),(106,15089860038491833032708),(116,4169432591651232735311),(117,118210050556051),(118,986406527840714899),(120,8449568153646822473861),(124,14905478154053029838880),(125,131956832239721),(128,563017030140862524),(130,51131653275669),(131,117112150016204),(132,224854020571180),(133,74357830281905344559308966),(136,4990062079387739507065241734529185),(140,8560302678877800636552),(141,34155475169369098644021280),(142,175650282145914884),(149,1044953874766004359),(150,257522056647699677509469937670),(161,76473450484245892672528553),(177,8449568166842706763911),(178,9076811516241478590662),(181,55617266090229096805867612),(187,255033179546521786635035754500),(188,534855083523314634201018392686),(189,38388006963242141405921340),(190,1085494519158989007),(198,1103503968993730758),(205,9076766459352336187455),(206,414377898989232148),(208,4612217497064990793783),(217,3837138962656239099909),(219,4169432591649823129647),(220,609138438975003871658649239729),(222,17531453724441157293981700),(224,1040432131384615062),(229,70126147029208501911461908),(233,8302021240249244057760),(234,4648863265240792809516),(244,508942495712141344),(247,8892393620597372223599),(250,13429734148748914237484),(254,7674764375102714142865),(255,70126147164364877029589126),(256,4612194985665198686249),(260,309512818435974972918651650080),(261,4686036000755103023157),(263,531454995955310607),(269,609138438975003871658447847592),(270,8892344059559383834784),(275,12885925949),(276,131957436235919),(277,77078356133924276428005582),(280,9445872500154973249752),(286,72543444770686604279021585),(288,1153060608063275196),(289,16979255380),(292,4169450606599229218833),(293,16980295892),(296,648580473110831136),(298,15101272150),(300,30226540096645993136242764),(302,4649079440771954163756),(303,15436906601),(306,14631444625),(308,563000534983155748),(312,12282159190),(313,292184680348143175578266746956),(320,9408924967160811790390),(324,633898145016045481903657509043),(333,8707894651364148945029),(334,1031430430359216309),(335,563012080190693408),(337,846777897163456660),(342,74356280566225577106915463),(344,68726724984883),(345,486445391383273513),(346,4685981958111276490793),(348,34088551759894),(352,105007051751446),(353,73752555643291295095881863),(356,74357129229051205103542439),(358,855785096552431766),(361,76776087835077566113988807),(362,9076653869361651949718),(372,9445881507354026451127),(375,563009333223497749),(376,4686022498755535159343),(377,9408979020804116955332),(378,1108009217821393103),(379,8560329700476303057032),(380,4501284810151336271898),(381,563001636575420442),(382,9335065929424987127954),(383,74356022311808544502235286),(384,55314591818892077032988757),(385,1085494519158972589),(386,563017031214342189),(389,76471679385118693416771734),(395,1135006070466060309),(407,8892375597403105501320),(412,17047404663),(413,138551351550132),(414,1148556456263917743),(415,9445746397715198877729),(424,2576175540340363560794296261517366),(427,8560262142083242016902),(428,7932969249239809179798),(429,12953575596),(430,9445881516150320914601),(431,9408979022454189777089),(437,12819292332),(438,140200551833772),(439,152462619095646757928017173000394989994024),(440,1044958823038181559),(443,1153045214095073440),(447,12819341489),(449,71939609662750368669941926),(452,9076820523440800456902),(455,1148557009174143191),(457,571992889958408224),(460,30240126844950),(463,1031448024491663508),(474,1031444175731146949),(476,75566940564456010818404530),(478,9445872500154771898583),(481,9408884439714182652111),(490,37783101291039162913693736),(491,4686036006255144214590),(494,14610384306913283522592),(496,1148557008301646014),(499,4686004449718382747689),(501,8117540287063730061449),(511,1148541615004565708),(512,224306412503116),(518,4612235519711716900941),(520,1148550411634647175),(523,562979093835259945),(526,131406270963909),(528,130300517253180),(531,127008694296791),(534,277325772619590373231521382449),(543,999917878962077875),(544,9445881502405955821775),(545,1139528367697477686),(547,139103053717710),(550,9408807865323961450646),(553,131956831748201),(560,37480722248663321169739820),(567,37783101318063511000547374),(570,139103254085719),(572,123709689569425),(574,1153061707440652433),(582,139103724535895),(588,563017027993190445),(589,1148538315932745878),(602,990910679573102740),(605,140203907473601),(606,531458844581601302),(608,1148540514956067020),(609,140202699579596),(612,25994783133577488414113798),(615,1153060608667254972),(616,772461571086626475855630899801196590480888147507484606468),(618,999917878962077846),(620,9335160505567052210359),(621,123709488226454),(627,463926289976598566),(630,4612194960923569856553),(631,16108011625),(632,52232909922324),(633,42540184495352216104079571086353113257),(634,1139543212379906212),(635,127008023158934),(640,314470321470442572765213671500),(643,959367338091946117),(646,572017630178107414),(648,4612194985665198825513),(650,534854477731978009061391564837),(659,1031427681043259561),(668,255036504018761268568699232277),(680,572010483352567863),(681,1031430429688012936),(682,866596112242166784197556568142),(699,1148557009375502524),(701,1139543212245393596),(703,292179844312697205351096950790),(705,28715308972093318854197292),(707,50583239294995),(718,9445746394417000456352),(721,106115288703030),(728,35667407328750516205969490),(730,19344953156848290564997136),(732,130300651741281),(733,69826370822199),(734,1153054011261837488),(735,807172572984498698003656917070),(738,1062977070777794724),(741,68726725189692),(743,959370087072440467),(744,436895896656183316),(745,38387933203293494263472198),(746,68726725287996),(752,123709488275639),(754,1071984270166769830),(756,495452590638030889),(757,68726725288027),(761,463926290647785513),(766,563009333559468052),(787,12953329760),(792,9445746394417134698689),(793,77379554490088964776173728),(799,9445818460806594298029),(802,391843407506776071),(804,563000536660934676),(810,4169432591651031146543),(815,68725181480980),(817,4686036006802416959543),(823,123709823836305),(827,572025879736918108),(828,9372026984762030350542),(830,1148557008301678808),(834,1139538264443338957),(840,19608344260406572436241153116915220524),(841,596759340850327303037004316812),(844,4686022498752313917487),(847,8117540287063797563573),(848,999917878961954963),(857,972894630654484501),(887,77380587593332633129058480),(910,563012082606710829),(911,9408695262138332397718),(916,9408924972110761935017),(917,1153045214564884685),(918,1099002018432434381),(920,81923415244853),(925,1148555359436914863),(927,572025880072560741),(929,74357239914028594649227399),(934,9076811514592278274183),(935,1153054011127603376),(937,35667149065308140458000406),(939,1085494518890553540),(941,9664471073),(946,623995533130310267332200112324),(947,9408947495606255362220),(948,9335151512112028197038),(949,1012672735568818532255474860078),(953,1153061708313116862),(954,113260906021007),(968,1148524020133961863),(970,213856219611140),(971,53332018872340),(972,216055242866692),(973,218254266122244),(974,9445602263833815408807),(975,213858904293420),(976,222652312633348),(977,35667149065325183559393312),(978,4612140932571314167849),(979,76473819441645366543835308),(980,121504424288316),(981,563001085946994734),(982,3350793),(983,1153061707239112815),(984,12282159236),(986,3252503),(987,77380587377133459648290849),(988,40546159962453105763689113651246317716),(989,3350807),(990,100615448477828),(991,990910679572848773),(992,574473397201542190603923783812),(993,12080291861),(995,4169428067156857503780),(996,2361467000100808409132),(997,1085493417432424617),(999,3350821),(1000,563012082606768179),(1001,1787975236655292420),(1002,562985691240636452),(1003,74356059178275094559817878),(1004,37783101313563761207640132),(1005,41875631369449486008200268956508528836),(1006,216057927548972),(1007,648580475258634272),(1008,217707194990636),(1009,9445881516150320717996),(1010,222105241501740),(1011,9408695262688423854230),(1012,1076479072627450006),(1014,123709890928846),(1015,3350833),(1016,8302007727800624390277),(1017,213861052039244),(1018,216060075294796),(1019,972894630655205523),(1020,3187007),(1025,72846082639509208333557920),(1026,4665409825786960047547857780129925),(1028,3219781),(1029,3252549),(1030,3318085),(1032,8560329707622524969126),(1034,3252551),(1035,3285319),(1036,3318087),(1037,9335137996365948010660),(1038,222657145061452),(1039,9445872482560169549984),(1040,217709342736460),(1041,2535452245765937192140834678652932),(1042,216060880781411),(1043,38387896309805347112812591),(1044,8560329696077518348423),(1045,68727060791341),(1046,3318097),(1047,1148550411634647238),(1048,9408979020803647176885),(1049,101553901355201108105232400),(1050,311996555573052452087250911254),(1051,3318111),(1052,8523251547150365327510),(1053,1112492474403037332),(1054,68723839148049),(1055,77077913330979720920457388),(1056,633901773564567340621071032340),(1057,3984965149811403989012),(1058,9076811514592278274198),(1061,1040457421158785193),(1062,2990417),(1065,9408979020804116873397),(1066,567041827846159126976353247292),(1067,990910679572979859),(1069,572025876515315744),(1070,3837377668281373466665),(1071,117111210000518),(1072,1139534415078260870),(1073,1085493419378909320),(1074,8892362091552226476165),(1075,77077913376038260135559344),(1077,563003285440143392),(1078,37783433291900095455445025),(1079,77379554490087314971680919),(1080,1040453574210543748),(1081,1085491219885859022),(1083,572019281996062765),(1085,16624611785777595736539140),(1098,4990047236500343923830607028346962),(1099,4685981958661636407358),(1101,1139543212245393585),(1103,1148550412171428044),(1105,119861063303365),(1106,9003096602489420095684),(1107,74357940935341589365407891),(1109,122609976590540),(1110,8892402629997261094961),(1111,4058752127205888016406),(1112,999917328870719671),(1113,1135030266232520913),(1114,9408924967160811806892),(1115,2393534808124926451710785698840580),(1116,9408965510005369061569),(1117,35667370430758769427669039),(1135,563012082741321796),(1139,3837386691972967055367),(1154,14967038156),(1163,463924093772251215),(1164,70126147164368727669645445),(1165,572025880072405054),(1166,9408979014206107541697),(1167,67626139820100),(1168,563009333223923780),(1169,69825297276990),(1170,37783101318059662709833774),(1171,609133602681357481412095959123),(1172,9408979020804720935127),(1173,1153061708313116883),(1174,1148557009375387855),(1175,9408924967162288283820),(1176,51682885394454),(1177,8523368657784918950023),(1178,508966138500735024),(1179,9408852906269715611798),(1180,69827377725500),(1181,968375087236694163),(1182,972894631594729605),(1183,486444288650321940),(1184,17282012711228561125202492453550333956),(1185,9445881518900375175340),(1186,1148557008704381135),(1187,4353927054535982620742),(1188,1013431426824708302),(1189,77077913186856835860447377),(1190,9039904516195934159002),(1191,9408924971011249922217),(1192,292768064733552672),(1193,455617248347862551842549194846),(1194,1148557007965921461),(1195,9408979012007419617453),(1196,17114325164),(1197,508967237945262128),(1198,1148519072331514006),(1199,132506520756388),(1200,101709120978984),(1201,9076843046387410722982),(1202,572025880072536158),(1203,30240126828564),(1204,572022031244836947),(1205,101716972797992),(1206,567044547191351981093481144425),(1207,572025880072536126),(1208,9445881522748867313852),(1209,122060287959175),(1210,633902378211994207992644591822),(1211,9408924972110560370878),(1212,1035953273654026336),(1213,69827176546366),(1214,1148557009375371469),(1215,1008928926910283980),(1216,387322213545590788),(1217,106115355779241),(1218,990910679573176468),(1219,1071984270166843558),(1220,105007722922016),(1221,42041906573270440252408935167459459104),(1222,77380661434359821083853020),(1223,3320765255823988736044),(1224,77078245457959033134047404),(1225,9408979023553701093565),(1227,77380144655278989490192553),(1228,118210855846020),(1229,77078356160951921304895701),(1230,970583076095590595141503926313),(1231,47834460618772),(1232,1148541612990840974),(1234,1040449725718372535),(1235,1044953874564694152),(1236,572025879736934494),(1237,1108004270019068039),(1238,15301746793),(1239,16107995241),(1240,572010483352526896),(1241,83022926913668),(1242,10134659209),(1243,118210453495989),(1244,127008962683044),(1245,572022030372397118),(1246,77380587593335931865440464),(1247,4612194960922965811241),(1248,40878264100173257507301720087975493735),(1249,77380587521269540660576461),(1250,572019281996005438),(1251,1040432680804884615),(1252,5192928284428424283132887354212540),(1253,1044962122311065735),(1254,74357940935342691024519315),(1255,544758907138607916221928480809),(1257,7932928714643804045462),(1258,8892199939422498898056),(1259,68727664812085),(1262,121508719468666),(1263,9408947493956988068030),(1264,571992890495352870),(1266,1044961022799683748),(1267,619044377583625475740123840644),(1272,9445881522749001547998),(1273,31133160660864922755940356),(1274,2140029502323630850052),(1275,623995533130310267332200071364),(1276,139100905971886),(1277,68727664771137),(1279,32989040255012),(1281,37783101313563761207377956),(1282,572010484829143110),(1284,76473634987712128386293907),(1285,531458844581601318),(1286,571992890495377446),(1287,3984965149814021595204),(1288,75566866777478066511241399),(1290,3837377660034230853670),(1292,69827377856604),(1293,1035897740867706950),(1294,53332018872373),(1296,8855464076159572877366),(1297,633898146676441616215547707565),(1298,9445818464106941382829),(1299,77078319244940828349309135),(1300,140204578291884),(1301,563017031214440493),(1305,414377898519330836),(1307,554007629043908630),(1308,74357940935341591244529842),(1309,38085258954455229361668140),(1310,563017029805252677),(1311,32989308690452),(1312,81919790981188),(1313,9002857885867559002276),(1315,33854018585804027250196524),(1317,35667370430758767011749926),(1318,563009333223923732),(1320,106115557138606),(1321,68725651431484),(1322,563000536661000252),(1323,9408947493954839863391),(1324,9002839869819446468756),(1325,77380587552798587014054061),(1327,53332622876704),(1328,83019436843078),(1329,9408965512754617868478),(1330,1148553160883396798),(1331,122606351818844),(1333,9224227824150620070042),(1334,9445881522749001547966),(1335,8560320698775009263749),(1336,563017031214735452),(1339,563000534983155732),(1343,1148553160883421371),(1344,53332153114644),(1346,463918595878346759),(1347,46733271162933),(1348,9076811516241478590614),(1349,4649007398023202455628),(1350,1148524020133961878),(1352,554007631661555782),(1353,1013430876867526816),(1354,274748717414916102),(1356,8560262142083107954821),(1357,9002984003701568995476),(1359,454896551404675113),(1360,68725315903508),(1361,5172633493308612027649046307143830),(1362,9445818464106941358256),(1363,4353927054535982473286),(1366,9335137994715808047252),(1367,572024230469492830),(1368,68725181661204),(1369,9076879066384309231657),(1370,9076811514592278274246),(1371,9076770979995400183955),(1372,972895730301067411),(1373,9408965501208202059959),(1374,9445881521099733999806),(1377,73752887558569537844977832),(1380,38387490413869084560539692),(1383,9408924951217289207968),(1384,4538430527368699109446),(1386,9445872500154570481824),(1391,69827377668149),(1392,563017031214735420),(1393,4612194982366663966756),(1396,1040448615468048421),(1397,9335137974922451017888),(1398,8523251547150365376687),(1399,8818075149170713051206),(1400,55528894382085),(1401,69827377741886),(1402,9408708773487305965734),(1404,846777897163235461),(1406,105014636109975),(1408,9076843046387410083975),(1409,1022420481855627428),(1411,633902378027517761154866208951),(1413,9408852906269715513494),(1415,131956697014313),(1416,9445818439364641202336),(1417,936845490254913671),(1419,9076874545743393079471),(1420,9076626847213997645974),(1421,8523251547150365401238),(1422,1112516666678870180),(1423,8560329700476370092167),(1425,4685981960860727042096),(1427,69827377668161),(1428,69827377725505),(1429,56631627399206),(1431,131951059410985),(1434,1148550411634352305),(1435,8892371098751481725064),(1439,1148541614467588280),(1440,9445746396616224137249),(1441,139101174472878),(1442,68725181661237),(1444,8892371098751481217159),(1445,77380661402831873436532908),(1446,1135033556780195901),(1447,77380661402821421431185430),(1448,3689754181594427990020),(1450,9445881516150925017260),(1454,1035927981732978822),(1455,32989040254996),(1456,574473698252265855907775185030),(1457,70126220793698691430146184),(1460,37782363340203724858834988),(1462,4648867771589668995111),(1465,77380144799411771899838671),(1468,454896551270432809),(1469,33853944789819433645621292),(1471,4612194980714644938793),(1474,9002857885867424759941),(1475,1747442840008957956),(1476,4612172464368527310884),(1478,508960089911697440),(1479,465521072037195040879723323460),(1481,31131979875570177766735876),(1487,1837530776884428881),(1488,572007736318550042),(1489,463926292258414633),(1490,508942496047636512),(1493,490942942623146004),(1496,53332421550148),(1498,572010485097603104),(1499,1148557009375387838),(1500,1153061709319692478),(1501,9445881522747390746814),(1502,106115690905654),(1503,9002880406064719110308),(1505,1153060606586691772),(1507,8191322747111268819079),(1508,140204712845505),(1509,35737148137504),(1510,3837386691973973729321),(1511,35667149065325183895003177),(1513,7969930302377627287687),(1514,77380661434362020106969276),(1515,1148536666665402575),(1517,69822679752751),(1518,1139531116745236676),(1524,9076667383459068944534),(1526,1108007568553975958),(1527,140202162692279),(1529,563012082607079492),(1530,563003285440167968),(1531,1044949475913162761),(1532,37783101295547713162223652),(1533,175375997321260),(1534,4648867771589467684908),(1535,4648867771589669011500),(1536,1139531666433941652),(1537,4169459613798484017169),(1538,68725651243067),(1539,8389361723),(1540,9408965508355497582782),(1541,35667481111223211684913193),(1542,572024230804594735),(1544,9408979022453853921468),(1548,9408924968810079289520),(1549,33852284393686771224117264),(1550,3984965149810598518789),(1553,127008492937429),(1554,37480832969660160073408558),(1556,30225285519868054475153412),(1559,9408979020803647135934),(1561,9408924967160811806901),(1562,38387232159441056772317225),(1563,118209782145156),(1564,4353895502397200211990),(1565,4353679326866038972454),(1566,68725651152941),(1567,563007134804648013),(1568,68725651284027),(1569,8892402629997193986224),(1570,1004420927289540672),(1572,68726725247027),(1573,9408974517205159870566),(1574,132506654990502),(1576,633901773675279406685503455420),(1577,35667149065323536439697440),(1578,77379185420048368298098742),(1580,1135029716073300092),(1581,860252403705200678),(1583,77380661380308928101482672),(1586,468429892825489444),(1588,968378385771675814),(1590,1139532216055480524),(1595,1157494381789184064),(1598,130857387729111),(1599,1148550411634622679),(1601,8892375587506359509128),(1602,314473646016437503046470606892),(1605,572025876515348512),(1606,4612172464368527114300),(1607,468396903785209861),(1608,631425591586592153365460287678),(1609,60480052568102),(1611,972895727079120967),(1612,68723839205408),(1613,468429892288651341),(1614,972895723387936791),(1615,572022031244574779),(1616,623995532539951399431013286036),(1617,9408979023553701355727),(1618,454892702778335252),(1619,1085494518219399313),(1620,9408979020803512697013),(1621,68725181653069),(1622,33853944789827131569438764),(1625,563003286044188704),(1626,9335137996363531780241),(1627,68725584339004),(1628,1819489987478298665),(1629,77380144655278989490167977),(1630,8892375605650314944687),(1631,1148557009375387829),(1632,1148557009375109293),(1633,9445602263833748349104),(1635,9408924972110560551062),(1636,9408947493957323702462),(1637,972895731106373767),(1639,9408979020803646873781),(1640,50583642480708),(1641,9445818439365111021713),(1642,1148550411634450625),(1643,4503229787092939477388713362513958),(1644,999917878961037335),(1645,42540427923887284501318277863484997820),(1646,138553499295951),(1648,4612235515313066311749),(1649,38388006931716396070641746),(1653,68725987065921),(1654,633902378211985201893505482950),(1656,69827377766465),(1657,1824027674583752780),(1658,70126220825214540153864254),(1659,1148536114828992690),(1660,4612194982366664065072),(1662,132504104681649),(1663,9076798001593969074199),(1664,70126220933327874010955926),(1665,37783101295547713162223684),(1666,119861197504711),(1667,3984965149814424215629),(1669,118211795656837),(1671,562985690770808864),(1672,1044953874766020741),(1673,70126110225840185393381574),(1675,3837386668332997222436),(1676,633902378359595187678180262094),(1678,7969930297429825085575),(1679,67103352950434537419497510),(1680,999917878961954951),(1682,1148536114828992693),(1686,572010484829044787),(1689,33853944789819434383802372),(1690,2271899776764091374508365482336317),(1691,68726255427661),(1692,463906499438460975),(1694,4353900032388126875727),(1695,9445872508951536099516),(1696,42540285907390561996526975170991505576),(1697,1148538315999994054),(1698,42374132388109497791028127430919815206),(1699,563017030878896181),(1701,7268503610982702424105),(1702,53332622876737),(1703,571992890830938144),(1705,1153045214162182304),(1706,1035950524204638342),(1709,8818399452329718177942),(1711,9445872513900143747292),(1712,4612194982366663966780),(1714,37783101295547711215902773),(1715,1067410293070250052),(1717,972891882010476553),(1718,122602056753184),(1719,1031445275242807444),(1720,77380661420846272550281435),(1722,3689691126247949647876),(1728,609138438975003851867372839078),(1729,103912372674652),(1731,9003096605238333579428),(1732,9076770979996407218326),(1734,117110136283270),(1737,125908847091925),(1738,9408979020804653899959),(1739,70125003331081981381017632),(1740,1031448024491663570),(1741,126459138875433),(1742,1035925232349929606),(1744,9445818463007429894320),(1746,508966138433806372),(1747,563000535318634528),(1748,69827377872958),(1749,9445818456959444770976),(1750,68725181661252),(1751,34088551882774),(1753,4612194980714980483113),(1754,9003002018649834406021),(1755,4501537032622733451317),(1758,9445881516150320775343),(1759,508960090515800143),(1761,9445818456959444811991),(1763,35737819324436),(1764,1044961022799421573),(1765,1108018014988288207),(1766,1148545463832297679),(1767,9445881521099398504670),(1768,53330676531260),(1770,1071984270166999255),(1772,9445881516150522241214),(1773,46733606690866),(1774,46733606707253),(1775,1031443076219551892),(1777,70126147096801536703266948),(1778,98966181159044),(1782,70124818818631641123307656),(1783,1062977070777933988),(1786,5192925804921273132636621099106478),(1787,436884902143926289),(1788,572025878461554743),(1789,9445881507353825247377),(1790,9076798002144061571207),(1791,1080994217999245484),(1792,9076798001593970114695),(1793,1144039660952993897),(1795,4686035998007800373303),(1796,567041827846159105529970335794),(1797,139102651064525),(1798,118761685901447),(1799,35738289045521),(1800,68727060570129),(1801,15101255815),(1802,572025879736934462),(1804,81919455436868),(1808,77380144857966262831538351),(1811,1031443076219043987),(1812,1080989269927731296),(1815,1153061706366836926),(1817,1071984270166909094),(1818,571992890495377430),(1820,562985691106394148),(1821,9445881516150992003248),(1822,1153061708514320556),(1824,1085493418707820751),(1828,563003285440184388),(1829,9076798003793396162710),(1830,1108005919353659542),(1832,8892375602351109079176),(1833,563009333223759925),(1838,7932955736241568268438),(1839,1148557009375502556),(1840,15301681193),(1842,1148557009039925461),(1843,139101174472756),(1844,8302025743848535490655),(1845,9335178535360133562461),(1846,8449437548707872800916),(1848,16107503721),(1850,1031424932129874068),(1851,562985691710398496),(1852,7969952820925654245509),(1855,1819489987276906528),(1856,8523251547150365376678),(1858,72241878047170970334658756),(1860,1837528577726980174),(1861,38386715538020300621275180),(1863,1139543212245655728),(1864,1040457421293019305),(1866,563003285440069692),(1867,15101280465),(1870,69827377766453),(1874,563000534513369133),(1875,391858251249369095),(1878,4612194982366664163364),(1879,1148557009375518901),(1882,1148550411634647255),(1883,9002961468658854166676),(1885,9335097462319832539309),(1886,125908511531156),(1887,1148557009375518910),(1890,626473226744648405331644784657),(1893,9261373532570748764310),(1894,631423777755100336306609701014),(1895,1004372544080191591),(1896,68725986951200),(1898,1013431976379072662),(1899,1031430430090764457),(1902,9076653871010986516646),(1905,572010485164728352),(1908,114905475432480),(1911,34088551882790),(1915,454910295300022313),(1917,563012080190726176),(1918,454893802491289620),(1921,463926291520200745),(1922,968379483134885942),(1924,454892702778163205),(1928,9003096605238333579460),(1929,531458295094239270),(1930,468430989786751023),(1933,9445818463007429484711),(1934,139103322218702),(1935,77380144848956864553672879),(1936,9445818456959444811989),(1940,8117526774614909689990),(1941,1148555360443572417),(1942,8389304373),(1943,47832447107091),(1944,563017029335531597),(1946,14315123789751604518916),(1947,53332488618001),(1948,17047142519),(1950,9408852905719624155286),(1953,69827377872990),(1955,84024698282161779601981458),(1956,999917878961578119),(1957,2292169807269803029477903456124964),(1958,463901001410486280),(1961,38386900045993434027507756),(1962,1148557008301703351),(1963,1022438075987951764),(1967,4868293345967529398097962876371080),(1970,8892402627796626940069),(1971,81073589989720068),(1972,161079661477892),(1973,247606143699950350403966746630),(1974,17531416839961858464342022),(1976,436900846203306001),(1978,73751411801025942693945478),(1979,19647295310230786880356356),(1980,35667370430758766541848598),(1982,8560118009301034123397),(1983,17047535735),(1985,38387896309805347112812623),(1991,9408965508355497320620),(1992,8117540287063663362181),(1994,563003285440184340),(1995,68723168157716),(1996,1148550411634647206),(1997,140202699505868),(1999,463904850171043881),(2000,4058752127206894788649),(2002,9003096605238199337156),(2003,633901773896676373164203933905),(2005,8191210144476200812679),(2008,604186074354943536044875022504),(2010,81917643251765),(2012,68723839320112),(2013,35667370430758767548555305),(2015,53330676531248),(2016,572008833883758630),(2017,572024229798355023),(2018,121501739794500),(2020,53330676514864),(2022,38387232159450402621153321),(2023,34156250045217882449068076),(2024,468429893160902701),(2027,999917878962077879),(2030,35667148993257142550298631),(2031,77077913403062607148753104),(2032,454889953395261476),(2033,17531343052985563626119172),(2034,68726725238869),(2035,1153061709118447799),(2036,8227819878902483312678),(2039,4612194981816908029993),(2040,69827377856572),(2041,2576175538225075449395465706487852),(2043,116004651442196),(2044,8302034750498370273430),(2045,810742502202318997),(2046,563003286044237904),(2047,68723436593188),(2049,8302025743299115614368),(2050,68725584339012),(2052,37783285780997898615840806),(2053,3837377684775725506565),(2055,572022031244599355),(2056,4501537032622733451283),(2058,3837206520499544596488),(2060,508942496182009897),(2061,68726725271643),(2062,68726724976693),(2064,1130507972356915350),(2066,9076653868811761819798),(2067,27203708975711765798461486),(2068,108307734503444),(2069,62128917159968),(2071,9335151509363719110844),(2073,1819524072808636460),(2075,4169459613796068098093),(2076,563017029469773901),(2083,68725181521973),(2085,4538430527368699109414),(2086,972891881875234825),(2087,126459139391593),(2089,15435898921),(2090,4353900032388126728239),(2091,35665710034617308832768041),(2092,292179843464115450011937980420),(2093,103910358917182),(2094,53332018733109),(2096,15436415081),(2098,563017030409134125),(2100,15302197353),(2103,140204712927415),(2104,468412297619251205),(2107,1144040760464621673),(2112,69521425837986203972141206),(2113,4686036009552672604239),(2116,9408924975959052632247),(2125,4169450606598088564777),(2127,1783457341564592145),(2128,69826371084375),(2132,76169005104756330836492342),(2133,68726724984891),(2146,35737684967444),(2147,454899300049428500),(2154,1783487578738401321),(2155,1148557008100139191),(2160,68726725025851),(2162,8892371098751481725124),(2172,106111328813108),(2175,106115691372716),(2179,468400752277233669),(2183,9445881521099398504638),(2186,1139543212245418148),(2191,382836208453361669),(2192,9445881521098123124919),(2197,69277554573364)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3324cac47b10cd 0x1b1c2f340cd893a 0xcac06687b91076 0xf4c0c489c71bda) (w 0x3c031855301f6 0x33616f80070bda 0x712195c9af000d 0x3b5c152898312da)) (q (w 0xa1c19586eb02ae 0xb7c00385ed019a 0x1a42a9832a819b 0x28444840cd819a) (w 0x3343e18aa10aa7 0x1ee67388006819b 0x40a40e540cd819a 0x25b61d08dac9077))) (q (q (w 0x128439e84151ae9 0x260e19080c10a52 0x220c00385ed1075 0x33414785530f86) (w 0x212a066c007135e 0x1214277887f12da 0x3343dc8553000e 0x1c140dc40cd8656)) (q (w 0x6e6449866510ce 0xcae1d08e190551 0x2dc15583091fe1 0xcac0dc8891133e) (w 0x361c1d080550c36 0x212c05680b31b92 0x17b405086eb02ae 0x1694066847b000e)))) (q (q (q (w 0x21fc3898db680ab 0x28437a88911102 0x153c3fa41b9890a 0xc0481c84e90657) (w 0x22441e58713080e 0x209405081b91d22 0x1a040cc8603108e 0x1c02a85cd0b52)) (q (w 0xffa3dcc0cd12be 0x1ee444987291b9a 0x17b406685a512be 0x40e419543ff800e) (w 0x224c38981b90602 0xc02195c0a11122 0x224c19581b90a9a 0x3e620dcc0a11122))) (q (q (w 0xffc0dc88670362 0x211c412847b0bda 0x33434081990c06 0x1542e685a9000e) (w 0x6e6294825880ab 0x3c42180c4851b59 0x1b0c7f2832b8c36 0x1c2f6889504e6)) (q (w 0x121484185a50b9a 0x15340dc43ff8dea 0x33418083a107fe 0x420c38990390b52) (w 0x28444886f5090a 0xc061228e0e8373 0x199c2b283cb0099 0xeb4452404d88f6))))) (q (q (q (q (w 0x3f9469a8cd087ff 0x12141fe8513196e 0x17b4026840687fb 0x1542d280cd000e) (w 0x178c10c821a809b 0x2d1445e46038d4e 0x1bac3018665122a 0x13431b83ff0d86)) (q (w 0x1c2f684850142 0x1542d280cd08f6 0x19947ef404d8372 0x372c20386371126) (w 0x1c2f6804d0e1a 0x6e42d280cd08f6 0x1dfc3938d70809b 0x334026889300ab))) (q (q (w 0x420c12c404d8372 0x6e638985292072 0x121405086f51122 0x6e637a81b88c07) (w 0x224c27485a90c05 0x77476b887e8c07 0x9b43568639168a 0x22342fc887d129e)) (q (w 0x1ee63bf847b0bda 0x2ac405d8a851305 0x220c2d4888d090a 0x33402686030f72) (w 0x2844488007090a 0x3f142cc47b99102 0x22622ccc38b0246 0xe842cc88d90bf2)))) (q (q (q (w 0x8b413181f10b8a 0xd041b686391b42 0xba439385590ee2 0x11ec2f6877f0e12) (w 0x33402687b90c06 0x25922ccc007090a 0xecc1f945b18b62 0x1ee61b68edc8c07)) (q (w 0x220443f87d51105 0x257c0ab813704da 0x20963bf88928fab 0x38ec203483b819a) (w 0x17b43a788479126 0x20ec2cc80cd000e 0x101c2b1835c9097 0x33442587d51126))) (q (q (w 0x21f441d85530b32 0x6e61fe81b886bb 0x12142d480cd0d02 0x1c829835d0aa6) (w 0x257c203404d809a 0x28946d0866b03e2 0x17b43f1847b0c72 0x166406688930ace)) (q (w 0x3344128007009a 0x16a406686810372 0x3342026c553090a 0x144c7f283fd0b5e) (w 0x97c00341b9800e 0x159c39441f1809a 0x224c2948ce286bb 0x284448888b06ba)))))) (q (q (q (q (q (w 0x1340668007090a 0x134003906903e2 0x28a410c85e2809b 0x27fa066c7050daa) (w 0x7c61928ff103d6 0xd7620087130ed5 0x5f421383ad080d 0x3c0c47d43fd8eae)) (q (w 0x13ac39c456391f2 0x28447145998e2a 0x30ec0d4472991de 0x1a0c21b8a468eaf) (w 0x3d0c2c08ac9042a 0xecc2e3476b95e6 0xbac15e47d58c0e 0x181c4b142ed85da))) (q (q (w 0x2392412c70b0b4a 0x20ee47880a10002 0x212e21c843b1e85 0x225607e80ff1271) (w 0x226621b84351e85 0x229610682150bb9 0x344a2adc55b0c65 0x2c8a319c3ef0846)) (q (w 0x5c43a948bd8bee 0x3662471c6f30bf2 0x1dc24a7c4910a5a 0x259a4b1c7270ada) (w 0x317a4b6c9ff152a 0x3ca47fd49838f02 0x3a5c688499f9ade 0x30d41df8d1e9347)))) (q (q (q (w 0x27463648eb6938f 0x23a24e9c28313a5 0x1eec7a349d98a3a 0x121c24484011d16) (w 0x8ec68749db8d7e 0x11ec271863093c7 0x3f447f846318f16 0x3d449c49e98c56)) (q (w 0x15242878ba10b0a 0x27b61b4897693d7 0x1e62c080790d1d 0x2e1a4f7c77f1e41) (w 0x15cc3b649fd8fe6 0x281e378873e9403 0x2932509c6fb2105 0xedc25a42ef85de))) (q (q (w 0x378c01389e4876f 0x18bc7f24a178db6 0x24a50fc84f0802 0xf3c04c40938f16) (w 0xba63c182e88133 0x28460ee8a291421 0x1dda011c0e30045 0x1e4a514c4dd0bbe)) (q (w 0x3d4c6424a2d8e42 0xc84104858a945f 0x103c39a42098a46 0x35ba518c51f0b02) (w 0x1e1c02f4a358926 0x9bc23f8b1280bf 0x29260848a1e948b 0x1aec15f8cff0bb5))))) (q (q (q (q (w 0x1e7a527c6bf0906 0x7c1d44a5d868e 0x202c5cf8cd109e2 0x162c77d83dd0212) (w 0x202e0f48b8d0b0a 0xbe638d834d05f1 0x160207ac0f505f5 0x82217dc4570a8e)) (q (w 0x10d4104471b8252 0xc84104c5990b16 0x5c42fc89c68b33 0xe246ea49c78692) (w 0x65e02481968713 0x16d24bac40512e9 0x796345868f03ca 0x1d7c19184371d15))) (q (q (w 0x121c2058b5f1246 0x30c50e84a70d6e 0x10de28e85810de2 0x1b9c44d8ac319f9) (w 0x26f22dac26d0666 0x5a43ab489b8f0a 0x1694302821a8eaf 0x21fa10dc7050cca)) (q (w 0x3afc478492394a2 0x13ce23d84f2937b 0x1be3158fd100dd 0x224251ec4131479) (w 0x15845444a698002 0x1d343a1840694e7 0x169430280b28e87 0x1d360b888ae8167)))) (q (q (q (w 0xe22457c6652111 0xe2638583cf09c6 0x2aba4e1c7851385 0x14cc1db45d38ba6) (w 0x21ee13f887a876f 0x2f3253acdb5001d 0x15a44ba44c98992 0x29ee0fa84a694f3)) (q (w 0x85a53ece13001d 0x83c32e81751e2a 0x142c3d24175869e 0x85e20a8d32841f) (w 0x9a439e8a838b66 0x1adc06284a11d4a 0x9dc28d810114ee 0x1ccc6a584b4950b))) (q (q (w 0x16cc69947338a16 0x259c52684a70042 0xafc1068176951f 0x5de13b86f7097a) (w 0x2a5e38385691c95 0x136a4c2c5331309 0xf341f74a9d81b6 0x2a8621a858a879b)) (q (w 0x1362554c86b1065 0xb6443f44d989c2 0x14c02483f09557 0x2abe02883f080a7) (w 0x941e7861907f1 0x11c429983b71f22 0x1f8a1dbc3b109c6 0xa246a04abf8abe))))))) (q (q (q (q (q (q (w 0x1936214864c8513 0x2212560c3271fe1 0x23c2561c8911e5a 0x18fa562c6f50de6) (w 0x1344434ac784ce 0x18c4566c8851597 0x2b4c299809295a7 0x2b5e1e590e495a7)) (q (w 0x23de47b804d11d5 0x21fa56cc6111b41 0x1e2c6a94adb9622 0x11c1664add89ca) (w 0x4cc56e4ae58092 0x24a56ecacd080e 0x223c5668add0a5a 0x2612049c88f0c62))) (q (q (w 0x134472498589ca 0x30cc43f4add91e2 0x2bde16e89d495cf 0x24e4478ad30125) (w 0x263a569c9b710fd 0xb744cb4afba03a 0x118c426862e932f 0x26dc4434463881e)) (q (w 0x1daa4dbc549109b 0xc544f58a191462 0x148c38989390652 0x21fc4db884d0ed7) (w 0x142c6b7484d9122 0x24c4268888936f 0x32ec59a8d9c909b 0x45454649eb872e)))) (q (q (q (w 0x240408acacf1866 0xb6408a4a8d85b2 0x1fd431687dc822b 0x176c21d866110a2) (w 0x301c35a87150bb2 0x3dfc291873d0e72 0x45483b8915121e 0x43fc1028aed02fe)) (q (w 0xa0c16c816714a2 0x4561988309151a 0xa0c16c8af51125 0x27ac57a4115822a) (w 0x224c1b187810f22 0x24c447884d022a 0x45643f828305b2 0x1e1c19985b51985))) (q (q (w 0x223c43f82d9022a 0xb6668284dc822b 0x23b2199c025001d 0x284442443b88ea) (w 0x136223ac8870002 0x4fc4b044d98e1e 0x128c01084891aea 0x10bc2858a33094e)) (q (w 0x1024239863b1786 0x15c436482d88c5b 0x18b429d84070ed2 0x64c004803900e6) (w 0x764041835901de 0x1c3c3c382af06f2 0x1d2039c4d901c6 0x64c10180090856))))) (q (q (q (q (w 0x1b2c5198e5d026e 0x18f4267874b0a16 0x334c0398cfd03ba 0x265c387828901c6) (w 0x11cc6fa40738f0e 0x33f429d87410806 0x1b1439287230ed2 0x1f0c03940758f0e)) (q (w 0x1d44428475051e 0x454049847509b2 0x20a039c88f06c2 0x99c67e8839021a) (w 0x1d63c38aeb072e 0x182c34b8dd50495 0xb1c08784dc81df 0xe6c12583cf0bce))) (q (q (w 0x90436486e501de 0x182c3c38769099e 0x14ea077c0750e1a 0x128a0ecc63b09fe) (w 0x2852101c6f112d2 0x80c45489091c06 0xe6c11688850f86 0xb1c26e8541021e)) (q (w 0x37542f3864f02ce 0x7643a586c70d92 0x15ec14783cf09b2 0x1c343058787132e) (w 0x3bc443850b00ea 0x1d6147848d0106 0x25fc27f82710241 0x11fc4e580870a76)))) (q (q (q (w 0x1d2c35686c70dca 0x16f431e8ac7099e 0x123403a8cfd03ba 0x1d63058787051e) (w 0x1e9c6e58ac7080d 0x1c3403a86d50e46 0x45404980730c16 0x1ce447878706c2)) (q (w 0x19a40c586dd0221 0x1d6305870d197a 0x21f444582b31119 0x4fc3e18a328107) (w 0xa3c43e888b110a 0x454285847509b2 0x15ec3c38361132e 0x186c04140ef911e))) (q (q (w 0x17c03a80ef099e 0x15ec03981db04b6 0x223c3c38115132e 0xf3c443405f86c2) (w 0x19a40c5848d0bca 0x20c039c28f0c16 0x5cc0d440759686 0x9e4061812d184a)) (q (w 0x21745bc8299082a 0x21f4445888d027e 0x3ba43544083a09e 0x1cc041807481df) (w 0x2d0c10283090e5e 0x1ce08a888f00be 0x3c6c36e8c6908e9 0x184437186351f62)))))) (q (q (q (q (q (w 0x1e1c08a828f00e6 0x17c5a1833506c2 0x18c3de4073911e 0xc2c0bf8ded1efa) (w 0x1cc16e8617103e 0x17c5a1832d04b6 0x3fca02fc88f0f0e 0x229c20340738a3e)) (q (w 0x20e35c8d4680eb 0x43e0f981f90389 0x2e2442180b70e65 0x3844994111827e) (w 0x20e04182948317 0x3b420edc20f139d 0x187450141f38246 0x80e30e87d883f3))) (q (q (w 0xfd42f2841d07ed 0x9061828afa841f 0xaf415d80410afd 0x59c680427184ee) (w 0x9e671a8a0d019e 0xa261a483471475 0xace15e887b0571 0x2f406283251045)) (q (w 0x323428a81f8857b 0x2c0458f42c78c3a 0x2e3c1848e9485b3 0xc344c7430b8a36) (w 0xf4c58083f4865b 0x11c027820e866b 0xd6619088d2841f 0xe6e46880a111a5)))) (q (q (q (w 0x1c4c57087ab0ced 0x133e2a18ffc883b 0x1d228acd43080d 0x1ac445b4075851a) (w 0x15fe18d8b5e851b 0xe3c220886f0fd1 0x1cf21c7c55f0456 0x1f446468295093e)) (q (w 0x36c26b44418c3a 0xd2473b449f892e 0xebc4a7807e8bcf 0x16c637c85b080ff) (w 0x1f1a316c4851c91 0xd0c52e467782e2 0x1aa638389748d2f 0x14c43728033096d))) (q (q (w 0xed425947238e46 0x2f5c2af8d18876b 0xa92364c6c90d8a 0x2082198c15d0662) (w 0x3a9c3cd8f6b0c52 0x1adc38a80b9017e 0x3a9439c8b5f0e7a 0x2a42399c277064e)) (q (w 0xc9c39987390866 0x16bc12c44338dee 0x96624290390e6a 0x12e22d7cb8510fd) (w 0x38ca3b4c6c50dae 0x25ac43f47a78c16 0x1f1e2d984a68f57 0xd4648d8e8b06a1))))) (q (q (q (q (w 0x1f4644c854b0b01 0x253c2728e970b29 0x153c1a7835c8fb3 0x3d0c6d485bb081a) (w 0x13521aec7132142 0x182c4ca454f81b6 0x1fd623b89c28fd3 0x207e3368e210edd)) (q (w 0x21fa411c5731285 0x56c43f4287850e 0x53e0a7887e82b7 0x21fa152c2a510fd) (w 0xb5443f42a98552 0xa9e153887e85ab 0x21fa155c2ab10fd 0x31c43f42a38546))) (q (q (w 0x326064887e818f 0x21fa373c6e710fd 0x1bac43f46ed8dda 0xb7e16f887e8dd7) (w 0x21fa0aac15510fd 0xa0c43f42db85b6 0xa16142887e8507 0x21fa0abc15710fd)) (q (w 0x57c43f415d82ba 0xb9e14782e682bf 0xb82171c28f05c5 0xa3c0b042e1851e) (w 0xcee147833a82c3 0x21fa150c2a110fd 0x255c43f4337866e 0x210e521887e9073)))) (q (q (q (w 0x21fa426caf910fd 0x27e443f485d94b2 0x21ee58c887e90df 0x21fa44ccb0310fd) (w 0x333c43f48a797d2 0x22de660887e9153 0x21fa484ccbf10fd 0x2efc43f491b9952)) (q (w 0x24f649e887e9267 0x21fa4a1c95510fd 0xa3c6f149559a4a 0x25a6685887e92af) (w 0x21fa4b5ce7510fd 0x3ca443f49759cda 0x26566c6887e92ff 0x21fa283c50710fd))) (q (q (w 0x409443f49979eea 0x273e854887e9387 0x21fa0b5c16b10fd 0x2c6c43f45a38b46) (w 0x20fe41f887e93f3 0x21fa140c28110fd 0xa3c3e148319062 0x7060e0887e8f87)) (q (w 0x21fa293c52710fd 0x3abc43f4a039d76 0x29466e4887e9487 0x21fa429c85310fd) (w 0x87443f4085810a 0x1236147848c843b 0xbf252cc28f1bc9 0x215c43f42fd851e)))))))) (q (q (q (q (q (q (q (w 0x1a7e34f887e90af 0x21fa3fbc7f710fd 0x1e4443f45cf8b9e 0xa7614e887e8f23) (w 0x21fa18bc28f062d 0x7fc43f429b8536 0xb0e14782c283ff 0x21fa065c28f0195)) (q (w 0x2b443f40f181e2 0x274e4e9887e815b 0x21fa50bc28f142d 0x16d443f49d193a2) (w 0x27ae4f5887e8b6b 0x21fa147c28f0f81 0xc2c43f40b38166 0xcc6198887e8617))) (q (q (w 0x16fa3e0c5a50fa9 0x9023eac5a10ca2 0x18747c18fe5104e 0x9062fd8d370e26) (w 0x406c1758c0d204d 0x36a47f88f830d1a 0x1c4c378840d12ca 0x1ddc5168772904f)) (q (w 0x148c399487f8e0a 0x151c21985808e67 0x3582219c5230e66 0x1cce445888f135e) (w 0xf843bd84e3071d 0x263c1d18202871f 0x28b630e8fe516d2 0x1aa252ecb170cf5)))) (q (q (q (w 0x166c6d58e97084e 0x1ba41da4a8d8abe 0x377a1dac4df091e 0x12c4ca81ff0db6) (w 0x12e3fb83ef07f2 0x412a0fec1fd1245 0x2bf43bb41ff8d5e 0x3734338860f0706)) (q (w 0x134c36d86d709aa 0x2f5a1c1c3cf0e16 0x40ca357c48f09c2 0x4a440e8dd11796) (w 0x124c06583329523 0x1fe6cc807f073e 0x3a5a1cfc55f13dd 0x2b1e2718f91156a))) (q (q (w 0x1e2c09185e711b1 0xe7c7908595121e 0x23242ab84e308f6 0xe9a2f3c5e1084e) (w 0x359472981470826 0x1aa2567c61d1c72 0x2364560890f0f06 0x8343f2880d159e)) (q (w 0x12f415f871d203a 0x179c07d890b0c3a 0x1c8c0678277121a 0x1d0c55a8e4b12fe) (w 0x240c247849d09c6 0x23242ab86f71b26 0xca2f3c5e1084e 0x1b0c36684b71c26))))) (q (q (q (q (w 0x123c27185570bce 0x12dc0538a7c8bcf 0xbd41e48f910d86 0x123c27184db08ca) (w 0x2364099900288cb 0x33c53946a99c6a 0x11c42f088c90d52 0x1b0c27183ab0d3e)) (q (w 0x2362354c48f0e5a 0x1b243c18b5f0642 0x1b0c354890f073e 0x1cb4486869f016e) (w 0x138c70583ab130a 0xe7e2f088c9091e 0x119623285e7080d 0x26cc1f8439f873e))) (q (q (w 0x13dc1e78ac7014e 0x261439686c3073e 0x138c23284710756 0x34746c4439f891e) (w 0xb84402446587a2 0x191c09981d703ee 0xac1db842f2006 0x17846c980a7001e)) (q (w 0x2614705839f0b9a 0x1cb436184650d3e 0x138c23883ab091e 0x233c7cb8914876f) (w 0x173407d86f30ba6 0x1b0c1db8a7288cb 0x10ba1dbc48f0e5a 0x9401583f90d3a)))) (q (q (q (w 0x15843958a8914b2 0x1cb436183b70d3e 0x138c23883ab091e 0x2534203402b930a) (w 0x2a2452c810d1b6a 0xac24784e305ea 0x136c0198406821b 0x1b0c3668db514b2)) (q (w 0xce015848f09c6 0x17744508171118d 0xb843278b61128e 0xede2e68f2b14c6) (w 0x1d740bb89270149 0x259c17681e716da 0x9dc5af8753097a 0x231a052c6f30a82))) (q (q (w 0x29446688cf0e7e 0xedc3c68379111e 0x39c08b86f301f6 0x11ec1f286c50a12) (w 0x36d43df8407004a 0x16542cb82fd0022 0xefc06780a714b2 0xbd40b28a89021a)) (q (w 0x364c24784e30066 0xac1cf85cd0bc2 0x26547098541016e 0xcc72540119c26) (w 0x29c26d84070aae 0xac271800d10ae 0x138c3618a74801b 0xce0068e13091e)))))) (q (q (q (q (q (w 0x223a052ce131329 0x1bcc07d83b708ca 0x142423d83e5022e 0x101c01285950d8a) (w 0xbf40868db50f7e 0x5941df80a50e62 0x158401982f51512 0x138c008800d1c26)) (q (w 0x17342f08d93091e 0x3605b802b073e 0x1b0c3a1885f0969 0xac247800d096e) (w 0x2bc284401189c6 0x4420385571c96 0x12dc36186c505ea 0x123c271802b001a))) (q (q (w 0x4649c8890801b 0x14cc2968a9d080d 0x3d24199402b801a 0x29f2019c4af07e2) (w 0x63401984b90762 0x101c74b8d050aba 0x14cc296848f09c6 0x101a006c02b001a)) (q (w 0x257c58e802b908a 0x138c43283b3004e 0x14bc29b8d048067 0x2bcc28b8500814b) (w 0x24e2057c9391b52 0x2be19080af0a56 0x2d8c007810f1099 0x21406c80df06d6)))) (q (q (q (w 0x39e0c382db0382 0x43615d86bd1799 0x24dc1df8aef1255 0x1dfc271855f1616) (w 0x301c0108fe2821f 0x45e30e8b890406 0x1db20b2c32704d1 0x5de38387270ad2)) (q (w 0x230a0e0ce670af5 0x101a176c8c1001a 0x138c1bb8ad50462 0x19e463e42318ac2) (w 0xf3c2718fd685fb 0x2eac54743338ac2 0x239c4c04377949a 0xe7e35f8489057e))) (q (q (w 0x4360b887010219 0x4341a087af1f41 0xeb431b8fa4876f 0x129c20a89da87cb) (w 0x5c4506442f8946 0x18540ab85c488cb 0x1e0412d8396895f 0x14062858b4084b7)) (q (w 0x1426536837f0d49 0x1bdc10882151415 0x1804119868f0ba7 0x18de1b582cc8bcf) (w 0xc241ac857711e9 0x10c13f80d68c8f 0x17e408689e10572 0x1f8452387b502e2))))) (q (q (q (q (w 0x4cc10e40d78692 0x1a7618c88d2843b 0x29da0dbc233036d 0x3cda352c3270a46) (w 0x11a45e946a988be 0x1b0e3ad858a88d3 0x11ec23f86c99112 0x18441d783ef08aa)) (q (w 0x1a9446646cd8a16 0x2ac1dc870d12ce 0x124427e8ddf016e 0x26e41ff81370a7a) (w 0x12fc0008cdd07b6 0x2ae2bc86cd0dd2 0x101a1dcc0b70d49 0x39041d78e0b17ba))) (q (q (w 0x221c75e83b91122 0x14d421d40ab8156 0x1c76055888889fb 0x1b2279c78b09e5) (w 0x285c09a8ddf004a 0xebc6aa84f30b36 0x1e2c431847b0c22 0x9450b8dde80db)) (q (w 0x220a279c3af00d2 0x2dc56b806d0396 0x3c71384071122 0x218c4a7853309e6) (w 0x18441d784fd0e3a 0x2222036c0ab0d9a 0x1b6055806d001a 0x18c1f288630a79)))) (q (q (q (w 0x377c556828f0db6 0x1b400480cb0586 0x1b630883af0dd2 0x1b6c24989190e61) (w 0x1ba403684b3096a 0x58a036c611075e 0x101c4ab800f08ce 0x2ae30883af0926)) (q (w 0x32e20384670799 0x1b40b1c7f7001d 0x11cc095428f875e 0x1b6c49e40cb8196) (w 0x32c14742c394a2 0x184403682c3075e 0x253c22a86c88197 0x3c095847f0a16))) (q (q (w 0x1a7c3fb86110586 0x32c24883af00da 0x1b0c291889080db 0x221a065c45508fe) (w 0x1384065828f8002 0x2dc4db40cb80da 0xc6c0e582c384d2 0xb0c14c43cd875e)) (q (w 0xb0e14788908533 0x1b427280cb1111 0xa6618d82988197 0x119e4b1869514c5) (w 0xfcc024804705ad 0x14602882ac8093 0x1712156c2870dc1 0x2222239c63902ba))))))) (q (q (q (q (q (q (w 0x13ce03684b389ca 0x13f631a88910b72 0x29a447a81430d39 0x3f0c51883508287) (w 0x221c44685490916 0x50c38981f10d82 0x138425782770526 0x13cc37b80cb00da)) (q (w 0x1ba42e0859f1e22 0xebc27e85c5026e 0x1dac44841438c22 0x6ac5fb85da83e3) (w 0x23c42fc835182e2 0x7c2257c6f7113a 0x50c25780010a92 0x3c442e2859f026e))) (q (q (w 0xebc37484fd0b82 0x32c03684e10c22 0x41841a8414389e6 0xebc37b887d111a) (w 0x409a0f8c0cb0c22 0x6a428f850f1e26 0x245c3ab87350e6e 0x2234830889102e2)) (q (w 0x167c2e0861b10fa 0x7c435e86b50d76 0x13cc30883af0dd2 0x1f720f8c0010dee) (w 0x1e04428888321c2 0x3c540f086ab0cc2 0xfcc02b81ad045a 0x17641df83c10c9e)))) (q (q (q (w 0x41844488171179a 0x1a0443e8893111a 0x17142cf861b0dee 0xebc0f8813713ca) (w 0x40a180cb0c22 0x13ec41f86e083c3 0x220c2038e390e22 0x142c4c18c490e6a)) (q (w 0x41c4cf82190442 0x20bc10d87051f32 0x224c30d8dcd0822 0x3c441818891026e) (w 0x7842d289b907fe 0x32c30883af0dd2 0x78600082af0286 0x397c351844f18d9))) (q (q (w 0x18d44be82f30ef2 0x33220f8c611075e 0x138444342198d9e 0x7860f0821b80da) (w 0xbce33585750431 0xebc0f087cb12b1 0x119c20342f385e6 0x18444af85c505e6)) (q (w 0x1f2c4ac86d50d9e 0x2242179c3af03c2 0x55c0cc83038866 0x40f084f305e6) (w 0x50c44942f38436 0x1244055414385e6 0x279418181568157 0x66410d80010286))))) (q (q (q (q (w 0x50e279861103c2 0x22d44c8833b14d5 0xdb439384fb09fe 0xbce21085c483c3) (w 0xebc14c831b026e 0x2244254850b0c22 0x1b427088870002 0x78444f876e8533)) (q (w 0x220c44983690f02 0x220414c88911432 0x171436a861b0c72 0x2c744af911513ca) (w 0x142c0a18611075e 0x142c0b2889083c3 0x19fa0b2c1e1026e 0xa3c0b241e199ba))) (q (q (w 0x22020b2c06d09c2 0x87c0f0428f8286 0x286430d86ad0d46 0x1e3c44988910a16) (w 0x6a432788ac83c3 0xdac17f81670bb2 0x1b3c2cf85f90f62 0x170409b815f113a)) (q (w 0x18d488a80011076 0x2b408a896b03c2 0x1a043748339051e 0x12b406584e509c2) (w 0x18440b2847300da 0x89c39e41e1875e 0x150c65642998a16 0x16146d38435081e)))) (q (q (q (w 0x220c28581290b16 0x221c44886810532 0x1a0408a84e10b52 0x7840f884f302ca) (w 0x50c440806d0196 0x13cc35288908287 0x59606581f1016e 0xa5a024c0510091)) (q (w 0x221c1df80519a5a 0x6fc0da863683c3 0x32c05381e107e6 0x4dc03684e1016e) (w 0x58427981651126 0xc41d785c10c72 0x1ba4308828f13ca 0x18444f28031001e))) (q (q (w 0xf3457b88d2836b 0xfcc1df805111ea 0x5840da818500c6 0xc444986350c72) (w 0x1ba44f285c1026e 0x13cc0658611075e 0x59425580b7051e 0x582028c06d09c2)) (q (w 0xd040678f650122 0x1d7c3b189310c9e 0xa5c35c821b0a92 0x2dc14780cb0c22) (w 0x14403684e10672 0x5944498031026e 0xee4448405189e6 0x13cc1d78051222a)))))) (q (q (q (q (q (w 0x3c1b5804880a3 0x1cc7dd81088123 0x143c28f83250802 0x407450c8ff10bf2) (w 0x281447a88f1113a 0x35542258f8f1126 0x9c56283f3077e 0x18e42188dcb0012)) (q (w 0x2ac0ac861b0c6a 0x1b4436b8483020e 0x35bc4f285c107ca 0xebc37480511eae) (w 0x32c03684e10c22 0x26147814309e6 0x294436884930121 0x50c0658f571ade))) (q (q (w 0xa0c1d7861108e6 0x40ba028c28f0012 0x18d488a85c10542 0x50c30883af0dd2) (w 0x224a036c0510012 0x1b3c38485c10b72 0x1cc024899480e7 0x11cc06586e906d6)) (q (w 0x14414183af0c22 0x2244147800909e6 0x3c7c437400980da 0x18423440498e8a) (w 0x1b62a489a880a3 0x1ce14e8aab0599 0x3af44b480c7001d 0x1ce43418ad08123)))) (q (q (q (w 0x2a9c26340ab8e7a 0x32e2a386530782 0x413a083c5490ed5 0x1dfc6ec41438012) (w 0x6d62e9876082cb 0x162c38d843519d5 0x148c0dfc7390e2a 0x7c674b859283c3)) (q (w 0x27ea022c0451ed9 0x1224808421b8a52 0xa664a88386851f 0x2102150c0c30339) (w 0xbfe0618ddb0d7e 0x16fa181c70f1381 0x1d843ee86b51026 0x3a19cc6f9193e))) (q (q (w 0x37426e433b92e6 0x12f206ec70f092e 0xdba020ca0b0082 0x2904155435197b6) (w 0xee633085be86df 0x1d421e0c0b70555 0xf3638886b51ace 0x157c3bd867d03e1)) (q (w 0x412541f189c6 0x11d4313823087e7 0x1772118c7890af2 0x1f0c442442199b2) (w 0xd3c37e81b488cf 0x224418d8ba4836b 0x26ba1a7c883111e 0x3d4a234c4ef015a))))) (q (q (q (q (w 0x26a4206900f0696 0x1c4c51586511c2a 0x2b439f888a88eb 0x1a042348475111a) (w 0x11a644188930de2 0x13944c281d3080d 0x20f443484810262 0x25c218887d132a)) (q (w 0x40cc444881d010a 0x148c28b852b0682 0xa0c190893902f6 0x1c44285cd111e) (w 0x1c4c056888b20ca 0x39c83440979106 0x25e05680970bda 0x321427281311cd1))) (q (q (w 0x11fc29185171112 0x28ba073c50b0e26 0x1c4c09285171916 0x1a6431480e710d2) (w 0x27a419080111fe2 0x24445825f0b42 0x224438988830de2 0x224404b888f111a)) (q (w 0x149c18481008023 0x134830825f1112 0x25c0088885000e 0x224c448871308d2) (w 0x97a008c4bf07e6 0x9454d40978012 0x4c6305838881cf 0x1c4c1b089fb1105)))) (q (q (q (w 0x25e2e680968713 0x2bc12790c70021 0x15f43f78125020a 0xe1420c8e89195a) (w 0x13ac11383871fe2 0x197424c865b0712 0x220c1a08af31b52 0x2be389875506c2)) (q (w 0xd0405783d71105 0x107444540af86c2 0x1964105888d015a 0x2bcc6d4843d0ca2) (w 0xd844418341015e 0x41618d8440815f 0x224a105c52710f9 0x300a057c0af06ea))) (q (q (w 0x89e4478869165e 0x2762127c4331101 0xf3c01743898a46 0xfce05b81ca87af) (w 0x100e20184050a75 0x21f2202c3e5080d 0x3cc452441cd839a 0x250c2148c108833)) (q (w 0xa9a20ec6e71cce 0x1f92219c6c70dba 0x2ec3d08c071056 0x55e0ab887c887b) (w 0x110637b87d113b5 0x69a234c285060d 0x18b42a9401d803a 0x124e30080068923))))))))) (q (q (q (q (q (q (q (q (w 0x148c39e82fb08dd 0x50e0a1845288df 0x1a229c5f9000d 0xc9c2ea44a98bea) (w 0x7260e4887c8957 0x22e2256c9d510f9 0x12be2b783c30daa 0x101a275c57313d9)) (q (w 0x2cd455289831c5e 0x1c141b4876f0e4e 0x13ce30587810cca 0x280227dc6690f4d) (w 0x341227ec7210e0e 0xf442478e0b0e46 0x103e207846087a3 0x143e05b865f1121))) (q (q (w 0x11e62ad84791bf5 0xb1c44583bb10a9 0x149e23c877f111e 0x9c016846d1ebd) (w 0x149c3bf87f102b6 0x141c0a184b308f2 0x21a402688850192 0x221c0078321024a)) (q (w 0xde407180df01b2 0x222483788910246 0x420416b402d8252 0x159c1ba802d1386) (w 0x222438481230506 0x974288402d8252 0x7e409d838521c2 0x223c30e8321048e)))) (q (q (q (w 0xabc44589af1122 0x159c45780ad0eaa 0xdd4042887d20de 0x4a4444402d805a) (w 0x221a016c02d010b 0x136c20340118022 0x38c33785370a5e 0xb4008812510d2)) (q (w 0x224206fc08506f2 0x178444280df164e 0xde404288930022 0x1c845ea4011805a) (w 0x230c0008442805b 0x50e30b887c81bf 0x3a20adc6fd07cd 0x1b4c16440e98bde))) (q (q (w 0xb260978a4484bb 0x16721f3c70714f1 0x1bac198444389ca 0xe0e2b783828663) (w 0x96a236c4e31519 0x32cc2a9425b86ce 0x11e681c855286cf 0x302a259c00910a5)) (q (w 0x1dfc55f45078bee 0x14be38388228a4f 0x6da020c6f70081 0x6e42a941b78bee) (w 0x14ce38087528373 0x32a29ec0c51e11 0x184401940cb8dfe 0x20e18d80828067))))) (q (q (q (q (w 0x28a2040c6f90101 0x1c4c34c456f8e0a 0x14263bc85088aeb 0x3ab2024c7470091) (w 0x1be40ba457d8bf6 0x1fe272807e82eb 0x293a2c9c5ef0fa9 0x4440ed459d8d62)) (q (w 0x16e656f85528223 0x21f2130c26110f9 0x54443e426384c6 0x53e0a7887c82a3) (w 0x21f2129c25310f9 0x9b443e426b84d6 0x1756309887c84db 0x21f22f0c60910f9))) (q (q (w 0x183443e45ef8c2a 0x1836307887c8c13 0x21f216ec2dd10f9 0x6c443e42df85be) (w 0x95e12b887c8363 0x21f2035c06b10f9 0x18c43e406580ca 0x5560aa887c80c7)) (q (w 0x21f216dc2db10f9 0x60443e417f82fe 0x60e0c1887c8303 0x21f20c4c18910f9) (w 0x54c43e4187830e 0x5660ac887c82a7 0x21f2034c06910f9 0x61443e41bb8376)))) (q (q (q (w 0x7160e2887c830b 0x21f20e1c1c310f9 0x6640ca41c7838e 0x6460cc8190832b) (w 0x5820c9c1990325 0x66417241618332 0x183e0cc861885cb 0xb8a173c19905cd)) (q (w 0x1be423a41998332 0x96612c855285c7 0x229a1e0c1370781 0x186c624429d853a) (w 0x1bac0ab85c688eb 0x17040fd81608c27 0x1ac64146158b8e 0x174c45d46178286))) (q (q (w 0x18b611081908c33 0x3f722e4c6e90b91 0x4b6149812d0d7e 0x2a2a2ccc5990b09) (w 0x241a31bc5eb1432 0x200c20346539926 0x722330cd5303a6 0x2641b682c502a2)) (q (w 0x2624634409980d2 0x233417382830022 0x19404d42c591ba 0x47c043807104c2) (w 0xb9c2c783d9001e 0x135c45885910896 0x324455e87771422 0x1b7436f828b0e76)))))) (q (q (q (q (q (w 0x1c7c4e790210d96 0x1d5438682af12ba 0xf3c458406586ea 0x1ddc2ef8ed480e3) (w 0x1c3403886d71922 0x135a032c06506ea 0xe5a038c4dd07be 0x95c0ee408785be)) (q (w 0xecc01b409b84c6 0xb7457a403782b2 0x1ec0c94257830e 0x9867ab85c880f7) (w 0x442121c2431121 0x33c6d741118c3a 0x111416c835686db 0x31f430385a50cf2))) (q (q (w 0x58a16cc3cf0e16 0x12c405a416392d2 0x341428185050dc2 0x3c6c485a70516) (w 0xeac61b89a500e2 0x123c665870f0762 0x17fc18d81da80e3 0x4462ff8110816b)) (q (w 0x193c35e8c5b1811 0x5c43808fa1179a 0xf4c0c485e486af 0x2d7c05b82c687a7) (w 0x16940ac8a6e87b3 0xeec54d43df8bc2 0x12dc4ee82a68777 0x1c40b142a78dda)))) (q (q (q (w 0x15040b38cd680e3 0x58e328895302f2 0x5e64e28c97112d 0x5c44e385411f81) (w 0x332c04880708897 0xa40734071891e 0x7345ae81c88053 0x12c613181cc81cf)) (q (w 0x25d20edc32703b5 0x198c0bd44b782ae 0x285226ec3210692 0x84450a45038bfe) (w 0x259a100c2330402 0x28fa108c021003e 0x10e426545058626 0x1c243dc4439899a))) (q (q (w 0x61c2f088108997 0xa7e008829e8b1f 0x1646167837f0389 0xd2e1a5865d12dd) (w 0x251c4b290550b05 0x1be42d08ac90ec2 0x5142db45838e26 0x13ac47d45c98c56)) (q (w 0x177e47e890111aa 0x306a2f2cbc90875 0x6f450a81ab00b2 0xc8c188896d0172) (w 0x2a7c09f8ca50eae 0x264a331c27715e2 0xda4043466b8e0e 0x27ac167467984da))))) (q (q (q (q (w 0xd8c55582830f22 0x1f5c02781928cfb 0x9b467e82670996 0x13e1b1839704b6) (w 0x96e47f89090875 0x1d24437841f103d 0x1b9c390863b005a 0x324c29c90c6872f)) (q (w 0x23ec47c856316f2 0x14c447044cb8632 0x77c2658e5f05fe 0x23ec7cf88c50fc6) (w 0x2eec6e7864f0682 0x1c8421d856902ee 0x4fc17f88f88997 0x25f447080c3218a))) (q (q (w 0x10ec49684cb080e 0x96e47f88d504b6 0x21bc203866d02ed 0xbfe4968707072e) (w 0x14c4150c2a111a1 0x19ac72f83090a16 0xa82265c57705fe 0x142c265840712fa)) (q (w 0x19ac4968e5f0612 0x1742150c57705fe 0x13a17fc13f0186 0xf8c24d404f85ba) (w 0xabc62a43e3952e 0x132e33284fc8937 0x1f8227ec51d0339 0x161c188879b0c32)))) (q (q (q (w 0x259c29e8145033a 0x30c2d086f304ee 0x176c1fd83c48a73 0x1aec5c98d751026) (w 0x287425385870f32 0xc8c1888a33027a 0x17e437980c3033a 0x50c33283d2833b)) (q (w 0x14f662c89ec87a7 0x42e30481830215 0x158e3738e670e95 0x2dca2e8c1711495) (w 0x34fc40d45db8aba 0x1262ea81570092 0xd652d803502c1 0x175431c82630d59))) (q (q (w 0x17540ab85c482c3 0x33651280cc8c33 0xcc234cc66510ce 0x1b64795433185be) (w 0x101a12bc70504ae 0x24ac79e469d8e4e 0xae41df864f019e 0x157c0b883b70ba2)) (q (w 0x1ee03e807a8d63 0x1f62ad8565080d 0x166c2cb852d1d2d 0x156e2b3852d89ca) (w 0x1dcc1e786d914b9 0xd8c04a82dd1576 0x101a2b2c7070abe 0x1dc434987270856))))))) (q (q (q (q (q (q (w 0x54c2e1442b8ee6 0x7320a9c6e30c86 0x210a0fbc1f703f6 0xdd455141fb829e) (w 0x274a2cbc7090ae6 0x39616d818501ca 0x1b9c16d833703f5 0x230400388c283f7)) (q (w 0x15cc1ba8022866f 0x166e16d89548047 0x1662321c34104e1 0x1c4408046938252) (w 0xdf61a0837d0ee2 0x6fe18d851b037d 0x101a2ccc51b0b31 0x1a5460446c1872e))) (q (q (w 0x11cc36a852f12b2 0x17542b986130c32 0xaec2318c4888e7 0xd1c1c58235040e) (w 0x162c21a8a1f0212 0x31042c2886b1b4e 0xe8423942078a36 0x118e8378890846b)) (q (w 0x143a1a9cbfb06a5 0xb6c10584b70612 0x34e4473843c88e7 0x10f606086b90d6a) (w 0x143e4c68ca31e39 0x59430cc963080d 0x1dfc29746958efe 0x1b0e78e898c8d6b)))) (q (q (q (w 0x1c1c2af877f0a1d 0x1b262f288fe8a1f 0x23fa365cbc91121 0x19ac02746cd9792) (w 0x1e0438388911102 0x2204239888a8cd7 0xf8401188cc88e7 0x1b463c18755177a)) (q (w 0x3062335cf2d0cd5 0x193c60446d38612 0x1bfe3c180228dc3 0x84432a88e713e9) (w 0x129c35d83230622 0x147450e8a870b0e 0x9dc46c88db0186 0x9dc75283768e37))) (q (q (w 0x1c7682e888286ef 0x31dc24d471f9112 0x3fda24dc6810eaa 0x7c417a850b0f86) (w 0xfca115c7070456 0x17bc03480370766 0x3484350888b001e 0x223c4408891020a)) (q (w 0x377411584e30abe 0x4164968f1c806f 0x414115cf2d1121 0xdc2af877f1b86) (w 0x370c0828890806f 0x149a17ac55f0efe 0x11ec440825f02c2 0xdc2778ddd0efe))))) (q (q (q (q (w 0xde44288830e3e 0xee21f9d05d11d9 0x146c10443b990b2 0x2222293c55306ce) (w 0x1c8e01b8acb20ba 0xdc391839b0455 0x166c4404037910a 0x12c22cdc0370737)) (q (w 0x262460444b1829e 0x20642df864f0d0e 0x1c28e80f90b16 0x3e637b8c5303d2) (w 0x167c5d883a10c25 0x3e42c584351516 0x222c2f7851d1a9a 0x15cc5c680070eaa))) (q (q (w 0x3e20f4c721010a 0x7a42d08573010a 0x22442cd80370e42 0x202a07cc88d1112) (w 0x2140f4c51b1882 0x8432a89408b7f 0x2234343c5a117e6 0x16fc5fc861d0e7a)) (q (w 0x3e4444851b1882 0x223a07cc59b006e 0x40122dfc8911212 0x162c21a8a8b046a) (w 0x1c3aa886b0b0a 0x223c44580850a36 0x42440a83b8846b 0x22342d087a307ba)))) (q (q (q (w 0x16142c58da7086a 0x1d5428d8c41000e 0x16fc11a81290dee 0x166c01b80f91112) (w 0x1cf438b868681f3 0x8d65fc861d14e2 0x221a07cc0f91105 0x3e607c83b9800e)) (q (w 0xba1eec0b70bf9 0x324c1df864f13be 0x2bc16781671656 0x2204446828305b6) (w 0x22442af870708e6 0xc8421e865e88e7 0x11cc44685290436 0x3e4340838f1122))) (q (q (w 0x1b741b7443d806e 0x1bac2e285c30742 0x220a239c61b06df 0x24241c7443d887a) (w 0x58435a459b806e 0x2d3c4fd45bf8efe 0x222c2d0810f019e 0x1bdc44887070b7e)) (q (w 0x1dfc6e1850b08f6 0xe6c447888d0abe 0x10f444180370b36 0xd642e540f981f2) (w 0x192a1cdc61d021f 0x170c1d683ed03ee 0x1bac0ab85ef0c26 0x1c07c8886875b)))))) (q (q (q (q (q (w 0x35321f6c4ef01f3 0x1662104c3210412 0x24244488889010a 0xfb6441803707da) (w 0x10f628d8a531f29 0x14fc34a81131c99 0x11b429782630c7e 0x17b4277877f1b86)) (q (w 0x138c2af870701f2 0x23ca089c3ed0b36 0x98e050883b0bea 0xbce52a83a105e5) (w 0x98c44885290642 0x17b401b80fb02ae 0x23ba131c11301f2 0x28441d84b30be2))) (q (q (w 0x2224103888087db 0x1a0456285a9010a 0xe2434942079122 0x81e448820712f2) (w 0x222444383090a4d 0x822259c0110416 0x4425989790712 0x98c1f68891040e)) (q (w 0x220c08980f9006e 0x191c29482f2840f 0x23bc1f681571122 0x2b742fa85f111e6) (w 0x17b40898207009a 0xde442803701f2 0x70a01ec1290079 0x101a07cc2cb06fe)))) (q (q (q (w 0x247437183e7005a 0x239c7b4402d8efa 0x161c10886bb0296 0xb41c484a70946) (w 0x2d7c4b3830903ce 0x223c2fa888104ee 0x22343e185a9006e 0xc2401688fe8227)) (q (w 0x44c4628b5f1e5a 0x14e2089c0370f86 0x222c28e85a111ce 0x223407d820784ee) (w 0x3ec79686cc81f7 0xee401b81131102 0x12a447640fb89de 0xe3c115411391f6))) (q (q (w 0x3ee07d804d110e 0x35b2104cf2d11fd 0x8ac3be90d70f6e 0x98c79686c884c7) (w 0x98e07d803705ba 0x1e0c04a83c90ac9 0xee407d803704c6 0x399c016409589de)) (q (w 0x9ac03581cc805b 0x98e3ad87de81f7 0xb2e37986f71191 0x11ca1bfc38904c5) (w 0xdfc44443c98612 0x17bc0ab802d01f6 0xdc04a82df111e 0x250c1f3853a805b))))) (q (q (q (q (w 0x8d21f6c77d083a 0x2204446888b0a36 0x254447875521f2 0x20ac08b4235806e) (w 0x23e42d086550a52 0x8d447d88c511fe 0x254447802d07da 0x25456984ef006e)) (q (w 0x25416f8b3f006e 0x13bc1dc402d806e 0x12aa016c885005a 0x97c10340958c3a) (w 0xd041b683e2822f 0x1c9c497877102c2 0x38ec3a784070ad2 0x1c1c3c0814304da))) (q (q (w 0x2204444888d022e 0x154a08bc037005a 0x45e08b88871e5a 0x1d9a103c2af0cd5) (w 0x2fd42a0845502c2 0x97c444878106ce 0x81c4438891000e 0x48c384804f1326)) (q (w 0x9b43c08363073a 0xdc08b82dd005a 0xdc01686810126 0x1e0433c404f910a) (w 0x36f45528f9a822f 0x38ec491833d0cda 0x45c0b0ce670f02 0xb4027814304da)))) (q (q (q (w 0x38c032402d806e 0x3c0ac87c0806f 0x101c0ee84951412 0x183434286e302a6) (w 0x20940c181890b4a 0x125c107800e809f 0xf3c1eb8b0b1346 0xb5a032c4e3084e)) (q (w 0x19444340d981b2 0x1c7c026802d0c1a 0x5666ee88cc822f 0x1de46ca850912e1) (w 0x132a103c6650e0a 0x1a043aa88dd18ee 0x1a641e18872841f 0x1dfc2af8dcf0daa))) (q (q (w 0x1b2c08b423580aa 0x120c3e18f94822f 0x45e796811685af 0x45c19ec553110d) (w 0x12bc20341179e5a 0xd9e332878102ee 0x13a1b6c60d00c9 0x183438285a51b9a)) (q (w 0x186c1d08920809f 0x55c37585c30b8e 0x26400743c38b4a 0x61c49d80e51d02) (w 0x1834440828305b6 0x101a04cc117005a 0x24b43bc839702ee 0x18c034800e81cb)))))))) (q (q (q (q (q (q (q (w 0x14740358d9687c7 0x46a1f6c3a110d2 0x2e3428e8d4d1542 0x4a41f68bb1083b) (w 0x1c8476283cf0c1a 0x45c04c802d0dce 0x223c016804f135a 0x222408b87552256)) (q (w 0x17841e1404f9122 0x1e7c11b89348787 0x3f440a487c50fe6 0x16b40108fe50e7a) (w 0x30fc5fc8d030c3a 0x146c620888b135e 0x45c01683c3111e 0x13e02788830a36))) (q (q (w 0x45c01685290785 0x8de3828cec8293 0xb02027c04f1111 0x15cc6638219019e) (w 0x19943d38c7f02ce 0x13e0168099009e 0xf740b54099867a 0x149a10cc51b0c3a)) (q (w 0x3a160c1290642 0x42c6e681dd00ea 0x55c37583ff0f82 0x182438285a50166) (w 0xb04443407587a6 0x22244418099009e 0x2663aa90f8809f 0x1452059c04f022e)))) (q (q (q (w 0x171c1d68dcd084a 0x16940ab86eb0b86 0x222a160c3cf0c1a 0x2cc39782c10432) (w 0x45c02782df111e 0x2a941b343ad805a 0x9b43c086650c12 0x5ac05b8a4c86cf)) (q (w 0xb0447c861d0a52 0xeb447e80b30e5e 0x45c02782df06ce 0xa1c1f140b3805a) (w 0x1094325833103ee 0x55c37585c30b8e 0x5ae30682df0b4a 0x26439782191116))) (q (q (w 0x45c02782df111e 0x5ac7144099805a 0x264476843b000e 0x2cc0278117005a) (w 0x13e016804f09e6 0x1dec37389450d85 0xb204cc55f0e0a 0x232059c04f06da)) (q (w 0xb437389451e3a 0x2242046c04f022e 0x23ba0a4c08d0292 0x224447981490736) (w 0x13c02680b3011a 0x1dfc65186c0811b 0x186c026810e8167 0x101c3bf84770d46))))) (q (q (q (q (w 0x2cc4488075144e 0x19943048055046a 0x45c0168705011a 0x2cfc565402d809e) (w 0x45c027802d05be 0x151c2c4402d910a 0xf4815811b08ae 0x26c511403d8252)) (q (w 0x159c53f8b55046e 0x15430486650e0a 0x356c7c7404f8efe 0x97203ac1d706e6) (w 0xb343f38c09000a 0x38c2b9800580ea 0xb9c002407586ea 0x23141738074800b))) (q (q (w 0x1c841bc802d20ba 0x44a03ac0a107e6 0x417446288fd0046 0x37741bc80750f26) (w 0xefc76587708047 0x30e41db8341019e 0x1203ac7071f3e 0x15cc78288bf06ea)) (q (w 0xb439080231792 0x2365e488d8800b 0x221c00286010e35 0x2f2401680230142) (w 0x236a002c0a1110e 0x28444380051792 0xfa435040058046 0x19c030800f01ba)))) (q (q (q (w 0x408403d877480c3 0x38c2cb844d023e 0x16002822a80cf 0x135436b83bf06ad) (w 0x161a03dc70709ae 0x179446a409b817a 0x1401182090167 0x8e1ba8066800b)) (q (w 0x2244087c55f1ea9 0x45e79680051102 0x30e406784e300f5 0x1bcc002855f022e) (w 0x1ea08bc02d0bf2 0x1208dcc39019e 0x48c033410f821e 0xc6c2768ba50682))) (q (q (w 0x242c2af810f121a 0x19e08b802d000a 0x1403386ff11b1 0x2cfc46c4067822e) (w 0x19c46481991bba 0x2b2c002802d022e 0x1c5c0804005800a 0x15ba087c31300cf)) (q (w 0x33dc08bc95d0dbe 0xb9c782814986ea 0x15cc3908bc9117e 0xb4002905d1122) (w 0x220416b88b082d7 0x140b58573079e 0x15cc071814882d7 0x1439085e505ce)))))) (q (q (q (q (q (w 0x8240b588c5005a 0x5ae6ee814982d6 0x22440b58bc91105 0x6fc3c9837c82d7) (w 0x3d9a0dfc72f06f2 0x179c0d6845f0076 0xe640df8bfd0466 0x26c0de85731dde)) (q (w 0x5ac28d810f082e 0x180400287050eaa 0xb40a4911f04ee 0x8246ee80b282d7) (w 0x2ce447814902d6 0x231c032c60700c9 0x251478e81f08293 0xda0b5c0b3000a))) (q (q (w 0x140b588cd0da2 0x45a01bc0b30abe 0x52467b80e30db2 0x36cc17384ed0682) (w 0x45e016855f06f2 0xccc0cc8b3f117d 0x2cc0028037022e 0x1944834037805a)) (q (w 0x140b583171dfa 0x3cb401680370166 0x181c3424005911e 0x1444340378b4a) (w 0x16447802d0926 0xae43a683410dc1 0x19dc446406582e2 0x11845d881d50b66)))) (q (q (q (w 0x100c33d8205131e 0x193c346861b0ea2 0xc2418683411812 0x2e945e5838b086a) (w 0x4a46a6902b0b16 0x180412387550a3a 0x143738721005a 0x1dca059c5731112)) (q (w 0x2cc448411798b2 0x3c4cc8e008167 0x1d54059912a8293 0x4740d740b3800a) (w 0x222c2d980bb0352 0x13c4203801f006e 0x161454584e91762 0x1a3430d87510a16))) (q (q (w 0x21fc22b864f0ce2 0xe2c18483411316 0x12fc3aa8ba5171a 0x3b1412383790166) (w 0x14373802d0c02 0x1d5489580850e42 0x22444448573000a 0x6a41e084f0806f)) (q (w 0x7a454581d5041a 0x1b1436c871114e2 0xd042a084350ee2 0xe2c2c2858b0612) (w 0x1d5477d886b174a 0x31041238707097e 0x1e4c094851b0c02 0x1401b872f06f2))))) (q (q (q (q (w 0x168c4aa40b3805a 0x1c5c7e7411d9102 0x2d445388c9309ce 0x27c0218f6682d7) (w 0x1a243a68fa11e9a 0x323c0b58fe50d06 0x5c42ce8f950942 0x117c22d851b0c02)) (q (w 0x16142c58435111a 0x146c3838883023a 0x2cc08e888282d7 0x3f46a2411d800a) (w 0x5c42ce8f9506d2 0x146c3008707111a 0xb40b58883023a 0x15cc0598037000a))) (q (q (w 0x169437580768167 0xe8430d861d1116 0x116c54590051fca 0x1d542c2858b086a) (w 0xdc059851b097e 0x2f1c0c84077800a 0x31f43278673044e 0x220c1b48123104a)) (q (w 0x1dc08e82af0252 0x2ce01686010166 0x2cc445861d05dd 0x15cc01b80770a36) (w 0x1b5c01740379112 0x157c4718065077e 0xbe2af807b019e 0x220a032c333117d)))) (q (q (q (w 0x1de4408891053e 0xdc2af80230059 0x445d240239102 0xaac17283090167) (w 0x3c01280270552 0x165421183f1008e 0x125c74b840700ca 0x1e0c21f8b0b031a)) (q (w 0xf3c1eb84270706 0xb401184e308da 0x8e01b855f000a 0x1ec10d80cf146d) (w 0x2234441889102e2 0x138c236838f0f06 0x180401186f70abe 0x28e2032c02d006e))) (q (q (w 0x9c4e8407b850a 0xfc4023800f004a 0x101c17285950846 0x1e0c26a84971d2e) (w 0xf3c1eb84270706 0xabc03284e308da 0x157c002802d0046 0x2641c74023806e)) (q (w 0x91c1c683211122 0xb401b80051106 0x8c09980230246 0xba011c88f006e) (w 0x221a012c5f909c6 0x9e01680230926 0x151c21c80d5101d 0x7c2048b510752))))))) (q (q (q (q (w 0x12841d08a8113ee 0x169405688cb0372 0x2c3c28d890b0dd6 0x23f42f685f90bfe) (w 0x1c2a984850142 0x9c47986f5009a 0x221401680050046 0x8e09e8f66800b)) (q (w 0xae415f827d17f9 0x3440d981ac804f 0xc7c059402f856e 0x441c54037937e) (w 0x14641d4404789da 0x26c13d84a5194a 0xe00180bd0912 0x241a032c9bd1121))) (q (q (w 0x17fc0028d9b1d7e 0x30bc06f4099805a 0x2222059c0051152 0x246a06ac3191f92) (w 0x2cc1c683091392 0x224409487790dce 0xd0406a80051112 0x221c24d88be8167)) (q (w 0xa8448640d58aa6 0xb42fc80991d6a 0x14340875518ee 0x4763aa912a81bf) (w 0x47462a8bc91585 0x154c059888718ee 0x2ce00286810eaa 0x2ca08eceb5118d)))) (q (q (q (w 0x474464413d9e5a 0x414c056888a823b 0x636016816b8bfe 0x2ec47f280151505) (w 0x83454581a9035a 0x21ac2c281d5086a 0x2204008858b1b4e 0x1434087551882)) (q (w 0x4f425f851b005a 0x63408e41998166 0x140cc85f90bfe 0x10120c6c13d005a) (w 0x16943758a650796 0x231c3828665105e 0xcdc2fc85ff1192 0xee20ccc005005a))) (q (q (w 0xd040c6819902d6 0x32620b5c13d005a 0x4f40b588c50022 0x3ad446b416b8166) (w 0x299c56d418d8112 0x666002878115ce 0x4f40d9c8811106 0x2224059851b02d6)) (w 0x167 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16980287575),(1,11953927055660445671443),(2,17114726612),(3,6980034645),(4,16175112405),(5,1040455223477985427),(6,15101255893),(8,100609676443681),(12,10773348923201055662093),(13,855785096552431751),(14,1771072099552969424901),(17,16019779909550963639263238),(18,9408852905712442335273),(19,311996555573025425541281660950),(20,9002984003701568512133),(21,74357239914028594380767382),(22,17114497064),(23,982955826473919144470224642071),(25,72846230253995294234689669),(26,42540427889220429376047691204699529257),(27,6752071343057886617641),(30,508960090045816887),(31,3689691127350883926025),(32,34088551882759),(34,21460573363691889757585447),(35,55312968442330208312623145),(36,5192923329040936266926642786893864),(37,70126147119328882568233012),(38,15100207189),(39,1148550411634614312),(40,972891332120027271),(41,972891881876021383),(42,1148550411634614491),(46,14610393298168948572204),(47,1144053406526529648),(48,999917327058346121),(49,9195020328),(50,77077913294950920075657302),(51,563003285440004155),(52,9195003944),(53,9731907624),(54,4686036006804967399511),(55,37782769240641934750720017),(56,972895731307700276),(57,8449478081103512387636),(58,42540468429276600668293093236641538089),(59,9298023766404100423721),(60,42374213577169033840686215347518963760),(61,74357940935341591244529716),(62,77379554494590914934702240),(63,8560320698225723613237),(64,4685981958108659130390),(65,563009331411722260),(66,15032918049),(67,77378373754336014173110312),(68,9408924972660920164535),(70,9408979014755862495296),(71,4353872999242873102374),(72,1031442526463115316),(73,15101075568),(74,563012082607071285),(75,132505446195303),(76,9408866414867896041577),(77,50583239565331),(80,16979255381),(81,16175022289),(82,1139534415615680711),(85,2535593388461721943540232966684732),(86,127008962437172),(87,12819292285),(88,1153045209396535389),(89,77077286096587486241669168),(90,65289853135170858824146985),(99,117107988783156),(100,117107988668468),(101,4169432591650964299855),(102,5192928283823850755916473766117553),(104,1787976884513071108),(106,77077913195835441772232758),(107,172882053839338143530159276793478911459369),(108,9076653868811560468627),(110,999917328065290387),(111,77076954055251887924256832),(114,77078356160951922378596404),(115,574473698252265853157117050920),(116,508963389520404559),(117,118210050556051),(118,986406527840714899),(119,633898146676459607517467230240),(120,8449568153646620778548),(122,4612109406825844547617),(124,472950223541218124266982146088),(125,8560158546095391252520),(128,563017030140862524),(130,9408979020803848511703),(131,69827377766487),(132,224854020571180),(133,9076883578784056729640),(134,3837386676580274069545),(135,563003285439995957),(136,65289853135177458309832745),(137,8486511197878252994645),(138,106115153920052),(139,633902378433346121429419016316),(140,8560302678877800636552),(141,42373645595431285207631563796024565801),(142,77077913299450120180105270),(149,1044953874766004359),(150,19608222558516474070673989311232548900),(152,8892402627248012378327),(161,16175145000),(164,9076798001593969688708),(167,95118829191208),(168,95118829854760),(169,9335097462319832473640),(170,90718635196456),(171,125905154768936),(172,9297978736457221152821),(173,571987392802971689),(174,125905692565556),(175,125905155432500),(176,77077913376017366998450228),(177,35893517059874762025406493878528049255),(178,1148550411231813822),(186,4685941425712012869679),(187,1153061708313092311),(188,534855082268683806469490794558),(189,38388006963242141405921340),(190,1085494519158989007),(191,100617059360808),(192,96218475716648),(193,127005338427432),(194,100616522227752),(195,127005875298344),(196,127004801294376),(197,1040450275608510599),(198,631422266376505421531265663040),(200,819750800901324841),(201,1035923583015108649),(202,1035927981061619753),(203,1035927981531652233),(204,77076843289215202644164660),(205,9076766459352336187455),(206,2089335806503824843642167506575366),(208,4612217497064990793783),(216,97317987590184),(217,77076842856819608422629428),(218,572024226576769071),(219,508963388110790697),(220,61578758774869),(221,101716033871912),(222,17531453724441157293981700),(224,1139543212245393460),(225,6789194543930004275240),(226,8560118009300832780328),(227,8560081975006121230376),(228,8560118003803140194344),(229,70126147029208501911461908),(230,8560118009300698333224),(233,8302021240249244057760),(234,4648863265240792809516),(236,76473450488745095125958811),(237,65289853135172510507507753),(240,563003284097826848),(242,2292184663456304618860934349520912),(247,8892393620597372223599),(249,88519075438672),(250,13429734148748914237484),(252,4612194982366663901220),(253,1139511322648936488),(254,7674764375102713897012),(255,554003234286264358),(256,37783101295547710209122345),(257,4612194982366664163396),(259,77078356151944722721333431),(261,1031427681042202664),(263,77077913371525862199885888),(264,37936842579973),(267,4132561619850535206916),(270,1085491218207932468),(275,8855085734207045771305),(276,131957436235919),(280,16980385985),(282,9408924972660920426711),(286,72543444770686604279021585),(288,38388006990269788900204597),(289,8322211924),(292,4169450606599229218833),(293,16980295892),(295,6715177846115850952744),(296,648580473110831136),(297,106114751782952),(298,15101272150),(299,9408879932813805543464),(300,302089107283003952454703890501),(301,633902378027454688764212543529),(303,15436906601),(304,71335072956957909446852756),(305,79172421296220),(306,14631444625),(308,563000534983155748),(309,106114751537192),(310,132504104607784),(312,35666484901452295575085077),(313,292184680348143175578266746956),(316,4706091023448653364388929567383605),(320,9408924967160810750004),(321,12282388532),(322,12550823988),(323,12013690932),(324,274853519207739438184538759212),(326,210474894029341685010047090692),(327,4501537032622934777875),(332,35738289020960),(333,8707894651364148551732),(334,9076829514694921470004),(337,846777896022474804),(338,9002857885867223318580),(339,4381527900320891116878976013778996),(340,9002839868169239298100),(341,9002857882567748780084),(342,75566940623001156504936500),(344,68726724984883),(345,35665599322618872151064580),(346,4685981958111276490793),(348,34088551759894),(350,309510701745762383706624155669),(353,14363041916),(354,5111699592372379044828098356183081),(355,534854477731978015660810477628),(356,132504104345735),(357,15436529783),(361,76776087835077566113988807),(362,9076653869361651695668),(364,76775645023141755679858834),(365,101717106917416),(366,106115288719400),(367,106115287646248),(368,105565532897333),(369,38388006967746843095261249),(370,105565532897321),(371,105565531840553),(372,1148541614736023735),(374,1013409977488539702),(376,4686022498755535159343),(377,70126146885093315647807548),(378,1148550411231879292),(379,8560329700476303057032),(380,571990141984759834),(381,508960090381541455),(382,9372026980363983839438),(383,454916894383054889),(384,35738288988177),(385,4503229787094415509652984354898023),(386,563017031214342189),(389,455599717226260582550557196340),(405,9003096602489420021869),(406,27203708975713965023019052),(407,8892375597403105501320),(410,74357498236005668710023303),(411,963886880704495670),(412,2576138397908276654113774499119148),(413,999917878961651844),(414,14362312789),(415,9445746397715198877729),(421,4686036009553746206767),(423,9298239982616856305696),(424,1416249782725790216245446127486174649355960360),(425,38083524784860919811653676),(428,963875881762865213),(429,12953575596),(430,38388006967750141697253431),(431,9408979022454189777089),(435,9408924972110090608680),(437,12819292332),(439,584377824689692690899568074804),(440,1044958823038181559),(443,37783064348007571302817812),(447,1135023663994511457),(452,138552692973661),(457,571992889958408224),(459,77380661434359820882386996),(460,30240126844950),(463,19608222563471558847646971977061941252),(474,69219305198682468769243342),(476,14362148949),(477,73752924578173869939130501),(478,9445872500154771898583),(484,574473395282612384192801513524),(486,626471412470813048267707555908),(488,9335052419175995318471),(490,37783101291039162913693736),(492,4381527874628597679117423983648821),(495,1040457422299242536),(496,1148557008301646014),(497,9799016488),(498,1099010815599329485),(499,9445881515601102069975),(501,8117540287063730061449),(510,1085494519159070935),(511,1099010815733571789),(512,224306412503116),(514,9003096601389707247822),(518,4612235519711716900941),(519,37480722248666069948809260),(520,1148550411634647175),(523,562979093835259945),(524,20771662165439751099645084773223088172),(526,34155733477834273908514848),(528,4503229787091758849735900329721879),(531,127008694296791),(533,23386869877185156115637121595206511068727102251172),(534,277325772619590373231521382449),(535,21103888027317507410744828787643744276),(537,1022420481855356980),(539,4685909895568832258101),(540,531472590289100822),(542,563003285440004116),(543,999917878962077875),(544,21104029974474172029588672571012210732),(545,1153045213960839328),(547,139103053717710),(549,534855081420025466296696496169),(553,56630687997993),(560,37480722248663321169739820),(561,140202833535100),(562,4685936901221664596009),(563,14227513365),(564,9224227824150619832372),(566,1153061707440644256),(567,4612194978517433679918),(570,130300517253171),(572,67076048461901),(574,1153061707440652433),(582,139103723774005),(584,53332153114692),(585,62128246136873),(588,563017027993190445),(591,1108007568621101203),(596,62129319895125),(597,68726725287989),(598,8892199939422297325608),(600,72846340749789057327202344),(602,990910679573102740),(603,8449437548705657290792),(605,140203907473601),(606,531458844581601302),(608,1148540514956067020),(609,140202699579596),(612,141574580437445222013441812682720401498118),(615,563003285842878544),(616,772461571086626475855630899801196590480888147507484606468),(618,999917878962077846),(620,139102651064503),(621,123709488226454),(622,572025878998425655),(627,463926289976598566),(629,1148550411634532545),(630,4612194960923569856553),(631,16108011625),(633,140203907670209),(634,1139543212379906212),(635,127008023158934),(637,1085494518219137190),(638,436895897126084628),(640,9445746394409080692769),(641,454892702644117542),(642,68723436593172),(643,4353940564784772931625),(646,572017630178107414),(647,9408979022454189727959),(648,4612194985665198825513),(662,1153045214564884640),(663,1153061708514386092),(665,3837386676579804168214),(670,631425591254550755088939335804),(679,999917878962077843),(680,572010483352567863),(681,8322211925),(682,866596112242166784197556568142),(685,1153061707440627872),(689,9445872513899807907892),(698,4686036009551196028975),(699,1148557009375502524),(701,1139543212245393596),(702,563012082607030308),(703,562985691240636436),(705,2576175536109455283082613892792364),(707,50583239294995),(711,1040457421293019176),(712,4990047223805073543605530114949160),(713,807175293362781268495500492878),(718,609133602643964089856338354214),(721,106115287662644),(727,9002857885867223064628),(728,38388006931717495716503634),(730,9335137974922450968628),(732,69824827531317),(733,69826370822199),(734,1153054011261837488),(738,1062977070777794724),(740,4612154448320548741165),(743,959370087072161844),(744,35667370430758767011749929),(745,61026586763311),(746,132506789388328),(749,77380144799410672119767247),(751,67707778565886061436469312),(752,128108608659496),(756,495452590638030889),(757,68726725288027),(759,15638241320),(761,463926290647785513),(766,563009333559468052),(769,8560320688878397751429),(774,15638257704),(775,1080992019110461481),(778,604184865318429929678664278057),(779,1085476375001964584),(780,9445881518898026217662),(787,12953329760),(790,860287595594170409),(792,132506252402881),(793,70126110248360382821957830),(795,309517654397570906560058212428),(799,9445818460806594298029),(801,57730561705556239435866133),(802,391843407506776071),(804,563000536660934676),(806,1135037413527888044),(809,9298185902041758228518),(810,4169432591651031146543),(816,633898146196754209956886487200),(817,292187703031676620575099756585),(823,123709823836305),(827,4169428067157797052452),(830,633902378211998691249024852020),(840,19608344260406572436241153116915220524),(842,9408947495606456778942),(843,1751935993403334700),(846,140204578554060),(847,8117540287063797563444),(848,999917878961954963),(850,68725986730004),(852,62128917282833),(855,140202162692303),(856,42540468436704240904005374886506061865),(857,972894630654484501),(869,140202162528380),(873,9408924968810079191101),(883,16980549684),(885,16443547700),(886,16443416628),(887,77380587593332633129058480),(910,105559626522677),(916,1139536064413335652),(921,1080989263283650620),(934,4058752127205888040982),(939,35667148849124362691092516),(941,9664471073),(946,623995533130310267332200112324),(947,9408947495606255362220),(948,1130522268021588116),(953,1153061708313116862),(968,1148524020133584948),(970,213856219611140),(971,53332018872340),(972,216055242866692),(973,218254266122244),(974,9445602263833815408807),(975,213858904293420),(978,4612140932571314167849),(980,121504424288316),(981,101709120962600),(982,3350793),(989,3350807),(990,100615448477828),(995,4021845122214286106644),(996,2361467000100808409132),(999,3350821),(1001,1787975236655292420),(1004,8449622217735689380000),(1005,41875631369449486008200268956508528836),(1006,216057927548972),(1008,217707194990636),(1010,222105241501740),(1012,1148550411634614448),(1014,123709890928846),(1018,9335137992517187469517),(1019,972894630654926900),(1020,3187007),(1028,3219781),(1035,3285319),(1036,3318087),(1037,9335137996365948010660),(1038,222657145061452),(1040,217709342736460),(1042,127008962699430),(1043,4686036006805437251688),(1044,8560329696077518348423),(1045,68727060791341),(1046,3318097),(1047,1148550411634647238),(1048,9408979020803647176756),(1049,101553901355201108105232400),(1050,311996555573052452087250911254),(1051,3318111),(1052,9408979012007419551796),(1054,68723839148049),(1058,9076811514592278274198),(1059,77380144830934769194107006),(1061,69827377619015),(1067,990910679572701236),(1069,572025876515315744),(1070,9002839868169843277876),(1071,117111210000518),(1072,1139534415078260870),(1077,563003285440143392),(1078,37783433291900095455445025),(1079,139100905914420),(1080,1040453574210543748),(1083,572019281996062765),(1085,9076626847213594787892),(1098,69827377242133),(1100,1022420481855488052),(1101,76473450493253093336817872),(1105,119861063303365),(1106,4353900032386247680047),(1108,9408979020803646873652),(1109,122609976590540),(1113,1135030266232520913),(1115,1148557009375043636),(1118,4685981960860659482665),(1135,563012082741321796),(1139,3837386691972967055367),(1147,1144038014773264510),(1154,14967038156),(1156,1148557009375387700),(1167,67626139820100),(1168,563009333223923780),(1169,106115557081140),(1170,37783101318059662709833774),(1172,9408979020804720935127),(1174,1148557009375387855),(1175,9408924967162288283820),(1177,9002880406064718970932),(1178,508966138500735024),(1180,69827377725500),(1183,486444288650321940),(1188,1013431426824708302),(1189,77077913186856835860447377),(1191,125909182669013),(1196,17114325164),(1197,508967237945262128),(1200,101709120978984),(1203,30240126828564),(1204,118211795263540),(1207,572025880072536126),(1209,122060287959175),(1211,9408924972110560370878),(1213,69827176546366),(1214,1148557009375371469),(1215,8117526774614909304884),(1216,387322213545590788),(1219,1071984270166843558),(1223,3320765255823988736044),(1226,117107988676660),(1227,73751411801016595033145396),(1228,118210855846020),(1229,77078356160951921304895701),(1230,970583076095590595141503926313),(1232,1148541612990840974),(1235,1044953874564694152),(1236,572025879736934494),(1237,1108004270019068039),(1239,16107995241),(1240,572010483352526896),(1242,10134659209),(1244,127008962683044),(1245,572022030372397118),(1251,549710667369639997507639894057),(1253,1044962122311065735),(1254,74357940935342691024519315),(1259,68727664812085),(1261,2576158199508074935634890112557100),(1264,571992890495352870),(1265,562985690569449504),(1267,619044377583625475740123840644),(1271,9408924968812025708757),(1272,9445881522749001547998),(1273,31133160660864922755940356),(1275,623995533130310267332200071364),(1276,8523251547150365147188),(1278,3320792278522472734724),(1279,32989040255012),(1281,9335097462319832473652),(1283,69827377897573),(1285,531458844581601318),(1286,571992890495377446),(1287,3984965149814021595204),(1289,572025877991931983),(1292,69827377856604),(1293,1035897740867706950),(1294,53332018872373),(1296,8855464076159572877366),(1299,77078319244940828349309135),(1302,2535581006341135234067634657280044),(1305,414377898519330836),(1306,1031445275242299539),(1309,38085258954455229361668140),(1310,68727664648261),(1313,1148557009375518772),(1320,1044961022799028276),(1323,9408947493954839863391),(1324,83023128199221),(1327,53332622876704),(1328,83019436843078),(1335,8560320698775009263749),(1336,563017031214735452),(1339,563000534983155732),(1341,901254202544546668358113001492),(1344,53332153114644),(1346,37783064370525569775231029),(1347,46733271162933),(1348,9076811516241478590614),(1349,4649007398023202455628),(1352,314466089750377500406322790441),(1353,1013430876867526816),(1354,274748717414916102),(1356,8560262142083107954821),(1359,454896551404675113),(1364,831933489464146074151954939920),(1367,7969930296327293436039),(1368,68725181661204),(1369,9076879066384309231657),(1371,9076770979995400183955),(1372,972895730301067411),(1377,16913170485),(1380,38387490413869084560539692),(1381,15101247573),(1382,15101247700),(1385,118210453495860),(1388,9445818463007228567728),(1390,1035951623716372582),(1392,563017031214735420),(1393,4612194982366663966756),(1394,855785096552194183),(1396,1040448615468048421),(1400,55528894382085),(1401,69827377741886),(1411,633902378027517761154866208951),(1422,1112516666678870180),(1428,69827377725505),(1429,56631627399206),(1431,131951059410985),(1435,8892371098751481725064),(1444,8892371098751481217159),(1445,77380661402831873436532908),(1446,1135033556780195901),(1448,3689754181594427990020),(1455,32989040254996),(1460,37782363340203724858834988),(1462,4648867771589668995111),(1469,33853944789819433645621292),(1471,4612194980714644938793),(1476,4612172464368527310884),(1489,463926292258414633),(1490,508942496047636512),(1496,53332421550148),(1498,572010485097603104),(1499,1148557009375387838),(1500,1153061709319692478),(1502,106115690905654),(1509,35737148137504),(1511,35667149065325183895003177),(1517,69822679752751),(1518,1139531116745236676),(1526,1108007568553975958),(1527,140202162692279),(1534,4648867771589467684908),(1535,4648867771589669011500),(1536,1139531666433941652),(1538,68725651243067),(1539,8389361723),(1549,33852284393686771224117264),(1550,3984965149810598518789),(1553,127008492937429),(1556,30225285519868054475153412),(1559,9408979020803647135934),(1562,38387232159441056772317225),(1563,118209782145156),(1564,4353895502397200211990),(1566,68725651152941),(1567,563007134804648013),(1568,68725651284027),(1569,8892402629997193986224),(1570,1004420927289540672),(1572,68726725247027),(1573,9408974517205159870566),(1574,132506654990502),(1576,633901773675279406685503455420),(1586,468429892825489444),(1588,968378385771675814),(1590,1139532216055480524),(1595,1157494381789184064),(1598,130857387729111),(1599,1148550411634622679),(1605,572025876515348512),(1607,468396903785209861),(1608,631425591586592153365460287678),(1609,60480052568102),(1613,468429892288651341),(1614,972895723387936791),(1616,623995532539951399431013286036),(1619,1085494518219399313),(1621,68725181653069),(1622,33853944789827131569438764),(1626,9335137996363531780241),(1628,1819489987478298665),(1635,9408924972110560551062),(1641,9445818439365111021713),(1642,1148550411634450625),(1645,42540427923887284501318277863484997820),(1646,138553499295951),(1648,4612235515313066311749),(1656,69827377766465),(1657,1824027674583752780),(1658,70126220825214540153864254),(1660,4612194982366664065072),(1662,132504104681649),(1666,119861197504711),(1667,3984965149814424215629),(1675,3837386668332997222436),(1676,633902378359595187678180262094),(1691,68726255427661),(1694,4353900032388126875727),(1699,563017030878896181),(1702,53332622876737),(1703,571992890830938144),(1711,9445872513900143747292),(1717,972891882010476553),(1722,3689691126247949647876),(1728,609138438975003851867372839078),(1729,103912372674652),(1737,125908847091925),(1741,126459138875433),(1746,508966138433806372),(1748,69827377872958),(1754,9003002018649834406021),(1759,508960090515800143),(1761,9445818456959444811991),(1763,35737819324436),(1774,46733606707253),(1783,1062977070777933988),(1787,436884902143926289),(1788,572025878461554743),(1789,9445881507353825247377),(1790,9076798002144061571207),(1791,1080994217999245484),(1795,4686035998007800373303),(1796,567041827846159105529970335794),(1797,139102651064525),(1798,118761685901447),(1800,68727060570129),(1801,15101255815),(1802,572025879736934462),(1811,1031443076219043987),(1822,1153061708514320556),(1832,8892375602351109079176),(1840,15301681193),(1842,1148557009039925461),(1843,139101174472756),(1845,9335178535360133562461),(1852,7969952820925654245509),(1855,1819489987276906528),(1858,72241878047170970334658756),(1861,38386715538020300621275180),(1863,1139543212245655728),(1866,563003285440069692),(1867,15101280465),(1870,69827377766453),(1882,1148550411634647255),(1886,125908511531156),(1887,1148557009375518910),(1894,631423777755100336306609701014),(1895,1004372544080191591),(1905,572010485164728352),(1915,454910295300022313),(1918,454893802491289620),(1928,9003096605238333579460),(1930,468430989786751023),(1934,139103322218702),(1942,8389304373),(1943,47832447107091),(1944,563017029335531597),(1946,14315123789751604518916),(1948,17047142519),(1953,69827377872990),(1955,84024698282161779601981458),(1957,2292169807269803029477903456124964),(1958,463901001410486280),(1961,38386900045993434027507756),(1971,81073589989720068),(1976,436900846203306001),(1979,19647295310230786880356356),(1980,35667370430758766541848598),(1983,17047535735),(1996,1148550411634647206),(1999,463904850171043881),(2000,4058752127206894788649),(2003,633901773896676373164203933905),(2005,8191210144476200812679),(2010,81917643251765),(2012,68723839320112),(2015,53330676531248),(2017,572024229798355023),(2020,53330676514864),(2022,38387232159450402621153321),(2023,34156250045217882449068076),(2032,454889953395261476),(2034,68726725238869),(2035,1153061709118447799),(2036,8227819878902483312678),(2039,4612194981816908029993),(2040,69827377856572),(2044,8302034750498370273430),(2047,68723436593188),(2052,37783285780997898615840806),(2053,3837377684775725506565),(2055,572022031244599355),(2058,3837206520499544596488),(2060,508942496182009897),(2062,68726724976693),(2075,4169459613796068098093),(2083,68725181521973),(2086,972891881875234825),(2089,15435898921),(2090,4353900032388126728239),(2091,35665710034617308832768041),(2092,292179843464115450011937980420),(2093,103910358917182),(2094,53332018733109),(2098,563017030409134125),(2104,468412297619251205),(2125,4169450606598088564777),(2127,1783457341564592145),(2133,68726724984891),(2147,454899300049428500),(2154,1783487578738401321),(2160,68726725025851),(2172,106111328813108),(2179,468400752277233669),(2183,9445881521099398504638),(2191,382836208453361669),(2192,9445881521098123124919)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2749055 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a5c4c088070005 0x5c401d81a90272 0x447c37b8f4d1872 0x4f65db890c8007) (w 0xc09e8ebf02b1 0xabc1a08005005a 0x4f20acc4bf0166 0xb42fc80991d6a)) (q (w 0xe5c2604099800a 0x1c1c3bc8c2f125a 0x2640ac889102d7 0x3cd204cc341000a) (w 0x7d439e41598d2e 0x13420dfc51b1d2a 0x168459584e72016 0x75e0b885e91746))) (q (q (w 0x2640f4c3211f91 0xe2fc80028133 0xd0c3ee899d02b1 0x79c7e44159868e) (w 0x6a400a800302b2 0x1942fc8f4d02e2 0x1434087550aa6 0x264059802d0682)) (q (w 0x1b2c46e400383d2 0x2663aa8c771772 0x143408553110e 0x79e00181598682) (w 0x447c01dc03b1301 0xa441bb41e98136 0xe640f481a7150a 0x43c04d8417037a)))) (q (q (q (w 0x43e28d911f04ee 0x3a5439e9107042d 0x17f20f4c51b0c92 0x20ca0f8c51b14f6) (w 0x3f43ca886b00b2 0x20b442781f10176 0x5343e287cd0f9e 0x146c5b681a9035a)) (q (w 0x441c25341e983d2 0x1d5c5fe41f5a0e2 0x1cf435c87170b66 0x1bdc28d87391d2a) (w 0x146c3e385fc83ef 0x9fc04f82be8413 0x2a2c2d98bb0813f 0x297c2c584350c6e))) (q (q (w 0x2db40d4820901fa 0x43c0f48c3f03ee 0x1e620f4c51b03ea 0x5bc1aa87fb0176) (w 0x192439e81eb0352 0x73c0e8851b03ea 0xfec655855483d7 0xca40f541f78752)) (q (w 0x7c10b41e983d2 0x146c21e8e950e7a 0x3f40458aa883d7 0x20b442781f10206) (w 0x6940a687cd0f9e 0x129a045c5ff0a36 0x40e28d85fd042e 0xafc25082171891))))) (q (q (q (q (w 0x40c04f803b051a 0x2ff4109808b034e 0xbac087851b16da 0x1bdc0f485ff03d6) (w 0x212406081f08077 0x5c0d3408b8f3e 0x4c00e40178042 0x22c0b48017094e)) (q (w 0x146c0f582eb0076 0xd52009c1e90bfe 0x10541d488070ff2 0x146c3aa8e950e7a) (w 0x7da00bc02d0bfe 0x1fec4008809106e 0x7b47f2892106aa 0x12fc28d8755002e))) (q (q (w 0x73c0e8802d0bfe 0x10f400f8e94802f 0x17f400f8920803b 0x4c00b801d03da) (w 0x1a043aa84bf03d2 0xc059802d000a 0x21aa009c1e70a36 0x31243228d7501fa)) (q (w 0x7ac5b682171e5e 0x146c00286810eaa 0x124400f80070bfe 0x191200bc02d1502) (w 0x133423c83c70d72 0x205c06883a90872 0x1fec3ff87fd1012 0x5c0e881cf06aa)))) (q (q (q (w 0x12442fc85ff003e 0x221c00384851502 0x1d5400181e70026 0xe05986f7005a) (w 0x1ce439b852516f5 0xe00188888027 0x7636a86c507c9 0x194c0b382c5059d)) (q (w 0x1994203890d003a 0x1dcc36c87270c9e 0xf842af8771119a 0x594016877f0e0e) (w 0xde40018341000a 0x7423188c2803b 0x1ce200ec003009a 0x370a01dc38d067e))) (q (q (w 0x213c31787350a16 0x6b400a814d0f9e 0xc3c0ea820d0352 0x1a043aa803b0636) (w 0x1024388801d005a 0x1dc4393840708ee 0x5943bf855f0e0e 0x22e00280030682)) (q (w 0x7541068c931699 0x11dc397803b061e 0x193c33284070116 0x1dc43b987110e4e) (w 0x1dfc3aa87070abe 0xd04002800302ca 0xd6401d408b803a 0x1a547f384770e22)))))) (q (q (q (q (q (w 0x1dfc02683410ace 0x1c241bc8003000a 0x13400e808b1186 0x182c066401d8006) (w 0x1dfc332910f0fd2 0x24c46e408b88f6 0xa02059c0050d02 0x30600288831586)) (q (w 0x1b1404983e511ad 0x1dc439384070daa 0x1dfc383855f02ca 0x1434088870682) (w 0x336001801d009a 0x324c464867d11b1 0xbac1a9820d0a06 0x33429487390612))) (q (q (w 0x1c44327802d0eaa 0x1dcc33280b30ee2 0xf843bf87070abe 0x13400288870682) (w 0x243200ec003003a 0xc8401d40cd804a 0x1c9c20380cd08ee 0x1dcc3b886650e22)) (q (w 0x1dfc38383e10abe 0x221c016800502ca 0x334016403b8682 0x941f28902819b) (w 0x199436a86c5005a 0x1dc439384070ee6 0x221c2af870702ca 0x96002877f009a)))) (q (q (q (w 0x236439c82670da5 0x2d2c01685e90a52 0x1dcc332864f0e22 0x221c2af87070ee2) (w 0x94002877f009a 0x1dcc33280cd004b 0xec44383e10abe 0xc3bf804d003a)) (q (w 0x101200ec341000a 0x366c36286d50e4e 0x1c1c2af82350ee2 0x140b2877f005a) (w 0x22c56e403b8bda 0x1401685f90076 0x1c1c2af8b4a8077 0x740ef88870efe))) (q (q (w 0xd04001804d0076 0x3efc4444003800a 0x1a0404c401d8006 0x74441408b800a) (w 0x3cb40cc88808133 0x22c04c88890a36 0x3e7c09e4099803a 0x144488ebf02d6)) (q (w 0x3b32066c02d0006 0xae432783bf019e 0x1c1c0b885d1021a 0xe1419080cc8207) (w 0x1dca066c0990006 0x43e61781031896 0x1a043aa8c770ae6 0x53637b802d000a))))) (q (q (q (q (w 0xacc0678cc71119 0x40c2ef851b03ea 0xb400286810eaa 0x264066814d0dee) (w 0x237204cc5730006 0x12066c8cd06c6 0x3563aa8bbd01aa 0x22fa081c099003a)) (q (w 0x3ee43aa8bbd06ea 0x40e04c80030206 0x5367cc84110c59 0x59612d877911fd) (w 0xb47cf808d1219 0x27c429e820e811b 0x31dc383808d0cca 0x23600286810eaa))) (q (q (w 0x2364494864f0ba1 0xb43aa90f91122 0x22420b4c0050dee 0x5a4332816b81ca) (w 0x15cc3838005011a 0x12842d9803e811b 0x2ec35c8c491e62 0xaec0d4859d1562)) (q (w 0x1bdc7a68171021a 0xda446c403f8a36 0x1401f8cc7021b 0xb4001808d0e0e) (w 0xda4622403f819e 0x146c0fa82b3007e 0x2640018755011a 0x7408186f7005a)))) (q (q (q (w 0xfe00388871112 0xfc001831d0709 0x22e06a808a8133 0x9a206ac007110e) (w 0x4e406a851b064a 0x146c0d94103805a 0x26444480d50206 0x2344434103807e)) (q (w 0x7b439a408d800e 0x324444641398e72 0x1cbc0028887125e 0x5c44ac88870ae6) (w 0x4e435c87110576 0x77c001808d0a36 0xb40038099007e 0xfe44481030dee))) (q (q (w 0x1dfc1c5812308d9 0xee401f80050006 0x1461780b28133 0x4146e140b38abe) (w 0x2ca081c55f0efe 0x3cb40028103019a 0x40c2af80c08167 0x2640028007110e)) (q (w 0xa0444140c1807e 0x9408740cd8abe 0x1bdc00388870abe 0x40e002877f005a) (w 0x40c08686650261 0x30401686f70d62 0x264443855f0006 0x1401f877f000e))))))) (q (q (q (q (q (q (w 0x31fc3638206807f 0x17b40028eb5120e 0x37a04cc02d0bfe 0x23641b181151e5a) (w 0x14340811d031a 0xb42ff85f90bda 0x236479681148183 0x154c01685f91192)) (q (w 0x1434080c1110e 0x443c224869c81bf 0x1e044bb8cd5105e 0x962081c8bf118e) (w 0x15042a38c910e22 0x124441783bf098e 0x22446a88d70a36 0x12142a985ed0206))) (q (q (w 0x53446340898142 0x6e404483750143 0x221c37a802d0bfe 0x37c00286810182) (w 0x30601f801d0113 0x40e6248f3116f5 0x4160169053007d 0x1b1c15e835f1121)) (q (w 0x178c4ff896711ae 0x282c0b3819f1f32 0xfc2ff85ed0006 0x7406086f7005a) (w 0x1408286650e0a 0x1475a888a821f 0xaea098c02d0bfe 0x1bac0b38f1108ea)))) (q (q (q (w 0x12ec30c41699f32 0x235c66a878106d2 0x124428d83a102d2 0x43c09888870aa6) (w 0x222400e81050e0a 0xc00280c10dee 0xe016803f0bfe 0xb42fc83751191)) (q (w 0x76001803f0076 0x1540508e97160d 0x17fc2f6801d0cca 0xec002877f005a) (w 0x23ba00ec003007e 0x41411a8055829a 0x13401d801d055e 0xfc2f685ff0006))) (q (q (w 0x2aa2001c005005a 0x20b442481bf0702 0x146c62087e50f3e 0xee1898c04803b) (w 0xfe28d8f2d0365 0x4174050c9091121 0xde4002802d02ca 0x20b409488328183)) (q (w 0x746208d371972 0x8ec11782450a36 0xb40608889020b 0x30600180050d02) (w 0x304045803f1111 0x35342a088a8807f 0x22e448800520ba 0xfe003803f110d))))) (q (q (q (q (w 0x2432060c7790ddd 0x21e423f80c1003a 0x23ec122822f0476 0x17e42ff8d9b01be) (w 0x1a04016803f0bda 0xfe001822d000a 0x15dc072866d10dd 0x146ee88910e0e)) (q (w 0x1d62b980748183 0x240c09e86431df9 0x1c37b800500ea 0x17cc4834075805a) (w 0x1403a8779121a 0x1406080a1005a 0x23203ac03f0772 0x1d603a803f02b2))) (q (q (w 0x1434081050005 0x9f408140a1805a 0x19a060c6b90d7e 0x30415d8bfd17fe) (w 0x146c61e81711e2a 0x34dc0eb40678dee 0x2844468f1500ce 0xc00286810eaa)) (q (w 0xfc03a8889005a 0x914117801c807f 0xb200ec51b187a 0x85c8044067a0a6) (w 0x2a042488017003e 0x19c01f4017910e 0x19e3718206807f 0x1994382905d02d5)))) (q (q (q (w 0xcda03ac005007e 0xde40b280750116 0x1d6002802d01aa 0x415c31d838101dd) (w 0x5dc1a08541080e 0x24b475f80e51252 0x1994382822d0ef2 0x3bf41bd82708117)) (q (w 0x2242050c6f7153e 0xfc00180050116 0x22e01680750dee 0x53439480a11485) (w 0x1404580651122 0x1c01f85cd0006 0x22e0168075055e 0x221c1a08ebf022d))) (q (q (w 0x1d540458c77011a 0x1401f86650d02 0x59203ac075000e 0x14016807509e6) (w 0x13ac4414075807e 0x1a040168105110e 0x1c01f8003000a 0x47203ac88900ea)) (q (w 0x17fc2e680050132 0x19c477408b805a 0x1404588c31122 0x19e01685ff0bda) (w 0x4c42e6805500c9 0x142a98067055e 0xb403a85ff007e 0x14340801c80ab)))))) (q (q (q (q (q (w 0xb400180750bfe 0x19603a808900aa 0x30f400e8131002d 0x15428d80650dee) (w 0x17fc01f80050d02 0xb400180750346 0xbd400240179112 0x5c0268887002e)) (q (w 0xfe31c8ad8803b 0x11ec2718dfb10d1 0xb412280050efe 0x21a202ac0170006) (w 0x154565406588fa 0x2cc0664055802e 0x1340028055110e 0xd040124067802e))) (q (q (w 0x221c00e877f0d62 0x5c026800500aa 0x9203ac6f7005a 0x15400e8075021a) (w 0x1fa200ec067002e 0x5c0028003045a 0x236401f892e804b 0x9400e85f91b36)) (q (w 0x1dfc02a88870abe 0xc1168017009a 0x4b2001c005005a 0xc4424005827e) (w 0x130c1e884d28007 0x138424787071c16 0x2dc2bf8994802f 0x1c1c6fe8d190ed2)))) (q (q (q (w 0x22044488573091e 0x18c1f8401d8006 0x1fdc4598999001e 0x138424789690d3e) (w 0x72012c4070756 0xf9c20383ab09c2 0xc35780170f26 0x760018bef1106)) (q (w 0x25f44968c6d1335 0xc840f0402d8e0e 0x223429183d4807f 0x74365888f1102) (w 0x344448003001a 0x760018bef0006 0x266439385a70559 0x1bb44b480250122))) (q (q (w 0x5c6fe84d3003a 0x1c1c00684e10d5e 0xfa00ec003091e 0xfe44180258252) (w 0x2dc04140559112 0x1ccc1d084b500cf 0x1d6445831b0c3a 0x760018c230039)) (q (w 0x14bc4ac869b0eed 0x39c05181510e4e 0x26641d8806907f2 0x37f426980db05c2) (w 0x1c1c0a184e117da 0x20e001801d091e 0x1dc41a084bd1101 0x134c0678d050e4e))))) (q (q (q (q (w 0x50c2708bed0c7e 0x20c13687810ece 0x7424787070596 0xb444840838006) (w 0x741b3803f0006 0x3282041c8890106 0x25fc1438089939a 0x134c2d38999132a)) (q (w 0x138400489691bfa 0x1bb4016848f0e0e 0x308c0418003003a 0x2fbc001401d8006) (w 0xc006801d0107 0x220408d888c803b 0x37f40ca8ab30117 0x123c38382cb09c2))) (q (q (w 0xeea046c01d0006 0x308c04640998dd2 0x22a041c0830006 0x246cd801d0596) (w 0x20c00e84e11846 0x2d4445408b8006 0xc2453b408d9106 0xc4285832f0856)) (q (w 0x36d40148d05016e 0x448436287270ed2 0x2343c0876706c6 0x1a8400783b11122) (w 0x1abc0048dfd09a6 0x123c383808b09c2 0xc041802d003a 0xa1c2d38088803b)))) (q (q (q (w 0x2664048899512fe 0x308c4b48dfd09a6 0x1bb4247870709c2 0xa400b80028053) (w 0xc006801d0006 0x382c44840178ae6 0x107c52c83ea803b 0x13dc1fa83ef00d2)) (q (w 0xa61d584e1079e 0x1e62016c51d1109 0x9c43d984a70422 0x26c13b80411e8e) (w 0x1aec0b985d88063 0x415c0208f7680d3 0x1060ad86f70692 0x1fd41de85db080d))) (q (q (w 0x8e434740838f0a 0x22e11487728113 0x2362ab855d0769 0x1a4204dc5291109) (w 0x1f82050c7010caa 0xaa051c313064a 0x18ca015c4e309b6 0xc4461440b3814a)) (q (w 0x2a1c14b81b50646 0x58a05ac2770186 0x2fc82c40c18df2 0x232061c2770172) (w 0x371a046c55d1292 0x1ac08c40cd88ce 0x1be4767830281ab 0x65c0e640db8ca2)))))))) (q (q (q (q (q (q (q (w 0x119c86340df838a 0x61c2f085e281cb 0x139433040e78b4a 0x156a077c78b08f6) (w 0x19c44c341038f06 0x436092885a820b 0x43e1498a95052d 0x2202055c9f30155)) (q (w 0x22a08bc89310b6 0x33c4d0856706d2 0x2f7402884068117 0x357c36a881a80a3) (w 0x46e004888a8233 0x4761f7812b07b5 0x1d7a092c1e3206d 0x39a096c6570a96))) (q (q (w 0x405417840e78e1a 0x1acc01d41318466 0x8cc03c413d8a0a 0x275c291846f0e22) (w 0x1142ec4079864e 0xac414a40458bae 0x5461188890829b 0x56626f85350105)) (q (w 0x3e7c7a68f1517f9 0x5c74e889282b7 0xd20b2c88702c7 0x18d43718f111e3a) (w 0x5f42d2860509ea 0x117c04440358f0a 0x187c683868a8113 0x1fac22f824c82d3)))) (q (q (q (w 0x11843ee868b0d1a 0xfdc24b83e282d7 0x109c74b856109a6 0xf3c306870b09c6) (w 0x23cc00b891282e7 0x15ac014840682ef 0xb62014cc230ae2 0x150467a418d9572)) (q (w 0xd24506827902ce 0x6663068028832f 0xbf42288571023d 0x181c03f411f98fa) (w 0x68e32d83c4833f 0x19740b681ff0ebd 0x14b4221807c82db 0xc475407d89ca))) (q (q (w 0x69e2f78dee834b 0x4cc03e41ad826e 0x902099c78300fb 0x2c16c41b38de2) (w 0x4742ac88a28017 0x27bc51387ec823b 0x1f6a0dac1430012 0x16940cf83af0dd2)) (q (w 0x6361e7818c833f 0x142c09b861b04c1 0xee01d8fff203a 0x16943038a990c29) (w 0x104c3e941bf9372 0x105c35c8304839f 0x1e94632800483a3 0x162ff813f0dea))))) (q (q (q (q (w 0x220c00690471109 0x75e447813f8c62 0x221c0eb81631111 0x3c741b8888082c7) (w 0x1584233808316be 0x220c18c84e3001a 0x75e448814302a2 0x224c26c8d4f1101)) (q (w 0x119c27e41df802e 0x2140ef81e1910a 0x58c0eb88911112 0x1720efc887111e) (w 0x5d43cd80c3028a 0x2fc05c88e713fe 0x223412f85a116be 0x1bc408d80090052))) (q (q (w 0x50c44380171126 0x75c44481e104ee 0x220c02f8881111e 0x5c0b1889103be) (w 0x68c595405d910e 0xf8c0e381671926 0x4dc409879b013a 0x5d408787dd0fc2)) (q (w 0x97c2d088e715e2 0x5c4498029111a 0x222c1368143110e 0x276c50e409d84ee) (w 0x14742c5845908ba 0x21a43ad809d110a 0x50c44986f1196a 0xc8c18881d71112)))) (q (q (q (w 0x2204184888f0af6 0x17418c888300be 0x221c00b81631122 0x19bc091825080bb) (w 0xac29b84711526 0x54444180e30e1e 0x2d7c4408f2d1122 0x276006888508ce)) (q (w 0x3a014c02909dd 0x34142b88e0d0a9e 0x12e429884470762 0x1b9424784e11802) (w 0xa62f680288187 0x13644408fb50185 0x7840b28891003a 0x174443809d1112))) (q (q (w 0x1a040148886813b 0x111c1e6402980ba 0x164c1d384311f86 0x127457885a102d2) (w 0x43e32886f10dca 0x1484108861b0835 0x52c00c81a708b6 0x204c087888b02d6)) (q (w 0x1e7c3ee87c5100e 0x664446865102ea 0x9dc0148967026e 0x13640618881016e) (w 0x221c00b8893003a 0x544444889100ba 0xb741ca40199106 0x17ec0b4401d86c2)))))) (q (q (q (q (q (w 0x10dc05a89db0eba 0x4bc00e88810062 0x84434812d04d6 0x129c35486b70d76) (w 0x119c28e8a330f2e 0x5444448019110a 0xc4418c83231106 0x1bc404e8309064e)) (q (w 0x17444380171126 0x38c387802a8033 0xa614580d8803b 0xf8c7288b4910bd) (w 0xa2015c4e50286 0xa63868187015e 0x1ac17b832f080d 0x434091886903a6))) (q (q (w 0x11ec3aa8143022e 0xac014888109ca 0x123444884bf159a 0x189c07740318032) (w 0x174018888280bb 0x222400c84bf159a 0x1234448871313ae 0x1c9c42340318032)) (q (w 0x9b41b48cd5221e 0x13c444803f0f02 0x123444880311126 0x322a018c1430032) (w 0x145c2c1850501fe 0xc6c49c8d470c52 0x16842e480931106 0x1a0402682430e26)))) (q (q (q (w 0x222456680970236 0x289c08e405d897e 0x2402e8893036a 0x2b3423d84e50002) (w 0x50c00c84bf1112 0x90a02ec031111a 0x17400c849d1d3a 0x1c24285b080d7)) (q (w 0x1ac44240978aa6 0xc44468549012e 0x90a018c01900ba 0x224c001849d007e) (w 0x1ae00c805d0062 0x1ab404bc61b0955 0xb741ce81f308aa 0x2bc035878104da))) (q (q (w 0x1274121805d0286 0x6401888930006 0xc24e8243049e 0x6402e80311126) (w 0x272c16989e68063 0x163c1ef894f0dd2 0x1c3430685a501ce 0x193c4b08d8080bb)) (q (w 0x18747f888270636 0x1d5402e888b135e 0xabc25f8acd0002 0x640268243015e) (w 0x1c343068031111e 0x1fb403f405d830e 0x2b340c3860d020a 0x1fb403a8019097e))))) (q (q (q (q (w 0x224c12b81051106 0x223c306818700ba 0x12fc56684e50062 0x17600c804d0486) (w 0x4f42cf90550089 0x17bc1d786e90b82 0x209c30d861d1116 0x38543898651060a)) (q (w 0x12fc56684e5111e 0x2234157804d0486 0x1bd4018805d09de 0x19c16340458032) (w 0xf8a033c31b0c3a 0x3a5c05b83f91c4e 0x222c1d7894f0396 0x1394018888f00ce))) (q (q (w 0x13412184bf159a 0x2dc0a640678032 0x1dca035c61d058e 0xebc03f8e850b1a) (w 0x3a5c193806b1116 0x220c3c182e90206 0x12fc56684e500ce 0x223c0268243015e)) (q (w 0x64018805d09de 0x1aa022c0451126 0x1142f7888b064e 0xc4447805d09de) (w 0x90c25f8acd09ca 0x67a022c019009a 0x6425f8acd0002 0xc9c1ec405d8c1a)))) (q (q (q (w 0x17444589af00cf 0x2b342728031111e 0x640268243097e 0x222a02ec0451102) (w 0xf541ec850b00fe 0x12fc56684e5064e 0x2234277804d0486 0x2224022888100ba)) (q (w 0x1ae00c8031111e 0x1ac2f780671115 0x114440805d09de 0x2b3402684e50486) (w 0x223c00c84bf1112 0x25c2e040458062 0x1762d283af0dd2 0x222a033c60d008a))) (q (q (w 0xc44478067012a 0x16e44494067808a 0x640338003110a 0x16043278a5680cf) (w 0x147c22d8169147a 0x16dc2f5814713fa 0x2bc2d0861d11be 0x186c0d6406b8e12)) (q (w 0xc9c29184ab04d2 0x13bc065806b1116 0x1b444984a9110a 0x223c0228067111a) (w 0x11412780190062 0x154c12140318032 0x6600c8031008b 0x19e006803181ca))))))) (q (q (q (q (q (q (w 0x226c1b8821f0cfd 0x222c01a8e8f0c22 0x220c09f889100ce 0x64447809308f6) (w 0x36c4464035802e 0x2bc0d9888b031a 0x6430086810e26 0x220a033c0171126)) (q (w 0xd403381510062 0xc6271800d110a 0x63444680e30181 0x54417380311116) (w 0xd4340860100ce 0x3444284e30032 0xc600b88931112 0x221400c8ef71115))) (q (q (w 0x18c44414035801a 0xd41fe888d08ca 0xd600b88930032 0x2f406280411105) (w 0x640d98efd02a2 0x2e271800a8083 0xad461c8c9d1f41 0x222c005888d0ca2)) (q (w 0xd444786010082 0x221437880311102 0x5c00684e31126 0x76a018c8890032) (w 0x11400c811b0bfe 0xc456684e5110e 0xebc0df40359112 0x222c4a78e970dd2)))) (q (q (q (w 0x139401a888f0222 0x2b3444380450032 0x2292020c8890062 0xb8c3e48131209a) (w 0x74430087131c2a 0xebc09e894f1d2e 0xd444781111116 0x6444380450dea)) (q (w 0x22240188acd09ca 0x1f62033c041111a 0x7542b385070f52 0x222c1d7813d03a2) (w 0x10444684e50222 0xc6c27680671126 0x223c1a781231106 0x400c80450dea))) (q (q (w 0xc44438889159a 0x189c0814041806a 0x104033889300d7 0x1060188889159a) (w 0x10413b83271c11 0x223c088888b075e 0x2b3402284e5006a 0x644448031110e)) (q (w 0x5c4498e9d0063 0x198a020c887006b 0x22341e7860b032e 0x223c26c88810be6) (w 0x224c37880190bfe 0xbfc4424067802e 0x104448806700eb 0x221c01880191116))))) (q (q (q (q (w 0x221402f871c80cf 0xc444780670012 0x1044488887002e 0x1fe00480cc80bf) (w 0x220c2bd830903c1 0x224402f888100fe 0xc403380090082 0xc9c0024041911e)) (q (w 0x10402285ff000e 0x3cc413940058032 0x152438985f91426 0x224c0dc8007090a) (w 0x1408d8003110a 0x223c02086f5008a 0x3a002c0310032 0x89c06e80610c06))) (q (q (w 0x193c222818f089e 0x181c63e882505fa 0x5c3408031079e 0x10600c80050c02) (w 0x224426c80750031 0x17e4458031006a 0x2adc1328e79001d 0xebc5ee80511a0a)) (q (w 0x1462708e0b1d7a 0x147450e80690339 0x89c02888850b52 0x1a04020888d0ca2) (w 0x180400b88930de2 0x1c3c02f8019000a 0xc444380351122 0x14670580c28083)))) (q (q (q (w 0x119c44380351122 0x220400c8efd016e 0xd0408f40358082 0x644505812f01c2) (w 0x19d40b38883044e 0x209417e81970c9e 0xd4445860718fa 0x1bc43408031079e)) (q (w 0x180444380171126 0x1044408019000a 0x138450e8884806b 0x15041df86bb09aa) (w 0xad42ee85d9019e 0x22340b88c390ca2 0x1bc40208881006a 0xc444380171126))) (q (q (w 0xd600c80050c02 0x28c49f8c1d039d 0x187457182010afa 0xd4249804516fe) (w 0x10600c80050c02 0x104445860700b9 0x124c442803115d2 0xd40228019000a)) (q (w 0x1c5431180aa8083 0x12ac05f80b900f2 0xc9c29189d70d4a 0x1b44498709015e) (w 0x1bd40228041111a 0x1401880190c02 0x2dc01d405d806a 0x22141d780450a0a)))))) (q (q (q (q (q (w 0x6400280350926 0x1d5c04480228077 0xec0ad8bfd0ba6 0x1b47cf888b1e5e) (w 0x1044468fef02e2 0x220413b8645007a 0x1bd402281d100ba 0xc40028601006a)) (q (w 0xd2422540058032 0x774002807a8033 0x181c3b2804a8047 0x169437583af09ca) (w 0x2c744d54031800a 0xebc04884e10bde 0xd60028157091e 0x346c98cdd05f9))) (q (q (w 0x143406781788077 0x221a01ec6510692 0x2c742c84035806a 0xa0c0ab83af0bde) (w 0x106002820b05b6 0x2442708e0d088d 0x17600288911b26 0x138438585a50669)) (q (w 0x17e448583af0122 0x17e00285ed0c02 0xb0a030c2471361 0x32404c405d80ba) (w 0x1e142ea811880cf 0x872034c00502ae 0x3a5c0254075800a 0xebc2f7894f09ca)))) (q (q (q (w 0x41c444804b800a 0x223201ac05d006a 0x3fe444440798062 0x3a2c15f8545019e) (w 0x18941df884b0d7a 0x3e8420685d90a82 0x385432882b5104e 0x1ee37e871302e2)) (q (w 0x17c03d803b1119 0x1cbc4438009111e 0xd7201dc75500ba 0x222403c86010ca2) (w 0xec004888f020e 0x2602e872f006a 0x29ba01ac02500b9 0x98a01dc00502be))) (q (q (w 0x220c3d580fb0a46 0x46c2f7888f006a 0x140ab805d0b52 0xd601a888880bf) (w 0x12e025805f1111 0x6dc4928bfd2011 0x174202fc171099e 0x2084119874d005e)) (q (w 0x180437b898f1f9e 0x1c544368584805f 0x116c017848b0a86 0x148c603882b00be) (w 0x5c44386f70196 0x3a017c6011126 0x21a44148995146a 0x27dc30d84290492))))) (q (q (q (q (w 0x181c01d87650b82 0xd4017888d0b4a 0x46c1d7888f0c02 0x12c39786eb0b52) (w 0x1402e80091112 0x14cc0698f66805f 0x541f883bf107a 0x91c33b8f4d00ae)) (q (w 0x221c0b88f2f09ca 0x3d3200ac893002e 0x14cc59783bf1ad6 0x1e0c081808b026a) (w 0x3a5c0b880151106 0x1394447888d09de 0x46c1d78031129e 0x224c02e872f0b52))) (q (q (w 0x26004804b005e 0xc24491820508dd 0x9ac1b4812f072a 0x5c443852304c6) (w 0x31c154402f800a 0x140334031850e 0xc60028030806b 0x137c54488450119)) (q (w 0x26540c280408077 0x1444082db096e 0x1742d180548083 0x30dc16a404b800a) (w 0x1c3c02580f1015e 0x221c02e88810506 0x30dc01d404b800a 0x137c01a88810e1e)))) (q (q (q (w 0xd600488870096 0x1ca01dc0091101 0x3c0298ae5155e 0x12e03b85a301e2) (w 0x104397829d00ed 0x14e002870900ba 0x168c3c880f10f79 0x1b4449805300ee)) (q (w 0x16a408d888d111e 0xa0c05680410e5e 0xec444800500ba 0x12a01ac0350012) (w 0x139444787f71d2e 0x46c05783af129e 0x10402e872f0b52 0xec01a80050506))) (q (q (w 0x138403840098012 0x39ac1b74035800a 0x1b5482d80050dd6 0x286201dc6351036) (w 0xe24020c2f30792 0x224c1a4803b1122 0x2444088850006 0xee00285d502ae)) (q (w 0xd244dd81290839 0x1bdc00188930097 0x14e4408885111e 0x14a020c0050081) (w 0x345a01dc0090076 0x3fa44e340538bf2 0x25ea02ac34902e2 0x33cc06b840b123e))))))))) (q (q (q (q (q (q (q (q (w 0x2f2c186858b0a96 0xe4c28e8a5f1cfe 0x224c1a48129070e 0x1a0444088850006) (w 0x224a02bc03b0012 0xc01d888f00c2 0xee44080570012 0x1402bc1c11105)) (q (w 0x16142a0812080bb 0x88411180a9014e 0xa1c49182a90eb6 0x71403183e3132e) (w 0x220c13680fb039a 0x24375805d0712 0x142ea87ab02ae 0x22544358b7a80bb))) (q (q (w 0x3f0c029842f1e2a 0x40418a8a1903da 0x19a401140538e26 0x5f463e83ff080e) (w 0x1437585a50e16 0x22342fc80528047 0xdbc09b815d0046 0x40450c83090c36)) (q (w 0x224438988850712 0x2400188930b52 0x15c00286110d02 0x1d6415d4023800a) (w 0x8a029c6b903fe 0x17400480031e72 0x241bf40239102 0x223c0ab85ef01f6)))) (q (q (q (w 0x6040e44057800a 0x29441f1800f03ba 0x2264143828502a6 0x17bc02b8e67054a) (w 0x1eac00281570dd6 0x220c443802300af 0x2ed202ec0050076 0x128400f8b5101fa)) (q (w 0x4e4311842f0882 0x1c4c49c8a19025a 0x224c2d488910712 0x7e00488850006) (w 0x1e62016c0090059 0x128c4098c8f013e 0x152c02186bb078a 0xad40408fa10bb2))) (q (q (w 0x10e300865102e2 0x89c0c8812f1f55 0x113c33a845106b6 0xbf463e8a030c9e) (w 0x22342d28607104a 0x224c00f802d0086 0x8c44786011106 0xc79c8881110e)) (q (w 0x1740028009110a 0x381c022401f8076 0x2400188811126 0xe841954023803e) (w 0x3ec3ad8ee2805b 0x146c44181570f56 0xee0028009110a 0x128450c802d1119))))) (q (q (q (q (w 0x1214375803b0bf2 0x1c2f680450a36 0x2444280031126 0x124c02b402d800a) (w 0x2214441802d111e 0x14011801f0012 0x8e075800e803f 0x122016c0091109)) (q (w 0x1e140348f1d08d6 0xee002801f1112 0xaaa021c0050551 0x141514049800a) (w 0x17600280c680af 0xa1a02fc0050191 0x143734061800a 0x1a600286ec80cf))) (q (q (w 0xa0a036c0050dd5 0x141424071800a 0x1ee0028e6680f3 0x20e203fc0050f55) (w 0x144914081800a 0x22e002885c8113 0x21ea046c00510dd 0x1445b4091800a)) (q (w 0x25600289328127 0x25a204bc0050b5d 0x144cb4099800a 0x27e00285a2813b) (w 0x20c2051c00513f1 0x1442b40a7800a 0x2ae00285ce8153 0x265205ac0050535)))) (q (q (q (w 0x1405640b9800a 0x2f60028114815b 0xc2a05fc0050b69 0x1456940c1800a) (w 0x1ce00280728187 0x55a062c00503f9 0x1416f40c7800a 0x32e00284688193)) (q (w 0x552066c0050865 0x1400840cf800a 0x34e00282da8023 0x82a06bc005029d) (w 0x1425b40d9800a 0x21e002808681b7 0x7ea06ec00502c1 0x1425840e1800a))) (q (q (w 0x39e00282a681cb 0xdba075c0050ac5 0x1403b40ef800a 0x224401d888e800b) (w 0x220c27180188077 0x24444824b02a2 0x6601d8891003e 0x2224125850f1125)) (q (w 0x224400f800900da 0x154c00c81770032 0x32b48704019805a 0x104292851316d2) (w 0x36a432e865b0932 0xc44987130b52 0x224c06383490012 0x6400485d50006)))))) (q (q (q (q (q (w 0x360c3ce403b805a 0x9b40e280df0136 0xec441807f0f16 0x173400480031126) (w 0x6444485d5018e 0x9f420c403b803e 0xd2c42584990d7e 0x5c461a834913c2)) (q (w 0x1062fc87010e26 0x10444186311111 0x242d480031126 0xec00f802d0032) (w 0xb400f88891596 0x7c4444019911e 0x1341fe8886803f 0x7c00c802d111a))) (q (q (w 0x13400588f28077 0x7c01d890b0006 0x66004802d0032 0x220201dc0c900e9) (w 0x13bc01e40198032 0x1a0444184e3111a 0x224400f82310032 0x1d5400c86810016)) (q (w 0x127c0a44041803e 0x158436786db0766 0x209c30d85c30b8a 0x7c271801900da) (w 0x17bc063868109de 0x6444686510082 0x1d5400c86810016 0x8cc3f24041803e)))) (q (q (q (w 0x10847bc406d847e 0x5c432884e30ac2 0x10430086fd111a 0x1d540058019003e) (w 0x2e00c8681003e 0x2c00f80091599 0x6600188928017 0x2e005801f8012)) (q (w 0x2202020c00311ed 0x1754447400b8016 0x154c443870f0b22 0x2244046817f005a) (w 0x36406980c700e2 0x24e400c40778016 0x2c06c83090012 0x1dc01680f18a52))) (q (q (w 0x38c048808c80ef 0x1c3c06c80d31122 0x3e2078c0f10016 0x5fc04882cf136a) (w 0x36c06c80c700e2 0x3852048c00b01a6 0x24404688e90336 0x1c400488e5034a)) (q (w 0x1dc06c80d3015a 0x236078800b0e1e 0x44a048c02d067a 0x36418480ad087a) (w 0x2c06980db016e 0xb40488077011a 0x21d40588f4281e3 0x1e3411e86511272))))) (q (q (q (q (w 0xc0268add0082 0x36418480ad0012 0x441bc80770d02 0x1cbc016808d0016) (w 0x1ca020c0f10122 0x94c0bf81c3136a 0x31c00488d10112 0x2c06980db01b2)) (q (w 0x2b2c07840418082 0x103a020c041011a 0x403c4ad88bd024a 0x442d48ba50726) (w 0x2b47bf85f7048e 0x10400480030016 0x152c19c40098ca2 0x11fc3538a5f0c9e))) (q (q (w 0xa646fb822d10d2 0xb41c984bf0716 0x1042fc800b0022 0xf12039c6110c6a) (w 0x152c2ee81930072 0x1a9c52f864f044a 0x32e4434881908fe 0x12fc008822d048a)) (q (w 0x2c0568f7f005a 0x18d402085f90eaa 0x3ba03bc1670c22 0x6a418481370a3a) (w 0x31a40b38077071a 0x22240398341068a 0xb403886350c22 0x1042fc88910022)))) (q (q (q (w 0x2b4446888f0016 0x3a039c01f0016 0x158470980330d42 0x138c308837101c6) (w 0x2d44cc40338016 0x135435086410db6 0x1c3c271801d09ae 0x24442b0800b01c6)) (q (w 0x223200ec0730066 0x7400580ad0012 0xc840094009803e 0x322c4f187130b52) (w 0x2c008802d0726 0xde415780050082 0x7c020800b0e5e 0x2232004c8870012))) (q (q (w 0x10400580ad08a6 0x260048013805a 0x4c44380c31105 0xcea004c0090016) (w 0x2242005c09909c2 0x3834455401399e2 0x382c02e80b90016 0x4c00ec05109c2)) (q (w 0x4e4418887110a 0xc84470801d11fd 0x23540428349070e 0x4e00988c511da) (w 0x136400fc0251121 0x33c021402d910a 0x4a019c06900be 0x23b2016c887005a))))))) (q (q (q (q (q (q (w 0x4c01688e1006a 0x7444840139106 0x152c64d842c805b 0xc346a6858b0716) (w 0x26ec28e81290aa2 0x4c378888b0692 0x2a4201ac8810012 0xd42020cc9b065a)) (q (w 0xe2c18e830d0a96 0x4a42a88d4d0b16 0x1bc41a489bb0a3a 0x2401a8e610026) (w 0x1bc402588891102 0xd644488810026 0x220a021c54b1ee1 0x3841b54035806a))) (q (q (w 0x94071889105a2 0x12e069870f00e2 0x14745e580410b15 0x35342a5888b0bfe) (w 0x240088bb50726 0x222401a80130096 0x223a009c8871106 0x32425640358286)) (q (w 0x9b43c380868083 0x35c1ad404b80f6 0x3c067805680a3 0x269a02fc0ab0172) (w 0x223420389a9006a 0x62c70685410ad6 0x17c1f189990016 0x2e04c848f0156)))) (q (q (q (w 0x3c650806101d9 0xd624780690172 0x148c2708d830015 0x2e0648885005a) (w 0xd941ad80d701bd 0x2e0058012805b 0x18c4b9832f1209 0x39a02fc14309c2)) (q (w 0x17c007806100ba 0x23f4247809909c2 0x7447f8713140e 0x32400588f911c2) (w 0x3d2a005c0090026 0x5b4264405f826e 0x15044468ba30b42 0xd401c89730316))) (q (q (w 0x17fc247809909c2 0x1cd4603862b0de2 0x7444887130a46 0x220200ec0091116) (w 0x221400e80358186 0x2e444800b0026 0x765da854501e9 0x3a2c22a81ef12dd)) (q (w 0x21a43ad80430b16 0x160c44683cf0c2e 0x9b40a1861b003a 0x30444787350742) (w 0x281c19483151a6e 0x222c06486f11272 0x10200ec0090e26 0x77201cc0630312))))) (q (q (q (q (w 0x35c067810b0046 0x8e3858057019a 0x129a020c18309f5 0x222c38980b719c2) (w 0x10404480230012 0x744d7825f0072 0x32424e88910712 0x50c016401d8012)) (q (w 0x8e064826d0096 0x16ec0508d3d03c9 0x194432a88770d52 0x168428e8023111e) (w 0xde444582af111a 0x392011c0090de2 0xe41ad80d7013a 0x1ec03380c90096))) (q (q (w 0x1441ca402d8c1a 0x98c097826b01f6 0x1834016888f0a3a 0x8e03d80c90046) (w 0x8c4d7802d04bd 0x24009800b003a 0x764448013006a 0x306c84f80590f35)) (q (w 0x6f47f081ab17b6 0x16cc2d5828f0342 0x4e422084a1074a 0x1c4c69b8a1914e2) (w 0x17fc24e88910712 0x2437883791116 0x314430d8a0e8047 0x19c24e84090746)))) (q (q (q (w 0xe7c0478ac8805b 0x5c42f484e70b42 0x77427f80ca8073 0x18f43a0840706b6) (w 0x1aac35686690c76 0x32d43ad858b08aa 0x182c1e785bd19b6 0x1e1c03d80670e16)) (q (w 0x151407984f88083 0x402c2518039176a 0x139c2d0805313b6 0x14742ff81711746) (w 0x76407540398de2 0xe4403c8725060e 0x336c02080bf19fa 0x1ec033860b079e))) (q (q (w 0xe4446870b0f0e 0x12744478787005a 0x1474011807b0bfe 0x283a016c0091116) (w 0x276a01cc3a30c3e 0x283c35b8621025a 0x147401c86f10942 0x124178805e8083)) (q (w 0x9d435c86bd04fa 0x1bc405b80bb1e8e 0x161c35f8f468087 0x147437880430f2e) (w 0x6bc0b7805a8087 0x3a2c036813b1fc2 0x1eb43dd8043069a 0xe43548401103a)))))) (q (q (q (q (q (w 0x17fc28e8041074a 0x1062a58dbe8073 0x151427c80f30945 0x147438c8bb5090e) (w 0x147401680410072 0x222c011806700f6 0x4c44480350012 0x2e443800b003a)) (q (w 0x61400d4013808a 0x41c009401b81a6 0x370a005c8890016 0x138c23d81430166) (w 0x4e00481590f0a 0x3f3200ec0091115 0x3444340238bf2 0x1584009402d8016))) (q (q (w 0x4e448800b111e 0x101c653830110d1 0x1541de87f5111a 0x15843c283490de2) (w 0x4c44784e30016 0x4e00588871122 0x138c26a80a50105 0x223c44080e30ac2)) (q (w 0x2c44888870026 0xb404d8b288027 0x18c444340138026 0x2c0098883111e) (w 0xb63c5807c8027 0xbe201ac0b910c1 0x5ec2c1803981ee 0x2ca4190852b070e)))) (q (q (q (w 0x74579854d0932 0x1fc06988810692 0x10600980450e26 0x31341e581bb166d) (w 0x139401580a90fda 0x134442804104be 0x10600480130016 0x37e41c380391ea5)) (q (w 0xc842ba852b0692 0xa444640398df6 0x322c00d800f0b06 0x1c400880af0066) (w 0x14ac28b80391102 0x221438990651652 0x104005804d008a 0x220a007c013003a))) (q (q (w 0x3e005800f0076 0x199c62681b10d4d 0xc404587ed0c9a 0xac030805d0152) (w 0x1cbc034847b09ca 0x134022888504be 0x10400780090bda 0x4a007c0130016)) (q (w 0xde4172401b808a 0x22343278c428053 0x186c11684811e86 0xe344348f530b06) (w 0x20f429585171fe2 0xe4c6458b290642 0x419400580290022 0x3c2ff801b0e26))))) (q (q (q (q (w 0x1372014c01d0026 0x8e00988810046 0x22344258a610145 0x145c7a985830802) (w 0x322c0848b290a56 0x8c00880af0726 0x6c38990650052 0x4c00e800f0bfe)) (q (w 0x8e01682e48037 0x2c01180751105 0x1d2007c01b001e 0x3c1578883013e) (w 0x134442801b0016 0x3e44780130016 0xb9421f8309012d 0x5cc1e788712032))) (q (q (w 0x15842fd803d111a 0x2c12a88871116 0x2244033800f06f2 0x4e44080090692) (w 0x2bcc49c8501070d 0x1cbc3c683210016 0x1d541bc800f0d02 0x2c12a80130692)) (q (w 0xc3c18f8a2c8037 0x209c7f886590cae 0x231c51082ed0bf6 0x2400786810016) (w 0x286a009c0130036 0x95426a83bf079e 0x222c443800f0016 0x221c07185610012)))) (q (q (q (w 0x220a009c0130016 0x4c448800b0462 0x11400e800f140e 0x3c503801c8017) (w 0x5c449400b8016 0x4007c00b110e 0x2c00c88910027 0x101c2b680a68033)) (q (w 0x1de40498e3d088e 0x14ac4fe401b92fa 0x2b8439e80210e2a 0x223c30e80e91b4a) (w 0x159c19081b50e66 0x17c4003872f1126 0x94444800b0012 0x3c00381a50032))) (q (q (w 0x1e005801d0be2 0x221a00cc00b1125 0x3844434401d802e 0x223c39983a101aa) (w 0x9444484e5009e 0xc84003888d0c1a 0x2400180011122 0x1e4418019001e)) (q (w 0x50c06e8369010d 0x64003826d0f02 0x3240174021911e 0x1c00780011122) (w 0x2c01081a50032 0x69400381331112 0x42aa003c00b0032 0x12740014021862a)))))))) (q (q (q (q (q (w 0x23ca003c019000e 0x224400b80010036 0x2c0d2401b8032 0xae482a80268047) (w 0x1314003800b02e2 0x1c0c2d08bcf00de 0xfc00d4025800e 0x2232013c8890046)) (q (w 0x16142a0802512ee 0xde444585ff024e 0x240038523001e 0x33540ca894a804b) (w 0x334c06282c90112 0x94434826f08fe 0x9c447878106d2 0x222400c80230036))) (q (q (w 0xfa00dc881000e 0x22240078045017a 0x20f4032400f8036 0x1f4441401b800e) (w 0x221c022877f0036 0x6444784e5001a 0x7a006c023001e 0x64444801d0002)) (q (w 0x6e3008006801f 0x7649a82151475 0x3e005800f0349 0x2047d38dff0255) (w 0x14d473280350e42 0x2427280690ef6 0xe8422a8014803f 0x220430e88df2136)))) (q (q (q (w 0x6c00f88911116 0x1c34085cd0c1e 0x1200ac0090016 0x6400f8015055e) (w 0x3434085cd0c1e 0x24003800f06f2 0xe1409d8288800b 0x438449a832103f2)) (q (w 0x222c440861d0a22 0x4c44882470036 0x1442007c009000e 0x11c445861d003a) (w 0x441c68037061e 0x6c0098891001e 0x2c002800d048e 0x160118009000e))) (q (q (w 0x116c06890d519f1 0x31240a089fd106a 0xbec101882b0e7a 0x1429180210afa) (w 0x187437a801b0bd6 0x22040058007001a 0x221c00088911116 0x22240d28019002e)) (q (w 0x220a003c0090016 0x1cf409b8309012a 0x1a400385231712 0x69400088910c3a) (w 0x222c006801b1112 0x1400c8017110e 0x220a000c00b0012 0x42bc81a500d6))))) (w 0x127400580050032 0x400180188003 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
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
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h14 h15 h28 h44 h58 h60 h64 h76 h79 h100 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3611,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1112 85),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u60 Z2665 60)⟩,⟨⟨Z336,(R (R Z3924 u12 12) u76 76),Z336,Z336⟩,(R Z1256 u17 17),Z2057,Z2859⟩,⟨⟨(R u14 Z687 14),Z4140,(R u14 Z687 14),(R u14 Z687 14)⟩,(R u85 Z1488 85),(R u101 Z2313 101),(R u57 Z3014 57)⟩,⟨Z968,Z1620,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3299⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3665,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1166 85),(R u101 Z1934 101),Z2766⟩,⟨⟨(R u1 Z414 1),Z4026,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1331,(R (R (R Z2138 u44 44) u58 58) u170 170),Z2901⟩,⟨(R u79 Z776 79),(R u14 Z1516 14),(R u14 Z2344 14),(R u121 Z3132 121)⟩,⟨Z995,Z1712,(R u57 Z2490 57),Z3325⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3769,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1196,(R u101 Z1985 101),Z2796⟩,⟨⟨(R u14 Z477 14),Z4054,(R u14 Z477 14),(R u14 Z477 14)⟩,(R (R Z1366 u28 28) u155 155),Z2181,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨Z899,Z1553,Z2382,Z3192⟩,⟨Z1032,Z1782,Z2588,Z3447⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3867,(R u100 Z174 100),(R u100 Z174 100)⟩,Z1220,(R Z2033 u36 36),(R Z2830 u53 53)⟩,⟨⟨(R u79 Z556 79),Z4115,(R u79 Z556 79),(R u79 Z556 79)⟩,(R (R Z1443 u76 76) u124 124),(R u100 Z2251 100),(R u121 Z2945 121)⟩,⟨(R Z930 u81 81),(R u79 Z1585 79),(R u79 Z2415 79),(R (R Z3233 u64 64) u191 191)⟩,⟨(R u21 Z1077 21),(R u100 Z1848 100),Z2641,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3633,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1131 21),Z1905,Z2677⟩,⟨⟨Z370,(R (R Z3931 u12 12) u76 76),Z370,Z370⟩,(R u121 Z1274 121),(R u57 Z2074 57),Z2875⟩,⟨⟨(R (R u14 Z693 14) u142 142),Z4147,(R (R u14 Z693 14) u142 142),(R (R u14 Z693 14) u142 142)⟩,Z1500,Z2325,(R u121 Z3038 121)⟩,⟨Z972,(R (R Z1630 u64 64) u160 160),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3306⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3689,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1171 85),(R u101 Z1939 101),Z2770⟩,⟨⟨(R u65 Z437 65),Z4033,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1338,Z2144,Z2909⟩,⟨(R u14 Z793 14),(R u14 Z1520 14),(R u14 Z2348 14),(R u121 Z3144 121)⟩,⟨(R (R Z1011 u28 28) u148 148),(R (R Z1735 u33 33) u36 36),Z2541,Z3351⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3810,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1201,(R u101 Z1995 101),(R Z2802 u117 117)⟩,⟨⟨Z505,Z4058,Z505,Z505⟩,Z1381,(R (R Z2192 u44 44) u171 171),(R u121 Z2933 121)⟩,⟨(R Z904 u17 17),Z1560,Z2388,Z3205⟩,⟨Z1039,(R u100 Z1796 100),Z2592,Z3491⟩⟩,⟨⟨⟨(R u100 Z183 100),(R (R Z3895 u12 12) u76 76),(R u100 Z183 100),(R u100 Z183 100)⟩,Z1224,(R u100 Z2044 100),Z2839⟩,⟨⟨(R (R Z644 u5 5) u15 15),Z4122,(R (R Z644 u5 5) u15 15),(R (R Z644 u5 5) u15 15)⟩,Z1447,Z2276,(R u121 Z2980 121)⟩,⟨Z941,(R u79 Z1589 79),Z2420,Z3252⟩,⟨(R u21 Z1082 21),(R u100 Z1853 100),Z2645,Z3545⟩⟩⟩,⟨⟨⟨⟨Z35,Z3642,Z35,Z35⟩,(R u21 Z1142 21),(R u37 Z1909 37),(R u100 Z2685 100)⟩,⟨⟨(R Z377 u136 136),(R (R Z3938 u12 12) u76 76),(R Z377 u136 136),(R Z377 u136 136)⟩,Z1305,(R u121 Z2096 121),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R u79 Z755 79),Z4163,(R u79 Z755 79),(R u79 Z755 79)⟩,(R u14 Z1506 14),(R u14 Z2333 14),Z3105⟩,⟨(R Z983 u81 81),Z1637,Z2480,(R Z3315 u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3752,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1188,Z1958,(R Z2777 u53 53)⟩,⟨⟨(R u65 Z447 65),Z4040,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1352,Z2163,(R u57 Z2921 57)⟩,⟨(R u79 Z812 79),Z1537,Z2361,Z3166⟩,⟨Z1016,(R u100 Z1753 100),Z2557,Z3385⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3820,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1206,(R u101 Z2000 101),Z2811⟩,⟨⟨Z528,Z4068,Z528,Z528⟩,Z1390,(R Z2196 u171 171),(R u121 Z2937 121)⟩,⟨Z921,(R Z1574 u15 15),(R Z2404 u15 15),Z3209⟩,⟨(R u21 Z1046 21),(R u100 Z1800 100),Z2606,Z3498⟩⟩,⟨⟨⟨Z285,Z3903,Z285,Z285⟩,Z1229,(R u100 Z2048 100),Z2849⟩,⟨⟨(R (R Z669 u69 69) u78 78),Z4126,(R (R Z669 u69 69) u78 78),(R (R Z669 u69 69) u78 78)⟩,(R u21 Z1458 21),(R u37 Z2287 37),(R u60 (R u57 Z3000 57) 60)⟩,⟨Z945,(R u79 Z1596 79),(R u79 Z2426 79),Z3260⟩,⟨(R u85 Z1103 85),(R u100 Z1866 100),(R u60 Z2649 60),Z3557⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3649,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 Z1156 85),(R u37 Z1913 37),(R Z2695 u124 124)⟩,⟨⟨Z404,Z4019,Z404,Z404⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u121 Z2109 121),Z2890⟩,⟨(R u79 Z771 79),(R u14 Z1512 14),Z2340,(R u57 Z3117 57)⟩,⟨Z989,Z1655,Z2485,Z3319⟩⟩,⟨⟨⟨Z88,Z3756,Z88,Z88⟩,Z1192,(R u37 Z1969 37),Z2792⟩,⟨⟨(R u14 Z465 14),Z4046,(R u14 Z465 14),(R u14 Z465 14)⟩,(R (R Z1362 u28 28) u155 155),Z2167,(R u57 Z2925 57)⟩,⟨Z894,(R Z1547 u78 78),Z2372,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z1020,Z1757,(R (R Z2565 u58 58) u178 178),Z3428⟩⟩,⟨⟨⟨Z147,Z3825,Z147,Z147⟩,Z1216,Z2020,Z2815⟩,⟨⟨(R u79 Z550 79),Z4072,(R u79 Z550 79),(R u79 Z550 79)⟩,Z1421,Z2220,(R u121 Z2941 121)⟩,⟨Z925,Z1580,Z2411,Z3226⟩,⟨(R u85 Z1062 85),Z1811,(R Z2616 u179 179),Z3505⟩⟩,⟨⟨⟨(R (R Z326 u5 5) u15 15),Z3911,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u57 Z1242 57),Z2052,(R Z2853 u117 117)⟩,⟨⟨(R u14 Z677 14),Z4133,(R u14 Z677 14),(R u14 Z677 14)⟩,(R Z1470 u157 157),(R Z2299 u173 173),(R u57 Z3010 57)⟩,⟨(R Z957 u17 17),Z1606,Z2435,Z3292⟩,⟨(R u85 Z1107 85),(R u100 Z1870 100),(R u60 Z2656 60),Z3606⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3612,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1128,(R u101 Z1889 101),(R Z2670 u36 36)⟩,⟨⟨(R u79 Z343 79),(R (R Z3925 u12 12) u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,(R u121 Z1265 121),Z2064,Z2862⟩,⟨⟨(R u14 Z688 14),Z4141,(R u14 Z688 14),(R u14 Z688 14)⟩,(R u85 Z1490 85),(R u101 Z2316 101),(R u57 Z3015 57)⟩,⟨Z969,(R (R Z1627 u28 28) u160 160),(R (R Z2457 u44 44) u176 176),Z3300⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3666,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1167 85),(R u101 Z1936 101),Z2767⟩,⟨⟨(R u1 Z420 1),Z4027,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1335,(R (R (R Z2140 u44 44) u58 58) u170 170),Z2906⟩,⟨Z777,(R u14 Z1517 14),(R u14 Z2345 14),(R u121 Z3137 121)⟩,⟨Z996,Z1729,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3326⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3773,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1197,(R u101 Z1986 101),Z2797⟩,⟨⟨(R u14 Z478 14),Z4055,(R u14 Z478 14),(R u14 Z478 14)⟩,Z1372,Z2185,(R u121 Z2930 121)⟩,⟨Z900,Z1554,Z2383,Z3198⟩,⟨Z1036,Z1785,Z2589,Z3470⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3868,(R u100 Z177 100),(R u100 Z177 100)⟩,Z1221,(R Z2034 u36 36),(R Z2832 u53 53)⟩,⟨⟨(R u79 Z557 79),Z4116,(R u79 Z557 79),(R u79 Z557 79)⟩,(R (R Z1444 u76 76) u124 124),(R u100 Z2254 100),(R u121 Z2977 121)⟩,⟨(R Z932 u81 81),Z1586,Z2416,(R (R Z3234 u64 64) u191 191)⟩,⟨(R u21 Z1078 21),(R u100 Z1849 100),Z2642,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3635,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1133 21),(R u37 Z1906 37),(R u100 Z2679 100)⟩,⟨⟨(R Z374 u136 136),(R (R Z3932 u12 12) u76 76),(R Z374 u136 136),(R Z374 u136 136)⟩,(R u121 Z1277 121),(R u57 Z2076 57),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R (R u14 Z695 14) u142 142),Z4150,(R (R u14 Z695 14) u142 142),(R (R u14 Z695 14) u142 142)⟩,Z1501,Z2329,(R u121 Z3039 121)⟩,⟨Z980,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3310⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3691,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1180,(R u101 Z1940 101),Z2771⟩,⟨⟨(R u65 Z440 65),Z4034,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1339,Z2147,Z2910⟩,⟨Z797,Z1527,(R u14 Z2349 14),(R u121 Z3150 121)⟩,⟨(R (R Z1013 u28 28) u148 148),(R u100 Z1749 100),Z2547,Z3352⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3813,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1202,(R u101 Z1996 101),(R Z2803 u117 117)⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4061,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,Z1384,(R (R Z2193 u44 44) u171 171),(R u121 Z2934 121)⟩,⟨(R Z906 u17 17),Z1562,Z2390,Z3206⟩,⟨Z1040,(R u100 Z1797 100),Z2593,Z3493⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3900,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1225,Z2045,Z2840⟩,⟨⟨(R u79 Z656 79),Z4123,(R u79 Z656 79),(R u79 Z656 79)⟩,(R u21 Z1449 21),(R u37 Z2278 37),(R u121 Z2981 121)⟩,⟨Z942,(R u79 Z1591 79),(R u79 Z2421 79),Z3257⟩,⟨(R u21 Z1083 21),(R u100 Z1857 100),Z2646,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3644,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1143 21),(R u37 Z1910 37),Z2686⟩,⟨⟨Z400,(R (R Z3939 u12 12) u76 76),Z400,Z400⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u121 Z2100 121),Z2886⟩,⟨⟨(R u79 Z756 79),Z4164,(R u79 Z756 79),(R u79 Z756 79)⟩,Z1507,Z2335,(R u57 Z3106 57)⟩,⟨(R Z985 u81 81),Z1650,Z2482,(R Z3316 u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3753,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1189,(R u37 Z1959 37),(R Z2778 u53 53)⟩,⟨⟨(R u65 Z450 65),Z4041,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1353,Z2164,(R u57 Z2922 57)⟩,⟨(R u79 Z813 79),Z1539,Z2366,Z3178⟩,⟨Z1017,(R u100 Z1754 100),Z2560,Z3424⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3821,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1213,Z2009,Z2812⟩,⟨⟨Z532,Z4069,Z532,Z532⟩,Z1391,Z2217,(R u121 Z2938 121)⟩,⟨Z922,Z1575,(R Z2406 u15 15),Z3210⟩,⟨(R u21 Z1050 21),(R u100 Z1801 100),Z2610,Z3500⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u78 78),Z3907,(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,Z1230,(R u100 Z2049 100),Z2850⟩,⟨⟨(R u14 Z672 14),Z4129,(R u14 Z672 14),(R u14 Z672 14)⟩,(R u21 Z1461 21),(R u37 Z2290 37),(R u60 (R u57 Z3001 57) 60)⟩,⟨Z946,Z1597,(R u79 Z2427 79),Z3261⟩,⟨(R u85 Z1104 85),(R u100 Z1867 100),Z2651,Z3559⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3651,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u85 Z1157 85),(R Z1931 u166 166),Z2753⟩,⟨⟨Z405,Z4023,Z405,Z405⟩,Z1322,(R Z2112 u97 97),Z2893⟩,⟨(R u79 Z773 79),Z1513,Z2341,(R u57 Z3118 57)⟩,⟨Z990,Z1656,Z2486,Z3321⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3757,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1193,(R u37 Z1970 37),Z2793⟩,⟨⟨(R u14 Z466 14),Z4048,(R u14 Z466 14),(R u14 Z466 14)⟩,(R (R Z1363 u28 28) u155 155),Z2168,(R u57 Z2926 57)⟩,⟨Z896,(R Z1549 u78 78),(R Z2377 u78 78),(R (R Z3183 u58 58) u190 190)⟩,⟨Z1023,Z1758,(R (R Z2566 u58 58) u178 178),Z3430⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3854,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,Z1217,Z2025,Z2823⟩,⟨⟨(R u79 Z551 79),Z4075,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1422,Z2221,(R u121 Z2942 121)⟩,⟨Z926,(R u79 Z1582 79),(R u79 Z2412 79),Z3227⟩,⟨(R u85 Z1066 85),(R Z1817 u97 97),(R Z2618 u179 179),Z3506⟩⟩,⟨⟨⟨(R u79 Z331 79),Z3917,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u57 Z1245 57),(R u100 Z2054 100),(R Z2855 u117 117)⟩,⟨⟨(R u14 Z681 14),Z4134,(R u14 Z681 14),(R u14 Z681 14)⟩,(R u85 Z1475 85),(R u101 Z2304 101),(R u57 Z3011 57)⟩,⟨(R Z959 u17 17),Z1608,Z2437,Z3293⟩,⟨(R u85 Z1109 85),(R u37 Z1873 37),(R u60 Z2658 60),Z3608⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3613,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1129,(R u101 Z1895 101),Z2674⟩,⟨⟨(R u79 Z344 79),(R (R Z3929 u12 12) u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,(R u121 Z1268 121),(R u57 Z2067 57),Z2863⟩,⟨⟨(R u14 Z690 14),Z4144,(R u14 Z690 14),(R u14 Z690 14)⟩,(R u85 Z1493 85),(R u101 Z2317 101),(R u121 Z3036 121)⟩,⟨Z970,(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3304⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3668,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1168 85),(R u101 Z1937 101),Z2768⟩,⟨⟨(R Z429 u137 137),Z4030,(R Z429 u137 137),(R Z429 u137 137)⟩,Z1336,(R (R (R Z2141 u44 44) u58 58) u170 170),Z2907⟩,⟨(R u14 Z791 14),Z1518,Z2346,(R u121 Z3138 121)⟩,⟨Z1005,Z1732,(R u121 Z2516 121),Z3327⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3774,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1199,(R u101 Z1987 101),Z2799⟩,⟨⟨Z479,Z4056,Z479,Z479⟩,Z1373,Z2188,(R u121 Z2931 121)⟩,⟨Z901,Z1557,Z2385,Z3200⟩,⟨Z1037,(R (R Z1787 u33 33) u36 36),Z2590,Z3488⟩⟩,⟨⟨⟨Z179,Z3871,Z179,Z179⟩,Z1222,(R u100 Z2042 100),Z2837⟩,⟨⟨Z558,Z4117,Z558,Z558⟩,(R (R Z1445 u76 76) u124 124),(R u100 Z2260 100),(R u121 Z2978 121)⟩,⟨(R Z934 u81 81),(R u79 Z1587 79),(R u79 Z2417 79),(R (R Z3235 u64 64) u191 191)⟩,⟨(R u21 Z1080 21),(R u100 Z1850 100),Z2643,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3639,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1140 21),(R u37 Z1907 37),Z2680⟩,⟨⟨(R Z375 u136 136),(R (R Z3933 u12 12) u76 76),(R Z375 u136 136),(R Z375 u136 136)⟩,(R u121 Z1280 121),(R u57 Z2080 57),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R u79 Z751 79),Z4152,(R u79 Z751 79),(R u79 Z751 79)⟩,(R u14 Z1503 14),Z2330,(R u121 Z3040 121)⟩,⟨Z981,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2465,(R Z3312 u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3694,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1182,(R u101 Z1941 101),Z2773⟩,⟨⟨(R u65 Z441 65),Z4035,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1340,Z2156,Z2911⟩,⟨(R (R Z802 u12 12) u15 15),Z1530,Z2356,(R Z3155 u117 117)⟩,⟨(R (R Z1014 u28 28) u148 148),(R u100 Z1750 100),Z2551,Z3359⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3816,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1203,(R u101 Z1997 101),(R Z2804 u117 117)⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4063,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,Z1388,(R (R Z2194 u44 44) u171 171),(R u121 Z2935 121)⟩,⟨(R Z908 u17 17),Z1566,Z2394,Z3207⟩,⟨Z1041,(R u100 Z1798 100),Z2594,Z3495⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3901,(R Z188 u76 76),(R Z188 u76 76)⟩,Z1226,Z2046,Z2841⟩,⟨⟨(R u79 Z657 79),Z4124,(R u79 Z657 79),(R u79 Z657 79)⟩,(R u21 Z1452 21),(R u37 Z2281 37),(R u121 Z2982 121)⟩,⟨Z943,Z1592,(R u79 Z2424 79),Z3258⟩,⟨(R u21 Z1085 21),(R u100 Z1859 100),Z2647,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3645,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1144 21),(R u37 Z1911 37),(R u100 Z2689 100)⟩,⟨⟨Z401,Z4017,Z401,Z401⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u121 Z2102 121),Z2887⟩,⟨⟨(R u79 Z757 79),Z4167,(R u79 Z757 79),(R u79 Z757 79)⟩,(R u14 Z1510 14),(R u14 Z2336 14),(R u57 Z3111 57)⟩,⟨(R Z986 u81 81),Z1653,Z2483,Z3317⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3754,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1190,(R u37 Z1960 37),Z2790⟩,⟨⟨Z455,Z4042,Z455,Z455⟩,Z1355,Z2165,(R u57 Z2923 57)⟩,⟨Z823,Z1541,Z2367,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z1018,Z1755,(R (R Z2562 u58 58) u178 178),Z3425⟩⟩,⟨⟨⟨Z139,Z3823,Z139,Z139⟩,Z1214,Z2011,Z2813⟩,⟨⟨(R (R Z533 u12 12) u15 15),Z4070,(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,Z1392,Z2218,(R u121 Z2939 121)⟩,⟨Z923,(R Z1577 u15 15),(R Z2408 u15 15),Z3211⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z1808,Z2613,Z3501⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u78 78),Z3908,(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,Z1235,(R u100 Z2050 100),Z2851⟩,⟨⟨(R u14 Z674 14),Z4131,(R u14 Z674 14),(R u14 Z674 14)⟩,(R u21 Z1462 21),(R u37 Z2291 37),(R u60 (R u57 Z3002 57) 60)⟩,⟨Z954,(R u79 Z1598 79),(R u79 Z2428 79),Z3262⟩,⟨(R u85 Z1105 85),(R u100 Z1868 100),(R u60 Z2652 60),Z3560⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3661,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1158 85),(R u101 Z1932 101),Z2764⟩,⟨⟨Z406,Z4024,Z406,Z406⟩,Z1325,Z2117,Z2896⟩,⟨(R u79 Z774 79),(R u14 Z1514 14),(R u14 Z2342 14),(R u57 Z3124 57)⟩,⟨Z992,Z1657,Z2487,Z3322⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3765,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1194,(R u37 Z1972 37),Z2794⟩,⟨⟨Z469,Z4049,Z469,Z469⟩,(R (R Z1364 u28 28) u155 155),Z2169,(R u57 Z2927 57)⟩,⟨Z897,(R Z1550 u78 78),(R Z2379 u78 78),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z1026,(R Z1763 u97 97),(R (R Z2567 u58 58) u178 178),Z3445⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3865,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,Z1218,Z2026,Z2824⟩,⟨⟨Z554,Z4077,Z554,Z554⟩,Z1425,Z2222,(R u121 Z2943 121)⟩,⟨Z927,Z1583,Z2413,Z3231⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u100 Z1845 100),(R Z2619 u179 179),Z3517⟩⟩,⟨⟨⟨(R u79 Z334 79),(R (R Z3922 u12 12) u76 76),(R u79 Z334 79),(R u79 Z334 79)⟩,(R u57 Z1248 57),(R u100 Z2055 100),(R Z2856 u117 117)⟩,⟨⟨(R u14 Z683 14),Z4137,(R u14 Z683 14),(R u14 Z683 14)⟩,(R u85 Z1481 85),(R u101 Z2310 101),(R u57 Z3012 57)⟩,⟨(R Z962 u17 17),Z1609,Z2439,Z3294⟩,⟨(R u85 Z1110 85),(R u37 Z1875 37),Z2660,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3632,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u21 Z1130 21),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u100 Z2676 100)⟩,⟨⟨(R Z349 u69 69),(R (R Z3930 u12 12) u76 76),(R Z349 u69 69),(R Z349 u69 69)⟩,(R u121 Z1271 121),(R u57 Z2070 57),Z2869⟩,⟨⟨(R (R u14 Z692 14) u142 142),Z4146,(R (R u14 Z692 14) u142 142),(R (R u14 Z692 14) u142 142)⟩,Z1496,(R u101 Z2320 101),(R u121 Z3037 121)⟩,⟨Z971,(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R Z2459 u64 64) u176 176),Z3305⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3670,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1170 85),(R u101 Z1938 101),Z2769⟩,⟨⟨(R u65 Z434 65),Z4032,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1337,(R (R (R Z2143 u44 44) u58 58) u170 170),Z2908⟩,⟨(R u14 Z792 14),(R u14 Z1519 14),(R u14 Z2347 14),(R u121 Z3143 121)⟩,⟨(R (R Z1010 u28 28) u148 148),(R (R Z1734 u33 33) u36 36),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3328⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3794,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1200,(R u101 Z1988 101),(R Z2801 u117 117)⟩,⟨⟨Z495,Z4057,Z495,Z495⟩,Z1375,(R (R Z2191 u44 44) u171 171),(R u121 Z2932 121)⟩,⟨Z903,Z1558,Z2387,Z3204⟩,⟨Z1038,(R (R Z1788 u33 33) u36 36),Z2591,Z3489⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3872,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1223,(R u100 Z2043 100),Z2838⟩,⟨⟨Z618,Z4120,Z618,Z618⟩,(R (R Z1446 u76 76) u124 124),(R (R Z2272 u76 76) u124 124),(R u121 Z2979 121)⟩,⟨Z936,Z1588,(R u79 Z2418 79),(R (R Z3236 u64 64) u191 191)⟩,⟨(R u21 Z1081 21),(R u100 Z1851 100),Z2644,Z3525⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3641,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u21 Z1141 21),(R u37 Z1908 37),(R u100 Z2683 100)⟩,⟨⟨(R Z376 u136 136),(R (R Z3936 u12 12) u76 76),(R Z376 u136 136),(R Z376 u136 136)⟩,Z1288,(R u121 Z2093 121),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R u79 Z754 79),Z4153,(R u79 Z754 79),(R u79 Z754 79)⟩,Z1504,Z2332,(R u121 Z3041 121)⟩,⟨Z982,Z1635,Z2478,(R Z3313 u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3696,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1187,Z1957,(R Z2776 u53 53)⟩,⟨⟨(R u65 Z443 65),Z4039,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1341,Z2161,(R u57 Z2919 57)⟩,⟨(R u79 Z811 79),Z1533,Z2358,Z3158⟩,⟨(R (R Z1015 u28 28) u148 148),(R u100 Z1752 100),Z2553,Z3384⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3817,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1205,(R u101 Z1998 101),Z2806⟩,⟨⟨Z512,Z4064,Z512,Z512⟩,Z1389,(R (R Z2195 u44 44) u171 171),(R u121 Z2936 121)⟩,⟨Z920,Z1571,Z2399,Z3208⟩,⟨(R u21 Z1044 21),(R u100 Z1799 100),Z2600,Z3496⟩⟩,⟨⟨⟨(R u14 Z261 14),Z3902,(R u14 Z261 14),(R u14 Z261 14)⟩,Z1228,Z2047,Z2842⟩,⟨⟨(R u79 Z660 79),Z4125,(R u79 Z660 79),(R u79 Z660 79)⟩,(R u21 Z1456 21),(R u37 Z2284 37),Z2999⟩,⟨Z944,(R u79 Z1595 79),Z2425,Z3259⟩,⟨(R Z1102 u150 150),(R u100 Z1865 100),Z2648,Z3551⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3647,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1154 u151 151),(R u37 Z1912 37),(R u100 Z2692 100)⟩,⟨⟨Z403,Z4018,Z403,Z403⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u121 Z2106 121),Z2889⟩,⟨(R u79 Z762 79),Z1511,(R u14 Z2339 14),(R u57 Z3112 57)⟩,⟨(R Z988 u81 81),Z1654,Z2484,Z3318⟩⟩,⟨⟨⟨Z87,Z3755,Z87,Z87⟩,Z1191,(R u37 Z1961 37),Z2791⟩,⟨⟨Z459,Z4043,Z459,Z459⟩,Z1358,Z2166,(R u57 Z2924 57)⟩,⟨Z883,Z1544,Z2369,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z1019,Z1756,(R (R Z2563 u58 58) u178 178),Z3427⟩⟩,⟨⟨⟨Z141,Z3824,Z141,Z141⟩,Z1215,Z2019,Z2814⟩,⟨⟨(R (R Z534 u12 12) u15 15),Z4071,(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,Z1393,Z2219,(R u121 Z2940 121)⟩,⟨Z924,(R Z1579 u15 15),Z2409,Z3225⟩,⟨(R u85 Z1060 85),Z1810,(R Z2615 u179 179),Z3503⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u78 78),Z3910,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R u57 Z1239 57),Z2051,Z2852⟩,⟨⟨(R u14 Z675 14),Z4132,(R u14 Z675 14),(R u14 Z675 14)⟩,(R u21 Z1467 21),(R u37 Z2296 37),(R u60 (R u57 Z3003 57) 60)⟩,⟨Z956,(R u79 Z1599 79),Z2429,Z3263⟩,⟨(R u85 Z1106 85),(R u100 Z1869 100),Z2654,Z3561⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3663,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1159 85),(R u101 Z1933 101),Z2765⟩,⟨⟨(R u1 Z408 1),Z4025,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1328,Z2135,Z2898⟩,⟨(R u79 Z775 79),Z1515,Z2343,(R Z3129 u53 53)⟩,⟨Z993,Z1658,Z2488,Z3323⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3767,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1195,(R u37 Z1973 37),Z2795⟩,⟨⟨(R u14 Z476 14),Z4050,(R u14 Z476 14),(R u14 Z476 14)⟩,(R (R Z1365 u28 28) u155 155),Z2170,(R u57 Z2928 57)⟩,⟨Z898,(R Z1552 u78 78),(R Z2380 u78 78),Z3187⟩,⟨Z1029,Z1765,Z2586,Z3446⟩⟩,⟨⟨⟨Z173,Z3866,Z173,Z173⟩,Z1219,Z2031,(R Z2829 u53 53)⟩,⟨⟨(R u79 Z555 79),Z4078,(R u79 Z555 79),(R u79 Z555 79)⟩,Z1431,Z2250,(R u121 Z2944 121)⟩,⟨Z929,Z1584,Z2414,(R (R Z3232 u64 64) u191 191)⟩,⟨Z1076,(R u100 Z1846 100),Z2639,Z3519⟩⟩,⟨⟨⟨(R u79 Z335 79),(R (R Z3923 u12 12) u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,(R u57 Z1251 57),(R u100 Z2056 100),(R Z2858 u117 117)⟩,⟨⟨(R u14 Z684 14),Z4139,(R u14 Z684 14),(R u14 Z684 14)⟩,(R u85 Z1482 85),(R u101 Z2311 101),(R u57 Z3013 57)⟩,⟨Z967,Z1614,Z2444,Z3298⟩,⟨(R u85 Z1111 85),(R u37 Z1879 37),(R u60 Z2662 60),Z3610⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s2754684 : Store4 := (node (node (node (node (node (lf 155655) (lf 134152566751380) (lf 139103322218709) (lf 68726792364093)) (node (lf 1466515) (lf 11953868503918762827780) (lf 9445746396616225063072) (lf 3309887)) (node (lf 123708011454623) (lf 6241787981) (lf 1080992018976014504) (lf 125354929586206)) (node (lf 1532079) (lf 522468140014780484) (lf 958547) (lf 1532079))) (node (node (lf 13221666949) (lf 68723839311925) (lf 53332690001999) (lf 572024230268092478)) (node (lf 954848892909928580) (lf 1630279) (lf 9003074085041039229124) (lf 3277149)) (node (lf 99517145063557) (lf 7449747535) (lf 139104127590605) (lf 125356405981236)) (node (lf 3288719399) (lf 64877494984786) (lf 2056419) (lf 3288719399))) (node (node (lf 110510650499207) (lf 140200686117051) (lf 140202833862875) (lf 141304224686273)) (node (lf 120409073901723) (lf 127008023109831) (lf 9076843046387410583718) (lf 1277980)) (node (lf 1324114368627269638) (lf 53331750363153) (lf 132507192058063) (lf 125357748158536)) (node (lf 62125695639569) (lf 4501428942933745877018) (lf 7852433461) (lf 62125695639569))) (node (node (lf 96217938927759) (lf 106115691323553) (lf 1843297) (lf 3326241)) (node (lf 14966841503) (lf 128107668906181) (lf 7047258153) (lf 105563585773596)) (node (lf 2751766537) (lf 8855446076609906966728) (lf 508967238281003088) (lf 139652339056726)) (node (lf 3959857203) (lf 53332555702301) (lf 2089207) (lf 3959857203)))) (node (node (node (lf 1204359) (lf 1564839) (lf 139103322218653) (lf 563017030879117372)) (node (lf 46731190509573) (lf 125907840344261) (lf 15436906723) (lf 3293509)) (node (lf 123708011454609) (lf 5167947789) (lf 62129722662957) (lf 139648580960286)) (node (lf 4094042157) (lf 119311307530389) (lf 1007699) (lf 4094042157))) (node (node (lf 4764803079) (lf 68723570810909) (lf 53332689936415) (lf 9445881521099734106302)) (node (lf 1302675) (lf 47833655336967) (lf 9003074083391570215076) (lf 3309923)) (node (lf 125906229502117) (lf 14027448519) (lf 1135039063399170220) (lf 139650057355316)) (node (lf 7449468967) (lf 14564384967) (lf 1859763) (lf 7449468967))) (node (node (lf 110512261177481) (lf 106115691307167) (lf 140202833862863) (lf 1157564759124345024)) (node (lf 1286173) (lf 1035945575865442438) (lf 62129454243941) (lf 1572928)) (node (lf 11342766215) (lf 101553901350691461298487312) (lf 132507191861423) (lf 139651399532616)) (node (lf 97318524493969) (lf 14967070931) (lf 16443547861) (lf 97318524493969))) (node (node (lf 6493974569610265067656) (lf 140750441922736) (lf 53332622835744) (lf 3326247)) (node (lf 35736342749201) (lf 7969930299079227113608) (lf 132506789404901) (lf 123155772080156)) (node (lf 92919941079177) (lf 5839167571) (lf 132507192107185) (lf 138553498501216)) (node (lf 12550840499) (lf 68725718556701) (lf 2056315) (lf 12550840499)))) (node (node (node (lf 4630683653) (lf 434217) (lf 139103053652125) (lf 1153060609606975708)) (node (lf 99516339626131) (lf 125907571875973) (lf 59930162274341) (lf 3195211)) (node (lf 55528894308389) (lf 14027432077) (lf 68726792429613) (lf 123156577386536)) (node (lf 4094009357) (lf 8117540287063797563540) (lf 2056437) (lf 4094009357))) (node (node (lf 1122439) (lf 69823350956091) (lf 69825364451359) (lf 9408965512754617893054)) (node (lf 1761415) (lf 12027736546106405347334) (lf 4353927054535982596166) (lf 3342703)) (node (lf 1026919682631073957) (lf 16040714439) (lf 62129856897103) (lf 123158187999296)) (node (lf 16040468655) (lf 119311441764553) (lf 1024117) (lf 16040468655))) (node (node (lf 900812294115631236) (lf 17114325179) (lf 140202699612319) (lf 3252619)) (node (lf 121506840682645) (lf 468418346611163204) (lf 7584161895) (lf 1835104)) (node (lf 15503581351) (lf 132506252353743) (lf 1144046262788341966) (lf 131955623329876)) (node (lf 106114751766697) (lf 68725987057755) (lf 1040503) (lf 106114751766697))) (node (node (lf 7674638256168252850312) (lf 140750441808032) (lf 123710025113761) (lf 3326251)) (node (lf 53330676293661) (lf 8560262142083443753096) (lf 132506789404841) (lf 138548935098396)) (node (lf 1044931881915957412) (lf 14698586323) (lf 141303419314353) (lf 138553766936676)) (node (lf 1482805) (lf 105181121517887267174711324) (lf 8523833435) (lf 1482805)))) (node (node (node (lf 13221568645) (lf 1126004372998078618) (lf 1826911) (lf 2089087)) (node (lf 117108525670533) (lf 1026937276964864197) (lf 4280131071041755185188) (lf 3342667)) (node (lf 10773348927599370608644) (lf 15906480269) (lf 132507057823917) (lf 139649252048936)) (node (lf 11611185293) (lf 9003002018649834291348) (lf 2056439) (lf 11611185293))) (node (node (lf 1122313) (lf 69823216607263) (lf 69825364353055) (lf 141304358904033)) (node (lf 102815008792731) (lf 113812943986823) (lf 131407277777063) (lf 1179664)) (node (lf 25841275035655) (lf 62128917192783) (lf 69826438291535) (lf 138551351017536)) (node (lf 8781505959783715618958) (lf 119311374647496) (lf 8389566565) (lf 8781505959783715618958))) (node (node (lf 918828892453732493) (lf 17114325151) (lf 8265145767599913156766) (lf 3227925)) (node (lf 990879889489035404) (lf 114912455614661) (lf 7047274537) (lf 2064508)) (node (lf 26940786663461) (lf 132506252353741) (lf 1974385) (lf 125358687682646)) (node (lf 132504104607917) (lf 53332555767885) (lf 8523800663) (lf 132504104607917))) (node (node (lf 1220755) (lf 55531042054213) (lf 8302034753247350751392) (lf 3178813)) (node (lf 106113677910173) (lf 1794253) (lf 128108474212521) (lf 105563719991326)) (node (lf 385069) (lf 1744981) (lf 9445818464107209818288) (lf 139653412798566)) (node (lf 33538661720085) (lf 139103053766869) (lf 16980598971) (lf 33538661720085))))) (node (node (node (node (lf 141838207991812) (lf 1098977826827436180) (lf 123709890928797) (lf 563017031416119388)) (node (lf 1220629) (lf 11953940561512800755716) (lf 6913040483) (lf 3350935)) (node (lf 106113677893777) (lf 7315529805) (lf 1941613) (lf 126454441230366)) (node (lf 12483674284) (lf 522468140014780436) (lf 1007735) (lf 12483674284))) (node (node (lf 13221798021) (lf 68723839311917) (lf 69825498701911) (lf 572022031244836926)) (node (lf 954862087519248530) (lf 47834058006599) (lf 9003074085041039229092) (lf 3211615)) (node (lf 125906229469349) (lf 6375989319) (lf 139104127590573) (lf 126455917625396)) (node (lf 4228259887) (lf 64877025181766) (lf 2056403) (lf 4228259887))) (node (node (lf 110512261111943) (lf 12953575599) (lf 123710025195679) (lf 141304224555201)) (node (lf 837756402579759250) (lf 127008023044231) (lf 9076870068535266164902) (lf 1294366)) (node (lf 11745435815) (lf 62127843385361) (lf 132507192058031) (lf 126457259802696)) (node (lf 62126769446929) (lf 14967087323) (lf 16980549861) (lf 62126769446929))) (node (node (lf 113810124972175) (lf 141300197744817) (lf 53332690051153) (lf 3309861)) (node (lf 8191210140627843104910) (lf 119310502109321) (lf 7584161865) (lf 109961632350236)) (node (lf 3288670217) (lf 8855378520966094717072) (lf 508967238281003056) (lf 125359358771296)) (node (lf 3557187603) (lf 68725987057693) (lf 16577781975) (lf 3557187603)))) (node (node (node (lf 9798992004) (lf 2023615) (lf 139103053717709) (lf 563013732344234044)) (node (lf 46732801187861) (lf 112713432342661) (lf 1876069) (lf 3211591)) (node (lf 864779649745649808) (lf 7315628109) (lf 68727060930637) (lf 105564391079976)) (node (lf 7315267629) (lf 121510599237781) (lf 811091) (lf 7315267629))) (node (node (lf 2617368583) (lf 68723570745373) (lf 69825498701855) (lf 9445881521099733975230)) (node (lf 1761427) (lf 56630687948871) (lf 9003074085041038983332) (lf 3309933)) (node (lf 125905692565637) (lf 14966989007) (lf 1135037413527748780) (lf 109964048269376)) (node (lf 7449600047) (lf 14967038151) (lf 1728691) (lf 7449600047))) (node (node (lf 756683911430455428) (lf 140200686117039) (lf 123710025097375) (lf 1157564759124213952)) (node (lf 33537319477275) (lf 1646665) (lf 7047274597) (lf 1638472)) (node (lf 15503532199) (lf 123709085573321) (lf 140203773452495) (lf 123159530176596)) (node (lf 132503030849705) (lf 9224371956933029675162) (lf 16443547829) (lf 132503030849705))) (node (node (lf 7674566190327676371080) (lf 140750441922720) (lf 53332488618016) (lf 3162411)) (node (lf 53328528793617) (lf 8560226109437932765320) (lf 128108608659657) (lf 125354795368476)) (node (lf 128104447402149) (lf 6107603027) (lf 141303419363561) (lf 139653010145376)) (node (lf 12148170899) (lf 68725718491165) (lf 8523849851) (lf 12148170899)))) (node (node (node (lf 9463472261) (lf 532521) (lf 8265136760400524181660) (lf 1153060609606910172)) (node (lf 117108525670547) (lf 125908377247941) (lf 4280131071041755430980) (lf 3244363)) (node (lf 55528894341157) (lf 14832738501) (lf 13429734148748914294828) (lf 125355600674856)) (node (lf 7315365933) (lf 9003002018649834406036) (lf 2007267) (lf 7315365933))) (node (node (lf 13355786375) (lf 69823350956079) (lf 69825364418639) (lf 141304359002353)) (node (lf 117658348568710) (lf 12027736550504854511622) (lf 4353927054535982596134) (lf 3252619)) (node (lf 1026915284316102788) (lf 16040845519) (lf 62129856897071) (lf 125357211287616)) (node (lf 12819226791) (lf 123709622509769) (lf 958565) (lf 12819226791))) (node (node (lf 86321394720901) (lf 140200551866527) (lf 140202699579599) (lf 3326211)) (node (lf 121506572181645) (lf 468414498119122952) (lf 62129454243913) (lf 1867876)) (node (lf 15503515783) (lf 123709085556937) (lf 1080995317645164718) (lf 138552693194836)) (node (lf 97318390276241) (lf 68725718605909) (lf 974951) (lf 97318390276241))) (node (node (lf 7674638256168252833928) (lf 1613893) (lf 141302345474209) (lf 3178801)) (node (lf 53330676293649) (lf 745549) (lf 128108608430249) (lf 139648446742556)) (node (lf 1044928033423917192) (lf 14295916691) (lf 9445818464107210014928) (lf 139653278580836)) (node (lf 4094074931) (lf 123709890978005) (lf 8523833403) (lf 4094074931)))) (node (node (node (lf 10000375941) (lf 68723839311931) (lf 53332690034775) (lf 572024230805094494)) (node (lf 117110136348821) (lf 954875284611965060) (lf 130307497681061) (lf 3178833)) (node (lf 99517413531813) (lf 1695823) (lf 139104396091597) (lf 105565196386356)) (node (lf 15906218149) (lf 1761367) (lf 2023651) (lf 15906218149))) (node (node (lf 22541129293831) (lf 11732417495893935505438) (lf 105784551419033653416149022) (lf 141304358904001)) (node (lf 120407194837147) (lf 127008023060679) (lf 131407143297191) (lf 92368640737296)) (node (lf 56628003282983) (lf 53331750395977) (lf 69826438291503) (lf 139650862661696)) (node (lf 1450033) (lf 123159866687688) (lf 8389566549) (lf 1450033))) (node (node (lf 9961593105864873598982) (lf 140200551768223) (lf 9371954918371161194654) (lf 3293461)) (node (lf 1302559) (lf 119310502125765) (lf 7584161893) (lf 2080894)) (node (lf 2751782949) (lf 132506252353737) (lf 62129856946257) (lf 126458199326806)) (node (lf 106114751733905) (lf 68725987057749) (lf 7986798679) (lf 106114751733905))) (node (node (lf 10403094675) (lf 46734143692805) (lf 9445746397716005191840) (lf 3195197)) (node (lf 123705863954589) (lf 1794255) (lf 132506789159081) (lf 116558836432926)) (node (lf 163831125229612) (lf 51132995625029) (lf 9445818464106941382832) (lf 138554572243056)) (node (lf 99517816152213) (lf 121510733455517) (lf 17114816731) (lf 99517816152213))))) (node (node (node (node (lf 1106053) (lf 1098977826827436180) (lf 139103322218701) (lf 563017031416119356)) (node (lf 46731190509587) (lf 11953940565911115702276) (lf 194620404039779) (lf 3178821)) (node (lf 123705863938193) (lf 6241755205) (lf 68727060930661) (lf 131951999451166)) (node (lf 1417261) (lf 522464291522641940) (lf 974931) (lf 1417261))) (node (node (lf 7231862348606289805445) (lf 68723839311901) (lf 53332690001951) (lf 141304358887615)) (node (lf 954862087049461892) (lf 56630151028807) (lf 8707908163813707907236) (lf 3318163)) (node (lf 125905424130181) (lf 7449731143) (lf 1135039063399366860) (lf 131953475846196)) (node (lf 7449485359) (lf 64877494984774) (lf 2056371) (lf 7449485359))) (node (node (lf 92918464454789) (lf 12953575583) (lf 123710025162959) (lf 141303419248833)) (node (lf 981871590655615122) (lf 963883583378350214) (lf 9076870067985174806694) (lf 1376296)) (node (lf 96218610196615) (lf 62128917192721) (lf 140203907735759) (lf 131954818023496)) (node (lf 91880723694654925561987088) (lf 16846135515) (lf 16980549845) (lf 91880723694654925561987088))) (node (node (lf 927837191354310790) (lf 141300197744801) (lf 53332622934096) (lf 3326245)) (node (lf 1318945) (lf 119311039013001) (lf 7584161833) (lf 116558702215196)) (node (lf 7046832169) (lf 8855446076609906966672) (lf 508967238012370992) (lf 126458870415456)) (node (lf 1378133375302656018) (lf 68725718556749) (lf 2023655) (lf 1378133375302656018)))) (node (node (node (lf 1089541) (lf 135252682358950) (lf 121510330736797) (lf 9445872513900345131228)) (node (lf 46732801122309) (lf 125908377215173) (lf 59930162520133) (lf 3227975)) (node (lf 1008894837821505680) (lf 14027432133) (lf 68727060930605) (lf 109962437656616)) (node (lf 4094009381) (lf 121510330671253) (lf 4501537042519412064306) (lf 4094009381))) (node (node (lf 4765048839) (lf 95507501207548606221221916) (lf 69825364451415) (lf 9445881521099197104318)) (node (lf 1302663) (lf 56630687883271) (lf 1892455) (lf 3211631)) (node (lf 125906229436549) (lf 16040730831) (lf 1957999) (lf 116561118134336)) (node (lf 11879702695) (lf 9076798002144061571270) (lf 9224480056518695862450) (lf 11879702695))) (node (node (lf 900799099506311300) (lf 140200686117023) (lf 140202833862815) (lf 1157563658807279808)) (node (lf 33537319477269) (lf 44535120453701) (lf 57731273498697) (lf 1736788)) (node (lf 127004935774343) (lf 132505178595529) (lf 140203773452463) (lf 125358553464916)) (node (lf 106114751783057) (lf 1810525) (lf 16443416757) (lf 106114751783057))) (node (node (lf 7674638247921714299016) (lf 1153027620231053472) (lf 123710025179345) (lf 3244331)) (node (lf 53330676293663) (lf 8560262138234951729288) (lf 128108608659625) (lf 126454307012636)) (node (lf 97318121808009) (lf 6107619411) (lf 141303419347153) (lf 126459138850916)) (node (lf 1532083) (lf 105180088500219139439820828) (lf 8389615707) (lf 1532083)))) (node (node (node (lf 10000343173) (lf 4228358203) (lf 9298167940976811278492) (lf 1139548161054703836)) (node (lf 117110136283283) (lf 117111747289221) (lf 4280131071041755430948) (lf 3260747)) (node (lf 55528894275589) (lf 15906480325) (lf 139104396091621) (lf 126455112319016)) (node (lf 11879686309) (lf 9002984002601856041108) (lf 2007251) (lf 11879686309))) (node (node (lf 1368199) (lf 69823350956063) (lf 52232641437727) (lf 141304359002337)) (node (lf 50029859676187) (lf 118211393167559) (lf 4353900032388126785574) (lf 3187075)) (node (lf 1026919682631049348) (lf 1712209) (lf 69826572574799) (lf 126456722931776)) (node (lf 16040452263) (lf 123709622493385) (lf 958549) (lf 16040452263))) (node (node (lf 95118293082253) (lf 12819226783) (lf 140202699579551) (lf 3350935)) (node (lf 720662262378037388) (lf 468418346611163144) (lf 62129454243881) (lf 1884262)) (node (lf 1035923583082487942) (lf 132505178579145) (lf 1144046262788145326) (lf 139652204838996)) (node (lf 132503030833321) (lf 51133398294557) (lf 974935) (lf 132503030833321))) (node (node (lf 1204243) (lf 46734412161093) (lf 141302345441441) (lf 3309875)) (node (lf 10625612834976808796176) (lf 181425459019852) (lf 132506789388489) (lf 92369580261406)) (node (lf 1044931881915957384) (lf 14698602707) (lf 9445818464107210014896) (lf 131956831289446)) (node (lf 33538661834773) (lf 139103322218715) (lf 17114833147) (lf 33538661834773)))) (node (node (node (lf 11074117765) (lf 68723570860085) (lf 69825498701915) (lf 572024230805094462)) (node (lf 117110136283269) (lf 1026932878649892996) (lf 130307766132901) (lf 3293521)) (node (lf 95119098552453) (lf 5436465223) (lf 139104396091565) (lf 109963242962996)) (node (lf 15906218125) (lf 531476438915366982) (lf 2023635) (lf 15906218125))) (node (node (lf 40134926016521) (lf 12953575611) (lf 105785658228184424664121374) (lf 141304358772929)) (node (lf 120407060603027) (lf 118210990497927) (lf 9076870068535266394310) (lf 105562780467216)) (node (lf 56628003266567) (lf 62128917192781) (lf 13503521126143398363182) (lf 116561655005256)) (node (lf 26941189333009) (lf 123159866671304) (lf 8389566517) (lf 26941189333009))) (node (node (lf 87420906365063) (lf 1581121) (lf 9371954918371161129118) (lf 3326229)) (node (lf 34636831121435) (lf 110514274869385) (lf 62129454227529) (lf 86871887822876)) (node (lf 3288670247) (lf 123709085524113) (lf 62129722695729) (lf 131955757547606)) (node (lf 132504104607913) (lf 53332555767837) (lf 17114783975) (lf 132504104607913))) (node (node (lf 12013707411) (lf 55531042086981) (lf 9445746397716005126304) (lf 3309885)) (node (lf 106113677910161) (lf 14631420108) (lf 1080992019110461640) (lf 117658348077086)) (node (lf 1433773) (lf 51132995624981) (lf 9445818463007429755056) (lf 139654083887216)) (node (lf 99517749035156) (lf 139103053766813) (lf 17114816699) (lf 99517749035156))))) (node (node (node (node (lf 1204357) (lf 134152566636692) (lf 123709890863261) (lf 563017031415988284)) (node (lf 46732801122323) (lf 117111747322053) (lf 15504023779) (lf 3227973)) (node (lf 123708011454621) (lf 7315497029) (lf 62129722662989) (lf 138549069316126)) (node (lf 3288703013) (lf 522468140014665748) (lf 1007715) (lf 3288703013))) (node (node (lf 1105927) (lf 68723570810925) (lf 69825498701903) (lf 9445881521099734106334)) (node (lf 954862087519248516) (lf 56630687899719) (lf 9003056068993060733092) (lf 3228003)) (node (lf 99517413499013) (lf 7449862223) (lf 1080994217999302828) (lf 138550545711156)) (node (lf 4228243495) (lf 14967054551) (lf 1859795) (lf 4228243495))) (node (node (lf 110512261111941) (lf 17114341567) (lf 140202833862871) (lf 1157564759124345056)) (node (lf 981886983952621714) (lf 1035941177416278150) (lf 1908841) (lf 1474612)) (node (lf 127005338443943) (lf 101553901283135817486237712) (lf 140203907735727) (lf 138551887888456)) (node (lf 106114751783081) (lf 14832853147) (lf 16980549813) (lf 106114751783081))) (node (node (lf 2951695233922430500872) (lf 106115624206496) (lf 53332622934048) (lf 3227943)) (node (lf 53328528793629) (lf 8560262142083443769540) (lf 7047028777) (lf 117658213859356)) (node (lf 3837138962656239321096) (lf 1728595) (lf 508966138500743216) (lf 131956428636256)) (node (lf 1482931) (lf 51132995575837) (lf 2023639) (lf 1482931)))) (node (node (node (lf 4630585349) (lf 532533) (lf 139103053717661) (lf 1153060609606975724)) (node (lf 10182836931262867980292) (lf 117111478853765) (lf 59930430971973) (lf 3162443)) (node (lf 1351717) (lf 14832771277) (lf 68726792429645) (lf 117659019165736)) (node (lf 7315234853) (lf 9003002018649834406084) (lf 2023669) (lf 7315234853))) (node (node (lf 9597689991) (lf 1564735) (lf 52232909938719) (lf 9445881518900173848766)) (node (lf 1761439) (lf 12027664488512367419398) (lf 61029808365639) (lf 3285391)) (node (lf 810742502202318980) (lf 14966972615) (lf 69826572574823) (lf 117660629778496)) (node (lf 12819243183) (lf 123709622509781) (lf 2007157) (lf 12819243183))) (node (node (lf 900812294115631238) (lf 12819325087) (lf 140202699612375) (lf 3227907)) (node (lf 88521223397525) (lf 40136939708425) (lf 57731273498665) (lf 1753174)) (node (lf 11745419399) (lf 114912858284177) (lf 131407143362735) (lf 126458065109076)) (node (lf 132504104607919) (lf 53332555817045) (lf 2023543) (lf 132504104607919))) (node (node (lf 7674638256168252850316) (lf 1153027620231053472) (lf 123710025179297) (lf 3309867)) (node (lf 53328528777233) (lf 8560262142083443769480) (lf 132506789404873) (lf 131951865233436)) (node (lf 792726454291169416) (lf 14430150867) (lf 132507057660081) (lf 131956697071716)) (node (lf 1466515) (lf 105181121531399715726917660) (lf 8389615675) (lf 1466515)))) (node (node (node (lf 11074084997) (lf 8254890043) (lf 9298154428528259072156) (lf 1153060609204256988)) (node (lf 99516339626117) (lf 125908377182341) (lf 4280113054993776934948) (lf 3293515)) (node (lf 10773132750418941878276) (lf 15906611405) (lf 132507057823949) (lf 131952670539816)) (node (lf 15906250925) (lf 9003002017000365523092) (lf 2007219) (lf 15906250925))) (node (node (lf 1630343) (lf 69823216705567) (lf 69825364418591) (lf 141304359002305)) (node (lf 87421711769747) (lf 127007486189767) (lf 4353927054535982366758) (lf 3219847)) (node (lf 1368103) (lf 53331750412361) (lf 69826572574767) (lf 131954281152576)) (node (lf 16040583343) (lf 123159866687700) (lf 958517) (lf 16040583343))) (node (node (lf 112710479126669) (lf 17114325167) (lf 140202699514015) (lf 3326223)) (node (lf 990879889489084564) (lf 468418346611146760) (lf 7047274569) (lf 1966192)) (node (lf 1384489) (lf 114912724066449) (lf 1144045712428351662) (lf 123159664394326)) (node (lf 106114751766673) (lf 68725718605853) (lf 8523800679) (lf 106114751766673))) (node (node (lf 3422724115) (lf 55530505183301) (lf 9445746397716005191888) (lf 3326259)) (node (lf 88521357631633) (lf 1695949) (lf 132506789388457) (lf 98966650126366)) (node (lf 1044931881915941000) (lf 14698569875) (lf 8892402629997261095088) (lf 138553901154406)) (node (lf 4094074917) (lf 123709890977949) (lf 16980599003) (lf 4094074917)))) (node (node (node (lf 11074183301) (lf 68723570860061) (lf 53332690034719) (lf 572024230804963390)) (node (lf 810733704834072708) (lf 1026937276964839556) (lf 130307497435301) (lf 3178845)) (node (lf 125905692598437) (lf 6376005711) (lf 132507057627309) (lf 123157382692916)) (node (lf 1062946280693858444) (lf 51682885648454) (lf 2023603) (lf 1062946280693858444))) (node (node (lf 92918464454791) (lf 106115691405471) (lf 123710025195735) (lf 141304224686305)) (node (lf 120409073885339) (lf 127007083520135) (lf 9076870068535266394278) (lf 139647641436176)) (node (lf 1324083581899038726) (lf 62128917192777) (lf 140203907735783) (lf 117661166649416)) (node (lf 62125695688745) (lf 6376104027) (lf 7852564565) (lf 62125695688745))) (node (node (lf 113809185431687) (lf 292768064666468384) (lf 9371954918370892693662) (lf 3244321)) (node (lf 10805829787) (lf 114912455614601) (lf 7047258185) (lf 92369446043676)) (node (lf 3288670245) (lf 132505178546321) (lf 62129722499121) (lf 138552827412566)) (node (lf 132504104607889) (lf 68725987057741) (lf 17114783959) (lf 132504104607889))) (node (node (lf 1269907) (lf 55531042021381) (lf 9445746397715736690848) (lf 3326269)) (node (lf 123705863954577) (lf 5436448837) (lf 1080992019110461608) (lf 123155906297886)) (node (lf 1532077) (lf 51132995510293) (lf 1007733) (lf 139654889193596)) (node (lf 134152566751396) (lf 123709890928845) (lf 2072701) (lf 134152566751396))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x81a3c0c2a70739 0x49c0fec1fd0b2e 0x4840fe4783812e 0x187a3c3c0970f0b) (w 0xda41d047898bd6 0x180c2c483808f17 0x90412581828f1b 0x16142c4861e8483)) (q (w 0x1e3e27982ea8497 0xe7e1d28585073d 0xe9630b85910c25 0x184e2ef84530759) (w 0x12aa30bc2a7073d 0x12fa252c4a50b26 0x1872255c59f0b52 0x1ec06147918a5e))) (q (q (w 0x16541c840cf819e 0x168c1c943918732 0x17142fa860c8733 0x1e561b483828f27) (w 0x8023cbc5eb0c0d 0xa3c1ca47998b1e 0x1c1a3cec09d0f37 0x1e7e3b487390202)) (q (w 0x8fe11f82490305 0x1842124c4830961 0x1a423d0c5f50c6e 0x17d430847a38d6e) (w 0x1e9e2e387a08f4b 0x125a3d4c6350f49 0x17ac30d47ab8b16 0x1ebe21184688f5b)))) (q (q (q (w 0xe3a3d8c5b5070d 0x17d430747b3850e 0x1ede2e8861c8f6b 0xe423dcc1d10305) (w 0x77413847bb850e 0x1efe28a83a48f7b 0x1a5a3e0c5d10c3d 0x5ec17a866f0d4a)) (q (w 0x1f162a381828f87 0x1f1e04a81eb0401 0x9a23e4c0950015 0xaf400547cb83ba) (w 0x1f3e08d81fc8f9b 0x19c23e8c5c70c21 0x60a338c17b0caa 0x17141c947d38bf2))) (q (q (w 0x79c10047d5881e 0xbb418682ee8faf 0x1f6e0ca81828fb3 0xa1c20680930721) (w 0x1b5c26d86d28fbb 0x1f862f284c28fbf 0xbf23f1c2510305 0x17c430f47e58696)) (q (w 0x1fa62fb83ca8fcf 0x188a337c66f02f5 0x5340ba47eb8a5e 0xcc42ab414d89e6) (w 0x1fbe3c486d88fdb 0x2f61bb80bd0795 0x1fc6241852f0961 0x1fce28e81d50af9))))) (q (q (q (q (w 0x8023fac5910c55 0x5d23fbc1e70b8e 0x181a3fcc4fb03ba 0x1f223fdc3e30452) (w 0xf142d647fd813a 0x1eee20687ba8fff 0x99a400c3cd0c0d 0x129a401c1b3035a)) (q (w 0x1e40054805851a 0x202607686c2900f 0x14f417a87a30d59 0x202e2fa86268d5b) (w 0x1284253819b0a51 0x203e3598692901b 0xe72408c5870929 0x194a409c5d90846))) (q (q (w 0x162c24946538caa 0x16b240ac3810cab 0x2443fb481783da 0x206e05486c29033) (w 0x180a40ec0970fed 0x8f4135481f8bd6 0xca428f82fc9043 0x60a194c57b0aea)) (q (w 0x143430248238bfa 0x209e07c8270904b 0xe02414c34508d1 0x140c301482b84f2) (w 0x19443278002905b 0x19462dd86068c9f 0x6ce0d981ad04d1 0x20be38e82790e41)))) (q (q (q (w 0x7fa418c3070c05 0x51c0c1483383ce 0x20de0948832906b 0x180a336c66d02f5) (w 0x124a41cc3830b12 0x1a4c17a483b8b0e 0x20f62c486068d27 0x1064318483f8702)) (q (w 0x114405d83ca9083 0x148c25140bb8bf6 0x211612282669087 0x2102423c3dd08cd) (w 0x106423348418bd2 0x212e0f682189093 0x129a426c5f50c51 0x8c005484f852e))) (q (q (w 0x16ac1b9820510a3 0x8163fe83930722 0x16e4429c5050c05 0x215e14b839090ab) (w 0x216638784230e31 0x216e1b981ef0b59 0x119a42ec14b0e15 0x89c302485f81ce)) (q (w 0x1e8c35148618a1a 0xdbc1ca47a385ea 0x10dc11a861e90c7 0x8a41f4865090cb) (w 0x219e0ca81328ca3 0x8040ff8271012e 0x1e409480a1020e 0x60c1008833003e)))))) (q (q (q (q (q (w 0x162c258486983ce 0x282436c3a310d7 0x75c120486f80f2 0x7fa438c26b04e2) (w 0x65c30785a5032a 0x20cc00f879890e7 0x186a43ac58f03ce 0xfa41c148778a5e)) (q (w 0xffc1f987e490f3 0xa341c782e90fcb 0x1ff41ca487b876a 0x173443d828d0062) (w 0xd6c27f487b876a 0x2ca176c2e905da 0xeb227fc007000a 0x10fc1d6487d888a))) (q (q (w 0xd4c17e887f86ea 0xecc17488818696 0x91c223862a9107 0x113431548858bce) (w 0x22262df8384910f 0x7fa445c4830965 0x22360bf81e90266 0x1552447c10f03f9)) (q (w 0x14ec3e148918662 0x121c25f48938a72 0x225e297888a912b 0x7640e788210305) (w 0xd4c240482184e2 0x125244dc4051133 0x225c2dc850502b6 0x18120adc5d70906)))) (q (q (q (w 0xa84262489d8a0a 0x12e4106489f8a5a 0xb5a25cc2470c52 0x75c11f48a18686) (w 0x21c2451c26b04e2 0x169410048718212 0x832453c611114b 0x14b425848a982a2)) (q (w 0x22b62d887969157 0xbb424182a10969 0x4b401180170da6 0x1e2c36648af8daa) (w 0x814096886e9163 0x1b4c2e588330402 0x1b6436b86db02b6 0x41c239847509b2))) (q (q (w 0x1b5432186450c7a 0x5440a781b31006 0x53e10886c703ce 0x185c365887b1161) (w 0xdc3618437040b 0x2c0998473815a 0x20cc36d86d50d9e 0x179c43a879900f2)) (q (w 0x16742e785e10bca 0x90c0a7820d0b1e 0x1b1c0f3815702fa 0x1024050414f8422) (w 0x2432186110802 0x8f40c14475800a 0x200e05c82188b9f 0x187a239c5d108e5))))) (q (q (q (q (w 0x40411786c3086e 0x1b5c322827104d2 0x1b4c099815b032a 0x11d436c85eb08e6) (w 0x179c41982010d9e 0x55c2c785990b3a 0x1410886c703ce 0x1e220adc4d90ba2)) (q (w 0x100443444738ba2 0x11d636c8643074a 0x55c419819b08e6 0x53c0c182110d8e) (w 0x1fbe2e387ee90d3 0x1b0c367843710d2 0x8bc122823d0162 0x1b1c0f3815b041a))) (q (q (w 0x1fba0adc5d10422 0x10dc23947ef8ba2 0x20cc0cd847510d3 0x60c36784370fde) (w 0x91411e80b10d86 0x1b542f2820d045e 0x1b1c0f3815702b6 0x8320adc14f0422)) (q (w 0x1e6223ac5e1048e 0x79c1068875100e 0x1fbc03c820090eb 0x1b0c1cd84370166) (w 0x76442986d68fdf 0x21ec416819e90f7 0x1b4c36685eb07d2 0x172c2e6801b0db2)))) (q (q (q (w 0x20cc0fe85af0b8e 0x2c3c181270d82 0x60c3f786cf0156 0x21d41178245047a) (w 0x79c23a86db02b6 0x56e0a782110d8e 0x125a3f7c6450dad 0x8240ad482d84e6)) (q (w 0x5400b81fc90eb 0x22c6145888290f7 0x76406282190305 0x19144108269020e) (w 0x186c29684bd0a02 0x1b6c2e885eb1162 0x10fc223844505fa 0x9aa458c3ad0832))) (q (q (w 0x1ae428281090fde 0xb4c0b0803d0932 0xa8415d86cb04f2 0x14b425e416189c2) (w 0x1b5c28085050ac6 0x20c44747ef8da6 0xfa401e838702ce 0x41c08486c10d72)) (q (w 0x55c3f786451042 0x1b4c365827909c2 0x1fbe31e8884807b 0x58445883b30079) (w 0x2bc055800b10f6 0x164c2c8813703ce 0x171c36c85af0b2a 0x172c36985cd0d9a))))))) (q (q (q (q (q (q (w 0x21d42c7803502aa 0x53c0ab82110d8e 0x12c177416182b6 0x18ac23884ff08de) (w 0x21c425c826b110e 0x35a177c1e70c7a 0x25c0c184718172 0xf341f486c10f06)) (q (w 0x191436b85050c06 0x404054826b0016 0x17ac3c584370d86 0xbbc01e44b98baa) (w 0x1b6c31e86290976 0x5540b086cf0972 0x1b6436986cd006a 0x16bc2e385cb0b9a))) (q (q (w 0x55c2c785910b26 0x4dc0a782110d8e 0x201a01ec87502b6 0x20cc100801f006a) (w 0x1b1c0f3815b007a 0xe0a01ec6c90422 0x53e1f483690b62 0x56e27384d90e85)) (q (w 0x1d3a0b0c5150c1d 0x1faa177c7510a5e 0xa9c1d144b98ba2 0x16be0d787da8977) (w 0x9c4100820703d2 0x1e0e2da8878840f 0x1eb23c5c5d50f15 0x223c24c47db8a5e)))) (q (q (q (w 0x21c621b878a8fd7 0x21d62c985a90405 0xa442c1b10c51 0x8bc13540038ca6) (w 0xd0e1a185668ca7 0x223e27284e10edd 0x219237dc4370df5 0x95c3f148b18bb2)) (q (w 0x172c09682028fc7 0x22d60da820c9167 0xe72454c5e51151 0x8bc23948b78542) (w 0x22ee29785629173 0x12d245ec52d0c61 0x17a430a44b58906 0x17ac43248bf8a06))) (q (q (w 0x66c1d248658bb2 0x1e405081830802 0x41c11e8243003e 0x9c4134820103fe) (w 0x23060f386430b8e 0x21c436181011089 0x220c15d88ae9187 0x1b02457c02310f6)) (q (w 0xfa43228821020e 0x162c28283810dae 0x1b2c13c84970932 0x2ac00581fd115e) (w 0x1b3446186cf0162 0x163c2e585cd0da6 0x1b642d885d10fae 0x91c13448af9182))))) (q (q (q (q (w 0x1b6c463c63d118b 0x6ec0ab88af1193 0x232e1178868915f 0x2c410686c30d9e) (w 0x7c0058035015a 0x230436c81e703fe 0x120c41648cd80f2 0x81436586d305da)) (q (w 0xc436184370c2e 0x1b343fe80ad006e 0x179c36a86cf1186 0x17442d8859d0bca) (w 0x1b52102c8c10db2 0x220c15082bb096a 0x9e41c342ed8da6 0x1b041f482ed0d96))) (q (q (w 0x2c04b8021002a 0x1b3446186cf0162 0x23342e585cd0da6 0x16c40ab85d1040a) (w 0x1e404188c10db2 0x8160dd88af1192 0x191435c81c10dad 0x6ec13382690212)) (q (w 0xe1e055800a85db 0x49c36784b58162 0x1b34361818310e2 0x1734122823d0486) (w 0x79c10081fd05da 0x1b542578496824f 0x1b2c262827905a6 0x1b3c29683b30752)))) (q (q (q (w 0x8bc10488c30c3a 0x173417686d30d9a 0x17ac46685930b96 0x6ec46086d90b62) (w 0x49e10281270ba2 0x1b6c093820b05d9 0x58c0dd86c9118e 0xf40ae816502be)) (q (w 0x49e4118628807b 0x576080823f04dd 0xf20afc0350419 0x10041c9403d8426) (w 0x1704045887882c7 0x8162d2862882cb 0xf4105c2110d8d 0x18ac2a38822807b))) (q (q (w 0x203c34342d38c5e 0xea614182ed85ea 0x9c22e0c5050a16 0x81c135480f83b2) (w 0x18b42cc862e840f 0x1bbc43c877a8c5b 0x740cc81328c5f 0x167e2cf87988ddf)) (q (w 0x5323ccc5c70f51 0x1724402414d8086 0x20b62e18842900b 0x1e02421c5c9109d) (w 0x175c3c8484f8bb6 0x21e607e88a290e3 0x217a441c4c9112d 0x16ec301489787c6)))))) (q (q (q (q (q (w 0x12ee2ed84ba9147 0x7920bdc66b02f5 0x19dc0f2466b8cea 0x19d634782f483cb) (w 0xbd233bc69105e9 0x1a5c17a468f8d2a 0xbd634c82f48d23 0x121234ac6a70909)) (q (w 0x1ad40bd44858d52 0x19d635a867482f7 0x19da33dc6b70cf5 0x1acc32c46778d6e) (w 0x199e35986668cb3 0x1a32343c6b30d0d 0x1acc34a468d8d66 0x1a3e357868e8d2b))) (q (q (w 0x1a2232dc6a50cb5 0x1a9434e46898d4a 0x1a4635286908d2f 0x199232bc6830cad) (w 0x1a0c33446658d06 0x1976341865c8cd3 0x198233fc6830cfd 0x1a0c0f246618d06)) (q (w 0x1a0e2e3887283cb 0xbc234cc5d71105 0x1a761ad84f5051a 0x1302352c5b91139) (w 0x1aa60a586a78bca 0x1abe21a842f0d21 0x1ace392852f0e45 0x79c35ac1210405)))) (q (q (q (w 0x136c39046b78b8e 0x137c3b947238e4a 0x138c3a047498e92 0x136c3bd474189b6) (w 0x164445248738ee2 0x1d3426d87509107 0x132c26d87748ea3 0x16cc2db8720913b)) (q (w 0x1e962e287a4914b 0x137c39048af8802 0x9442d7471d8e3a 0x12ac0ba8173041a) (w 0x52c2f0853f09e2 0xd0e271834284a3 0x16be29f814b097d 0x1c862f084f7090e))) (q (q (w 0x9ac0e681d70b9d 0x9cc1cb48c184e2 0x1314296861c9187 0x7fa463c5a10bd2) (w 0x22340f488c9803e 0x1a0c0d78183111b 0x6be103827104d6 0x362140c6850501)) (q (w 0x180a377c1fd0dde 0x23362dc84950b0e 0x125a467c33d08d5 0x20c2c581fd021e) (w 0x23462df87b10702 0xe9430881970fa5 0x234e2fa862a8fa7 0x4ca0d7c5c7035d))))) (q (q (q (q (w 0x7fc100801f0336 0x23561d286110b4a 0x22360f4888d0401 0x235e0eb81cd0305) (w 0x1f9a46cc22f04cd 0xcf417a48db883a 0x17c41e043398672 0x237e20f846691bb)) (q (w 0x119a470c48d0b19 0x234a471c3cf083a 0x91c38448e58bbe 0xf3c46f48e7848a) (w 0x237e2968564879f 0x1ba474c5f90c21 0xf64467406380c6 0x115412688e4919f))) (q (q (w 0xad430948e58c6e 0x1ece20587b28c27 0x234a45fc8bf0c35 0x93413648eb8c6e) (w 0x23be11b861e91db 0x124a478c0b10015 0x17ac35248f38a0a 0x5ec33c822c91eb)) (q (w 0x191a10bc2170cf3 0x23de1388267048e 0x23e628283db1199 0x85e30582170c05) (w 0x181a47dc3b10725 0x23fe10f88fd8bde 0x1e72480c5df0c61 0x69430e479d8b9a)))) (q (q (q (w 0x18dc3da41a38346 0x23b631d88ec9207 0xd1c34dc6750d35 0x178c15d83ac920b) (w 0x242612c88d2920f 0x182a462c63b1189 0x9f440a490b8312 0x86c47e490d8a1e)) (q (w 0x243e07c88ec91fb 0x6960d281a11115 0x12c2488c4830929 0x15ea489c323064e) (w 0x120c24949158a7e 0x24662e38832922f 0x1cda47dc36f11f5 0x1df248dc6330c6e))) (q (q (w 0x246e48d873b0c82 0x1dec39c863b0efd 0xc2c249477b9236 0x1dfe15d84bc8617) (w 0xe5a48dc53f09de 0x624302491d86de 0x20ec302491f8a22 0x1444408891e9243)) (q (w 0x242e0c5890a9023 0x18ac318853f0c99 0x248e2e9888a923f 0x1872492c42b08e5) (w 0xc4c20a49278be6 0x14743da4929872a 0x1aac289492b8b8e 0x1ac429e492d8d22)))))))) (q (q (q (q (q (q (q (w 0x1ac61ed84668a7b 0x12fa497c5ed0c0d 0x12fa498c4ef0a7e 0x24aa499c54302a2) (w 0x76416949358c66 0x18ec2f08247118a 0x2316121826885a7 0x18c249bc24504d1)) (q (w 0x1f8c31549398b42 0x24ae2fa86331256 0x188249dc36b0701 0x49a310c6230b06) (w 0x18ec0ec81cf0482 0x173404d87d6824f 0xec41b789068c47 0x24f62fc860e920f))) (q (q (w 0x119a49fc5430985 0xf8c23349418856 0x251628285669287 0x60a4a3c3cd08cd) (w 0x20520e7c1d9039e 0x20562df83db0a0a 0x11aa4a4c2b505f9 0xbfc24943398672)) (q (w 0x25361b7879c9297 0x180a4a7c28b05e1 0x2541ca49518bda 0x2326464820092a7) (w 0xba24aac1b70aa5 0x15c06c49578062 0x146c205879292b3 0x256e04d82008f27)))) (q (q (q (w 0x45a4aec05d00d1 0x244c234495f8cca 0xabe01682ae9227 0x144c14186890d55) (w 0x1a261c181930022 0x244c190831d0961 0x244e15082d0863b 0x832214c42908d1)) (q (w 0x113c1d649618286 0x246e2ef891a92c7 0x12ca2d7c4f10b5d 0x17a42c386310a5a) (w 0x18124b2c5d30c0e 0xfcc17e49678442 0xb124b4c38f07fe 0x25ae01b832f0756))) (q (q (w 0x11fa4b6c07f018d 0x25c6225896f8696 0xb223edc5d70fb5 0x171c103432f865e) (w 0x178442642078c86 0x25d628a860c92e7 0x23424bbc24704d5 0x16e449048d184f2)) (q (w 0x177429f81269243 0x25e628b857c824f 0x124a4bdc5890741 0x17541d0497d8a06) (w 0x1c4c26d871692ff 0x25fe1b3897e9303 0x21324bbc63712ed 0x190441049838c6e))))) (q (q (q (q (w 0x261e19f8468930b 0xa9629882a50961 0x203c4c4c24104d5 0x212607288489317) (w 0x1c3638684d70e29 0x129a4c6c2a705a1 0x20c3ca487590ea 0x3ac233498f8b6a)) (q (w 0x264e07284669323 0x140c4cac4d11175 0x14dc2f987c2932f 0xe74310861f064a) (w 0x266e1b883969333 0x261a4cec5e111d5 0x11a24cfc0e70856 0x16fc41549a1884a))) (q (q (w 0x234626f88d09347 0x22d24d2c5d90f11 0x81423a48b5836e 0x552102c1510a9a) (w 0x103c3d049a7806a 0x26ae4a383a49353 0x186a4d6c97b0c35 0x65c13449af8a6a)) (q (w 0x21de2eb88769363 0xe3a479c5b911e5 0x93413549b386de 0x208a4dbc0f9136b) (w 0x1f8c316862b116a 0x7f408788cc9373 0xed4146838e9377 0x6b60d68154937b)))) (q (q (q (w 0x15f24dfc4010749 0xdc1d649c186b6 0x271608488c09387 0x12523d8c2790f61) (w 0x1eda4e3c4830992 0x121c2d647b78bd6 0xe3c01083929393 0x8040f588509397)) (q (w 0x20a2428c39703fa 0xa3c1c8482981d6 0xadc25e49cd8132 0x274609181fc939f) (w 0x274e2ee853f0c4d 0x18b24eac5e30efd 0x66c09749d78892 0x276e146839493b3))) (q (q (w 0x27762a284570c59 0x277e29185c30f69 0xe520b1c5c502c5 0xe4a4f0c3930626) (w 0x3b423349299252 0x189c4aa862a81db 0x25562e489da8c4f 0xdbc1d885c50f65)) (q (w 0x1f062f487c08f67 0x25d24edc34d05e1 0x14bc3db49758b86 0x27960ee857c93c7) (w 0xe4a4f3c28d0721 0x145449e49e986e6 0x27ae0ce8528927b 0x129a4f6c37312a9)))))) (q (q (q (q (q (w 0x10fc3f449ef890e 0x5862e181608fd3 0x2a4d4c5c51351 0x168c30649f19386) (w 0x2096111882493e7 0x15ea4fac3751385 0x15242ba49f7869a 0x27e616383ac8a93)) (q (w 0x26ca4fdc3db0701 0x169c25049b3851a 0x129c4ec84a093fb 0x5ca2cac5950b4e) (w 0x17141c749d98296 0xbe422e49ff8802 0x26c64d887b488bb 0x8024cec8e71339))) (q (q (w 0x6c42aa4a018106 0x48c0f481fe9407 0x1ee60e387b8940b 0xe8a503c5e50419) (w 0xcc1644a0986d2 0x282e17382f10662 0xa7e010838d053d 0x205a506c5dd0979)) (q (w 0x177426148178bca 0x8c09744c38a7e 0x1aa624386a8941f 0xe92152c4d30549) (w 0x2340014a118c82 0xf6c41f4a13810e 0xfd41ba87e8907f 0xd2c1a982fc8fd3)))) (q (q (q (w 0x135c2718774942b 0x25ce3f18972942f 0x4e00e801302dd 0x7600f801502dd) (w 0x258a4d9c5c91365 0x1fea4b1c5df06ea 0x89c30347fb8bd6 0x1aa627686a89433)) (q (w 0x286e2c985a10c1d 0x258250ec3690975 0x27435a4a1f8486 0xec44a646b58b9a) (w 0x250e0788942929b 0x2886090801502e5 0x288e0a4807f0165 0x2252512c4370741))) (q (q (w 0x16d43ca415182a2 0x22561ee885e8f2b 0x217e1ee842b10bd 0x246a513c9470c29) (w 0x149c307491b890e 0xec44aa4405880a 0x17744264a2986de 0x140c30a4a2b8a7e)) (q (w 0x1dfe243877e945b 0x18b2517c11b02e1 0xa6a518c52d0832 0x108c30d4a33862a) (w 0xf8c2354a358bd6 0x51e0a3893e946f 0xe5a49fc5cb1409 0x27da502c5c9051a))))) (q (q (q (q (w 0x4740bb49f78a8a 0x28ee0f6820c9473 0x28f618c819d0a4d 0x54251fc42308cd) (w 0x7b440141518bca 0x290601b82c49007 0x16a41cf889f1359 0x227e21185e5041a)) (q (w 0x15f2521c1970a4d 0x27aa522c51b06b2 0xc4c14f49eb8632 0x277e31b89de853f) (w 0x26ca515c6331455 0xed434e49b38762 0x248e26589228d3b 0x20da2d7c5dd0b5d))) (q (q (w 0x17244de4a478b96 0x24f62e1893c937b 0x1fc20a3c4f1028d 0x16f43fd44c98992) (w 0x18d631a88ae8fe3 0x24323fdc5e11255 0x17344ad48af8b76 0x16062c0883c921b)) (q (w 0x262a41ec5c711a9 0x173442848d58c76 0x8162f2820490a3 0x21b2495c6431389) (w 0x136c479486d8bb6 0x256e2ea8a0891e7 0x2042463c599118d 0x17844dc4811830e)))) (q (q (q (w 0x26b62ec89ac9317 0x227a48fc5dd123d 0x16c44b2489f8baa 0x13c002805092cb) (w 0x28c00380a6809f 0x116c17d845e800f 0x28e10986c480a3 0x28d2053c5d70991)) (q (w 0xf94457445b8bb2 0x81612b820488bf 0x246212bc5b91021 0x56c38644c98236) (w 0x1c3651e80d882b7 0xee2408c3150749 0xee623d847d06b6 0x12c2457c5e11211))) (q (q (w 0x230a484c483054e 0x230e1ce82d106ce 0x17d44dcc5e10b59 0x282628e83a4938b) (w 0x10f251ac2a90745 0x11aa21ec6770d46 0xb6c1c94677879a 0xe0216dc7fd072e)) (q (w 0x1ad2351c3e51062 0xf8c4a046b583ce 0x28f6077846a9283 0x1d82524c3e30682) (w 0x1c223b0c42b084a 0x1bf63b086fd0846 0x1d043b784df0e89 0x1d8628289c68e83))))))) (q (q (q (q (q (q (w 0xd661ac840708f9 0x6860d081a90ac9 0x6a62c48585135d 0x221a2c2c3af13fd) (w 0x52c23a4887849a 0xc1c28487c2935f 0x21fa24bc497092a 0x186a43fc5e30576)) (q (w 0xe5a2f8c5f1085a 0x119a525c5930b4e 0x1162526c4690602 0xcdc3e14a4f8786) (w 0x294e34786a094a3 0x12fa3bfc4eb0efd 0x2956243814b09da 0x295e0cd81950aed))) (q (q (w 0x19b63368667027d 0xbd252cc33f0ac9 0xccc17e4a5b8006 0x18dc4c188d30786) (w 0x171c48187a7062e 0x260e081826c9207 0x240e12385e11205 0x104a189c3131021)) (q (w 0x104e30783a50bee 0x5d4408c0470015 0x5c252ec4f3029a 0x1b1252fc175002e) (w 0x65c136420b8416 0x4ae09584a494c3 0x14d430d831f0ac1 0xe140fc849894c7)))) (q (q (q (w 0x12662db827909be 0xaa409e853b096d 0xbd43498a130d2a 0x106c349413d8f86) (w 0x176446d453b8842 0x299e3f1863094cb 0xba2534c19d00b1 0xa3c1c88a6b802a)) (q (w 0x28962ec8a2494db 0x2692537c5e514a9 0xcc1624a718846 0x1a4c34682b094e7) (w 0x1e462f5879094eb 0x83253bc50d0f85 0x177431449a7934e 0x29ee150839e94f3))) (q (q (w 0x2a53ec03d0d89 0x161203dc02100f6 0xdbc4e5458586de 0x83253fc4010b8a) (w 0x64c24a4a8183ce 0x165c1064a83831a 0x2a1e4e189f8950b 0x2a262f683d30c05)) (q (w 0x224a545c5eb0c09 0x108c2324a8d87a2 0x2a462118616951f 0x23ea1a4c69b0691) (w 0xefc301469b8b8a 0x87430248fb8bda 0x6243e14a938bde 0xf661ec846a8313))))) (q (q (q (q (w 0x142c30183010ac1 0x8cc118866e952b 0x1a8e1b486a2952f 0x10241d24a998b62) (w 0x26442b44098c86 0x2a6e2c384b290af 0x12ca54ec52f10ee 0x1eaa54fc1a70356)) (q (w 0xc7c2b247ab84f2 0x29d41d14327864e 0x9f418583809543 0xe7419287ac8617) (w 0xab44ad4aa38866 0x1a3c35083ee954b 0xaac2f8850507df 0x1754053852f1176))) (q (q (w 0x16d41e9892e8d1f 0x22ee28886048d43 0x1fdc48c801f0141 0x2a9e321883c925f) (w 0x186a2f8c5d50be1 0x190c37f4aa98bd2 0x1bfa555c84504e2 0x85a556c0f9020e)) (q (w 0x85e2b381bf1216 0x10cc2f586a305e9 0x18e41dc4aaf885a 0x13bc1ad82e69563) (w 0x9ec1518a5a9567 0x2ad6321827084f7 0x2ade155813b0f85 0x1b1c36c89030db5)))) (q (q (q (w 0x130255cc6c91207 0xf9c52d4abb82a6 0xbd21eac08907aa 0x17cc47743e784ea) (w 0x296e3fb86c691df 0x17ce2f982150c3d 0x13a429f84871419 0xa9c3488484957b)) (q (w 0x170c3d042a38546 0xf9c1c04abf8db2 0x1c7c3d3876887cf 0x1e9c36d4ac18ed6) (w 0x9d4154827a9587 0x21c1b483a304f7 0x19043984087885e 0xc1c2b34ac58c7e))) (q (q (w 0xc9c04383a905fe 0x23aa043c42f011a 0x1be2193c5e1048e 0x26764ce88eb915e) (w 0x18aa09dc13b096d 0x182a25bc5e1048e 0xee436b4ac783f2 0x246438f43b98da2)) (q (w 0x18dc4ce4ac98ed2 0x1b643648ac30e52 0x1e2c20c84250846 0x26761e680a30422) (w 0x1e52561c03d0da1 0x12da4cecac3133a 0x2b2e394871b0bea 0xf52566c5a10941)))))) (q (q (q (q (q (w 0x1fdc38f43d5810a 0x84401e8acf8ed2 0x2b2a568c99d0106 0x2b2e394871b0c6e) (w 0x108c36c80a30fee 0x10644ce808315a2 0x12824cec2110f16 0x2672568c48709d2)) (q (w 0x247a569c1570bfe 0x1b5a56ac7350fc6 0x1b6c56a8ad791aa 0x1a2c33d822d030a) (w 0x118420c83a30562 0x19a158c4230842 0x63401d81670056 0x197c11680f51216))) (q (q (w 0x23c32d86590cfa 0x33410b82b10002 0x182c2f485ef01ca 0xc1c18486a308d6) (w 0x8441b482ff04ea 0x441bf878b084a 0x19a015c5d50b6a 0x5e4485819100b6)) (q (w 0x63c08c403b845a 0x704485851280b7 0x5e40d0851280cf 0x16c03381670282) (w 0x11ac07a803b0c16 0x163416682cf0bde 0xc04280770746 0xea4212821106d2)))) (q (q (q (w 0x19a433286570022 0x1a5417a86610cfe 0xac34886ab0a76 0x2b4c1bf85d5133a) (w 0x1e2c210841b0b6a 0xac1d48a3502ae 0x17541b48011133a 0x1e2c20d842115a6)) (q (w 0x16d44fd402b82ae 0xda4015899d0077 0x26d2015cac302ae 0x12ec1d4405b8c7a) (w 0x11ac066860a80cf 0x108403382ff060e 0x441ed878b0836 0x3d62da83690076))) (q (q (w 0x1b6a08cc01100cd 0x85c07286c915ae 0x46417f830708d6 0x26741ed803b01ea) (w 0xac10885b506d2 0x1e2c20d84230842 0x1b0a015cac302ae 0x1d9a07ac6d10202)) (q (w 0x1914410411985a6 0x5e61ed87948283 0x262a015c02b0da2 0x1b6c31e81e7148e) (w 0x84401586c70da6 0x2674364878b0832 0x29f4368402b82ae 0xac2118ac2831b))))) (q (q (q (q (w 0xae0ab80a30f16 0x63e0df81bd1209 0x43c0c8c1fd0d8d 0x63c1d1802902ce) (w 0x3343e1846b0272 0x99a066c0830456 0x11ac07286c911ce 0xa40b381bb031e)) (q (w 0x14443e181390746 0x23fc066860b0922 0x108420d853b0c9e 0x26ea066c5d5084a) (w 0x1dac08c81398a0a 0x46601e871f0e62 0x1e2c20c8211019a 0x117c04480850106))) (q (q (w 0xda41c0802b1346 0x79447040cd8b6a 0x3342f58aaf103e 0x16d41b4838111fe) (w 0xac108878b0baa 0x2a0c11640cd810a 0x18b431d86d682cf 0x106436488e70db6)) (q (w 0x141455b888b0a5a 0x17bc0b3860b0a22 0xe8c53a84830b1a 0x19fc047800100ee) (w 0x9f429d82f50cb2 0x106c01d827f04f2 0xda421284210846 0x1e2c10885d50b6a)))) (q (q (q (w 0x462000c0cd0056 0x20c3c584190422 0x1632000c02b0002 0x1974246808f00ee) (w 0x42f58aaf103e 0x16d41b4838104fe 0xac108878b0baa 0x632000c795019a)) (q (w 0x60ab800107b6 0xee201dc8b514cd 0x23e36d86d70c72 0x60ab80a30001) (w 0x3362da83e90c15 0x84408cc4231571 0x2b3a0c6c0010f16 0x84401e818d131e))) (q (q (w 0x2b04398418d8002 0x6f65658726831f 0x4641e68a7d031d 0x1e2c1088001031a) (w 0x7c433418f82ae 0x1fdc5538ac91556 0x1b2436380f50db2 0x84408c818f086e)) (q (w 0xac24581570f16 0x60c683cd0002 0x1b4436d87990db1 0x28c000402b8d8e) (w 0x636362800182ae 0x20c05487850015 0x1b643618179015a 0x3d402d418f831a))))))))) (q (q (q (q (q (q (q (q (w 0x1b2436d86c30da2 0x18f4135405b831e 0x46c2c88832831f 0x18f40f3898b096e) (w 0x1b24368818d037f 0x1b6c02d84250832 0x23e42828ac680b7 0x1b044db863b0dae)) (q (w 0x1b0c36381790116 0x1b2402d85b50db2 0x9bc2fe87b880b7 0x1b4407a863d096e) (w 0xbf20bcc18d11ce 0x23c1ac854507ee 0x5e2047c6d10dae 0x222a02dc05b0832))) (q (q (w 0x26bc23a86d5026e 0x12dc31685a50a5a 0x634368863d048e 0x63a0e0c5d50d92) (w 0x7020c7c107048e 0x1b2436d805b084a 0x203c0ae405b8832 0x1b4a0aec64503ba)) (q (w 0x706041818d13a2 0x48c27b85cb10e9 0xda40e0838283cb 0x1b720e0c05b0b6a) (w 0x85e55686e90202 0x200a116c1dd121d 0x71c0e887b91046 0x63407c824d11ee)))) (q (q (q (w 0x8b404586c108c2 0x1b1c361808b0d82 0x902116c425031a 0x13dc31685750a32) (w 0x18f436b808f03ba 0x1b6a047c6d1020e 0x6ec138417982f2 0x23c1c08179010e)) (q (w 0x18f404586c1020e 0xde436986d10d8e 0x63420c85b50736 0xda42ea86db045a) (w 0x128a02dc05b0382 0x21e27b811f0a32 0x129202dc05b0f29 0x23e27b811f0a32))) (q (q (w 0x1caa02dc05b0d91 0xc9c02d41799382 0x1ee4133405b8832 0x16c36d41c1847e) (w 0x24fc2fc840480b7 0x71c34187b90fa6 0x8b62e38ab50f7a 0x9c4135823d0f71)) (q (w 0x16e02d86c884fb 0x288a12dc25b0305 0x7b410c820d01be 0x1b52158c5e10306) (w 0x20bc167ca13154a 0x247c318856b1416 0xedc12e864d04e6 0xbc2184c3790736))))) (q (q (q (q (w 0x1b2c024835f09f6 0x1b4c07989a30d72 0x16d41c0827308d6 0x1d0c44583a886b3) (w 0x18c417882cd0a5a 0x52c0b4816b0746 0x1f8c1068591026e 0xcd417f81e70fae)) (q (w 0x7942cf811b06b2 0x106c210841903fa 0xe0400882730106 0x1e542da83690baa) (w 0xedc0c6825d0c9a 0x5a623083790736 0xc242d289611045 0xe8c16683a90916))) (q (q (w 0x178400885d506d2 0x5ae17f82f5066a 0x16842d782cf0d8d 0xbd40b5808f0612) (w 0x1934139833505fe 0x19a0b5c5e104ba 0x88436a860b060e 0x1b64363848b0e42)) (q (w 0x1b0c12c816b06b2 0x106c21084250832 0x16d41b483810022 0x63412e864d0f2a) (w 0x11841bc839b076e 0x802033c05b02d2 0x178436182590fea 0x20c212841903ce)))) (q (q (q (w 0x181a0b4c0670f2a 0x5ae36386d90442 0x96431585e90b6a 0x10640b485e10d86) (w 0x1b6c033805b084a 0x5a627689ee80cf 0x1b5c31c87cf1315 0x1b4436d86d30272)) (q (w 0x10640c689d103ce 0x19e3ca808300ce 0x16c0f2c20f0d8d 0x1e1c005406780ce) (w 0x1b62166c0ad0152 0x148417e406780ce 0x171c5008794859f 0x1b1a033c06703ce))) (q (q (w 0x2702183c6c10116 0x19c0f2430989f6 0x6ec46f405b80b6 0x1e3c52f87e1066a) (w 0x1bc2033c14b09e6 0x832166c707059a 0x1f8c1acc00b0292 0x206440e88330236)) (q (w 0x1b042e385e103ce 0xf6c212818d059a 0x1292166c05b07ba 0x5a21dbc1770ade) (w 0x1b420b4c5cb0246 0x291c37743b9859a 0x10f4191895a87ef 0x101602d83e5077e)))))) (q (q (q (q (q (w 0x46c3f1803b0561 0x79c3eb81fd0b22 0x41c364403b8bc2 0x14cc53a443d8772) (w 0x1ae41a185630f86 0x97c300821b0dae 0x46c0b781bb03aa 0x83411787e3030a)) (q (w 0x2cc01381490062 0xe8c10dc1e70bc2 0x41401d8091087a 0xf941df85d506d2) (w 0x10d420c805b031a 0xb341dc840501b6 0x2a01dc0e50736 0x1fc1ac425f8292))) (q (q (w 0x35c0fe81990fc6 0x1e1c2f081e701b2 0x29d425784948333 0x9fc13c8563022e) (w 0x5bc39981bb0a0a 0x1f8c0c2811b148e 0x9c0a4820d0062 0x20c04883850016)) (q (w 0x1e1c33183a30332 0x16d41b487370d5e 0x79c2f080010baa 0x6fc360803b1562) (w 0xb342028435031a 0xee41df83e907ca 0xe6c20c805b079a 0x1f3c3f1400186f2)))) (q (q (q (w 0x2cc03f80d6822f 0x178408b820d0292 0x3a435c411783ce 0x46c0b781d30436) (w 0x83401887e30746 0x24404b800b0292 0x1b0401d8001022e 0xe6c20280db086a)) (q (w 0xb341df85d506d2 0x6341f285e103ce 0xac02d83cd07d2 0x602d83cd059a) (w 0x1b1a015c06100d1 0xf6c36840018002 0x7540c1403b80b6 0x83c36440618396))) (q (q (w 0x1b0c457863701b7 0x421284190db2 0x2a01dc03b0da2 0x45e38380e9815a) (w 0x1be20ccc1a50f85 0x1b220dfc0fb020e 0x410786c1031e 0xc9c364403b8076)) (q (w 0xec1f4820f0db2 0x6000805b0832 0xee2e581231065 0x16e12a824f0305) (w 0x9f210dc079125d 0x436d424f820e 0x74415840018f16 0x9561238269038e))))) (q (q (q (q (w 0x234c426833308b1 0x114422b82fc84ff 0x17d428d860e8563 0x25c00542cd8b8e) (w 0xd6636083438122 0x15ea1dcc5ed0781 0x130a1dfc35b09f6 0x15d21e0c14b09e6)) (q (w 0x1016278853f03aa 0x1b6221ac4991241 0x108c3c5443d94b6 0x1faa22fc00108b3) (w 0x1b5c282885306fe 0x3d44e8815d0da6 0x20c2da86d10d86 0x12660a58a068923))) (q (q (w 0x12be36e86ed048a 0x117c0c685eb0921 0x12463648001086e 0x12de05c87b91089) (w 0x9c382876114e9 0x1c04005814104f2 0x43c03f84b70dfe 0x27440fe878701ae)) (q (w 0x1a8c219842d086e 0x12de2da80010bd6 0x120c3c8821502cd 0x12bc37586a502cf) (w 0x5040f389d10c5e 0x85c2f585ff0dd2 0x130c25b83a28987 0x19f41c183cd031a)))) (q (q (q (w 0x10cc1b483850d22 0x16d42f585d50d46 0x53c21b8217085a 0x59c55044b78002) (w 0x9e401387050d4a 0x1bfc380800b0282 0x24404b803b01d2 0x1a4433e818d06d2)) (q (w 0x17ac2ea86a30866 0x10dc10b842d0b6a 0x6ec34740278002 0xec42286eb02cf) (w 0x5040f3862f095e 0x12dc01386e90dba 0x17ac35185ff031a 0x16d41b483850706))) (q (q (w 0x53c21b845f042e 0x702013c0010922 0x2dc07441c18172 0x1be41e6878701ae) (w 0x3a205bc6e1086e 0x6fc05b8091012e 0x9c39886f90dc2 0xda42488383029e)) (q (w 0x421b845f031a 0x16a410640278b6a 0x7440e080d6816f 0x9c36341bf84ce) (w 0x7063fb879e804f 0x1b4436c86430459 0x8b63fb8768842f 0x81c38380a9022d))))))) (q (q (q (q (q (q (w 0x70411681fd0242 0x13ec50583be822f 0xde410d41c183ba 0x45c10b879f155a) (w 0x117c0008437004e 0x2a40054117831a 0x85e35b8207815a 0x232410dc0ad100d)) (q (w 0x1be42e3821703ce 0x10dc0c681170e72 0x9f208bc0270002 0x1bdc116c6430202) (w 0x45c38f871b0e4e 0x421b845f031a 0x229a013c78b004e 0x190c12741178b8e))) (q (q (w 0xf5400183e688bf 0xa8e151858c87ab 0x216044808507a9 0x173a044c1d1047d) (w 0x13dc09a423f8486 0x19aa1eac16f02ea 0x207c246858d00ee 0x441bf83a911fa)) (q (w 0x1de34885eb0b6a 0xdfe00587870d81 0xda403b838107d2 0x10cc21685d50b6a) (w 0xf9e0a7837e80ef 0x9c351818d00ee 0x2a400085eb0b6a 0x2141bf4027815a)))) (q (q (q (w 0x63401382a907ce 0xda41d18433085a 0x2a42da85d50002 0x421b86c3015a) (w 0x1b0c10b86d8804f 0x10dc0c6802700ef 0x2b41ac40278002 0x20c21b814f0d86)) (q (w 0x232405040858002 0x171c0f3800300ea 0x1e451080a08007 0xbd203ac14b09e6) (w 0x3443740038006 0xab436a40a186f2 0x10b4365800300ea 0x1aa436940038866))) (q (q (w 0xc25d82790daa 0xda41bc83a30542 0x436c80a10baa 0x108c04283ef0192) (w 0x10cc2168795060a 0x41b48083070a 0xe0c680270b6a 0xa8a013c5370c39)) (q (w 0x16d41b485eb07a6 0xc3c540758baa 0x1aa44488a548007 0xc36340858bca) (w 0x28654b87b68007 0x6fa0a7c20f0005 0x3ec0a786c9048a 0xe1404183070d86))))) (q (q (q (q (w 0xc0f885b506d2 0x6fe1e68001086e 0x85e36c822d0d91 0xda436881bf0701) (w 0x63400084230b6a 0x9ec0f18074837f 0x774413407584f2 0x1d41d141e38c8a)) (q (w 0x17ac351842d0baa 0x99a03ac5b506d2 0x1b5c03386d502ce 0x91436081e3008e) (w 0x108c36586c90016 0x40b285eb0d46 0x19e1b480030b6a 0x19c141800d0015))) (q (q (w 0x2a41d182a1029e 0x1a141398369015a 0x10cc2f586a30cea 0x17542da8075085a) (w 0x158a033c0010006 0x19c0df40758a6e 0x40407d86e080cf 0x83c1b4816500ce)) (q (w 0x421b86c30006 0x19e00084230da2 0x1b5c246813d0b81 0x23407d81410b1a) (w 0x1b0436481f5043a 0x5ac50c86d10d86 0x19c4568795103e 0x10b421b842303e2)))) (q (q (q (w 0x1a8c2ff81bf0866 0x16d400081650bd6 0xe1b480030baa 0x53c36882170d85) (w 0xc00084370846 0x2b32000c78b031a 0x25d427b85150b86 0x1b6422f86c08007)) (q (w 0x52c49186d480cf 0x4d40b8408d826e 0x190413440fb94be 0x199c349413d83ba) (w 0xd342ab413f827e 0x59e18082d0829f 0x920b5c891097d 0x19e20c6c4a513d6))) (q (q (w 0x78e0d581bf8326 0xbaa0fac4191179 0x47c416427b8592 0x3b621280ec8507) (w 0x5160e5814502e9 0x128a151c63f12e9 0x60a154c51509ee 0x40c13343018a46)) (q (w 0xe1641d885286ff 0x28ca03ac1a300e9 0xf9e25384a30042 0x7f40f4811b0305) (w 0x142c53b43ef8402 0x101e20382fc88bf 0x1292246c587092d 0xb12248c5170512)))))) (q (q (q (q (q (w 0x3cc1a342c58a96 0x12be01b800a868f 0x12de3dc82631475 0x15f225dc33114e5) (w 0xfa436044c386aa 0x146e08987c28a27 0x12e2299c5870c3d 0x8fc1344235846a)) (q (w 0x15ae0ee851d0a77 0x95613e85f504a9 0x9aa2bdc5d90f01 0x22607c88270112) (w 0x9022cfc5d90741 0xccc46945af93be 0x269a2e0c5f50c52 0x9022e7c20d0366))) (q (q (w 0xc4c14d45ed8a3a 0x128425180230537 0x121c2e1851509d2 0x14dc29a848c8047) (w 0x123647786210c3e 0x14fc51585ed0ae9 0x4b425345ed824e 0x150417e44a78522)) (q (w 0x7640b085750bee 0x128c2508289141e 0x1b5c2e184870a2a 0x1b1427084e50da6) (w 0xcd43f944a3898e 0x7bc106823f0f5e 0x3942f2814b14ba 0x27022f7c1dd130a)))) (q (q (q (w 0x7742f786d10ad6 0x8fc0e382688bdf 0xa0c30c8601810a 0x1b5c26d86d3090e) (w 0x1b2c25184c70bde 0x128e00081f10daa 0x2afc1e182cf0f69 0x277c12088d30b82)) (q (w 0x1b5c26d86d30b86 0x128c36d85dd0bda 0x426385ff0daa 0xbf41a6857c8947) (w 0x12842fb81cf0512 0x18be10886c48bdf 0x281a327c88f1301 0x1ee40ba465783da))) (q (q (w 0x24f42d085ee8cb3 0x17be28a85c302c2 0x196e38c84e50ef9 0x1b4a32ec54d097d) (w 0x1b142f7865f89c2 0x198600084c70d96 0x1b14331c4e50dad 0x45a330c0010cc2)) (q (w 0x28fc1e683dd06b2 0x17e41fa87d0822f 0x15042a1818305fa 0xd6c52283bf0fe6) (w 0x1b2c0a681170da2 0x1b1c0ee87bd01ca 0x19842518001098e 0x1ee441a8170822f))))) (q (q (q (q (w 0x121c49f81230506 0x45c26386c70fbe 0x1b5400086610946 0x45e2ff84a31572) (w 0x56c38b80230e25 0x49414d84a08047 0x170c24382a90a2a 0x131c1bc86d3029b)) (q (w 0x121c141860082b7 0x1864263815b0e82 0x17b40a6874882b7 0xde40ad86d7098e) (w 0x138c26f80230daa 0x45c1bc82cb09ce 0x11643b340238002 0x5363218641022f))) (q (q (w 0x53427284590e21 0x18dc320865b0c86 0x29720a6c0230002 0x8fc10684b70102) (w 0x121c14185e50296 0x8c32087df098e 0x2060a686cb0002 0x2043b284590ef1)) (q (w 0x20601186370c86 0x190404084e30dad 0x154a011c0010046 0x17bc36940818362) (w 0x426386cb0dae 0x190c08b877a829b 0x1344265814d0c82 0x287401185ff0002)))) (q (q (q (w 0x17e442540238046 0x5360b584c0822f 0x13240adc23f140d 0x17ba0b5c1e70296) (w 0x132411f41b189ea 0x136018804c8537 0x83207dc14301f5 0x13443b644a383de)) (q (w 0x24f40e744c98ede 0x8e01186c88a87 0x14fc4b9851d0809 0x60c41a865c880b) (w 0x16840b045ed8bba 0x17be150895a82c3 0x1cdc26d803b0e65 0x196e28e81828c03))) (q (q (w 0x24422a0c541139d 0xff430a44cf899e 0x94c12d43fd8bee 0x96e554861084a7) (w 0x22ba32ec5531099 0x17e418046618562 0x1484208860c8603 0x184418083a48823)) (q (w 0x14862e0865c8603 0x542306c3cd0c21 0xc6453441518a9a 0x19761d9887e8633) (w 0x29fa332c5e30efd 0x13d42484667875e 0x19a631e88868923 0x207a335c5d10f59)))))))) (q (q (q (q (q (q (q (w 0x170c15446798b62 0x129e2e584a68553 0x150233dc5e51265 0x170c208454189de) (w 0x19f62de8a188823 0x299a33fc5db1211 0x16f443046838bc2 0x50608381408d17)) (q (w 0xb32347c5bd12cd 0x10ac41442cd8c66 0xc062e183008d2b 0xb6a351c5bb107d) (w 0x19042b542db8b9a 0x1aa62eb8a9c8ad7 0x952185c5bf0615 0x17644cc42558c6e))) (q (q (w 0xb840a285268d57 0xe4c18a829d05c6 0x66c09981e90306 0xe5c24f8851000a) (w 0x8042d286150b56 0x26c0fe85c7081e 0x7f6266867e83d3 0x4e20aec10102b9)) (q (w 0x9e4444413989b6 0xe942fc865a853b 0xae417542e18c22 0x8d621b823485c7) (w 0xc563078a4304e1 0x1b52078c0f10d81 0x1b1224fc6c509b2 0x110c23d44cd8cbe)))) (q (q (q (w 0x28c011465b87ea 0x101631984048cbf 0x19fe03083290bd9 0x1abe3b984cb0ef1) (w 0x8a35bc4230741 0x1b6a011c6c7041e 0xf2417e4405880a 0x1fec16689730666)) (q (w 0x1abc4e289350c66 0x171c0f384050912 0x3b607686c2859b 0x1b521e4c5c707dd) (w 0x21f7c6d30996 0xb36011865f059a 0x1b42202c3590fed 0x197c01d82cd08b2))) (q (q (w 0x18341c144598046 0xda44ad82a1118e 0x18fc2e385b50baa 0x79c503822f08b2) (w 0x183632f80230296 0xa8404181470791 0x8c2f2895b0c1a 0x60a0a3c2cd0cbe)) (q (w 0xfba166c5c711d2 0xaa20a3c001028e 0x18fc0a3812302c2 0x51e32f802308b2) (w 0x1f7a0b0c89d0991 0x17b20a3c001028e 0x1f8c50385a903da 0x6dc04242a98296))))) (q (q (q (q (w 0x51c01d865e810b 0x13443a140238046 0x102c17e41478e8a 0xdcc3ea41b787f2) (w 0x91c2e043c98126 0x108c19386da88b3 0x91413544c98832 0x230435c426b81ca)) (q (w 0x39413586c301d6 0x17b620783a484d7 0xa5c421801f0721 0x14c04c80d88c1b) (w 0x121c275880480a7 0x22c421b897a8c67 0x297c0cd81348cbf 0xd4c17846dd82e2))) (q (q (w 0x7742b5857c8dd3 0x14b453d87e08ddf 0x108c35b85890c36 0x16c08e89d88d6f) (w 0x16e05680a90016 0x2372042c08514dd 0x281a37bc42d06da 0x14b411784c50b52)) (q (w 0xe7c4d6824b0542 0x10dc1cfc5e50742 0x52c11683a18d86 0xe6c12a86db0baa) (w 0x1b44264839e8dff 0x1b6c2ea814b0dfe 0xbf237fc39b04aa 0x3d44b8865b1136)))) (q (q (q (w 0x196e32184610d86 0xbf2382c3b513cd 0x1a1414242938526 0xe7e2ec839e8d0b) (w 0x79436486ff0415 0x1ae02e806a8dff 0x116229ec6710a79 0x27f44aa44598bc2)) (q (w 0x171428a828d09ea 0xfe41b8838e8e0f 0xfe43d047118b8a 0x9cc48b427f84fe) (w 0x1784123827e84e7 0x9fe23085c50736 0x1c4e2ce85ab0419 0x27743d083f905f9))) (q (q (w 0x1c7e12685c50f26 0x1c943d3840b0cc1 0x46c0ff46618e3e 0xc2fb82928e3f) (w 0x168c1c7400392ea 0x246446481328e43 0x9344ee472783ce 0x1842a481828e83)) (q (w 0x14542d085f90506 0x7f4365406189ee 0x1341ea42838daa 0x3ec0a184fb09fe) (w 0x5f40ee822d1256 0x10043d286da809b 0x17142fb861087ab 0x1ea436d44ff8802)))))) (q (q (q (q (q (w 0x18603080028a93 0x51a2fcca3110d9 0xd2c23b4147942e 0x1d0e03c809e8697) (w 0x169438f8527137d 0x1d162e284010c22 0x27fa3a4c5570af1 0x171414982cf13e6)) (q (w 0x104417e42938802 0xb3650482cc859f 0x1cea13fc66104fd 0x1b02208c5ff1206) (w 0x6ba330c46701ce 0x1c6a0d7c46701ca 0x1564317841104fe 0x151c52782cc84ff))) (q (q (w 0x1f8c4b982b10b82 0x1e4c49a85e10ff6 0xe6c13f81f10822 0xac6072898484ff) (w 0x119c1e6883d0415 0x9fc21186c90562 0x564491427f8da2 0x9fa0acc5b3099e)) (q (w 0x17143da427f8146 0x231409481828563 0x1cec49e85431232 0xac639485150562) (w 0xac421189931309 0xf3428a85c50f6a 0x9fc364862f0f7e 0x56213fc6d10146)))) (q (q (q (w 0x1bd20acc9950a5e 0x394073826d049a 0x1aec07e8062849b 0x109419a83450dea) (w 0x674126846708d6 0xf340db8527032e 0x1ed43d086df062e 0x93638b85c51352)) (q (w 0x21dc38a883d0dfd 0x1c5c2e286110bd2 0xe6c12688590e32 0x1aec43c86f48563) (w 0x119c36f80ef01ce 0x216415883cd081e 0x9361cd870b049a 0x1e84317883d0e51))) (q (q (w 0x17d418a42b18b8a 0x1c22166c0e50b8a 0xd1407386bf10f2 0x1194166877d0de6) (w 0x18bc0de42cd88ce 0xf342ff82cd0832 0x6f6158840b081e 0x17fc0de81f11571)) (q (w 0x1af403186f8837b 0x39407780e7066a 0x23aa031c46708ca 0xbf40318419084a) (w 0x103c1fc81970dc2 0xc5c293819d079a 0x1cec2fa87b50c22 0x1aca031c5c5037a))))) (q (q (q (q (w 0x175430d862f0dfe 0x171430885e90846 0x6f613f8063107a 0x1c92158ca610a4d) (w 0x124c08882ff0d56 0x1aaa088c24b092a 0x614088876f067a 0x161c30785030a4e)) (q (w 0x187c46d824b0bd2 0x119407286530846 0x108c2ea88a508ce 0x1b0407786b88223) (w 0x102c0d7811081df 0x193c2e281bd079a 0x9fc0318423049a 0x2ae2031c0a30d92))) (q (q (w 0x167a088c5ff0c5e 0x15ea0d7c8770b12 0x281a0dec8770b12 0x251c12d424d82a6) (w 0x8fc12686d50a5e 0x24640f3800b0252 0x82c21e8095013a 0x17142ff862f0dae)) (q (w 0x108c031827f0baa 0x1c8430840638222 0x9ac03141118b8a 0x18e36880a30d92) (w 0x119212dca5307e1 0x92213fc33d07c2 0x562166c5310556 0x1bfc36a852f117e)))) (q (q (q (w 0x1714360840f03d2 0x190436441598baa 0x18e051846100c6 0x8bc532824b0d55) (w 0x6bc36a827f049a 0x7ec04a81850016 0x24643938159003e 0x1b4c55c843d0dae)) (q (w 0x18bc2e285ff0416 0x56603186c50146 0x158208cc5ff0231 0xc401b82eb066a) (w 0x7ee2978503093a 0x57e0f3859902bd 0x1b0a0fdc1fb144d 0x57c0fd80e7015a))) (q (q (w 0x1b540de86cb051a 0x2c094823f049a 0x2540f389190d82 0x10f436b81e9013a) (w 0x56410586c91572 0x46403185c50bfe 0x18c331862f0146 0x19044f240638d8a)) (q (w 0xcb433b80028233 0x77408c8575066a 0xe28a84f70c82 0xb54168800f0509) (w 0x18c1cd82548233 0x1fcc07d41298d92 0x19040ee84fb05c2 0x1b5a001c5c50006))))))) (q (q (q (q (q (q (w 0x1b2c00180fb835e 0x119c19a83cd0c2e 0x7c437f86d508d2 0x4a436d86c90992) (w 0x1fe436b400380c6 0xc430b81af0d96 0x25436a800b0292 0x1b1c52d816b0d6a)) (q (w 0x4a436d86c90992 0x261407d415980c6 0xc37f80e50daa 0x4a436d815903e2) (w 0xbaa001c6c90992 0xa07dc4f9051a 0x25fc4e24129841e 0x281a0acc5c50912))) (q (q (w 0x56408d814b0fc6 0x18c2e2803b1066 0x81c361415983ce 0x17540afc6b50cbe) (w 0x56436d80630006 0xa094c1290d8e 0x2b43e4400383ca 0x1b0c00186b500ee)) (q (w 0x18c2ff8129084a 0x18e14d813c8007 0x1de36a84d10dad 0x4a639a84cb0e65) (w 0x1b2a09ec6410361 0x1cd20acc6d509ae 0x195a0b5c73709a2 0x21b20d8c659047a)))) (q (q (q (w 0x1b420f4c52f054e 0xdc405d41fb8006 0xbc401982e68177 0x82e53e81fa8067) (w 0x69c3368113092d 0x17c425c88ef055a 0x14bc21b80a71116 0x69e24185b30baa)) (q (w 0x1714170839b0099 0xc56280630802 0x1360fd820b0d92 0x55c2ea82cd034d) (w 0xed432d86d70da6 0x4420d3c6350db6 0x69c3638745050e 0x1b6c2978283076a))) (q (q (w 0x1b5c36486430c6a 0x100402681610da6 0x4fa026c20b03f6 0x4462b081a10a0e) (w 0x79209fc63f07a9 0x82c09f85d502be 0x152209fc1fb009a 0x69e0fd84010b8a)) (q (w 0x19b424b81130d8d 0x55c118823302be 0x70c516899482bf 0x106423c80ff0d72) (w 0x57c43884b90bd2 0xab43618111066a 0xb3444582350be2 0x55c2ea85c5014e))))) (q (q (q (q (w 0x14bc24185b30802 0x1b5c2978283076a 0x82c09f81a70da6 0x1361f781fb009a) (w 0x3fe1a6835505f9 0x2b1420080610545 0x1b0c21b81ae80c3 0x69c36486d7045a)) (q (w 0x82c02681fb00c2 0x1b1a001c20f0006 0x82c00180618076 0x1bfc001c6d5009a) (w 0xe82088c7f7009b 0x274005814b015a 0x17540d38111012a 0xe105804d0006))) (q (q (w 0x1360a585e51501 0x1232088c17b0ce5 0x9e440a413f8fce 0xecc1d6415f89ba) (w 0xca40c1417b888e 0x17ec2fe867b097a 0x14fc0938a790b42 0x5ea0d3c2470c76)) (q (w 0x5ee2f387ef0b46 0xeb20e1c09d1165 0x29aa0fdc36f075e 0x33c012420b8656) (w 0x2c0bf819d0336 0x270c29382d905be 0xe942c785c3075a 0x33e03f80df0c22)))) (q (q (q (w 0x8c0cdc0030d99 0xfd406f847a833b 0x37c3f486ce81bf 0x8c36740df833a) (w 0xd6c067847a833b 0x6741ba87e908ee 0x33e1fa85f705f2 0x2a1a116c9c3058d)) (q (w 0xeb2119c6110b1e 0x9e411985e31226 0x1b3c369837509be 0x11dc19a82fb0d96) (w 0x17dc15180cf0046 0x170c293423387ea 0x30c30883a502fe 0x4140ce87e900fe))) (q (q (w 0xbec067823306c6 0x11ec23b85f705f2 0x1b32067c0df07ea 0x1a2067c0cf09fe) (w 0x297c53e406980ca 0x5fc03f80c281bf 0xe942b585c30a4e 0x9447841058c22)) (q (w 0x18442e182990262 0xbe4061817f00b2 0x1c027807f0bee 0x1fa449585f70fa2) (w 0xfd406783b3075e 0x13e321827d087e 0x73c28e823f04d9 0x90c002806880b3)))))) (q (q (q (q (q (w 0x15446b80a5002a 0xd8c38682b10a4e 0x2fc30885c300b2 0x2bc02780bd0812) (w 0x17dc3e882f905f6 0x33c1d983af0fd2 0x10fc1fa864308fa 0x41c0828a7c809f)) (q (w 0x190c3f4804f0202 0x13e1fa85f705f2 0x16636780230d99 0x163c54240698b8a) (w 0xfd4034861080ff 0x13e02786430bee 0x58a034c2b50759 0xdbc1d78667013e))) (q (q (w 0x2fe222834a814b 0xa4c22280ab13e1 0x179c1b783af0cce 0x66c02786430d9e) (w 0x4160cd86ce819f 0x190c03183130e89 0x93c05580a48263 0x33c08285850262)) (q (w 0x2963668a7d0c86 0x1ee2067c2791141 0x1b4a082c261022e 0x11c29186cb019e) (w 0x5bc263819f0072 0x1b5c08e8a5f0026 0x474009819f0ad6 0x1ae4134823f0412)))) (q (q (q (w 0x9f406281051256 0x2ac058800b0c86 0x32412e8217014a 0xe602785ff00ce) (w 0xe601c819d0149 0x13e22283b300d1 0x25ba033c239004d 0x29f2034c3b3088a)) (q (w 0x15fc30540398072 0x14d431040a58c12 0xfec05d40cf884e 0x416269898c8177) (w 0x45e2cb85ab13c1 0x6f2098c0010e5d 0x7b40e741638846 0x85e08e816e833b))) (q (q (w 0x213a119c0790165 0x1d2a11ac36d085a 0x59a12ac0230006 0x157c08c4167860a) (w 0x1e8c21d42618a0a 0x9f619187c284db 0x226213fc33f146d 0x16041c1428387fe)) (q (w 0x44608881c4850b 0x71613a850b0f19 0x9d625982af0961 0x20e2149c3d112a1) (w 0x1e0a14cc3db0b62 0xa1214dc3e90b02 0xf3c19c42858b6a 0x7161f281c48547))))) (q (q (q (q (w 0x9d2156c5eb10a9 0xe3a13ac6930d1a 0x79c4dc42af8b9a 0xb3613c84348563) (w 0x87c11580750f85 0x140216cc3eb07ae 0xbe626284bd0296 0xbfe19f841b08c9)) (q (w 0x17ec2fe867f1419 0x274c29f84f10b42 0x16241d143138c72 0x17344cd43158b06) (w 0xca60a4816e862f 0x181219cc35705d5 0xd2e338845f0456 0xd8e2c4857f1055))) (q (q (w 0xdd60f3803508e9 0x19e453182d90d49 0x234216cc5050bd6 0x1eac1c043a187d2) (w 0xf7c23543cf8b7e 0xa342ca43d58676 0xccc1d643e192aa 0xbf2199c5e3097a)) (q (w 0x21f21f8c40d07f6 0x254a1fac5e30582 0x19143e544018b9a 0x104624386a68813) (w 0x5c2200c3730801 0xfec1c9441b83ba 0x7c03e800a886b 0x10ee31c891480fb)))) (q (q (q (w 0x105223ec51f0985 0xd92246c2f705f6 0xc7413a43658656 0x1404f4275919e) (w 0x26540c389c6863b 0x9a20c3c5b30a12 0x9a2040c6290102 0xd8c451419d833a)) (q (w 0x125e1aa897886c7 0xb1a24ec51715a1 0xbf2163c96313ea 0x3ac23544b98cba) (w 0x130e28c8ad0897b 0x23ca050c52f0141 0x19042a144c58906 0x4600883a88993))) (q (q (w 0x18dc2ef85af0b81 0x13ac0da84c08753 0x15542f182bb090e 0x238c13a44cf8aa2) (w 0x134e08188c084eb 0x260a22ec2f708b9 0xa415941df83be 0x19aa014c2d105ae)) (q (w 0x22b410a860303c6 0x155a0f1c5eb08e6 0xace2bb857d0c76 0x3ee02182b901f5) (w 0xa341b98093072d 0x107c3e142d18b92 0x1f0c111823a85af 0x187c3d681ab0be6)))))))))) (q (q (w 0x88e34886810bd6 0xf2a004c0090639 0x2a2a03dc38f00f6 0x17ec313423b8b62) (w 0x172414b891c863b 0x107e19b8428872f 0xa72214c7c50d05 0xa7613c85050caa)) (q (w 0x840bb85690949 0x4844e884f7002a 0x18c42d2820c89d7 0x163c49844ff8bc2) (w 0x16e414945018b26 0x179415f8aba8527 0xdde1bb87fe8a13 0x149e2e580790fad))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,6980034645),(1,16980287575),(3,116560313417877),(4,98966516703367),(8,30226466255621554296102933),(9,792726454290980997),(14,792726454291046533),(17,16979255381),(19,4686022498755535159343),(20,807168341448901064183173947460),(21,53199193144132843315757192),(25,8560262142083443753095),(28,16980385985),(29,15369412777),(30,1843241),(38,127006345175209),(39,9076811512392852299977),(40,1144037465621446814),(41,8117526747124300128389),(44,16980295892),(45,8560329686729857687688),(48,15369314356),(49,1139543209829376169),(51,4686022498755535036447),(52,9445746393866841956512),(53,62870046294216368882516103),(58,38387896309805347112812591),(59,16108011625),(61,41543324325933788479261859339272626310),(62,98417364869254),(63,16443228326),(64,5192928283521803777459651633225918),(66,9372026980363983642793),(67,9003096601389706879145),(68,1153027618821628061),(70,92919940628581),(71,1085493417432424617),(80,122106193817084351612461100),(81,1376321),(82,68726725247036),(83,572019281996062790),(91,135255165485222),(93,1148538315798208669),(94,9224371956933029240979),(95,77379554481080116186833097),(102,563009332753956893),(103,572019281593229374),(109,1572917),(111,1044958820420599941),(116,10671505540),(118,711622073613213761),(119,85771571437601),(120,85768417058849),(122,106113677393950),(125,69218862422775455957721223),(127,132505782591689),(130,4169428079254102941764),(136,19344953156848290564997136),(139,972894631259168916),(140,802216581217963559589350285382),(147,1148550411634352305),(148,1035953271506542656),(149,8707908163811694452869),(152,963875880353570880),(156,6678387956154769383516),(157,35667370430758767548555305),(158,1139543212245459137),(159,21103888044655015485447982483543195679),(160,132506252222621),(162,8892375574860163776647),(163,131956832010345),(166,628947897750361596845895303334),(167,76775681952659249403863214),(168,1148545463832322223),(172,15436677225),(173,1040437628741451942),(174,1085491218207809695),(175,4612194980717128228937),(176,131956832239721),(177,4685981958111478079561),(178,562996688168853533),(179,468425493705203782),(180,1040457421158785193),(181,1080990367291875392),(188,5192893616968946841751801333088320),(189,9408852905719020175553),(195,572019281996062765),(196,27203708975711765798461486),(198,5111761501465224958596606862622853),(199,140202833617053),(200,11007066164),(204,19608222563472465689554106493138509868),(205,16979255380),(206,1153054008711561395),(208,508963937866604583),(209,572024230804594735),(210,4353900032388327940143),(211,9408947495606926762177),(212,572019281391935567),(214,1035925232349929606),(215,572019281996005463),(216,8560329687829369372808),(217,140750441799847),(219,139103053717710),(222,4685981958111276752969),(223,32945590042491546430193692),(224,348489191385925354324619846342153684394153),(225,1031441424804364421),(226,4612208498112274735177),(231,132504104681649),(239,9445818439365110767761),(241,314474553190417561033506193436),(242,1474625),(244,4685981958661636546633),(250,9408965512751395758175),(253,9076811516241478590662),(254,495452590638293065),(258,1153061707843117231),(259,1302660),(261,552186547153396171486105084037),(267,6494033129601170997381),(269,10671530116),(273,2576175540340363560794296261517342),(278,4990042282019735149658621567631559),(281,117658348593286),(282,572013783632502857),(285,69827377856572),(287,12953575596),(288,140200686117036),(292,4353927054535982620742),(293,69825297276990),(294,127006345150599),(295,1153045212618367133),(296,1148550411634155656),(297,140200551743647),(298,139103254085719),(299,563007134804353069),(301,37480131907821365579317276),(303,92919940923524),(304,53836269410296945255788731606604759089),(309,140750441160737),(310,29017724957496355706208286),(313,7268539641978946379877),(314,1416257952161458015483272838853696450225307680),(317,4706088545150464936051577227116678),(318,28715308972093318854197292),(319,4612194978516493926429),(320,14315051745353585434628),(321,77379554463064067738771616),(322,563000536660934676),(329,563009333828001883),(332,563009333559468052),(333,562996686692261908),(334,309520072839546483521494786068),(335,125359158239381),(337,123314603001752581273026591),(338,4353940564784773193801),(340,1148545463831855273),(342,572025879736918108),(343,8117540287063797563573),(344,9408965511654300860597),(345,4888645092304779248445423617441966),(354,77077839584549018143350918),(355,5172623584951930333818784113606856),(358,309517654655852341341196984373),(359,77380587633863379769737373),(360,8449599694788474675347),(361,140203907596481),(363,240189082487614001732624154655),(364,38388006990269789101662237),(365,66498779337646440900370566),(368,9445872510601608790190),(369,70125372315538792245166215),(374,178676679950412),(375,8855473099851636269140),(378,224306412503116),(380,609139043659274608960014450886),(383,4169401060405856100425),(384,1153060608197492910),(387,98966516178965),(388,77380144848953015792959657),(389,3837377684775725842509),(393,9408924972110761935017),(394,8255103046),(395,8117553797861740028052),(396,130302598054029),(398,633902378211994207992644591822),(403,140204712902849),(404,792726454156722311),(407,1035950524204638342),(409,574474002033400409435856822470),(412,70125261608051102956265608),(417,99516339626118),(419,6815166954715201037145109479039009),(420,33853465129440271045066768),(421,67959316887796713064781268194364342301),(428,99515802632220),(433,4612172462718655832137),(434,8855446084306689687696),(442,140200686035079),(443,74357940935342691024519315),(447,869299193499590801),(450,309520072839564499570345607236),(451,14429503620),(456,990910679573102740),(459,8449599695888791535749),(460,9261364524272049627284),(463,1040422781911285847),(464,6678284360167321051165),(466,140754468831452),(468,9408979014206107541697),(475,596757225082641086838088171656),(476,4612109407376003186714),(479,77380144857960215047700649),(480,9408924972109151125673),(484,1139529467276009619),(487,31435797966661147733557284),(490,563003284903239712),(492,436895898468458528),(496,4706086069875033720009534223843460),(499,604184865318429938479321612437),(503,15436906601),(504,121510330744989),(506,8523409190731657134287),(507,66497598579374392717058196),(510,1139544861982810269),(512,972894630655205523),(514,139100368715804),(515,1013431426824650909),(516,1085491218207981737),(520,1044962122512515238),(521,633901773675279406685503455388),(525,8892375584755768672420),(527,436892599463444511),(532,9408965510004764786860),(538,73752555643291296035217556),(541,77077913376038260135559344),(542,9933127732),(556,1153061709319626945),(557,572025879535558743),(558,1144037465621373086),(559,37783101318059662709833774),(568,8117409653534122811540),(569,69827377741886),(570,140200686010534),(574,77380144830927622167199917),(578,222108194734179),(582,1135030266232430748),(584,1085493418036633764),(587,77380144830940816575373488),(588,127006345150633),(590,9003096602489420095684),(591,15436415081),(593,135252682260627),(594,1062977070777794724),(595,8560320698774204096645),(597,1071984270166614182),(599,13355860100),(602,1761412),(603,9482734445509794406566),(604,8523409190181297291465),(605,1076477972109123721),(606,436899746758778897),(609,9003096602489420021933),(610,563012082741321796),(612,1139543212245393585),(614,15302197353),(615,76775645059170552631640265),(617,140750441652369),(629,8892407129745174896773),(639,1148548761762906278),(640,9408942992007232037030),(644,1044962122311213191),(649,85770296336469),(653,250091091644622525645818544165),(656,633902378470275652120437309614),(659,15369412755),(665,572022030506639422),(669,140750441808044),(670,33854018585804027250196524),(672,9076883578784056991945),(704,68725651431484),(714,70126147096801536703266948),(727,1148557008569901247),(743,77380329289354562200027304),(758,1153060608667197597),(759,13355376725),(761,572022030170824763),(764,633902376145346312360340152390),(768,8855301946026184482880),(774,70126147164368727669645445),(777,9408812373322977894601),(779,56631157776457),(784,69826371108926),(785,14295670941),(790,1153061708313116862),(791,1376309),(793,1040457422299799716),(807,131956697530473),(808,563017029335293981),(816,702614874492731423),(818,1071983720276877513),(819,1139534415213011077),(820,9408965512753745240223),(821,69827377872990),(822,2140029502325107515398),(823,222105241501740),(824,224854020571180),(826,213861052039244),(828,69827377856604),(830,563017029805056045),(833,1148555359906676908),(834,14315123807345938309124),(835,3252549),(836,157909629654286698483545790378371950616637),(837,563017031214342189),(838,3252551),(839,563017030878896181),(840,222657145061452),(841,217709342736460),(842,572019281592836113),(843,3318097),(844,572019281996062758),(845,9335043411426850447508),(846,8892362091552025682056),(848,68725584339004),(849,563003285440069692),(850,563017031214735420),(851,1044962122311188646),(852,4685981958661636603942),(854,33854018585810625662386222),(855,1144040764491153513),(856,563003286044188704),(858,117110136447109),(859,70126220681077910997311575),(878,71637415128336662732808358),(884,70125999545371894375547016),(887,77380587593332631719649449),(891,572007736318550042),(893,7822131125819338842196),(894,1144031963700273247),(898,8449622216635707891860),(899,76473450452711899523522708),(904,1139531116745236676),(905,14161526950),(910,1026930678283706420),(911,1098977826827509929),(913,1080989266974941236),(928,9445881516149314166943),(929,98966516703364),(932,5192925804921273132636621099106478),(936,1080989269122424916),(961,562996688168656916),(963,99517144998021),(964,572025880072405054),(971,572025879938170940),(973,73752444949314405024301189),(974,7969952822025367494789),(976,1148557009576755393),(982,572025880072536158),(984,454914145604149268),(985,1139528917520589001),(987,69827377872958),(988,106115355779241),(989,7969952819276588228756),(991,1153060609002873052),(992,137997232881726),(993,3320765255823988736044),(995,134154714259603),(997,1153054008711561385),(998,968384434159108228),(1003,16376045716),(1004,8560262140434176327816),(1005,572025879736934494),(1006,7969952819276588228755),(1007,16107995241),(1009,17114325164),(1010,1013431426489131209),(1014,1144045712428294318),(1015,1148555359034204353),(1016,572025878662783005),(1019,16980025492),(1020,8892235973167320187016),(1022,117110136283270),(1024,995364245313847356),(1026,8560320698775009566884),(1027,10000318596),(1028,86867928686625),(1029,9445881522749001547998),(1030,623995533130310267332200071364),(1032,905316443633033350),(1033,572010484829143110),(1035,9224471042172615540923),(1037,1204254),(1041,140204578291884),(1042,4612235521361185349677),(1048,4612235521359776161861),(1049,16376045732),(1051,134155788001453),(1054,9445872501804106162344),(1056,9408947493954839863391),(1057,8560320698775009263749),(1058,106114684551327),(1059,436900846605959197),(1060,122606351818844),(1061,137451705688218),(1066,563017031214735452),(1067,8449599696438547423365),(1069,9224480056518695886995),(1070,1040437078246555688),(1071,572010484694507549),(1073,9002984003701568995476),(1074,572025877991792671),(1076,572025877991768095),(1077,4353927054535982473286),(1081,1135039062794535017),(1083,572024230469492830),(1084,140750441668753),(1085,12147826821),(1088,74357239914028594582069446),(1089,16845807764),(1090,77380661420849018577494191),(1094,1099003665954807976),(1095,131956697014313),(1097,38387490413869084560539692),(1098,436900846605951005),(1099,563003286043746333),(1103,8523251537251001966679),(1108,127006345150639),(1109,8818075149170713051206),(1110,69827377725500),(1113,1031423832416747653),(1114,135255970693295),(1115,896281203341713490),(1116,105011884302430),(1117,4612235521360380002349),(1121,332152148205239737023341769194789487059014),(1124,134152566751365),(1125,860257356205449247),(1126,4612172464368527310884),(1130,140203907358880),(1132,106114684551231),(1133,572022030372397118),(1138,1148557007630377119),(1142,9408924951216752165023),(1143,572022030170808351),(1146,572025879736918076),(1147,9298240000218438697120),(1149,563013732344258651),(1152,9408965508355497582782),(1153,106111328813108),(1155,1040453574143418569),(1158,117110136520861),(1164,16980025508),(1165,9408924972111030313161),(1166,9003002018100078477460),(1167,631425591586592153365460287678),(1170,572025878662856735),(1171,572022031244574779),(1172,5111771402567281864138860839272596),(1174,33853944789827131569438764),(1179,140750441808031),(1180,9408947493957323702462),(1181,522468140417458244),(1184,4686035998004109107229),(1185,563003286044024861),(1186,4612194982366664065072),(1187,121502545199136),(1188,981902929958609095),(1189,35062833733974060490694733),(1190,968391031363379333),(1191,70125667467949770584162437),(1194,8449581680390569533588),(1195,7969930299079227113607),(1196,8117490718327281189009),(1198,53198639737299335484866695),(1199,15089670863666976956420),(1201,1148538315999994054),(1202,42374132388109497791028127430919815206),(1204,73752777004220180550238404),(1205,14966915271),(1206,119859250970779),(1211,140204712665248),(1214,8744279165676485886020),(1218,139104395731104),(1219,508960090515644448),(1220,1153061705292808352),(1224,436900847075713041),(1227,1067422938259316784),(1231,4685981954811332124701),(1232,436896997979717663),(1234,572025878461734974),(1235,9076834016644946051240),(1237,9445872506193897570336),(1240,77380661434358718149410989),(1241,1031445275377049801),(1246,8449622216635707965641),(1248,77380144848956865694474416),(1249,9076798002144061571207),(1251,4280153591239049781284),(1252,75566940623003906559590578),(1253,9003002018649834406021),(1254,8117540287063193264261),(1256,125906229469332),(1258,8781695141208057897161),(1259,9445881514501254799550),(1261,72846340893922941463986312),(1264,9002984002601856114836),(1265,572025879736934462),(1268,9003002018649833898131),(1270,8449581680389965119635),(1275,77380661380308926490812592),(1276,4990042282019735149658621567631494),(1277,4612208489316181753924),(1281,1144046262788145329),(1282,8449599694789079015572),(1283,127006345150630),(1284,1153060609002799277),(1285,591805464962424588981524570308),(1288,1139543212715376833),(1290,123709689569481),(1293,140754468831459),(1295,1107991623152033961),(1298,69824827506719),(1300,1031442526463664276),(1303,8560104498502420471974),(1308,8560081978854747472005),(1309,135252682432678),(1310,436899746758762513),(1312,117661570236615),(1316,563003284634443793),(1317,1022438075987951764),(1318,53332622811168),(1320,240187571441019956135555612716),(1323,8892402627796626940069),(1324,4169459613798484222000),(1325,16979755060),(1329,38387896309805347112812623),(1334,66498890031625530464845957),(1336,572025878663061566),(1342,1843368),(1345,4280113054993776877613),(1348,563013732344225877),(1350,2576175538225075449395465706487852),(1351,572010485164728400),(1352,572013784035156041),(1353,563013732343963701),(1354,37783433390990833404936269),(1355,1819524072808636460),(1356,563017029469773901),(1357,4538430527368699109414),(1359,4353900032388126728239),(1361,4686036009552672604239),(1369,72846304040972138493558980),(1372,69277554573364),(1373,9076843046387410583687),(1374,1148550411634647238)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2754684,get4 s2754684 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2754684 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4b425383e71165 0x54c00543e78b96 0x17941f384af0982 0x14fe29381e7090e) (w 0x54e0a980370d4d 0x2a2a1c8430015 0x121c0a98543025a 0x2aea0a9c53f0a4e)) (q (w 0x1b5a161c5e50586 0x1d72274c15309d2 0x13b405145278002 0x172c3eb415382a6) (w 0x172c41b823e8a7f 0x28e05186c88a87 0x9360f385430499 0x93403c88c90015))) (q (q (w 0x9362e581e70a7e 0x14fe1f482250509 0x54e0a9824d0d91 0x22126c7e31475) (w 0xdc41ca838f07f6 0xdac1e983b8872b 0x172414684c286d7 0xa1c1aa82f08987)) (q (w 0x6fe10a81be8a8f 0x29422a4c5c91391 0x2934233846907a2 0x161c45586308aa3) (w 0x6ac3d645558bd2 0x2e40714557934a 0x38e31b84588173 0x1f1a22cc63b0e81)))) (q (q (q (w 0xecc05f455f8b9a 0x15a62de8a92817f 0x2a2224bc4f5092d 0x1904170456b8b76) (w 0x69e2f081a685c3 0xf3a199c2c10665 0x190437743cf84f2 0x15ee21286608aef)) (q (w 0x1ada17cc5e505f1 0x136c16c457f8bb2 0x9862ae826085b3 0x157636d88650d85) (w 0x8c36c84490896 0xb2412887de8897 0x1f6417880370512 0xf041f74251898e))) (q (q (w 0xb7616e82890fbe 0x1e410085010fbd 0xb9c164814b02d2 0x10c023800b05ba) (w 0x110417e835304a2 0x7940f38a7d098e 0x5a443286da82d3 0x1b6422580010736)) (q (w 0x219436c41698046 0x124403b42518046 0xaa216ec1530246 0x1f7c1f7843b03aa) (w 0x1b6c22082fd05ba 0x131c0b4846d04a2 0x7942258a7d0002 0xfbc070804c82d3))))) (q (q (q (q (w 0x1b0c22182fd05ba 0x112c53e800102d2 0x13a436940e183ca 0x135c27184df0daa) (w 0x79407081698d96 0x5a40f240e18002 0x1c0c265870082d3 0x1ddc26587708553)) (q (w 0xd4e01d8a7c85bb 0x204402d43c183ca 0x1b0c21dc0a9015a 0xc4c02686db04a2) (w 0x7941e087df07de 0x426380e102d2 0x46c20d40e194fa 0xb74204814b047e))) (q (q (w 0x28ba0b4c4c710e6 0x13411e823f0f72 0x232c15442518296 0x9440b0815d0812) (w 0x29f4263802302d2 0x1be20aec3530002 0x8bc39588690876 0x4a4399804d09be)) (q (w 0x8c1a9815d0e72 0x3840008a7d098e 0x1684047868282bb 0x22cc1f3802109d6) (w 0x134005816b0252 0x113412c80a9015a 0x2742010c1e7098e 0x83409481490466)))) (q (q (q (w 0x5a62f081e7009a 0x5e2154c1d50c01 0x4a431c84d70a32 0x5c442e816b0e6a) (w 0x5a43f1811b0552 0xf4263873b0042 0x150c357402194fa 0x842638251048e)) (q (w 0xe6c1bc80e102ba 0x582094ca7d0002 0x4a4128803b0812 0xde41cd815d0042) (w 0x38453e8001098e 0xc1c3c186c08043 0x8c36c86db031e 0x1b02094c02106d2))) (q (q (w 0x1dc0a0815d82ca 0xda401186c70db2 0x1b620b2c0010042 0x93c363815d82ba) (w 0x29f401083690046 0x2c0f7849882d3 0x5d406f80850062 0x17940b484b70c8a)) (q (w 0x426381650296 0x216094861914fa 0x19140ee86dd0af9 0x131c38e872306b6) (w 0x5043ef40df94fa 0x2140a580df02ba 0x29f41b4802302ca 0x38436480210002)))))) (q (q (q (q (q (w 0xe0400883828043 0x216144849c8023 0x1a842b586891275 0x16d41b482f307a6) (w 0x386281823a81bf 0x4a636d89f705f9 0x15ac06f848f1275 0x37e2da800107a6)) (q (w 0x117c1a583ed0cf1 0x1a7c17a85eb0b62 0xcec1ec415d8cea 0x6042a9868282cb) (w 0x8fc106416982fe 0x1cb4010872e82d7 0x156c190853c82f3 0x19ac23288930356))) (q (q (w 0x111c4e1417f88e6 0x24c4f4424f8bbe 0x8c001874e8553 0xc9433542dd8eb6) (w 0xc7c33542f38646 0x21c0c143078642 0x2682043c5a903da 0x1ac2189c34501d6)) (q (w 0x100c4e6431f8846 0xdc41f989bc8643 0xc960238a388647 0xce219dc12502ed) (w 0xf941a443398512 0x52c0d8434987a6 0x8fc3dc82168363 0x2a0c11d4217847a)))) (q (q (q (w 0x32c0f1434b8a22 0xf4437b8467115a 0x108c2ab40cb8846 0xe061a284bc86a7) (w 0x7d623281f50ac9 0x2a8a140c6750501 0xa541c843c18bb2 0xf4e023894e852b)) (q (w 0x169c2ca80171009 0x154c411863087b3 0x19e40df860687cf 0x21a0dfc5eb0b62) (w 0x162c24a40878b2e 0x60c411881687db 0x119418186028813 0x11c19d430387be))) (q (q (w 0xc7617d831c8677 0x15842b2818b0221 0x132444681ce8223 0x20f20c5c1dd0b8e) (w 0xd6c0e0443b8f7e 0xc1618288308383 0x18aa221c0030db1 0x1d4a225c5dd0bf6)) (q (w 0xffc14a444d87ba 0x11b644186c688bf 0xc7224cc18b04e1 0x24c005431d889e) (w 0x1e6a25bc099093b 0x53c2ba44bd8132 0x2f43e6414f8afa 0x11ea05ec5fb089e))))) (q (q (q (q (w 0xb9a201c1070806 0x208c10c42b98572 0x2a10cc1830482 0x9440b044e983de) (w 0x6c2275c4c70c9e 0xc94295450189e6 0x13ec4e0833b07a6 0xd6c3228a7d03ba)) (q (w 0x6760ce85ce87a7 0x111405f81fb082d 0x105e114823a817f 0xbdc17d82b5017d) (w 0xe41d983d2817f 0x17542e9875a87a7 0x7660ec847c888b 0x13ec023850104f5))) (q (q (w 0x9ee14582f7000a 0x1b34145c0210d9d 0xd6c13d8a7c8a03 0xadc559427b87a6) (w 0x11fc1e1848087a7 0xc9419d852a8a7b 0xe40ee84fb0612 0x1b5c13d8a7d0c8a)) (q (w 0x1b9c01086e484f7 0x14ac14681c0864b 0x79c2e6871f04a2 0x77418484fb0072) (w 0xbf2295c3b50c8a 0xc8c1738a0b056e 0x1b4a15bc3b5051a 0x14ac15b86dd011a)))) (q (q (q (w 0xefc29684fb06b6 0x191453e81dd0612 0x9ec25a86d70a02 0x73c28f8748811b) (w 0xbdc11e823f0486 0x1d6c010874e84f7 0x13ec0ec853a856f 0x2343228a7d03ba)) (q (w 0xa12046c6cb0dae 0x10ac3c441d98452 0x5fc06e836a850b 0x11cc2f984670606) (w 0x19e40c985eb0856 0x3761ed85d10b6a 0x64e123863b04dd 0x1b1a17bc5690f85))) (q (q (w 0x14744d543098c46 0x18c21d436b8c82 0x11c40e743bf8c82 0x3e4422443b81f2) (w 0x8dc11c87c288e3 0x133412883ee8a3f 0x2bc3614251898e 0x10ac295c6cf099b)) (q (w 0x16c412e81e30002 0x1b0431186cd07b6 0xec24f41e38d8e 0x1b1c0f1825102a6) (w 0x10ac211852a8077 0x19e4181817e83c7 0x22b4115821f0196 0x32e1f185eb0b62))))))) (q (q (q (q (q (q (w 0x211c366894d0969 0x1b3c05786c301ce 0x97401d81e30196 0x2364239403b8d8e) (w 0xf6c1f186e482ff 0x1b2c01d86d883c7 0x6b201dc08d0da2 0x11d413487cb024e)) (q (w 0x1b6c123863b06ea 0x1b1c0f386d70076 0x11f4277827a8077 0x2a0d6c24706aa) (w 0x12bc1af82e90082 0x104c2af838b021a 0xa7c099851d035a 0x4f4134893701a2))) (q (q (w 0x12640c583bf1192 0x171c03189190fee 0x1b1c0f3803b0c82 0xee365808d0dae) (w 0x286c35340418c5e 0x53c0d8814b05be 0x147402084fb0aee 0x1904365823f039e)) (q (w 0x106121823d0dae 0x18ba031c2550ead 0x1b5c320803b0f96 0xf7c54640418082) (w 0x4ce196836081a3 0xd8a09ec4410895 0xc44099414f8a0a 0x62e12389b08267)))) (q (q (q (w 0x6b629e84070901 0x6c628285b90709 0x87e17e83f10529 0xb32128c68b05ed) (w 0x14140d8829d06fa 0x152c4eb41b189ba 0x9ee1b8843484ab 0xa562a584531015)) (q (w 0x1e8214ec3d10c0d 0x19d4342429f836e 0xc8c50a82f0859b 0x7dc35242df851a) (w 0xc461b489fa85ef 0xe4a095c1970255 0x17dc1fc85c500f6 0x1414285811880f7))) (q (q (w 0x180c24780108233 0x1b1a008c3691532 0x37445641979192 0x26c363432d87b6) (w 0xbec22782c68137 0x7ae0f586c6858f 0xd8629b81a30ac9 0x1b1a1b1c6411411)) (q (w 0x7fc363411b8236 0x80e10186c683ff 0x1b1a100c2010d8d 0x7c404f437d8f0e) (w 0x25e04b86c6813f 0x1b1a048c0910d8d 0x2743634095812a 0xe162e386c6813b))))) (q (q (q (q (w 0x1b1a1dfc5cd0d8d 0x48436344078b96 0x79e0f386c68243 0x1b1a091c1230d8d) (w 0x7c4097412d825a 0x4d60f88134825f 0x1b1a209c8330d8d 0x2464363443590f6)) (q (w 0x11f63ce86c68897 0x1652240c90d0d8d 0x2534363448f83e2 0x127e4e886c68933) (w 0x1b1a16dc2db0d8d 0x7c400344af8ffa 0x137635a86c6800f 0x1b1a09cc1390d8d))) (q (q (w 0xfdc363435986b2 0x13be3eb86c687ef 0x792253c4a70d8d 0x101436341e583e2) (w 0x13602686c6880b 0x1b1a28ec1f10e85 0xac436342af855e 0x100620086c68563)) (q (w 0x1b1a29dc55f0d8d 0xc5c363437586ea 0x14f62a186c6862f 0x1b1a1cac1f10729) (w 0x7c400443438686 0x70e0e186c68013 0xf620a9c1530d8d 0xe8436343d983e2)))) (q (q (q (w 0x13ae27586c68743 0x146a0f8c1f107c1 0x16d426d813f0616 0x14d430f85870496) (w 0x942125c6210a6e 0x1414531856b00ea 0xfa40ec430b8bd6 0x10e4218851e83b3)) (q (w 0x8540d1818887c3 0x8ec531856311f6 0x174454a87ad0f6e 0x5720c4c5eb0b62) (w 0x10e413682370472 0x22d42a941a38862 0x146e2c18a9a84db 0x147e1b783b10c25))) (q (q (w 0xdcc00480150015 0xb7e4de82df0e0a 0x2c400583210d81 0x1fbc36d45358766) (w 0x2c400589cb0b22 0x29b229bc3b306de 0x1dda2a1c3b31102 0x150c15082bb014e)) (q (w 0xb2c0058771011a 0xe405885e71366 0x68c4f140a78a6e 0x142c380876d0fb6) (w 0x126415d84170a0a 0x1184046800b0a86 0x2bc4d983790596 0x14d41cd80b10bce)))))) (q (q (q (q (q (w 0x29e05580a70a6e 0xecc143820f055d 0x68e05386c906de 0x1b42b881690c91) (w 0x11dc23c82f10216 0x42c324847a80db 0x1b41ad835d02d2 0x6c061818100ca)) (q (w 0xe4421f83cb002a 0xa3c33382fd0b22 0x2c405783211396 0xdbc2f3804f0766) (w 0x2c0d180ab014e 0x68c25c80ab0162 0x6e1b785e7009e 0xdbc17e85e7009d))) (q (q (w 0x6e00d83ff07e6 0x2b402d84350015 0x1b62027c04d0152 0x1744033405b8046) (w 0x19e31b818a80cb 0xa2428b84f50941 0x13d407f82f080db 0x30e073827e814f)) (q (w 0x1052085c7cb0339 0xd1451e4169861e 0x62e077846a8303 0xd6c1af819d8da2) (w 0x13d414682e7066a 0x17942a441a3879a 0xdc41e2895500fa 0xb243198085082a)))) (q (q (q (w 0x17241cd8003091a 0x147203ec4610346 0x18bc36481dd0676 0x28a4042c4f5041e) (w 0x1b4403ec07d0d9e 0x70632281c084ff 0x4244aa80150095 0xcbc0e0847f07b2)) (q (w 0x1a741ad84f5051a 0xf644aa404b8c8a 0x4261468047002a 0xbf41e9804b01b5) (w 0xa3413f832307fe 0x6c368404b8346 0x1052025c07d0096 0x169c021806d0d3a))) (q (q (w 0xe544aa870703e2 0x172402580050012 0x27a025c4f5051a 0xe442d383730c1a) (w 0xa342e4804b071e 0x276c17e404b89ea 0x123c005806d0086 0x215c15485a706e2)) (q (w 0x13d414685c9071e 0xd3407d407d8096 0xdcc17e848f0016 0xae204fc4f5051a) (w 0x255206dc2fd069a 0xfec06d809f093a 0x13d4025807d081a 0x42405340fb851a))))) (q (q (q (q (w 0x12c03e83fb01f6 0x2a025c4f5051a 0x9ec2d380db094e 0x172404d87bb12aa) (w 0xa34025840109ea 0x12c200800a80fb 0xd5401940a7851a 0x169c23e40db81b6)) (q (w 0x36c05340fb894e 0x13d402580fb051a 0x1f419a819c814f 0xcc1af83cd0646) (w 0x100427a80fb0016 0xdc4146804b055e 0x2a3c36d404b814e 0x1ae407586c30176))) (q (q (w 0x11ac36782fd01de 0xf8c36c407d8762 0x3fc18b809b0d82 0xa3403e83cd0c5e) (w 0xd541af83350096 0xc367407d869a 0x12c1d8807d014f 0x1b9c044872e80fb)) (q (w 0x22630c84230dfa 0x11a407282710d91 0x15b42b783350112 0x140c3f885eb0d1e) (w 0x1f4091804b0762 0x24c07486c28113 0xfec2348a4b01d6 0x1b3c35c86c10846)))) (q (q (q (w 0x22425082fd0fe2 0xcd41d884f50b92 0xa341a6835506be 0x1f409281230096) (w 0x514043820c8113 0x1f8c03c800b006a 0xfec0c540358bc2 0xbf401a8a05079a)) (q (w 0xd541af833509ea 0xa3404782e5069a 0x1b6c03e81250096 0xb9427a83b70112) (w 0x1b64025828d00fa 0xd602583b1014e 0x1b4203ec37105f9 0xd541a6807d006a))) (q (q (w 0xb8a01ac04b076a 0x125a043c00b0086 0xbaa044c1dd0c76 0xed436840a78062) (w 0x7ac2d640db8096 0x3be2cd893881d3 0x10a204fc371013d 0x17ec1e183c71096)) (q (w 0x22409440fb8fc6 0x13d430c80fb0c76 0x2260ee828d011e 0x108c23380e502fd) (w 0x1b240ee80890db6 0x1b3c00186d903ca 0xf3406d804b0762 0x72c3f682ea8113)))))))) (q (q (q (q (q (q (q (w 0x192c2be857302da 0x42631289a681f7 0x28a044c0890c5d 0x16c43014123893e) (w 0xec1c581228253 0x12c04482cb0ab2 0xf2c06084288113 0x3ba060c5fb08a2)) (q (w 0xbac17e832f0a8a 0x543198491100a 0x30410d8005003e 0xd41d884f5051a) (w 0x96402583890112 0x295c084857c8183 0x128425285a9032a 0x5f404784c30a32))) (q (q (w 0xd427a828d0b92 0x29a047c0c10bc2 0x13d414680a7806e 0x12c1d88233006a) (w 0x7c403408f811e 0x1b22060c4f5100a 0x52402181e50ff2 0x7c28c812f0182)) (q (w 0xa342e488050942 0x21c15940c189ea 0x3ec0ee8a1f0126 0x1b3c001862f010a) (w 0x13d4146801f0936 0xec40478035076a 0x121c2d4859b0096 0x97c20d40878182)))) (q (q (q (w 0x79404286c90126 0x21e04384f50c5e 0x21604380990109 0xbd4068813b0ce1) (w 0x13641e883df044e 0x1c3c2b486790476 0x1b6c409875f0eb6 0xa8419783310d06)) (q (w 0x1400b844505d6 0x145428c831b0a82 0x1f404f81250a06 0x1b42ce85a306ce) (w 0x292c50288050942 0x13d414685c9010a 0x36c01a804b0762 0x29c00540058112))) (q (q (w 0x281425383730097 0x13d404480351496 0x12a036c005051a 0x140368095013a) (w 0x1627a828d006a 0x2a01ac4230fb5 0x12e5148499012a 0x14c4155886b0739)) (q (w 0x108c065406d8842 0x21621588ee80fb 0x14e207810300a5 0x146a016c02d0cd9) (w 0x14bc2eb83610342 0x175c2978274810f 0x161c4be86148113 0x1224158408f8bd2))))) (q (q (q (q (w 0x2c24f846d06e6 0x1341068149095e 0x13741df85e103ce 0x75401883288127) (w 0x8043f184af0236 0x15740f383bf0126 0xc25786d9015a 0xc6364820f0146)) (q (w 0xfbc1ed804f01d9 0x8400086d1098e 0xc4100404f80b6 0x79c02786cd077e) (w 0x1b2410780a300c2 0x20c29f86d88063 0x1b340c886c1070a 0x1374090837d032e))) (q (q (w 0x1b3c05880ab0016 0x83c0f380a30062 0x18405140318d92 0x12d2027c6c9041e) (w 0x79c1c28095832e 0x141411280cc813f 0x4367809f0db2 0xd6402786d30fbe)) (q (w 0xc436b86c9041e 0x54c3ef404f8d9a 0x4840c840a780ee 0x1b3c058804f096a) (w 0x29c05186cd0002 0x13e364820f0062 0x83c02783bf09dd 0x46c20940c18d92)))) (q (q (q (w 0x23d436d80cb8fc6 0x13602681530da6 0x24e1df80cb0125 0x10cc34888250141) (w 0x16c40d78a95085a 0x24c36d852f0bd6 0x1b64112804d0daa 0x2c436086cf0006)) (q (w 0xefc06084af0136 0xc436b80a7009e 0x13636480a3041e 0x1b2a027c2131571) (w 0x1b5c2d18a05133e 0x251c2e182e10c2a 0xe4368842b01ce 0x31c13280d68127))) (q (q (w 0x1b0420783fd0602 0x91c36d823d0126 0x170c12182450d86 0x35a050c23f0a46) (w 0xff41d2826512da 0x31a051c5230b86 0x264435c40a78156 0x99405380d500aa)) (q (w 0x1b6c01c86d10856 0x170c1fe86c3048e 0x16405183cd0a46 0x166122823d047e) (w 0x164051c7c10c1d 0xe4368842b045e 0x91436182470db6 0x16611f85230b86)))))) (q (q (q (q (q (w 0x1b3402c88950d81 0x1b6c01c86d10856 0x16612286c3048e 0x1544c380eb0d71) (w 0x99436586d701b2 0x103c2f68a0505c2 0x24c05086c106e6 0x1b44215824300b2)) (q (w 0x1b0c12386db0072 0x8fc29185c3048a 0x67c08f862e80b3 0x98c3e0861501a6) (w 0xe4368842b045e 0x91436182470db6 0x8fc29185c30a7a 0x10ac11780a300b2))) (q (q (w 0x91c36d80390da2 0x148c2e182450d86 0x7c28e4093847e 0xe942d0838d0952) (w 0x1c29185c30c1e 0xeb4105851c803f 0x26cc38881b71292 0xdbc1d887b3051a)) (q (w 0x267c36786cb0bce 0x7c32086d70006 0x16404986c1000e 0x91c36d823f0a7a) (w 0xe436882450d86 0xba400a8862803f 0xeb425a832b051e 0x267c36583b11292)))) (q (q (q (w 0x102c1fc81b70d82 0x179c2e286d7081e 0x16600186cf06de 0xec405889cb070d) (w 0x9dc047409386de 0x33c30f846504b6 0x1b2c19f899f11b6 0xc36780590126)) (q (w 0x10ac2ff83790b8a 0x1662d985d10dae 0x4fc125810f0895 0x1b34047c08511b6) (w 0x1f7c2e885b300b2 0x10ac11786410dae 0x91c36d80390da2 0x7c36982450d86))) (q (q (w 0x1b5c3ef808e8127 0x174436985bf0856 0x119a047c0390da2 0x23c1b183cd04d6) (w 0x1b6c01c86d10856 0xdac02c408f8d9a 0xe4368842b09be 0x136c02c40a18da6)) (q (w 0x1b4436d80410ab2 0x1b6c13580a10072 0x23c36980390da2 0x91c117801f0126) (w 0x7e12286c3047e 0x1b6412388b90db5 0x20041c84059803e 0x137400e80190452))))) (q (q (q (q (w 0x17ac11e87b9042e 0x1b6412386db0b72 0x29f436983af003e 0x16420c84030d82) (w 0x2ac05882090016 0x21a43674059875e 0x914361822f00b2 0x7c36c82470db6)) (q (w 0x23e14286d080b3 0x1b6c11785d100b2 0x1b6412286c3048e 0x21a436d4059803e) (w 0x278c36b40938db2 0x249436886450143 0x1b6402c822f0daa 0x1b6c12286c3003e))) (q (q (w 0x14940cf40a3848e 0x47400e801308be 0x29f41d7814b096a 0x1b6449286d10c8a) (w 0x98c04986cf0146 0x1b6c11f822f00b2 0x7c12286c3048e 0x7649286da8027)) (q (w 0xfd44b482970969 0x10dc367836f075e 0x1b442e486db08e6 0x8b40fd401d803a) (w 0xd442f3836f075e 0x106421b85790d9e 0x143db84730a5a 0x1b6c32281cf0a32)))) (q (q (q (w 0x4c00e86d50142 0x914361801f0db2 0x1b6c117823d047e 0x23c36c4059848e) (w 0x16436d86d50bae 0x91c1178013003a 0x7c36c82450d86 0x7619686cc8027)) (q (w 0x1b0c00f86d90026 0x16612386db048a 0x14b429786650da9 0x1b642f586d70c3a) (w 0x1564046408f8ba2 0x23e1658501011e 0x14b42ba84f70c5d 0x19140e785190f6e))) (q (q (w 0x1b6c00f853d0db2 0x8bc11e823f048e 0x181a049c0590da2 0x874014858d06f6) (w 0x156c242868d03c2 0x94434886930f86 0x7144f180270c3a 0x138c23984390862)) (q (w 0x174401080930dae 0x17ac0c282450d86 0x122c36c86cd0b76 0x164368808f0d96) (w 0x1b6c00f80130a7a 0x9e117823f048e 0x50436086510741 0xa63668559011a))))))) (q (q (q (q (q (q (w 0x174433c83e50615 0xfa442a40598a0a 0x46c058819106b2 0x2c41a1408f8bd6) (w 0xf34360810707ee 0x164047867905b2 0xa436b87df0a0a 0x17ac2e880210d9e)) (q (w 0x1b42014c6d30d9a 0x1b340138029065a 0x1b0c00f86d90026 0x91c122823f0db6) (w 0x1b1200fc04d0027 0x107c16b402980c2 0x208c0fa40598aa2 0x6ec0e681d700c3))) (q (q (w 0x91c0c782670da2 0x1b02047c1030dae 0x286235809387ba 0x28e19984cf13a9) (w 0x29e0f1844d0de1 0x1302060c5690cdd 0xba2063c4bf058a 0x5dc36240cb81fe)) (q (w 0x3160628218819b 0xeac22e836505d1 0x34e188805a819f 0x9040c1888504d1) (w 0x35e272800081ab 0x36621983071185 0x206dc4d90001 0xf8c05240ed89a2)))) (q (q (q (w 0x5cc36240ef8452 0x91c093826881f7 0x85449340ff8c76 0x1ecc03d89488207) (w 0xd6203dc2bd06de 0x42604186d90536 0x1b42091c8090da1 0x97402640f181e2)) (q (w 0x3ce07986d0824f 0x4be227845305f9 0x1ae209dc4fb0d89 0x177c18e40f381e6) (w 0x50618f805a827f 0xa0a0a2c099043d 0x177414a416d876a 0x5de2ef82c682e7))) (q (q (w 0xd4a0b5c1e702d5 0x37c02d417d8bb2 0x5fe2d9834a81bf 0x31a036c5db00d9) (w 0x174416c40c78bba 0x62e2c18554830b 0x18420cac3db0691 0x142c130419d8b8a)) (q (w 0x6862de81b0833f 0x1b120d1c3b505bd 0x74c36241b183a2 0x47608e86c48383) (w 0x1b1208dc11b0d89 0x76c36241c5838e 0x72e0ee86c4838f 0x1b120e6c4f70d89))))) (q (q (q (q (w 0x13e436241cf89da 0x74e27886c483a3 0x1b120eac4f30d89 0x12436241c98392) (w 0x11602286c48093 0x1b1201fc03f0d89 0x48436240438086 0x50e0a186c48243)) (q (w 0x1b120a5c14b0d89 0x494362411f823e 0x11e02386c4824b 0x1b120a4c1490d89) (w 0x5bc362417182e2 0x5d60ba86c482df 0x1420aac15702a9 0x4402d4051819e))) (q (q (w 0x33e2ea80d88023 0x130206cc1cb02e9 0x91c08541578296 0x1a8c0fc87b08217) (w 0x75e13c83db079e 0x12920abc5e502ad 0x72c13740e181c2 0x5e00b838683b7)) (q (w 0x3ec503811d047d 0x7861f6838283bb 0x55a0f1c14b08e9 0xbc03741e59482) (w 0x52c1cf402f80e6 0x1b62039c6d500df 0x6f4039419b8336 0x84436186cb086e)))) (q (q (q (w 0x6f6092817080e7 0x2f20f8c3f11399 0x147c0f8896307f6 0x121c0928842817b) (w 0x62c42a41f5839e 0x141420b418b89a2 0x60c0f681dc83f3 0x3ec0d881c5026a)) (q (w 0x3ee0ea814b02ea 0x4d60a581d302e9 0x4a628581670251 0x25720b3c5e10499) (w 0x1560e08055007e 0x9243d68a9f04f9 0x175c24188930c3a 0x44c24a41c18bd6))) (q (q (w 0x42a089c5bd0a22 0x82607f81dd8bbe 0x10c09d814901b1 0x38c0db819c8417) (w 0x5cc14f419d8bea 0xe439641738b8a 0x111c12789f8836f 0x7ec31683310bbe)) (q (w 0x7ee223836f075e 0x4f612a813d05f9 0x9bc004846f022d 0x18ac3f781b10166) (w 0x7bc0f681830cd2 0x78c102818f0b4a 0x2ce123813d0bba 0xed423f87e508f5)))))) (q (q (q (q (q (w 0x112422082fc822f 0x9b208bc16d022e 0x1fbc31682bb0b4a 0x177c223824702f6) (w 0x4c6098872c827b 0x1c402b805f05f9 0x6c44c4402f805e 0x1c61ed838080bf)) (q (w 0x182045c08b03b1 0x99c0dd81b1038a 0x17d4071808080c3 0x1b64040c2470c6e) (w 0x1ae2071c04d0bbe 0x1b0419f8381011e 0x22c2ef83db0dae 0x312047c6cb0da2))) (q (q (w 0x64406683430362 0x48421a814309fa 0x12d423a80290156 0x1b0a062c0b103ce) (w 0x13405780c5011e 0x38c1de8177028e 0x38e31d81dc811f 0x822047c04d011e)) (q (w 0xe436c41438c76 0x22c0c786c082db 0x17c138417782da 0x31202fc63d020e) (w 0x18f40bb813f015e 0x134071804d011e 0x208c2968900811f 0x6ec0d881c514b2)))) (q (q (q (w 0x23c36640c584ce 0x38e00086ce811f 0x23c36781590001 0x79c04a408f8d9a) (w 0x5de0418298812b 0x18a40e281b502e9 0x18dc2fa85af0a42 0x1b0c03886b8836b)) (q (w 0x4fc16740718db2 0x4fe31b85f50752 0x1820e3c1c706fd 0x1ae4038834501f2) (w 0x1b5c36c83db038e 0x1b4409f82470bc2 0x6d4024810c80c3 0x7442f088e512ee))) (q (q (w 0x1b0404586d880e3 0x1340308071027f 0x292030c077011e 0xf6c28288cd03ee) (w 0x2040b086d30db2 0x1b5c03086d10bc2 0xad409e4061809a 0x23c030863d02f6)) (q (w 0x18603b80e3009a 0xa8c115895f03c1 0x1b0c084850501ce 0x16d448186d30d82) (w 0x13430c80a70106 0x13ac0c880970da2 0x12d4014800d0242 0x1b5c1ba80af013e))))) (q (q (q (q (w 0x4f2006c04d00c2 0x18f402f809f017e 0x18404785df001a 0x184014400d809a) (w 0x17c0b080e280bf 0x3ba006c6cd001a 0x1784085405f8a0a 0x13400680618c76)) (q (w 0x18dc03380d4801b 0x16940f686d90bba 0x91c0a581e300fe 0x1b4a033c04d001a) (w 0x73c36586d702be 0x6c408e817080e3 0x1c4255854d0812 0x1fc38985a90016))) (q (q (w 0x52c0f180b10156 0x19c026800d048e 0x9e40d040718da2 0x78c2d481568103) (w 0x1c40ea82bb0107 0x1cfa038c04d001a 0x73c0008759029e 0xdc063408f898e)) (q (w 0x16a40a58083006f 0x23c293409f83c6 0x134006809f098e 0x11c0d88174811f) (w 0xafc2a6800b0812 0x1c4c2d481ef0956 0x52c0f1808300fe 0xf6c04781d5048e)))) (q (q (q (w 0x55a041c04d001a 0x42d484c70bde 0x34041875703c6 0x3fc0338071009a) (w 0x1fba033c04d001a 0xa2c038c1e30b4a 0x36006804d00ce 0x1b5c36580810da5)) (q (w 0x1b5c27186ca80cf 0x10c023800a8103 0x14140bb81388107 0x34366408f87b6) (w 0x73c01b8410801b 0x3201bc14b090e 0x84c006409f8422 0x27c30c8ab9014f))) (q (q (w 0x1b4c2038196817f 0x2fc0f384b5011e 0x3401e86d1013e 0x35c367408f8dae) (w 0x1dd205fc00d011e 0x426c888f02a6 0x27c04780bf0eba 0xf5402c408f801a)) (q (w 0x27e01e800c80b3 0x2ae2047c08f0d99 0x1caa05fc2110c32 0x31e0d387331236) (w 0x1b24169884911a9 0x3206ac3db011e 0x35439840bf817e 0x23c0a180a7017e))))))))) (q (q (q (q (q (q (q (q (w 0x3401e80010d9e 0x1cd4108803a817f 0x23c2ac80c701ab 0x138427384d9098e) (w 0x136406a40c7801a 0x23c2ac800d09ce 0x247c2f4801081ab 0xa841ce84190842)) (q (w 0x1ccc1ed80d3157a 0x16c26381a70e62 0x22da008c02306d2 0x1ccc37c8abd084a) (w 0x440d382590e62 0x139c26385b501be 0xda42ea800d09c2 0x23c2ac80c70d9e))) (q (q (w 0x27c05f80a701aa 0x114005400d8d9a 0x1ec1d64011807e 0xdbc2ef87b3025e) (w 0x10c17440238762 0xfc40b487cd0016 0xdbc24c82af0802 0xfe17e82870762)) (q (w 0x44c15285690331 0x1b4c2418505128a 0xf8c3608099072e 0xcfc1e683df07a2) (w 0x11ac07280c48087 0x91c055800b0086 0x13419386d90162 0xcfc0a386d50ba6)))) (q (q (q (w 0x3436586d70da2 0x10c31e81fa8087 0x1342ef800d048e 0x71412083e68087) (w 0xefc04a40458362 0x5d2021c00d0086 0x62c09b86d303a2 0x1b0411483e312ca)) (q (w 0x11401186d90daa 0x91c1b783ad0542 0x13436b80470da2 0x177c25a81f10036) (w 0x3402183b10a3e 0x1224074404580ee 0xfc02587cd0bf6 0xeb402283bf0932))) (q (q (w 0xec428f80231386 0xdbc2ef80430036 0x4940664023801a 0x1b4a01fc04703a2) (w 0x18dc0b9404380be 0xfc408688f6808b 0x4400a8019123a 0x10240d8811d02de)) (q (w 0x1fc2d4854b0a9a 0x12d405584ff015e 0x134123804503c6 0x34011814b06de) (w 0x114038804c808b 0x1f744a440238046 0xec40f880bd0f9a 0xddc49440458a3e))))) (q (q (q (q (w 0x1c60a1804c80bf 0x1ee10880238046 0x1ec0118619009d 0x7ac244805e809f) (w 0x12c02284af05b6 0x12644e183ad0f9a 0xdbc2ef83b1120e 0x30c361404b877e)) (q (w 0xc2405786d70d82 0x1ec027804d05a6 0x17fc02586cb001a 0x1b4403d800d009e) (w 0x12c01e80228097 0x13431b819c8047 0x1252025c6d9001a 0x256435c404f85ee))) (q (q (w 0x261c36180e501d6 0x115420c83f1096e 0x8c229844f05fa 0x17e00686d70162) (w 0x17c03dc8970d81 0x8c22a84190d86 0x8c22386d10096 0x12dc1d383908097)) (q (w 0x1c4025405f87e2 0x1b643d986ca8097 0x113c17e800d00e3 0x256025802308a6) (w 0x26cc0e8816905e1 0x1b0402380430762 0x111c058805f096a 0x1b2c14386d70bfe)))) (q (q (q (w 0x113c17e804b012a 0x10e006802308a6 0x124022810d0325 0xa1c1aa854705ce) (w 0x72c365813b0762 0x111c006804d0086 0x114c22782fd08aa 0x10e108804b0046)) (q (w 0x12bc3e6816912ad 0x278420082af0136 0xec424c87b3050e 0xdbc02183bf0d96) (w 0x113c17e8447001a 0x1b44025802308a6 0x24b2011c023088e 0x1332021c6790cfa))) (q (q (w 0x1b6c4c380458856 0x12e36586d70046 0x11402fc0230db5 0x9e42998492808b) (w 0x77c28186d3045e 0x1b643208a110f7e 0x65410786c90d72 0x119c1a08337079a)) (q (w 0x12c2ac804508d2 0x1b342db805f0ba2 0x75c02140958d96 0x10e20e84270bd6) (w 0x1b2435c864110f1 0x83c02186d90d86 0x1564050834108c6 0x25402f842b02ca)))))) (q (q (q (q (q (w 0x211c36040438096 0x10e36680950086 0x1d1c10780410e55 0x10c39e86e30116) (w 0x8c0258559012a 0x1ae407584cc8087 0x12e3648013038e 0x1b5a045c043041e)) (q (w 0xcfc09f86c9130a 0x394107809308ca 0x1b2c02280430116 0x5c0b840438d9a) (w 0x2c40e5814b026a 0x83c364808102b2 0xaa021c043098e 0x272c28e402b8392))) (q (q (w 0x17141b783b10d36 0x22e0fa800a808b 0xb040058a030379 0x55c16180ab097e) (w 0x24e2f384870296 0x144c3664095839e 0xbec15a80ca813f 0x2860f88047051e)) (q (w 0xfc252812b0a51 0x4940c640a783a2 0x12941ae8318817b 0xa44092802505e2) (w 0x792012c1d1008e 0x52c0a684bf0a9e 0x2fe24381cf0bca 0x714454803f09d1)))) (q (q (q (w 0x121c284814d0486 0x30e2f2814b03aa 0xfc2062c5910731 0x84401b40c78a96) (w 0x7bc04180fa806f 0x2dc0ab40cb83c6 0x2de2f2814b03a6 0x21444982271175)) (q (w 0x34e2de85eb08b6 0xbb206ac1b10305 0x159c2b281190a62 0x11641f8843a81af) (w 0x18f408b40df91da 0x10bc05a83b881c7 0x49437480a6816b 0x6e2074c1d10522))) (q (q (w 0x724015802f0266 0x3dc12980b90306 0xae07b805500ba 0x29a017c34f05f9) (w 0xa8414881250672 0x2b405483a30016 0x1436940498092 0xd1c23240558d96)) (q (w 0x25604a80be80bb 0x1b0426980530c8d 0x12d434a899f0d72 0x227c3678043099a) (w 0x1b4436b86c90026 0x83c0a586db0596 0x21408840438daa 0x14bc05786c30d2a))))) (q (q (q (q (w 0x58c04386cf041e 0x1b6c19f85d10086 0xb2c04086d70da2 0x12dc1c940438422) (w 0x78c05685970b56 0xac25b80c480a7 0x1dda015c0bb123e 0x2b425b408785ba)) (q (w 0x31c01540a78722 0xc34035402b8c5a 0x15e02b80a70016 0x1ae15385f90c2d) (w 0x1b541dd80530d91 0x261c21286c3079a 0xcfc23583e30d82 0x1b3c0cd82cb0dae))) (q (q (w 0x10c04783790046 0x13fa029c20f0da2 0x158429682f912d6 0x78c36985a90a0a) (w 0x1b2401b801f0296 0x66c36886d7067e 0x8c367808f06f2 0x1b5416580810086)) (q (w 0x51402b82fc806f 0x44015845707e2 0x2ec00f814b0152 0x3c409180f30c9a) (w 0x14c072803704ba 0x1b3c04780030776 0x1b5416580430046 0xae1e882fe8023)))) (q (q (q (w 0x302008c2110021 0x1a1c0d2819f04ae 0x1a4c34880d7059a 0x4a2007c2d5001e) (w 0xa9c082800f062a 0x66c015801100da 0x1b44367833f0baa 0x8c1bc80810dae)) (q (w 0x3e1658043011e 0x1d4a008c0390e5d 0xb4259402b836e 0x443af402d8962) (w 0xde31e80b28023 0x99c0f681c501a9 0x272a021c245041a 0xab436683cd075e))) (q (q (w 0x1c4c3698067096a 0x7c0a5809500fe 0x1b3c30c816d0dae 0x14e00786d50596) (w 0x10e2f2814b0085 0xb2c02980730202 0x14e00786d50dae 0x14c36d8037011d)) (q (w 0xde026800f0daa 0x2a54361868b07c1 0x2bc3ed85eb13c6 0x1b6c297804d02da) (w 0x1b5c00786cf0046 0xb2c04085b7006e 0xb2c04081e880a7 0x15e02980370dae))))))) (q (q (q (q (q (q (w 0x3c364863d00d5 0xdc00f82cb0102 0x83c02b86db00a6 0x2c400b400f8422) (w 0x74c0e580d902e2 0x52c2bf40178296 0x1b3c00b86c8806f 0x14e107800f0daa)) (q (w 0x281c05b84bb0955 0x74c0a58013026a 0x1b541cd86c90396 0x83c02982cb001e) (w 0x1904009826880a7 0x3c36481cb0db2 0x8e4025805880af 0x2bc3618085124a))) (q (q (w 0x8c36d87f10d82 0x9a202cc0530ba6 0x72c02c86d10c8a 0x15c3648013001e) (w 0x44a02cc20f0d9e 0x6407040678906 0x1b4c0e68125019a 0x2c4055800b00ce)) (q (w 0x1b240e58057044e 0x1b6c02984d7001e 0x83c02c86cf0046 0x3d432281da8033) (w 0x4c54884370da2 0x14c00c800f0c2e 0x4c03540578d92 0x3c02b86db0c76)))) (q (q (q (w 0x1b2402984d70032 0x1dc2007c211041e 0x1d5a00cc7630072 0x252c2b040118022) (w 0x2a029c5b70a0e 0x60a02bc1f505a2 0x754065816702a2 0xd5c01740598296)) (q (w 0x2c41e4800a805f 0x17141b783b1097a 0x84001802a80d7 0x18ca008c0630022) (w 0x343aa402b823e 0x1a2c1f0887680c7 0x14bc26889e3152a 0xf02039c5eb0b6e))) (q (q (w 0x1e5a03fc4330352 0x6b2040c5b7013e 0x1a6322810700d2 0x1b6c040820f0d92) (w 0xd6c1d9801b0046 0x20600786cb0dae 0x8a436480690d81 0xecc1ad80810442)) (q (w 0x1a636b800f0d96 0x143c11b829d0381 0xfbc033823b08e6 0x17ac2db80170daa) (w 0x1b6c36886c30856 0x1b2c00280550046 0x1b2403486d7001e 0x1b0c00e80af041e))))) (q (q (q (q (w 0x1b4401186db015e 0x2bc367401780d2 0x1b241058386803b 0x3c36583b10142) (w 0x8a436082210d9e 0x1b3406e852a80cf 0x1a4368801700ce 0x1b5c36780230db6)) (q (w 0x83c02086c8802f 0x5c36c800f0046 0x4c13340178d9e 0x9415686d28083) (w 0x1340b683e9096a 0x6c1d986cd000e 0x8c36d800f0d96 0x1e36080170d9e))) (q (q (w 0x1b540e884870145 0x15640fc80730da6 0x3c36583b1002e 0x10ac44a86cd06de) (w 0x7436180070da2 0x1b3c36080230db6 0xeb401780508037 0x11c147894905d2)) (q (w 0x179c02284b507f2 0x1b2c1d880170ab2 0x6c03886d906de 0x1b4421588950d9a) (w 0x1b6c00e86c3000e 0x3c36786c10046 0x1b54241804e800f 0x1b4c3ef80fb0a0a)))) (q (q (q (w 0x5b401c80e90bd6 0x8c36d85b70766 0x5c2ac84b5008e 0x3c36586cf009a) (w 0x75404980fa8037 0x22436640258046 0x1f6c36c806b0096 0x8c36d86cb0906)) (q (w 0x6ec4cb402f8d9e 0xa44092803f094a 0x1dc01786d303a2 0x1b4421580250daa) (w 0x13425a80470036 0x1c00e86c3041e 0x8c36d80170ab2 0x1e00786cb0d9e))) (q (q (w 0xffc01980570345 0xc8c2e4880d142a 0xc1da8487051a 0x754003839b0a02) (w 0x210200bc00f0d96 0x14c18284650a5a 0x45414083df067a 0x141426284950526)) (q (w 0x7c00785b70906 0x26405e401b8bc2 0xc4c3618207008e 0x66a00ec1c70d72) (w 0x5c3ef402580b6 0x3c046855900ee 0x128c041402f809a 0xce07d85e50296)))))) (q (q (q (q (q (w 0x156400f86cb002e 0x5e026800f011a 0x8ca01fc5b704e5 0x2941e683910012) (w 0x38c080818f076a 0x1340468505007e 0x140401780170daa 0x1b2c00380250736)) (q (w 0x2647a86db001e 0xbc2db81f70929 0x141400b86d50906 0x94026800f011a) (w 0x3c0468009000e 0x1b440038025009a 0x20c03c89ec8013 0xa341918a1505e2))) (q (q (w 0xed400486d303a2 0x3c36586d10a02 0xfba004c0070736 0x13400786cb0066) (w 0x3940204017803e 0x3436686db0282 0x1b2c0048017000a 0x1c02681cb001e)) (q (w 0x32c01b86da802f 0x14004813b009a 0x1c00b80010d9a 0x1b0a002c00f0d96) (w 0x1b041e880d308e2 0x17ac3f888ad0606 0x9402681cb0846 0x3c00086cd00aa)))) (q (q (q (w 0x242ea85b7002e 0xbe00286d5000e 0xce00280610099 0x8742c6836d0381) (w 0x17ac017830303e6 0x44c01986db0846 0x15400286d50906 0x16dc00b80010d9a)) (q (w 0x2401285d5001e 0xac02c4005800e 0x1dc3ef80c3001a 0x14026800f0d96) (w 0x32c284808a802f 0x83436d85a903de 0x7542f2814b006e 0x7c026800f0d96))) (q (q (w 0x2400b80010d9a 0x124361402b800e 0x6042c0857b0d72 0x7442ff86c107c6) (w 0x6c369800f0d96 0x1b5403680350db6 0x242ea80250056 0x5c00080050dae)) (q (w 0x17fc00e402f800e 0xa340e8801f009a 0xd436d801b0da6 0x9401586d500da) (w 0x1b3400286d70012 0x1b2c00380170002 0x8a40174005801e 0x1c01280050d82))))) (q (q (q (q (w 0x8d444940058422 0x14014400783fa 0x3e04e84b48013 0x4c32084c904d1) (w 0x1b640078a5a802f 0x1b6400186cf000a 0x112c09684b4801f 0x1403e401b800a)) (q (w 0x1ab417980ce803b 0x6fc04d83cd07a2 0x5f422d83030d82 0x17ac2118a7100fa) (w 0x2d2014c0050b62 0x19e2015c36d07ae 0x12d2017c50b07d6 0x1436781e70386))) (q (q (w 0x15ec40d800a8067 0xf8c03e86db06ea 0x70c02683090d82 0x84c01e81e70da2) (w 0x1400780090066 0x19411b815c801f 0xbc2f588690056 0xbe00281fe8057)) (q (w 0x802019c0050405 0x140c84035800a 0xfe002809a806f 0xe12020c0050139) (w 0x141df4045800a 0x12600281e6808f 0x11b2025c0050825 0x14240404f800a)))) (q (q (q (w 0x14e002819680a3 0x101202ac0050879 0x1429d4057800a 0x18600284ae80b3) (w 0x5aa032c00502a5 0x142754067800a 0xee002803a80d3 0x242035c0050611)) (q (w 0x1404b406d800a 0x1ce002812080e3 0x2a002c0050235 0x3436d407180e2) (w 0x1e600786cc80ef 0x1b5203ec2130011 0x206004806501b6 0x5c041c32d0db1))) (q (q (w 0x1b2436186d70da2 0x55200bc07900fa 0x191410680b10366 0x5c36486d7004e) (w 0x1f400480650092 0x6c04140178bce 0x6e03c86c30da2 0x2a5428683e10d51)) (q (w 0x278c2f58189026e 0x135429785b5041a 0x1b54361802702da 0x179c00b801b0d92) (w 0x2403280490d9e 0x1e2004c07900fa 0x3c03b40178102 0x3c0578008801f)))))))) (q (q (q (q (q (w 0x2a004c0170d9e 0x3e023805900a6 0x11c02080730065 0x6c4002816e802f) (w 0x2c403983868037 0x1844a08054804f 0x1b0c36080e70162 0x1b4436680af00d6)) (q (w 0x10603680708067 0x2c436c885f00ad 0x1b4405786c3065a 0x94019c6cf0066) (w 0x1a5c02e8466804b 0xc0c54b80d1000e 0x19ac118853902fe 0x108c265848308e6))) (q (q (w 0x2436985b10bd6 0x108c037876c800f 0x7c10640558012 0x1b540a585e50092) (w 0x94364800700af 0x1bc04340078066 0x1c10986c8804b 0x1662218032800f)) (q (w 0xec54884df0051 0x24023825d0da6 0xa6019800700b2 0x1b3400084df0075) (w 0xcc01480090da6 0x6bc0124007800e 0x16439682130736 0x1c019842300b6)))) (q (q (q (w 0x12402886ea804b 0x2421187331286 0x5fc2c58a248053 0x17cc18187c30446) (w 0x19ac0d588f50526 0x176426d8a6308e6 0x14142dc85eb0846 0x1c019802900a3)) (q (w 0x3b402a4029804a 0xbba02ac0090e9a 0x136c000866b00de 0x15602a85590846) (w 0x17600481270e65 0x136c098821300a9 0xe6c012802900ba 0x1baa012c0070066))) (q (q (w 0x2412e806b003a 0x94003803300a2 0x16c366401d80b2 0x2014c01d0066) (w 0x144004874d00d2 0x9400e80290ab2 0x1e3688033000e 0xe1a00ec0090da5)) (q (w 0x11402480b100a6 0x19140e58268804b 0x1c01e80310026 0x9601287388027) (w 0x1b62009c0130dad 0x461cd84610022 0x2423080190e65 0xa634c80128033))))) (q (q (q (q (w 0x12d2012c1270049 0x179c033801b002a 0x52c0148776802b 0xe401b8015026e) (w 0x6401e8025004e 0x1bb200cc007024e 0x52c00e802905b2 0xdc0208015026e)) (q (w 0x174402680b1004e 0x4c00c8007007a 0x4400340158d9e 0x1c02008c127002a) (w 0x1bac03f802b040e 0x1b840ad86ec8033 0xd40a48005007e 0x124023800f005e))) (q (q (w 0x1bc02186fa800b 0x1b3403586c0801f 0x118403580188037 0x4400a80210026) (w 0x1c01e8049002e 0x271c00240198012 0x1414025810f030a 0x16c400980470032)) (q (w 0x49c003803d0022 0x61c081802c800b 0x23d401e852f0906 0x1d3428285eb00ea) (w 0x143a885d90022 0x1c01080130ab2 0xada00cc009002a 0xc940838019001e)))) (q (q (q (w 0x140bc874d030a 0x84008803d024e 0x541cd8013000e 0x17c36740058012) (w 0x13c42d4007800a 0x8340a480610016 0x11c00f86db0bc2 0x2e0028049002e)) (q (w 0x18c00686af0001 0x12b424480070016 0x602b80050012 0x1b0a003c0050db5) (w 0x29242bd86b901fa 0x1b5c36088d507c6 0x37a005c0230d9e 0x132006c03f01f2))) (q (q (w 0x32400d400f8076 0x2a008c42500f6 0x4436186c9001a 0x1b4436780030db2) (w 0x3c09380070046 0xf436b800500c6 0x1394000400b8002 0x2334087804a801b)) (q (w 0x1414023801b07c6 0x1b4403180030db2 0x1b3c369800b001a 0x1400480070046) (w 0x1dc1bc8001007a 0xa 0x0 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h12 h28 h44 h60 h64 h75 h76 h81 h91 h94 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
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
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u148 := (R Z3512 u211 211)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2754684 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z1337 u92 92) u94 94),Z2367,Z3178⟩,⟨(R u75 (R u65 Z446 65) 75),(R Z1734 u33 33),Z2487,Z3611⟩,⟨Z813,(R u37 Z1907 37),(R Z2699 u124 124),Z3973⟩,⟨(R u85 Z1066 85),(R (R Z2138 u44 44) u170 170),(R u57 Z2917 57),(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z70 65),Z1513,Z2387,(R (R Z3235 u64 64) u191 191)⟩,⟨(R Z507 u76 76),Z1765,Z2588,Z3746⟩,⟨Z923,(R u37 Z1961 37),Z2796,Z4042⟩,⟨(R u21 Z1130 21),(R (R (R Z2193 u11 11) u44 44) u171 171),(R u121 Z2939 121),(R u21 Z1130 21)⟩⟩,⟨⟨Z174,Z1583,Z2411,Z3305⟩,⟨Z660,Z1808,Z2644,(R (R Z3918 u12 12) u76 76)⟩,⟨(R (R Z962 u17 17) u27 27),Z2029,Z2838,Z4106⟩,⟨Z1201,(R Z2299 u173 173),(R u57 Z2956 57),Z1201⟩⟩,⟨⟨Z334,Z1640,Z2435,Z3475⟩,⟨(R u75 Z769 75),Z1858,(R u60 Z2662 60),Z3946⟩,⟨(R u28 Z1003 28),Z2058,(R (R Z2880 u64 64) u184 184),Z4132⟩,⟨(R u57 Z1242 57),Z2344,(R u121 (R u91 Z3038 91) 121),(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u91 (R u75 Z1384 75) 91),Z2371,(R (R Z3182 u64 64) u190 190)⟩,⟨Z477,Z1750,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3639⟩,⟨Z823,(R u37 Z1912 37),Z2766,Z3980⟩,⟨(R u21 Z1078 21),Z2147,(R u57 Z2924 57),(R u21 Z1078 21)⟩⟩,⟨⟨(R u1 Z92 1),Z1519,Z2391,Z3259⟩,⟨(R u91 (R u75 Z550 75) 91),Z1774,Z2592,Z3773⟩,⟨Z927,(R u101 Z1985 101),(R Z2803 u117 117),Z4049⟩,⟨(R u21 Z1142 21),(R u75 Z2205 75),(R u121 Z2943 121),(R u21 Z1142 21)⟩⟩,⟨⟨Z186,Z1587,Z2416,(R Z3312 u124 124)⟩,⟨Z671,(R Z1817 u97 97),Z2648,(R (R Z3925 u12 12) u76 76)⟩,⟨(R u91 Z970 91),Z2035,Z2842,Z4113⟩,⟨Z1214,(R u101 Z2313 101),(R u121 Z2980 121),Z1214⟩⟩,⟨⟨Z400,(R (R Z1654 u92 92) u94 94),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3506⟩,⟨Z785,Z1866,Z2674,Z3952⟩,⟨Z1018,(R u57 Z2067 57),Z2889,Z4139⟩,⟨(R u121 Z1268 121),Z2348,Z3105,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u60 (R u28 Z1409 28) 60),Z2375,(R Z3207 u94 94)⟩,⟨Z491,Z1754,Z2560,Z3663⟩,⟨Z898,(R u101 Z1935 101),Z2771,Z4025⟩,⟨(R u21 Z1084 21),Z2165,(R u121 Z2931 121),(R u21 Z1084 21)⟩⟩,⟨⟨(R u75 (R u65 Z116 65) 75),Z1557,Z2398,Z3263⟩,⟨(R u91 (R u75 Z558 75) 91),(R Z1788 u33 33),(R Z2615 u179 179),Z3825⟩,⟨(R Z931 u81 81),(R u101 Z1996 101),Z2812,Z4070⟩,⟨(R u85 Z1159 85),Z2251,(R u60 (R u57 Z2947 57) 60),(R u85 Z1159 85)⟩⟩,⟨⟨(R Z193 u76 76),(R u91 Z1592 91),Z2424,Z3322⟩,⟨Z710,(R (R Z1839 u44 44) u164 164),(R u60 Z2652 60),(R (R Z3931 u12 12) u76 76)⟩,⟨(R u91 Z980 91),Z2045,(R Z2853 u117 117),Z4120⟩,⟨Z1219,Z2332,(R u60 (R u57 Z3000 57) 60),Z1219⟩⟩,⟨⟨Z404,(R (R Z1658 u92 92) u94 94),Z2470,Z3525⟩,⟨Z793,Z1870,Z2680,Z3959⟩,⟨(R Z1037 u92 92),(R u121 Z2096 121),Z2903,Z4146⟩,⟨Z1288,Z2354,(R u57 Z3117 57),Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z1496 u94 94),Z2382,Z3211⟩,⟨Z503,(R Z1759 u97 97),(R Z2567 u178 178),Z3670⟩,⟨(R Z908 u17 17),(R u101 Z1941 101),Z2792,Z4033⟩,⟨(R u85 Z1108 85),Z2169,(R u121 Z2935 121),(R u85 Z1108 85)⟩⟩,⟨⟨Z141,Z1573,Z2402,Z3298⟩,⟨Z647,Z1798,Z2627,(R (R Z3895 u12 12) u76 76)⟩,⟨Z942,Z2019,Z2823,Z4077⟩,⟨Z1180,(R (R Z2273 u76 76) u124 124),(R u57 Z2951 57),Z1180⟩⟩,⟨⟨(R Z297 u69 69),(R u91 Z1598 91),Z2430,Z3415⟩,⟨(R Z723 u94 94),Z1845,(R u60 Z2656 60),(R (R Z3938 u12 12) u76 76)⟩,⟨Z990,Z2051,Z2859,Z4125⟩,⟨Z1223,Z2340,(R u57 Z3011 57),Z1223⟩⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z1726,Z2483,Z3598⟩,⟨Z806,(R u101 Z1891 101),Z2689,Z3966⟩,⟨(R u21 Z1044 21),Z2117,Z2909,Z4153⟩,⟨Z1305,Z2361,(R u121 Z3138 121),Z1305⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R Z1338 u92 92),Z2368,(R (R Z3179 u64 64) u190 190)⟩,⟨Z459,(R Z1735 u33 33),(R u57 Z2490 57),Z3613⟩,⟨Z817,(R u37 Z1908 37),Z2753,Z3974⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R Z2140 u44 44) u170 170),(R u57 Z2919 57),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u65 Z71 65),Z1515,Z2388,(R (R Z3236 u64 64) u191 191)⟩,⟨(R Z508 u76 76),Z1770,Z2589,Z3752⟩,⟨Z924,(R u37 Z1969 37),Z2797,Z4043⟩,⟨(R u21 Z1131 21),(R (R (R Z2194 u11 11) u44 44) u171 171),(R u121 Z2940 121),(R u21 Z1131 21)⟩⟩,⟨⟨Z177,(R u91 Z1584 91),Z2412,Z3306⟩,⟨(R Z665 u69 69),Z1811,Z2645,(R (R Z3919 u12 12) u76 76)⟩,⟨(R u91 Z967 91),Z2030,Z2839,Z4107⟩,⟨Z1202,(R u101 Z2304 101),(R u121 Z2977 121),Z1202⟩⟩,⟨⟨Z335,Z1641,Z2437,Z3495⟩,⟨Z774,Z1859,(R u60 Z2664 60),Z3949⟩,⟨(R u28 Z1006 28),Z2060,(R (R Z2881 u64 64) u184 184),Z4133⟩,⟨(R u57 Z1245 57),Z2345,(R u121 Z3039 121),(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u91 (R u75 Z1386 75) 91),Z2372,(R (R Z3184 u64 64) u190 190)⟩,⟨Z478,Z1751,Z2541,Z3644⟩,⟨(R Z824 u76 76),(R u37 Z1913 37),Z2767,Z4019⟩,⟨(R u21 Z1080 21),Z2156,(R u57 Z2926 57),(R u21 Z1080 21)⟩⟩,⟨⟨(R u1 Z100 1),Z1520,Z2392,Z3260⟩,⟨(R u91 (R u75 Z554 75) 91),Z1782,Z2593,Z3816⟩,⟨Z928,(R u101 Z1986 101),(R Z2804 u117 117),Z4067⟩,⟨(R u21 Z1144 21),(R u75 Z2214 75),(R u121 Z2944 121),(R u21 Z1144 21)⟩⟩,⟨⟨(R Z188 u76 76),Z1588,Z2417,(R Z3313 u124 124)⟩,⟨Z674,Z1818,(R u60 Z2649 60),(R (R Z3928 u12 12) u76 76)⟩,⟨(R u91 Z971 91),Z2042,Z2849,Z4115⟩,⟨Z1215,Z2325,(R u121 Z2981 121),Z1215⟩⟩,⟨⟨Z401,(R (R Z1655 u92 92) u94 94),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3517⟩,⟨Z786,Z1867,Z2676,Z3953⟩,⟨Z1019,(R u57 Z2070 57),Z2890,Z4140⟩,⟨(R u121 Z1271 121),Z2349,(R u57 Z3106 57),(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u60 (R u28 Z1412 28) 60),Z2377,(R Z3208 u94 94)⟩,⟨Z492,Z1755,(R Z2562 u178 178),Z3665⟩,⟨Z901,(R u101 Z1936 101),(R Z2776 u53 53),Z4026⟩,⟨(R u21 Z1085 21),Z2166,(R u121 Z2932 121),(R u21 Z1085 21)⟩⟩,⟨⟨(R u65 Z118 65),Z1562,Z2399,Z3292⟩,⟨(R (R u75 Z560 75) u76 76),(R Z1791 u33 33),(R Z2616 u179 179),Z3854⟩,⟨(R Z932 u81 81),(R u101 Z1998 101),Z2813,Z4071⟩,⟨(R u85 Z1166 85),Z2254,(R u60 (R u57 Z2948 57) 60),(R u85 Z1166 85)⟩⟩,⟨⟨Z284,Z1595,Z2425,Z3327⟩,⟨Z715,(R (R Z1842 u44 44) u164 164),Z2653,(R (R Z3932 u12 12) u76 76)⟩,⟨(R u91 Z982 91),Z2048,(R Z2855 u117 117),Z4122⟩,⟨Z1220,Z2335,(R u60 (R u57 Z3001 57) 60),Z1220⟩⟩,⟨⟨Z405,Z1712,Z2477,Z3545⟩,⟨Z797,(R u37 Z1875 37),Z2683,Z3960⟩,⟨(R Z1039 u92 92),(R u121 Z2100 121),Z2906,Z4147⟩,⟨(R u28 Z1289 28),Z2356,(R u57 Z3118 57),(R u28 Z1289 28)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1504,Z2383,(R (R Z3232 u64 64) u191 191)⟩,⟨Z504,(R Z1760 u97 97),Z2574,Z3689⟩,⟨Z920,Z1958,Z2793,Z4035⟩,⟨(R u85 Z1109 85),Z2170,(R u121 Z2936 121),(R u85 Z1109 85)⟩⟩,⟨⟨Z147,(R Z1574 u27 27),Z2404,Z3299⟩,⟨Z648,Z1799,Z2639,Z3900⟩,⟨Z943,Z2022,Z2824,Z4078⟩,⟨Z1182,(R (R Z2274 u76 76) u124 124),(R u57 Z2952 57),Z1182⟩⟩,⟨⟨(R Z326 u5 5),Z1599,Z2431,Z3418⟩,⟨Z724,Z1846,(R u60 Z2658 60),(R (R Z3939 u12 12) u76 76)⟩,⟨(R u28 Z991 28),Z2054,Z2862,Z4126⟩,⟨Z1225,Z2341,(R u57 Z3013 57),Z1225⟩⟩,⟨⟨(R u65 Z437 65),Z1727,Z2484,Z3599⟩,⟨Z807,(R u101 Z1895 101),Z2692,Z3970⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2122,Z2910,Z4163⟩,⟨Z1322,Z2362,(R u121 Z3143 121),Z1322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1339 u94 94),Z2369,(R (R Z3180 u64 64) u190 190)⟩,⟨Z466,(R Z1737 u33 33),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3632⟩,⟨Z818,(R u37 Z1910 37),Z2764,Z3977⟩,⟨Z1076,(R (R Z2141 u44 44) u170 170),(R u57 Z2921 57),Z1076⟩⟩,⟨⟨Z87,Z1516,Z2389,Z3246⟩,⟨(R Z509 u76 76),Z1771,Z2590,Z3756⟩,⟨Z925,(R u37 Z1970 37),(R Z2800 u117 117),Z4046⟩,⟨(R u21 Z1133 21),(R (R (R Z2195 u11 11) u44 44) u171 171),(R u121 Z2941 121),(R u21 Z1133 21)⟩⟩,⟨⟨Z179,(R u91 Z1585 91),Z2413,Z3310⟩,⟨(R Z666 u69 69),(R Z1813 u97 97),Z2646,(R (R Z3922 u12 12) u76 76)⟩,⟨Z968,Z2031,Z2840,Z4110⟩,⟨Z1203,(R u101 Z2310 101),(R u121 Z2978 121),Z1203⟩⟩,⟨⟨(R Z352 u69 69),Z1642,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3496⟩,⟨Z777,Z1862,(R u60 Z2665 60),Z3950⟩,⟨(R u28 Z1007 28),Z2061,(R (R Z2884 u64 64) u184 184),Z4134⟩,⟨(R (R Z1256 u17 17) u27 27),Z2346,(R u121 (R u91 Z3040 91) 121),(R (R Z1256 u17 17) u27 27)⟩⟩⟩,⟨⟨⟨Z35,(R (R u91 Z1389 91) u92 92),Z2373,Z3205⟩,⟨Z479,Z1752,Z2547,Z3645⟩,⟨(R Z825 u76 76),(R u101 Z1932 101),Z2768,Z4022⟩,⟨(R u21 Z1081 21),Z2161,(R (R u57 Z2929 57) u185 185),(R u21 Z1081 21)⟩⟩,⟨⟨(R u1 Z104 1),Z1521,Z2394,Z3261⟩,⟨(R u91 (R u75 Z555 75) 91),Z1785,Z2594,Z3820⟩,⟨Z929,(R u101 Z1987 101),Z2806,Z4068⟩,⟨(R u85 Z1156 85),Z2217,(R u121 Z2945 121),(R u85 Z1156 85)⟩⟩,⟨⟨(R Z189 u76 76),Z1589,Z2418,(R Z3316 u124 124)⟩,⟨Z683,Z1819,Z2650,(R (R Z3929 u12 12) u76 76)⟩,⟨Z972,Z2043,Z2850,Z4116⟩,⟨Z1216,Z2329,(R u121 Z2982 121),Z1216⟩⟩,⟨⟨Z402,(R Z1656 u94 94),Z2466,Z3521⟩,⟨Z787,Z1868,Z2677,Z3954⟩,⟨Z1027,(R u57 Z2076 57),Z2899,Z4141⟩,⟨(R u121 (R u91 Z1274 91) 121),Z2351,(R u57 Z3111 57),(R u121 (R u91 Z1274 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u21 Z1449 21),Z2379,(R Z3209 u94 94)⟩,⟨Z495,Z1756,(R Z2563 u178 178),Z3666⟩,⟨Z903,(R u101 Z1937 101),Z2790,Z4027⟩,⟨(R u85 Z1103 85),Z2167,(R u121 Z2933 121),(R u85 Z1103 85)⟩⟩,⟨⟨(R u75 (R u65 Z128 65) 75),Z1563,Z2400,Z3293⟩,⟨Z622,Z1796,(R Z2618 u179 179),Z3866⟩,⟨(R Z934 u81 81),Z2011,Z2814,Z4072⟩,⟨(R u85 Z1168 85),Z2260,(R u60 (R u57 Z2949 57) 60),(R u85 Z1168 85)⟩⟩,⟨⟨Z287,(R u91 Z1596 91),Z2427,Z3328⟩,⟨(R Z718 u94 94),(R (R Z1843 u44 44) u164 164),Z2654,(R (R Z3933 u12 12) u76 76)⟩,⟨(R Z985 u81 81),Z2049,(R Z2856 u117 117),Z4123⟩,⟨Z1221,Z2336,(R u60 (R u57 Z3002 57) 60),Z1221⟩⟩,⟨⟨Z406,Z1723,Z2480,Z3560⟩,⟨(R Z798 u12 12),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2685,Z3963⟩,⟨(R Z1040 u92 92),(R u121 Z2102 121),Z2907,Z4150⟩,⟨Z1294,Z2358,(R u121 Z3132 121),Z1294⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1507,Z2385,(R (R Z3233 u64 64) u191 191)⟩,⟨Z505,(R Z1761 u97 97),Z2580,Z3694⟩,⟨Z921,(R u37 Z1959 37),Z2794,Z4038⟩,⟨(R u85 Z1112 85),(R (R Z2191 u44 44) u171 171),(R u121 Z2937 121),(R u85 Z1112 85)⟩⟩,⟨⟨Z160,(R u91 Z1580 91),Z2406,Z3300⟩,⟨Z651,Z1800,Z2641,Z3903⟩,⟨Z955,Z2025,(R Z2829 u53 53),Z4103⟩,⟨Z1188,(R (R Z2275 u76 76) u124 124),(R u57 Z2953 57),Z1188⟩⟩,⟨⟨Z331,Z1606,Z2432,Z3420⟩,⟨Z727,Z1848,Z2659,Z3940⟩,⟨(R u28 Z994 28),Z2055,Z2872,Z4129⟩,⟨Z1226,Z2342,(R u121 Z3036 121),Z1226⟩⟩,⟨⟨(R u65 Z440 65),Z1729,Z2485,Z3603⟩,⟨Z811,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z2694 u124 124),Z3971⟩,⟨(R u85 Z1060 85),Z2124,Z2911,Z4164⟩,⟨(R (R Z1335 u92 92) u94 94),Z2365,(R u121 Z3144 121),(R (R Z1335 u92 92) u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z1340 u92 92) u94 94),Z2370,(R (R Z3181 u64 64) u190 190)⟩,⟨Z469,Z1749,(R u121 Z2516 121),Z3635⟩,⟨Z819,(R u37 Z1911 37),Z2765,Z3979⟩,⟨(R u21 Z1077 21),(R (R Z2143 u44 44) u170 170),(R u57 Z2923 57),(R u21 Z1077 21)⟩⟩,⟨⟨Z88,Z1518,Z2390,Z3258⟩,⟨(R Z511 u76 76),Z1773,Z2591,Z3769⟩,⟨Z926,(R u37 Z1972 37),(R Z2802 u117 117),Z4048⟩,⟨(R u21 Z1140 21),(R u75 Z2203 75),(R u121 Z2942 121),(R u21 Z1140 21)⟩⟩,⟨⟨Z183,(R u91 Z1586 91),Z2414,(R Z3311 u124 124)⟩,⟨(R Z670 u69 69),(R Z1814 u97 97),Z2647,(R (R Z3923 u12 12) u76 76)⟩,⟨Z969,Z2034,Z2841,Z4112⟩,⟨Z1213,(R u101 Z2311 101),(R u121 Z2979 121),Z1213⟩⟩,⟨⟨(R Z376 u136 136),(R (R Z1653 u92 92) u94 94),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3501⟩,⟨Z781,Z1865,(R u60 Z2667 60),Z3951⟩,⟨(R Z1012 u148 148),Z2064,(R (R Z2885 u64 64) u184 184),Z4137⟩,⟨(R u121 (R u91 Z1265 91) 121),Z2347,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z1265 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u60 (R u28 Z1407 28) 60),Z2374,(R Z3206 u94 94)⟩,⟨(R Z480 u12 12),Z1753,Z2553,Z3661⟩,⟨Z883,(R u101 Z1933 101),Z2770,Z4024⟩,⟨(R u21 Z1083 21),Z2164,(R u121 Z2930 121),(R u21 Z1083 21)⟩⟩,⟨⟨(R u65 Z115 65),Z1553,Z2395,Z3262⟩,⟨(R u91 (R u75 Z557 75) 91),(R Z1787 u33 33),Z2606,Z3823⟩,⟨(R Z930 u81 81),(R u101 Z1995 101),Z2811,Z4069⟩,⟨(R u85 Z1157 85),Z2250,Z2946,(R u85 Z1157 85)⟩⟩,⟨⟨(R Z192 u76 76),(R u91 Z1591 91),Z2420,Z3321⟩,⟨Z698,Z1822,Z2651,(R (R Z3930 u12 12) u76 76)⟩,⟨(R u91 Z979 91),Z2044,Z2851,Z4117⟩,⟨Z1217,Z2330,Z2999,Z1217⟩⟩,⟨⟨Z403,(R Z1657 u92 92),Z2468,Z3524⟩,⟨Z792,Z1869,Z2679,Z3957⟩,⟨(R Z1036 u92 92),(R u121 Z2093 121),Z2901,Z4144⟩,⟨(R u121 (R u91 Z1277 91) 121),Z2353,(R u57 Z3112 57),(R u121 (R u91 Z1277 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u21 Z1456 21),Z2380,(R Z3210 u94 94)⟩,⟨Z502,Z1758,(R Z2565 u178 178),Z3668⟩,⟨(R Z904 u17 17),(R u101 Z1939 101),Z2791,Z4030⟩,⟨(R u85 Z1106 85),Z2168,(R u121 Z2934 121),(R u85 Z1106 85)⟩⟩,⟨⟨(R u75 (R u65 Z129 65) 75),Z1569,Z2401,Z3294⟩,⟨Z645,Z1797,(R Z2619 u179 179),Z3868⟩,⟨Z936,Z2016,Z2815,Z4075⟩,⟨(R u85 Z1170 85),(R (R Z2272 u76 76) u124 124),(R u60 (R u57 Z2950 57) 60),(R u85 Z1170 85)⟩⟩,⟨⟨Z288,(R u91 Z1597 91),Z2428,Z3390⟩,⟨(R Z720 u94 94),(R (R Z1844 u44 44) u164 164),(R u60 Z2655 60),(R (R Z3936 u12 12) u76 76)⟩,⟨Z989,Z2050,(R Z2858 u117 117),Z4124⟩,⟨Z1222,Z2339,(R u57 Z3010 57),Z1222⟩⟩,⟨⟨(R u1 Z414 1),Z1724,Z2482,Z3561⟩,⟨Z805,(R u101 Z1889 101),Z2686,Z3964⟩,⟨(R Z1041 u92 92),(R u121 Z2109 121),Z2908,Z4152⟩,⟨(R u28 Z1299 28),Z2359,(R u121 Z3137 121),(R u28 Z1299 28)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1510,Z2386,(R (R Z3234 u64 64) u191 191)⟩,⟨(R Z506 u76 76),(R Z1763 u97 97),Z2586,Z3742⟩,⟨Z922,(R u37 Z1960 37),Z2795,Z4041⟩,⟨(R Z1128 u94 94),(R (R (R Z2192 u11 11) u44 44) u171 171),(R u121 Z2938 121),(R Z1128 u94 94)⟩⟩,⟨⟨Z173,Z1582,Z2409,Z3304⟩,⟨Z654,Z1801,Z2642,Z3917⟩,⟨(R (R Z957 u17 17) u27 27),Z2028,Z2837,Z4104⟩,⟨Z1189,(R u37 Z2278 37),(R u57 Z2954 57),Z1189⟩⟩,⟨⟨Z333,(R (R Z1630 u64 64) u160 160),Z2433,Z3471⟩,⟨(R u75 Z751 75),Z1851,(R u60 Z2661 60),Z3943⟩,⟨(R u28 Z1000 28),Z2056,Z2875,Z4131⟩,⟨Z1228,Z2343,(R u121 Z3037 121),Z1228⟩⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z1732,Z2486,Z3604⟩,⟨Z812,(R u37 Z1906 37),(R Z2695 u124 124),Z3972⟩,⟨(R u85 Z1062 85),Z2135,(R u57 Z2915 57),Z4167⟩,⟨(R (R Z1336 u92 92) u94 94),Z2366,Z3158,(R (R Z1336 u92 92) u94 94)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)

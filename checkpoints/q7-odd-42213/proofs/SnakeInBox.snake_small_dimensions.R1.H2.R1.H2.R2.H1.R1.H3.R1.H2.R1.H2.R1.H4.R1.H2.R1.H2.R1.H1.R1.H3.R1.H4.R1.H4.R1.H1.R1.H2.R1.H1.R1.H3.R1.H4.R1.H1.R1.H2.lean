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
private def s2720568 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15302295652) (lf 57349) (lf 57349)) (lf 132503030849705) (lf 9003002017000365523092) (lf 141303419347153)) (node (node (lf 918828892453732493) (lf 15772336214) (lf 918828892453732493) (lf 918828892453732493)) (lf 106115624206496) (lf 121510330736797) (lf 8523833435)) (node (lf 837756402579759250) (lf 468418346611163204) (lf 8302034753247350751392) (lf 3195179)) (node (lf 1368103) (lf 14966972615) (lf 909419) (lf 117658213859356))) (node (node (node (lf 4630814725) (lf 1925312) (lf 4630814725) (lf 4630814725)) (lf 12550840499) (lf 119311441764553) (lf 1007667)) (node (node (lf 7674638256168252833928) (lf 139653278580836) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 46734412161093) (lf 69825498701903) (lf 9445872513900345131228)) (node (lf 1302559) (lf 8560262138234951729288) (lf 128108474179749) (lf 3342661)) (node (lf 1044931881915957412) (lf 101553901283135817486237712) (lf 110016824881924623630434348) (lf 116558836432926))) (node (node (node (lf 4765048839) (lf 876611) (lf 4765048839) (lf 4765048839)) (lf 4228358203) (lf 1810525) (lf 1728691)) (node (lf 117110136283283) (lf 125908377247941) (lf 123710025162959) (lf 9445881518900173848766)) (node (lf 53328528777233) (lf 1053962173398220994) (lf 131407143297191) (lf 3178861)) (node (lf 1417261) (lf 8855446076609906966728) (lf 62129856897103) (lf 14227767331))) (node (node (node (lf 92918464454791) (lf 131954818023496) (lf 92918464454791) (lf 92918464454791)) (lf 12953575599) (lf 68725718491165) (lf 1040503)) (node (lf 1761415) (lf 98531217785703672605851654) (lf 53332690051153) (lf 3227907)) (node (lf 811043) (lf 15906480269) (lf 7584161865) (lf 117657408552976)) (node (lf 4228243495) (lf 14430134419) (lf 131407143362735) (lf 14362673238)))) (node (node (node (node (lf 9518817198302440767492) (lf 16107602032) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 97318390276241) (lf 531476438915366982) (lf 9445818464107210014896)) (node (node (lf 96217938927759) (lf 125359358771296) (lf 96217938927759) (lf 96217938927759)) (lf 1153027620231053472) (lf 8265136760400524181660) (lf 16980598971)) (node (lf 33537319477275) (lf 114912455614661) (lf 9445746396616225063072) (lf 3195187)) (node (lf 127005338443943) (lf 16040714383) (lf 1958123) (lf 10469859356))) (node (node (node (lf 13221568645) (lf 13422362691) (lf 13221568645) (lf 13221568645)) (lf 12550824083) (lf 119311374647496) (lf 2056437)) (node (node (lf 10403094675) (lf 138553901154406) (lf 10403094675) (lf 10403094675)) (lf 55530236715013) (lf 52232909938719) (lf 1139548161054703836)) (node (lf 10805829787) (lf 745551) (lf 8707908163813707907236) (lf 3162443)) (node (lf 483373) (lf 132506252353743) (lf 132507057823917) (lf 126454441230366))) (node (node (node (lf 13355786375) (lf 16107724912) (lf 13355786375) (lf 13355786375)) (lf 8254906427) (lf 68725718605909) (lf 958565)) (node (lf 117110136283269) (lf 7822338331541218279556) (lf 123710025097375) (lf 141304359002305)) (node (lf 123705863954589) (lf 7315529805) (lf 9076870068535266164902) (lf 3285391)) (node (lf 4094009381) (lf 8855446076609906933904) (lf 69826438291535) (lf 15435874339))) (node (node (node (lf 110510650499205) (lf 123159530176596) (lf 110510650499205) (lf 110510650499205)) (lf 140200686117039) (lf 139103322218715) (lf 8523800663)) (node (lf 172041) (lf 113812943986823) (lf 53332622934048) (lf 3350935)) (node (lf 95119098552453) (lf 6376005711) (lf 132506789404873) (lf 131951059927056)) (node (lf 12819243183) (lf 522468140014780484) (lf 9372026984762365821102) (lf 1376363)))) (node (node (node (node (lf 1204359) (lf 1597632) (lf 1204359) (lf 1204359)) (lf 132503030833297) (lf 64877494984774) (lf 9445818463007429755056)) (node (node (lf 927837190414786694) (lf 131956428636256) (lf 927837190414786694) (lf 927837190414786694)) (lf 581699) (lf 9298167940976408625308) (lf 2072701)) (node (lf 121506840682651) (lf 128107668906183) (lf 1053968771944571074) (lf 3309885)) (node (lf 15503581351) (lf 62128917192783) (lf 68727060930661) (lf 139648446742556))) (node (node (node (lf 11074183301) (lf 14362001475) (lf 11074183301) (lf 11074183301)) (lf 134152566751380) (lf 6376104027) (lf 2056439)) (node (node (lf 1946329107) (lf 16912449643) (lf 1946329107) (lf 1946329107)) (lf 97926681079912863791333380) (lf 69825364418591) (lf 572024230805094462)) (node (lf 2214846493) (lf 1679555) (lf 1892455) (lf 3293515)) (node (lf 10994736881380318609442) (lf 132505178579145) (lf 139104127590605) (lf 138549069316126))) (node (node (node (lf 13356032135) (lf 17047249022) (lf 13356032135) (lf 13356032135)) (lf 1423171021246398492) (lf 68725987057749) (lf 7852564565)) (node (lf 954862087049461892) (lf 47834058006599) (lf 140202699612319) (lf 141304224686305)) (node (lf 123705863938193) (lf 3984911095072614285324) (lf 7047274597) (lf 3187075)) (node (lf 15906250925) (lf 6107603027) (lf 140203907735783) (lf 16912449571))) (node (node (node (lf 900812294115631238) (lf 15772319828) (lf 900812294115631238) (lf 900812294115631238)) (lf 140200551866527) (lf 139103053766813) (lf 2089207)) (node (lf 87421711769747) (lf 127008023109831) (lf 123710025212065) (lf 3227941)) (node (lf 125905424130181) (lf 5302181903) (lf 132506789388457) (lf 10469269532)) (node (lf 16040583343) (lf 119311307530389) (lf 508967238281003088) (lf 17047027838)))) (node (node (node (node (lf 1089541) (lf 15033958496) (lf 1089541) (lf 1089541)) (lf 132504104607889) (lf 14967054551) (lf 1007735)) (node (node (lf 6493974569610265067656) (lf 15301697636) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1630403) (lf 53332690034719) (lf 563017031415988284)) (node (lf 990879889489084564) (lf 128107668971721) (lf 4280131071041755430980) (lf 3350935)) (node (lf 128104447402149) (lf 62128917192777) (lf 68727060930605) (lf 12886196254))) (node (node (node (lf 1105927) (lf 15301640259) (lf 1105927) (lf 1105927)) (lf 1564851) (lf 14832853203) (lf 2056403)) (node (node (lf 5704425477) (lf 138554572243056) (lf 5704425477) (lf 5704425477)) (lf 112713432342661) (lf 105785658223678075989245982) (lf 9445881521099734106334)) (node (lf 6509830175) (lf 1794255) (lf 4353927054535982596134) (lf 3178845)) (node (lf 1532079) (lf 132506252353737) (lf 9298240007368015970476) (lf 1572899))) (node (node (node (lf 1140924421) (lf 125357748158536) (lf 1140924421) (lf 1140924421)) (lf 1432179320012783646) (lf 68725987057693) (lf 16443547861)) (node (lf 1761427) (lf 56629748359175) (lf 140202699514015) (lf 1157564759124345056)) (node (lf 1008894837821505680) (lf 14832738501) (lf 7047274569) (lf 12080775184)) (node (lf 1062946280693858444) (lf 14430150867) (lf 140203907735727) (lf 1376323))) (node (node (node (lf 86321394720901) (lf 123159664394326) (lf 86321394720901) (lf 86321394720901)) (lf 140200551768223) (lf 139103322218701) (lf 2056315)) (node (lf 120407060603027) (lf 8486466157489704943750) (lf 123709890896033) (lf 3227943)) (node (lf 125906229436549) (lf 14027448519) (lf 1080992019110461608) (lf 10469531676)) (node (lf 62125695688721) (lf 9003002018649834406084) (lf 132507192107217) (lf 13423247432))))) (node (node (node (node (node (lf 286725) (lf 15436513382) (lf 286725) (lf 286725)) (lf 106114751783057) (lf 9003002018649834291348) (lf 141303419347121)) (node (node (lf 918828892453707908) (lf 131955757547606) (lf 918828892453707908) (lf 918828892453707908)) (lf 140750441922736) (lf 139103053717661) (lf 8523833403)) (node (lf 981871590655615122) (lf 468414498119122952) (lf 9445746397716005191840) (lf 3244331)) (node (lf 1324083581831888902) (lf 16040714439) (lf 876643) (lf 123155772080156))) (node (node (node (lf 9463472261) (lf 16107700336) (lf 9463472261) (lf 9463472261)) (lf 12148170899) (lf 123709622509769) (lf 811091)) (node (node (lf 1204243) (lf 15435915366) (lf 1204243) (lf 1204243)) (lf 55530505183301) (lf 53332689936415) (lf 1153060609606975724)) (node (lf 34636831121435) (lf 8560262142083443769480) (lf 130307497435301) (lf 3162439)) (node (lf 1044928033423917192) (lf 123709085573321) (lf 110016824868412175078228012) (lf 117658348077086))) (node (node (node (lf 9597689991) (lf 1597547) (lf 9597689991) (lf 9597689991)) (lf 4094124083) (lf 53332555817045) (lf 9224480056518695862450)) (node (lf 99516339626117) (lf 117111747289221) (lf 140202833862871) (lf 9408965512754617893054)) (node (lf 6509830161) (lf 1679437) (lf 9076870068535266394310) (lf 3309933)) (node (lf 3288703013) (lf 8265082710607389065360) (lf 62129856897071) (lf 14362001443))) (node (node (node (lf 110510650499207) (lf 138551887888456) (lf 110510650499207) (lf 110510650499207)) (lf 12953575583) (lf 105180088500219139439820828) (lf 974951)) (node (lf 117658348568710) (lf 98531217821735768159698950) (lf 53332690051105) (lf 3252619)) (node (lf 1351717) (lf 8707854109071898083468) (lf 132506789404901) (lf 125353990062096)) (node (lf 7449468967) (lf 14698569875) (lf 140203773255855) (lf 15033761888)))) (node (node (node (node (lf 1106053) (lf 16912908412) (lf 1106053) (lf 1106053)) (lf 132503030833321) (lf 51682885648454) (lf 8892402629997261095088)) (node (node (lf 113810124972175) (lf 126458870415456) (lf 113810124972175) (lf 113810124972175)) (lf 140750441808032) (lf 9298167940976811344028) (lf 17114816731)) (node (lf 33537319477269) (lf 110514274869385) (lf 1859683) (lf 3277107)) (node (lf 11342766215) (lf 1712209) (lf 1925347) (lf 15771861020))) (node (node (node (lf 10000375941) (lf 13423370312) (lf 10000375941) (lf 10000375941)) (lf 134702322458773) (lf 123159866687688) (lf 2007267)) (node (node (lf 14161191059) (lf 139653412798566) (lf 14161191059) (lf 14161191059)) (lf 55531042086981) (lf 69825364451359) (lf 1153060609204256988)) (node (lf 14966595743) (lf 745539) (lf 9003056068993060733092) (lf 3195211)) (node (lf 876589) (lf 123709085573265) (lf 139104396091597) (lf 10604077086))) (node (node (node (lf 1171591) (lf 16912449603) (lf 1171591) (lf 1171591)) (lf 1126004372998078618) (lf 51133398294557) (lf 958549)) (node (lf 810733704834072708) (lf 8412634141899923931268) (lf 140202833862815) (lf 141304358904033)) (node (lf 106113677910161) (lf 6241755205) (lf 9076870067985174806694) (lf 3309935)) (node (lf 7315234853) (lf 8855446076609772716176) (lf 69826438291503) (lf 876579))) (node (node (node (lf 110512261111941) (lf 125358553464916) (lf 110512261111941) (lf 110512261111941)) (lf 140200686117023) (lf 123709890977949) (lf 7986798679)) (node (lf 2147647496) (lf 127008023060679) (lf 53332622835744) (lf 3178761)) (node (lf 125905692598437) (lf 7449747535) (lf 132506789404841) (lf 138548129792016)) (node (lf 16040468655) (lf 522468140014780436) (lf 9372022478413690945710) (lf 1925288)))) (node (node (node (node (lf 1597575) (lf 13423345736) (lf 1597575) (lf 1597575)) (lf 106114751733905) (lf 119311441748167) (lf 1007733)) (node (node (lf 927837191354310790) (lf 138553498501216) (lf 927837191354310790) (lf 927837191354310790)) (lf 680003) (lf 1826911) (lf 68727732019293)) (node (lf 121506572230797) (lf 128106595147913) (lf 1876069) (lf 3211583)) (node (lf 15503515783) (lf 53331750395977) (lf 62129722662989) (lf 10603487262))) (node (node (node (lf 13221666949) (lf 14362894422) (lf 13221666949) (lf 13221666949)) (lf 1098977826827436180) (lf 8255168603) (lf 2023635)) (node (node (lf 5704425491) (lf 16913358972) (lf 5704425491) (lf 5704425491)) (lf 97926681115943859833552900) (lf 69825364353055) (lf 572024230804963390)) (node (lf 18144022470673) (lf 1794253) (lf 61029808365639) (lf 3342667)) (node (lf 1433773) (lf 114912724066449) (lf 139104127590573) (lf 139648580960286))) (node (node (node (lf 1122313) (lf 116561655005256) (lf 1122313) (lf 1122313)) (lf 1564735) (lf 53332555767837) (lf 16980549861)) (node (lf 954862087519248516) (lf 56630151028807) (lf 140202699579599) (lf 141304224686273)) (node (lf 123708011454621) (lf 14027432133) (lf 57731273498697) (lf 3219847)) (node (lf 11611185293) (lf 5704933395) (lf 132507192058063) (lf 17046683683))) (node (node (node (lf 900812294115631236) (lf 131955623329876) (lf 900812294115631236) (lf 900812294115631236)) (lf 12819226783) (lf 123709890928845) (lf 16577781975)) (node (lf 102815008792731) (lf 127008023044231) (lf 123709890961617) (lf 3260709)) (node (lf 99517413499013) (lf 7449862223) (lf 128108474212521) (lf 11275567132)) (node (lf 16040452239) (lf 121510330785941) (lf 508967238281003056) (lf 1573044)))) (node (node (node (node (lf 4630585349) (lf 15302393956) (lf 4630585349) (lf 4630585349)) (lf 8855234388183685070992) (lf 14967038151) (lf 974931)) (node (node (lf 7674566190327676371080) (lf 15772450916) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1728707) (lf 53332690001999) (lf 563017030879117372)) (node (lf 990879889489084556) (lf 8560262142083443769540) (lf 4280131071041755430948) (lf 3178821)) (node (lf 128104984289447) (lf 53331750363153) (lf 68726792429645) (lf 10603749406))) (node (node (node (lf 2617319431) (lf 15302418532) (lf 2617319431) (lf 2617319431)) (lf 1564839) (lf 16846135515) (lf 2056371)) (node (node (lf 10182981046450943836164) (lf 139654083887216) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 125908377215173) (lf 123710025195735) (lf 9445881521099734106302)) (node (lf 53328528793617) (lf 1925327) (lf 4353900032388126785574) (lf 3277149)) (node (lf 1925295) (lf 123709085524113) (lf 9298226494919463764140) (lf 548899))) (node (node (node (lf 4899020805) (lf 126457259802696) (lf 4899020805) (lf 4899020805)) (lf 12953575611) (lf 68725718556749) (lf 16443547829)) (node (lf 1302663) (lf 56630687948871) (lf 8265145767599913156766) (lf 1157563658807279808)) (node (lf 303139) (lf 15906480325) (lf 7584161893) (lf 12886081552)) (node (lf 3288719399) (lf 14698586323) (lf 132507191861423) (lf 1597608))) (node (node (node (lf 95118293082253) (lf 125358687682646) (lf 95118293082253) (lf 95118293082253)) (lf 106115691323553) (lf 123709890863261) (lf 8523849851)) (node (lf 120409073885339) (lf 1646665) (lf 141302345474209) (lf 3260711)) (node (lf 1026919682631073957) (lf 14966989007) (lf 1049465172316979368) (lf 13087506460)) (node (lf 62125695672337) (lf 8117540287063797563540) (lf 132507192107185) (lf 14228553812))))) (node (node (node (node (node (lf 155655) (lf 1474667) (lf 155655) (lf 155655)) (lf 132504104607919) (lf 1761367) (lf 132507057660081)) (node (node (lf 17043571204103) (lf 138552827412566) (lf 17043571204103) (lf 17043571204103)) (lf 140750441922720) (lf 139103053652125) (lf 17114833147)) (node (lf 981886983952621714) (lf 468418346611163144) (lf 9445746397716005126304) (lf 3309867)) (node (lf 11745435815) (lf 16040845519) (lf 1007723) (lf 125354795368476))) (node (node (node (lf 10000343173) (lf 16913006716) (lf 10000343173) (lf 10000343173)) (lf 1532083) (lf 123709622493385) (lf 4501537042519412064306)) (node (node (lf 3422724115) (lf 15772467302) (lf 3422724115) (lf 3422724115)) (lf 55531042054213) (lf 69825498701855) (lf 1153060609606975708)) (node (lf 52231030448159) (lf 8560262142083443753096) (lf 9003074085041039229124) (lf 3211591)) (node (lf 1044931881915957384) (lf 132505178595529) (lf 139104396091621) (lf 123155906297886))) (node (node (node (lf 1122439) (lf 1925315) (lf 1122439) (lf 1122439)) (lf 8254890043) (lf 68725987057755) (lf 2007157)) (node (lf 117108525670533) (lf 125908377182341) (lf 123710025162911) (lf 141304359002353)) (node (lf 88521357631633) (lf 5436448837) (lf 9076870068535266394278) (lf 3211631)) (node (lf 4094042157) (lf 8855378520966094717072) (lf 69826572574799) (lf 15033172003))) (node (node (node (lf 110512261111943) (lf 139651399532616) (lf 110512261111943) (lf 110512261111943)) (lf 17114341567) (lf 105181121531399715726917660) (lf 974935)) (node (lf 2214764553) (lf 118211393167559) (lf 53332689952801) (lf 3293443)) (node (lf 1315075282931302404) (lf 1695823) (lf 128108608659657) (lf 126453501706256)) (node (lf 7449600047) (lf 1744981) (lf 9372026984762366017742) (lf 15302197348)))) (node (node (node (node (lf 1204357) (lf 17047126142) (lf 1204357) (lf 1204357)) (lf 106114751766673) (lf 64877494984786) (lf 9445818464107209818288)) (node (node (lf 113811198828687) (lf 15033262176) (lf 113811198828687) (lf 113811198828687)) (lf 1597507) (lf 9298167940976811278492) (lf 17114816699)) (node (lf 3394471143134332092428) (lf 128107132035271) (lf 6913040483) (lf 3309875)) (node (lf 15503532199) (lf 53331750412361) (lf 2056427) (lf 131951865233436))) (node (node (node (lf 11074117765) (lf 14227767363) (lf 11074117765) (lf 11074117765)) (lf 99517749035156) (lf 123159866671304) (lf 2007251)) (node (node (lf 1269907) (lf 16107044971) (lf 1269907) (lf 1269907)) (lf 55531042021381) (lf 69825364418639) (lf 2089087)) (node (lf 8191210140627843104910) (lf 12175328519692063703106) (lf 9003074083391570215076) (lf 3244363)) (node (lf 483375) (lf 132505178595473) (lf 139104396091565) (lf 15771877406))) (node (node (node (lf 1368199) (lf 16913031292) (lf 1368199) (lf 1368199)) (lf 68723570860061) (lf 68725718605853) (lf 8389566565)) (node (lf 954848892909928580) (lf 8412670172895966150788) (lf 140202699612375) (lf 141304358904001)) (node (lf 123708011454623) (lf 7315497029) (lf 1908841) (lf 3342703)) (node (lf 7315365933) (lf 1728595) (lf 110620845065368920025317422) (lf 1925155))) (node (node (node (lf 110512261177481) (lf 126458065109076) (lf 110512261177481) (lf 110512261177481)) (lf 12819325087) (lf 139103053766869) (lf 17114783975)) (node (lf 50029859676187) (lf 118210990497927) (lf 53332488618016) (lf 3227925)) (node (lf 99517145063557) (lf 6375989319) (lf 128108608430249) (lf 139647641436176)) (node (lf 12819226791) (lf 522464291522641940) (lf 1974385) (lf 16107503728)))) (node (node (node (node (lf 1597587) (lf 14228652116) (lf 1597587) (lf 1597587)) (lf 132504104607913) (lf 14564384979) (lf 958563)) (node (node (lf 1187857) (lf 139653010145376) (lf 1187857) (lf 1187857)) (lf 811075) (lf 53332690034775) (lf 563017031416119388)) (node (lf 121506840682645) (lf 128107668906181) (lf 59930162520133) (lf 3277119)) (node (lf 1035923583082487942) (lf 62127843418185) (lf 62129722662957) (lf 11275583518))) (node (node (node (lf 13221798021) (lf 15033172035) (lf 13221798021) (lf 13221798021)) (lf 1098977826827436180) (lf 4501428942933745877018) (lf 2023603)) (node (node (lf 1946329093) (lf 17046683755) (lf 1946329093) (lf 1946329093)) (lf 117111747322053) (lf 105784551419033653416149022) (lf 572024230268092478)) (node (lf 53328528793629) (lf 1925325) (lf 56631493189671) (lf 3178833)) (node (lf 1532077) (lf 132506252353741) (lf 139104127393965) (lf 1376291))) (node (node (node (lf 1140924423) (lf 117661166649416) (lf 1140924423) (lf 1140924423)) (lf 69823216705567) (lf 68725987057741) (lf 16980549845)) (node (lf 1302675) (lf 56630687899719) (lf 122609976598687) (lf 141304224555201)) (node (lf 123708011454609) (lf 14832771277) (lf 7584161895) (lf 85771570872336)) (node (lf 15906218149) (lf 6107619411) (lf 132507192058031) (lf 1474728))) (node (node (node (lf 24740957921293) (lf 138552693194836) (lf 24740957921293) (lf 24740957921293)) (lf 17114325167) (lf 139103322218709) (lf 2023655)) (node (lf 120407194837147) (lf 7896134315035445444742) (lf 123709890961569) (lf 3309861)) (node (lf 125906229502117) (lf 7449731087) (lf 132506789159081) (lf 12080873500)) (node (lf 8781505959783715618958) (lf 121510599237781) (lf 508967238012370992) (lf 1474627)))) (node (node (node (node (lf 2483200005) (lf 15436611686) (lf 2483200005) (lf 2483200005)) (lf 1378133375235407890) (lf 9076798002144061571270) (lf 1007715)) (node (node (lf 7674638256168252850316) (lf 131956697071716) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1859779) (lf 69825498701911) (lf 563013732344234044)) (node (lf 990878240020267148) (lf 7969930299079227113608) (lf 4280113054993776934948) (lf 3227973)) (node (lf 128104984289445) (lf 62127843385361) (lf 68726792429613) (lf 13087522846))) (node (node (node (lf 4764803079) (lf 15435874371) (lf 4764803079) (lf 4764803079)) (lf 2023591) (lf 14832853147) (lf 1859795)) (node (node (lf 99516339626131) (lf 139654889193596) (lf 99516339626131) (lf 99516339626131)) (lf 117111478853765) (lf 140202833862875) (lf 9445881521099733975230)) (node (lf 2214830097) (lf 1794243) (lf 4353927054535982366758) (lf 3211615)) (node (lf 1925307) (lf 132505178546321) (lf 1957999) (lf 1597475))) (node (node (node (lf 4899086345) (lf 13422649416) (lf 4899086345) (lf 4899086345)) (lf 106115691405471) (lf 51132995575837) (lf 16443416757)) (node (lf 14429708423) (lf 56630687883271) (lf 9371954918371161129118) (lf 3162371)) (node (lf 319523) (lf 15906611405) (lf 62129454227529) (lf 13087408144)) (node (lf 4228259887) (lf 14295916691) (lf 140203773452495) (lf 13423149128))) (node (node (node (lf 112710479126669) (lf 126458199326806) (lf 112710479126669) (lf 112710479126669)) (lf 141300197744817) (lf 139103322218653) (lf 8389615707)) (node (lf 102815008776339) (lf 44535120453701) (lf 141302345441441) (lf 3309863)) (node (lf 1026915284316102788) (lf 16040730831) (lf 1080992018976014504) (lf 109961632350236)) (node (lf 106114751783081) (lf 9003002018649834406036) (lf 132507192074417) (lf 14362771542))))) (node (node (node (node (node (lf 286727) (lf 1925300) (lf 286727) (lf 286727)) (lf 106114751766697) (lf 52232641470535) (lf 9445818464107210014928)) (node (node (lf 87420906365063) (lf 139652339056726) (lf 87420906365063) (lf 87420906365063)) (lf 1153027620231053472) (lf 9298167940976811344076) (lf 16980599003)) (node (lf 1286173) (lf 468418346611146760) (lf 9445746397715736690848) (lf 3326251)) (node (lf 96218610196615) (lf 14966972559) (lf 1941739) (lf 126454307012636))) (node (node (node (lf 11074084997) (lf 17047224446) (lf 11074084997) (lf 11074084997)) (lf 1466515) (lf 123159866687700) (lf 2023669)) (node (node (lf 1220755) (lf 131956831289446) (lf 1220755) (lf 1220755)) (lf 46734143692805) (lf 69825364451415) (lf 1153060609606910172)) (node (lf 423355959239458830) (lf 745549) (lf 9003074085041039229092) (lf 3227975)) (node (lf 1044931881915941000) (lf 114912858284177) (lf 132507057823949) (lf 125354929586206))) (node (node (node (lf 11208302727) (lf 16107044931) (lf 11208302727) (lf 11208302727)) (lf 4228341811) (lf 53332555816989) (lf 1024117)) (node (lf 117110136348821) (lf 8412670172896167502018) (lf 140202833862863) (lf 141304359002337)) (node (lf 106113677910173) (lf 6241787981) (lf 9076843046387410583718) (lf 3244399)) (node (lf 7315267629) (lf 8855446076609906966672) (lf 69826572574767) (lf 15301640227))) (node (node (node (lf 92918464454789) (lf 117661971955796) (lf 92918464454789) (lf 92918464454789)) (lf 106115691307167) (lf 123709890978005) (lf 8523800679)) (node (lf 270357) (lf 127007486189767) (lf 53332622934096) (lf 3326211)) (node (lf 99517413531813) (lf 5436465223) (lf 128108608659625) (lf 15771762704)) (node (lf 11879702695) (lf 51132995510293) (lf 8855513644349823500462) (lf 15436415078)))) (node (node (node (node (lf 1597573) (lf 1572931) (lf 1597573) (lf 1597573)) (lf 132504104607917) (lf 64877025181766) (lf 9445818464106941382832)) (node (node (lf 927828394321764486) (lf 15772418144) (lf 927828394321764486) (lf 927828394321764486)) (lf 565315) (lf 9298154428528259072156) (lf 9372081034554964132026)) (node (lf 88521223397525) (lf 114912455614601) (lf 15504023779) (lf 3178813)) (node (lf 127004935774343) (lf 62127843434569) (lf 1941613) (lf 138548935098396))) (node (node (node (lf 13221601413) (lf 14228676692) (lf 13221601413) (lf 13221601413)) (lf 134152566751396) (lf 1794139) (lf 2007219)) (node (node (lf 1220629) (lf 16108052592) (lf 1220629) (lf 1220629)) (lf 97926090784102505085681668) (lf 52232641437727) (lf 572024230805094494)) (node (lf 1318945) (lf 1695949) (lf 9003074085041038983332) (lf 3260747)) (node (lf 876603) (lf 123709085556937) (lf 132507057627309) (lf 131951999451166))) (node (node (node (lf 1630343) (lf 17046683715) (lf 1630343) (lf 1630343)) (lf 68723570745373) (lf 53332555767885) (lf 8389566549)) (node (lf 954862087519248530) (lf 1630279) (lf 122610245099679) (lf 141304358772929)) (node (lf 106113677893777) (lf 7315628109) (lf 62129454243941) (lf 3252619)) (node (lf 11879686309) (lf 5839167571) (lf 110621361578709332567638062) (lf 16107044899))) (node (node (node (lf 900799099506311300) (lf 14227955796) (lf 900799099506311300) (lf 900799099506311300)) (lf 17114325179) (lf 121510733455517) (lf 17114783959)) (node (lf 10404369013426366930962) (lf 127007083520135) (lf 141302345490653) (lf 3326235)) (node (lf 125906229469349) (lf 7449731143) (lf 132506789388489) (lf 86871887822876)) (node (lf 16040452263) (lf 522468140014665748) (lf 62129856946257) (lf 16912810108)))) (node (node (node (node (lf 106662426886276) (lf 14362869846) (lf 106662426886276) (lf 106662426886276)) (lf 132503030800529) (lf 122610110881991) (lf 958547)) (node (node (lf 114910844559503) (lf 126459138850916) (lf 114910844559503) (lf 114910844559503)) (lf 1614019) (lf 69825498701915) (lf 563017031416119356)) (node (lf 720662262378037388) (lf 119310502109321) (lf 59930162274341) (lf 3309887)) (node (lf 97318121824421) (lf 62128917192781) (lf 68727060930637) (lf 12080889886))) (node (node (node (lf 7231862348606289805445) (lf 15033983072) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 134152566636692) (lf 14967087323) (lf 2056419)) (node (node (lf 5704491029) (lf 17047576702) (lf 5704491029) (lf 5704491029)) (lf 125907840344261) (lf 105785658228184424664121374) (lf 572022031244836926)) (node (lf 2214846481) (lf 1695939) (lf 4353927054535982596166) (lf 3211601)) (node (lf 1925293) (lf 123709085556881) (lf 8855504637150434525356) (lf 1474595))) (node (node (node (lf 4899020807) (lf 123158724870216) (lf 4899020807) (lf 4899020807)) (lf 69823216607263) (lf 53332555702301) (lf 16980549813)) (node (lf 14429708435) (lf 47833655336967) (lf 140202699579551) (lf 141303419248833)) (node (lf 864779649745649808) (lf 15906513101) (lf 62129454243913) (lf 9663963152)) (node (lf 15906218125) (lf 5839151123) (lf 140203907735759) (lf 1573032))) (node (node (node (lf 42333143932933) (lf 139652204838996) (lf 42333143932933) (lf 42333143932933)) (lf 17114325151) (lf 123709890928797) (lf 2023639)) (node (lf 102814874558611) (lf 8486430125394151096454) (lf 141302345474257) (lf 3326245)) (node (lf 125905692565637) (lf 4058707078566841466894) (lf 1080992019110461640) (lf 12886179868)) (node (lf 1450033) (lf 121510330671253) (lf 508966138500743216) (lf 1597620)))) (node (node (node (node (lf 4630683653) (lf 1572971) (lf 4630683653) (lf 4630683653)) (lf 1482931) (lf 123709622509781) (lf 1007699)) (node (node (lf 7674638256168252850312) (lf 138553766936676) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1613893) (lf 53332690001951) (lf 139105067180253)) (node (lf 990879889489035404) (lf 8560226109437932765320) (lf 4280131071041755185188) (lf 3293509)) (node (lf 792726454291169416) (lf 62128917192721) (lf 110016382146554406048989228) (lf 109961766567966))) (node (node (node (lf 4764852231) (lf 15436636262) (lf 4764852231) (lf 4764852231)) (lf 135252682358950) (lf 9224371956933029675162) (lf 1859763)) (node (lf 117108525670547) (lf 125907571875973) (lf 123710025195679) (lf 9445881521099197104318)) (node (lf 6509830173) (lf 1925339) (lf 131407277777063) (lf 3318163)) (node (lf 128655344124076) (lf 132506252353681) (lf 69826572574823) (lf 13422362659))) (node (node (node (lf 9740205138888510980100) (lf 15772221512) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 140200686117051) (lf 68725718556701) (lf 2023543)) (node (lf 1761439) (lf 98530627489893313900199942) (lf 1843297) (lf 3187075)) (node (lf 417827) (lf 14832738445) (lf 7047258185) (lf 116557896908816)) (node (lf 7449485359) (lf 14698602707) (lf 140203773452463) (lf 14228455508))) (node (node (node (lf 918828891648401540) (lf 14362173526) (lf 918828891648401540) (lf 918828891648401540)) (lf 141300197744801) (lf 139103053717709) (lf 8389615675)) (node (lf 120409073901723) (lf 40136939708425) (lf 9445746397716005191888) (lf 3162411)) (node (lf 1026919682631049348) (lf 14027448463) (lf 893035) (lf 116558702215196)) (node (lf 97318524493969) (lf 9002984002601856041108) (lf 132507057856721) (lf 15033860192))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x8da45fc2d50811 0x5cc116c22d0c5e 0x5b411648c18186 0x19ec35948c38186) (w 0x231e1e7840c918b 0x232634a861f07d1 0x97e12f8269037d 0x9a630d861f0d65)) (q (w 0x102a465c6cf0a11 0x1a9a205c4110c36 0x102a208c6ab0c52 0x134c20e46a7893e) (w 0xb5420546ab8cde 0x233e22a84e8919b 0x14a6294862b0a5d 0x1512048c1f30121))) (q (q (w 0x1ac2297c6350c7e 0x18e435c48d18b7e 0xcc16548d38c66 0x1a841fc83fd0b4a) (w 0x23561ed86550d0e 0x43e08780a90201 0xfee201862d07f5 0x1a62201c3cf07d5)) (q (w 0x189c11848d78cf6 0x32415e83fe91b3 0x1bee3a486fa91b7 0x224c412814d0f61) (w 0x97413381be91bb 0x2386286853691bf 0x238e34286c90d49 0x1a92472c7530e55)))) (q (q (q (w 0x195c47148e78d0a 0x23ae36388e691d3 0x206a476c5550be9 0x23be3eb88130ae6) (w 0xbac339818d0a8d 0x1f5c409881d11e3 0x15b440e48f3902e 0x23ce3eb881311e6)) (q (w 0x1aba47ac67b0d5d 0xfba47bc4090c3e 0x23e622983ef8c96 0x1ac247dc2b507f1) (w 0x1a1435148fd8cf6 0x5bc44d81be91ff 0x1a24125490182ce 0x24162a888889207))) (q (q (w 0x6fa483c6610d61 0x8541454909840e 0x24361b086a89217 0x1fea487c5a50821) (w 0x1cc2488c6570caa 0x6c419687050e7e 0x30411182309227 0xdc41ba88f6922b)) (q (w 0xdd610a828286e3 0x1c1a47bc6570d49 0x6fa383c1b10dd2 0x19541fe49178d12) (w 0x87c11849198906 0xc841a983229237 0x247e0e781be923b 0x248624285ab0821))))) (q (q (q (q (w 0x634491c6750a91 0x31c32a8230924b 0x24a613781be924f 0xa2a495c50d0a39) (w 0x1aca496c2150da6 0x1a1c21f492f8d02 0x1c1638281b09263 0x692499c5bf0d6d)) (q (w 0x183a49ac56d031e 0x3e421f49378dae 0x16fc29b40f987c6 0x85414443e38a1a) (w 0x16b410586109273 0x1e763ce80169277 0x24f610f86570461 0x24fe2ba82150349))) (q (q (w 0x1d124a0c2bb0a55 0x250e2e6832d11ca 0x1b824a2c6850d71 0x7542dc49478e9e) (w 0x69a4a4c5250a56 0x16e62dc81d103aa 0xcb400489470e59 0x252e3a7872c928f)) (q (w 0x2536334849d0811 0x10fa4a7c067034d 0x14924a8c0f508e2 0x16c429349538b62) (w 0x8a4344864292ab 0x256625284ea92af 0x1462373c6e90dcd 0x256e1f486e98c46)))) (q (q (q (w 0x24f24aec0bd1279 0x19ec34a495f8186 0x258e343864292c3 0x204a4b2c25b0509) (w 0x13b24b3c81b054a 0x16bc1a049698732 0xa64307860906f2 0x183c0e8860692d7)) (q (w 0x25be34681be92db 0x13aa4b8c1470515 0xa941f44973873e 0x25de05b877492eb) (w 0x224bcc38b09d9 0xa0a370c6e30dc2 0x20020f6c1ed03ce 0x1a52371c7f9054a))) (q (q (w 0x87c117497b869a 0x25fe10f880692fb 0x1ac20c4c189037d 0x3cc08d498184a6) (w 0x261610980a09307 0x25f24c3c2130501 0x8a4321498982ea 0x1c0c0d8498b8d1a)) (q (w 0x193c30c86948e07 0x263e0c687dc931b 0xcb24c8c61d0a31 0x187c34c472d8e5a) (w 0x3d607a843e9327 0x1df24abc3e112ad 0x16cc2934995816e 0x1b7c36e8008932f)))))) (q (q (q (q (q (w 0x1b7e13182808dbb 0xa024ccc45307d5 0x114c274499b83ee 0x267e09f84e8933b) (w 0x25ba4d0c2650d75 0x124c274496f8b1a 0x26960a582809347 0x14aa4d3c6850d75)) (q (w 0x164434a49a9858a 0x1b0a4d6c64d1357 0x53c08f49af84ee 0x26ce16283fa9363) (w 0x26d63f0849d0fe1 0xf744dbc2270c85 0x9c613886c29373 0x13a24ddc18d0fad))) (q (q (w 0x239439e49bd826a 0x12e625c88e5865a 0x102a138c68d04e1 0x14da4dfc2d50962) (w 0x3324e0c40f0c46 0x83412f49c3814e 0x8ba4e2c2850516 0x744351863b039e)) (q (w 0x25f401888d8938f 0x27a4e4c627043e 0x16fc35749cb8112 0x273e22f83ea939b) (w 0x2746006800b01c5 0x10724e9c5df037d 0x16fc2fa49d58982 0xf7c25d841c93af)))) (q (q (q (w 0x99426186bc93b3 0x19441f649db8cee 0x277e286853893bb 0x6d4110817d045d) (w 0x278e0b1822c93c3 0x244a4f2c3830bd1 0x15122e5c5c90b96 0x16fc4ef49e78a1e)) (q (w 0x27ae2df853893d3 0x83c1028965037d 0xebc28449658516 0x131428349ed88f2) (w 0xea4260850693df 0x27ce2c8869693e3 0x147a4fac38b0a11 0x12c43d849f78b22))) (q (q (w 0xc1a4fcc885117a 0x83446f49fb873a 0x7d24fec2850516 0x18ec11849ff8112) (w 0x280e16a853a9403 0x16f429b4a058a1a 0x235e32388d6940f 0x92a504c25b037d)) (q (w 0x19844624a0b81e6 0x8fa507c4b1141b 0x1472508c67104ca 0x9c1164a13853e) (w 0x2bc4f14a15804a 0x276e36789da942f 0x117c1e7864707d5 0x286e2d286a29433))))) (q (q (q (q (w 0x103a499c6611265 0x7a448f4a1d85aa 0x287e0248546923f 0x8c411b8221123d) (w 0x192c4e742378516 0x288e33288c69443 0x23d2512c4931419 0x12c45114a278b7e)) (q (w 0x18ac31f822e9453 0x8ca516c5271457 0x22517c62b0c7e 0x94c14246e78dce) (w 0x28ce1ce85f69463 0x268251ac25b123d 0x1e8251bc6290c4e 0x9d44944a398962))) (q (q (w 0x196c0bc823284eb 0x28ee0f7823e9253 0x28324ebc39d13ad 0x16fc2f94a3d84a6) (w 0x29062de86c2947f 0x1aa2521c50d0a75 0x2812522c58f0cf2 0x9941414a058cd6)) (q (w 0x29261298a0e948f 0x5f2525c96f0d75 0x15a41914a4d8576 0x237c1444a4f8772) (w 0x13411f4a51829a 0x295623a83fc94a7 0x283452bc4b10f2d 0x1aea52cc25304c6)))) (q (q (q (w 0x143c2a14a5b8c76 0x293e1778a4e94bb 0x1b0435e85d912dd 0xcb44a5871c94bf) (w 0x165c530c2b11297 0x83c1454a638b22 0x18ec2c386a294cb 0x8de1428231046e)) (q (w 0x1afe35f86310d81 0x1b063c689cf1171 0x273e01681d302f9 0x1a3a048c3890121) (w 0x16242f5468f8b1a 0x17962c485e48bd7 0x179a17cc29905f1 0xa6417b45e78b12))) (q (q (w 0x144614e851085ef 0xb1a17ac29905e9 0xa5c16642c7852e 0xb2614b82c8859b) (w 0x17a2165c2970595 0x161c2db45e98b12 0x16ee2c385ba8b6f 0x168a4f2c58913c9)) (q (w 0x15fc2d045a38afe 0x167e2bf859e8b43 0x60a46cc63511b1 0x57c10e418382ba) (w 0xace14782b2843b 0xb7a158c28f0561 0xa4417142df8522 0xb8614882e085c7))))))) (q (q (q (q (q (q (w 0x173a0b2c15b02c9 0xa3c15745cf8b02 0x17362c085cc855f 0x24d2475c65711d5) (w 0x194c4aa493580ca 0x250632c894092ab 0x26a24cbc653132d 0x154c50249a98cb2)) (q (w 0x299e33588be940b 0x16e24b5c1b712d5 0x52c4fe45b98b0e 0x27a62a789e893fb) (w 0xdc246ac33d11a9 0x19ac29e4371895a 0x298e2bf8a6294d3 0x275a2e5c5810b95))) (q (q (w 0x19ac50e49d78aae 0x263728008943b 0x6c2372c6ff0361 0x1c2c10e41b18e02) (w 0x1c06384821c8dff 0xcb210ec70d0439 0x1cac19647098e52 0x1c36397832c8e17)) (q (w 0xcb2394c7310659 0x1d44391432d8e66 0x1b963a886e48e47 0x6c2384c7510e11) (w 0x1d4c38041b18ea6 0x1c2e3a9870a8e03 0x1bc2376c74f0dd9 0x1d3c37c46f18e9e)))) (q (q (q (w 0x1c763a7871c8df3 0x1bca393c74f0e4d 0x1d2438646f38e92 0x1c7e39f871e8e1b) (w 0x1ca2004c73f0011 0x1c6437b47298e7e 0x1bbe38c86ee8def 0x5a38cc845002d)) (q (w 0xa6c00b4337866e 0xa5e14b80168537 0x5a395c7bd002d 0xa3400b472f9086) (w 0xa6614c8016851b 0x5a14ec29d002d 0xcf400b43318662 0x1cc63ed8016867b))) (q (q (w 0x5a399c83b002d 0x20bc00b473f9056 0x1d3e40880168e93 0x5a3a8c84d002d) (w 0x212400b475390a2 0x1f6e41980168f7b 0x5a408c83f002d 0x1fdc00b482b906e)) (q (w 0x1d763ae80168fef 0xd0200bc77b002d 0x3c1a04015802a 0x4e0098340801f) (w 0x27a21a0c657138d 0xccc46a477b8cce 0xdc63348370905f 0x27ca419c28f14c5))))) (q (q (q (q (w 0x19d42a348378c9a 0x5fa41fc18d1077 0x15b449a81a3039e 0x19244354843831e) (w 0xb5440148458c96 0x12a439448498ff2 0x16fc401484d895e 0xa9443248519012)) (q (w 0x5b411948d59142 0x271e32b821f126b 0x27a6404855b1001 0x27ce450855b1175) (w 0x298e3d3855f0f3d 0x29ae2ad856110b1 0x29b644f855b1171 0x21ca500c6291401))) (q (q (w 0x229a537c86b0ab6 0x227a538c5510ab6 0x2002539c6470c92 0x19544734a758c92) (w 0x157c4004a7788ea 0x9bc48f4a798ff2 0x14bc0d281a3047e 0x63433885d10ad6)) (q (w 0x247e2b08a3284df 0x2822519c18d0a89 0xa2c1428203041a 0x29f6018822e94f7) (w 0xaba4f0c9e10442 0x273c08f4a7f8e36 0x1a52540c22d139f 0x2a0e326851b0c3a)))) (q (q (q (w 0x251e1e983d1128d 0x13b2542c0b707dd 0x58c28e4a87872e 0xfa40578623045a) (w 0x16da544c65107de 0x1a94117835d03aa 0x2a2e31886350d46 0x104435281d1122d)) (q (w 0x2a3634286bc922f 0x8c401881d502f9 0x1044352863b045e 0x8844f08230951f) (w 0x83410181be93c3 0x24be24b892e841b 0x2a461c883970659 0x1d22549c6810869))) (q (q (w 0x164c2f84a95817a 0x2a6624c84e8952f 0x2a6e2bf85810be5 0x1a1c26783df12a1) (w 0x2a7605b83ea92a3 0x168e39487430b45 0xfa254fc5150c49 0x4bc1424aa18886)) (q (w 0x2a9624b84e89547 0x19bc5464aa78886 0x98c13287b29553 0x2a662218a989557) (w 0x1a92556c35d0b6d 0x113c5434aaf8d12 0x135c1358aa8950f 0x111c5524ab18d92)))))) (q (q (q (q (q (w 0x2ace1ae86a4954b 0x23ea55ac2e50d55 0x543a74ab788fe 0x1aba55cc00f0026) (w 0xc1a522c5f1148a 0x4c3a94abb854a 0x28255ec8b7001e 0x2a3255fc07900d2)) (q (w 0x11041f54ac18d92 0x2b162c785f09587 0x262563c26b050d 0x1aca564c08700f6) (w 0x146c3e34acb84aa 0x1e62566c15b02c2 0x3843a94acf81be 0x2b4e2c8851895a3))) (q (q (w 0xa3c14a88391096 0x2b5e22884ec95ab 0x94256cc67b106d 0x914372870f8e1e) (w 0x2b6e3838a90848b 0xa2c14082650db1 0x16442288a8295bb 0x56c3e387d115bf)) (q (w 0x2b8e13286c295c3 0x1a7434a85850489 0x2b9621083fc848b 0x2b9e126867f0d31) (w 0x236a574c66f0d85 0x77c35848db8cba 0xa3c1f44aeb83ba 0x1b2447f4aed8526)))) (q (q (q (w 0x1ac42de860c95df 0x1c243a085a095e3 0x1b345634af38afe 0xe843848734958f) (w 0x19cc175841c8e6b 0xabc373872095eb 0x27fa390c28f003e 0x1b144a249ff84e6)) (q (w 0x2be613b8a8c95ef 0x291a57dc5830a35 0x3643a84afd8d9a 0x90c3124aff81c2) (w 0x2c0e0e2869c9603 0x2c162cd82ab12b5 0x251a583c147158d 0x2bb41f583ef0556))) (q (q (w 0xdb41b985369613 0x2c361a282ae9617 0x1462587c5d10c1d 0x195c4be4b118a1a) (w 0xca419383a09627 0xe861ec8ae4864f 0x195c11a863b0d49 0x16142c086ae846b)) (q (w 0x1b14364882295cb 0x209c36988ba962b 0xf9c3904b17962a 0x209436688bc8e43) (w 0x146258bcb171172 0x197443a4b19869e 0x2c7617585429637 0x290a58fc3d90801))))) (q (q (q (q (w 0xdac3574a438cc6 0x2bea590c4a109d6 0xd414b4afb8afe 0x2c961cd83069647) (w 0x3c00a80130e65 0x2c0e0e38b02964f 0x2832594c66313bd 0x195c58d4b2b894a)) (q (w 0x2cb606487509637 0x1002597c24104a1 0x2ae2598c3d9018e 0xd244ad4ab99042) (w 0x1a0c3584b33868a 0x2cde2d688fe966b 0x16f44c04b398cae 0x239e36288e69303))) (q (q (w 0x5414c4b3b8cae 0xd141a488c8967b 0x297c1078286967f 0x2d06366826b028e) (w 0x2d0e39487430b3d 0x13a25a2c74d0b99 0x6442a24b4788a2 0x1b1459c45d58baa)) (q (w 0x2bf41078a5e9693 0x2d2e366867104ca 0x5400780130fb5 0x9841414b4d9102) (w 0x2d461318282969f 0x1b1459c82750d79 0x186435a4b538d0a 0x1a2435446198d6e)))) (q (q (q (w 0x1b3412f8a5e8d6b 0x81412f8a4a8d6f 0xc0a525c6cd041e 0x31c48d4b558552) (w 0x166c34a4b578cba 0xf6457a4b598c9a 0xbac1914af58842 0xd641654b5b8ad2)) (q (w 0x3045aec3fd07fe 0x1a243514b5f801a 0x1ec425288bc96c3 0x2d9625284e896c7) (w 0x1cb25b3c0131645 0x2a825b4c4a1092e 0x5455e4aa187a2 0x11042744abd916e))) (q (q (w 0x2db61bc83c096d7 0x2dbe1078205037d 0x97a5b8c39b09d5 0x4540664b399672) (w 0x11442c8895a96e7 0x32400b495b8ca2 0xbb459e4b75818e 0x4c3de4b3d85ca)) (q (w 0x13b25bbc8af002a 0xf6446d4b799522 0x2dee15c832491b7 0x2dd25bec67d0d29) (w 0x162c2884b758182 0xc8c014831a8a23 0x2dfe166831a8647 0x8c25c0c0c107fd)))))))) (q (q (q (q (q (q (q (w 0x7c42f34a7d94fa 0x2aa655489451707 0x1a415c83b30639 0x2e1e2de89de970b) (w 0x2c925c4c0c70461 0x2dc5104b2580ba 0xa8c2cd85189717 0x1bc40b24b8d8c9a)) (q (w 0x2c2e58584ea971f 0x1d0a5c8c04105bd 0xaac4644b938e3e 0x14da5cac64d0b36) (w 0x2c2c5cbc36b06ce 0x21c03c874e9617 0x1d3a5ccc09f0142 0x173a5cdc06100ce))) (q (q (w 0x8c04e4b9d8e8a 0x128c2754b9f813e 0x2e8e0c2823e9743 0x5925d2c4cd0839) (w 0x5b40d34ba78396 0xab405c83ee9753 0xe0420d82f49757 0x2b40824381809e)) (q (w 0x2eb624f84e8820b 0x122e24883330915 0x20a248c14316e1 0x20e04e809f0046) (w 0x2dc626483a30a0d 0x8da513c667144d 0x269a11bc6d50cae 0x16943504baf8ce2)))) (q (q (q (w 0x2ece13282849763 0x292a5dac2a51511 0xc0a5dbc66d0ba2 0x28a43ca4bb9854a) (w 0x11e0238a1e9777 0x103250fc61f0819 0x156c3f64bbd8cca 0xf345de4bbf8fca)) (q (w 0xa0c2fd8aee9783 0x1b245d94bc3934e 0x7bc2a08194978b 0x1b244d3454180a2) (w 0x2f263698964978f 0x1cc25e5c39909d5 0x13b25e6c045142a 0x278c56f4bcf873e))) (q (q (w 0x1704169853693c7 0x1f742ac87e697a3 0xd4290817c97a7 0x293615e8a4c8a43) (w 0x13a2517ca2f0a55 0x155451f4bd5825e 0x2f662528bca97af 0x127c2734bdb826a)) (q (w 0x2f7e22888d697bb 0x25d25f0c49f09d5 0x157c5da49758ca2 0x2f8e33488c4976b) (w 0x1e5251dc1f11475 0x3043984be581b6 0xe142f34be78192 0x744106821a97d3))))) (q (q (q (q (w 0x1fac5e3828303d6 0x2a161528a848437 0x28425f5cb570fa9 0x2fac3b94a5b94b6) (w 0x2fb622884590fbe 0x13a25f7c04d0329 0x37c3ca8bf18272 0x1f7c5f68a230fc2)) (q (w 0x267c3b94beb97d6 0x26725f5cbed17d6 0x120c4714bf3827e 0x45421b810297eb) (w 0x86c095824b014e 0x24f45778a8d1786 0x994338821f1766 0x1a143ea865711d2))) (q (q (w 0x1f5c5f587ef0d92 0x29c02687308437 0x2dac3524aef847e 0x24f45518aef0c62) (w 0x87c32b8a7d0fae 0x2dac2084aa38faa 0x6fc09c81d51767 0x98c130825b0f2a)) (q (w 0x1f5c5898aa30fd6 0x287c3574aa38faa 0x1f843f385bf143f 0x198457786770cea) (w 0x1a0c56d4bf7843e 0x24bc35984eb0b8e 0x6fc09c81c10c32 0x98c130825b0f2a)))) (q (q (q (w 0x1b4c3f68bf704a6 0x195c49e8a7d1546 0x1fa43ec87b50fd6 0x86c3f886610fae) (w 0x1fba10dc7d5043e 0x3aa10dc21b17d6 0x171435747d980ba 0x2b6e0e58af29547)) (q (w 0xdc41bb4af38a3a 0xdde2e282d106e3 0x2b4a4e6c6671399 0xf641fc4ad38c9a) (w 0x2fde135828497d7 0x28ec4b74bf9828e 0x2fee13a86bf0d7a 0xa025fec2a50a39))) (q (q (w 0x1e525ffc14b041a 0x99413187f1094a 0x129406f87949803 0x8b24dac7f1136a) (w 0xe2c18f80331646 0x2f3429f842d09da 0x15045f68195083a 0x195c36187ef1476)) (q (w 0x137c314862d0cba 0x87c50886711802 0x26d406c87310926 0x37c3ca81390436) (w 0x246a29fc7d50fae 0x150610f8a7d15de 0x156c20180af13c5 0x13429f87e093c7)))))) (q (q (q (q (q (w 0x1f7c3f78bed13c6 0x196c32e86570fca 0x28443f685410c8a 0x30044da8b4b0ce2) (w 0x124c3eb87d5043e 0x58c541421b8436 0x278e057853f845a 0x2fb62ad85910806)) (q (w 0x1f844ed89610fe1 0x18a410d87e317da 0x164432e87df0c8a 0x196c3f286570fde) (w 0x12c407087e097db 0x98c3f88795141a 0x2bbc398825304ca 0x54c54080c3017a))) (q (q (w 0x2fb4220845f0ee6 0x18bc313821b0fc6 0x1f7c32b87ef0cb6 0x9ec5784a818cba) (w 0x2d6c0ca4af184a6 0x8fc06c8bcd03da 0xee421180e115e2 0x2a1434a87dd0b1e)) (q (w 0x1f94322862f0c4e 0x54c3b9845f0cb6 0x2a043f686d712ca 0x198432e87df0fd6) (w 0x1f8c4ed87f10cf6 0x195c3f786290436 0x12c45a587f095e3 0x1f8433288c70926)))) (q (q (q (w 0x25940a6879515e2 0x1fac54087ed0dae 0x19743ef821b0fc6 0x109415d83f8918f) (w 0x27ee02e89fa9503 0x231c13286710a81 0x1f8c0a989c295e3 0x246c10f8a7d0436)) (q (w 0x28d41454b5b918e 0x25f43f58b5b050a 0xa943ee4b5b918e 0x12c43f0851f0846) (w 0x1f942ad8591141a 0x98c0df879502ea 0x192c3f5825304c2 0x2f943984bed82c6))) (q (q (w 0x19dc3f080a71452 0x86c3f18bed0a82 0x246c4be8af10fe2 0x28a6463821f14fa) (w 0x2a406680f31775 0x18c433b824b0fc2 0x28a45ddc25b0a82 0x1b5436b87ef0fda)) (q (w 0x87c48d8a7d16b6 0x1fc4463821b0fc6 0x1fc2514c7df15e2 0x246c3ef8af11776) (w 0x2eee463821f14fa 0x7dc280838b0be9 0x54c35782810926 0x286420187730882))))) (q (q (q (q (w 0x1f843f385550b7e 0x28a42a086770cea 0x19ec32786d70fda 0x19843ef86d50fde) (w 0x246c0578af10fe2 0x28a6463821b0fc6 0x1dcc05e80e10e61 0x12c454187e108be)) (q (w 0x1f942ad8591141a 0x98c0df879502ea 0x2eec514825304c2 0x25f448d8a7d02c6) (w 0x1b5c3f787ed043e 0x86c3f187eb0daa 0x1f7c57887f1118e 0x6560f381949453))) (q (q (w 0x25f2514ca2916b5 0xa141458a35946a 0x10425adc8c70fd6 0xee43084bbb88ea) (w 0x3006027841c97db 0x1f8433b841f07b2 0x86c3f184930962 0x2eec3f78a0d1807)) (q (w 0x96c5f381bf03aa 0x94c4be891b04c2 0x2bc43f888c70fd6 0x2d6c0a687951452) (w 0xc72602c21b0fc6 0x13e400982e9179a 0x1094526846708e6 0x1f9c46687dd1502)))) (q (q (q (w 0x19d40be8c030fc2 0x2f9c06086330cee 0x246c2a08a7d039e 0x231c3f5821f12fa) (w 0x1e545148af10fe2 0x86c3f18b5b029a 0x2f920e7cc050506 0x1f9c2df86af0962)) (q (w 0x1fb433b86750fc2 0x1b543f7867b0dae 0x2f9c57887f10cc2 0x86c3f181cf1236) (w 0x2312174ca29118e 0x94c13187951806 0x246c5f382e90a82 0x73c36a87ef0cc2))) (q (q (w 0x231c57887f11452 0x29ea0e7c21b0fc6 0x73c3ea421b82aa 0xba622f8a84839f) (w 0x146a0e7c1cf0fad 0x13a22a0c50d0a9e 0x241a462c445092a 0xee428348c78cf6)) (q (w 0x156c56a49078846 0x94c47e4a299072 0xa0c5a78a0891fb 0xfe401983fc9413) (w 0x2b5609f84ec949b 0x8b411882231645 0x2dc47c4af18802 0x2d6e09d897291f3))))))) (q (q (q (q (q (q (w 0x2f361dc842309fd 0x2f9606282bd07f5 0x8b25f3c2e70a85 0x174435c4c0382de) (w 0xa444a64c058cda 0x65c2a24c078526 0x302e15d83fe9813 0x303632a84830d51)) (q (w 0x23fa5bfc32316fd 0x2952607c5b30ca6 0x2e0c35e4a558caa 0x19646054b838d72) (w 0x108432a8ab69817 0x11045ea4ab787b2 0x2ec63298bb097ab 0x231a608c3af0a01))) (q (q (w 0x8543084c138b7e 0x2d862d28b60982b 0x24c260bc50f0a55 0x1b543524c198976) (w 0x286e3298a1a9837 0x1afa5fac65517e9 0xa6260ec37b06fa 0x18e43504c1f9802)) (q (w 0xd4c1ab83f91843 0x1f408d43538caa 0x30961ef8c009847 0xc6a613c3a50c1d) (w 0xb941d2856f0576 0x176e2ed86089853 0x2faa615c45107d1 0xee41924beb8576)))) (q (q (q (w 0x30be0c681a2985b 0x173a618c38b0a09 0x19541fc4c3383c6 0xccc26e4c3588ea) (w 0xa4424f8408986f 0x19c44d74c398526 0x3f607e824a935f 0x30ee2b6806b0345)) (q (w 0x30f60b78221045d 0x8fa484c1fd1211 0xf3c2074c3f8cea 0xe0c02482f89883) (w 0xb32621c31b064a 0x150a166c03307ee 0x19b42a443f78cda 0x78c0c145498ba2))) (q (q (w 0x20fa622c5370a76 0x155c5e84c478a1e 0x2f4636984108aaf 0x306235ac6b5037d) (w 0x229a60cc46907be 0x2eba624c5590ac2 0x3c5bb4baf84ea 0x8c0cf4b77915e)) (q (w 0x940cf4023805a 0x19645f5402d8062 0x19bc1ef8ba497d7 0x312e09d84ea974b) (w 0x159c6234c4d8736 0x18ac31b86a2988f 0x23ee23988fa989f 0x7ce0f983890bcd))))) (q (q (q (q (w 0x2e8a1c4c36705c1 0x19ac5014ba384c2 0x1f22501c16102ba 0x314e3e78c5193d6) (w 0x314a62ac9eb0f9d 0x5743da85670ae2 0x314e330854d02c2 0x1efc3e785750f69)) (q (w 0x2b3428e82a50b22 0x5840ad8c530f8e 0xb7a62bc6470a9a 0x14ec2e4870907aa) (w 0x15a439187c90a72 0x164415787cf0e36 0x1f1c566851d0b36 0x57c0ae8c530c4a))) (q (q (w 0x5840ad80070006 0x191c2a687cb0f76 0x315c17d867b0cc2 0x19740648934800f) (w 0x364070872a82bf 0x1f2450187c302be 0x16443da87cf0ad6 0x1efc62987c7159a)) (q (w 0x87c62b87c1000e 0x1ee2003c6470a9a 0x304395818b1422 0x1c3e9821f1236) (w 0xabe3e087b50cba 0x246a16fc42111b5 0x1f0432e82af0192 0x1c8e0c5872a855f)))) (q (q (q (w 0x236e0b0815b17f9 0x1ee45088199045d 0x1ed410f80070fa6 0x2b843e749358cb6) (w 0xa0c36786cd0f8a 0x284449a87b50336 0x1f4c15787b904ca 0x153410f8691000e)) (q (w 0x1efc2b68c50800f 0x15340b0815d11b6 0x2c32157c6610c92 0x13ac2c983911296) (w 0x2f2c566851d154a 0x4fc06d8793094a 0x249c06087710e56 0x56c00182af0f82))) (q (q (w 0x15343e587bb02c2 0x192432b8a7d127a 0x28443e9816f0f8e 0x1c3e88b130332) (w 0x1b4c5044003843e 0x59c0ce80030f9e 0x1c3e887cd1626 0x2822001c7b50f72)) (q (w 0x1b543e68167033a 0x1f4458980030f8a 0xe3dc87b5000e 0x1e0b680250345) (w 0x6941158a350f71 0x1c39580450346 0x29c00187cd0476 0x1f1c2c88a828333)))))) (q (q (q (q (q (w 0x1f3c22f865b0aaa 0x2c4c10a87d114fa 0x1f043b881a70f72 0x57c0b680c3004a) (w 0x1340c6872b0f92 0x56c0538199047e 0x31520adc003043e 0x1f1c3dc8551042a)) (q (w 0x1140d181a502de 0x29c11e80070e56 0x197c001816102ba 0x19d43e486710fa6) (w 0x50c275400782b6 0xee43ab87c5093a 0x854305838b077a 0x1efc2de85bf0f9e))) (q (q (w 0x2b3450185390b1e 0x1544324816102ba 0x2dc50c415b8f8e 0x62c05680e282bb) (w 0x1cac0b681a082c3 0x61411f80d903d2 0x87c33b80e10006 0x8fc05687228333)) (q (w 0x59c0df825b0496 0x8b4313862902da 0x1c10f87cd0462 0x56c3e941e98f72) (w 0x28443e1865f0f92 0x6140cc823f187e 0x300c3dc81e904c2 0x1ed4001821f000e)))) (q (q (q (w 0x1e258840c8007 0x100a0adc19113cd 0x114c4de41918c96 0x7a625289bc8333) (w 0x8ae23c85b70d45 0x302a0bac175132d 0x1032157c3d90842 0x19b44d344038c2e)) (q (w 0x15cc51647238ba2 0x143c58e472b82de 0x1dc60b381a08eaf 0x27323c9c35b0591) (w 0x127435747b58926 0x116427647b98cf6 0x1efe2cf86968f77 0x30f23e0c66d0d79))) (q (q (w 0x99449c47c38cb6 0x15141c182f48f8b 0x1f262de85f08f8f 0x1f2e32c82bb0801) (w 0x2eb23e3c7c7107d 0x175c61347cd8272 0x1f460b481a68f9f 0x8fa3e9c3570a49)) (q (w 0x5c429448db844a 0x63410981a4924f 0xd840eb85b6926b 0x252e23e86a486c3) (w 0x25324dec1ff1395 0x253659083670c3e 0x282a0adc67502b5 0xe2c27549cb844a))))) (q (q (q (q (w 0x13c17a49e78926 0x19c41328bc69407 0x28b62a88a429413 0x1842478c50f11e1) (w 0x1eda51ac5ab076a 0xd6416640038006 0x1ede3648c0e859b 0x2faa391c6c50e45)) (q (w 0x1b4c4904a438842 0x2b8632e8b30959b 0x262258ec5511651 0x19645404b298cb6) (w 0xd4e1aa83529503 0x306a598c65316c1 0x10846144b618cae 0x23c62b388f0975b))) (q (q (w 0xf8a417c46d105d 0x19745af43e38a9e 0x2d7e22d8b948a9f 0x210a395c65b0e55) (w 0x1b1c53b48438016 0x2a2e3138a8a94ef 0x2d4a2d1c57f0b45 0x193c5824b538ce2)) (q (w 0x2cce3288b32960b 0x2e225acc34716b1 0x185c4c94b898cba 0x2aa63378aa89327) (w 0x2ce2547c657151d 0x29cc5144b398d9a 0x29ce32e8af09453 0x270210dc6d50435)))) (q (q (q (w 0x156c56949c18cd6 0x2bc63328c4095a7 0x2e6259fc64f167d 0x12b41bb4b95828a) (w 0x2e663388bfa86ef 0x2f0a50fc669143d 0x2c0394bc38d92 0xcbc1e4407180e2)) (q (w 0x3406940738796 0x199c1f140cf819e 0xf261ee854e81a7 0x210a1e5c6690f71) (w 0x116c58243e380ca 0x1ee61a38b328a9f 0xdda421c45b167d 0x59c5894377871e))) (q (q (w 0x110c227832c871f 0x2cce00a8b66960b 0x10441b0c361023d 0x16b41088610967f) (w 0x2d9e23e87768423 0x2fae343847111ed 0x103a5fdc35b0821 0x2ff633582d507ae)) (q (w 0x140c28283b90851 0x2be63388af89817 0x1434607c2d50a6d 0x1a1436487c09837) (w 0x2c9e44d8b268f83 0x309e34286710c85 0x1042614c5ad0821 0x18541f54c3d8d92))))))))) (q (q (q (q (q (q (q (q (w 0xec0c146158c46 0x1c2c39e84b69883 0x1cf622084ec896f 0xfa2628c5930a31) (w 0x57a629c45b12f6 0x5042764c55843e 0x316622c839b18af 0x316e252849f110d)) (q (w 0x316c3d1849d0f65 0x3176311840c98b7 0x29ac44e855f10c1 0x317e2c8854094d7) (w 0x274a630cc5b09d1 0x274e336854b0b12 0x147428c81cb0b41 0x1d722d0c6230c2e))) (q (q (w 0x1d9c009800f002a 0xed423d85048ebb 0x76c0f185f498c7 0x187c30d8aa283b7) (w 0x319620f8c349547 0x168a633c18d1421 0x71e2f885f5038e 0x31a633982eb13b1)) (q (w 0x31ae34084a70d5d 0x1032636c4b1143d 0x12b44894c6f8952 0x13a2638c003094e) (w 0x172a639c4eb068e 0xc36e45cb8006 0x251e00189468dbb 0x1b82373c0030dcd)))) (q (q (q (w 0xc00446e18006 0x1c1600187048013 0x1c0a383c0030e0d 0xc37247038006) (w 0x6c600181b08dcb 0x912584c0031611 0xc48942458006 0xe00187209227)) (q (w 0x1512390c5650ead 0x1d5e287818d0ace 0x17e02f86dd0dd5 0x1b7638186f90305) (w 0x20aa375c3990be9 0x223c00a800f0026 0x31de373832c98eb 0xa1a63cc39914c1))) (q (q (w 0xd645fd4c7b829e 0x1044343848886b3 0x9c0d04bfb8d46 0x7441434c7d834a) (w 0x5de0bb852898ff 0x171435783690be1 0x63c17985469903 0x12543964c838ce6)) (q (w 0x9d43614c858936 0x32261508c76990f 0xaf41fd80250639 0x1e33480069917) (w 0x1faa646c18d0a95 0x156c647c8af042a 0x324e13288b69923 0xfaa64ac6750ead))))) (q (q (q (q (w 0x12417a4c9788a2 0x162433a8a328093 0x158c2a24a338b16 0x19d41f886429933) (w 0x162c2c6821f1236 0x30221f8c8070cba 0x6762c58589033a 0x14842a280510a85)) (q (w 0x88c1ff8b23033a 0x8b411886350c82 0x19742c58589036e 0x64c027854a833b) (w 0x30438c8675036f 0x16241f8819d0192 0x6da0cec8070b16 0xc020dbc58b0b12))) (q (q (w 0x1104228888f1862 0x2c9c45982a5176a 0x104c321865b0cae 0xc4442f82f5082e) (w 0xcfc19d83350b1a 0x88e167854d0b16 0x114444789f50601 0x195c4598bb50882)) (q (w 0xcfc32d8b27054a 0xb3c42f833b066a 0x190c05587188623 0x162c2c68a7d0462) (w 0x1514111854a8157 0x1faa111c58b0b12 0x88e11183f1831a 0x10742a2830d0621)))) (q (q (q (w 0x223c5a6823b0a0e 0x283424984a50962 0x98c45b87ad0446 0x2c9c4598c9104ca) (w 0x2ac316865b0cae 0xcec19a8589036e 0x9ec129858b067e 0x674438880704fa)) (q (w 0x1cb439382e0833b 0x87c33a819c836f 0x195c351419d900e 0x1eb2111c5870b1a) (w 0x172c35842e184c6 0xc462aa8c8e861b 0x2342209c143179d 0x22bc64984178cf6))) (q (q (w 0x88c45987eb042a 0x198c13e8253100e 0x13b20cec19d114a 0x13b20a0c14108a6) (w 0x19c435d45218286 0x244a468c5890b1a 0x2fbc11f49f58b32 0x88a5f7c21f179f)) (q (w 0x1b0a604c8b30d92 0x50c27584930ce2 0x23443678c75073e 0xcfc19d82130eba) (w 0x1fac10a88af066a 0x23462c68589033a 0x22cc2c3858d0d45 0x31d41cf88ec9863)))))) (q (q (q (q (q (w 0x84c3ae81f70daa 0x16fc19a833f0676 0x22dc3f58215115e 0x60411f4c8f91a2) (w 0x194c59389df1923 0x323c61886270c5e 0xcd419f833b033a 0xc4445985bf0cce)) (q (w 0x22dc3f58215115e 0x19dc321431191a2 0x87c2c5858d07b2 0x1cac4034c318cba) (w 0x16441ce889b10be 0x161c2aa8a3f11da 0xc4445b88af0b7e 0x84c10a875d11a2))) (q (q (w 0xcec19a81f70fd6 0x25fc61f4311867e 0x1cae33686ba867f 0x162c33a83f10a89) (w 0xc4445283f18b12 0x2346167840a8ebb 0x1d7419f819b0fd5 0x66e18888a5033a)) (q (w 0x22943f5818d067d 0x88e11188b2833b 0xc4601980a90531 0x6ec44d89010a4d) (w 0xcfe2c58587037a 0x29323aec3d918c9 0x23b623a865507b2 0x32320cdc19b1041)))) (q (q (q (w 0x162e2c585890cea 0xfa24bfca130801 0x130c3614c658882 0x8fa646c5890b1a) (w 0x196c19f4c8f843e 0x73428d433f9136 0x18bc11f4c938392 0x59437887029937)) (q (w 0x19f422486948e07 0x189c31a822e993b 0x1c6606c8718993f 0x1a5a650c5c31225) (w 0x12744404ca38cf6 0x329e0b18c5e994b 0x311662280090df9 0x32a60cd812f0515))) (q (q (w 0x139a655c2411225 0x32be1cc8cad893a 0x32c62ca85931225 0x11643c5814f0515) (w 0x223c1e18ca909da 0xe2c0cd833b066a 0xf0e02e8304866b 0x16242c686711341)) (q (w 0x88a654c6cd1343 0x15ac3f54335866a 0x161c45785890c12 0x15d43f54cb38336) (w 0x161c2c48609196b 0xcd44034cb78336 0x161c2c4860d196e 0xcd645788210336))))) (q (q (q (q (w 0x226c65bc571039d 0x22046188871054a 0x1534182830705aa 0x1d9c02e838b0c12) (w 0x18341dc885f077e 0x22bc0cd85870b12 0x32cc4528335100e 0x220406f87ac866b)) (q (w 0x50c275849d094a 0x182c1c583bd0ece 0x1d9e2c385890336 0x2332659c4511769) (w 0x32cc4384cb9893a 0x2204403833f1862 0x1fac1f888a51972 0x32a445b876710be))) (q (q (w 0x1b5c44786d31166 0x220219fc8af1042 0x14621f8ccb91862 0x21c23b3c51d174e) (w 0x226c4038cb307e2 0x22cc2b58571114a 0x223c65488b70da6 0x208419f87eb0dae)) (q (w 0x172435743f1915e 0x32d442f4ba78942 0x22bc19a833f07e2 0xcfe37a8164866b) (w 0xe821f8c2dd1459 0x1ee42fb43a18caa 0x30343c547b98b26 0x217e2c3858d027e)))) (q (q (q (w 0x13a427584451521 0x1b541118806915f 0x32a6459888f1042 0x28cc2c5856d1405) (w 0x1b3c4d0433b8676 0xcec4528a27116e 0xcd4654888f0fd6 0x67219dc821080a)) (q (w 0x22dc33d8335139a 0x223c33b8253191a 0x676654833b1102 0x283445b89db1041) (w 0x2204654888f0b1a 0x2b4a0cec19d0676 0x21c219dc50d054a 0x2f54140458b90be))) (q (q (w 0x208440386570d52 0x6740cd85870b1a 0x268242fc2531166 0xfac2c548a58d92) (w 0x1104324826909d2 0x22dc3548901015e 0x229432b8b13127a 0x22cc42f8821100e)) (q (w 0x161c0de81bb0b1a 0x267a0ddc19d0fd6 0x2d5c3c581bd88b2 0x2d1a2c3ca2310e2) (w 0x1eb4438858b8272 0x161c44080df1862 0x6760ce81bb100e 0x195c10f80e10155))))))) (q (q (q (q (q (q (w 0x329444741bb8cee 0x302436a88b70376 0x67441088070446 0xd1c2fb41bb9166) (w 0x1a541a385f08447 0x230c38c45878b2e 0x164434a845f0f16 0x21c4055865b1136)) (q (w 0x87c618867701c2 0x6ec33d83350c8e 0x19c457140ab8fd6 0xa022c4c5890b1a) (w 0x66c25887ad029a 0x124c4108589116e 0x2ac403458d833a 0x124c4108589116e))) (q (q (w 0xb842c640ab833a 0x22dc05588810962 0x67424988210b12 0x12945a887ac8157) (w 0x22dc055888f0db2 0x6ec34888210b12 0xcd42f6819d0926 0xf3c62940ab8336)) (q (w 0x1b5423e84108337 0x6ee06289b2833b 0xb86189830b0a51 0x14e2185c4410321) (w 0xc4e2df89cd0c3a 0xcd60f081e50a71 0x16261b983690be9 0x103a2c6c1b7081d)))) (q (q (q (w 0x17da38cc6e705ba 0x252a2fbc8430b2e 0x2c641f4478b8da2 0x1bfc31247ad8556) (w 0x8d237fc585035e 0x23d211ac6d108fa 0x1fae256840906de 0x1196386873b08c9)) (q (w 0x28fc16d8c6b0b22 0x1c3633280d30b7e 0x208a37fc5830dfd 0x1a1459d86a9158a) (w 0x33239dc657104e 0x201e49e8b130062 0x1472410c8d9047d 0xa3c14a83ed142e))) (q (q (w 0x11f46058b3e90bf 0x1f02438c1530daa 0x199463547c184d6 0x223e33f86969103) (w 0x1b7c14586d50f49 0x229633c89cc9137 0x1e92459c6df0f65 0xa1a45bc14702a6)) (q (w 0x1f2436148d983ee 0x1e445a5878c9203 0x876004821c9297 0x12b433d819b0659) (w 0x3c03f49a1894e 0x1a1c21483a30776 0x47c28181d70b62 0x67432986a50a0a))))) (q (q (q (q (w 0x2ac0a986d508fa 0x26ce3658c0a8853 0x28ce2b483b90635 0xb4615382d118ed) (w 0x209251fc6d50515 0x64c2a3473b8e76 0xd9c1b785f0958b 0x2b2e3418aca95c7)) (q (w 0x2c6634182410d65 0x158c2e8850f07ed 0x2cfe0558bae9677 0x1cb213ac0ab04e9) (w 0x20625d7c45b0892 0x23a44494b6796ce 0x2032604c8950ffe 0xb42618c8bd127a))) (q (q (w 0x2af2168c2a105ae 0x1b4c40c4abd8d0e 0xd3c1114c538da2 0x88e2c4843108ca) (w 0xd3e33882651581 0x2062232c6d51129 0x209a560c6c90d8e 0x1e62232cac108ca)) (q (w 0x2b0634286c9135e 0x3262635caf90f31 0x3236336850f0ba2 0x326633882650d79) (w 0x1ffa652c36d081d 0x2022654c8931626 0x326265ac7ff0da2 0x32ee40687f30d0a)))) (q (q (q (w 0x32ea65ec6370a49 0x32ee40687f30d92 0x32fe28785630a49 0x6fa12fc0ab04bd) (w 0x2ac46f41bf8156 0x2526055894891bf 0x27f24b2c0ab12c9 0x2ac52849fd8156)) (q (w 0x9be055826e94a3 0x29ea007c0ab001d 0x2ac4e24a7b8156 0x245e0558916938b) (w 0x4a106c0ab0419 0x2ac00a40138156 0x2d4e0558b52802b 0x1ada525c0ab1495))) (q (q (w 0x2ac5b746b78156 0x2ce60558b3896df 0x2f225dbc0ab176d 0x2ac59e4bc98156) (w 0x2e660558b98967b 0x86a5ffc0ab17fd 0x2ac484421b8156 0x1ad605586b49213)) (q (w 0x321a599c0ab1665 0x2ac0c44c878156 0x20343e088028157 0x30aa0c4c7970fe6) (w 0x1b3c5fb47c18c96 0x30ae5a5889097ef 0x642660c6d712c9 0x1b3c5fc4cc388a2)))))) (q (q (q (q (q (w 0x331600787f697f3 0x225229fc5910a7d 0x942615c8191856 0x1a4c54f4cc79926) (w 0x1b96372870e8d27 0x22f2387ca3b190d 0x2a7e44987b117ee 0x202a5fbcc091031)) (q (w 0x1c641964c099976 0xfa457680b30556 0x192c1e78bab07d6 0x2d2c4534cc98cca) (w 0xc6c4094ccb903a 0x3336276838b0d9a 0xfdc66686370d71 0x1ae6336856b0ba2))) (q (q (w 0x208c666c21f18cd 0xc7235ccccb0d72 0x333e42d876500da 0x204a668c56d0635) (w 0x33444c7821f1422 0x13b41c5839f199e 0x592073c0e70d72 0x164456f869d0392)) (q (w 0x103c16780e68d73 0x25d41f48cc9053e 0x199432583cf07d6 0x73c24a849b0926) (w 0xf9420284df084e 0x63466488aa81cf 0x87c13180af1042 0x22f462d88271986)))) (q (q (q (w 0x126c0e7840501ce 0x9dc61f40e7892a 0x237454f4427843e 0xaac65284b69043) (w 0x192c1e7885f07d2 0x6b40c1485f8cca 0xb74004821d0dfa 0x1bf628688e10a72)) (q (w 0x6b40f183f10439 0x1c643a686fd0b9e 0x18945d583eb014a 0x1434332864b079e) (w 0x143437e8624835b 0x1b3c4d5889287e3 0x20922e7caab0d7e 0xfc42de85cf1356))) (q (q (w 0x18945d583eb014a 0x1434332864b079e 0x26ec21341ad835a 0xfc66658ccd0f32) (w 0xfc44d588211049 0xca41958433035a 0x6b6249864b10be 0xca62c889e30321)) (q (w 0x209c0a68cc11176 0x6b445e88950f66 0xa12073c0e7039e 0x18a44be41ad8d9e) (w 0x87c5cc8c9902ce 0x54c485432b8d9e 0xfc454e894a87e3 0x3334664888a884f))))) (q (q (q (q (w 0x8b2219c1cf0656 0x59c1f585cf815e 0xf3c41186cb1732 0xcfa37ec21f0c96) (w 0x2a0c34e884d0392 0x16440c880b90a9e 0x203c41288190dfa 0x73c249864b0866)) (q (w 0x39c25484af093e 0x22ec36b8426867f 0x209c194864b079e 0x127c19f88bd112a) (w 0x39e0e7849301ce 0x20240a386cd1271 0x202a194c9770f2e 0x1bc435c433f9986))) (q (q (w 0x202c3e082ab190a 0xcfc05c83290fea 0x73c32583cf1556 0xca607387f301ce) (w 0x25dc3cb8bf90ffd 0xca619480e70322 0x54c0d6c2650359 0x109e4bb87ff067f)) (q (w 0x2034194849f0322 0x2942073c0e70fe6 0xca636b821514ca 0xa2c103825f0509) (w 0x2bc601889c8867 0x13b45438c788d73 0x42c12246fd851e 0x1a742f88b0303be)))) (q (q (q (w 0xa3c53088330bee 0xb44182410b803e 0x42c14780b301ca 0x126c072c6fd09ca) (w 0xf3c3e0801f092a 0x196c517410b8c96 0x1e12122c16f0ae2 0x1e9c05b8433028e)) (q (w 0x42c35c86cd048a 0x73c1e787c1053e 0x227a37ec0af093e 0x2bc37e88219806) (w 0x192c1e783eb039e 0x2bc12288ba8dfb 0x1f04661810b053e 0xf3c37e88bd1142))) (q (q (w 0x1dba085c1cf01ce 0x91645b8783029a 0x10ca37ecc031111 0x91437e84338d9e) (w 0x1bf242fc0af016e 0x19fc3724939815e 0x1a742f88b0303be 0x20cc1a285f70336)) (q (w 0x2cc20782d114c2 0xfa4576801f016e 0x77e332864b079e 0xfc405b8c030f09) (w 0x12a436781df0d72 0x24e4057885f095e 0x300c45041df839e 0x77c41042d1815e)))))))) (q (q (q (q (q (q (q (w 0x73c07380af05a2 0x2c1a085c1910216 0x39440441df842a 0x202c3cb87c103be) (w 0x126c24a89770172 0x73c32583cf093e 0x77e0fb828a81cb 0x541f8c0131989)) (q (w 0x39c07284268bef 0x149a072c10b101a 0x42e2b8816b0b52 0x1622072c0e50321) (w 0x16a4294442783ee 0x300a2c4c57102d6 0x206c3f987d7015e 0x204a072c0e701ca))) (q (q (w 0x3940c840e797da 0x19c413a8a5e81cb 0x124c1a780e48d73 0x1ffc43889768f83) (w 0xa02410c0af07ca 0x217e46f88339212 0x1e440b38221028e 0x2bc05b822d0462)) (q (w 0x24e62028c5b0322 0x2bc05b88710f21 0x24e444a819107ca 0x144c3e0880d0cae) (w 0x73c0728493080a 0x203416883ea9273 0xf3c0e789390f82 0x2ce41ba47c18c96)))) (q (q (q (w 0x1a2411549398d92 0xd0448489170f86 0x195c51f890b03fa 0xa1412d89088457) (w 0x2bc49e43418516 0x3943e081910fe6 0x1f060b881a281cb 0x92c11f812902c1)) (q (w 0x58633881bf044a 0xf3c40180b30e31 0x159c60b490b8cca 0x35446187509297) (w 0x1f42db497581b6 0x263e08f86a900f6 0x1e3a4f1c57517d9 0x2b024bac7b112ea))) (q (q (w 0x23a439d8c6b0b7a 0x110424981cf12ea 0x13842298451093e 0x15d40d2473b81ca) (w 0x58c4fb48e9842e 0x196c0b7894a92eb 0x634534888a945f 0xdb41b9823f0302)) (q (w 0x19c43d284b704ee 0x329c37e4373906a 0x62c07180a7045a 0x30ac6668a111116) (w 0xdcc090821f1032 0x124c325840508b6 0x1f8c10f80e50862 0x3942208bf70e76))))) (q (q (q (q (w 0xdb457843738e76 0x10c43cd86fd896e 0x1bf251fc0e508b6 0x36c06a88c3051a) (w 0x73c22d8431147e 0x1de437e4a3f81ca 0x117c22d8431147e 0x1c3c0b046fd81ca)) (q (w 0x8b4314816704ea 0x1c3e338821f1236 0x207402c81650a81 0x247c409856d01d6) (w 0x7dc10588230b22 0x2ca40cf81a31036 0x11413a81c102ce 0x2f43a7818b047e))) (q (q (w 0x1d6c461870f015e 0x4bc338821f080a 0x1c3c3788bae8e1f 0x3940e7864b101e) (w 0x1cec37e84af0926 0x1bc61b9815302a2 0x2b411f818b0e9d 0x46411681d304ea)) (q (w 0x230c338821f023e 0x6dc299851a83a7 0xab415285f302ca 0x67c40d81f70b22) (w 0x9d40e081671652 0xe40c5823f008a 0x2bc05e83ed0e9e 0x230c37a840f03a6)))) (q (q (q (w 0xf3c4078823109a 0x87c33886650c96 0xcac3bb86f11366 0x1cec37e84af039e) (w 0xdcc218845f08b6 0x101424980e50882 0x23ac3f741d387ca 0x23ac19588248a67)) (q (w 0x124c1b981d30a66 0x47a0e9c0e50882 0x1144604432b80f2 0xdce0e980e50926) (w 0x1fca299c1530fe5 0xdcc3ff8533035a 0x74c072845f0eea 0x74e24981d31812))) (q (q (w 0xdce100820b037d 0x46403d80f3037d 0x36c3a84533823e 0x1e6237ec7b10de3) (w 0x1f5a0a4c14902a6 0x22ca387c7ef069e 0x22ec42784b7084e 0x8b2213c8951982)) (q (w 0x2bc1f382d112ea 0x8fc13e819e85a3 0x327c3a9818b008a 0x150438c81630146) (w 0x213c1e78693055a 0x1fc41a088c3043e 0x1e440a98cc11176 0x114444a880d08be)))))) (q (q (q (q (q (w 0x196c0b7897c896f 0x18840e486968d27 0x16442a084b702ca 0x22540a98cc11176) (w 0x1a4c45082ad08a2 0x1fc4406845f0f22 0x29c315891a896f 0x15b401c80e3107e)) (q (w 0xa9425b88ab036e 0xb3c16883ed11aa 0x22ec1e78405081e 0x1bd4257832d0242) (w 0x19943258427109a 0x114444a81531982 0x2284427845b0862 0x39422f87910d26))) (q (q (w 0xb460e987f1101a 0x9b6139826d037d 0xb460e982d1104d 0x36c3c8895d0ea5) (w 0x87c53e8c5b08a6 0x29c40344278cae 0x119411581530863 0x20346188427112a)) (q (w 0x109e41388bd07ca 0x109a257c1530681 0xb443f880e5080a 0x3cc41940e583a6) (w 0x18ec0b7898e83a7 0xb4632b8231045a 0x582072c0e51445 0x99414181fd040e)))) (q (q (q (w 0x269c1c284da82c3 0x136455c4427951a 0x19f421a44b789a2 0x18862b9880089b7) (w 0x19f61dc85750c1d 0x15ac2e8820b0c11 0x213612d81be8e77 0x394459c49d1445)) (q (w 0x23ae2c7851a91ab 0x59c03f863b1219 0x8b408f823105a2 0x942168c8c30cae) (w 0xac42ce85151602 0x19ec1f4896111ae 0x15b441f42518c96 0x246c31580ad1022))) (q (q (w 0x30fa158c8c30232 0x1e1c1318515831a 0x3c439f490d8ede 0x230c08c82b10f3e) (w 0x87c1288441121a 0x1c64370803905ae 0x268439687110e36 0xa4416787290e12)) (q (w 0x66c25684a7079e 0x91405c80b3015e 0x192c0e7867b02ba 0x39425888d50cca) (w 0x94633283cf081e 0xe406a88c30e9d 0x2cc05c86e70eee 0x203c3cc89a102ba))))) (q (q (q (q (w 0x39425881cf04a2 0x242436f42518c96 0x317c0db42b181e6 0x330415280390f5e) (w 0xac43d287a70f3a 0x230c08c8163015a 0x129c2588c03045a 0x39433d819b095a)) (q (w 0x331a158c28f0c96 0x105e28684170482 0x1b044868785106e 0x1e0c660821f1806) (w 0x1c6e122867b0d22 0x73c38d82b1081d 0x1ca438883eb0882 0x12b41e783ed051e))) (q (q (w 0x192c33d86650336 0x28642588245094e 0x145440842b181ca 0x7dc10a87bd0e1a) (w 0x36c13186df0e66 0x163238dc693043e 0xe43d78837082e 0x1e9c3ce8cc1054a)) (q (w 0x30c349871b0f4a 0x1c440e783cf017a 0x66c256828f0e52 0x129c325867b0cca) (w 0x105e07284b1048a 0x1b7c3c281f70e19 0x87c360890d0d26 0x105c3c1876f1982)))) (q (q (q (w 0x66c34881cf0562 0xfb414783eb0cf6 0x2354122864b079e 0x3941288a190962) (w 0xac6079885e8337 0x3c420bc0db0e9d 0x1e6422088c30232 0x105a078c7770962)) (q (w 0x52407880bd0186 0x66c40c87990eee 0xf3c12883eb1432 0x39425888d5039e) (w 0x18fc11f40f18c96 0x98c33a818d107e 0x46615881188337 0xb3c3fc856d0335))) (q (q (w 0x242c373840f05ae 0x73c1e780b30172 0x1fcc25887971342 0x199432580e50fea) (w 0x81c08c419b81e2 0x29c3fb42518502 0xac408d802b0b1b 0x98c1408251040e)) (q (w 0x66c1f5844101b6 0x1e5c0a6815d0eea 0xf3c07887ff0fe6 0x39425888d5039e) (w 0x84c03f40f18c96 0x46408b828106be 0x27e203fc2b111be 0x124c03f87a510e2))))))) (q (q (q (q (q (q (w 0x1e0c11b878e80ff 0x8b40b3816d00fe 0xf9405b82451806 0x1e2c168407f815e) (w 0x1ddc11881490c76 0x209405b865716ce 0x1fe057807f1032 0x8aa08bc93d11b9)) (q (w 0x24f444941198daa 0x1ec406a86fc8293 0x524116816d046e 0x310c33e4117822e) (w 0x10c20a4c2150aea 0x66e46e88b707ca 0x20ac48480a91205 0x98c10f889b02da))) (q (q (w 0x1e944498ca901b6 0x2c744e48c908153 0x6dc05185bf019a 0x3ac20780550dce) (w 0xab41968107027a 0xfb43dc8223054a 0x6440fb82130ed6 0x227c45c82630dbe)) (q (w 0x464660884b0f62 0x199432583cf07ca 0x39425684a70962 0x66c0548693043e) (w 0x1014356807f022e 0x235407284b101e2 0x3543a7407f839e 0x1d3a054c9c701b6)))) (q (q (q (w 0x87c53e80db014e 0x20943cc86570152 0x39425881cf00fe 0x10a4410407f81e2) (w 0x1ffc1f280af12ee 0x45e0a683408153 0x66e3cb81198daa 0x1fc3ff87f31016)) (q (w 0x39425888d5039e 0x6fa03fca2301e2 0x24240d340e58496 0x3c60b787c30ae6) (w 0x24fa111c0db0fed 0x984426422b8316 0x6942b8817e846f 0xa9c6444251833e))) (q (q (w 0x35406d882a8563 0x2cc05c86e685a3 0x10a62e386b086bf 0x305a37ec50d0f59) (w 0x27943ab470d82de 0x17da38dc675188e 0x209225fc4bf0992 0x17ca264c6d70da2)) (q (w 0x194c65e47578b8e 0x1dae5d885710b4a 0x1e2e63e817f0341 0x8543d6c6d30505) (w 0x60c37c872c8f73 0x2136129899a9043 0x8721a3c3470601 0x22640518519055a))))) (q (q (q (q (w 0x1e2446186930e5e 0x160c0d7857f08be 0x1cba051c8051082 0x6bc10e801901aa) (w 0x311c45141af9082 0x2bec16782dd1132 0x1bcc0008165081e 0x1fa40d586ff035e)) (q (w 0x22c408c881e8003 0x1405981910146 0x22343d580db0002 0x1894357849d0962) (w 0x1614332864b079e 0x1fc3f485830b02 0x63429c88a28003 0x162c185810302))) (q (q (w 0x160028a11103d 0x445a87e90cca 0x603f8805043e 0xc7203fcc5b1129) (w 0x1b92051c3af0572 0x6ae0f28191839a 0x6be321818512dd 0x69210eca49047d)) (q (w 0x260430440498092 0xbe418f45838506 0x16160b5899685f3 0x692372c06d11d1) (w 0x2b220c3c201030e 0x1b445d8406180c2 0x16942b885268de7 0x21060a782808dff)))) (q (q (q (w 0x1d5a42fc9911355 0xcc3c9475795d6 0x8cc3c9c52b0a4e 0x8840b381be90e3) (w 0x18244dc231045a 0xb6c20540618412 0x23563278c96916f 0x5246ec59713e9)) (q (w 0x1b0a474c46b08f6 0x28ac3c945e38bc6 0x5bc64f49039806 0x11ac47483f09217) (w 0x11a423c85f687e3 0x24362de892291d3 0x22da48fc2d501a5 0xb5c63b48b7895a))) (q (q (w 0x25d6027829885af 0x30ba378c0d50de1 0x112448949818ace 0x9f446d499188b6) (w 0xed4284427d9212 0x26861d8861091b7 0x326451b818517d1 0x26ae31786291422)) (q (w 0x26ce16e82db18ed 0x6fa486c2cf1219 0x84c36f40898112 0xadc65e86a0938f) (w 0xa0a4fac6530b62 0x8542d68a19846e 0xd0434281609457 0x22fe33488be82c3)))))) (q (q (q (q (q (w 0xa1251fc2dd1381 0x19a4206428591be 0x1ede3db825e94a3 0x17f452546bd8d7a) (w 0x1aec1c28a8c8bfb 0xa3c1584a4b8d0a 0x8fc0f68bce8563 0x1a943438ab883db)) (q (w 0x29963358c0e94bf 0x237a534c5d31245 0x2a7635182830b5a 0xb2254fc5d30c1d) (w 0x149c01a82c986b2 0x194c2d285630a4a 0x5e429540358a1e 0x7f41414ac1857e))) (q (q (w 0x1dcc23e87e29593 0x2ccc1d2861095db 0x14943438b6f056e 0x89461f4afb8a4e) (w 0x2c0e48481a49603 0x286c598863715f5 0x151257dc5a50ca6 0x2ac0d04b078bbe)) (q (w 0x1f0c0b785851212 0xd43f24b298a1e 0x149201acbd30fda 0x1bfc2d281710592) (w 0x1f8a164c6530a1e 0x5c44a546ff9166 0x7ac2f342bf857e 0x1fb457d87e49667)))) (q (q (q (w 0x2bec3d34b398fba 0x7ac0ad4b678f3e 0x7ae11b8c3e82b7 0x2f4e10f818d071e) (w 0x8da2b7c56f15f5 0x15bc4444afb871e 0x1ba5f4c89110ae 0x4c39f4bf9808a)) (q (w 0x8d2607c015001e 0x1dcc5768153139e 0x8d63f180af016e 0x273e10a8afb0505) (w 0x2bba576c14f0ee9 0x87c5608175046e 0x1f9c2878675127a 0x195c2a687dd0fca))) (q (q (w 0x2bbe5e9889682eb 0x305e450856f10c9 0x22aa615c1611175 0x2ca62a689f31652) (w 0xee40a68ac30a09 0xf3c3ee87e30f2a 0x127425884930c96 0x98c27c87a498bf)) (q (w 0x259414184110c22 0x153462f82151456 0x127405484b10002 0x31ae2028a230926) (w 0x18242f582c9164d 0x24ec2d683a90772 0xa1c23488df04ce 0x85451a814d1816))))) (q (q (q (q (w 0x99e59c8be916ce 0x273c24e823518bd 0xf94133851318d6 0x124c000854d080a) (w 0x288c24e84b10d5a 0x224408b87ae846b 0x127425882350fda 0x2b0c48b41179446)) (q (w 0x534131828702b6 0x1f9c3f187950ca6 0x8d62a6864b0fca 0x99e44481190f4d) (w 0xd043cb814d0ffd 0xf3c20280a9046a 0x288c24e84b10926 0x45c000855b0aaa))) (q (q (w 0x5d434982668153 0x45c2aa855b0152 0x288c24e84b10002 0x1a4438787f08153) (w 0x45e0548a230926 0x98c4328bed00fd 0x8541ba81611456 0x1534202855b1856)) (q (w 0x45c0548a230002 0xa0c0fe871a80ff 0xdd40b089f31156 0x58460b88ba846b) (w 0x22ac38d88a08e1f 0x155411a816104c2 0x101403f870f0bda 0x1fe08b80a90002)))) (q (q (q (w 0x2a645d85551651 0x8fa08bc1850f15 0x9841778299044e 0x1c6c6238675031a) (w 0x15543298803057e 0x43fc89e91012 0x1b2436a86d30dfe 0x2f4c5df423580fe)) (q (w 0x1b4c000851314e2 0x5d237fc23500fe 0x225a0bac7ed0aaa 0x2f4c387c89d0aaa) (w 0x8d437f81750d26 0x5d603f86d30002 0x43f880a91019 0x5d403f86c90da6))) (q (q (w 0x2024164880280ff 0x156401a854d14f2 0x42b080a98abe 0x5d603f82fb07ca) (w 0x6340ad85e10091 0x143c41f871b192a 0x3124535854d0fda 0x5d436980010ac2)) (q (w 0x1ab403f82fb080a 0x56e5988b6e8093 0x2bbc0bac16f1205 0x195c17d83e5006a) (w 0x15642a6855f0ac2 0x5d43f642358002 0x153411a86d314d6 0x12432b80010ac2)))))))))) (q (q (q (q (w 0x12603f82fb07ca 0x1a440248b170151 0x403f82fb0ac2 0x24e444e40a987ca) (w 0x2a432b81751142 0x157c2a68b17006a 0xbec02480010ac2 0xd634883e500fe)) (q (w 0x1fca024c2e714d1 0x16b439d407f806a 0x2c1a054c5d1167e 0x5d633681bf0156) (w 0x173a11ac2b712a5 0x174c024860f032e 0x2fac4908ab9074a 0x2a7a024c0b70eee))) (q (q (w 0x16ac30842b7874a 0xdcc15b8ab90762 0x1a9215bc6870d12 0xadc32b80490616) (w 0x15343eb8551103a 0x42af881300fe 0x18dc50d4049806a 0x16943eb816f0a4e)) (q (w 0x42a680491036 0x12603f8657006a 0x6fc05585e10a89 0x18c434386891572) (w 0x192c63286a4856f 0xadc32b870d053e 0x143c0b78955132e 0x15543eb881b103a)))) (w 0x1fc02488230ab6 0xd4000854d079e 0x2c5c4598c528093 0x12634880490bda)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,6980034645),(1,28110329535436439895031814),(2,9408641211242195542120),(3,69824827506719),(4,1823994134176776196),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,702641815212294172),(17,792726454290980997),(22,792726454291046533),(26,139101173637205),(35,9076843046387410083975),(36,139104394862677),(47,21763099804354644795244548),(48,52292277418492987725455495),(56,109962438246537),(57,1080987069898621072),(63,139100301221973),(65,515044718053547161499015979150),(68,837764099362398351),(72,131401304367238),(81,68010047270111171421732997),(84,9445881522748665946281),(85,1040433780048076967),(103,116560313417877),(105,572019281996062790),(114,9224227818652189425818),(115,633898146602654643768530436168),(120,8449514115399096279176),(122,75566055071195379098968221),(124,9224371956933029240979),(126,9224227823600260079763),(130,119859250970779),(133,9003096601389706879145),(135,837758051981418645),(139,70126110063690805383889065),(140,1139534413736255647),(160,436895898468065297),(164,348489191385925354324619846342153684394153),(173,9445872508951535820977),(174,68725315903517),(175,959366238378991749),(176,9445881522746853695657),(178,160531650748420),(186,77077581330138582339649705),(187,8707908163811694452869),(193,161631296610310),(195,8892375574860163776647),(196,9335052399378812420126),(200,4021867623168180863004),(202,1035925232349929606),(204,436900846605951005),(205,9335065917328144539678),(206,1139540463197888669),(213,33551713361930227492012060),(214,140202833617056),(215,5172623589183318235869285648244903),(216,1769972931565568044),(219,2150187984958800258232302042628102),(221,8449599696438547423365),(222,68725987065885),(223,12483674284),(227,20605326119329653072614739004164243522),(231,168),(233,58337681320350175936618651),(237,508963937866604583),(239,140750441676849),(244,572010485164269597),(245,1040437628741451942),(246,77380329289354562200027304),(249,131957436235919),(262,106115355779217),(264,77380587593332631719485585),(269,139103321989265),(270,74355505694857300365991967),(273,98966718005380),(277,8892235973167319941255),(278,12148048020),(282,76473561146694288360972489),(283,12953575596),(290,869283245211238428),(296,596741507091464576815783280772),(303,140200686117036),(307,76472970675210550382428190),(308,69825297276990),(310,12819202207),(311,1148550411634155656),(312,9408947493956987871391),(314,17114325164),(318,9482734445509794406566),(322,1153027619022962847),(326,80273342496835),(331,108311694327940),(332,109411205955716),(333,116008275722372),(334,124804368744580),(343,1031442526463664276),(344,262470492295739760873408970758),(345,11953940565911115702276),(351,9003051565391755419781),(355,1026937276964864197),(357,1026932878649892996),(358,125359158239381),(360,123155973701728),(363,17614096576439607659686152916426702852),(367,968391031363379333),(368,8707894637619850805385),(369,12027736550504854511622),(372,563005484463366173),(378,963883583378350214),(379,1035941177416278150),(380,4706088545150464936051577227116678),(390,21103969179242167418100723351493754924),(392,896324638145159302),(393,38387748713329811161595942),(401,8560262142083443769477),(403,12396716470724299653136),(404,8892344059558377029791),(405,8117288054694178070661),(406,15053020595190753755202),(408,112709740839044),(410,4353900032388126728239),(411,113809252466820),(413,4612194981816908292169),(414,120406322233476),(415,140202833617053),(416,140750441750688),(419,3837341644433029382212),(423,140204712902849),(425,9445872495206566863053),(428,140754468577477),(431,1842018981268070406),(432,72544293960510360868069524),(440,38387453479846891496267846),(441,132503634845865),(442,1153054008711561385),(443,572019280922140745),(448,14966915271),(452,12027736547755672788998),(455,139100369035433),(464,9335043411426850447508),(481,468418346611163153),(484,8412688192242479177875),(485,572025879535558743),(497,8523422693281852891271),(503,50583239688212),(504,8302030241950336450717),(507,9408911461862038323398),(509,990910679573102740),(513,64879038546007),(517,6308945990),(520,140754468831452),(521,62128917282833),(523,105563787772036),(531,5192928284428498070106432943407262),(532,4686022498755535159343),(536,1139527266105262229),(537,1148541612990996640),(562,141304223744096),(581,1135030266232471708),(584,53332622778385),(599,1153045212618367133),(603,1148540514217754783),(604,2555846082063747991168796903096350),(607,1013432525396541599),(612,141303419248764),(621,4612109407376003186714),(648,15436906723),(650,127006345150633),(656,53332488618001),(660,1062977070777794724),(663,1071984270166614182),(665,66497340266405617623793809),(671,54709354136819870991163484),(672,4280153591239049781284),(676,9408924972660920205478),(679,563007134804648013),(683,4353940564784773193801),(695,9445872508951535886529),(705,5192893616968946697627813876285558),(706,9335097462319832473769),(707,37783433390990833404936269),(708,1085493417432424617),(709,563003286044188703),(710,98966046818436),(719,13429734148748914294828),(720,901257829432703996034072281156),(721,307042076661112988414421516332),(731,1080994217999302828),(732,76171182140357687318487176),(733,1135037413527748780),(741,314470321470415540720478142508),(742,13503521126143398363182),(746,9076883579334148505775),(749,77380144848956864486310063),(753,77078245480477032680243375),(754,1144046262788341966),(755,1080995317645164718),(756,1144046262788145326),(757,1144045712428351662),(763,119860593524916),(766,9408947495606993559729),(778,54432000286740),(780,69826371108926),(784,1049449226176897124),(830,77380144857960215047700649),(839,1144052860663316666),(841,15369412777),(851,53332152991775),(853,9408812373322977894598),(858,9335151509363248971948),(859,9408947495606255362220),(860,1153061708514443436),(862,633902378470293669817414828225),(863,1153061708313116862),(864,623994321104915166432152141844),(878,3910970977696532979718),(879,106114684551327),(880,1787965337157812228),(881,1026930678283542597),(882,1085478022457639057),(883,1842008532686258180),(884,4280131071041755308100),(885,4169459613798484222000),(886,3252501),(887,3350811),(888,138549136490620),(889,9335178533710396661980),(891,3350821),(892,3252519),(893,3285287),(894,35062686155517870314504269),(896,216057927589906),(897,3910970977696532963332),(898,1819512527466643500),(899,1842030525603495980),(900,14352044320389790793794),(901,14499618272979467206722),(903,1080990369707794532),(908,1012670619247540833864292384772),(909,9372026980363983503529),(910,3252549),(911,3318085),(912,9076870067985376272585),(913,1148557009375518910),(915,3252551),(916,14942340130748496445506),(917,9445881521099197178046),(918,14610298737421724516418),(919,80273342496875),(920,92368775725188),(921,1026900988382969956),(922,2271892346101135253292025345753104),(926,121502545084448),(927,900800198816596040),(932,954843394345042004),(935,105562915258500),(936,1134987379439861884),(937,1143994578694602878),(939,38387896309805347112812591),(942,1139534415213011140),(947,88255864944922923530485764),(949,77380587593330983257538729),(952,8560104498502420471974),(957,572019281996062758),(969,604184865318429938479321612437),(974,711649014467035166),(982,1139543209829449904),(986,1004372544080191591),(987,1148557008569901247),(988,1139543209829449897),(989,563003285104230429),(990,1080944183911415920),(991,7383106617615547026714953641328684),(992,8560320667435773526149),(993,125906632220841),(994,9445881516148374446240),(995,4990047236500344315685011329433734),(996,1076422440597127248),(997,8449599694789079015572),(998,53332488675359),(999,77380661380308926490812592),(1000,8560081978854747472005),(1001,73753035317191154398240964),(1004,40134322061329),(1005,963850593599782998),(1013,4686036009552672604239),(1019,98965845491844),(1027,1139527266105262226),(1032,1035908187637710950),(1040,262470492037476332792386478086),(1045,1008886589873487968),(1047,77380587593325485431103688),(1049,869299194170777760),(1051,563017031214735420),(1053,1044962122311188646),(1055,1044962122311188649),(1056,869299193499590801),(1057,68725181653069),(1058,15302557813),(1060,1035937877538299975),(1062,106113610014769),(1064,1080990366486749295),(1071,309520072839564499570345607236),(1080,4949482416688578056022603790172324),(1088,69826371084375),(1095,563013732343971899),(1101,1098977826559041684),(1106,1130473333042503774),(1111,1010196855158174857030877593632),(1113,69825498636373),(1115,69825901289551),(1119,4685936917166730920009),(1120,99517413433477),(1121,99517144998021),(1122,563003285842878496),(1123,69827377872958),(1124,4612208495363965493316),(1125,77077323026176458423279776),(1126,56631157776457),(1127,563003286044123168),(1128,13355434071),(1129,1153061708313116883),(1130,563003285440184340),(1131,69827377725500),(1132,1153027620230922289),(1133,77380144799410672119685280),(1134,2535581007852476998544656895000622),(1135,106115691282591),(1136,4353927054535982620742),(1137,1148557009576755393),(1138,12950091770787864870978),(1139,1148557009576927452),(1140,1139534415615606964),(1141,8744279165676485885988),(1142,9335065929974877429893),(1143,128105990357064),(1144,1040457422434017449),(1145,1017919075747807304),(1146,572025880072536158),(1147,1153060609606779061),(1148,53332018757661),(1149,73752777004220180550230217),(1150,860257356205703278),(1151,1153061709319930092),(1152,5172633493307947764658478781366352),(1154,1026943867390058592),(1155,77380144799411771564171424),(1156,106115355779241),(1157,135805055443113),(1158,1044962118283944007),(1159,1153060609002873052),(1160,16980549716),(1161,262470492037476332793191841836),(1162,134154714259603),(1163,9445872510600199151790),(1164,9335025395928627650708),(1165,16376045716),(1166,8560262140434176327816),(1167,4685981958111746515017),(1169,1071984270166769830),(1170,1071984270166769833),(1171,8707908163811694420101),(1172,1031423832416747653),(1173,4280113056093489889316),(1174,1139543209829277856),(1175,572022030372397118),(1176,9335052421375286984858),(1177,572019281996005438),(1178,8560329687829369200776),(1179,72846562326919316090921136),(1181,77380587593332631719485609),(1182,16980025492),(1183,8892235973167320187016),(1184,8560320698775009566884),(1185,2271904730338006202848682145497134),(1186,9445881522749001547998),(1187,262468981064678267941168398340),(1188,623995533130310267332200071364),(1189,9003051565391419875492),(1190,38387748641262869798314016),(1191,8560081976655388745861),(1192,1139531116677685405),(1195,76473634987712128721838227),(1196,572010484358971423),(1197,37783101295547713162223684),(1198,139100368904339),(1199,139100368904325),(1200,572025879938302044),(1201,76473634987712128990462130),(1202,140753663172768),(1203,1026930679088848965),(1204,508960090381426720),(1205,633898146676441616215547707565),(1206,9445818464106941382829),(1207,140204578291884),(1208,1153027619291390109),(1209,508960090515308561),(1210,13355860100),(1211,98966516178965),(1212,114905475416096),(1213,4612235521359776161861),(1214,16376045732),(1215,40545916528978668292919869428718125092),(1216,1040457419346706568),(1217,8117409653534122811532),(1218,62871263824369476659413128),(1219,869299193029853329),(1220,134155788001453),(1221,77078097897519442973646995),(1222,563015381611675733),(1223,42041906573286160531337514496486965393),(1224,2535563671855448907461402672087084),(1225,68725651431484),(1226,900805693085909013),(1228,4280081520999218257940),(1229,106115624075313),(1230,436900846605959197),(1231,53332622934045),(1232,77380144848956864352297136),(1233,122602056810528),(1234,869299193499607185),(1235,9445881522749001547966),(1236,8560320698775009263749),(1237,77380661398327724590244009),(1238,563017031214735452),(1239,1148555359906676895),(1240,8117436673481881297036),(1241,2150190460839210870385628521054212),(1242,139649251811423),(1243,9224480056518695862419),(1244,9224480056518695886995),(1245,15503720615),(1246,62870599741582824055120008),(1247,572013783363952671),(1248,495453140528324678),(1249,116558702747780),(1250,1153061705292710033),(1251,869287647553773713),(1252,16577372293),(1253,1126004372997922973),(1254,572024230469492830),(1256,14362591365),(1257,77077544414117043620905126),(1258,74357239914028594649227462),(1259,4685981958109867147281),(1260,9076811514592278274246),(1261,1148555359034204353),(1262,454910297112084500),(1263,4353927054535982620710),(1264,1099003665954807976),(1265,77380144848953015792959657),(1266,1144046262788087982),(1267,122609573044256),(1268,131956697628777),(1269,38387748713329811161628710),(1270,77380587521266241387438240),(1271,77379554463065167451390111),(1272,77380144799408473029337248),(1274,77380587552798586611278025),(1275,37783212016546201601605668),(1276,9372081014208897974367),(1277,508963937397014545),(1278,140750441668753),(1279,8781442908838572581009),(1280,16845807764),(1281,117661570236615),(1282,463926292795432998),(1283,8818075149170713051206),(1284,140204713033921),(1285,9224227823600260079773),(1286,69827377741886),(1287,572025877991768095),(1288,140200686010534),(1289,7268539639779721756708),(1290,12147826821),(1291,12147007509),(1292,140750441808044),(1293,1153060609606951141),(1294,56630687973449),(1295,69826371108951),(1296,562996688168656916),(1298,122604070346814),(1299,572025879736934494),(1300,138553766846531),(1301,9445872508952072691881),(1302,56631627399206),(1303,1040457421158785193),(1304,140750441676863),(1305,72846304040972138493558980),(1306,77380587593332632860598448),(1307,1153061708783009985),(1308,7822131125819338842196),(1309,135255970693295),(1310,105011884302430),(1311,495453140528324615),(1312,9408965512753543889007),(1313,1031445275377049801),(1314,42041784819373260522446995476057931856),(1315,140754602696880),(1316,860257356205449247),(1317,9445881522749001294014),(1318,9003002018649834406021),(1319,72846304040972138493051015),(1320,69825297309778),(1321,135252682358919),(1322,9335065929974743187604),(1323,810734802868887639),(1324,7121303498945285038167),(1325,77380661402830222222934182),(1326,9076870068535266418886),(1327,77380587606836833397866688),(1328,2150183033198643116711202311913476),(1329,1026930676807311390),(1330,4058752127208774099017),(1331,463922444504809545),(1334,1135039062794535017),(1335,1080989269122424916),(1336,131956831232101),(1337,8117526774613701460102),(1338,15302295669),(1339,140204712927445),(1340,125357748813929),(1341,140750441676945),(1342,134152566751365),(1343,14315051745353585434628),(1344,8449622216635707965641),(1345,4612172464368527310884),(1346,454914145604149277),(1347,508960089911697440),(1348,6678189784575616131140),(1349,9445872512250809188533),(1350,9445881522749001416894),(1351,9445872501804106162344),(1352,123314603042287727034376258),(1353,4685896383670841393178),(1354,64079746868077093224218708),(1355,4169459613798752714829),(1356,436899197338517535),(1357,62129588469808),(1358,633901773896676373711610577055),(1360,522470889196527684),(1361,572019281391935567),(1362,572010485097168925),(1363,572010485097603104),(1364,633902378470248625024578281678),(1365,106115690905630),(1366,1080994217999442092),(1367,1153060609204125883),(1368,1148557007630377119),(1369,9445872513900345139405),(1370,9408812373322977894601),(1371,1139528917520589001),(1372,119860593524928),(1373,3837377677628564643848),(1374,9372085538152712339582),(1375,62871559003799854209179781),(1376,73753035317191153861173381),(1378,9076843046387410583687),(1379,9408924951216752165023),(1380,1153027620231045289),(1381,572022030170808351),(1382,1139543210634780829),(1383,14429978654),(1384,1144032512651067518),(1385,563012082607079492),(1386,53332488618013),(1387,563003285440167968),(1388,572025879736918076),(1389,307042983687519092713074475045),(1390,9298240000218438697120),(1391,37783101295547713162223652),(1392,8117535783463230546077),(1393,508966138500735047),(1394,69826908086366),(1395,563013731270221853),(1396,9408965508355497582782),(1397,572024230804594735),(1398,869293694934720540),(1400,5839167558),(1401,1382804111938552931379938955723127713404846146),(1402,1040453574143418569),(1403,9408979023553701462238),(1404,1153061709319749791),(1405,1139516821416091817),(1406,140203907358896),(1407,138552894587004),(1408,127006345224358),(1409,8560158547195238596744),(1410,123314344747336099095494722),(1412,2353021987840693798823959604543492),(1413,35667149065323536439697440),(1414,11953868506667541897220),(1415,77380661380308928101482672),(1416,4280131071041889673284),(1417,16980025508),(1418,141304359002224),(1419,141295700902000),(1420,572022030170824763),(1421,134702322122836),(1422,60480052568102),(1423,9003002018100078477460),(1424,4686022498754461556768),(1425,108312969494662),(1426,468427692459982865),(1427,1026940575633997924),(1429,572025878662856735),(1430,76170185763930494244798588),(1431,1423172120959352860),(1433,1080995317645164721),(1434,572022031244574779),(1435,9445881522748867354797),(1437,1148550411634647238),(1438,8043748802220925706372),(1440,77078097884006443927199901),(1441,2271899778577775274351287710793772),(1442,15053047628335000698926),(1443,563003286044188704),(1444,1148557009375109293),(1445,140203907596481),(1446,981902380337037398),(1447,140750441808047),(1448,140750441808031),(1449,1148557009375445173),(1450,3837377671030823256069),(1451,14295670941),(1452,563017030409265229),(1453,508960090515300369),(1454,604183655912936430039030988932),(1455,68726255427661),(1456,9335178524913699397813),(1457,9372080983420290474079),(1458,572010485164277791),(1460,119688342092277903713206338),(1461,121502545199136),(1462,8855446076609772716231),(1463,132504104681649),(1464,77379554463060768935116959),(1465,8154415732221310812292),(1466,959366236432547868),(1467,1080983771162443888),(1468,1010193228122421060965725913120),(1469,70125667467949770584162437),(1470,563013732344234075),(1471,574473094970082798742581878982),(1472,73752444949314404689027219),(1473,633902378359595187678180262094),(1474,7969916788280344584325),(1475,8818075149170713075750),(1476,117110136520861),(1477,68725181661213),(1478,4612154448320548937801),(1479,218256011206660),(1480,12027664488512367419431),(1481,2990405),(1482,515041091276029769166397513864),(1483,4353900032388126875727),(1484,1153061707239014572),(1485,864784046986764425),(1486,14462814868921438027822),(1487,7674638256168252850309),(1488,436893149621911583),(1489,1107991623152033961),(1490,1148538315999994054),(1491,4686022498754864357455),(1492,8560104498502151766149),(1493,55531511914501),(1494,8892362086054467592393),(1495,119688268305299409180672066),(1496,9445872513900143747292),(1497,9445872506193897570336),(1498,815207064065974345),(1499,1148550411634352305),(1500,3837377677628094857224),(1501,1153060608667295957),(1502,6308946002),(1503,131956697530473),(1504,14160740439),(1505,77078356160953571847184574),(1506,140204712665248),(1507,9408979023553499766974),(1508,139104395731104),(1509,508960090515644448),(1510,77380144799411771899830473),(1511,9076834016644946051240),(1512,1139543212715376833),(1513,1139537712271237289),(1514,121506840191070),(1515,572019282331623472),(1516,4685981954811332132895),(1517,4685981954811332124701),(1518,436899747228942367),(1519,572025878663045180),(1520,436896997979717663),(1521,572025878461734974),(1522,8117540287063193264261),(1523,74357719601440902302261449),(1526,77380144848956865694474416),(1527,9076834016645147377832),(1528,53332622934047),(1529,53332622876701),(1530,1148557007496159389),(1531,1008927271266779232),(1532,109960827576452),(1533,633901773675279406685503455388),(1534,56630687899667),(1535,869299194170695825),(1536,9076798002144061571207),(1537,125906229469332),(1538,9445881521099398504670),(1539,69825498636355),(1540,122057871310972),(1542,1139548160517644445),(1543,981897982156275784),(1544,68010268698602297154412704),(1545,572025879736934462),(1546,77380144848956864553558185),(1548,1139534415481462938),(1549,35667370430758769629257801),(1550,1153061706366836926),(1551,609133602681357536394053042308),(1552,9445872510601273245907),(1553,8117490718327281238161),(1554,9076798003793396162695),(1555,9408979022453182972082),(1556,1153060609002799277),(1558,72846340934460285912645768),(1559,1044962118485704840),(1560,139647909871740),(1561,13503584177088541343783),(1562,9335065929974743187652),(1563,9371954918370355814558),(1564,531478088182685727),(1565,8523301078498788278405),(1566,1148557009039884481),(1567,127006345150630),(1568,161631296610313),(1569,591805464962424588981524570308),(1570,2393581855892524201326361998049284),(1571,127008962560169),(1572,131956831232073),(1573,436900846270406673),(1574,436900845800644625),(1575,140754468831459),(1576,35063018201414797586178116),(1577,141304224686176),(1578,117110136447109),(1579,436899746758762513),(1580,563003284634443793),(1581,1144031963700273247),(1582,64877830586455),(1584,9371909846632638414880),(1585,77380144799411770892746909),(1587,1148544911525953705),(1588,8523409192380991725769),(1590,69826371051551),(1591,531474789647925279),(1592,2576128491667288936085707345477676),(1593,53332622811168),(1594,1008926177124515936),(1595,262470492037476332790507159556),(1597,9445602264932790018193),(1598,1044931881915957381),(1599,9445800424966601416864),(1600,38387896309805347112812623),(1601,8560329705974398263431),(1602,119687567288493311217205314),(1603,9408965512754617893036),(1605,66498890031625530464845957),(1606,1148550411634647206),(1607,135252682383526),(1609,4280113054993776877613),(1610,130857387729065),(1612,1153061709118423233),(1613,135256373444774),(1614,563013732344225877),(1616,18777597050402363529304283675741339692),(1617,572025879938302012),(1620,123156309180512),(1621,2150158270771006118244577354039340),(1622,572010485164728400),(1623,4685981954812607651913),(1624,2292182188181463838263381710028846),(1625,6678284360168126455881),(1626,1157564204535644256),(1627,16175145189),(1628,572013784035156041),(1629,139103120556158),(1631,9003096605238333579460),(1632,132506252222624),(1638,1148544911525978281),(1640,69823436013043914066395305)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720568,get4 s2720568 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720568 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x208c2ad86931035 0x1fc3eb8049056f 0x6fa01ac0350002 0x174c5f340498b5a) (w 0xb264e581be80ff 0xb22173c3a70135 0xb2635485b304da 0xc2e2d884850d41)) (q (w 0x23a428189ed097d 0x170465043cf96e2 0x173e2118c68897f 0x23b22f0c6730e41) (w 0xd2c00146a1883e 0x1bfe3688a348007 0x2582386c66111e9 0x196c56047218c8e))) (q (q (w 0x175633a85d48e77 0xc2a03fc56900fd 0xa4c4a3430b8ca6 0x1e561ea8c6e8f17) (w 0x321a3ebc66b1835 0x199c5d347e58ce2 0x23b632689f68fcf 0x1f12481c1531981)) (q (w 0x12945ad47c58d9a 0x24e61478a609243 0x23720dbc291036d 0x15fc65848dd8afe) (w 0x254e14889b2928f 0xc4a4aac6d31455 0x160425f43138cce 0x74e0a381d2897f)))) (q (q (q (w 0x2c220b0c6c902c1 0x19ac38c49618ca2 0xb2632982c88e33 0xc5c18a81870b6d) (w 0x6fc1fe835b0596 0x2c0ea817d0442 0x1904200852314e6 0x120c118863b0d52)) (q (w 0x61e063822d0cae 0x182110c5530fad 0x5341944061828a 0xc5e2ad853e862b) (w 0x27720a2c1450655 0x1a240244329854a 0x3a024c6a50822 0x23fa195c3af0746))) (q (q (w 0x9e42f145239566 0x1a1450d427989b2 0x22c173453f8d8a 0x14664a3851885cf) (w 0x178e5a482750e45 0x22aa054c6c50151 0x200a391c8a10aa2 0x222a3ebc8010aa2)) (q (w 0x127420648ff920a 0x251e06d8752920b 0x265e32b8aaf037d 0x26ce2af855110b5) (w 0x26cc42c8559112d 0x1c3e538870e9367 0x272e31b862b0d49 0x30fc31f822502e9))))) (q (q (q (q (w 0x1c6a4e7c18d04ea 0x155440141f183e2 0x155442d471b9012 0xf7448c49dd90c2) (w 0x9945254919817e 0x127424f818893db 0x15944a041898926 0x7540bf49f38a1e)) (q (w 0x1f1a0bfc1a118fa 0x5123e3c18d0cea 0x5c44d44145818a 0x234449149f78a1e) (w 0x241430f86af0b7a 0x5143a748d1893a 0x20fa0a2c0db01aa 0x30ba482c29d0532))) (q (q (w 0x354482826d02d2 0x7c464a4a1b81b6 0x129c1ea8a9283e3 0x28ae00d851c9447) (w 0x94c2a5863f187d 0x287c13482cf0b7a 0x9a633a840d0816 0x18e43524a358962)) (q (w 0x298636a84751502 0x16da534c0bf0fed 0x6fc35a80f31846 0xa5a0ffc20903fe) (w 0xb141608013002a 0x19a40c688d08583 0xc1415182d691a3 0x66c3ff42d7860e)))) (q (q (q (w 0x9a20c4c1890962 0x6240c6819b8cd2 0x6263f981cf0a62 0x120c34383db01e9) (w 0x29ae22087cc81eb 0x11fc538c8e30fe5 0x2be452584d10bee 0xd43fd89110cda)) (q (w 0x29ce0c4880d04ee 0x29cc549c6c90fe5 0x17da539c189101a 0x11d45384a9f88fe) (w 0x203401a89110ff6 0x24445384aaf8312 0x29ac0c4880d006a 0x29cc3cb8aaf0ffe))) (q (q (w 0x29ae2368a9e8313 0x29c601780290135 0x30d2539c7071689 0x19c44f64a9f8596) (w 0x2abe23686a493db 0x19543388265084e 0x4ac1a744278d0a 0xa7c588412b8682)) (q (w 0x188c4bf4ab38b1e 0x59c117497f879a 0x2a7446f863b1583 0x100254ec21506ea) (w 0x3c009829b0196 0x19542d882c1002a 0x1dac34382c09587 0x18e41fc476b9762)))))) (q (q (q (q (q (w 0x2be625e8c0495df 0x31d230bc61712fd 0x6fa23fc46d08fe 0x1a242c283730bb6) (w 0x176e2b885a50c6e 0x15d44e88bf904a1 0x46410d8117030a 0x20720d9c1b3042a)) (q (w 0x18342b585bd0442 0x1a1c35242518dfe 0x9424bfc4750caa 0x25fc55c85ab076a) (w 0x265c100881b1026 0x94623a87f31852 0x11d432a8a4d153d 0x176e2ed876a93a3))) (q (q (w 0x1a9254fc69117ed 0xf5463b4abd957a 0x155e50e8bfd0aae 0xcc24eecc4913b9) (w 0x31540608a8b14a6 0x2034618821f15f6 0x2af632a8691157a 0x23dc0b7863b045d)) (q (w 0x2c261d184fe960f 0x179c35f4b29884a 0x2ce605380ca9663 0x18ec56085b71775) (w 0x2cfe32a84750d4a 0x2d1621283af09fd 0x30d25a4c5eb0c19 0x19541608ac31842)))) (q (q (q (w 0x4c14d4ac388ea 0x24640dd86390616 0x11d41608ac3186a 0xc2e61489968377) (w 0x6da22bc45709d9 0x4fc3b741b798e6 0x2536332894c9233 0x1022561cc7f0b6d)) (q (w 0x962149c2910526 0x92649989cd0492 0x29425b3c9730eb1 0x22fa528c9cd0c3e) (w 0x30fa45fc9cd0c3e 0x2bbc3524b718326 0x1bec38a4aef8caa 0xb740f082490306))) (q (q (w 0x34c58e893318da 0xe5c22b46fb8b7e 0x170416d88e088af 0x25364a684ea8e2b) (w 0x9225d3cae51169 0x926189893303c2 0xc4e35781e50b99 0x294a491c1931245)) (q (w 0x3052529c21f0c62 0x1cf43b54bb18da6 0x2ec4304838b06fa 0x16942b886d3042a) (w 0x239e32a88e68ed7 0x2eee2c082211145 0x281438581e31739 0xaca5cecbbb0442))))) (q (q (q (q (w 0x6e18283010036 0x32125ddc34f0f31 0x1dba5f3c01b0e3a 0x2fa63cc813f17ea) (w 0x45a54ec6d31539 0x8542ba80491276 0x45e32a876b0da6 0x1dae2888bc1184d)) (q (w 0x14da49dc275187d 0x1dda203c623080e 0x4ac2134bc1978a 0x10143f986c90257) (w 0x1fe2213c1cf09be 0xe2c22088cd022e 0x45e0e784eb09d2 0x45c5e2ca511011))) (q (q (w 0x45e213880d0fe6 0x45e08b81891005 0x109e032806b0f79 0x12745f5c4931975) (w 0x30cc29d4117822e 0x1a145204bf7880e 0x1e6c33882770a6e 0xa461488295109e)) (q (w 0x1a941f98511184d 0x2c5410f82310d26 0x1daa14ac6850caa 0x45c298821f0d26) (w 0x1ee21f9c655039e 0x2d4075476b95f6 0x102c0d2895300a6 0x2ef440983d70aea)))) (q (q (q (w 0x180c35447b9919a 0x8041b989170d12 0x3043a7818b0f72 0x209c3bb8aa51236) (w 0x61c62a86550ed6 0x110463981cf022e 0x23ac354437389d2 0x1ef4324850d14a6)) (q (w 0x1a4c0608163113a 0x208c49e8afb1626 0x1954274844106e6 0xdce08b81cf18aa) (w 0x228401e8a2b00bd 0xf5c52880eb0816 0xe7c1cc8bbd0c46 0x2bc0b186650806))) (q (q (w 0xfcc49e8b130d26 0x17e27581cf022e 0xdca201ca51104d 0x19945d383f300be) (w 0x242c545405f87e6 0xdce3648aab151a 0xfce49e80c1082d 0xa542f6837318aa)) (q (w 0x3043a943739776 0x316c62a893d01b6 0x25021b9c49306e6 0x127c1b946038ae6) (w 0x45c298805f093a 0x251a02fc405039e 0x5bc58947b981aa 0x301c249829091d7))))))) (q (q (q (q (q (q (w 0x199402f82931872 0x5842f1882280bf 0x1dac4534291852a 0x9a44134293903a) (w 0xa4c134c18d17a6 0x17c33284050522 0x24ea148c117039e 0x25f440e89bb02ce)) (q (w 0x6da0b0c21f02c2 0x1ea44a6840b0f2a 0x204401c80db1796 0x228c455893d0182) (w 0x5841488c550cca 0x19540e7811700be 0x10140b08269080a 0x73c02f86650caa))) (q (q (w 0x2f4c41341b7822e 0x127c32a837302c2 0x73c20281b7093a 0x3d202fc05f022e) (w 0x9e41d98ab9096e 0x1b45fa8685137a 0xd5c03085b681eb 0x30340ff874f172a)) (q (w 0x14cc16480c5017e 0x2334409806d01ea 0x120c5fa88e70eb6 0x1a143388be91782) (w 0x4fc09781cf0caa 0x3d602f81430272 0x24b43d789c70ed1 0x16f450f4117825e)))) (q (q (q (w 0x58610b818513fe 0x2e5403086010d69 0x31405f874f1736 0x85c0b085330092) (w 0x1e643ad88230906 0x195408b8777104e 0x4e409f812f039e 0x18607a805f0286)) (q (w 0x45e3b68aab130d 0x3d4030840314a2 0x50c09c812f039e 0x5143ad406180be) (w 0x2fa45e0834f0906 0x45c41340f5825e 0x4bc249849d01ea 0x1d944e387a881eb))) (q (q (w 0x62407a8061103a 0x4e409f812f039e 0x2dd2030c05f0286 0x61c48d876f01b6) (w 0x17c09f813900c2 0x154440d405f8caa 0x15644094061903a 0x1dac3eb40f5903a)) (q (w 0x45e02f81cf00c2 0x3c009829d0a49 0xd4c1be80150582 0x1b4c5d88609105e) (w 0x5162d28655042a 0x3d62a6842b01ea 0x1fcc0b0c6d30add 0x45c07a8693030f))))) (q (q (q (q (w 0x17c0e784df080a 0x1dac468882681eb 0x2a402f854d0312 0x1fe2054c1cf01ea) (w 0x207207ac8030ab2 0x1c6a08bc8230aaa 0x17c0e7870f0d26 0x96c58041b78152)) (q (w 0x156c40d41ff9606 0x6245e982699046 0x2a402f81b7039e 0x27cc0b7818880bf) (w 0x325462383831406 0x10140e781b700be 0x1e5c0a683ce80bf 0x1fcc406885118da))) (q (q (w 0x2cfc15a8aee8153 0x20643b587fe836f 0x6ca13cc05f039e 0x73c02484050ed6) (w 0x314c13c84750caa 0x9cc0fa41b380be 0x26fc1288799011a 0xc2c1008295104e)) (q (w 0x28142de81810fe6 0x17b40e788130442 0x9e423a805f18a6 0x310a046c1b31036) (w 0x80433e86111566 0x10941dc87f30616 0x184324808d0aea 0x9e423a81b31036)))) (q (q (q (w 0x73c02f840518a6 0x2a7c4f6847e811b 0xb540698465112a 0x17c444889110ae) (w 0x1fe448f88088367 0x2af41978b3e84a3 0x9ce36a8475101a 0x2d840608a530661)) (q (w 0x24f457d8c55167e 0x29dc23a827304a2 0x99a128c1b30daa 0x216445088bf0962) (w 0x6cc53b8251113a 0x2a2c11f41b380be 0x6043ff821f15f6 0x4ac44a85bf13be))) (q (q (w 0x222444881cf080a 0x1994046870f00be 0xb4462a87fe8257 0x11942df8c6d0f4a) (w 0x73c02f88910256 0x11d40db412b811a 0x29dc05484250daa 0x6cc09586d5084a)) (q (w 0x2062054c08d039e 0x297a095c05f14ee 0x124c4098b29168a 0x4ac41386fb123e) (w 0x206423a88230caa 0x20820d9c81b00be 0x6de2f881db0b26 0xe2c64583f30fe5)))))) (q (q (q (q (q (w 0xb743cc8425036e 0x31b44408813059e 0x16fc48f80d313be 0x11d438a81b308ca) (w 0x203c40f88231036 0x23438780a91032 0x2d52046c05f0cca 0xb7420540a980b6)) (q (w 0x6de1eb840c8367 0x94616a8bfd1889 0x99e23a85db0de5 0x99a139c5bf1381) (w 0x1b5458342678da2 0x2a0431e860284f3 0x1ffc0b78ca88523 0x2032149c05f0d22))) (q (q (w 0x11d432a8a7704f2 0xa5434987f2852b 0xa560e7808d0526 0x202445f811914ad) (w 0x105c3cc42c984f2 0x300c62a84b10182 0xb2441187f3117e 0xa4c13384750caa)) (q (w 0x204c0b7829084cf 0x29843fc42918fe6 0xa54133829104f2 0x23414984750caa) (w 0x2d3c0df408d839e 0x18ec3448ac11212 0x195436a880316c2 0x17c4458475039e)))) (q (q (q (w 0x17e046881d011a 0x17a046c2131349 0x4ac41342678312 0x73c133805f17a6) (w 0x9e651a87988257 0x17a148c93d04cd 0xa4e0e7826717a6 0x1d3c0c780db04f1)) (q (w 0xa4406080c90526 0x99c02f86650256 0x19d4647405f839e 0xa944ad412b831a) (w 0x108c20e418f8aba 0x333440242678986 0x6fa13cc81f0fd2 0x1a342ea854312d6))) (q (q (w 0x2edc39586370d16 0xa4613286cd0ba2 0x19dc4ed863904cd 0xbac2b6854684cf) (w 0x228c13c88b48527 0x87c32d8a7c84f3 0x364070872f100a 0x87c00287e8852b)) (q (w 0x201444c85510cc6 0x9e445a887f052a 0xf6420f841c800b 0xa562e98a5c84f3) (w 0x1c82164c62d0839 0x31543c4886f08be 0x2014070872f1186 0x22c42bf80d9039e))))) (q (q (q (q (w 0xa0a16ec87f000a 0x1b5411f8197832e 0x207c10f8afb1626 0x21fc33b81cf100a) (w 0x129457242dd85ba 0x21fc33080df0f56 0x1616e8005111a 0x102216ec34d0b3d)) (q (w 0xd365cb83690c46 0xd3e31886351415 0x75c0ea810f006d 0xc241878299036a) (w 0x194c20e8c010b6e 0x4a435284110c4e 0x17c40a410f815a 0x4a428141d7806a))) (q (q (w 0x306440b412988d2 0x140c0a681d70252 0x23dc3fe412988d2 0x75e01a84690d0e) (w 0x13fc1dc810f0a05 0xccc0eb83df1832 0x6fa087c4690d0e 0x107460082f70baa)) (q (w 0x104431385ad0bfe 0x306407d89cb0d4a 0x1a1c27f833907be 0xd440b41d788d2) (w 0x140c0ab81d70613 0x13fc1df810f0252 0x181414141d788d2 0x2b4080841104b6)))) (q (q (q (w 0x54c09484ff1832 0x2aea187c4690a06 0x21ec42a805d0abe 0xefc0eb830f0ec2) (w 0x13fc1c586870de6 0x75e087803508d2 0x10440da86530b6d 0x306405681010d4a)) (q (w 0xf140aa81510612 0xccc19c810f03ae 0x11a428184ff0d0e 0x23dc3fd410f8252) (w 0x43c234897f0d0e 0x4a60498098821f 0x4020a8cc7d039d 0x194c2db81b5015a))) (q (q (w 0x75e352841112aa 0x5ec01b80e10679 0x2043528653058e 0x1a1c1998101036a) (w 0x23dc0678071015a 0x107c60c821b0d0e 0x12ec234810f0846 0xa1a01bc6d50682)) (q (w 0x1c65b785ad046e 0x94130800b0251 0x16dc03d820d01a2 0x1c41e283611586) (w 0x67407d86a50ca6 0xce406f803701f2 0x306434388f70666 0x14140878423083e)))))))) (q (q (q (q (q (q (q (w 0xde25d84690daa 0x5340a981d7039d 0xccc36a8c19006e 0x1ff201bc4690d0e) (w 0x1954038c7fb006a 0x33e3138c9a8103 0x11a447b80810d49 0xde01b86d50d0e)) (q (w 0x214a040c4bd1931 0x1d2207cc75f00ba 0x73a080c05f006a 0x1fea094c6d50682) (w 0x2424141417b80be 0x75e218893c836b 0x5ec02f812902a6 0x5ee172841c8253))) (q (q (w 0x107c35080cb14a9 0x1304584421b87b2 0x9e406c8c1e858f 0x107c35081bb0982) (w 0x1ff20ddc67707b2 0x1b5447581bb11d6 0x6ee0e78129006e 0x265a184c1290ff9)) (q (w 0xc241c78afb1592 0xc2623a81cf0daa 0x1b543b58359167d 0x12bc06c821a861f) (w 0x6ec184875d061e 0x201a0ddc1cf0daa 0x12bc3fd830981b2 0x4a40e781bb10ce)))) (q (q (q (w 0x8e40da41298daa 0x92c48441bb844a 0x14c07542398506 0x8ec0eac1d5033e) (w 0x1a8c11c823704f6 0x12bc0818341025e 0x1b540dd80370232 0x5a401181d8861f)) (q (w 0x1a7c1a9c41d0532 0xd8631c84f109ea 0x8ec1b081d50821 0x1a244848283046e) (w 0xd040978677061e 0x38436a84af12ee 0xd0409781d4861f 0x75636a84af12ee))) (q (q (w 0x104427884f506a5 0x8dc13d823b03aa 0xc3c314862d0472 0x40c1a086770376) (w 0x46436a84af01b2 0x2c4201bc0e1006e 0xc2401b4119854a 0x4a41f286d5095e)) (q (w 0x12bc0eb87fc806f 0x4a401a86d507ca 0x19844434037806e 0x1304211817a8253) (w 0x364191829a82f7 0xb940bd81bb81c2 0x75633b84230746 0x73a0ebc2570851))))) (q (q (q (q (w 0x18f42a5423b806e 0xbda184c673083a 0x43a187c3790026 0x189c164410f8976) (w 0xd0632587fa8593 0xd4e34d86130d39 0xd8615d85730a51 0xdce2ee82f107ed)) (q (w 0xe0e07080d9052d 0x323207ec68901f9 0xfe2028cb3b00a2 0x10721c7c2c108e6) (w 0x10721e7c6350c82 0x5a1f9c2990536 0x114422c874915c2 0x440b43f78882))) (q (q (w 0x105e1cb8a968807 0x38a214c22516dd 0x129c5334431814e 0xa42dc446587aa) (w 0xd402f886888d3 0x134c26685f688ff 0x1ff402f8070896f 0xd1e1a5834680e3)) (q (w 0xc0225ac8e50969 0x266225ecb9705a6 0xdb448945338c96 0x164e2ac83048adf) (w 0x23222cfc99307d5 0x14da2dbc2a10b2e 0x2df22dcc5391722 0x2dc2cf45d5888a)))) (q (q (q (w 0x163c39045db8c8e 0x167e325859e8bc7 0x1e722ffc6730525 0x279c18e460181be) (w 0x2a645bc4605883a 0x18c62cb86948c27 0x18d610f8657184d 0x2234dc45b0b6d)) (q (w 0xffa34ec0b30172 0x17a234fc41f0cb2 0x1a862a3854303de 0x94c3fb812b0e61) (w 0x1074249870c8d6b 0x9e427783f88da3 0x1f0c41946f3883e 0x13f439f833b164e))) (q (q (w 0x1c3424983f30846 0xa6414b86f30e92 0x16fc33b82530536 0x1b543a886b51022) (w 0xcf419b8ab9039e 0x108c36844fd8662 0x1b46399833b181e 0x13f432e865b0e92)) (q (w 0xa6c14c86d50ea2 0xcdc55c85bf0cee 0x1ad44088331067a 0x1d24368875089fb) (w 0xa6432e86570cb6 0xcdc2df86770536 0x1ad44088331067a 0x8fc0cb897c8da3)))))) (q (q (q (q (q (w 0x13f43688197843e 0xcf419b8ab9039e 0x13f633b82530662 0x1e7432184a51149) (w 0xa6c14e80df043e 0x31d435a88110cee 0xcf4198833709fa 0x1b4633d89ac8d6b)) (q (w 0x1d243a8873308a2 0x1ad432e86570cb6 0xcdc19e84fd18ea 0x16e227ec7f70662) (w 0x1bce39686b58e4e 0x2c9a37dc65d07f1 0x17b42a6855b1292 0x1cac32d8b268e57))) (q (q (w 0x6340e7472b8ab6 0x2044339854b0e7f 0x19ec3588c130b7a 0x13f414c829d0ea2) (w 0x8ec55c475d8cc2 0x1d74198833d066e 0x19cc10f86428ebf 0x1acc49986791022)) (q (w 0x1d7432b829b053a 0x1802321c66109fa 0x1d7c63a8643094a 0x180619e8331066e) (w 0x1294321c1391795 0x180630087f68ebb 0x1d7e39886930fed 0x284432e8ac1035d)))) (q (q (q (w 0xa7439887f7043e 0x26b20d7c66f0536 0x2bc1f587658c3e 0x18d43a88451062e) (w 0x194414d829d0fee 0x6bc3a4875f0e66 0xcdc55c86010ea6 0x65a0d7c331067a)) (q (w 0x1fdc4ed82650c52 0x18d633781cf0d9e 0x2ae431a81af18e9 0x1d4c198833d066e) (w 0x1b3c4d541af8c02 0x18d62b989488c03 0x110422c8b750801 0x58c4be475f8cba))) (q (q (w 0x1ccc3b4c5911506 0x19742f689490edb 0x109463a829b0ebe 0x1fdc39580010e92) (w 0x4043a8829d052e 0xcf460781af169a 0x1db23f4c331066e 0x31d43af87e90ae6)) (q (w 0x1d44607829b084a 0x1cac00087490cba 0x2d3414e82970202 0xcf41988337035e) (w 0x18d4593475f8fee 0x1d7c1fc84410ed2 0x1d4400087490cba 0xa742f681010e56))))) (q (q (q (q (w 0x6bc5a6829b052e 0xcc419b833d181e 0x155a31ac7310fee 0x31c3fb45578cd6) (w 0x10ac1fc83ff091a 0x1d2417d829b052e 0x2d3408085610002 0xcf41988337035e)) (q (w 0x101c50e472b8c6a 0x19942b085bf139a 0x4043a8867b0c6a 0xcc419b81af169a) (w 0x1d5c4894407867a 0x1184226824d049e 0x11042008b750ebf 0x1ccc4d68591106e))) (q (q (w 0xddc2038811145e 0xa5c146872f0cf6 0x158400087490536 0x2d3433281010ea2) (w 0xcf41988337035e 0x53407141018c6a 0x4043a9874f0866 0x1cac0d787310fee)) (q (w 0x150c0c6857c81c7 0x19743fb41018a96 0x1584000874901c6 0xcc419b81af169a) (w 0x3002071c635067a 0x1f4c4a4429b8976 0x93c34b43318636 0x28421bbc70711ba)))) (q (q (q (w 0x20da203c21f009a 0x19ec3908c810ebe 0x114445e457d8b22 0x15c33582508c6b) (w 0x1154276425180b6 0xa5617882948e57 0x1cbe406816f0fe1 0x19cc2a183850839)) (q (w 0x1d7e06c8ad0870b 0x1db633982f113a9 0x2e023e9c5bb13c5 0x11cc46d47e98cba) (w 0x20340b6875e900f 0x62c3a948218fe2 0x87c32e823f122a 0x225427a8cc0905f))) (q (q (w 0x110418b88bb18c2 0x17c45e87e90802 0x29c509865d110e 0x221c02f88bd0c8e) (w 0x22ac28687230f72 0x20bc31988a10256 0x191c28e4317846e 0x1b5c1ba44f58a1a)) (q (w 0x1fa42ab88ba8fd3 0x109443282a30552 0x143442788b50df6 0x1da445d42a3853e) (w 0xa8c22087e9117a 0x4ac455865d00be 0x59c11b882f0c66 0x11643e642a382da))))))) (q (q (q (q (q (q (w 0x13d415188950553 0x4c418b87530072 0x4ac3d988ab0e46 0x2d5c11b87b90f22) (w 0x2284406816702da 0x22f40b1872f0fe2 0x1452151c88700be 0xc5e0c68b03044a)) (q (w 0xa8e43b88210545 0x13d6127859906a5 0xaca151c2a3104d 0x8540d042b3868a) (w 0x1bee1758a328aaf 0x19741ee80c107f9 0x1da63658b0e8e5f 0x107c1fe8a4d1671))) (q (q (w 0x1ee61ef865908ce 0x3a410c5af1341 0x2aa417cb3d05ca 0x161414987f712ae) (w 0x143c15f8c830ce6 0x27a43ea871b0ca6 0x2bd43fc40ab8a9a 0xa4e2f685610e36)) (q (w 0x10dc1bd83550bed 0xd861b08800857f 0x17da2c2c4670bed 0x152a1dbc3b70756) (w 0x1a044e6454b8f92 0x1c94393870b16d2 0x2a1c58586f28f93 0x37406b83f29067)))) (q (q (q (w 0x32e00580ca9147 0xea61d483b50bed 0x140a452c0d90fed 0xfc64f88c6307e2) (w 0x140c28484bb0751 0x231c12982868a13 0x1c4405860f0b7a 0x22c60e78215080a)) (q (w 0x21243ac805d0b25 0xe2c1dc83bf0ff2 0x200a2c9c8031162 0x1014038880b1826) (w 0x164e2c988091462 0x22c62588bc51005 0x19f445fc5bd0e19 0x23343fc88b1042a))) (q (q (w 0x164c0a687970962 0x1c44058803039e 0xaec1984593880a 0x14e416788490a16) (w 0x17d457581830a7a 0x19ec33385010716 0x200c513849310a2 0x60e32c88091016)) (q (w 0x60c212884904e5 0x20dc46b88010882 0x1cb437c80010ff6 0x22044028a27095a) (w 0x202440185870fea 0x19ec323871b10a2 0x60e20280711016 0xaec32c850b0a49))))) (q (q (q (q (w 0x23743fc8801066a 0x17cc4eb858f0b22 0xa0404681f70eb2 0x53451f81830482) (w 0x94c25884ad0f2e 0x1fd444086b1144e 0x202c33d88030cce 0x2144404840500e2)) (q (w 0x1b5c38d80010ff6 0x16120c1c1cf0b26 0x107c28489f1100e 0xd7c16c830284e7) (w 0xb1c2fb433187ce 0x164e12a89908a13 0x9ec33b822503d9 0x2f5c0e185409163))) (q (q (w 0x253a0e1c6490b2a 0xd6c23445958426 0xd6e0b885270a56 0xb3c17580d31005) (w 0x1aec599828288d3 0x1764410896e9193 0x2dbc3e7860f0bee 0xa0a2ecc68d0d16)) (q (w 0x37c3cb44298852 0x1dd2468c4a50f9f 0x1f242dc4135826a 0x236e4d688008f93) (w 0x17da472c4510f99 0x1db437d85cf056a 0x23ec2c246fb87b2 0x1f5c32c8a43175a)))) (q (q (q (w 0x161620f83d90df6 0xe3e32c838f0bed 0xe3c23380a707f9 0x1f5464189f70fee) (w 0x29e4287876d0cb2 0xf6420f858501ea 0x10ec4db45858a9a 0x19641ec80a707fa)) (q (w 0xa5237dc50f0ce6 0x169c65f42958ce6 0x1bec14a85f70582 0x202464189f70fee) (w 0x3d42b0850f0faa 0xa5632c854d0ff2 0x2bd417582bf0635 0x1ac032858c8b4f))) (q (q (w 0x315c3ba43218642 0xec43ac85f708de 0x2eb4220838b077a 0x1ac45248e79486) (w 0xc8417688e7064a 0x1c6c3ea82bb055e 0xa5415d8a430b4e 0xc8c1c142958a9a)) (q (w 0xcf2190c2eb19a2 0x8540c680d918fa 0x312c3cb43258fe6 0xdec3ac85f7099e) (w 0xc841c583bd0762 0x1f5c3ea8af50926 0x153414a8a7913d2 0x320c4fb88a4852b)))))) (q (q (q (q (q (w 0x1f542a6850f0643 0xa542108a7901ea 0x5d64c58174852b 0xa4c3b684bb071d) (w 0x1614404871b13d2 0xf6414a87ff083e 0xff4526858c8527 0x1db41c784670536)) (q (w 0xa56339865907b2 0xffc018894b0fa9 0x1bec07087f7058a 0x1f5214dc65907b2) (w 0xfe41ae85250ace 0xf6414d85f70582 0x13aa14dc50f0cb2 0x190c3fc45858272))) (q (q (w 0x124c26a85650f2e 0xa6c178841d070a 0x19cc1ec82950ffe 0x26e214ac8090a1e) (w 0x5ac29582c10d16 0x159c287865902ea 0x20245ec880c82eb 0xdcc0ba429b8272)) (q (w 0x159c287867307b2 0xa6c06b879682eb 0x1fe420f87ff02ea 0x320c4fb87f70842) (w 0x73c2b3850f052a 0x5d42b1832082eb 0xbda0bac7d50a1e 0x1b8214acba5184a)))) (q (q (q (w 0x1c6a02bc05b00ae 0x202214dc0f50772 0xefc160c7f90ac2 0x43fd42f18776) (w 0x27f43cb42f78ffa 0x50c09c87f30eb2 0xe1625284e68643 0x1cf21ddc1710c05)) (q (w 0xe9c3ff87590286 0x1c22c6c38b0746 0x4cc3ec45a781be 0x1fec3ba89770eb2) (w 0x1fe423a847d0756 0xe2c1c241338b1a 0x4ce09987ff0882 0x20343378a931289))) (q (q (w 0xafc038837d0266 0xe162d387968267 0x315c3ac41338266 0x11044bc4475877a) (w 0x23a43ff813f08fb 0x4cc2fb84710eea 0x11f43ff413386aa 0x1e5c4e381ce88fb)) (q (w 0x50c3ac87f30272 0x1ffc23e858d825e 0x190e09c84ec88fb 0x29e459d805105e9) (w 0x1f62028c3c101ea 0x1dd44bb82f5827a 0x158440483a908d6 0x11f417887590ff2))))) (q (q (q (q (w 0x5743ba42f18ff6 0xe8c2fb846b02bb 0x202c1aa87fd05e2 0xbc623e87fb0266) (w 0x1bee1d185cf0bed 0x202464183250751 0x29e42b0850f0faa 0xa6c17886fb0ff2)) (q (w 0xa6e2a6835508fa 0x17dc1d483a30581 0xbc614d835508ce 0xd542fb837d1929) (w 0xc9653c80f50faa 0xce40288cad1019 0xd54220838b064a 0xa4c3fe82f10ffe))) (q (q (w 0x143c4a440518536 0x15344f482bb0cb2 0x11041c58475064b 0xbc43ff813306aa) (w 0xa6c237877500a2 0x11f423a871a88fb 0x11041c5846f0eea 0x14414d82f10ffe)) (q (w 0xe94192871a85e3 0xa6c02882f10bee 0x1d62028c13306aa 0xbc63ff829b8a42) (w 0xe2c2fb83a3074e 0x1dd2192c3550882 0x119c23787ff15aa 0xc96220838b064a)))) (q (q (q (w 0x9ac09680970501 0x143c46d4097829e 0x25c40686a10cf6 0xc6421e880b0882) (w 0xafc1758439083a 0xce41e3848b0ce6 0x1ff437d8133090e 0x202419287fb0002)) (q (w 0x1e5c3f9835500a2 0x1bec3ff84ed0272 0xc943fd80010ffa 0x1441aa84410716) (w 0xc662b381ce812f 0x150c406857d1002 0x20143fa863d11a6 0x33c33a83ff1012))) (q (q (w 0x1fcc0578263031a 0x27ec14f80eb039e 0xde43ac813d00ba 0x1dd42fb83b706fa) (w 0x13dc279847708ce 0x43fd8355057e 0x14406f87fd0cca 0x1fe4099880b1012)) (q (w 0x9c45ff413d812e 0x1fcc406866d04d6 0xf040398caf06fa 0x37c3fe813d0ffe) (w 0x20241aa82bf0882 0x1ffa039c0970ff2 0x1e5c220838b0c86 0x1cfc184413d80e6))))))))) (q (q (q (q (q (q (q (q (w 0x2c416b88008613 0x3ac3ca8c95016a 0x1fec23b81cf0eea 0xc243fe80010cca) (w 0xeac3ac805d026e 0x1fd41b2837d06f2 0x14415f838b100a 0x1cc3cb80970ff2)) (q (w 0xa2a039c13d09e6 0xf143ea87f30426 0x4f427b84f900e6 0xf0a039c09706aa) (w 0x1ff4339841d059e 0x119c21c87fb0002 0xefc1d487f90eb2 0xafc1c584f30772))) (q (q (w 0x301204bc07300a2 0x158c49340b18d9a 0x163c14f86e30faa 0x1e5c39083011146) (w 0x2c440684ed0272 0x19cc20e82cf0fe6 0x10ec21c842d0ff2 0x14403987ff0ff6)) (q (w 0xe2c22082bf1016 0x25c0998355090e 0x2d41de829a816b 0x1ffc03984410716) (w 0x4fc3ba40b5812e 0xa6a09ec46f026f 0x1ffc220838b075a 0x13b214dc073012e)))) (q (q (q (w 0x2d414d85f7027a 0x1ffc1aa84410716 0x2c43f940b5812e 0x2d043f940b18876) (w 0x203433680b1091a 0x2f743cb84e7093a 0x11041c580b50ffa 0x1ffc0398355057e)) (q (w 0x13b2039c133012e 0x4e43e740978276 0xe2c05ac4ed0163 0x77c2fa413d8882) (w 0x1a543f98597097e 0x2b9c27a83eb0c3e 0x11ac3fd877512ee 0xe8c2fb842f08ce))) (q (q (w 0x4f43ff84f709f2 0x11041c587f51012 0x4cc405864706aa 0x4f6039880300a2) (w 0x4f41de83b905e1 0x13b209ec4410716 0x77e220838b0b1a 0xf4c16c82d30561)) (q (w 0x1741f583ef060a 0x1d6421787fb12ee 0xefc1d4827307e2 0x1ffc27b84f309f2) (w 0x11041c5880503be 0x4cc4058647057e 0x1fe4039880300a2 0x25dc30a41df827a))))) (q (q (q (q (w 0xa6e33182cf0a6e 0x304c12982870fe5 0x7dc14d8ba5101a 0x2b9c27a84bf0bea) (w 0x11ac3fd87750b6e 0xe2c3fa842f08ce 0x202402886470882 0x200c09e87f903be)) (q (w 0x13dc099880b00e6 0x234c355429b89f2 0x94c46c87f285af 0x20344288c130bea) (w 0x17dc187837d05ae 0xe2c27b84f90536 0x20240288355057e 0x1cc401813d03be))) (q (q (w 0x107214dc1331016 0xce424383d90cee 0xafc14d83c116da 0x4cc09e81df06aa) (w 0x13cc05a87fe827b 0x2d6220838b027a 0x3cc0a18bff0eb1 0x4bc3cb826b025a)) (q (w 0x17dc2768bdd06fe 0xe2c23b846f0ffe 0x1fec1aa82bf0882 0x14405a87fd0002) (w 0x110456a413d8fe6 0x30742fb41df8eea 0x77c3ff84f708ce 0x1fec1aa838b04ca)))) (q (q (q (w 0x14405a87fd0002 0xea209ec13d0fe6 0x7e4638429b88ce 0x1d644e685970bea) (w 0xedc404885115ce 0x11dc233829b0eea 0x1c840e68cad0ffe 0x4f4406867b11ae)) (q (w 0x2d43fe80010ff6 0x191c02880731006 0x20143fa81331016 0xd82028c4410716) (w 0x2032039c58f0b22 0x14da05ac493144e 0x313c41f4133897e 0xbac3f986d312aa))) (q (q (w 0x2ac2a687d50fae 0x1c4055816100e2 0x133c26a85f68157 0x7e606b87f6827b) (w 0x56a055c0ab0fe5 0x7c49c415b8da6 0xafe2298ad48537 0xbc602886870d51)) (q (w 0x71e0e388511019 0x13b42278443187a 0x17843ac87ff0286 0xd941be83a70746) (w 0x144c05587f50bee 0x1fec1c581871012 0x1a4403880511486 0x8d431b86a88613)))))) (q (q (q (q (q (w 0x194c1788309061f 0x71a178c0510fe6 0x13b4227844311c6 0x17843ac87ff0286) (w 0xd941be83a70746 0x144c05587f50bee 0xe2c0c388090ca6 0x1c40288a430ff6)) (q (w 0x178442841c78d22 0x129452283098b7a 0x254440687970cc2 0x194c055877511c6) (w 0x61c40480710fe6 0x1984471880c864b 0x1fec15f832486ab 0x43a15fc0711486))) (q (q (w 0xafc3ff84230daa 0x1441788357038e 0x71e3f980710716 0x1b5408789f50a11) (w 0x292a087c0710846 0x1e5a178c66f0f6e 0x129412982870296 0x1a2435786b1041a)) (q (w 0x1fcc1aa86a50cf2 0x2a9c0fd85a286c3 0x50c2fa85f1150e 0xd843ac81fb873e) (w 0x1fd4178880d0612 0x1ffc0c388090a26 0x290c05587fb021e 0x194c3f9869100e2)))) (q (q (q (w 0x1fd40fd42f186ca 0xc2440485130156 0x7ee3488071030e 0x149c06b80dd1645) (w 0x194c35486370a4a 0x17cc46f899a86c3 0x52c1b0858f0b66 0x23c43ea437d80e2)) (q (w 0x1874419837f9006 0xdf43cb84a50d5e 0x101440287f5154e 0x7ec3ac830905f6) (w 0xd9417886c9101a 0xd5405581871012 0x1fcc08787ff0ca6 0xdf60388a430ff6))) (q (q (w 0x2e7c06b80dd09f9 0x17cc27281f70c32 0x22c1b0858f0be2 0xdf409781390f2e) (w 0x203418481fb0eb2 0x17dc1b282f10d92 0x1ffc0c38809038e 0x290c05587fb021e)) (q (w 0xc3a178c7f300e2 0xdfa187c6530b62 0x1294357861d0b72 0x1c2c39282fb080a) (w 0x2221b0c7f5100a 0x52c498808301fe 0xd843cb813d12a2 0x17cc1cb839103ee))))) (q (q (q (q (w 0x163c2d98309057e 0x202447186a9101a 0x1fcc1aa80ab030e 0x1c41ef842f0ca6) (w 0x50419240838d0e 0xbc40418759073e 0x1fec08787ff061e 0x61c40480711486)) (q (w 0x77a041c1c70fe6 0x4da044c08308e2 0xfa207fc08308e2 0x1a82087c5330536) (w 0x200c33982eb0a1e 0x2ac425c83090b72 0xbec03884050242 0x1c9419c81870156))) (q (q (w 0x1fd4402842f0e16 0x1b2433786bc826f 0x188c09b899c8283 0xe5c1c8810f01fe) (w 0x19840f480890f2e 0x1fec1a08141101a 0x11c423684370eea 0x1c4402842f0d0e)) (q (w 0x11043f9851305f6 0x2260c388090106 0x142c28787c91005 0x1fd41f28489046a) (w 0x2ac17d8405100a 0xc2433084df0ca6 0x20241c8839700e2 0x20bc18d40ff830e)))) (q (q (q (w 0x43e2108ab70576 0x110408380ff15a9 0x3fe038810f0ff6 0x1a403180d701c5) (w 0x1ec46f812c81af 0x22c06b809b0226 0x12945f8407b829e 0x1d6403d87970137)) (q (w 0x12142fb836503f6 0x1fec22080ff0eea 0x61c4048071021e 0xfa414d83ea80f7) (w 0xe5c1c8861f0d02 0x1ec24984e70d5e 0xbec40286610612 0x61c40484410a26))) (q (q (w 0x1c408787fb0682 0x12140cc877480f7 0x5043cb8493096e 0x1ec40686851562) (w 0x1c4044810f0ff6 0x1ee04181c70fe6 0x1ec041c23b0ffd 0x15cc0e7407b8fe6)) (q (w 0x12942c2407b80f6 0x107416785368113 0x151a06bc3cd0c46 0xbac287856503de) (w 0x3fe2f285e90ce6 0x43e3ba89770a65 0x3cc068820d157d 0x12141d9811b131e))))))) (q (q (q (q (q (q (w 0x1e4173411380fa 0x44c07185f700d2 0x4e43ba879701ba 0x1fcc2f6807b027e) (w 0xf7c1f0862d0c72 0x50c3ac812f07b2 0xf34087411380e2 0x46e03883d90ff6)) (q (w 0x124c03888d11975 0x203209bc11309d2 0x4dc22088e311a2 0x506038862d0fe6) (w 0xcc03484150639 0xe2c0a7898f01a2 0x5044b984eb0eb2 0x1104471880d08d2))) (q (q (w 0x2004089811b026e 0x18e43f985ed00f6 0x1c41ec83e10c5a 0x1fca041c7f30106) (w 0x2bb453840d18476 0x1a43fd831d133a 0x25cc22087591916 0x38c1bd838709d2)) (q (w 0x38406c88d1083a 0x3443ff87f30cee 0x17dc55a880d105e 0x1ffa089c08300e2) (w 0x44e08980d10642 0x1a1c3fd8911155d 0x4de554880c8237 0x203433784b71705)))) (q (q (q (w 0x5062f682eb08d2 0x1d643ba814f14f5 0x4e42528921133a 0x1c45d2880d0fe6) (w 0x3443ff81130236 0x1a1c0a080710f9e 0x200403881130672 0x4d4274411380f6)) (q (w 0x16d42088441090a 0x2aa43cb825f0926 0x16f43378ab1134e 0x198c23488e1101a) (w 0x2ac16782eb1006 0x1fcc2f6807b1002 0x3443ff8071065e 0x124c25281368237))) (q (q (w 0x2d6c3ac413580e2 0xc6c18e857900da 0x12141ac841106ae 0x17b409a81990eea) (w 0x1fec03d811b065e 0x1ffc0388113156e 0x1104208413581a2 0x128457184e70b1e)) (q (w 0x34c42887c90722 0x4d43cb8ab1101a 0x20143fa88030a1a 0x1fcc2f682fb080a) (w 0x1ec40080ab0686 0x3443ff80710226 0x7dc63d8758826b 0x16f42f885f3073e))))) (q (q (q (q (w 0x163c2da825f178e 0x6643ba84850822 0x124c2d3879709ba 0x2ac09a8673083a) (w 0xccc19780830fe6 0x1ffc0388ab70ff6 0x4d6089811b01a2 0x38c09c8b8516cd)) (q (w 0x2ac407080d90f2e 0x198420e880d0926 0x44c08d81350cbe 0x1ffc04187f300e2) (w 0x26c43ba411381a2 0xbc01987fb0332 0x13a43028441057a 0x36407180690272))) (q (q (w 0x24843ac867701c2 0x1ec400807108d2 0x1b2440684a50106 0x3443ff87f30226) (w 0x1c4c1244083870a 0x1f9c0ed86830362 0x105c3e483910942 0x203442881c30a72)) (q (w 0x20143fa81211562 0x1fcc2f682fb080a 0x200c331850d00e2 0x200405580d10ffe) (w 0x16d45d9411380f6 0x251412f8493096e 0x2034364866f178e 0x2a6441985bd10a2)))) (q (q (q (w 0x143408987970272 0x20143fa88030cc6 0x200405582fb080a 0x1ffc3f985ed00f6) (w 0x20c21087fb01a2 0x53c4e2411380e2 0x13ac3ba839f0eb2 0x4e43f986c90332)) (q (w 0x10843fd80d10ffe 0x20345f580710106 0x46e1978c368107 0x73c2b6806d1269) (w 0x1fcc04189210eb2 0x1f3c08980d10ffe 0x19bc57b408380e2 0x108c47484fe8227))) (q (q (w 0x1c43ff8cb50772 0x24c209ac0831012 0x2adc1fc882f0622 0xbb43fd891107b2) (w 0x110421083a100e2 0x4de4ce84e90ff6 0x21604280ef024d 0x7d20a0c41b00e1)) (q (w 0x14ec2de8181046e 0x16b45b781bf11c2 0x11c4498841101f6 0x2ac566882f07be) (w 0x200c2868663059e 0x23c03d880105d6 0xb940a082ed0b4e 0x20243f986d300e2)))))) (q (q (q (q (q (w 0x129409b408f8106 0x23842de8113101a 0x202403d88010156 0x200c33182cf0106) (w 0x50409a813b05d6 0x169c3cb807105ca 0x23e04787750eb2 0x3ee3ea85751761)) (q (w 0x183c09ac575039d 0x23c1de86d30432 0x238404188090b7a 0x198c167807b1002) (w 0x1c417588030156 0x3443ff408f8fe6 0x20c07d8808826f 0x12dc1d885ab0fe6))) (q (q (w 0x2024038880d1976 0x3740fc40fb8106 0xa7c2d083ec81bb 0xe4032835f063e) (w 0x61e09a83228283 0x1dd44a88acd0bed 0x1c409c813f0f2e 0x1fcc09b80831012)) (q (w 0x2f444aa81ce8333 0x6642748441038f 0x4dc04188090fe6 0x1c409b80fb11a2) (w 0x6662eb811281f7 0x66440688d1026d 0x1c4041880901f6 0x2cc042835e83b7)))) (q (q (q (w 0xc7c14f85a107da 0x1d040e7857500d6 0x2c1439a87090dde 0x13ac639899d154e) (w 0x1fec3fb8acb09d2 0x108406c80e10272 0x169c3cb8677083a 0x664406866103b6)) (q (w 0xbec03888050fea 0x1ec53a88010156 0xd9409b808f0d22 0x20c40480fb074a) (w 0x76e20c8070810b 0x36407081870fed 0x20241d2808f03b6 0x3ec03880850106))) (q (q (w 0xa7c5798b10810b 0x5043fb806b063e 0x1fd4384832d0e82 0xc9a0a0c50d100a) (w 0x91c05287010e6e 0x189427383eb0286 0x110c24b892f154e 0x5040e740a58d02)) (q (w 0x66440686fd014a 0x2ac17d8b7f03b6 0xd94197808f14ea 0x1fec1f083cd074a) (w 0x198c09b807107b2 0x1fc401850d0d22 0x3ec04188090c7a 0x1ec40080850c66))))) (q (q (q (q (w 0x1ee0418809026a 0x1fe2eb84d30225 0xc02041c3130d65 0x12841c686af06de) (w 0xc1c01e82e2810b 0x173435784e10602 0x1cb438587270e8a 0xe34273403d810a)) (q (w 0x6ac38640858942 0x283446b82410d2a 0x159c641408f8cf6 0x316440540a58a1e) (w 0x14428140ab80e2 0x31343fc40fb8a0e 0x2e43c583e88227 0x50633786b6826f))) (q (q (w 0x61e1c587bb0ee9 0x5063698b370281 0x20242b881450fe5 0x114c58f87fa828b) (w 0x53c11b8775019e 0x67c05081691646 0x1fdc033802d0046 0x122011c44101b2)) (q (w 0x116440586d31222 0x202a016c44108a6 0x53c5e48281147a 0x8c0c2802d0eea) (w 0x2002011c219039e 0x74016c7cb0a3a 0x1fdc07580bf0006 0x6cc4a9801900b2)))) (q (q (q (w 0x1fec0c5818d1006 0x110420588050002 0x7c01640038ff2 0x1fdc07580bf0176) (w 0x31f4029806502c6 0x1bb4001893f0342 0x11043fc872d0aea 0x13a46398c4d06ce)) (q (w 0x188c1eb840b09d6 0x45de87fb079a 0x41c10a88050fea 0x1842001c9030ffe) (w 0x1f5c0bf851504fe 0x89c1ee80bf0f96 0x11043fc80650fee 0x13ac2748c4d0716))) (q (q (w 0x1e5c48187ff025e 0x85463e81a5028e 0x1ac3e0401d8a9a 0xf7405f8400803f) (w 0x11443fd86590576 0x3643fe87cd0882 0x202c2a6801f0fee 0x743fd401f80f6)) (q (w 0xa4440684a5168e 0x4bc3eb89e90cea 0x54c3ff81470f2e 0xc5c38d401d8a9a) (w 0x1940d2893f04f6 0x54c3ff801d003e 0x202c2a681470f2e 0x2dac3e5401d80f6)))))))) (q (q (q (q (q (q (w 0x29c3fe88e50ff6 0x203431c84a501b2 0xdd407b86cd0496 0x1fdc11b81bf044e) (w 0x1ec405817102d6 0x39200fc1850316 0x16240888637046e 0xf7405f87cb0c06)) (q (w 0x1ff2016c2270576 0xb43fd88e501b2 0x7c0d3806b0fee 0x6343eb871b042a) (w 0x202c00e818b030a 0x51c3cb812f00f6 0x762a681530ffe 0x231400189731011))) (q (q (w 0x1c424f880b0c8e 0x1294604401f8ffa 0x2c643df402d8926 0x3ea024c67b0352) (w 0x29a202cc4c30d9e 0x267c3ba40bb818a 0x1e5a05fc4410902 0x2fc09e80c597e2)) (q (w 0x17da072c4410926 0x1ffc26080f788e6 0xe0a072c43701ca 0x13042fb81118586) (w 0x66607283fb0976 0xfec08d82c301b9 0x1a5c0e4851e8237 0x2c8422289130b3a)))) (q (q (q (w 0x4e412a84e9119e 0x79408d813d0f2e 0x6643ff8a0d11ea 0xa7c40588010cf6) (w 0xfec32286550cb2 0x1fd424980e507fa 0xa4c35683d9100a 0x2c4401e40e58cc2)) (q (w 0x1fe44898bcb0b3a 0x2c8427482bd088a 0x233c1c1825704aa 0x202c400867b141a) (w 0x191432a8659053e 0x20143fa83fd07f6 0x198414983d9080a 0x51201ec139094a))) (q (q (w 0x120c3ba8ad50732 0xaec3fc84411016 0x129406e87968237 0x15c430585bd0e1a) (w 0x32aa09ec7ff042e 0x304c2cb849703ba 0x20244288a270dd6 0x1c842c781cd027a)) (q (w 0x1f543ac811b11ae 0x200c3fc8b25010a 0x1fd40ba82bb058a 0x110414f8293100a) (w 0x1fca042c7ff00a2 0x12943cb811b8296 0x1fca09ec12f09d2 0xbc09e80a10432))))) (q (q (q (q (w 0x2c9416587590052 0x229209ec29f05f6 0x5163fc80e1057a 0x19ec4d6813d1011) (w 0x46c538413d9002 0x13a425287970116 0x120c5358775027e 0xb2c3ac813d1016)) (q (w 0x2140a282fb164a 0x1ffc149844100a2 0xf43e74085853e 0x23a01ec7ff010a) (w 0x26c3e74085827e 0x1ffc01e83fb0882 0x1a7c16280dc807b 0x1b5c40489ad1002))) (q (q (w 0x202c33d814d13de 0xe0a045c3d914aa 0x3761ec869f058a 0x172c48983350d61) (w 0x374400850d0b36 0x198433d88050fea 0xa4c1ec8a551016 0x8544588b6e81bb)) (q (w 0x214436b82730c1a 0x37425588f50b7a 0x1c842c7808b0f2e 0x235c126824f0fe6) (w 0x1dd452a880b0cc2 0xf643b6880306ca 0x14423b84670bee 0xcf2028c03d0882)))) (q (q (q (w 0x20bc15e843f015a 0x5543f9408b87b2 0x1741c587590a02 0x22c3fc83030602) (w 0xb2414f8c01059e 0xff41fd86270c52 0xa4c1ec803d00a2 0x4441fd403d81ca)) (q (w 0x234405f4051807a 0x144056c4730ffe 0x214274403d807a 0x2c6412c40518c8e) (w 0x19ec35988f503ca 0x2612042c7290e2e 0x1b5c40340bf82aa 0x39607080ba81bb))) (q (q (w 0x374088c57d1011 0xa4c40287f50fe6 0x86c40587751002 0xf64197838f01ca) (w 0xf405386610666 0x20143fa811081bb 0x202c3ba88010526 0xe3c07280a70436)) (q (w 0x198419983d9065e 0x8dc11c411b807a 0xd8c08d86d70b5e 0x18bc314802b0066) (w 0x73c0568b39149a 0x3743f9814d0206 0x29c19983d901ca 0xed408840dd807a)))))) (q (q (w 0x46e33088050fea 0x37209ec5cb11c1 0x1dd410d880b0236 0xf641c7880101ca) (w 0x29c199832f0526 0x116402840dd807a 0x293432a880b0237 0x38405d87f70eea)) (q (w 0x29c06e87ff11a2 0xf41ec8805015a 0xfe4220809a815b 0x37c59c87970066) (w 0x1954083803d07b2 0x2014468811b1016 0x1bb 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,6980034645),(1,22016020679239770719688352329013301846982699245585),(2,876630),(3,69824827506719),(4,1823994134176776196),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,702641815212294172),(13,802216581217963559589350285382),(14,497710233105108339760814694417),(15,35560763838009501423930344562820898833),(17,328067928933390495214501058337973117632605),(22,810716109157949471),(26,16979255381),(27,139103321989289),(30,7969961830872480120959),(35,9076843046387410083975),(36,60482449983754013392439846069875605563),(40,4686036002956274024540),(43,1787969188669833225),(44,77077323008161509151244448),(47,16980287575),(48,126459139588201),(56,16980295860),(57,527423211899596697263863111789),(61,16980189364),(63,1148557009375387855),(64,9445881521098324664513),(65,906210496653208166023113195598),(66,172884213976857683682211559404319529213982),(68,69825498578975),(69,41542878107969236606681514435828818054),(70,869299193029845137),(71,38388006981258740885061660),(72,131401304367238),(75,436899746758778897),(77,69825498677279),(81,68010047270111171421732997),(82,1040457422433755271),(84,468429891483254789),(85,7896017164811827912721),(86,7969961830874158104703),(88,118209580376097),(90,9371950391125791875175),(93,959365687213727878),(95,68009752068145200797679752),(98,810734800855613532),(101,810733704834072711),(103,16443228326),(104,16980385972),(105,572019281996062790),(107,4990022473165680523759985718255699),(110,65289927318507355741364253),(113,80273342496881),(114,968391029953896597),(115,633898146602654643768530436168),(120,8449514115399096279176),(122,126457260441705),(123,8302030248548010410164),(124,954873081829687305),(125,9445746397715736461472),(126,9334908288042517389459),(127,76775645059170552631640265),(128,609139043659274608960014450886),(130,119859250970779),(133,9003096601389706879145),(135,810733701343912018),(136,39880491021750686752049109437067575325),(137,7379508330749369770001),(139,131956831944809),(140,35062833733975160203681865),(141,4686036002956274024477),(148,139652338999382),(149,127006345175209),(153,160632054641749060741287430213405925392428),(154,16175145161),(155,2353021985120352418747718345859078),(158,172883050618400211905083845671334137249836),(160,77078356151944722050113729),(164,348489191385925354324619846342153684394153),(168,127555161342085),(173,1139543212245393585),(174,810733703222976597),(175,959366238378991749),(176,1139543212245459137),(178,160531650748420),(187,8707908163811694452869),(189,9076811512392852299977),(191,71637415128336662732808358),(193,70126184053338429637779543),(195,7711549756513815633952),(196,139103724535895),(199,4612194980717128228937),(200,4021867623168180863004),(202,1035925232349929606),(203,77380329352404956983238825),(205,1040422781911285847),(206,1139540463197888669),(214,140202833617056),(215,968354193227153521),(216,1769972931565568044),(217,56631157776391),(218,1153027620231135401),(219,64877494984723),(221,70125667499478266980933830),(222,68725987065885),(223,12483674284),(225,572019281996062765),(227,139104395952321),(231,168),(233,7121298989300491460763),(234,1044958823038181577),(235,4686022498755535036447),(244,572010485164269597),(245,1040437628741451942),(246,77380329289354562200027304),(248,9372026980363983642793),(249,131957436235919),(255,8560329687829369372808),(262,106115355779217),(264,77380587593332631719485585),(270,74355505694857300365991967),(272,495452590638293065),(273,98966718005380),(277,8892235973167319941255),(278,12148048020),(283,12953575596),(285,16980385985),(290,869283245211238428),(296,31435871780660139847598089),(303,140200686117036),(307,9408852905719020175553),(308,131956697727081),(310,12819202207),(311,1148550411634155656),(312,9408947493956987871391),(314,17114325164),(316,9076811516241478590662),(318,9482734445509794406566),(322,1153027619022962847),(326,80273342496835),(328,9408947495606926762177),(329,118211795648617),(330,5172623584951930333818784113606856),(331,108311694327940),(332,109411205955716),(334,124804368744580),(337,139649050722388),(340,563003285573984285),(343,1031442526463664276),(344,262470492295739760873408970758),(345,11953940565911451246596),(347,1080969475833274473),(352,131954818580585),(355,77379554481080116186833097),(356,1103503968993730758),(358,125359158239381),(360,123155973701728),(363,633902377916765230322947842246),(366,13429734148748914237484),(367,968391031363379333),(368,8707894637619850805385),(372,563005484463366173),(378,40134120734737),(379,117661972725864),(380,4706088545150464936051577227116678),(389,9445872508950931742894),(390,21103969179242167418100723351493754924),(394,1085491218207809695),(395,8560329687830778683528),(396,15638257893),(401,8560262142083443769477),(404,454910297112125460),(405,1013429776953188485),(406,15053020595190753755202),(408,8295763050554975894812120949366792),(410,4353900032388126728239),(411,113809252466820),(413,4612194981816908292169),(414,120406322233476),(415,140202833617053),(416,14228553845),(419,468425493705203782),(422,35667149065317488052002886),(423,1112493574115811485),(425,68726725247036),(429,623995533130310267332199784581),(440,38387453479846891496267846),(441,9408884439714182652111),(442,1153054008711561385),(443,4560672554556052876716265463093521489265541149),(448,14966915271),(449,14430019716),(452,12027736547755672788998),(468,1085491219885858996),(477,8449626716386238996613),(481,468418346611163153),(484,8412688192242479177875),(485,572025879535558743),(487,999917878962077875),(497,8523422693281852891271),(503,50583239688212),(505,74357129233564148096352388),(507,4361203391989789400602839052197981),(509,990910679573102740),(513,117660629925973),(515,140200686035079),(517,6308945990),(521,62128917282833),(531,8855342471824217809008),(532,1153054008711561395),(536,117658348593286),(537,1148541612990996640),(555,508960089374457885),(562,572013783632502857),(575,139103254085719),(584,53332622778385),(599,1153045212618367133),(602,2150173131189928875084353894891550),(603,1148540514956050612),(606,35667149065323535231688772),(607,279808000370424893023302664236),(612,141303419248764),(621,4612109407376003186714),(634,563012082002665501),(648,15436906723),(650,127006345150633),(652,157909795706376601273423300838951926317102),(657,9445881522749270032589),(660,1062977070777794724),(663,1071984270166614182),(671,140204713058533),(672,4280153591239049781284),(676,9408924972660920205478),(677,4990044759108075236517432364171344),(679,563007134804648013),(683,8892375584755768672420),(695,2150170653798176453410861072367660),(702,2576175540341064609140986591330333),(705,5192893616968946697627813876285558),(707,37783433390990833404936269),(708,1085493417432424617),(709,563003286044188703),(713,172884213733436579276844224388776767881247),(714,8560158537849054044293),(719,563000536660934676),(732,6612357717889013334045957464637512),(733,1135037413527748780),(741,314470321470415540720478142508),(743,1040455223679312073),(746,563013732344275035),(748,5192928283823850728881679848972468),(749,563000536660934685),(752,1071983720276877513),(753,130300651741276),(755,1080995317645164718),(757,1144045712428351662),(763,119860593524916),(766,9408947495606993559729),(767,8523413693780588830886),(768,77078060986019097074999465),(777,8275502924778873331428477901209631),(778,54432000286740),(779,604181237950323944081884602404),(780,69826371108926),(784,1049449226176897124),(792,4612235521361185570893),(794,9372080965826292457557),(801,53332488618015),(830,77380144857960215047700649),(839,1144052860663316666),(841,15369412777),(845,4612208498112274735177),(846,1824004582758588422),(851,53332152991775),(858,8052408799748281934146212305944648),(859,9408947495606255362220),(860,1153061708514443436),(863,1153061708313116862),(864,623994321104915166432152141844),(872,572025879736918108),(878,3910970977696532979718),(879,106114684551327),(880,1787965337157812228),(881,1026930678283542597),(882,1085478022457639057),(883,1842008532686258180),(884,4280131071041755308100),(887,3350811),(888,138549136490620),(889,1315893708569132548068716448783238135441588290),(891,3350821),(892,3252519),(893,69823768085966836679123124),(895,9335137996365679403184),(897,3910970977696532963332),(898,1819512527466643500),(899,1842030525603495980),(900,14352044320389790793794),(901,14499618272979467206722),(902,69827377872990),(903,131956832239721),(906,35667481111223211886567503),(908,123616465476733269268643844),(909,131956831846505),(910,3252549),(911,3318085),(912,69827377856604),(913,1144040764491153513),(915,3252551),(916,14942340130748496445506),(917,563003285104599072),(918,14610298737421724516418),(919,990910679572979859),(920,92368775725188),(921,1026900988382969956),(922,2271892346101135253292025345753104),(925,8560320698774204096645),(927,1892519),(932,954843394345042004),(935,105562915258500),(936,1134987379439861884),(937,1143994578694602878),(939,38387896309805347112812591),(942,572019281593180191),(943,139652406214782),(946,563012082607030355),(947,88255864944922923530485764),(948,77077913376038260135559344),(949,1139543209829376169),(950,8523409190731657134287),(952,8560104498502420471974),(957,572019281996062758),(965,32039670540121858879045636),(969,604184865318429938479321612437),(970,64877293658143),(974,711649014467035166),(982,1139543209829449904),(986,1004372544080191591),(988,69219305194177219739943068),(990,1080944183911415920),(993,125906632220841),(994,1148550409084018848),(995,70126220951341722898866310),(998,53332488675359),(999,14429880350),(1000,8560081978854747472005),(1001,42540407629093444163093665006644199593),(1003,126459139489897),(1004,40134322061329),(1005,963850593599782998),(1010,1148555359906676908),(1011,572024229798355023),(1012,1085491218207981737),(1013,4686036009552672604239),(1019,98965845491844),(1032,1035908187637710950),(1040,77380144830927622167199917),(1045,1008886589873487968),(1047,981902929958609095),(1049,88308406002982763132865663129140931158206651082227744),(1051,563017031214735420),(1053,1044962122311188646),(1055,1044962122311188649),(1056,869299193499590801),(1057,68725181653069),(1058,15302557813),(1060,1035937877538299975),(1062,106113610014769),(1064,1080990366486749295),(1071,309520072839564499570345607236),(1080,4949482416688578056022603790172324),(1088,69826371084375),(1095,563013732343971899),(1101,1098977826559041684),(1111,1010196855158174857030877593632),(1113,69825498636373),(1115,69825901289551),(1119,131400163369054),(1120,99517413433477),(1121,99517144998021),(1122,563003285842878496),(1123,69827377872958),(1124,5192928283521803777459651633225918),(1125,77077323026176458423279776),(1126,56631157776457),(1130,563003285440184340),(1131,69827377725500),(1134,309519165997544756919495245870),(1136,4353927054535982620742),(1137,1148557009576755393),(1138,563003285574426655),(1142,4612194982366663966756),(1143,128105990357064),(1144,1040457422434017449),(1145,1017919075747807304),(1146,572025880072536158),(1148,53332018757661),(1149,73752777004220180550230217),(1150,860257356205703278),(1151,1035953273654026336),(1152,5172633493307947764658478781366352),(1153,132506252222621),(1154,8560329674633686073476),(1155,77380144799411771564171424),(1156,106115355779241),(1158,1044962118283944007),(1159,1153060609002873052),(1160,16980549716),(1161,262470492037476332793191841836),(1162,134154714259603),(1164,711654509541335070),(1165,16376045716),(1166,8560262140434176327816),(1168,572019281592836113),(1169,1071984270166769799),(1170,1071984270166769833),(1172,1031423832416747653),(1173,4280113056093489889316),(1179,72846562326919316090921136),(1180,262473514794756239832910438404),(1182,16980025492),(1183,8892235973167320187016),(1185,2271904730338006202848682145497134),(1193,262474421489161483201370275844),(1196,572010484358971423),(1198,139100368904339),(1199,139100368904325),(1200,262473817100029646078455365636),(1201,76473634987712128990462130),(1202,140753663172768),(1203,1026930679088848965),(1204,508960090381426720),(1206,9445818464106941382829),(1207,140204578291884),(1208,1153027619291390109),(1210,13355860100),(1211,98966516178965),(1213,4612235521359776161861),(1214,16376045732),(1216,1040457419346706568),(1217,8117409653534122811532),(1220,134155788001453),(1222,563015381611675733),(1226,900805693085909013),(1229,106115624075313),(1230,436900846605959197),(1231,53332622934045),(1233,122602056810528),(1236,8560320698775009263749),(1238,563017031214735452),(1239,1148555359906676895),(1241,126459139653737),(1242,139649251811423),(1244,9224480056518695886995),(1245,15503720615),(1247,572013783363952671),(1248,495453140528324678),(1249,116558702747780),(1252,16577372293),(1255,1148545463831855273),(1256,626466576952128180762808254664),(1257,77077544414117043620905126),(1260,9076811514592278274246),(1261,1148555359034204353),(1262,131956832010345),(1263,4353927054535982620710),(1264,1099003665954807976),(1265,77380144848953015792959657),(1266,1144046262788087982),(1268,131956697628777),(1269,38387748713329811161628710),(1273,1040457422299799716),(1275,8560329707623531487365),(1276,9372081014208897974367),(1280,16845807764),(1281,117661570236615),(1282,463926292795432998),(1283,8818075149170713051206),(1284,140204713033921),(1285,9224227823600260079773),(1286,69827377741886),(1287,572025877991768095),(1288,140200686010534),(1290,12147826821),(1291,12147007509),(1292,140750441808044),(1293,8560329686729857687688),(1294,56630687973449),(1296,562996688168656916),(1297,572007736318550042),(1298,122604070346814),(1299,572025879736934494),(1300,138553766846531),(1302,56631627399206),(1307,1153061708783009985),(1308,7822131125819338842196),(1309,135255970693295),(1315,140754602696880),(1316,860257356205449247),(1318,9003002018649834406021),(1319,72846304040972138493051015),(1320,572019281996005463),(1324,7121303498945285038167),(1325,77380661402830222222934182),(1329,1026930676807311390),(1330,4058752127208774099017),(1334,1135039062794535017),(1335,1080989269122424916),(1337,277332120402588641210264829996),(1338,15302295669),(1340,125357748813929),(1342,134152566751365),(1343,14315051745353585434628),(1344,8449622216635707965641),(1345,4612172464368527310884),(1346,454914145604149277),(1347,508960089911697440),(1348,6678189784575616131140),(1351,9445872501804106162344),(1352,123314603042287727034376258),(1354,64079746868077093224218708),(1356,436899197338517535),(1357,62129588469808),(1358,76473561187206890777813151),(1360,522470889196527684),(1361,572019281391935567),(1366,1080994217999442092),(1372,119860593524928),(1376,1098977826827509929),(1378,9076843046387410583687),(1379,9408924951216752165023),(1381,572022030170808351),(1383,14429978654),(1385,563012082607079492),(1387,563003285440167968),(1388,572025879736918076),(1389,307042983687519092713074475045),(1390,9298240000218438697120),(1391,37783101295547713162223652),(1394,69826908086366),(1395,563013731270221853),(1396,9408965508355497582782),(1400,5839167558),(1402,1040453574143418569),(1404,77380661420846272550281435),(1406,140203907358896),(1407,138552894587004),(1414,11953868506667541897220),(1416,4280131071041889673284),(1417,16980025508),(1419,141295700902000),(1420,572022030170824763),(1421,134702322122836),(1422,60480052568102),(1423,9003002018100078477460),(1424,4686022498754461556768),(1429,572025878662856735),(1430,76170185763930494244798588),(1431,1423172120959352860),(1432,633902377990588238712735776942),(1434,572022031244574779),(1436,98966516703364),(1440,77078097884006443927199901),(1441,2271899778577775274351287710793772),(1443,563003286044188704),(1444,5192925804921273132636621099106478),(1445,140203907596481),(1447,140750441808047),(1448,140750441808031),(1449,1148557009375445173),(1451,14295670941),(1452,563017030409265229),(1454,604183655912936430039030988932),(1455,68726255427661),(1457,9372080983420290474079),(1458,572010485164277791),(1460,119688342092277903713206338),(1463,132504104681649),(1464,127006345150599),(1465,8154415732221310812292),(1466,959366236432547868),(1467,1080983771162443888),(1469,70125667467949770584162437),(1473,633902378359595187678180262094),(1475,8818075149170713075750),(1476,117110136520861),(1477,68725181661213),(1478,4612154448320548937801),(1479,218256011206660),(1481,2990405),(1484,1153061707239014572),(1486,313080715180081920597080500675855549800514),(1488,436893149621911583),(1489,1107991623152033961),(1492,8560104498502151766149),(1493,55531511914501),(1495,119688268305299409180672066),(1497,9445872506193897570336),(1498,815207064065974345),(1499,1148550411634352305),(1500,3837377677628094857224),(1503,131956697530473),(1505,77078356160953571847184574),(1508,139104395731104),(1509,508960090515644448),(1510,77380144799411771899830473),(1511,9076834016644946051240),(1514,121506840191070),(1515,572019282331623472),(1517,4685981954811332124701),(1519,572025878663045180),(1520,436896997979717663),(1521,572025878461734974),(1522,8117540287063193264261),(1523,1182081069604079713180101155827970467391127618),(1526,77380144848956865694474416),(1527,9076834016645147377832),(1529,53332622876701),(1530,1148557007496159389),(1531,4081207893252417013112401724319334124317425734),(1533,633901773675279406685503455388),(1534,56630687899667),(1535,869299194170695825),(1536,9076798002144061571207),(1537,125906229469332),(1538,9445881521099398504670),(1544,68010268698602297154412704),(1545,572025879736934462),(1558,72846340934460285912645768),(1561,13503584177088541343783),(1565,8523301078498788278405),(1567,127006345150630),(1568,161631296610313),(1571,127008962560169),(1576,35063018201414797586178116),(1578,117110136447109),(1580,563003284634443793),(1581,1144031963700273247),(1582,64877830586455),(1587,1148544911525953705),(1590,69826371051551),(1592,2576128491667288936085707345477676),(1593,53332622811168),(1598,1044931881915957381),(1600,38387896309805347112812623),(1602,119687567288493311217205314),(1605,66498890031625530464845957),(1609,4280113054993776877613),(1610,130857387729065),(1612,1153061709118423233),(1614,563013732344225877),(1617,572025879938302012),(1625,6678284360168126455881),(1627,16175145189),(1628,572013784035156041),(1632,132506252222624),(1638,1148544911525978281)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720568 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf406e80e50ee9 0x4600880ca81bb 0x32e25d84c10bed 0x1fe405f87d90eb1) (w 0x5ec015802506f2 0x19dc06c83f3083a 0xf6409881cf0fe6 0x1f3c0838011015e)) (q (w 0x1ffc065803d0bee 0x2ce2008c0ad01ba 0x34c40440bf9916 0x1b5c3f940d39006) (w 0x2fc16780d301cb 0x2b4065803d09fe 0x41c3dc880108ce 0x3743ff80110b9e))) (q (q (w 0x2fc1dc8110817f 0x20143fa807b1016 0x1ee440086610526 0x3743ff81070022) (w 0xefc17a8758817f 0x34c07284fe81a7 0x2744405857d1012 0x1ee440080bf0ff2)) (q (w 0x1fd4083801108ce 0x198414983d9100a 0x1ffc065803d015e 0x3002008c0ad01ba) (w 0x443ba80bb0cee 0x2b406e87ff0196 0x2022008c3d9007a 0x26c1c583990046)))) (q (q (q (w 0x38425287f30112 0x107c3ff84210ff2 0x1d62011c7970022 0x1e5c25280230922) (w 0x107c3ff84210ff2 0x328a008c0df0022 0x260c10640238c8e 0x203420f8058807b)) (q (w 0x2c43ff40598022 0x238a02cc12f00b2 0x203422c880b0caa 0x2b63ba84410022) (w 0xe2c16783c30ff1 0x1a2c5c140b18eb2 0x1bec1dc85f7017f 0xde40aa80b1075e))) (q (q (w 0x1b3c13c80fb09fe 0x2034337841f0986 0x22a058c2930022 0xff41fd8629056a) (w 0x1084070841d0176 0x44406866f07b2 0x164413289008117 0x34e36688090732)) (q (w 0x37632c82c5163d 0x1fdc06e80d31001 0xa4c3378c9901b2 0x444068bf51016) (w 0x22c3fc80b10ffe 0x41408e408b8176 0x1fdc01780bb01be 0x44406868b0d1a))))) (q (q (q (q (w 0x2ec0458629163e 0x47a017c0e101b2 0x27405080430176 0x1d640a7807d0432) (w 0x202427584910716 0x1ffc24984b71796 0x4440680590162 0xad405d83fa8087)) (q (w 0x10c3fc80e10842 0x1ffc056802f096e 0x1104008880d0162 0x10e23380f6805f) (w 0x1ba4194408b8162 0x2f5a050c2a50b22 0x17ec29440ad9336 0x15c40128033034e))) (q (q (w 0xd32069c16d1806 0x199409440dd86ce 0xb745c982b281cb 0x3de01081cb0a2e) (w 0x1752082c5311739 0xbbc56241118c9a 0x29c48d411d8cea 0x1d44094c65b023f)) (q (w 0x1594287811d0e76 0x1cec3c98928828b 0x66632d817582f2 0x6a60c9804f1075) (w 0xf2c41541ab8a1e 0x76e48287308397 0x143c0ba81290356 0x280a0bac65b043e)))) (q (q (q (w 0x26a414b41ab8ba6 0x311c39841dd8a56 0x151c0c981dd02f2 0x143c32d81290356) (w 0x7720d5c67502ea 0x150c0c9829902f2 0x4a432d850f0a8a 0x1ef20c9c67502ea)) (q (w 0x7740bc81df81c6 0x4a428781a90cb6 0x10940e541a982ea 0x16942fc81450636) (w 0xa8c14c87db0a4a 0x47439d82bb13e6 0x16f40d481ab0ba2 0x143c0ba83e50326))) (q (q (w 0x1cc20a2c1290cb6 0x4a40ee816f02f2 0x2b120bac65b0a1e 0x73a0c9c67505e6) (w 0x5e443841a9988e 0x4a432d821f0532 0xbac287819302ea 0x258a094c1450352)) (q (w 0x262411b414587be 0xc6409441758cb6 0x5e622f85da8253 0x64e05e80c303bd) (w 0x576405815d0ff5 0x6a64f281b90d1d 0x6ae1e8844909b5 0x202a0c8c2410321)))))) (q (q (q (q (q (w 0x6e6400880915a6 0x103c16782fd0a95 0x147c28d86230a16 0x28b461988e08397) (w 0x130c59841dd8cc6 0x2e8c1328c670d9e 0xcc434a41ef8cee 0x95419680eb11ba)) (q (w 0x12cc255812504ae 0x19ec5138c130b0e 0x4de09b83ee824b 0x6742d880cb0a09) (w 0x1d9c40588010daa 0x1a7437086f5175e 0x20144bb80b30172 0x6ba065c4410fea))) (q (q (w 0x1e2c00c80d901c2 0xbdc0aa80cb07da 0x192c09b87ff07ca 0x158429a87f3100a) (w 0xe541c582d305b2 0xe743ac839905fa 0x203431189ea8197 0x117c3ba833f07da)) (q (w 0x15840e780371016 0x1fcc3ff86630c96 0x32e1cc82fd0196 0x2ebc05980b90dc1) (w 0xe5417e81370196 0xb6432587f5100a 0x116c3c540cb85a6 0x16c07483ed07de)))) (q (q (q (w 0x49425a405b860e 0xcfc40685bf144e 0x28841f587750892 0x3a63ff87f5100a) (w 0x304c46b8599165d 0xac4388880d193a 0x2cc1f3869d067e 0x1e2c0748977016e)) (q (w 0x16c17f82a1054e 0x201416c82d30196 0x1584000864b0fea 0x1ffc0e780371016) (w 0x187450386c2806f 0x31c4205405b8cf2 0x2f8c0f288f48167 0x3a62b389f68197))) (q (q (w 0x2ea092c65d1229 0x109447d40bb818e 0x2063458080833b 0x3f20d7c423058d) (w 0x18a44f040fd84ba 0x7de3278c9c83eb 0x2ee20fcc66b0e29 0x194408c41fb8abe)) (q (w 0x86e33882908233 0x64211ac4d305ad 0x160453941918afe 0x37633580dc8473) (w 0x40201ec14f0079 0x186c06b41018cea 0x91e2ad857c81af 0x1e9a042cae50109))))) (q (q (q (q (w 0x227a124c7a90aa2 0x73a12ec8a90aa2 0x59c2ab42738d26 0x9743f4818d046e) (w 0x1dc213dc54d14da 0x4ac12d82371212 0x2924124427f831a 0x9fc38783150fd2)) (q (w 0x73c2a6803504f6 0x2412124c2730002 0x35406d8a1b00d6 0x94c4098a0f0f32) (w 0x18440d812b0abe 0xd41398249104a 0x92600081cf0a9a 0x34c31b85890fc9))) (q (q (w 0x18449481990066 0x36c095874f022e 0x1534265827701aa 0x10c460140d3843e) (w 0x4ac11f80610316 0xada0ccc671043e 0x16a407342738416 0x207403086cb0ab2)) (q (w 0x9cc0d089bb022e 0x34c0cc827502ce 0x34e0e7854d104e 0x9fc13281750e45) (w 0x92406980e78a9a 0x73c000840507ca 0x1a4c3f4870e822f 0x924069811704fe)))) (q (q (q (w 0x42a683e5080a 0xcfc0ae40d3839e 0x34c01a83e5101a 0x15340698182822f) (w 0x1e5a0bac1170002 0x12bc0ae419998da 0x73c069803507ca 0xa64113851482bb)) (q (w 0x6940a881f1008a 0x20fc0ae827d0dae 0x5d4287818d0cea 0x1ab40e780010a9a) (w 0x5fc3084117822e 0x27a41dc86d7042a 0x6340e7854d14f2 0x40e78175022e))) (q (q (w 0x34e06987f301a6 0x2be208bc2370a29 0x2fb20a8c6cb0d16 0x15120aec5a90416) (w 0x19b431b896f03ce 0x5fe00781de82eb 0x1c820e2c1c50045 0x191c46e837708c6)) (q (w 0x1c2439c832d0cf6 0x21945ef885683cf 0x9ce11b823e8493 0x9ee40a80d3102d) (w 0x172c304856b10b5 0x85412986b10b7a 0x1b5c2c781cf0fd2 0x93c12388610e42))))))) (q (q (q (q (q (q (w 0x217433d88d7049a 0xaac51083d11052 0x19845da899507de 0xdac11c4291820e) (w 0x139c2e581e50bde 0x21b214dca0d0e1a 0xa9e43e803500be 0xac61b6836f0e19)) (q (w 0x1c32159c34b0c61 0x2f8215ac36b06d2 0x14f215bc39f0276 0x2a020f0c1e103ca) (w 0x68215fc3db08ce 0xb0e0b787c31212 0x9762a6827f04b9 0x19463e811f0ea1))) (q (q (w 0x23344318575127e 0x22a433b8885093a 0x85410f812b04e6 0x224c2f68b17019e) (w 0x33c10f8ac10dae 0x29c3a842c59016 0x67c119804500ce 0x22e41628282858f)) (q (w 0x5b437889f914a2 0x22a410980cf058e 0x221450888bd0a2a 0x2094405823f0cee) (w 0xb2e03587d0858f 0x2094405869304b9 0xc5a12ec001039e 0x5c40d342d383e2)))) (q (q (q (w 0x19242a88b1082e3 0x7fe0c681fe85af 0x12541968a910e55 0x8a16ec8af0936) (w 0x23a171c59d1926 0x288c27488d70212 0x32a084c49d088a 0x2ec15742e7893a)) (q (w 0x312176c7f901c2 0x2bf2062c49309ae 0x1d6410cc8090432 0x4440689690736) (w 0xbc6017805909da 0x1ca43a581dd1685 0x2ce4018852c85e7 0xbb415782bb0a16))) (q (q (w 0x17bc40085b90cb2 0x1cb439382f3135a 0x1a540e6858f0692 0x10143fa88050d32) (w 0x1fe432382930022 0x99402d40318cc6 0x37c3cb84990062 0x107440182cf0cc6)) (q (w 0xbc43fc842115ea 0x31427484ed06d2 0x19bc14983d9005e 0xc602c8011101a) (w 0xe6440480c50281 0x44406802f09da 0x1fe41f2891100b2 0xbe018880b00f6))))) (q (q (q (q (w 0x242018c39f012d 0xd3c09682710096 0x2034079826b028e 0x127c24e87750f2e) (w 0x104c27584590926 0x1ff43ac839f0286 0x73a025c0711016 0x12e02580598426)) (q (w 0x12c048c909039d 0x19ac3118bf68097 0x15c1c98304812f 0x25c3a287470e16) (w 0x127424d8495143a 0xb542ac87f5100a 0x15e16a840b17fa 0x16f442882ef1245))) (q (q (w 0x3163848a7e812f 0x2c32079c6690fd5 0x1c14489871f03ee 0x6742fb4141868a) (w 0x18e426184c705ee 0x20451b86bb0d7e 0x9ae13286710d9e 0x31433f84511359)) (q (w 0x9c62c881111226 0x13aa149c06b16f5 0xd6c3fb42af871a 0xbbe0b48c3a85db) (w 0x21404185ef0045 0x127433d86610796 0x1ca43a58455088a 0x1fd440284eb1642)))) (q (q (q (w 0x127433d86610a62 0x6244058455088a 0xe6401f83888047 0x1d2c0778083024e) (w 0x1cb439486ef0e4e 0x1a9c5908089065a 0x8c12a849d036e 0x1fd433d86610a62)) (q (w 0x116422a8445100a 0x198435981891016 0x624405849d0cf6 0x624405880500a2) (w 0x64434c4023893a 0xfe33d86470e42 0x17b402586d9050d 0x62413184df080a))) (q (q (w 0x250c158840a8097 0xfc22284550096 0x1e5c1e582e717c6 0x8c097813f0272) (w 0x1fd4402849d0fe6 0x62440586610a62 0xc543f94023901a 0x14bc2de8c6d0f2e)) (q (w 0x1e5a025c18d0ad6 0x12c3f98315043a 0x6244058675031a 0x12e3ff81cf1012) (w 0x159c16980470f8d 0xa02023c6750a1e 0x54c257827d14b2 0x11c40082470eea)))))) (q (q (q (q (q (w 0x198433a87f5100a 0x6342f6880d080a 0x202c17d87ff0fe6 0x2034011804b0312) (w 0x26e43fb4047839e 0x311c15f811d0352 0x19642878c9501d2 0x662041c56d0cea)) (q (w 0x1f542b680db012e 0x12c2f680470ff2 0x3172044c80d0046 0xa7c3cb81b90962) (w 0x2ec3fb83fb01aa 0x1dd423b8be50112 0x1f540418801048e 0x17b402387f9084a))) (q (q (w 0x1ffc06987fb0096 0x20140c4880b0046 0x8e40686610fea 0x12d412b82550281) (w 0x1c3435885f108a2 0xab417186d103ee 0x16440dc85871902 0x27a4285867b0b7a)) (q (w 0x17fc40589251002 0x1ec17588f10ada 0x19843fa880505f6 0x1ff400883410ff6) (w 0x2e3a023c809031a 0x2e46408baf0392 0x1644368883711da 0x1fd4402867b0142)))) (q (q (q (w 0x202a025c2a50cc2 0x1d743ff804b01a2 0x33c06c82ec8097 0x7c405287f30476) (w 0x12c400850f0ace 0x6341a0875d0ffe 0x11c16087f91012 0x8c3fe80110ff6)) (q (w 0x8c3fe87cf101a 0x31f407087f6808f 0x15ac0c6821501b2 0x8c3fe80470fe6) (w 0xa40bb4023839e 0x8240e882e100de 0x273c0b581a11302 0x6346238567009e))) (q (q (w 0x12e10387f2808f 0x110402184130ffd 0x1fec08084010bba 0xc1c18286e3059e) (w 0x20241ce8a790046 0x99406780470ff2 0x319c320863f031a 0x6842b587f30046)) (q (w 0xa401287590096 0xa60c6805300ce 0x12e0c6804b033d 0x1fdc1138a110fe5) (w 0x12c022802900a7 0x14a014c023031a 0x1644405404b808a 0x1ff403886650396))))) (q (q (q (q (w 0x319c11387f701c2 0x12c13788090fe6 0x19d4014816302d2 0x1fe453a8801031a) (w 0xa6011804714f2 0x274c2ef83810d85 0x18ec31f8225037e 0x19d401482750a2a)) (q (w 0x14a014c18d0046 0x15b41f189cf05de 0x63401180470052 0x1b3c0404023839e) (w 0x11e04387f68053 0x1ff2025c8510795 0x14e167884904f2 0x115427383490d29))) (q (q (w 0x6141b2809280df 0x1b9439a809f0316 0x17b41c5809500da 0x162411b82808107) (w 0x1d6400187d70576 0x1fd440282150106 0x23343fc81210fe6 0x202c32380231006)) (q (w 0x2b72001c40500e2 0x202415b87590426 0x73c26f87f30006 0x23943fd88c518e6) (w 0x1dd424f813909d6 0x1c440587cd08b2 0x7400f4003880a 0x1dd4001814f0eb2)))) (q (q (q (w 0x1f3446684590ff2 0x8c40181cf0272 0x1c4405849f0fe6 0x1f144064003880a) (w 0xb403d8112803b 0x743ea401f9016 0x13a440484a5003b 0x4ec00f84510062)) (q (w 0xc3fe802f0ff6 0x1f1456e40838fe6 0x20c3ac84df0426 0x1fcc252880d0d22) (w 0x162c3fd4083839e 0x1fcc00187fd005e 0x2f2440440838106 0x1ec3fc81391796))) (q (q (w 0x1fcc041880b005a 0x4bc01684e88107 0x17bc419402d8106 0x210c34a87350aaa) (w 0x43c276861f0c46 0x200c33187f5100a 0xb409783410046 0x1d640a7877508a6)) (q (w 0x1ff401787fb0106 0x126425187f30006 0x13b41cc8218805b 0x4bc252880d005a) (w 0x1d640a7877508a6 0x1ff401787fb0106 0x114c27487f30006 0x1fec3ac814f0eea)))))))) (q (q (q (q (q (q (q (w 0x1fcc00187fd005e 0x3262016c083025e 0x15d4043c6cd0bb2 0x20243ea87f9101a) (w 0xe2c1cd8493094a 0x114427684e90062 0x20c097802d003e 0xc3fe802f0ff6)) (q (w 0x7e3e780038fe6 0x1ff424e80871019 0xe2c2748493003e 0x104c404812f09da) (w 0x1dd403d880b08b2 0x1e5c0a58759028e 0x202409a87f30006 0x1ec40584590826))) (q (q (w 0x51c3ba814b0eb2 0xb63f980030f2e 0x13b401784530ff5 0xb43fc839b0156) (w 0x52c0a387590eea 0xc3cb87f3025e 0x28140f18c40805b 0x1be438e801b0442)) (q (w 0x20142708c85060a 0x21241a380010fea 0x8c401855905f6 0x6c5e580568037) (w 0x7c01188030ffa 0x8c02b88028037 0x15e06f87fc805f 0x6c2768399005e)))) (q (q (q (w 0x200a00dc0030f2e 0x1ff4041c023119a 0xacc5f34087803e 0x2034338805b135a) (w 0x139424e802f0602 0x202c32380870926 0x1ff403880011092 0x198c3fa8805003e)) (q (w 0x1fcc001879704c6 0x8c401855905f6 0x2124205402f8036 0xbc271808280b7) (w 0xc3cb80570036 0x35400c82228037 0x187c3f3801c805f 0x1b9c4a9832d0812))) (q (q (w 0x20140d981b7005e 0x8c40186630fea 0x111422a802d0fe6 0x1ec40580030f2e) (w 0x2d02017c01b0ff2 0x124c24e880d0ce2 0x1fcc22c8775005e 0x1ec40580030f2e)) (q (w 0x2b1a017c01b0ff2 0x203433886b7041e 0x1e5c3f98493093a 0x212038c02d0006) (w 0x19ec03786990212 0x198c3fa8805056a 0x191c00180231006 0x6c3fc807b1016))))) (q (q (q (q (w 0xbc038801d09ce 0x202402b802d0fe6 0x150200ec0030f2e 0x5a40b2880100e6) (w 0x25bc0e081cf0776 0x18dc03d880b0c8e 0x2e8c0e7402f8032 0x36c31d87f7005e)) (q (w 0x1fcc40189af01aa 0x19c42f6802303e6 0x1d6406a8046805f 0x13ac373839f0032) (w 0xbc24981b3036e 0x12c16e880d0dee 0x201400f87fd05ee 0xc3cb86630fea))) (q (q (w 0x6c3fc807b1016 0x200c00e85550bda 0xf404e401f8046 0x13643ac85f700fa) (w 0xe2c1cf877509a2 0x13ac2208459101a 0x200c24984e9144e 0xc3cb87f30046)) (q (w 0x1fe403d880b005a 0x61a017c01d0036 0xf604c809f00f2 0x8341098225179d) (w 0x1fdc034803d0406 0x203433880d501b6 0x98c06f87fd0096 0xc3cb802d0fe6)))) (q (q (q (w 0x1ec405801d0bda 0xf6011801b0ff2 0x11643ba81d3039d 0x4b401e87590826) (w 0x1e5c131801f005e 0x202c01687f30006 0x7400d87f900f6 0x1fcc131808c8037)) (q (w 0x6c0a187590faa 0x5c2001c0030f2e 0x57450c401b80d6 0x1b5c10a854d01ea) (w 0x8c3ea87d70fe6 0x19c44df880c803b 0x1ff43fc80231006 0x32dc0c1401f8cee))) (q (q (w 0x1fcc0118671101a 0xc3ff86770ffa 0x60c09a857a805b 0x1fcc0118671101a) (w 0xc3ff86770ffa 0x7c3cb402d805a 0x60c01683150aea 0x19dc33887fd101a)) (q (w 0xc3ff87f30046 0xb8c12a80b2803f 0x29940f18b8d141e 0xb63238a050a1a) (w 0xb4406826514b5 0x299450285bd0302 0x1fe442488010a1a 0x1fd440285750ae2)))))) (q (q (q (q (q (w 0x8ec40580231006 0x1e5c00f801d0dae 0x1fcc00187ff062a 0x60c523880c803b) (w 0x1b5c0118215003a 0x1f5400187ff0fe6 0x1a542c78582803b 0x854257877508be)) (q (w 0x8c4018663039e 0x202c33d86d70c8e 0x1fcc00187ff0476 0x743fe80110ff6) (w 0x15c45428800803f 0x1dd422f81cf003e 0x1ffc11d880b1206 0x443fd87f30006))) (q (q (w 0x7a016c01d0ffa 0x73c01687f90aea 0x16bc09a8610803f 0x99435f85d70bee) (w 0x1a345b784c30d72 0xea400e87fd13b6 0x1b5c00f880d0102 0xb600187ff0fe6)) (q (w 0x42c3ba82e91001 0x8ec40587d5095e 0x1fea017c7f30dae 0xb43fc802f0116) (w 0x18dc35f86b90bae 0x9944ed84c30c52 0x743fe801f101a 0x1fcc00187ff0dae)))) (q (q (q (w 0x14f40c08a10803b 0x326402985bd0c76 0x1c6c33882650d7e 0x8c4018663003a) (w 0x7e3f980030ffe 0x21443fe88491381 0x200c00e871b0022 0x16c3fe40118046)) (q (w 0x7a016c4930986 0x44406802d0d9e 0x8c3f980030ffe 0xe7401b83048023) (w 0x1ffc0aa875900ba 0x1c6c40487f30006 0x1fe400887fb003a 0x4ca00fc0231006))) (q (q (w 0x185427a8ae707a2 0x1dd44bb845f1442 0x191c34d86630fea 0xfc2598592805b) (w 0x2b42cc80df0f2e 0x289c609825303c2 0xb408381ad101a 0x202c33187f5100a)) (q (w 0x1fcc00187ff0476 0x7438d82f71012 0x200c3fc80110ff6 0xc01b801f0046) (w 0x1fe400887fb0fe6 0x8c00e88091006 0x10c1d788ca8023 0x1b3c07d84c70bee))))) (q (q (q (q (w 0x10c608401f884a 0x17ca016c4250bee 0x95c46e8913038a 0x1e5c25584b304aa) (w 0x2144609858701be 0x200c3fa88050cf6 0x1fcc11d880b0c8e 0x8c00e871b1012)) (q (w 0x7ba017c0030ffe 0x276c133863b05ca 0x20340178a26806f 0xf9417b81cf006e) (w 0x1ffc11d880b1006 0x1c6c40487f30006 0xbe0088023003a 0xf64058817b0085))) (q (q (w 0xc3ff87f30cee 0xf601787fb0022 0x214444085870189 0x1804010880d0cf6) (w 0xa7c1fc854103f2 0x191c3fa880515a6 0x1ff421282fb0e36 0x8c401850d007a)) (q (w 0x1fcc11d880b0b22 0x4454088010faa 0xc3ff802f0ff6 0xb201fc01d1012) (w 0x91c24984b1048a 0x60c2b9880114a2 0x2e8c2f3826b101a 0x200c33187f5100a)))) (q (q (q (w 0x20243f9823b1016 0x44011801d0e36 0xf6c320803d0ffa 0xc3ff8043007e) (w 0x1f54319802f0ff6 0xc3ff8043007e 0x1402016c02f0ff6 0x8c401801f016a)) (q (w 0x20243f9823b1016 0xbc3fd8425003a 0x4401683a30672 0x2032021c0030ffe) (w 0x124c25884ff0d9e 0x10c0a68797081a 0x1fec212803f079a 0x4401683a3005e))) (q (q (w 0x200c331803d0ffa 0x1fcc00187ff0046 0x326434681b4807f 0x12c4513404384ca) (w 0x13ec3cb8043101a 0x1ff4404814d09e2 0x8c401801d007a 0xc3ff823b1016)) (q (w 0x1882021c03f0fe6 0x7c4068183048e 0xfc23b87750086 0x200c33187f5100a) (w 0xc3ff823b1016 0x8c00e88090fe6 0x1ff401787fb0022 0x73c0168339007a))))))) (q (q (q (q (q (q (w 0x4619c80be8007 0x1e0200ec0b70f19 0x2dba00fc87917e6 0x85432b815b13c2) (w 0xb64878a8e8047 0x25ea017c3b90291 0x494596403d8696 0x1f4a01fc65d1136)) (q (w 0xb0c1448159033a 0x2d5c2ba8215058a 0x1bc41398633058e 0x197410f8ac1046e) (w 0x294445c404398aa 0x22f437889f90086 0x101410f8c551422 0x2332021c05f1152))) (q (q (w 0x315450886f113f2 0x10c4318405043e 0x45a021c05f1152 0x1974023c21f1582) (w 0x6140c5803e8097 0x10e02f804b0086 0xa025c45310e9 0x29343a740539402)) (q (w 0x21d202bc65d0e5e 0xa2a02dc88504ba 0x2eac4b040698046 0x86c0f6407188a2) (w 0xd4439407384ca 0x1dc1a8407980be 0x118401e859b16b2 0x25bc12540098012)))) (q (q (q (w 0x1fb203bc1bf04be 0x16540ac407b8d26 0x1c3a03ec16d1186 0x2062a68bbf04fe) (w 0x220c041c2a91171 0x1e3406080d9127a 0x1e4041408796ae 0x38416f81de8107)) (q (w 0x1e3404380831106 0x154038408396ae 0x153c56b84a30e6a 0x7445c899d01d6) (w 0x5b44618b130f1a 0x38406c87ed03be 0x21cc0008a991106 0x1ec44e80810106))) (q (q (w 0x211c45688610272 0x22e202ac8910006 0x204000407180f2 0x109c0af80f110e6) (w 0xc3f68079843e 0x36c06a888303be 0x218402a87af01be 0x38406c81de80ab)) (q (w 0x2e8c44d880880f7 0xc741e782c90066 0x28c5bb83a30982 0x19dc211806b13b2) (w 0x20e2b681fe8067 0x1e540db80090659 0x95c17187070e0a 0x143450688b704aa))))) (q (q (q (q (w 0x2274387867b0962 0x101c07887af1176 0x77c213803901b6 0x22e43238847115a) (w 0x1e3409288a70cca 0x21cc32e804716ae 0x220a004c23b01a6 0x4f2004c00900f6)) (q (w 0xcc57383d1059e 0xb8c5af845f0d82 0x22ec461878d003a 0x1c3c01b86630a1a) (w 0x220c43988a7113a 0x1e462a808301e2 0xc004800d00d6 0x8ec45c8647039e))) (q (q (w 0x26430884700aa 0x6c14982cb0b75 0x73c10a857517da 0x1ae2006c3b90dae) (w 0x10a40f6401d8986 0x6bc13c848e8067 0xcbc19c82e50982 0x8ec211800c806f)) (q (w 0x1994331887c801b 0x1561078820808f 0x15d4035808305f1 0x73c15c832f0016) (w 0x21da005c00d0772 0x16ea006c88701a6 0x15d44f182cb0036 0x73c36b823b042a)))) (q (q (q (w 0x1dfa005c0090016 0x178a00dc78101a6 0xaec017407988be 0x1974560827f0b76) (w 0x278c2ba823b043e 0xc21286d7042a 0x23f4006402f839e 0x16c10a8a4706ea)) (q (w 0x9fc02386d70476 0x19f42de802f0006 0x1b5c0e782150aea 0xa6418d402f8012) (w 0x20e07080d90706 0xbc1dc81350846 0x2d22005c00b0012 0x8dc1308b6f0b5e))) (q (q (w 0x21b2017c32f04b6 0x2862043c87d01a6 0x73c10a857500aa 0x2e004800b0dae) (w 0x286202ac315039d 0x85410f865d1582 0x2436b81cf0006 0x22e22f82908113)) (q (w 0x2192046c9030011 0x1a4c42c8a470116 0x854001823b10c6 0x1b5c046877d039e) (w 0x2c04488530012 0x98c595879e8017 0x48c0d5408984a6 0x2c64274806f0536)))))) (q (q (q (q (q (w 0x73433d84a5141a 0x1144330864b0e42 0x2365ab80028117 0x226132808910c9) (w 0x218c36985ad1765 0x219409c84a50112 0x8dc13182650f3e 0x1f743b580028113)) (q (w 0x1b4c3b5802c8127 0x2194045879e805b 0xa0436681470492 0x215c414821506ea) (w 0x2152045cb5710a6 0x26c3cf80df1166 0x17f4141409588a2 0x219433886cd00e6))) (q (q (w 0x2d5c429808b012a 0x1ce10f88570112 0x2152044c9a31695 0x1e7c06f81bd093a) (w 0x22443284590136 0x1cc3be813f08b2 0x215c04988630006 0x2da2039c00b0012)) (q (w 0x93c12685cb0d6a 0x154427688d716b2 0x20c443e887b0a1a 0x125c24e867b0cc2) (w 0x1f414040898942 0x38406f80d90f3a 0x934129830c80fb 0x235c03e8b59049e)))) (q (q (q (w 0x1e6c3d487a709da 0x9fc349808901be 0x19ec33082150aea 0x1424b84a5027e) (w 0x244cf89b5093a 0x1ab400180730016 0x22635689b480fb 0x38446180d90f39)) (q (w 0x1e02045cc5b0ede 0x22c06f86df028e 0x129424e8089042a 0x1b7a044c6ad0012) (w 0x1e24028408b828e 0x22c3d5808e8127 0x191c04d82150126 0x1463d58050812b))) (q (q (w 0x8145b7834f17dd 0x23a04bc2630116 0xc09480970f12 0x7d4505408f8c8e) (w 0x98c10f808b16de 0x14404780930133 0x1f4044809b012a 0x1dca028c0030012)) (q (w 0x2404c805108b2 0x35400b407d8006 0x36c045877f02be 0x962044c21f042a) (w 0x1ca438b87430092 0x1e1c50682e70fce 0x25c3c087890ef2 0x198403e85130252))))) (q (q (q (q (w 0x111422a867b0c8e 0x116404480df0242 0x24001805108a2 0x1e045ab88668093) (w 0xc06f8049093a 0x126028845908a2 0x244a03ec6930fbd 0xb8c044c25504ae)) (q (w 0x14342a888b7141a 0x1f7c2ba827f10da 0x21bc323807d10d6 0x1d2203ec4a5105a) (w 0x1f7c46180e101b2 0x1e8403e8b5710ce 0x2dd4118407d96ae 0x22e22c865d043e))) (q (q (w 0x22c3b980650455 0x1114024807d0efe 0x14422a845108b2 0x12600180730012) (w 0x221402d80430fdd 0xfc4ce88748087 0x19dc10f80e11746 0xfe09f87ef0086)) (q (w 0x1e3c3f788c315fd 0x10c06f8b63007e 0xfe35680030092 0x424390806f0535) (w 0x191c46b824f049a 0x1dfa024c4590cf6 0x23fa028c45108b2 0x42a687e304fe)))) (q (q (q (w 0x1f632d865d10d2 0x22e03e821f14f9 0x1f4045811f1055 0x22e10f8273009a) (w 0x23e10a85751751 0x3644158a15039e 0x9cc026808b10f2 0x1f4118408b843e)) (q (w 0x87c06c80a710f2 0x13410e887880fb 0xb443d2882b01c2 0x1e40ec404d843e) (w 0x8b432e802b10d2 0x23040b98a7d0f06 0x22c107807d009a 0x24fc3f1402b843e))) (q (q (w 0x272403e882b008a 0x224c001802b047a 0x1cc0058009007e 0xdd45db81948057) (w 0x39c3f8403f8506 0xa8c32e897c808b 0x1a4c3f8404d90ee 0x4ac3f840798e46)) (q (w 0x1fc2022c04500f2 0x221c3af8a15011e 0x1cc02680450002 0xfc50840458012) (w 0x11413286cd080e 0xc10f80090056 0x20842b4802e8057 0x17aa017c2650762))))))))) (q (q (q (q (q (q (q (q (w 0xc742b48063066e 0x25d41de860d0422 0x2fec09283f502b2 0x5f413285ad005e) (w 0x2d3c5a88115059a 0xb453e81610506 0x2c4c49e80690046 0xac36986570ed6)) (q (w 0x2c0048003043e 0x11fc43c402380e6 0x6c438982588057 0xbe01a8878805b) (w 0x2a52022c36f0471 0x217a026c77f0186 0x21a2031c5910c9a 0x1144544402f805e))) (q (q (w 0x1ce195832280d3 0x1e61d783a31571 0x1f600a801302fd 0x19440508a1711d9) (w 0x1f2045c55d054a 0x19bc008407d875e 0x23e53e80028023 0xa039c5cf00e5)) (q (w 0x126c1574093818e 0xce42668294812b 0x26622f810c812f 0xa04ec1670005) (w 0x8cc001409f845e 0x28e46080028143 0xa052c2310005 0x30c00140ab845a)))) (q (q (q (w 0x2c605e8002815b 0xa059c0c10005 0x195c00140b58192 0x2ee32e80028173) (w 0xa05ec65b0005 0x87c00140bf82da 0x30e0b780028183 0xa063c97d0005)) (q (w 0x285400140c992be 0x34658d8002819f 0xa073c93d0005 0x2d4c00140e99626) (w 0x3c61e4800281df 0xa07acb890005 0x2ed400140fb96ea 0x41e65980028203))) (q (q (w 0xa084cccd0005 0x246c001410b8d26 0x43e4ae8002821b 0xa089cac10005) (w 0x2a7400141158256 0x4761858002822f 0xa08fc3f70005 0x4940014121832e)) (q (w 0x49620380028247 0xa093c27f0005 0x4a4001412b8326 0x15e02b80028253) (w 0xa021c0430005 0x13400140818102 0x1a60348002809b 0x392001c08b0005))))) (q (q (q (q (w 0x1802045c0470212 0x4945088121007e 0x1b3c63382650ce2 0x91c005403f8182) (w 0x49a072c45f0202 0x21ea084c87d0ada 0xfc006810b01ca 0x54c00d81cf0116)) (q (w 0x16c433883110fe 0x1b4443d403f8476 0x16e2072c8830216 0x1c9c084850d0b7e) (w 0x3204001872d10aa 0x42c43d80810b22 0x19ec072844908b6 0x3304045800d1106))) (q (q (w 0x219c418887f0866 0x73c01f823b00b6 0x12cc2558088807f 0xad415883048113) (w 0x36c06a87da8117 0x44c11b837481cb 0xfc05d80c10fc2 0x14e2084c8830dae)) (q (w 0xe8c03e41138c46 0x48651d85e680fb 0x241c03e85cf0021 0x208a008c4c30a0e) (w 0x8438141278012 0x1644541806315ce 0x4ce01a825c825b 0x2ae423980e100ad)))) (q (q (q (w 0xf6420f876d0976 0x11cc2338ab88277 0x1db409d8c0100ae 0x15e33983d9083e) (w 0xd7441288bf0c0d 0x209c249847909de 0x2ae41da856b0986 0x45209dc4c10976)) (q (w 0x80408e411584a6 0x289441284c90dfe 0x209c2b5813b022a 0x130425d8ab90986) (w 0x204c07f85e0823b 0x3fe411856104d2 0xa4c06c80651209 0x15b42118079123a))) (q (q (w 0x130425d8ab905d6 0x206c4b3851880f3 0x192c4078079192a 0x1a042de85c70b8a) (w 0x45435986190c3a 0x47441180ff1596 0x13042498057102a 0x209c33084c50f32)) (q (w 0x23a03cc1cf0986 0x1ec00188250172 0x2054094881b0182 0x23ca02bc82300ae) (w 0xbac211841d0c7a 0x14c420280571026 0x75a02bc0790ce6 0x9c403140ff8cc2)))))) (q (q (q (q (q (w 0x45610a8afc80c7 0xf94228803f10f1 0xce1ba8032823b 0x220c40b81150fc1) (w 0x19603281ce822b 0x122061c0c3039d 0x10436e4049893a 0x187c3da80d68277)) (q (w 0x175c11a40d78b7e 0x130c077413d905e 0xec02081fa81df 0x1a8c55686a48077) (w 0x2e4047807a8083 0x12b41b841418182 0x73a0a1c2b50b92 0x154c08c410b8216))) (q (q (w 0x144025878e8233 0x1460d381ce8097 0x203bc10300ed 0x68c0e741038aaa) (w 0x53e1208b348293 0xb5a0acc5ad0d45 0xf6323859b007a 0x2f0a0adc6850a45)) (q (w 0x97c02f87db0cde 0x1b4c32a868502b2 0x73a0acc75103be 0xfd41f94117822e) (w 0x137433b80e7038e 0xcf419b81df022e 0x1f6c0ac823b0caa 0x45e3a7875100be)))) (q (q (q (w 0x3f203ec3b900f9 0x3ec02640fd8452 0x39606f80e4809b 0x4204bc66f012d) (w 0x19a406540118846 0x3ee47281328197 0xb9a0acc0c104e5 0x1b2c00e415d8cd2)) (q (w 0x47e14b811e803b 0x250a0afc64905c5 0x15fc5a141618b02 0x31614780c482cf) (w 0x7720b5c661048d 0xb6c0a1416d8aa2 0x5be10381ce8287 0x73a0b8c209039d))) (q (q (w 0x5a40e741738416 0x27604e81ce82d3 0x73a0bbc1fd039d 0x15ac0e7417b842a) (w 0x5fe2b681ce82fb 0x73a0c1c217039d 0x19c0e7406d80da 0x2fe05f81ce80cf)) (q (w 0x73a0c2c185039d 0x62c0e7406b80d6 0x6260d081ce830f 0x73a0c5c19f039d) (w 0x1934096418d834a 0x25945b981c6825b 0x77c3a786d301ce 0x14aa08bc1170ea2))))) (q (q (q (q (w 0x632061c0bd0186 0x8c3a7418d82f6 0x994019419181c6 0x30e65b80c28067) (w 0x77c2e882990a85 0x77c0be8753053a 0x13c466041938cda 0xf6420f83f907e6)) (q (w 0x1d3c14b81df0176 0x117c1f741958cee 0x45c0a98017016e 0x6543a482a50e9e) (w 0xa7406187330322 0x5ec14581df052e 0x5e0ef874f0dae 0x13a43a984931695))) (q (q (w 0x1e7409c874f16ca 0x45c08f81df01be 0x1d4a00bc0171056 0x5f40ed411f8326) (w 0x1c643a6419383be 0xb54082816d07aa 0x1543ce410597fa 0x41465c89bf1056)) (q (w 0x2e3418280a901ba 0x45c071828d04a2 0x14343a7855f03be 0x64c40882d50e66) (w 0x37600b87db0322 0x77c14b829d0186 0x38e02188248187 0x9c00bc0d9002d)))) (q (q (q (w 0x9d40b48148804f 0x1cfc508410580d6 0x5a604980aa822f 0x1420c9c73f0335) (w 0x35c31241838306 0x11fc44940d78cce 0x5ce0b98188832b 0x15ba033c0670305)) (q (w 0x1ac447088f5066a 0x19ec333850d0b96 0x56e05c815a8307 0x46449584bd15b5) (w 0x61c0c641198a1a 0x20520cbc065026a 0x38406141998476 0x2aa051c7770146))) (q (q (w 0x28e3bb80a30162 0x4dc01d82d91459 0x206c286854f097a 0x198c327881f12ce) (w 0x5d201dc8130ab2 0x4de2e8876912da 0x54009800f0185 0x31c04e8236801f)) (q (w 0x482009c17b0506 0x276c35f82eb0c76 0x19bc261826504ce 0x48604e80c6802b) (w 0x482050c0bf0141 0x29c06e41758172 0x61c085808f014a 0x2e40ba8275047e))))))) (q (q (q (q (q (q (w 0x29e36d86710182 0x10206ec4031029 0x1a1405c81750216 0x11441cc86428083) (w 0x205440988230f32 0x67606f8041104a 0x224c19d810b1111 0x21a444588571122)) (q (w 0x3740538041033a 0x10b404b40a793ba 0x2a8408c83431572 0x1fc29f89671036) (w 0x203c05385ed0d22 0x156406e86630c96 0x29e4098815103a 0x114401dc10b0075))) (q (q (w 0x205440e80a7104a 0x42c3d340a79032 0x1063638040833b 0xcec0cfc10b1035) (w 0x20744118041104a 0x10640a8813014e 0x9ea0d0c04d0155 0x117c01d40ef81de)) (q (w 0x207400e809d0146 0x205413d80ef104a 0x1da01dc0a70082 0x2ac028812b02de) (w 0x2fc06781850aee 0x1ec508810b01b2 0xca020c0e10182 0x37c02040778d9a)))) (q (q (q (w 0xec21680970083 0x1de337803b00ee 0x130c0148b4b0081 0x10a014c03b00ee) (w 0x277c00185bd1412 0x2844085818110f6 0x21f442a80010182 0x11c4ee80011106)) (q (w 0x4a001c03b0052 0x45400089b3017a 0xa400185ed0d9a 0x281443540038076) (w 0x304508810b0302 0xc429886d10ce 0x2e82001c03b0052 0x3040a240298722))) (q (q (w 0x14fc0ad8511001e 0x19bc05c807f0d8a 0x2b7c5d581648077 0x2740b8805111de) (w 0x124c37b8b990382 0x1d6c0368b470c26 0x209436d84510062 0x203c17d85ed0282)) (q (w 0x37c3cc81390182 0x1ac0c840319032 0x5b4167831f01b2 0x1a4394829f0e96) (w 0x206c1c588430946 0x20940858ad7168e 0xc441181350076 0x37c3cc81391532))))) (q (q (q (q (w 0x203c40e881901c2 0xc17d86ad000a 0xaac62840318002 0xc601880dc8077) (w 0x1d92020c12b0155 0x1043bb8b8b08be 0x42c0c8881b017e 0x17b417d80e101b2)) (q (w 0xc2f68141104a 0x11ac09e800e8083 0x1b2c5e6842308f6 0x19c0c840478986) (w 0x7406c8157013a 0x4402380e101be 0x10441181350d96 0x374018800305f6))) (q (q (w 0x4408580608023 0x4e43d84011902a 0x222c0818878803b 0x10602c88408063) (w 0x2ba2023c0d3007d 0x198c4ce8493170e 0x22a444f878f003a 0x2a1c49c88f8803b)) (q (w 0x1e1409880291532 0x1d9446a4029833a 0xbec025801d0052 0x2bc20280050006) (w 0x4b42e189de803b 0x198c22f8179049e 0x222c44988890f06 0x2ac31480ad003a)))) (q (q (q (w 0x2fc04781810102 0x1411f810b0032 0x30406f814100f6 0xc17d800904ca) (w 0x6633784050022 0xcfc0a080370029 0xc33780190d9e 0x7241a940158022)) (q (w 0x164456f8bab00c6 0x17045048043023a 0x60458e85bd0b86 0x19c413280c1047e) (w 0x21f443d850d0076 0x1c3c000883110fe 0x5402380310216 0xbec00880090c96))) (q (q (w 0x4fc22b40158006 0x8405580c5009a 0x2b4c2a0811102c6 0x170450488750b22) (w 0x4944378b1d0b7a 0x3045088181108a 0x232200cc86b0a1a 0x5bc4b78b99098e)) (q (w 0x6443486cf0506 0x3040858a11030a 0x54436867104ca 0x4400182fb0012) (w 0x1b3433880328007 0x372001c0110006 0x2640988230ac2 0x4dc1b983b5001d)))))) (q (q (q (q (q (w 0x1b2c2618c050c6e 0x504412400f82a2 0x204c0c7881a8023 0xc09488191046) (w 0x41408f40118022 0x1cfc06c80e1187e 0x1ab4008817f0182 0x2fc06340118006)) (q (w 0x3842a2811f0c56 0x17440be873f01b2 0xc33686ad0022 0x2ac03284308023) (w 0x9d413b809d0292 0x5fc060873f187e 0x2600880030012 0x13c31584310149))) (q (q (w 0x30fc2a4854504ee 0x174433680c10e7e 0x24008800302fa 0x4606081168013) (w 0x15c004c0030012 0x56004827b0006 0x540be800f04f5 0xc00880090006)) (q (w 0xc00888148013 0x2d405040038012 0x38406c80c30013 0xc007c0bb0182) (w 0x5605a80c28023 0x209200cc0df0f41 0x7640a881908a2 0x2d3a010c63510ed)))) (q (q (q (w 0xa840b3402982ee 0xfac1f7869507a2 0xce17580728063 0x25c40a3816f0509) (w 0x2f8c065802c806f 0x136a016c4a70f2a 0x30a01dc4a901da 0x30a023c0d501b6)) (q (w 0xba026c06b00ca 0x22a2017c0350332 0x8ec40b4035854e 0x1460cc8874809f) (w 0x16629b813b0a71 0x242027c04f1109 0x98c11f8281044a 0x221a031c6750e7e))) (q (q (w 0x3840134065822a 0x5f40bd818d0312 0x4443e40278e7e 0x4444240679156) (w 0x4440b4069917a 0x8ec44f406b904e 0x13c43c406d9112 0x4411d8894809f)) (q (w 0x1072008c069009e 0x173c03e80790376 0xbac0bf86730846 0x34c02f805080d3) (w 0x1aa015c02b009e 0xc43b40118022 0x21e4084881680d7 0x1de005881280e7))))) (q (q (q (q (w 0x205a03cc17b126d 0x205a034c81d00d2 0x2a8c079403f807e 0xaf4061407d895a) (w 0x4d40268c2d149e 0x113401d404d884a 0x1184390403b87aa 0x582048c59700ff)) (q (w 0x2540ae8445119a 0x12741e5806f09d2 0x79a04ac67b0c8e 0x283c01d80ff04aa) (w 0x68201dc0910cf6 0x2b4061409188b2 0x2860898b8a812f 0x112c1e880ed0869))) (q (q (w 0x221a051c6810956 0x34c44a40a78006 0xc00640ad8006 0x5e41278088801b) (w 0x19ec6098a270b0e 0x30a044c5bf0c96 0x2f605d8123011e 0x2200ac0b30029)) (q (w 0x3c40b40098176 0x32406140c5902a 0x7404d40cf821e 0xf9406f80cf0f32) (w 0x2b3a00ec0e11032 0x743bb8bf3094a 0x39200ec0c51032 0x7440b40c58192)))) (q (q (q (w 0x5bc04e818a803b 0x3560bd87ac8193 0x30c05a80bf0155 0x23c06789c2816b) (w 0x33e06080e101ce 0x346068800f10ea 0x36607080bf002d 0x38406c80910135)) (q (w 0x66068800f0032 0x21a2048c1230169 0x26200cc019001e 0x4aa03ac24f00ea) (w 0x36401180ab0bda 0x1b443d8409981c2 0x2d6085809b0f4e 0xf9404c804b0046))) (q (q (w 0x25e05880968133 0x2c607080d90156 0x42c3d381070f61 0x264058804b0136) (w 0x2e4067404b87ca 0x6406f83e50096 0x91c011404b803a 0x224c04b878305d2)) (q (w 0x38406c80e90156 0x12c4448835111a 0x42c00c8661003a 0x316c0a586de8033) (w 0x5ec62c811b0ec2 0x21fc35688830046 0x21fc43d883102d6 0x111c379404b8216)))))))) (q (q (q (q (q (q (w 0x2f6c0f48391072e 0x1e8c28685bf12b2 0x36c43e870f1106 0x24411b8b7101aa) (w 0x4fc025888502ea 0x20c4330808d0f02 0x42c060887b10fe 0x2d436c80368133)) (q (w 0x12c01187810bda 0x1ab402d811d020e 0x21e404c886710f6 0xde0858019003a) (w 0x1043d189210ec1 0x8dc06a8883018a 0x2ffc3b0404182ea 0x114c62d80fd0826))) (q (q (w 0x1043c0801f019a 0x23c11b80d51106 0xdc05c80e702ea 0x21e4060809910ce) (w 0x6600e86ad0032 0x38a00ec5530231 0x4cc40a840500be 0xd60c98034803f)) (q (w 0x1dda00fc01f0031 0x30424e811b01ea 0x5ca01bc019103e 0x1cfc61f826d013a) (w 0x3ec2a680610f32 0x208c01b881501ba 0x7c00c84050182 0x17c41240378216)))) (q (q (q (w 0x101402f80428083 0x17e00c80370097 0x8a030c64116b9 0x2fc030409985f6) (w 0x2ec0b4809301ea 0x1de404a40618216 0x8c00c849d037a 0x4e448c4095806e)) (q (w 0x2406180db012a 0x10ac07880610182 0x6401b84050132 0x71a02fc10b00be) (w 0x16c0388bc917aa 0x6401b849d080a 0x98c531406180be 0x1cfc00080fb187e))) (q (q (w 0x42c060889710d6 0x41c0c9886c812b 0x8c65c849d012a 0x6402f80610132) (w 0x294401a4037806e 0x188c0034035880a 0x1bc489808502be 0x160456c81111632)) (q (w 0x3204506870d03ca 0x12743348a290ab6 0x1644326867b0d22 0x640cf805f8216) (w 0x6200fc01f006e 0x1e12025c01f0096 0x20e444c808d0092 0xdc00c805f0216))))) (q (q (q (q (w 0x127401a40498096 0x201ac0370032 0x17c085886b0102 0x7c02480350bda) (w 0x6200fc019006e 0x206201ac01f032a 0x66c4454037803e 0x36c3d284b1137e)) (q (w 0x6400480c3030e 0x2f2024c0c1003e 0x3c4024404b96e2 0x101401182fb0856) (w 0xde08580370032 0x5ac3c180930219 0xdc05d888d106a 0x42c00f8889006a))) (q (q (w 0x2bc448688c6806b 0x23fc39f8c3f04a6 0x21a409980010a9a 0x7c0608019006a) (w 0x156c00040198216 0x137c036881a803f 0xde0858019006b 0x117c05b80750061)) (q (w 0x174045800f10d6 0x4bc0aa87850ec6 0x2c66089030ab2 0x19ec44e88391036) (w 0x6443d80370c8e 0x9c40d40318216 0x21ec44e8031112e 0x2402340318216)))) (q (q (q (w 0x1b5c00940378182 0x21ac05d881b0027 0xc444e801901a6 0x4d403c40318216) (w 0x23c00b40498772 0x5e05c80c101c2 0x108c2b480330105 0x3c40a40338772)) (q (w 0x17e05980a480bb 0x17aa030c0970f19 0x4d40ea80490052 0x6436b80330d5a) (w 0x5e00b88248053 0x1dc127818300d1 0xba40bc854f15ce 0x203c051801708be))) (q (q (w 0x643cc877700ba 0xce00280310c92 0x28c542845d0039 0x21d43c788a9054a) (w 0x76018884b0f62 0x1d52024c0f901d5 0x7402482e90fb2 0x4bc0aa80ab015e)) (q (w 0x3c06c80270052 0xcc005823b1982 0x6401886610c92 0x137c03980df0162) (w 0xa4034401d8032 0xc42a8855f00ee 0x137c039801d0032 0x184055401d8032)))))) (q (q (q (w 0x38445c887305d2 0x49c11d800f01b2 0x220c00c80311046 0x10c020401d803a) (w 0x101426f80510056 0x31b43d5402781a6 0x32c02240298b02 0x12c4636840b1596)) (q (w 0x57a015c01d0cd2 0x1e003802b0c46 0x242015c59b00fd 0x57c0c14033832e) (w 0x1c01840418a1a 0xf42e54007803a 0x283412a815f005a 0x19a428685510e1a))) (q (w 0x207c40780310cf6 0x132016c01d0962 0xf605d80c100be 0xb401bc0370f31) (w 0x64019803d103a 0x67 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,6980034645),(1,2089172),(2,876630),(3,4686036006255278735391),(4,14295646341),(5,123708011053128),(6,123709421158526),(7,1761493),(8,69277554835542),(9,134156593668289),(10,14295408774),(11,14429978748),(12,1835135),(13,1013427578130890780),(14,8523743318),(15,62129185677397),(16,9372081013107238641757),(17,12952928328),(19,15100510295),(20,86869942296663),(21,572025878931415069),(22,7084121750184137646111),(23,1139528367696773207),(24,8523743332),(25,8892290020758076235888),(26,125359426076772),(27,14295760926),(29,172884213875445636268305463650152878432285),(31,123709421158486),(32,21104029996760720141445721355174035514),(35,1302660),(37,127007888752818),(39,117656066457686),(41,2056340),(42,132506252222623),(43,1080990919263183040),(44,2393596712079911500165899757142060),(45,138552828133500),(46,14429978708),(49,127006546329759),(50,117656200806486),(51,126452293746774),(53,14228111444),(56,131949717749847),(59,123708480815176),(61,16107888772),(62,572025879736803407),(64,131956697735273),(67,1035951623716372582),(68,21104030014092485191253345115572527133),(70,1745053),(73,14295474325),(75,10537312390),(78,1417381),(79,16376021156),(80,309520677191775827493336170525),(82,16376021140),(83,117661972283478),(84,468429891483254789),(85,1343636),(86,954832396678258773),(93,2007253),(94,14295646342),(96,179),(97,9798992004),(99,1999012),(100,106114483273864),(105,15100207189),(107,334873742567122179208134296077200748462130),(108,1761445),(116,2072740),(123,4132561611055247695909),(128,55531511914569),(131,563005485268770889),(133,229),(144,1999021),(147,16107044936),(150,2535581006945708896404681315942429),(161,572025879065714767),(167,572022031244566587),(172,135252883636390),(175,4686036001857030864941),(181,38388006967747942472499229),(193,172884213733463819398723349341585698930732),(195,1368199),(201,127002116603991),(225,572019281996062765),(245,1040437628741451942),(251,68726725238869),(285,16980385985),(291,314474553264290113420328976413),(296,31435871780660139847598089),(308,131956697727081),(314,17114325164),(317,123709421158592),(337,139649050722388),(406,15053020595190753755202),(413,4612194981816908292169),(562,572013783632502857),(607,279808000370424893023302664236),(648,15436906723),(672,4280153591239049781284),(707,37783433390990833404936269),(719,563000536660934676),(779,604181237950323944081884602404),(883,1842008532686258180),(908,123616465476733269268643844),(927,1892519),(939,38387896309805347112812591),(957,572019281996062758),(1062,106113610014769),(1095,563013732343971899),(1222,563015381611675733),(1244,9224480056518695886995),(1247,572013783363952671),(1300,138553766846531),(1308,7822131125819338842196),(1335,1080989269122424916),(1347,508960089911697440),(1356,436899197338517535),(1357,62129588469808),(1388,572025879736918076),(1395,563013731270221853),(1422,60480052568102),(1534,56630687899667),(1567,127006345150630)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2720568 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x185a016c02d000d 0x3dc2208039002a 0x223c57387190dce 0xc14020832d049a) (w 0x11945fe80a90606 0x143416a82510286 0x157c32680bb07ca 0xae018801d0056)) (q (w 0x1dc2af802d006d 0xb601880190066 0x742af89bf000d 0x4c01640078062) (w 0x7401380bb0032 0x1c3d040138032 0x7400c80d30016 0xbc13d805b00aa))) (q (q (w 0x7420284df0026 0x12c45340138032 0x234131878d0056 0x49c00387af0182) (w 0x1c406988731046 0x22b4423801d0032 0x42c01a40078026 0x763bd80068027)) (q (w 0x1ea015c0571039 0x19dc0ac80c9004a 0x1cfc00e88a8804b 0x8ec05580250302) (w 0x1c2f6801701b2 0x60a009c0190026 0x35c56c81f70486 0x204c211858702be)))) (q (q (q (w 0x19ec2df850d0676 0x9a440f880f0c8e 0x1c40d85910bda 0x6402e86770026) (w 0x1c2f6802b0216 0x22444b40178032 0x20e43d3886b0f0a 0x1e1a015c10b000e)) (q (w 0xac00e883d048e 0x25c01281810e7e 0x36404080050156 0x5c06f800f01c2) (w 0x1c00985ed0cc2 0x5ac3c040058216 0x21fc418803f011a 0x14027887b000e))) (q (q (w 0x16085801909be 0x3e00280270031 0x2a6c358814d1099 0x642c0881f0052) (w 0x3c33d8669000e 0x11c3d34013800a 0x5e3c2807d0076 0x24c3bb81eb0f0d)) (q (w 0x27c0528187013a 0x7606080bb017a 0x9e0c980631471 0x20e444c808d002d) (w 0x14069800709be 0x640608009001e 0x150400e40178216 0x31c009816302d6))))) (q (q (q (q (w 0x5c2c8855b1452 0x191c34880070176 0x162009c10b001e 0x16fc28681c3029e) (w 0x19ec3ab8ad910de 0x19a4007886b0b22 0x1c2f6801314de 0x42c002801901a6)) (q (w 0x5c0138086802f 0x21ac0b5801b02a6 0x4c13d886f105a 0x1c00c80d3001e) (w 0x160858005080a 0x5406180531371 0x9d2003c6710176 0x1c0c3823f0242))) (q (q (w 0x19c406080bb0012 0x30405d809e800f 0x1403582a30013 0x19c25f80a0801f) (w 0x1e4454c824f049a 0x167c4c681810e7e 0x9404b8a870b22 0x4e445e8021015e)) (q (w 0x3643d980e90156 0x7c05380df01c2 0x228442785ed0ab6 0x14413800f07ca) (w 0x41c45e40138216 0x403280d901d2 0x228400980230abe 0x42c002800f104e)))) (q (q (q (w 0x2c742e1812c8003 0x60439f824f00ce 0x17b42ad80250b3e 0x117c06c80ab015e) (w 0x4040054013800a 0x25c3c8845f0026 0x4407080d90156 0x444a80ad001a)) (q (w 0x22d4450800f07ca 0x60858005104e 0x30fc13a809d0011 0x1a004c0c10e7e) (w 0x403580090a22 0xa002c0050216 0x800507ca 0x0))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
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
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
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
  intro h12 h28 h44 h60 h64 h75 h76 h81 h91 h94 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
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
  have u26 := (R u60 (R u28 (R u12 Z1410 12) 28) 60)
  have u32 := (R u60 (R u28 (R u12 Z1413 12) 28) 60)
  have u20 := (R u60 (R u28 (R u12 Z1414 12) 28) 60)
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
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2720568 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4042 u26 26),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1215,Z2168,Z2899⟩,⟨⟨(R Z297 u69 69),Z4128,(R Z297 u69 69),(R Z297 u69 69)⟩,(R (R Z1653 u92 92) u94 94),Z2373,(R u57 Z3117 57)⟩,⟨(R Z665 u69 69),(R (R Z1839 u44 44) u164 164),Z2483,Z3519⟩,⟨Z936,(R u101 Z1995 101),(R u37 (R u21 Z2716 21) 37),Z3951⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4074 u32 32),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u121 Z1268 121),Z2251,(R u57 Z2925 57)⟩,⟨⟨Z405,Z4147,Z405,Z405⟩,Z1723,Z2390,Z3205⟩,⟨Z724,Z1868,Z2583,Z3641⟩,⟨(R Z1037 u92 92),Z2034,Z2777,Z3970⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4091,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1449 21),Z2329,(R u121 Z2944 121)⟩,⟨Z495,Z1755,Z2413,Z3262⟩,⟨Z792,(R u101 (R Z1904 u69 69) 101),Z2639,Z3810⟩,⟨Z1076,Z2058,Z2812,Z3995⟩⟩,⟨⟨⟨Z173,Z4110,Z173,Z173⟩,(R u91 Z1584 91),Z2349,(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u91 (R u75 Z558 75) 91),Z1788,Z2437,Z3321⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1941 101),(R u60 Z2664 60),Z3908⟩,⟨(R u21 Z1140 21),(R u121 Z2106 121),Z2851,(R Z4024 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4046 u26 26),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1220,(R (R Z2191 u44 44) u171 171),Z2907⟩,⟨⟨Z334,Z4133,Z334,Z334⟩,(R Z1657 u92 92),Z2377,(R u121 Z3138 121)⟩,⟨Z674,Z1845,Z2487,Z3555⟩,⟨Z969,(R u101 Z2000 101),(R u101 (R u85 Z2742 85) 101),Z3955⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4079,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u121 Z1280 121),(R (R Z2273 u76 76) u124 124),(R u121 Z2931 121)⟩,⟨⟨(R u65 Z437 65),Z4152,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1728,Z2395,(R Z3209 u94 94)⟩,⟨(R u75 Z751 75),(R u37 Z1879 37),Z2590,Z3661⟩,⟨(R u21 Z1046 21),Z2045,Z2792,Z3974⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4096,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1462 21),Z2335,(R u60 (R u57 Z2948 57) 60)⟩,⟨Z505,Z1760,Z2417,Z3294⟩,⟨Z807,(R u37 Z1908 37),Z2645,Z3823⟩,⟨(R u21 Z1081 21),Z2062,Z2823,Z4003⟩⟩,⟨⟨⟨Z180,Z4115,Z180,Z180⟩,Z1588,Z2358,(R u57 Z3011 57)⟩,⟨(R u28 (R u12 Z579 12) 28),Z1798,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3328⟩,⟨Z921,(R u37 Z1960 37),Z2679,Z3914⟩,⟨(R u85 Z1157 85),(R (R Z2138 u44 44) u170 170),Z2856,(R Z4028 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4066 u32 32),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1224,(R (R (R Z2195 u11 11) u44 44) u171 171),Z2911⟩,⟨⟨(R Z349 u69 69),Z4137,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u37 (R u1 Z1672 1) 37),Z2381,Z3158⟩,⟨Z701,Z1852,(R Z2537 u81 81),Z3603⟩,⟨(R u91 Z980 91),Z2019,Z2764,Z3960⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4083,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z1337 u92 92) u94 94),(R u37 Z2278 37),(R u121 Z2935 121)⟩,⟨⟨(R u12 Z460 12),Z4158,(R u12 Z460 12),(R u12 Z460 12)⟩,Z1735,Z2401,(R (R Z3233 u64 64) u191 191)⟩,⟨(R u12 Z778 12),(R u101 Z1890 101),Z2594,Z3668⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2049,Z2796,Z3979⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4102,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1521 u26 26) u32 32),Z2341,(R u57 Z2954 57)⟩,⟨(R Z509 u76 76),Z1770,Z2424,Z3304⟩,⟨Z818,(R Z1931 u166 166),(R u60 Z2649 60),Z3866⟩,⟨(R u85 Z1106 85),(R u57 Z2070 57),Z2837,Z4013⟩⟩,⟨⟨⟨(R Z192 u76 76),Z4119,(R Z192 u76 76),(R Z192 u76 76)⟩,Z1595,Z2365,(R u121 (R u91 Z3038 91) 121)⟩,⟨Z645,Z1808,Z2465,Z3491⟩,⟨Z925,(R u37 Z1971 37),Z2686,Z3941⟩,⟨(R u85 Z1170 85),Z2147,(R (R Z2880 u64 64) u184 184),(R Z4033 u20 20)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4070 u32 32),Z35,Z35⟩,Z1228,(R u75 Z2203 75),(R u57 Z2919 57)⟩,⟨⟨Z400,Z4142,Z400,Z400⟩,(R u101 (R u65 Z1698 65) 101),Z2386,(R (R Z3181 u64 64) u190 190)⟩,⟨(R Z720 u94 94),Z1861,(R Z2562 u178 178),Z3613⟩,⟨Z1019,Z2028,Z2768,(R Z3966 u32 32)⟩⟩,⟨⟨⟨Z88,Z4087,Z88,Z88⟩,(R u91 (R u75 Z1379 75) 91),(R u101 Z2307 101),(R u121 Z2940 121)⟩,⟨⟨(R u12 Z474 12),Z4163,(R u12 Z474 12),(R u12 Z474 12)⟩,Z1751,Z2408,Z3258⟩,⟨(R u12 Z784 12),(R u101 Z1895 101),(R Z2616 u179 179),Z3742⟩,⟨(R u85 Z1066 85),Z2054,Z2803,(R Z3987 u32 32)⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4106,(R u12 Z152 12),(R u12 Z152 12)⟩,(R (R Z1574 u27 27) u32 32),Z2345,(R u121 Z2980 121)⟩,⟨(R u91 (R u75 Z554 75) 91),Z1775,Z2428,(R Z3311 u124 124)⟩,⟨(R Z825 u76 76),(R u101 Z1936 101),(R u60 Z2655 60),(R Z3901 u26 26)⟩,⟨(R Z1128 u94 94),(R u121 Z2093 121),Z2841,(R Z4020 u20 20)⟩⟩,⟨⟨⟨Z284,Z4124,Z284,Z284⟩,Z1599,Z2369,Z3105⟩,⟨Z651,Z1817,Z2476,Z3501⟩,⟨Z929,(R u101 Z1985 101),(R Z2695 u124 124),Z3947⟩,⟨Z1192,Z2164,Z2888,(R Z4038 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4043 u26 26),(R u1 Z6 1),(R u1 Z6 1)⟩,Z1216,Z2169,Z2900⟩,⟨⟨(R Z298 u69 69),Z4129,(R Z298 u69 69),(R Z298 u69 69)⟩,(R (R Z1654 u92 92) u94 94),Z2374,(R u57 Z3118 57)⟩,⟨(R Z666 u69 69),(R (R Z1842 u44 44) u164 164),Z2484,Z3521⟩,⟨(R (R Z957 u20 20) u27 27),(R u101 Z1996 101),(R u37 (R u21 Z2719 21) 37),Z3952⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4075 u32 32),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u121 Z1271 121),Z2254,(R u57 Z2926 57)⟩,⟨⟨Z406,Z4148,Z406,Z406⟩,Z1724,Z2391,(R Z3206 u94 94)⟩,⟨Z727,Z1869,Z2586,Z3642⟩,⟨(R Z1039 u92 92),Z2042,Z2778,Z3971⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4093,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1452 21),Z2330,(R u121 Z2945 121)⟩,⟨Z502,Z1756,Z2414,Z3263⟩,⟨(R u12 Z795 12),Z1905,Z2641,Z3816⟩,⟨(R u21 Z1077 21),Z2059,Z2813,Z3997⟩⟩,⟨⟨⟨Z174,Z4112,Z174,Z174⟩,(R u91 Z1585 91),Z2351,(R u60 (R u57 Z3001 57) 60)⟩,⟨(R (R u75 Z560 75) u76 76),Z1791,Z2439,Z3322⟩,⟨Z883,Z1957,Z2674,Z3910⟩,⟨(R u21 Z1142 21),(R u121 Z2109 121),Z2852,(R Z4025 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4048 u26 26),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1221,(R (R (R Z2192 u11 11) u44 44) u171 171),Z2908⟩,⟨⟨Z335,Z4134,Z335,Z335⟩,(R (R Z1658 u92 92) u94 94),Z2378,(R u121 Z3143 121)⟩,⟨Z683,Z1848,Z2488,Z3559⟩,⟨(R u91 Z970 91),Z2011,(R u101 (R u85 Z2745 85) 101),Z3956⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4080,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1334,(R (R Z2274 u76 76) u124 124),(R u121 Z2932 121)⟩,⟨⟨(R u65 Z441 65),Z4153,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1729,Z2398,(R Z3210 u94 94)⟩,⟨(R u75 Z757 75),(R u37 Z1882 37),Z2591,Z3663⟩,⟨(R u21 Z1048 21),Z2046,Z2793,Z3975⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z4099,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,(R Z1496 u94 94),Z2336,(R u60 (R u57 Z2949 57) 60)⟩,⟨(R Z506 u76 76),Z1761,Z2418,Z3298⟩,⟨Z811,(R u37 Z1910 37),Z2646,Z3824⟩,⟨(R u21 Z1083 21),Z2063,Z2824,Z4005⟩⟩,⟨⟨⟨Z183,Z4116,Z183,Z183⟩,Z1589,Z2359,(R u57 Z3013 57)⟩,⟨(R (R (R u12 (R Z587 u11 11) 12) u44 44) u140 140),Z1799,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3351⟩,⟨Z922,(R u37 Z1961 37),Z2680,Z3916⟩,⟨(R u85 Z1159 85),(R (R Z2140 u44 44) u170 170),Z2858,(R Z4029 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4067 u32 32),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1225,Z2198,(R u57 Z2915 57)⟩,⟨⟨(R Z352 u69 69),Z4139,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u37 (R u1 Z1677 1) 37),Z2382,Z3166⟩,⟨Z706,Z1854,Z2541,Z3608⟩,⟨(R u91 Z982 91),Z2022,Z2765,Z3961⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4084,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1338 u92 92),(R u37 Z2290 37),(R u121 Z2937 121)⟩,⟨⟨(R u12 Z463 12),Z4159,(R u12 Z463 12),(R u12 Z463 12)⟩,Z1737,Z2402,(R (R Z3234 u64 64) u191 191)⟩,⟨Z779,(R u101 Z1891 101),Z2606,Z3670⟩,⟨(R u85 Z1060 85),Z2050,Z2797,Z3980⟩⟩,⟨⟨⟨Z141,Z4103,Z141,Z141⟩,Z1553,Z2342,(R u121 Z2977 121)⟩,⟨(R Z511 u76 76),Z1771,Z2425,Z3305⟩,⟨Z819,(R u101 Z1932 101),Z2650,Z3868⟩,⟨(R u85 Z1108 85),(R u57 Z2074 57),Z2838,Z4015⟩⟩,⟨⟨⟨(R Z193 u76 76),Z4120,(R Z193 u76 76),(R Z193 u76 76)⟩,(R u91 Z1596 91),Z2366,(R u121 Z3039 121)⟩,⟨Z647,Z1811,Z2472,Z3493⟩,⟨Z926,(R u37 Z1972 37),Z2689,(R Z3943 u20 20)⟩,⟨(R u85 Z1171 85),Z2150,(R (R Z2881 u64 64) u184 184),(R (R Z4035 u26 26) u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4071 u32 32),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1231,(R u75 Z2214 75),(R u57 Z2921 57)⟩,⟨⟨Z401,Z4143,Z401,Z401⟩,(R u101 (R u65 Z1703 65) 101),Z2387,(R (R Z3182 u64 64) u190 190)⟩,⟨(R Z721 u94 94),Z1865,(R Z2563 u178 178),Z3632⟩,⟨Z1022,Z2029,Z2770,Z3967⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4088,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u91 (R u75 Z1384 75) 91),(R u101 Z2310 101),(R u121 Z2941 121)⟩,⟨⟨(R Z484 u26 26),Z4164,(R Z484 u26 26),(R Z484 u26 26)⟩,Z1752,Z2409,Z3259⟩,⟨Z786,(R u101 Z1896 101),(R Z2618 u179 179),Z3746⟩,⟨(R u85 Z1068 85),Z2055,Z2804,Z3989⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4107,(R u12 Z156 12),(R u12 Z156 12)⟩,(R u91 Z1580 91),Z2346,(R u121 Z2981 121)⟩,⟨(R u91 (R u75 Z555 75) 91),Z1782,Z2430,(R Z3316 u124 124)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1937 101),(R u60 Z2658 60),(R Z3903 u32 32)⟩,⟨(R u21 Z1130 21),(R u121 Z2096 121),Z2842,(R Z4021 u20 20)⟩⟩,⟨⟨⟨Z287,Z4125,Z287,Z287⟩,Z1640,Z2370,(R u57 Z3106 57)⟩,⟨Z654,Z1818,Z2477,Z3503⟩,⟨(R Z931 u81 81),(R u101 Z1986 101),(R Z2697 u124 124),Z3948⟩,⟨Z1198,Z2165,Z2889,(R Z4039 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4044 u26 26),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1217,Z2170,Z2901⟩,⟨⟨Z305,Z4131,Z305,Z305⟩,(R (R Z1655 u92 92) u94 94),Z2375,(R u121 Z3132 121)⟩,⟨(R Z670 u69 69),(R (R Z1843 u44 44) u164 164),Z2485,Z3524⟩,⟨(R u91 Z967 91),(R u101 Z1998 101),(R u37 (R u21 Z2720 21) 37),Z3953⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4077 u32 32),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u121 (R u91 Z1274 91) 121),Z2260,(R (R u57 Z2929 57) u185 185)⟩,⟨⟨(R u1 Z414 1),Z4149,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1726,Z2392,(R Z3207 u94 94)⟩,⟨Z734,Z1870,Z2588,Z3644⟩,⟨(R Z1040 u92 92),Z2043,Z2790,Z3972⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z4094,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,(R u21 Z1456 21),Z2332,Z2946⟩,⟨Z503,Z1758,Z2415,Z3292⟩,⟨Z805,(R u37 Z1906 37),Z2642,Z3820⟩,⟨(R u21 Z1078 21),Z2060,Z2814,Z3999⟩⟩,⟨⟨⟨Z177,Z4113,Z177,Z177⟩,(R u91 Z1586 91),Z2353,(R u60 (R u57 Z3002 57) 60)⟩,⟨(R u12 Z576 12),Z1796,Z2444,Z3325⟩,⟨(R (R Z904 u20 20) u26 26),Z1958,Z2676,Z3911⟩,⟨(R u21 Z1144 21),Z2117,Z2853,(R Z4026 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4049 u26 26),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1222,(R (R (R Z2193 u11 11) u44 44) u171 171),Z2909⟩,⟨⟨Z346,Z4135,Z346,Z346⟩,Z1659,Z2379,(R u121 Z3144 121)⟩,⟨(R Z697 u142 142),Z1850,(R u57 Z2490 57),Z3560⟩,⟨(R u91 Z971 91),Z2016,(R u101 (R u85 Z2746 85) 101),Z3957⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4081,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z1335 u92 92) u94 94),(R (R Z2275 u76 76) u124 124),(R u121 Z2933 121)⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z4154,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,Z1732,Z2399,Z3211⟩,⟨Z774,(R u37 (R Z1888 u5 5) 37),Z2592,Z3665⟩,⟨(R u21 Z1050 21),Z2047,Z2794,Z3976⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z4100,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,Z1510,Z2339,(R u57 Z2951 57)⟩,⟨(R Z507 u76 76),Z1763,Z2420,Z3299⟩,⟨Z813,(R u37 Z1911 37),Z2647,Z3825⟩,⟨(R u21 Z1085 21),Z2064,Z2829,Z4006⟩⟩,⟨⟨⟨Z186,Z4117,Z186,Z186⟩,(R u91 Z1591 91),Z2361,(R u121 Z3036 121)⟩,⟨Z622,Z1800,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3415⟩,⟨Z923,(R u37 Z1969 37),Z2683,Z3917⟩,⟨(R u85 Z1166 85),(R (R Z2141 u44 44) u170 170),Z2859,(R Z4030 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4068 u32 32),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1226,(R u75 Z2200 75),(R u57 Z2916 57)⟩,⟨⟨Z353,Z4140,Z353,Z353⟩,(R u37 (R u1 Z1678 1) 37),Z2383,(R (R Z3179 u64 64) u190 190)⟩,⟨Z710,Z1858,Z2547,Z3610⟩,⟨(R Z985 u81 81),Z2023,Z2766,(R Z3963 u20 20)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4085,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1339 u94 94),(R Z2299 u173 173),(R u121 Z2938 121)⟩,⟨⟨(R u12 Z470 12),Z4160,(R u12 Z470 12),(R u12 Z470 12)⟩,Z1749,Z2404,(R (R Z3235 u64 64) u191 191)⟩,⟨Z781,(R u101 Z1892 101),Z2610,Z3689⟩,⟨(R u85 Z1062 85),Z2051,Z2799,(R Z3981 u20 20)⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4104,(R u12 Z146 12),(R u12 Z146 12)⟩,Z1569,Z2343,(R u121 Z2978 121)⟩,⟨(R u91 (R u75 Z550 75) 91),Z1773,Z2426,Z3306⟩,⟨Z823,(R u101 Z1933 101),(R u60 Z2652 60),Z3896⟩,⟨(R u85 Z1109 85),(R u57 Z2076 57),Z2839,(R (R Z4017 u20 20) u26 26)⟩⟩,⟨⟨⟨Z261,Z4122,Z261,Z261⟩,(R u91 Z1597 91),Z2367,(R u121 (R u91 Z3040 91) 121)⟩,⟨Z648,Z1813,Z2474,Z3495⟩,⟨Z927,(R u37 Z1974 37),Z2692,(R Z3944 u26 26)⟩,⟨Z1180,Z2156,(R (R Z2884 u64 64) u184 184),(R Z4036 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z4072 u32 32),(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z1256 u26 26) u27 27),Z2217,(R u57 Z2923 57)⟩,⟨⟨Z403,Z4144,Z403,Z403⟩,(R u101 (R u65 Z1704 65) 101),Z2388,(R (R Z3184 u64 64) u190 190)⟩,⟨(R Z722 u94 94),Z1866,(R Z2565 u178 178),Z3635⟩,⟨Z1028,Z2030,Z2771,Z3968⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4089,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u91 (R u75 Z1387 75) 91),(R u101 Z2311 101),(R u121 Z2942 121)⟩,⟨⟨Z491,Z4167,Z491,Z491⟩,Z1753,Z2411,Z3260⟩,⟨(R u12 Z788 12),(R u101 Z1898 101),(R Z2619 u179 179),Z3752⟩,⟨(R u85 Z1073 85),Z2056,Z2806,Z3990⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4108,(R u12 Z159 12),(R u12 Z159 12)⟩,Z1582,Z2347,(R u121 Z2982 121)⟩,⟨(R u75 Z556 75),Z1785,Z2432,Z3317⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1939 101),Z2659,Z3905⟩,⟨(R u21 Z1131 21),(R u121 Z2100 121),Z2849,(R Z4022 u20 20)⟩⟩,⟨⟨⟨Z288,Z4126,Z288,Z288⟩,Z1641,Z2371,(R u57 Z3111 57)⟩,⟨Z656,Z1819,Z2480,Z3505⟩,⟨(R Z932 u81 81),(R u101 Z1987 101),(R Z2699 u124 124),Z3949⟩,⟨Z1213,Z2166,Z2892,(R Z4040 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4045 u26 26),(R u1 Z10 1),(R u1 Z10 1)⟩,Z1219,Z2181,Z2906⟩,⟨⟨Z331,Z4132,Z331,Z331⟩,(R Z1656 u94 94),Z2376,(R u121 Z3137 121)⟩,⟨Z671,(R (R Z1844 u44 44) u164 164),Z2486,Z3525⟩,⟨Z968,(R u101 Z1999 101),(R u101 (R u85 Z2736 85) 101),Z3954⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4078 u32 32),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u121 (R u91 Z1277 91) 121),(R (R Z2272 u76 76) u124 124),(R u121 Z2930 121)⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z4150,(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,Z1727,Z2394,(R Z3208 u94 94)⟩,⟨(R (R Z746 u11 11) u143 143),(R u37 Z1875 37),Z2589,Z3645⟩,⟨(R Z1041 u92 92),Z2044,Z2791,Z3973⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4095,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1458 21),Z2333,(R u60 (R u57 Z2947 57) 60)⟩,⟨Z504,Z1759,Z2416,Z3293⟩,⟨Z806,(R u37 Z1907 37),Z2644,Z3821⟩,⟨(R u21 Z1080 21),Z2061,Z2815,Z4001⟩⟩,⟨⟨⟨Z179,Z4114,Z179,Z179⟩,Z1587,Z2356,(R u57 Z3010 57)⟩,⟨(R u28 (R u12 Z577 12) 28),Z1797,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3327⟩,⟨Z920,(R u37 Z1959 37),Z2677,Z3913⟩,⟨(R u85 Z1156 85),Z2135,Z2855,(R Z4027 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4065 u32 32),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1223,(R (R (R Z2194 u11 11) u44 44) u171 171),Z2910⟩,⟨⟨(R Z348 u69 69),Z4136,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u37 (R u1 Z1666 1) 37),Z2380,Z3155⟩,⟨Z698,Z1851,(R u121 Z2516 121),Z3598⟩,⟨Z972,Z2017,Z2753,Z3959⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4082,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z1336 u92 92) u94 94),Z2276,(R u121 Z2934 121)⟩,⟨⟨Z459,Z4155,Z459,Z459⟩,Z1734,Z2400,(R (R Z3232 u64 64) u191 191)⟩,⟨Z777,(R u101 Z1889 101),Z2593,Z3666⟩,⟨(R u21 Z1057 21),Z2048,Z2795,Z3977⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z4101,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,Z1520,Z2340,(R u57 Z2952 57)⟩,⟨(R Z508 u76 76),Z1765,Z2421,Z3300⟩,⟨Z817,(R u37 Z1913 37),Z2648,Z3854⟩,⟨(R u85 Z1103 85),(R u57 Z2067 57),Z2830,Z4009⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4118,(R Z189 u76 76),(R Z189 u76 76)⟩,(R u91 Z1592 91),Z2362,(R u121 Z3037 121)⟩,⟨(R Z643 u5 5),Z1801,Z2464,Z3449⟩,⟨Z924,(R u37 Z1970 37),Z2685,Z3940⟩,⟨(R u85 Z1168 85),(R (R Z2143 u44 44) u170 170),Z2862,(R Z4032 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R Z4069 u32 32),(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z1227,Z2201,(R u57 Z2917 57)⟩,⟨⟨Z389,Z4141,Z389,Z389⟩,(R u101 (R u65 Z1692 65) 101),Z2385,(R (R Z3180 u64 64) u190 190)⟩,⟨(R Z718 u94 94),Z1859,Z2560,Z3611⟩,⟨Z1016,Z2025,Z2767,(R Z3964 u26 26)⟩⟩,⟨⟨⟨Z87,Z4086,Z87,Z87⟩,(R (R Z1340 u92 92) u94 94),(R u101 Z2304 101),(R u121 Z2939 121)⟩,⟨⟨(R u12 Z472 12),Z4161,(R u12 Z472 12),(R u12 Z472 12)⟩,Z1750,Z2406,(R (R Z3236 u64 64) u191 191)⟩,⟨(R u12 Z782 12),(R u101 Z1894 101),(R Z2615 u179 179),Z3690⟩,⟨(R u85 Z1064 85),Z2052,Z2802,(R Z3983 u26 26)⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4105,(R u12 Z150 12),(R u12 Z150 12)⟩,Z1573,Z2344,(R u121 Z2979 121)⟩,⟨(R u75 Z551 75),Z1774,Z2427,Z3310⟩,⟨(R Z824 u76 76),(R u101 Z1934 101),Z2653,Z3898⟩,⟨(R u85 Z1112 85),(R u57 Z2080 57),Z2840,(R (R Z4019 u20 20) u32 32)⟩⟩,⟨⟨⟨Z265,Z4123,Z265,Z265⟩,(R u91 Z1598 91),Z2368,(R u121 (R u91 Z3041 91) 121)⟩,⟨Z650,Z1814,Z2475,Z3496⟩,⟨Z928,(R Z1983 u167 167),(R Z2694 u124 124),(R Z3946 u32 32)⟩,⟨Z1182,Z2161,(R (R Z2885 u64 64) u184 184),(R Z4037 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z4073 u32 32),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u121 (R u91 Z1265 91) 121),Z2250,(R u57 Z2924 57)⟩,⟨⟨Z404,Z4146,Z404,Z404⟩,Z1712,Z2389,Z3192⟩,⟨(R Z723 u94 94),Z1867,(R Z2567 u178 178),Z3639⟩,⟨(R Z1036 u92 92),Z2031,Z2776,Z3969⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4090,(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R u91 Z1389 91) u92 92),Z2325,(R u121 Z2943 121)⟩,⟨Z492,Z1754,Z2412,Z3261⟩,⟨(R u12 Z790 12),(R u101 Z1901 101),Z2627,Z3756⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2057,Z2811,Z3993⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4109,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1583,Z2348,Z2999⟩,⟨(R u91 (R u75 Z557 75) 91),Z1787,Z2435,Z3318⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1940 101),(R u60 Z2661 60),Z3907⟩,⟨(R u21 Z1133 21),(R u121 Z2102 121),Z2850,(R Z4023 u20 20)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4127,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1642,Z2372,(R u57 Z3112 57)⟩,⟨Z660,Z1822,Z2482,Z3517⟩,⟨(R Z934 u81 81),(R u101 Z1988 101),(R u37 (R u21 Z2710 21) 37),Z3950⟩,⟨Z1214,Z2167,Z2897,(R Z4041 u26 26)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

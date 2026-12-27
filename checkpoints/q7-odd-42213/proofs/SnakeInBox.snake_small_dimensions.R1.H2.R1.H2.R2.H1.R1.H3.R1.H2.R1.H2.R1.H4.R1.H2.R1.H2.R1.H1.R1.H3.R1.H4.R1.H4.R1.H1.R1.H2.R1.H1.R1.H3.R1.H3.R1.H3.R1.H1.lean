import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s2740289 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15772467302) (lf 57349) (lf 57349)) (lf 16510238886) (lf 14967070931) (lf 17114783975)) (node (lf 96217938927759) (lf 97926681115943859833552900) (lf 53332690051105) (lf 3211543)) (node (lf 102815008792731) (lf 1679437) (lf 7047258153) (lf 117657945423896)) (node (lf 1433773) (lf 8855446076609906966728) (lf 1974385) (lf 12080472116))) (node (node (lf 2483200005) (lf 68723570860061) (lf 123709890977949) (lf 17114816699)) (node (lf 936845489248239752) (lf 56630687899719) (lf 1153045214430691536) (lf 3309885)) (node (lf 990895282651873428) (lf 15906480269) (lf 876643) (lf 116558702215196)) (node (lf 12684992677) (lf 14430134419) (lf 958563) (lf 15436636262))) (node (node (lf 2617368583) (lf 103915996946589) (lf 1826911) (lf 9445872510601273245884)) (node (lf 117108257235091) (lf 1646665) (lf 9003074085041039229124) (lf 3293521)) (node (lf 53328528777233) (lf 13893165199) (lf 139104396091621) (lf 10604077086)) (node (lf 16040452263) (lf 531476438915366982) (lf 2023603) (lf 138551887888456))) (node (node (lf 40134926082057) (lf 565315) (lf 123710025195679) (lf 17249050865)) (node (lf 47830433718291) (lf 8560226109437932765320) (lf 9076870068535266394278) (lf 86871082516496)) (node (lf 56627600613383) (lf 101553901283135817486237712) (lf 69826438291535) (lf 15033172008)) (node (lf 1080961229026328720) (lf 123709622509769) (lf 7852564565) (lf 131955757547606)))) (node (node (node (node (lf 9518817198302440767492) (lf 16108052592) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 16510238886) (lf 53332555817045) (lf 2023655)) (node (lf 1771031555610981269512) (lf 125908377215173) (lf 53332622835744) (lf 3326231)) (node (lf 102815008776339) (lf 6241755205) (lf 62129453998121) (lf 10201423896)) (node (lf 1925295) (lf 8855446076609906933904) (lf 508967238012370992) (lf 139650057355316))) (node (node (lf 11074084997) (lf 11658617006051033448476) (lf 123709890928845) (lf 563017031416119356)) (node (lf 10403094675) (lf 98530627489893313900199942) (lf 15504023779) (lf 3350935)) (node (lf 34636831121431) (lf 6376005711) (lf 1925347) (lf 126454307012636)) (node (lf 15906349229) (lf 522468140014780436) (lf 1007715) (lf 16107724912))) (node (node (lf 4765048839) (lf 69823216607263) (lf 69825498701911) (lf 572024230268092478)) (node (lf 86321931657349) (lf 468418346611146760) (lf 9003074083391570215076) (lf 3178861)) (node (lf 417827) (lf 1712209) (lf 132507057627309) (lf 12080021539)) (node (lf 62125695688745) (lf 531476438915268630) (lf 1859795) (lf 125358553464916))) (node (node (lf 84122371432581) (lf 1614019) (lf 123710025097375) (lf 3162371)) (node (lf 47830836371463) (lf 647235) (lf 62129454243941) (lf 117657408552976)) (node (lf 15503581351) (lf 114912858284177) (lf 110621361578709332567638062) (lf 1925160)) (node (lf 12550840499) (lf 123709622493337) (lf 16980549845) (lf 126458870415456)))) (node (node (node (node (lf 1204359) (lf 17047576702) (lf 1204359) (lf 1204359)) (lf 1531963) (lf 68725987057749) (lf 8389615707)) (node (lf 114908697059465) (lf 125907840311429) (lf 123709890961617) (lf 3162411)) (node (lf 1286173) (lf 14027432133) (lf 132506789404873) (lf 139648178307096)) (node (lf 7315267629) (lf 6107603027) (lf 132507191877809) (lf 14228676692))) (node (node (lf 13221601413) (lf 103916399665309) (lf 121510330736797) (lf 563013732344234044)) (node (lf 46731190509587) (lf 127007486189767) (lf 4280131071041755430980) (lf 3227975)) (node (lf 122056462254222) (lf 5302181903) (lf 68727060930637) (lf 138548935098396)) (node (lf 4228259887) (lf 9003002018649834406084) (lf 2023669) (lf 17047249022))) (node (node (lf 11208351879) (lf 17248526513) (lf 69825364451415) (lf 1153061709118619870)) (node (lf 117108257235077) (lf 119311039013061) (lf 4353927054535982596166) (lf 3285391)) (node (lf 125906229502117) (lf 53331750395977) (lf 8855504637150434525356) (lf 16912449571)) (node (lf 62125695672337) (lf 999917878962176198) (lf 2007157) (lf 131955623329876))) (node (node (lf 684626317392527492) (lf 1613893) (lf 140202699579599) (lf 3252619)) (node (lf 119307280490633) (lf 1794253) (lf 7584161895) (lf 86871619387416)) (node (lf 2751782949) (lf 123709085556937) (lf 140203907735759) (lf 12080144436)) (node (lf 1482805) (lf 1008925627905638552) (lf 16443416757) (lf 138553498501216)))) (node (node (node (lf 1089541) (lf 12685107379) (lf 68725718556749) (lf 17114833147)) (node (lf 792713258540826760) (lf 8412670172895966150788) (lf 9445746397716005191888) (lf 3326251)) (node (lf 86322065875085) (lf 15906480325) (lf 131957033582792) (lf 98966515908636)) (node (lf 11879686309) (lf 14430150867) (lf 8892402629997261095088) (lf 15033983072))) (node (node (lf 1543577607) (lf 16980091061) (lf 8265136760400524181660) (lf 9445872513900345131196)) (node (lf 46732801187861) (lf 127008023109831) (lf 130307766132901) (lf 3244363)) (node (lf 53328528793629) (lf 16040730831) (lf 68726792233005) (lf 10603749406)) (node (lf 4058562945784431820814) (lf 9003002017000365523092) (lf 2007219) (lf 125357748158536))) (node (node (lf 40134925950983) (lf 17181409456) (lf 69825364418591) (lf 17249067261)) (node (lf 117110136348821) (lf 128107668971721) (lf 131407277777063) (lf 3187075)) (node (lf 125355869642884) (lf 62128917192777) (lf 69826572574823) (lf 1597480)) (node (lf 132503030849681) (lf 1108007568553951430) (lf 958517) (lf 125358687682646))) (node (node (lf 95118293082253) (lf 55530236715013) (lf 9371954918371161194702) (lf 3178773)) (node (lf 118757524668552) (lf 1925327) (lf 7047274537) (lf 10201096216)) (node (lf 3837138962656239321096) (lf 123709085556881) (lf 140203773452463) (lf 117659824472116)) (node (lf 1098981675319574676) (lf 14967087323) (lf 974935) (lf 15772450916))))) (node (node (node (node (node (lf 155655) (lf 131956831289446) (lf 155655) (lf 155655)) (lf 2015410) (lf 14967070875) (lf 17114783959)) (node (lf 113810124972175) (lf 117111747322053) (lf 53332689952801) (lf 3227927)) (node (lf 120407194837147) (lf 5436448837) (lf 57731139051561) (lf 123155503644696)) (node (lf 1532077) (lf 8265082710607389065360) (lf 62129856946257) (lf 15772057652))) (node (node (lf 4630683653) (lf 68723570810925) (lf 139103053766869) (lf 2072701)) (node (lf 1204243) (lf 47833655336967) (lf 1859683) (lf 3326269)) (node (lf 990895282651873420) (lf 8707854109071898083468) (lf 1007723) (lf 117658213859356)) (node (lf 11611185293) (lf 1744981) (lf 958547) (lf 1925187))) (node (node (lf 4764852231) (lf 139100905971869) (lf 53332690034775) (lf 2089087)) (node (lf 99516339626131) (lf 468418346611163204) (lf 9003074085041039229092) (lf 3211615)) (node (lf 53328528744465) (lf 16040845519) (lf 132507057823949) (lf 138549069316126)) (node (lf 16040452239) (lf 423386199232135190) (lf 2056419) (lf 139651399532616))) (node (node (lf 84122371432583) (lf 581699) (lf 123710025162959) (lf 17249050849)) (node (lf 47830836387863) (lf 8560262138234951729288) (lf 9076843046387410583718) (lf 9664004112)) (node (lf 10846892702916925472774) (lf 101553901350691461298487312) (lf 69826438291503) (lf 15301640232)) (node (lf 1466419) (lf 123709622509721) (lf 7852564533) (lf 138552827412566)))) (node (node (node (node (lf 1106053) (lf 16912449643) (lf 1106053) (lf 1106053)) (lf 434217) (lf 68725987057755) (lf 2023639)) (node (lf 2951695233922430500872) (lf 117111478853765) (lf 53332488618016) (lf 3244321)) (node (lf 120407194820755) (lf 7315497029) (lf 7047028777) (lf 15771828248)) (node (lf 128655344124076) (lf 8855446076609772716176) (lf 508966138500743216) (lf 13422362691))) (node (node (lf 13221568645) (lf 12685107381) (lf 123709890928797) (lf 563017031415988284)) (node (lf 12013707411) (lf 98531217785703672605851654) (lf 1876069) (lf 3178821)) (node (lf 34636696838159) (lf 7449747535) (lf 2056427) (lf 10469859356)) (node (lf 15906218125) (lf 522464291522641940) (lf 1007699) (lf 16912449603))) (node (node (lf 9597689991) (lf 1432179320012783646) (lf 53332690001951) (lf 572022031244836926)) (node (lf 99516339658901) (lf 119310502125765) (lf 9003074085041038983332) (lf 3309933)) (node (lf 811043) (lf 53331750412361) (lf 139104127590605) (lf 14227767331)) (node (lf 62125695688721) (lf 122610110881991) (lf 1859763) (lf 126458065109076))) (node (node (lf 110510650499205) (lf 1630403) (lf 140202699612375) (lf 3187075)) (node (lf 10256524826167014998022) (lf 12175328519692063703106) (lf 7047274597) (lf 15771762704)) (node (lf 127005338427527) (lf 132506252353743) (lf 140203907735783) (lf 16107044904)) (node (lf 12148170899) (lf 119311307448473) (lf 16980549813) (lf 15033262176)))) (node (node (node (node (lf 1597575) (lf 138554572243056) (lf 1597575) (lf 1597575)) (lf 4228358203) (lf 53332555767837) (lf 8389615675)) (node (lf 114910844559503) (lf 125908377182341) (lf 141302345474265) (lf 3195179)) (node (lf 33537319477275) (lf 14832771277) (lf 132506789388489) (lf 86871887822876)) (node (lf 4094009381) (lf 5704933395) (lf 141303419314353) (lf 14362001475))) (node (node (lf 11074183301) (lf 139100906021045) (lf 139103053717661) (lf 141304224653533)) (node (lf 46731190542357) (lf 127008023060679) (lf 4280131071041755430948) (lf 3342663)) (node (lf 14899470490) (lf 7449862223) (lf 68727060930605) (lf 139648446742556)) (node (lf 7449485359) (lf 8117540287063797563540) (lf 2056437) (lf 116561655005256))) (node (node (lf 13356032135) (lf 1540272) (lf 52232909938719) (lf 1153061709118554334)) (node (lf 117110136316053) (lf 114912455598217) (lf 4353927054535982596134) (lf 3309935)) (node (lf 125905692565637) (lf 62127843418185) (lf 9298240007368015970476) (lf 17046683683)) (node (lf 62125695639569) (lf 1108007568621101266) (lf 1024117) (lf 138552693194836))) (node (node (lf 900799099506311300) (lf 46734412161093) (lf 122609976598687) (lf 3318163)) (node (lf 10268868744) (lf 1925325) (lf 62129454243913) (lf 10200834072)) (node (lf 3288670247) (lf 132505178579145) (lf 140203907735727) (lf 13087703092)) (node (lf 99517816152213) (lf 1008925627771322520) (lf 2023543) (lf 139653010145376)))) (node (node (node (lf 1409359877) (lf 1126003273486450842) (lf 68725718556701) (lf 16980599003)) (node (lf 936828446616682632) (lf 1630279) (lf 1153045214564942040) (lf 3326259)) (node (lf 121506572230797) (lf 13758931085) (lf 131957033566408) (lf 10469531676)) (node (lf 12685025453) (lf 14698586323) (lf 9445818464106941382832) (lf 15301640259))) (node (node (lf 2617319431) (lf 12684992669) (lf 9298167940976811344028) (lf 9445872513900345000124)) (node (lf 83417800140907063963435012) (lf 127008023044231) (lf 128108474179749) (lf 3293515)) (node (lf 53328528793625) (lf 14027448463) (lf 110016382146554406048989228) (lf 13087522846)) (node (lf 11879702695) (lf 9003002018649834291348) (lf 2056439) (lf 126457259802696))) (node (node (lf 40134925950981) (lf 2097328) (lf 105785658223678075989245982) (lf 141304358904033)) (node (lf 117110136283269) (lf 128107668906121) (lf 128108608413863) (lf 3219847)) (node (lf 1368103) (lf 53331750363153) (lf 62129856897103) (lf 13422362664)) (node (lf 11879686289) (lf 123709622509781) (lf 8389566565) (lf 126458199326806))) (node (node (lf 112710479126669) (lf 55531042086981) (lf 9371954918371161129118) (lf 3227925)) (node (lf 14496768136) (lf 1794243) (lf 7584161893) (lf 13087473688)) (node (lf 385069) (lf 132506252353737) (lf 140203773255855) (lf 123157382692916)) (node (lf 1098977826827436180) (lf 14832853203) (lf 8523800679) (lf 131956697071716))))) (node (node (node (node (node (lf 548871) (lf 138553901154406) (lf 548871) (lf 548871)) (lf 16510238886) (lf 9224371956933029675162) (lf 2089207)) (node (lf 113811198713999) (lf 125907840344261) (lf 53332622934096) (lf 3277079)) (node (lf 120407060603027) (lf 6241787981) (lf 7584161865) (lf 125354526933016)) (node (lf 1925293) (lf 8855378520966094717072) (lf 508967238281003088) (lf 131953475846196))) (node (node (lf 9463472261) (lf 68723570810909) (lf 121510733455517) (lf 68727732019261)) (node (lf 1543675923) (lf 56630687948871) (lf 6913040483) (lf 3309887)) (node (lf 990895282651824268) (lf 1695823) (lf 1941739) (lf 123155772080156)) (node (lf 15906218149) (lf 51132995510293) (lf 1007735) (lf 1597547))) (node (node (lf 2617434119) (lf 9298010295745849426076) (lf 69825498701915) (lf 572024230805094494)) (node (lf 117108525670547) (lf 468414498119122952) (lf 8707908163813707907236) (lf 3318163)) (node (lf 10625473221738958618640) (lf 14966972559) (lf 132507057823917) (lf 139648580960286)) (node (lf 1450033) (lf 531476438915366934) (lf 2056403) (lf 117661971955796))) (node (node (lf 110510650499207) (lf 680003) (lf 140202833862871) (lf 17248952545)) (node (lf 47830433718279) (lf 8560262142083443769480) (lf 9076870067985174806694) (lf 98965710602256)) (node (lf 10847144907794593103878) (lf 123709085573321) (lf 110621361578709332567834702) (lf 15435874344)) (node (lf 11289668610479358230546) (lf 119311441666201) (lf 7852433461) (lf 139652339056726)))) (node (node (node (node (lf 1204357) (lf 16913358972) (lf 1204357) (lf 1204357)) (lf 434201) (lf 68725718605853) (lf 2056315)) (node (lf 114908697059469) (lf 125907571875973) (lf 141302345490653) (lf 3227943)) (node (lf 120409073901723) (lf 5167947789) (lf 132506789404901) (lf 131951596797976)) (node (lf 1417261) (lf 1728595) (lf 141303419363565) (lf 13423370312))) (node (node (lf 10000375941) (lf 12685107357) (lf 139103322218701) (lf 563017030879117372)) (node (lf 945853788618653843) (lf 98531217821735768159698950) (lf 59930162520133) (lf 3227973)) (node (lf 122606218076303) (lf 6375989319) (lf 1941613) (lf 15771861020)) (node (lf 1433647) (lf 522468140014665748) (lf 811091) (lf 16913031292))) (node (node (lf 11208302727) (lf 1432213954964701214) (lf 69825498701903) (lf 9445881521099734106334)) (node (lf 117108525703317) (lf 110514274869385) (lf 1892455) (lf 3211631)) (node (lf 1351717) (lf 62128917192783) (lf 139104127590573) (lf 14362001443)) (node (lf 26941055115281) (lf 135804250415303) (lf 1728691) (lf 14227955796))) (node (node (lf 110511187370117) (lf 1728707) (lf 122610245099679) (lf 3195139)) (node (lf 1253401) (lf 1695949) (lf 57731273498697) (lf 138548129792016)) (node (lf 15503515783) (lf 123709085573265) (lf 132507192058063) (lf 16912449576)) (node (lf 1532083) (lf 123709622395033) (lf 16443547861) (lf 15772418144)))) (node (node (node (node (lf 1597587) (lf 139654083887216) (lf 1597587) (lf 1597587)) (lf 4094124083) (lf 68725987057741) (lf 8523833435)) (node (lf 97316510998665) (lf 7822338331541218279556) (lf 141302345474257) (lf 3244331)) (node (lf 33537319477269) (lf 15906513101) (lf 131957033582820) (lf 10469269532)) (node (lf 7315234853) (lf 6107619411) (lf 9445818464107210014928) (lf 14362894422))) (node (node (lf 13221798021) (lf 12685058221) (lf 139103053652125) (lf 141304224653501)) (node (lf 46732801155093) (lf 118210990497927) (lf 4280113054993776934948) (lf 3162443)) (node (lf 122056462254222) (lf 14027448519) (lf 68726792429645) (lf 10603528222)) (node (lf 7449468967) (lf 9003002018649834406036) (lf 2007267) (lf 117661166649416))) (node (node (lf 1122313) (lf 17181409456) (lf 69825364418639) (lf 1153061708850118878)) (node (lf 99516339626117) (lf 128107668906181) (lf 4353900032388126785574) (lf 3342703)) (node (lf 125906229436549) (lf 62128917192781) (lf 9298226494919463764140) (lf 12080021544)) (node (lf 11879702673) (lf 1108004270019068102) (lf 958565) (lf 139652204838996))) (node (node (lf 900803497552822404) (lf 55530505183301) (lf 140202699579551) (lf 3326211)) (node (lf 118757524668552) (lf 1695939) (lf 62129454243881) (lf 10200875032)) (node (lf 3288670245) (lf 114912724066449) (lf 132507191861423) (lf 109963242962996)) (node (lf 846776247694688404) (lf 1794139) (lf 1040503) (lf 126459138850916)))) (node (node (node (lf 4630585349) (lf 1548349) (lf 123709890978005) (lf 16980598971)) (node (lf 936845489248256140) (lf 47834058006599) (lf 1153045214564942032) (lf 3178813)) (node (lf 121506572181645) (lf 15906611405) (lf 893035) (lf 13087506460)) (node (lf 11879686285) (lf 14295916691) (lf 9445818463007429755056) (lf 15302418532))) (node (node (lf 4764803079) (lf 16980091053) (lf 9298167940976811278492) (lf 9445872513899808129212)) (node (lf 86321931657363) (lf 7896134315035445444742) (lf 130307497435301) (lf 3342667)) (node (lf 53328528793617) (lf 14966972615) (lf 110016824881924623630434348) (lf 117658348077086)) (node (lf 16040468655) (lf 1761367) (lf 2023651) (lf 15772221512))) (node (node (lf 40133852274697) (lf 17181409456) (lf 123710025195735) (lf 17249067249)) (node (lf 7822122132367603810436) (lf 8560262142083443769540) (lf 131407143297191) (lf 83572547584016)) (node (lf 25841275035655) (lf 62127843385361) (lf 62129856897071) (lf 14227767336)) (node (lf 16174686381) (lf 119311441764553) (lf 8389566549) (lf 14362173526))) (node (node (lf 918828892453707908) (lf 55531042021381) (lf 1843297) (lf 3293461)) (node (lf 118757524668552) (lf 1925339) (lf 62129454227497) (lf 109961363914776)) (node (lf 483375) (lf 132505178546321) (lf 8855513644349823500462) (lf 125356405981236)) (node (lf 1098981675319459988) (lf 16846135515) (lf 8523800663) (lf 138553766936676))))) (node (node (node (node (node (lf 548883) (lf 139653412798566) (lf 548883) (lf 548883)) (lf 2015398) (lf 1810525) (lf 16577781975)) (node (lf 927837190414786694) (lf 112713432342661) (lf 53332622934048) (lf 3293463)) (node (lf 120409073885339) (lf 7315529805) (lf 7584161833) (lf 126454038577176)) (node (lf 1532079) (lf 8855446076609906966672) (lf 508967238281003056) (lf 138550545711156))) (node (node (lf 10000343173) (lf 68723570745373) (lf 139103053766813) (lf 563017031416119388)) (node (lf 3422724115) (lf 56630687883271) (lf 106993846205060452603936802) (lf 3326271)) (node (lf 1302559) (lf 5436465223) (lf 1958123) (lf 125354795368476)) (node (lf 12684992653) (lf 522468140014780484) (lf 974931) (lf 16107044931))) (node (node (lf 4764917767) (lf 69823216705567) (lf 53332690001999) (lf 572024230804963390)) (node (lf 117110136283283) (lf 468418346611163144) (lf 9003056068993060733092) (lf 3309923)) (node (lf 319523) (lf 16040714383) (lf 139104396091597) (lf 327715)) (node (lf 26941189333009) (lf 531472590289027094) (lf 2056371) (lf 123159530176596))) (node (node (lf 110511187370119) (lf 811075) (lf 140202833862863) (lf 1157564759124345056)) (node (lf 47830836371475) (lf 8560262142083443753096) (lf 1908841) (lf 13087408144)) (node (lf 11745419399) (lf 132505178595529) (lf 110620845065368920025317422) (lf 876584)) (node (lf 1482931) (lf 123709622493385) (lf 16980549861) (lf 125359358771296)))) (node (node (node (node (lf 1597573) (lf 17046683755) (lf 1597573) (lf 1597573)) (lf 335897) (lf 53332555767885) (lf 8523849851)) (node (lf 97316511015049) (lf 125908377247941) (lf 141302345490649) (lf 3326247)) (node (lf 981886983818403986) (lf 7315628109) (lf 128108608659657) (lf 138548666662936)) (node (lf 4094042157) (lf 5839167571) (lf 141303419363505) (lf 14227767363))) (node (node (lf 11074117765) (lf 16980091067) (lf 139103053717709) (lf 4612235521360850026556)) (node (lf 1220629) (lf 118211393167559) (lf 59930162274341) (lf 3211591)) (node (lf 10671571086) (lf 7449731143) (lf 68727060930661) (lf 131951865233436)) (node (lf 3288719399) (lf 121510599237829) (lf 4501537042519412064306) (lf 17046683715))) (node (node (lf 13355786375) (lf 1432213954964602910) (lf 69825498701855) (lf 1153061709118619886)) (node (lf 99516071190661) (lf 114912455614601) (lf 61029808136231) (lf 3260783)) (node (lf 55528894308389) (lf 53331750412305) (lf 130307497500845) (lf 15033172003)) (node (lf 62125695672361) (lf 9076798002144061571270) (lf 9224480056518695862450) (lf 15772319828))) (node (node (lf 110511187435657) (lf 1859779) (lf 140202699612319) (lf 3227907)) (node (lf 18143619768329) (lf 1679555) (lf 57731273498665) (lf 85772107743256)) (node (lf 126455515504774) (lf 132505178595473) (lf 132507192058031) (lf 17046683688)) (node (lf 1466515) (lf 1008925627905638600) (lf 16443547829) (lf 131956428636256)))) (node (node (node (node (lf 106662426886276) (lf 139654889193596) (lf 106662426886276) (lf 106662426886276)) (lf 8254890043) (lf 68725987057693) (lf 8523833403)) (node (lf 114910844559497) (lf 8412634141899923931268) (lf 141302345441489) (lf 3309867)) (node (lf 33537050976269) (lf 14832738501) (lf 128108541542600) (lf 10469310492)) (node (lf 7315365933) (lf 5839151123) (lf 9445818464107210014896) (lf 15033172035))) (node (node (lf 1105927) (lf 12685058205) (lf 9298167940976811344076) (lf 9445872513900345131228)) (node (lf 46731190509573) (lf 127007083520135) (lf 130307497681061) (lf 3195211)) (node (lf 14899470478) (lf 14966989007) (lf 68726792429613) (lf 98966650126366)) (node (lf 7449600047) (lf 9002984002601856041108) (lf 2007251) (lf 123158724870216))) (node (node (lf 22541129293831) (lf 2097340) (lf 52232641437727) (lf 1148555360443678942)) (node (lf 117108525670533) (lf 119310502109321) (lf 4353927054535982366758) (lf 3252619)) (node (lf 98967590576260) (lf 53331750395921) (lf 1957999) (lf 548904)) (node (lf 16174686383) (lf 1108007568621101254) (lf 958549) (lf 123159664394326))) (node (node (lf 86321394720901) (lf 55531042054213) (lf 140202699514015) (lf 3350935)) (node (lf 14496768148) (lf 1794255) (lf 7047274569) (lf 98966247473176)) (node (lf 3288670217) (lf 132506252353741) (lf 140203773452495) (lf 116560312827956)) (node (lf 1098981675319574692) (lf 4501428942933745877018) (lf 974951) (lf 15301697636)))) (node (node (node (lf 1409392645) (lf 68723570860085) (lf 139103322218715) (lf 17114816731)) (node (lf 936845489248256136) (lf 56630151028807) (lf 1153045214564909264) (lf 3195197)) (node (lf 846763051944411276) (lf 14832738445) (lf 909419) (lf 109961632350236)) (node (lf 15906250925) (lf 14698602707) (lf 1007733) (lf 15435874371))) (node (node (lf 1543626759) (lf 16980091037) (lf 9298167940976408625308) (lf 9335178535360133824700)) (node (lf 99516071190675) (lf 8486430125394151096454) (lf 134705543946405) (lf 3178833)) (node (lf 53328528777241) (lf 16040714439) (lf 110016824868412175078228012) (lf 123155906297886)) (node (lf 11745419407) (lf 52232641470535) (lf 2023635) (lf 131954818023496))) (node (node (lf 40134926016521) (lf 1597507) (lf 140202833862875) (lf 17249067233)) (node (lf 7822230220957683957892) (lf 7969930299079227113608) (lf 9076870068535266394310) (lf 85771570872336)) (node (lf 56628003282983) (lf 62128917192721) (lf 69826572574799) (lf 14362001448)) (node (lf 16174686353) (lf 119311441764505) (lf 8389566517) (lf 15772336214))) (node (node (lf 87420906365063) (lf 97926681079912863791333380) (lf 53332690051153) (lf 3326229)) (node (lf 87421711769747) (lf 1053962173398220994) (lf 7047258185) (lf 116558433779736)) (node (lf 10994736881380318609442) (lf 132506252353681) (lf 9372026984762365821102) (lf 126455917625396)) (node (lf 1458342) (lf 14832853147) (lf 7986798679) (lf 139653278580836))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5a40cc2a10781 0x81a40dc06300d2 0x7f20ffc1ff0b82 0x80a0fac1f50b72) (w 0x183c32341fd83ce 0x20761c783c4840f 0x207e31385ab074d 0xf0e1e485a70785)) (q (w 0xf2632085b30c79 0xf3a2d3c23703f1 0xf0a31ec60308e2 0x70410446418542) (w 0x13142da84ca9043 0x132e0e18086898b 0x16d62df85c50c99 0x1186234846105fd))) (q (q (w 0xece1dd85b70765 0xf4a1ddc38f0751 0x33c00b44698c06 0x183c3154823817e) (w 0xf442df83d6904b 0xf5e2d881f887a3 0x209e06d828b076d 0x20a60f781ed021d)) (q (w 0x1342415c5bb0c6d 0xfac3bb482d894a 0x196431d482f8eea 0x34c1da48318c32) (w 0x20d636d86b69067 0x20de3ae83e90ec1 0x20e611c85eb1061 0x20ee3db83eb0f8d)))) (q (q (q (w 0x20ec1f683e90f65 0xe6423a84689077 0x1de439b87770f12 0x20f62d684b488d3) (w 0x130241fc6050405 0x182c10148418a82 0x211615983d49087 0xeb2423c60f0c89)) (q (w 0x212620983ad8bae 0x18e2141c2830761 0x17c4419484b8c32 0x1a0634080ea9067) (w 0x213638c80d30e41 0x1dd2250c37b0941 0xf22427c7b301a6 0x19cc34348518a82))) (q (q (w 0x1a1e2f487768ce7 0x214e3c480d30fa9 0x1f42343c5eb0d0d 0x1aea42ac78501a6) (w 0x5fc17586970d8a 0x21660f581f890af 0x18ea42dc0c7002d 0x1a6242ec5eb0472)) (q (w 0xeaa34cc17f0cee 0x18740c5485f871e 0x1a0e36b868290c3 0x213406580cd0eed) (w 0x218e0f381f8909b 0x1a22432c4410911 0x151c1e446898cee 0x90c0fc4547886a))))) (q (q (q (q (w 0x219643283d290cf 0x217a434c36505fd 0x1734102485f8bae 0x186c202486b8b7e) (w 0x21be302820490db 0x134234bc69702fd 0x3f2438c4a50ab2 0x1cec00b48738196)) (q (w 0x21d630582048e77 0x219e0f385eb10cd 0x3d242dc0db10b5 0x1bc07d487780de) (w 0x21ee0dd825290f3 0x21f606480bd002d 0x11e243fc0c901f9 0x20d436644798806))) (q (q (w 0x19ba440c56705d6 0x2434a88838dae 0x131c0d28552910b 0x220c35c48878982) (w 0x195a441c2eb0012 0xa4c44348898b8e 0x223636b86b89117 0xf02447c5a90965)) (q (w 0x1012448c5fd0892 0x1302081c103084e 0x152c26144058a96 0x225610e81f89127) (w 0x12c233ac6770ce9 0x173a33bc3a70b5a 0x30c42c489783da 0x30e061886690b3)))) (q (q (q (w 0x219a44cc1ed0315 0x17f41e040d581aa 0x183c313489b871e 0x104c05c83a8913b) (w 0x140c25a489f8bca 0x152417f48a1829e 0x9ac2cd8597066a 0x228e310818a8a93)) (q (w 0xe9a452c35f0911 0x2cc38c48a784ee 0x19c433780089153 0x19c61c185948cdf) (w 0x165c2cd83150aa9 0x22ae10e862a8aab 0x22b63ba82770ef9 0x80a457c30b0c4d))) (q (q (w 0x7da44cc1691132 0x142416348b183ce 0x40409148b386b2 0x22d6080818a8247) (w 0x22c2442c88502fd 0xd6416148b782a2 0x1a5634a817e9173 0xbaa45dc5a90961)) (q (w 0x8ac0c546b98d72 0x904118818a8457 0x22f62d5862a8463 0xa403a48bf874e) (w 0x23060d081f880eb 0x28205ac0b51151 0x153426148a98702 0x231620783a69187)))))) (q (q (q (q (q (w 0x19a633586690011 0x121a335c4130751 0x4fc24348c78826 0x226e224889a9193) (w 0x193a451c52b1145 0x6433748cb8c32 0x233e14984c6919b 0x23462ed852f0c4d)) (q (w 0x234e3af84490edd 0x23561ce81ef0b9d 0x7bc06280ff0159 0x4dc39b48d7873a) (w 0x236e20983ba91b3 0x1a404d48dd8bca 0x237605c88dc91bf 0xb1a470c4330769))) (q (q (w 0x4e424348e380aa 0x239e1cc83d291cb 0x88e29982230c51 0x116c17588350d85) (w 0x1b0e03b88de88b7 0x20fa41ac6210cad 0x8d411548899112 0x237e0a084868457)) (q (w 0x177c05c841b0775 0x23ae0cc815891d3 0x1342476c3cf0ef1 0x75411548ef8b5a) (w 0x95a478c25b04ae 0xcc1eb48f38472 0x23d62d881e71162 0x191247bc081013d)))) (q (q (q (w 0x106c1d448f98ab2 0x10a420e886891f7 0xf9c14483b105be 0x66c116818a90d3) (w 0x162247ec25b04ae 0x11741e748ff8ab2 0xe841ea4901873e 0xa3c1d849038c16)) (q (w 0x123c246846102b2 0x95c12981370332 0xdb41bc82fe88c3 0x86c08c81070136) (w 0x19940cc81e10316 0x7e406e825704a6 0x1440b3822b1162 0x79c008800b009a))) (q (q (w 0x8e4406822a820f 0x8b411d818a8233 0x24162f083aa891b 0x18aa483c4a509a5) (w 0x24262ee860f0836 0x60c0f4815903ed 0x24360a681f49217 0x15862b0856310ad)) (q (w 0x1382487c5ad09a9 0x173410149118952 0x24562ac89069227 0x245e12d81d711f9) (w 0x176c29781710965 0x21fa0b8c4a5122a 0x17ec0b8487f80da 0x2466297862882e3))))) (q (q (q (q (w 0x246e32784d90401 0x247607d802701ed 0x206a48fc0cb03e9 0x206e07d80f7017e) (w 0x96a490c35d0591 0x75c24649238376 0x5a4100492584b6 0x106c13b88be924f)) (q (w 0xa8426a49298ba6 0x5a4383892b894a 0x8ac0f3820102b6 0x1342496c7010e16) (w 0x75c2aa892f8aae 0x1294150870d0cca 0x1c44383851702e2 0x17e449686050c12))) (q (q (w 0x24a437f83db0e02 0x1bbc11a821d0582 0x1c3c385822b046e 0x12ac10586f70472) (w 0x174c41241718a02 0x806491820087b7 0x165a28bc6050cbe 0xee438684bb0cca)) (q (w 0x135c42d855903f6 0x56c0e081670376 0x1c140ff81e70df6 0x18a40b882a10a5a) (w 0x106c37f83e70dfa 0x1c0427c83db080e 0x16fc304860b0e0e 0x17d430781fd0b62)))) (q (q (q (w 0x8740f385170e22 0x1c2c11582370dde 0x1bdc11c870f0ba6 0x101c1ed41718416) (w 0x59c42d83b50977 0x16fc48486ff03fe 0x82c37b86fb0b62 0x1bbc10e81fd0e1e)) (q (w 0x8e4385822b046e 0x5c60b8820b0dee 0x1c4428bc60503f9 0x5c610586f702e2) (w 0x86a2aac87b03fd 0x17d4103485b8202 0x24a630482049247 0x24b6013802903e9))) (q (q (w 0x1bdc498c5b103f9 0x18240fe49338416 0x95249bc16f126b 0x24540cc870d0cca) (w 0xf0248ac70502b2 0x1bf449cc2a1121e 0x1bc422c891510d2 0x41c23087110e02)) (q (w 0x16ec2df86050c16 0x1c1c0fe84f90bee 0x5b4028804d00a6 0x22c40fc8033126e) (w 0x15540ff815b1266 0x82c37b81e702e2 0x41e10786fb0e16 0x1f418d83210981))))))) (q (q (q (q (q (q (w 0xfb404d851902e3 0x1342de881b092e 0x5bc101801300a2 0xea2230c1e103ce) (w 0x106c378c38f0ba6 0x56449a846090d3 0x7e40cc80cb019e 0x95c33281e71162)) (q (w 0x8aa230c87b04a6 0x1cb448ac82302ce 0x1e52499c2370e3a 0x1bc43ef49378de2) (w 0x24dc41181670456 0x106c05781fd0c16 0x1f3c48a46f19266 0x208a48ac0d30f22))) (q (q (w 0x1bc43d6811902ce 0x11862308239122a 0x1bc628584f90f75 0xfb402a860902f2) (w 0x56c07b80f303fa 0x11840f381fb029a 0x24ce2a08638922b 0x7fa49dc2a1078d)) (q (w 0xa6c1634915922a 0x24fe2eb88fa927b 0xeda40ec5f91039 0x1564423494181a6) (w 0x23de12888f69287 0x96a4a2c4591039 0xc8403e4947837a 0x19d633a80089293)))) (q (q (q (w 0x8aa4a5c05f0591 0xd742c5494d83ae 0x141c28087fa929f 0xf5420d89368ff7) (w 0x208c13587910e3a 0x32c07d8205009a 0x17c407b81e7015e 0x2452411c5b10b6e)) (q (w 0x5b410249159262 0x118623081fe926f 0x1bb2411c82301ee 0x1eb440981d31036) (w 0x96c33186651046 0x272376c915038a 0x14640b781bf02e2 0x1342de860900e6))) (q (q (w 0xa40ac81ff03fa 0x169c0fc81fb046a 0x5c60f380f31262 0xfb40b8893108c1) (w 0x71412d84970cca 0x4da0b8c6ed122a 0x1fc04f44618102 0x17bc0aa81fa8b7b)) (q (w 0x206e2dd81fc8ddb 0x249a411c35d11fd 0x23040fd49158c12 0x249e0ad81fe9183) (w 0x24324a8c5590b0d 0x6fc09b490d843a 0x6ec0ff495383fe 0x255e25284d492ab))))) (q (q (q (q (w 0x2566296860d0c7d 0x1c32495c5ff1255 0x41a36ec6dd03a6 0x228c327410782e2) (w 0xedc144815882e3 0x156426b495b83f6 0x255412d495d8542 0x8f4117818b12bf)) (q (w 0x82c3c1866312c3 0x25542464963820e 0x242438c895584b6 0x80a4b2c21d0f06) (w 0x6ec0c5496783da 0x66c10181ff03da 0x82c083878304b6 0xfb4150877492d3))) (q (q (w 0x5c2ac891d09ae 0x56c44c81670efe 0x8ec10181ff03de 0x141c4848719091a) (w 0x199432f87850f12 0x8743c1877312d2 0x41c4b187870bf2 0x1340ff49698416)) (q (w 0x2474060801712d7 0x1dcc4b6c0f701f6 0x5a4b7c77707d2 0x25a44b74971809a) (w 0x1dd24b4c20b020e 0x21f415080f707da 0x12342ac816709ae 0x7fc38c878502b6)))) (q (q (q (w 0x1dcc4b289090cca 0x25bc2fc821d0f06 0x18243c4877f09f2 0x258c3c389690c0a) (w 0x62a43ec1070416 0x80a4b1c23d045e 0x5a4b2c5b90b62 0x17340f783d5009e)) (q (w 0x3ec48e82030c16 0x25a63bc860b07c6 0x41c105877310fa 0x25c24b7c25710fb) (w 0x22b24b8c0fb123a 0xd7416482710992 0x25c41f6877500be 0x76c0cc819f0dca))) (q (q (w 0x7b40f781bb0316 0x80c0ff85b90b96 0x21f43c1877304a6 0x25bc33287850a0e) (w 0x25b24b7c1070416 0x1dcc4b7877707d2 0x23624b6c1070416 0x1914028844108b2)) (q (w 0x94c0ff81bb02de 0x1e1c3c2860f0ab2 0x17e412b86630cca 0x18243bf86050f12) (w 0x21f4083820b12da 0x41c105877312d2 0x179405c88fa90fb 0x6040c3824491f7)))))) (q (q (q (q (q (w 0x258c0de88ca830f 0x25a62e3864e848b 0xeda0dec201037a 0x83c37b496d8056) (w 0x41c43e896f8416 0x19442b988a2820f 0x2234356487d8caa 0x1efa13fc27f05d6)) (q (w 0x95a446c50b0a0e 0x9724a6c25b129a 0x16ec32a497183ba 0x68c0ac46538ca6) (w 0xd1c2654655805e 0x15f6293857c8997 0xaf215fc26b057d 0x9a414c42bd84d6))) (q (q (w 0xa5613482948533 0x15fa14bc269052d 0x14942a8457f8a4e 0x154e29285528aa3) (w 0x14fa2d3c0cb0b4d 0x147429e453f8a3a 0x14ee28e853a8a7b 0x58a1ebc5c107ad)) (q (w 0x51c0b24163828e 0x5260a481e4828f 0xaa20b2c2610501 0x98c15641e584c6) (w 0xaa613182aa8503 0x1592155c51f0ad1 0x147c2b342ad8a3e 0x129e29084a68acb)))) (q (q (q (w 0x230a2b3c5e71125 0x17b446745698bce 0x230e2f889409127 0x2062467c4ed1255) (w 0x178c450492b8bfe 0x226630488988bc7 0x23c22a4c1850a91 0x16fc48948a18cbe)) (q (w 0x222e2f6888a9283 0x246a122c2510489 0x147c2b0491b8c0a 0x208e27988228ac3) (w 0x2249dc5ff1275 0x1a440bf40098cda 0x5fe349817e8cdb 0xbaa0a4c69b0291))) (q (q (w 0x1adc17546918d6a 0x1a6e35d82ea8d27 0x129a175c6bd05d5 0x1b6433644a78d8e) (w 0x1a4636c86908cdb 0x2234fc6db0d3d 0x1b6c0bf40098db6 0x1a4e36d869282ff)) (q (w 0x1a3233dc6d70cf5 0x1b5c356468d8dae 0x1ac636b86b08d5b 0x19f235ac6d10d9d) (w 0x1b14360467d8d8a 0x1a6e362869a8d6f 0x1a3a353c6a90d4d 0x1aa433f468f8d52))))) (q (q (q (q (w 0x1a8e35486a28cff 0x5a0a4c6a90291 0x9b400b42f585ea 0x9a6134801684db) (w 0x5a354c7a5002d 0x9ac00b425f84be 0x9be137801684d7 0x5a177c2ef002d)) (q (w 0x1d6400b42fb85f6 0x1af63ce80168d77 0x5a360c78d002d 0x1eb400b46c58f22) (w 0x1b3e3d880168d8f 0x5a368c7a9002d 0x1e8400b46d78f2a 0x1b6e37d80168db3))) (q (q (w 0x5a37dc799002d 0x1b9c00b47598ee6 0x5e38e80168dcf 0xbfa00ac01505fd) (w 0x4c17f400f801e 0x52e0a584a68027 0x132217fc89903fd 0x14043dc44a78a5a)) (q (w 0x176c48c471d8a16 0x150c1bb85948ee7 0x156449389068f1b 0x15440d4863a8f23) (w 0x30406886ba8f2b 0x1dd4150877e8f33 0x1e142ac877e8f3b 0x1e1427d877c8f43)))) (q (q (q (w 0x1e563ca86368f4b 0x1ea62e985d50ff9 0x1eb62ea85d90ef9 0x1ec63ba84ff0ef9) (w 0x96a3dcc505129d 0x75412d4245848a 0xee248cc25712c6 0x91412b494f84e2)) (q (w 0x25ce01981f6848b 0x492485c90b03d2 0x189a32ac1f50caa 0x25d62ed84b30b52) (w 0xe4e1c983911105 0x122a441c3590591 0x53425a497786aa 0xe9c05785ad03ea))) (q (q (w 0x21824bcc5e1075a 0x21861e4863b033e 0x5624bdc6190ca1 0x7e4019897d834a) (w 0xf2431d85c703ee 0x7a448581f883ef 0x76c0ea818a9217 0xd341aa82ea92ff)) (q (w 0x260e30a83f69303 0x40a4c2c1e910b5 0x40e30d846d073e 0x14fe34d86cb0a7d) (w 0x16ba4c3c60b03f9 0x2bc1d54989895a 0x263620483a69317 0x263e2048445090d)))))))) (q (q (q (q (q (q (q (w 0x93a4c8c60312f5 0x25da0bec24d02fa 0x11d44c8424d881e 0x10bc141424f8cb2) (w 0x16144ac86448507 0x1dc03580a092b3 0x25de32c897a80ef 0x16122dec0650b79)) (q (w 0x91c32349938a5a 0x1eac29784b0932b 0x265e13082670f36 0x202a4ccc4110915) (w 0x266e28e85230c52 0x8a24cec60f0ee5 0x85c336869d8d3a 0x85e31886270a46))) (q (q (w 0xa5e18d8031052d 0x18aa18dc5230c4d 0x209a4cfc2210c26 0x9841d348278be2) (w 0x6cc32549a184ca 0x196442541b18362 0x1a44364853c9347 0x1a4435f453d8a3a)) (q (w 0xf3a4d2c3610d7f 0x12ca4d3c6070566 0x8d443e49a98a42 0xc6a4d5c65d04aa) (w 0x63c318431b8a3a 0x14d413d8676831f 0xc0c45d8626935b 0x11c26a45358a6a)))) (q (q (q (w 0x6cc0d789069177 0x241e25284b2835f 0xea41d6827b0725 0xccc26849af9342) (w 0x8dc3984333865a 0x8e443149b18472 0x11445d49b38bd6 0x17ac11c88b09177)) (q (w 0x148c28f8644936b 0x26e618784b0936f 0x255a4ddc2b309bd 0x14744d449578bee) (w 0x26f601a82689353 0x3c00a80130d79 0x63e0c8818e937f 0x19da4e0c44107a1))) (q (q (w 0x9aa33bc303060e 0xc1c40f49c3802a 0x25c443e49c58606 0x1b2c29d49718cba) (w 0x27260cb89c78d36 0x121a36ac6d50ac9 0x5a427049cb8822 0x77443e49cd8ade)) (q (w 0x26ae32e86051356 0x5400780130dad 0x23044ad47df8fbe 0x209c2f881eb018e) (w 0x182c15a83d492b7 0x192c2d28648939f 0x7740eb81708b4b 0x36443141718cba))))) (q (q (q (q (w 0xf3a324c5f1046e 0xe644d3464b8b6a 0x187431c49a787ba 0xedc13882c48c3b) (w 0x274e00989bc93a3 0x275622684450d35 0x275e22684450d71 0x195a4c6c3911319)) (q (w 0xcd41c0433f867e 0x7740eb818a93b3 0x27761ad848893b7 0x22fe4bc821d117d) (w 0x277e06c80db002d 0x270e15782b51385 0x189a4f0c28705cd 0x31c4ef49e38c22))) (q (q (w 0x25ce4b981f893bf 0x1ac143837505bd 0x27961d0826c850f 0x7660ec80810139) (w 0x12224f3c9a10f1d 0x1240f243338666 0xcac19384d08093 0x22fa199c33303cb)) (q (w 0x11ac1e748bf8bb6 0x195c2ab84d293d3 0x17dc315860d0b52 0x27b6225848693d7) (w 0x10ee21f82f10875 0x113c3af86030edd 0x9403e443f8896 0x134a4f7c09d013e)))) (q (q (q (w 0x17ec4a149f1924e 0xc7c08e807c9287 0x26c04f819d005a 0x4761f68878805b) (w 0x2fc4f9c0670d75 0x27ca4fac0f701f6 0x21fc07b80fb017a 0x1b406780fc93e7)) (q (w 0xfb43aa89f513ef 0x5bc0c3887a93eb 0x1aec0f782030c12 0x247407d81ff00ce) (w 0x188c4fa81f113e6 0x258412b418787da 0x61c3b689618cc6 0x13435d41878ed2))) (q (q (w 0x27d622083c093e7 0x95a4fcc5410c6d 0x181412249fb847e 0x27f64ed825a848b) (w 0x25824ffc257045e 0x9dc45f4a018ed2 0x280e06580f6917f 0x3ea502c609126d)) (q (w 0x135a503c47d106e 0x282e2ac8a09924e 0x23f632f895f11f9 0x7fa506c2a11415) (w 0x28343b28a0f82da 0x32435d88fd0ede 0x17e44348717017a 0x2bc07d83e30ebe)))))) (q (q (q (q (q (w 0x1d6c500876d0ed2 0x1dac50380f3030e 0x61c3ad876b0a0a 0x23a44928716940f) (w 0x1da412b894d0eaa 0x15ac0b849258cca 0x86410141718c02 0x1da433289db04ae)) (q (w 0x24943af4a0d8c0a 0x281c07d83e3106e 0x2496500876d08fa 0x87448489550e2d) (w 0x1ca4aac2570ed2 0x94c09b804b011e 0x12c35d408f925a 0x48407f8137004a))) (q (q (w 0x1d544748717024a 0x6fc0ff404b811e 0x242409b8717091a 0x124c247804b043a) (w 0x24943b480f112aa 0x12e0c38a010eda 0x1c5c05e896b0d75 0x2494500876d10d2)) (q (w 0x12c07b80af123a 0x1a5446686ba8097 0xbfc101818d03de 0x13415087650c12) (w 0x92412381ff0782 0x251449180e901ce 0x1d9c3ab87470ed2 0x1cd422c838f0bfa)))) (q (q (q (w 0x1db40c3875b0096 0x27ca025c9251402 0x80c0ff808f83de 0x182c1f180e7923a) (w 0x87412b40e9924a 0x3a43af412187b6 0x150c2ce404b8096 0x1dac506825a81d3)) (q (w 0x197c0c3875b0a0a 0x2dc1518884848f 0x267c16385330162 0xd743dc88690836) (w 0x8dc37181ad0e2e 0x1d1c3b488a10456 0xd762ee87670eae 0x1c5c30281bd0919))) (q (q (w 0x1da41ae875511f6 0x197c12d81c5071e 0x1dac3ad865f04ae 0x1db40c3825b141a) (w 0x197c49280551402 0x6f6025876f048e 0xe1419a83390c95 0xc4c12d8a0d012e)) (q (w 0x180c232849f0936 0x197c0de875f07c6 0x24940c3804b0ede 0x3dc4b587988097) (w 0x12c41b875d124a 0x25ac07d404b88fa 0x3e204bc0f70f32 0x1daa0c3c205009a))))) (q (q (q (q (w 0x1d6a0dec76309f6 0x59c0ff424786b6 0x182c07380fa86bb 0xe1605780f681cf) (w 0x39c3af838f0752 0x12c3b084110bca 0x912232c0970eba 0x39c46982458cb2)) (q (w 0x13740b7448f8ed2 0x232a249c0530382 0x19844ff45e58cb2 0x123c452876b0c97) (w 0x1d843b484650eda 0xd6424444658096 0x1a5443c875a8d2b 0x123c48c86610ed6))) (q (q (w 0x2474047448f8ed2 0x23e41f81ff01f6 0x123c3b689cb11a6 0x1d8423286e301ce) (w 0x25e04b875d0096 0x4ba073c06901f9 0x1cd4371816f0102 0x80c09c81410c12)) (q (w 0x2f405480ab0e2e 0x24740ff804d0d76 0x1d8404b80fb01ee 0x32409240978096) (w 0x119643583d48157 0x9b2247c35f0b15 0xd7c245476780ce 0x25c50187548f33)))) (q (q (q (w 0x20de19e82be8f73 0x1342442c06301f5 0x1aea14fc55b053e 0x228607b80cf017e) (w 0x23360a086e3110a 0x23a63ad84f70ec9 0x18c03382470dc5 0x2fc07b424781f6)) (q (w 0x122c12388a091f7 0x1ee438b88cd0826 0x1d8404b87550eba 0x8e40fc42478096) (w 0x91c2f880d30b82 0x1d540fe80970eaa 0x34c43147b9812e 0x1d5412385f11143))) (q (q (w 0x61c4de48cd812e 0xecc2e6839d03f6 0xf6c3b749259066 0x7e4203821d0c0a) (w 0x34c2df85c11066 0x25c3aa82470be2 0x1d52496c7b90eda 0x20943b749558a2e)) (q (w 0x174c10e808f104b 0x2492047c7b90eda 0x17c449680d3080e 0x25e04b8755048e) (w 0x23e04b808f1199 0x1c5a04bc06d01e5 0x1044209876d10ce 0x1d8404783eb0eba))))))) (q (q (q (q (q (q (w 0x19c07942478096 0x132e26586568f73 0x7ec460c8c102b1 0x169c46f8716919b) (w 0x234c03786e31262 0x1aec0f5851701e6 0x1d8404783e50f72 0x91e12380970096)) (q (w 0x2bc06588db0e2d 0x175c0258761048e 0xf943af83eb0eba 0x2bc1dd4247811e) (w 0x6fc304816e91b7 0x236e2eb88da924b 0xf943af83eb0eba 0x25ae3048202925b))) (q (q (w 0x1db44f9c23f0e2d 0x1dbc1dd83db0172 0x5bc43d883f043a 0x1aec0f787550bae) (w 0x1aec0f7896b03fe 0xf943af892d0f72 0x24b404b83eb0eba 0x24b62a6863e812f)) (q (w 0x94c3b4896712fd 0x7840cf863e92cf 0x80c43d896b8b8e 0x95c330825303fe) (w 0x27fc2dc820293ff 0x25424ffc23f12ce 0x18fc3b2852d09e2 0x27fc2d885bb0c12)))) (q (q (q (w 0x19640e2876b0ede 0x8fc12b82530cc2 0x1044209876d0e2e 0x1d741238097080e) (w 0x23c025876107d6 0x78404a80f2812f 0x80a04ac125033a 0xfbc305896712d6)) (q (w 0x8fc1298095019a 0x16044b2823f0aaa 0xae4043813683c3 0xf6439a87650576) (w 0x1624220844f0ab2 0x17340f6897f090a 0x182c0ff820310f6 0x7143b783ef0a0a))) (q (q (w 0x1da412b82530cb2 0x8fc3b0875b06b2 0x23c0f08433080e 0x1d920f0c04b012e) (w 0x7140ed82ff11fe 0x25743b242478ed2 0x14143b4823d05fe 0x21ee0ff815b0bf2)) (q (w 0x91c37181410d29 0x14141ac887b04a6 0x91c32c876e848f 0x1a540a086e31232) (w 0x18144bb42478ed2 0x91c22088d310f7 0x94a123c3df0ebe 0x62c04388ff83b6))))) (q (q (q (q (w 0x4dc0df834112c6 0x17943b7844f0e6a 0x11041ec80530926 0x17340f684850ed2) (w 0xfbc30581ff0406 0x91c3ae841306b2 0x78438b87610eb6 0x7860258097011e)) (q (w 0x91e09c844f0d29 0xbc40d380691151 0x7bc41482530d76 0x182417f820303b6) (w 0x1440df808302de 0x1cd409b813303fe 0x11040a081390dc6 0x44420b84850916))) (q (q (w 0x1d6c1ac85810ed2 0x1d840f0876d012e 0x171c26541db8096 0x95c101897f0cce) (w 0x5bc246860904a6 0x4cc02881bf0202 0xd060ff8769026e 0x173432b849307b1)) (q (w 0x1d7c101876f0b8e 0x1cd4225843f089e 0x7fc3b084410682 0x1d841ac8581090a) (w 0x7840ed87170096 0x12121a0c0970eb6 0x254129443f8896 0x1d9417f81690476)))) (q (q (q (w 0x3cc02a82c70542 0x3343af876903fe 0x101c208875d07be 0xd642c0808f0682) (w 0x76c38b804b0ec2 0x1d6c28281e10eda 0x1da43254095812e 0x1c5c20b848483b7)) (q (w 0x1db43b4891703c3 0x77c12d434183b6 0xd041ad86e30997 0x25c3ad80950ed6) (w 0x7e21a0c04b0ec2 0x22ac12948298be2 0x1dbc30785d3082e 0x77c330876d0cba))) (q (q (w 0x1aea454c35b0dc6 0x7fc101816703de 0x1a43b48253091a 0x22a438b80cd01e6) (w 0x22a61ad86e303be 0x22ae0ee823b04a5 0x1dac455876905fd 0xa8447180f29157)) (q (w 0x334455876509ee 0x22a40f0876b1152 0x1d7c1a086610eda 0x1d6c04a876b07de) (w 0x12c3b0808f012e 0x56c487892a83c3 0xa8427b85f903fe 0x78430487650683)))))) (q (q (q (q (q (w 0x25e04b875b0ebe 0x7861ed821d04a5 0x104410181ed13b6 0x1da40edc1db0eda) (w 0x1dac1ef875d0c16 0x20fc0f689fc9153 0x1dba455c7690cba 0x1dac04b88ab1152)) (q (w 0x12c3b0808f012a 0x22a610e83da812f 0xf7c30581db0eb9 0x76e3b4864311a6) (w 0x1944455c5c7107d 0x1dbc471c6050cba 0x1dac04b844103b6 0x23c0258761012a))) (q (q (w 0x23e20883da8097 0x22a204ac5050ed5 0x17844534097882e 0x229e27f88be83b7) (w 0xf5245fc5fd040d 0x31c35d490f8732 0x8343aa491981b6 0x834324875492bb)) (q (w 0x21ba4b3c04b0dea 0x25a60b4857912d2 0x105c3ae89670e2d 0x4ec24349678822) (w 0x1bd4106895492d7 0x25fc12d49558096 0x16a44f8422d845a 0x13c44bbc5590c8a)))) (q (q (q (w 0x17d410186090eca 0x95c330876b03ce 0x8343aa89550ede 0x199a4f8c04b0dea) (w 0x95c12986e303be 0x25544f8847d0286 0x259c243804b0dea 0x23224aac9f10eda)) (q (w 0x8dc3b6871712ce 0x8343aa89550472 0x9524aac04b0dea 0x17ec47c419f833e) (w 0x259e1cc83b091f3 0x228a116c22d04ad 0x208632986511042 0x94a4f8c2770969))) (q (q (w 0x261c46949fd92fe 0x8343aa851711a7 0x83602586f512aa 0x1db42e985171049) (w 0xec2412c21d0472 0x1daa4aac3e70512 0x25340e286e31046 0x1d943b4825b11e2)) (q (w 0xd7435d48238c12 0x1d6c1f3895b104e 0x8343b085bf1046 0x145c3b787690456) (w 0x1db4412841b0eba 0x80411b87170472 0x8063b4822b03ce 0x1bb41da839d0d75))))) (q (q (q (q (w 0x17449048239232 0xa3c03e80a10dc6 0x1aec1ce83b904e2 0x7ec376849700ea) (w 0x1d8c1ae89191046 0x101c20d875d0ee6 0x1d843ad850507b6 0x1bd40f38717041a)) (q (w 0x1d8a02ec60f0096 0x80c2df89550ee6 0x12ec106876103ce 0x1d63b5876d0c1e) (w 0x17403a89090eb9 0x80433282510ed6 0x8744b2820d0ec2 0x1db411b8717046a))) (q (q (w 0x1dbc3b4822b0472 0x1d612b805d8a2e 0x664100c5550315 0x174458876904a6) (w 0x38c4a2435d92ca 0x2a406e81010e6a 0x16ec305821b0ebe 0x218c4b9835d03fa)) (q (w 0x259402586f503ce 0x1d7428b876f00ba 0x7fc02881368153 0x110422c873501bb) (w 0x1d7c3b285590c8a 0x19943b5860b0c12 0x17d4331876d0c1e 0x218c48c85170ede)))) (q (q (q (w 0x2594106876100ea 0x25740fe80a900ba 0x22da025c04b0dea 0x13a4259405d8482) (w 0x13ec4cb4075894a 0x4fc24540a98f36 0x10442ee89a0841b 0x7e40f589bc8437)) (q (w 0x2122120c3b903ea 0x22443c940b38166 0x125e09e88a486bb 0x22e22aac3e91065) (w 0x1b8e13082630a0a 0x15dc158c2b109bd 0x140425a47358c02 0x18042b5864c9047))) (q (q (w 0x99413188908c9b 0x209e2338652904b 0x20ce00a800f04bd 0x984131850b0589) (w 0x9840a788229093 0x55a411c5d904ce 0x8fc1e448b7834a 0x211630388449173)) (q (w 0x19642f3823f0c75 0x212603088489233 0x1e3a490c289076d 0x11dc32949458756) (w 0x10cc31f45718ae2 0xc5c1db49558bd2 0x10a41d9495b876a 0x24862f689208853))))))))) (q (q (q (q (q (q (q (q (w 0xe641ee85e90505 0x17a406688e08507 0x25761cc83df11c3 0x1e2a4cbc21b0f55) (w 0x179c4fc49a180ce 0x217e057885e93f3 0x27fe06982890765 0x1872419c0131065)) (q (w 0x1e8c419461d8a82 0x28061ce89209067 0x281e13082630589 0x194a499c5e71265) (w 0x154a506c3370672 0xe7c1e94a118352 0x344060825e9427 0x27fe1f589fe942b))) (q (q (w 0x1e5a50bc411074d 0xa244b34a198436 0x2516069894492cf 0x1b8c3d38541132d) (w 0x287628587569437 0x86c26085e70f55 0x131c45b84c0943f 0x1eba2dbc5b70b92)) (q (w 0x25122e4c4490a2e 0x22de1308265015e 0x3ea4a2c0c11401 0x25044614a0180ce) (w 0x28863ab820b0ee2 0x1e3c2eb83850755 0xe1613082651442 0x2886503805501f5)))) (q (q (q (w 0xbfa511c6e30f2d 0x69450f4a258f46 0x289e37187a6943f 0x289450f84c50a8a) (w 0x1e3c2fb879f0952 0x1e5c1f2878b07be 0xe142fc879307c6 0x28a42868a269453)) (q (w 0xf8c1f287970f16 0x17e42fb87930f3e 0x41c3cb4a27870a 0x1d5c3c586e31453) (w 0x28ae286850f0f4e 0x28b63cb81070ead 0x20d42a281690315 0x17b42b584c109c2))) (q (q (w 0xb0437183ef0f4e 0x28ac25486090f46 0x28be516847d070a 0x4cc50f85791169) (w 0x179c30c84c70cae 0x86c44f87ab0e36 0x28bc3c583eb0f1e 0x172422587710e72)) (q (w 0x182413287a3077a 0x28b41c28a2b0952 0x179c42045c98882 0x86c37187ab0f4e) (w 0xf7c1f2878f0f16 0x17241e04739870a 0x99413187390f26 0x28b45138a2b0952))))) (q (q (q (q (w 0x1e3c50d878a8b93 0x20943c983df07ca 0x1ce62e487af070a 0x1541d580af01e5) (w 0x9841328825940e 0x209245ac5d71083 0x1e2c2eb8825943a 0x1e5c1f483ed0f1e)) (q (w 0xe1413082650e72 0x286239cc4a90982 0x17b43c7838507c6 0x281e39c85e70f56) (w 0x1e5c1f688250f15 0x1e3c50387931136 0x98c39c85d10bda 0x1ebc1c2826104ca))) (q (q (w 0xd743cb45d18b92 0x99413183e907be 0x1ce645a878e86bb 0x139c287878b06ba) (w 0xe142e487af0ba2 0x175c27b884086bb 0x13440da82aa8b93 0x1a1437186b509aa)) (q (w 0xf1c1e0844b01d6 0x1413282e904c6 0x13dc0768267000e 0xf7c3cb87931122) (w 0x98c2e4878f07d2 0x181432b400584ca 0x155c174c619000f 0x13443d587af0882)))) (q (q (q (w 0x98c10d88910782 0x13022e4c26704ca 0x172c32886570b1a 0x181441f85c70b72) (w 0x22441e087af0882 0x13c43d3826504c6 0x1e4c3c785c909ce 0xfb41f283eb0f2e)) (q (w 0x289c1c280050f16 0x1d5a1aec35d0f3e 0x16363b883859046 0x11243d7856b1111) (w 0x1e7c1e086090882 0x1e9c13282630b93 0x249c4ab45d18bf2 0x17462e884eb04c6))) (q (q (w 0x3ea342c3df01ed 0x219c2c646b5809e 0x104c05787ab0e36 0x9944f383ab0436) (w 0x16363c785d504c2 0xd743cd85010ead 0xd741c2879a8e37 0x208e510878a870b)) (q (w 0x209606985f103f5 0x12d40a6893103f5 0x17541338261116e 0x1dc40f3835d0f36) (w 0x240a1aec71b070a 0x61c07c89bd059a 0x13c23241878c16 0x288a1c2c60b009a)))))) (q (q (q (q (q (w 0x141451044b587d2 0x12d41ae82890f16 0x12d61ae82890f16 0x1e6c2ed86230151) (w 0x182c47344b5896a 0x28844d08a148e37 0x1d5c28080f701f6 0x1e5c2e887929083)) (q (w 0x12d442083e907be 0x17e400285c88ba3 0xfa41ef87970f26 0xa243c5826504c6) (w 0x1e9c2e8879b06ba 0xa2441144b5896a 0x12d42e8879b06ba 0x1e6c144878b143a))) (q (q (w 0x26ca25ac35d0ba2 0x108c41945c981a6 0xf541da895b067a 0x182c1ef839907a6) (w 0x174625a87ab0bd2 0x98c44889610f2d 0x3ea411c2650f46 0xf7c2e88a15070a)) (q (w 0x12d43d588230f26 0x62c0cf884a8ba3 0x7fc0f681c112c6 0x18142f286590406) (w 0x17a43d185d10f5e 0x1ce40cfc4b50f56 0x18fa25ac78b143a 0x86c1d387ab080e)))) (q (q (q (w 0x15dc0d088330c3e 0x175c1308265144a 0x12f425f819f0f1e 0x86e1ae84b5050a) (w 0xf9442285cd030d 0xeac44880af0f26 0xd74130826504c6 0x1ebc0cf878f0bae)) (q (w 0x3e20c3c4b50436 0xacc166879310be 0x1e3c1ae82610596 0x16643d3421b833e) (w 0x1e2c14a86e30622 0x137c51281990436 0x12a4304819f030e 0x61e514835d097a))) (q (q (w 0x12a43d185691131 0x1e3c10d84e3132e 0x1e5c0c384a9033e 0x265a10dc609020e) (w 0x1e3c10d82950ace 0x61c1ae84a9033e 0x61e3ab81070f2e 0xd740c3828d0969)) (q (w 0x1416b878a830f 0x17dc1ae80f701e6 0x98413283ab015e 0x160cf878f0bae) (w 0x12d20c3c1870f3e 0x61c002879f0a1e 0x1e6c0cf858c800b 0xfb407b4005800a))))) (q (q (q (q (w 0x9944c580050f2e 0x67c3c785d704c2 0x68c0ab4005896a 0x1442486f8830f) (w 0x2fc06786c4833f 0xf4c15d89e48347 0x1b1210dc60707a2 0x137a131c0bd0192)) (q (w 0x182444b42cb8c02 0xc4601a8156859b 0x134426a81b502c5 0xb1c077848886bb) (w 0xa7e279829e81df 0x12d611f86610791 0x3c00980150db5 0x17b44b344bf8e16))) (q (q (w 0x180c1cf89e889e7 0x163606083b68acf 0x12222e8c3eb01f9 0xf62371c35b027a) (w 0x1ce604382b9068a 0xfba071c0e30789 0x1d5e07980f700de 0xa443c5c54f0991)) (q (w 0x70c1a3857c8523 0xd1e19382a88387 0xee22bec0cf0dd9 0x34c0fc821d0976) (w 0x182c48744bb8be2 0x1e3e49881f88ddb 0x101c20b85550e9d 0x1c54484874b07b6)))) (q (q (q (w 0x16fc4d982370ea2 0x7e410e86050ea6 0x24423a8c1e70b62 0x175c1dd475382d2) (w 0x1c543a584130777 0x169c3a680af01a6 0x79c2d8860b0ea2 0x41c3a7820f0de6)) (q (w 0x104c47246f38e8e 0x1bce37981fc8e2b 0x15a23a5c44f11c9 0xf74490456982a2) (w 0x12a44dd474d8732 0x1d4618582c28e9f 0x19123cbc5c507b1 0x1d1a3cfc60f0892))) (q (q (w 0x4ec4f647478416 0xfb61f684a08f47 0xc8619081ab0aa1 0x121a250c21d04a9) (w 0x18243a945518892 0x1e9e27589568ea7 0x151a3d5c3e51089 0xc742a94547847e)) (q (w 0x1bcc3a387488aa7 0x1600286f88de7 0x68a0a5c2670295 0xf7427941a381a6) (w 0x1be61f5894489e7 0x1722a3c6610a8d 0x179c30e405d8bde 0x13a627488708c3b))))))) (q (q (q (q (q (q (w 0x26b229fc51d0a7d 0x178433b47478bba 0x168e2d188bc8cef 0x25320fbc5eb03ed) (w 0x1ea405447498cba 0x9062f882408153 0x1ce23d4c60912d1 0x176c29a47398c0e)) (q (w 0x17762ee89c48a6b 0x27aa410c6051041 0xbb41c448238ba6 0x17ec27443898716) (w 0x13a62fe879e8717 0x19da3a3c4190e8d 0xc1429a4677860a 0x177620c85dc8a6b))) (q (q (w 0x1e7e27c85010fe9 0x1fd6204840f05d5 0x23a2419c01513a5 0xc8409246f18de2) (w 0x1ade35b86ca8643 0x134218cc3190791 0x212625288418542 0xf04161838d129d)) (q (w 0x217e3fc89be9097 0xea2438c6591171 0x58a2d0c5ad0b42 0x145c40b403b8076) (w 0x3841e241638f0e 0xf16280876e81c3 0x37e008800b01bd 0x106620c88af074d)))) (q (q (q (w 0x1bcc33486790175 0x39e06780e68cd3 0x34c2f888c11049 0x225e0a0848a9113) (w 0x1f9244cc41706b6 0x1d12457c44f0896 0x22be457873d0892 0x121a45ac5790cad)) (q (w 0x223c3b948b7915e 0x22e606980f6911f 0x1b8637081410e25 0x1b8409c813d0dbd) (w 0xebc2a984c08dbf 0x3c00a86e6875f 0x14fa2a9c6eb0026 0x1b862c285890322))) (q (q (w 0x2402373c04f07a1 0x12a375c6070566 0x115442b48bd820e 0x1582460c6f308a2) (w 0x1bcc00445618de6 0xe4e37983928013 0x19ba33ac6f30ce9 0x1bcc34b466f8de6)) (q (w 0x1a6637986988d2f 0x5fa336c6f30cd9 0x1bcc4d7417f8de6 0x85e379821691cb) (w 0x1d3a379c6f310ad 0x6642cc474f8a1e 0xd642c44199834a 0x3c00986fa90af))))) (q (q (q (q (w 0xbaa473c7ed002a 0xd0c25f48e98cea 0x19642f2897b07f2 0x17ac4d18839063a) (w 0xf4a480c6050472 0x15042ce490f8c16 0x18fc387491186f6 0xc624a2c4070822)) (q (w 0x25bc0254317862e 0x17d42fb88068633 0x255e37380f4929f 0x258610d82bf07a1) (w 0x157c32283290b09 0x26004868092cf 0x1ae2340c0a50cd1 0xeca4b4c4470886))) (q (q (w 0xa2e14580d107d6 0x38e2fe845901c5 0x16524b7c20b0ed1 0x265e292852706f6) (w 0x149429585e70c71 0x10441e4880c9343 0x22fa4d1c525080e 0x143427049ad8892)) (q (w 0x83c450870a935f 0x41c3f648a18be2 0x1ae435882a89377 0x32c434872c937b) (w 0x17ac31c49bf815e 0x1f3a31cc5250a56 0x1e0a4dfc0d3137e 0x77c33849c592de)))) (q (q (q (w 0x149417c82f30a4e 0x1e660a187988ce3 0x1da24e9c20f097d 0x17b426049e5841e) (w 0x279e29485250512 0x122a338c1070ce1 0x1cb44f4c1410826 0xbf417982f911ce)) (q (w 0x50c24549eb8f9e 0x8dc25f89a313db 0x239c3e789eb10e6 0x265c4f382d105a6) (w 0x165418883490ce2 0x149c0c284c10986 0x154c3b485290a4a 0xbcc17e82f903be))) (q (q (w 0x12fe105878285a7 0xd6c4f58257046e 0xbf417982f911ce 0x1cb420b88968b2b) (w 0x62445086490232 0x19c61ad820b0f06 0xbe417988e70b2a 0x144c3de810705fa)) (q (w 0x77c2a9876905a6 0xb4e17982fd05f2 0x165614486710f79 0x10441d680af10c5) (w 0x9c418885950f9e 0x239c40684c10986 0x1994330859304a2 0x14a4292818505a6)))))) (q (q (q (q (q (w 0xbe40ef85530ed2 0x12fa169c2f305fa 0xb4e3b482d30bde 0x20fc2a9c63f0ccd) (w 0x22840f385a70872 0x83c3c1870b0bde 0x14ac12881070416 0x1da429282fd05e6)) (q (w 0x193a2c9c7f905a6 0x48440885958c0a 0x1f3c293852b0822 0x8fc21c86368ccb) (w 0x199440689a10bce 0xbf4179852b08fa 0x14ac2ca46658a4a 0x19944dd45278a4e))) (q (q (w 0x16562c987690ff2 0x1da44d08239097d 0x162423f8120897f 0x15642fb84f50c8a) (w 0x14641d741218c1e 0xd2424f849d07ce 0x61432285890882 0x183c40485ed0a52)) (q (w 0x48447343af901a 0x156425f880d075e 0x17dc2ca85271022 0xbf417c82f3038a) (w 0xb4c40484f5099a 0x4862c987690ff2 0x1e0a169c5330de5 0x1da403a814f0a2e)))) (q (q (q (w 0x175432c880d0a5e 0x149c32e88090242 0x7fc1c2816e80eb 0x53e07d84cd0312) (w 0x9dc2f189870f05 0xf7c1f287cf0f7a 0x4843b484a5029e 0xbf43ef876913a6)) (q (w 0x20320a7c2f305f2 0x79c4da81fb137e 0x242425d87ce83f7 0xd447a821d0232) (w 0x169c39681fb02b2 0x79c10185b10b7e 0x4842558189030a 0x274c0a780751022))) (q (q (w 0x1da417e82f905e6 0xf9407d4075938a 0x53e06880fc8243 0x18e20c2c6010c9d) (w 0x46640681890232 0x62626183110981 0x20020fdc6010bc9 0x25bc3c18075126a)) (q (w 0x17ac21c863e80eb 0x14ac40681190cc6 0x46629282fd05e6 0x12ca179c1e71111) (w 0xb9217cc193032e 0x19d435942fd80de 0xbf61f282fc870b 0x5ba1d7c3e901ed))))) (q (q (q (q (w 0x1574379404d809a 0x1276307862887cf 0x121224fc4170e59 0x14661ac84bf8892) (w 0x1c2a292c0cd01ed 0x1044453452793ca 0x14ae22483408a53 0x87411b849f07b5)) (q (w 0xd8e35f8362893f 0x5860b082a70f4d 0x121c244840b1301 0x184c10f86288abb) (w 0x10661c78418843f 0xac1d945938ba6 0x178e0ad84d68b2b 0x4622f2c8bd0fd9))) (q (q (w 0x17ac11c85c90b4e 0x4660f385270c46 0x179403a849f04a5 0x23e42d484d280eb) (w 0x1d4406449f8ab2 0x1d64e288110232 0x1d603a85171389 0x1c6a08cc2771079)) (q (w 0xcbc2c4452787be 0x11c34045e5864e 0xd1e1c283468c53 0xe1602881bf02dd) (w 0x18e613d89b9074d 0x201a332c5170e65 0x19c628b81fd0c12 0x95a35fc9351009)))) (q (q (q (w 0x198c0fb470b8cbe 0x83c025471b8472 0x18fc30686448e5b 0x1e0e11c82528ed3) (w 0x9623dec60d11f1 0x8dc38547cf838a 0x1c2e39387e70ffe 0x162c0e4818f042d)) (q (w 0x1fb64d987fc842f 0x1e223fcc101025d 0x6dc1254801907e 0x202642389230426) (w 0x8ee4b8823b10f9 0x1154307841905d5 0xc9c244480d88a2 0x5b405f86fa9023))) (q (q (w 0x218c304820512e6 0x8dc32a420583ce 0x219a41ec0cb0cab 0x17bc43148678196) (w 0x1c2c065823710e7 0x23f438c470b8cca 0x1d4385877b0f12 0xa940af86f28e17)) (q (w 0x2226433873290fb 0x1da43c8832f1379 0x56433081a50e1a 0x144da80d503ee) (w 0x1bbc4d885eb0956 0x11c20386f70e1e 0x228620984110812 0x1bdc38789010e21)))))))) (q (q (q (q (q (q (q (w 0x7dc41e8730914f 0x20e439941f79362 0x169a47ac83d0e62 0x25be332890183ce) (w 0x1df438c86191231 0x16ec10149198f12 0x5640d2863f12e3 0x17ac11c89b512e6)) (q (w 0x20f4392841b0fe2 0x79c3968703080e 0x268625583bb132f 0x214442e87bd0fdd) (w 0x1ef641c87f30472 0x1ef433089770fdd 0x20e43f982050fd2 0x101c20d87f10472))) (q (q (w 0x17bc2d387250bf2 0x1f9c1dd820583ce 0x1cb43bd87031342 0x69419787688f7b) (w 0x25cc3c88159137a 0x17ac4da81e70e5e 0x20f40fb87310cc2 0x12ac00289b11142)) (q (w 0x10442078409080e 0x56602389b70826 0x1e143c885e51379 0x94c12b81c50cc2) (w 0x5643c38719047e 0xf044db8277008e 0x17e42eb881d0756 0x10243968005071e)))) (q (q (q (w 0x1ef42098411081e 0x23d44534159820e 0x1c6432c89fa834b 0x7de0d287870f12) (w 0x101c208841302b2 0x12ac08387bd0e5a 0x1b742c541598776 0xb8c16e80650692)) (q (w 0x5b427142e38e1a 0x1c1c36ec6090bcb 0x12e417186fd1256 0x25142968541096e) (w 0x3544da86db1036 0x1c3c37785ef0186 0xef41d1870507e2 0x104420989b1071e))) (q (q (w 0x35641e87268187 0x161419785591379 0x1c7c03382e10692 0x1b7439442e38536) (w 0x12e439782e31256 0x18fc330852d096e 0x2fc00b881b10ba 0x219c4d989b512e6)) (q (w 0xb8e2f5829b03ce 0xb8c2f789010e61 0xa6c02380c301aa 0xeac1e089b704e2) (w 0xe3c2fc85d7103a 0x1024203872d000a 0x104420989b1081e 0x229c2f7896e8187))))) (q (q (q (q (w 0x56439680c3034a 0x1ef42098411080e 0x5cc24f40c3820e 0x80c304877f12a2) (w 0x1e244b8863f0a5a 0x8020b9c5e71062 0x171c0f6863f0a9a 0x95c330878502e6)) (q (w 0x1df438c85e7047e 0x104420980c30f0e 0x41c3de85f9080e 0x30e1dd807502b2) (w 0x56629185210b5d 0x20f20b9c8890e21 0x8064d8873110e6 0xb8e193832f0b09))) (q (q (w 0x41c3818205132d 0x24c443142058e5a 0x26cc3f883db043a 0x30c0578205020e) (w 0x185c4ca420583e2 0xcbc30a82ea8757 0x80a1f8c5a50c8e 0x1dea25bc5bb0b8e)) (q (w 0x81610281070416 0x231c05b81390011 0x1bda25cc0a5000a 0x4a424446dd9366) (w 0x191a3b4c3f1064e 0x1fd23c8c6170426 0x1da64db840f0ed2 0x3ac19786890fe9)))) (q (q (q (w 0x1430b83ab0c8a 0x22a30bc047136e 0x1a2c12581450362 0x122433986830d4a) (w 0xfc4193833101d6 0x26dc00287f50ed2 0x92e30b840f008e 0x1b743ab89b30dc9)) (q (w 0x1e1c100870e8663 0x6c40da81788403 0xaa4267817887e3 0x1a5c19886e3039a) (w 0x26dc23e85a507e2 0x1a5c0e6808887e3 0xfc412481290256 0x1434d86930d5e))) (q (q (w 0x2042094c047136e 0x8041988129027a 0x185c125868901d6 0x2634203840f0822) (w 0x8c00f8021074e 0x2bc05286690036 0x11c10580c30972 0x81423e881d0782)) (q (w 0x17e41de85d70746 0x7e3968005071e 0x14342b584a90595 0xa8434d814a8043) (w 0x23f43934129853a 0x1dea095c0750fce 0x82c08387f30a2e 0x20e43f8414b803e)))))) (q (q (q (q (q (w 0x5ca0e6c7f30ef6 0x80448c81739072 0x1cb420384110826 0x30c057814b003e) (w 0x199438c42018416 0xf040118628840b 0x17e42eb881d074e 0x1e22125c005071e)) (q (w 0x11c25c429d9366 0xe3c2fc881d0782 0x30c100824b8496 0x8060a5872d0416) (w 0x7de203841303ed 0x92a198c29d102d 0x52c00f872d03ee 0x82c06182010956))) (q (q (w 0x7c208824a803f 0x1cb40a5820b0186 0x30e028816e803f 0x171c2b9856b10de) (w 0x4dc30286510ca6 0x61e01781868297 0x26ba095c12b0ffd 0x7de30084a90ad6)) (q (w 0xb12100c6050ca1 0x802125c2a300b2 0x26d43bd42018cba 0x21ec3c442a38fe2) (w 0x104c0b1817307e3 0x7c220872d0892 0x1cfa0b9c4070416 0x1fcc37d845901ba)))) (q (q (q (w 0x1dec4d98839017e 0x101c0b987030fe2 0x82c00f84410e5a 0x1dec2be83bb020e) (w 0x82c39687030fce 0x5cc1dd40dd820e 0x12e6028892482e7 0x41c06e81e70ef5)) (q (w 0x130206ec1730416 0x26cc3bd41738b86 0x82c08384cf8fe2 0xfc22b9c0dd015e) (w 0x15cc22481631366 0x7c22080dd015e 0x143426040dd8416 0x15f62a681568ae7))) (q (q (w 0x62a2b9c4a90ae5 0x1d4445418b80ea 0xbfe03a82fe8c2f 0x221a118c0750461) (w 0x1d4115462980ea 0x123603a848c8457 0x258a332c0751299 0x1d4007466980ea)) (q (w 0x19ce03a8860801f 0x4a341c07512fd 0x1d400a401380ea 0x1a5e03a88f0802b) (w 0x1d2237dc07513b5 0x1d4325474980ea 0x91603a82448c97 0x270a3b4c075122d))))) (q (q (q (q (w 0x1d44fe47bd80ea 0x8b603a822c8feb 0x20ca408c07511f9 0x188c06e407580ea) (w 0x202e18d880a9037 0x1e12419c0f30e21 0x95c28b88398cba 0x51c0bc80551066)) (q (w 0x8a40bd818f0326 0x1abc359869f0d1e 0x1434083c70552 0x8742248447015e) (w 0x5e4020808a828f 0x5140c7819300ae 0x19ec350868b0452 0x51c00180bb0cfa))) (q (q (w 0x18c43098115042e 0xc2c18684190916 0x1cb41c7830304e6 0xe9400f844b0416) (w 0x1062fc85d70046 0xfbc33880f70ded 0x202c020827f0582 0xe8c1d2802301ba)) (q (w 0x1410585d7077a 0x11f4057881b0e5a 0x7c2218449088e 0x15e2eb8a168083) (w 0x1061c7804101ba 0x41c3bd89350fd1 0x26ac2d387328117 0x82c045414583ce)))) (q (q (q (w 0x17bc44a40418082 0x5643fb862f03c6 0x22e28e85230f02 0x189c31582270a75) (w 0x1b2445d88b30b52 0x19d449d82a100b2 0x51e175827f0d22 0xc2c24581150c61)) (q (w 0x1405881470606 0x7c22184470e5a 0xe3c02b80230822 0x2ea0a3c5f90bae) (w 0x9fc33f893b014a 0x566011800505d6 0x1ffc40a85ef0289 0x52a0a2c5170e22))) (q (q (w 0x1cdc3c487850cba 0xc0c1858217028a 0x15c045814702b2 0x175c1c780dd0822) (w 0x1104105872d0bf2 0x111c2258041015e 0x10600f84430892 0x2424045c5170fe5)) (q (w 0x218c2d3821d0e4a 0x1f9c3bd85ef03ce 0x82c39681070e06 0x1fba020c041015e) (w 0x8dc43141459356 0x10406e41478e66 0x52e20883ba8083 0x79c43485a70e49))))))) (q (q (q (q (q (q (w 0x1c0c3f3877b0bde 0x1040a5820b0e5a 0x79c02e882082b3 0x1c2c38886ef0cbe) (w 0x204438c405d8256 0x564434805d0f12 0x7c220820b0e5a 0x94a02ec0410296)) (q (w 0x3c3ac412b838a 0x17602e80dc82b3 0x7fc10184b9026d 0x2404389817b83ce) (w 0x35620380d50bde 0x35606a88bd0e05 0x1d64129819d0155 0x3fc028848d0316))) (q (q (w 0x4cc09b81bf0202 0x1bdc38c873703fe 0x169a028c40701aa 0x21a402840ab8bde) (w 0x1104105872d0776 0x17422c84490082 0x2692020c0dd003e 0x1b92028c1c9038e)) (q (w 0x7d402ec6f70eae 0x2260bc8089029a 0x22201cc03f0072 0xe41e3803d0086) (w 0x1bcc245815d00a2 0x8741138115022e 0x11f40578005077a 0x71c338805c8073)))) (q (q (q (w 0x5f423e803f0372 0x1b4c15682eb0d4e 0xfe0ae80050d36 0x1e12021c22b04a5) (w 0x71402187890402 0xfc1e3803d02f2 0x14bc37981ad02ba 0x18c430684af0a6e)) (q (w 0x141de80390c56 0x19bc0b0899f015e 0x112c223844312d2 0xe62fc8441000a) (w 0x14bc4ba890d0c61 0x1dec3f98145007b 0xe8c01c803f820e 0x7c220872d0416))) (q (q (w 0x1d1c05b80b1015e 0xe3c1d3804103b6 0x5244c440398bae 0xe4307880d113a) (w 0x175c1c783a7133e 0x14105801f0bf2 0xe605880410e5a 0x20ca021c2f90451)) (q (w 0x181441140518a2e 0x5e402a80510f12 0x14dc43e86f3035e 0x184c0218631095e) (w 0xf1c4de84a50b5e 0x2ec00180a5014e 0x25a4175867b0d46 0x15c13e827704f6))))) (q (q (q (q (w 0xe3c22384490886 0x1410585f90bae 0x10400f84410e5a 0xfa021c039015e) (w 0x2bc00f84410416 0xfe02085d70086 0x12b405d80a70b5d 0x183c406889d0cfe)) (q (w 0xe3c1d3827d007e 0x82c00f85f90bae 0xe4020872d000a 0x20f439240398776) (w 0x1a7201fc7030ef6 0x22f401f40438cda 0xe420384110836 0x104255872d0416))) (q (q (w 0x7d40a689a88073 0xc6a01fc0cb046e 0x1e0401f872b0836 0x1cb42eb80390e12) (w 0xfc201cc0410416 0x1104224816311e6 0x2bc32c829c807f 0x112401f81630776)) (q (w 0xfe01c801f0416 0x41c01f88db099d 0xfc201fc0390416 0x11242098163034a) (w 0x1e1a028c4070882 0x22f40e6405787e2 0xe401f8051080e 0x7c10580410956)))) (q (q (q (w 0xcc475405d8e5a 0x26cc38d82a30f06 0x4dc26683848113 0x2243a186bf03fe) (w 0x257c33482568113 0x1e1c058c663014f 0x17422c80890ef6 0x1104105872d00a2)) (q (w 0xe402084ab003e 0x1b1a00fc03f080e 0x7c0254039802a 0xfe1158256803f) (w 0x562020c6130085 0xd72028c0150026 0x4c01c405d9176 0x70c09b4039801e))) (q (q (w 0x1bbc05c86f68113 0x180445a40b5816a 0x54009801681ab 0x18441fb40dd801e) (w 0x45e0f78758822b 0x1e3a0a2c6dd0e1d 0x1fc20a4c1e7046e 0x26cc39841599366)) (q (w 0x58618282c282bb 0x10a0b1c6fb04b1 0x5f60db8043832e 0x64e0c588a31309) (w 0xb4a0cec243123d 0x8fc38c41a58a62 0x150c14284c4835f 0x107c21680508373)))))) (q (q (q (q (w 0x71e150838a837f 0x72609b81c30cad 0x62a0e6c1c50b11 0x5cc31b42018102) (w 0x5ce2f3854b050a 0x25da10bc5fd1031 0xd6c4a542298bfa 0xa7611f883084f7)) (q (w 0x1864327834312f5 0xaa62ff88408547 0x4920abc1a102ad 0x131c260802f0c66) (w 0xa5411e83168343 0x130426180350622 0x12a42f385410a1a 0x19a44a38752855b))) (q (q (w 0x3240d042d384ae 0x138a0d0c5e7051a 0x5ae0c582b702d6 0x179c260857d098d) (w 0x3dc16b80f2860b 0xa340aa84c685af 0x55418b8294851b 0x1d41b3859c852b)) (q (w 0x130430d86fb050a 0x14043f340758986 0x82c025430d8ec2 0x6f63fd81bc8623) (w 0x1cba1a1c88d0eb5 0x1d21aec7170a0e 0x179c499861d0b86 0xf143ff40758a82)))) (q (q (q (w 0x1dbc2838814870b 0x19a42bc81fa874b 0x1df4280875483f7 0x1dd21e2c8f30777) (w 0x1d426184c1052a 0xf142f384a90a82 0xc4400f84e70746 0x1bd4283870c878b)) (q (w 0x1e14283875487e3 0x6f427382d287ef 0x165a169c01f078a 0x19a42a086fb0ade) (w 0x8bc11c83bb07ee 0xc4400f84e705a6 0x141c03a880285a7 0x8e43b284e70f3e))) (w 0x7c16987bb0efe 0x2d38622 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,548888),(3,140204511707358),(4,19948382936384840604368900),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,702641815212294172),(15,6980034645),(16,1148550411634647238),(22,8154397711225463095432),(28,1135026966690889852),(29,1324083581899038729),(30,448179029088841898906497097820),(31,17181352110),(32,309522188201282710365987504156),(33,32947139568993738032529436),(36,12027664488512367419431),(37,40),(38,126455515504777),(40,981897982156111924),(43,999898081779482676),(46,727944410248868925175312482327),(58,77380587593332633129001148),(59,7674750854955835465861),(68,1080995317645295775),(69,123157450047584),(71,572025878663045180),(74,131948442361896),(75,851250156950790173),(83,2097405),(84,138553766846531),(85,1031423832416821401),(88,2072801),(89,436895897662758937),(90,810733705034899477),(97,126455515504783),(106,1148555359436914863),(110,981897982155915292),(111,954862087519248519),(112,4353854987594685947923),(113,572004986935042073),(115,972877035583185029),(116,77380144830940816776732848),(119,257520848090832965900962045975),(129,1139531116677685405),(131,1843241),(138,4612109407376003186714),(139,810746348211044404),(140,35062686146501874832449572),(142,123708548259985),(144,118210990121096),(145,8117414171977157157004),(148,2150183035919168982243682177048642),(149,1540145),(162,684628515542695960),(163,9372044967269266079772),(164,12147990676),(165,563003285574426644),(167,972894627769155717),(171,103915929772164),(172,1008905832266432608),(174,815237304394154012),(176,3837341644433029382212),(177,140753663131834),(178,11953940565911115702276),(181,609136625549358429825502904455),(184,140203907670193),(185,77380587552798586611278025),(189,14899650719),(190,274855635860932423614562992156),(191,1769972931565568044),(194,1153061709118554343),(195,12080947341),(196,73753182904656193364852908),(197,12483674284),(199,563013731270139949),(201,77075957791451526288629917),(204,8892402627796626940069),(206,1139510222534189209),(207,4899495977),(208,42706581388693543860075093745976156293),(209,815235655193903188),(210,2535581007852476998544656895000622),(215,1139514621653581852),(216,572022030170726447),(220,8892375604549394178212),(222,16107995241),(223,9335065932723052249140),(225,131957436235919),(227,4685981958111746515017),(228,77078245480486929828659359),(230,797199263834374224),(236,8892267488468435869836),(237,454914145604223049),(240,96765547094108),(242,4353900032388126875727),(250,103366241058964),(251,1148550411634647206),(253,140204712976573),(254,2015413),(255,166),(256,837764099362398351),(258,85770363109404),(259,572025880072405054),(262,436899746758762521),(267,4685936917166730920009),(269,1040453574210543748),(271,563013732343963701),(273,4612235521361185251373),(276,4685981958661636603991),(277,12685058222),(278,17181155473),(280,103915996954781),(285,9445881518900375175325),(288,66498779337639292866560134),(290,2089213),(291,4685981954811332124701),(293,3837314620635906121735),(294,508960089911697440),(295,140204712845471),(303,80273342496835),(305,7822126636516986896468),(308,108311694327940),(309,109411205955716),(310,116008275722372),(311,124804368744580),(317,3837359656632179826705),(319,2150183033198643116711202311913476),(320,12027736550504854511622),(321,1139528917520589001),(323,7969916788280344584325),(325,990909029500002437),(326,73753035317191153861173381),(328,73752924623204365970473093),(330,5192923325413531524202608375275685),(331,125357748953229),(332,1026937276964839556),(334,1148557009576755357),(335,4353940564784773193801),(337,1153061709319946447),(340,4058752127208774099017),(341,13503584177088541343790),(342,633901773564576426993888329908),(344,74357719601440902302261449),(350,963883583378350214),(351,1035941177416278150),(357,9408911461862038323398),(358,9224471042172615540923),(361,9445872432525947347016),(363,110514140291220),(369,508966138500735047),(372,140204713033950),(373,15053020595190753755202),(375,112709740839044),(377,1026937825176789124),(378,113809252466820),(380,4280113054993776877613),(381,120406322233476),(382,70125630574459423940616337),(383,1892524),(386,76473118411324069168709764),(390,125359358812256),(392,53),(395,1153060606586691772),(396,1474712),(397,68727262240860),(400,72544293960510362747117716),(408,1143995677669294132),(409,35667149065323536439697440),(415,9408965512753544028359),(416,56631157776457),(417,131954817966152),(419,252564251418715710793019604996),(430,131951865176092),(433,2271892347914856037619194541916176),(450,139653278580841),(452,1080987069898621072),(453,572019281996062790),(457,262468981064678267941168398340),(466,139654083887209),(469,572022030170808351),(470,50583239688212),(471,123709353566356),(473,990910679573102740),(477,125356406022196),(481,51682885550102),(484,1153060608667254972),(488,122060287959238),(491,135802303979668),(493,69827377725500),(499,18777597050402363529304283675741339692),(502,9445818456959310438553),(504,131951596740632),(507,131953475788852),(514,76473561146694288360972484),(532,8302007727800557535380),(541,1135030266232471708),(543,436899747228942367),(557,2555846082063747991168796903096350),(560,122057536037009),(562,1108004270018969766),(564,65288635654557348558962718),(572,9371954918370892693659),(582,12685000861),(583,4169450606599229276177),(585,16040648871),(587,508960090515300369),(590,572025879938302012),(591,38387748713329811161595942),(592,17181311037),(595,9003042556542897651821),(602,1139543212715376797),(603,251),(605,527425932573040691432200855677),(607,572010485164728400),(610,1062977070777794724),(613,17181843601),(628,572025879535558743),(633,1031445275377049801),(651,2089141),(652,4685981954812607651913),(658,118761551274137),(659,122060220833945),(660,6678284360168126455881),(661,572013784035156041),(666,563007134804615245),(669,13429734148748914294828),(670,307042983687519092713074475052),(671,307042076661112988414421516332),(675,139104395829405),(676,633898146676441616215547707565),(680,572010485164728352),(681,5213208217245303090150053991121084),(682,8302025742199402438809),(686,1010196855158174857030877593632),(688,314470321470415540720478142508),(690,13503521126143398363182),(691,1148538315999994054),(692,9335097462319832539309),(696,1153061708514320543),(697,9003096605238333579460),(703,1144046262788145326),(710,73752444949314404688797843),(713,563017029469773901),(714,8117540287059636330629),(720,54432000286740),(721,68725651431484),(722,69826371108926),(723,1098977826827378841),(730,1153061708313116883),(731,8560320690527531335812),(734,7674750854955969683591),(740,139102516584601),(744,959377231817375880),(750,68725181653069),(753,6161744005855139651654),(754,9076843046387410583687),(779,623994323909329235074650570885),(782,9445872508951535780027),(788,623995533130310267332200071364),(796,35062686146509021792321613),(798,9408812373322977894598),(800,463922444504735766),(804,14295670941),(805,2072817),(806,9445881521099398504670),(809,140754603065566),(810,1026941673467519124),(818,17181843637),(820,16980091054),(821,4280081520999218257940),(824,12147736678),(825,77380587606836832189685934),(826,1842008532686258180),(827,468429892288651341),(833,12483698833),(834,118211795427476),(835,139104663273524),(836,3350807),(838,3252519),(840,14352044320389790793794),(841,14499618272979467206722),(842,508960090515644448),(843,17181352081),(844,1842030525603495980),(845,14942340130748496445506),(852,80273342496875),(854,3252549),(856,3252551),(858,118760611717255),(859,2990417),(860,14610298737421724516418),(861,80273342496808),(862,1026900988382969956),(864,900800198816596040),(865,7674552683927042113669),(866,954843394345042004),(867,1134987379439861884),(871,1143994578694602878),(872,1080944183911415920),(874,15053047628335000698926),(875,963850593599782998),(876,1035908187637710950),(877,684627416702812184),(879,711654512695975969),(880,20605326119329653072614739004164243522),(881,436900845800644625),(883,999917878961578119),(885,8523409192380991725769),(886,118761685950662),(888,15436677225),(889,262470492037476332793191841836),(892,1031441426146336915),(893,16174760113),(906,436900846605951005),(910,125357748199465),(918,25),(922,9408884439714182586569),(924,69823399128548118870745222),(925,711649014467035166),(932,17114734773),(933,572010485164269597),(934,1031442526463664276),(935,9076870067985376272585),(936,4021858626415561875526),(937,1071984270167023791),(939,8265105231900637823121),(940,810728206269186100),(947,7785431306752970793092),(948,17181843613),(953,563017031214735420),(965,73752924623204367514050724),(966,77380144857964065217847501),(968,572022030170824763),(970,633901773896676373164203933900),(971,1130538761300140230),(972,508960090381033489),(974,8486403092793753395252),(975,126459138875433),(976,8855473082259450224692),(977,436899747228540953),(978,1080989266974941236),(979,56631627399206),(980,140754603008175),(981,1040449725517078681),(982,15302295669),(984,1026930678283706420),(988,110511187460231),(990,8043748802220925706372),(999,17181409329),(1007,981902380337037398),(1014,1026920230775914596),(1018,12617990289),(1020,102815008792718),(1024,98967992909876),(1028,96114288695372572531335198),(1038,51682885672982),(1039,4612208495363965493316),(1042,959366238378950809),(1043,1153061708313141455),(1044,959370086871089300),(1045,9445872512251077689564),(1046,4353927054535982620742),(1047,8006697660041149349940),(1048,1148557009576755388),(1050,1148553160883421371),(1051,1035950523265114246),(1052,1157565304047271988),(1053,977365238222061640),(1054,1026941673467519129),(1055,2089138),(1057,1761458),(1058,1040450275608510665),(1059,572025880072536158),(1060,35667370430758769629257801),(1061,332152148205239737023341769194789487059014),(1062,689132662241525788),(1063,7379386762146062336052),(1065,9371635122109512581172),(1066,8855126288044705611828),(1067,4169459613798484222000),(1068,1098981675319402643),(1069,9224218816401005338781),(1071,1026940575633997924),(1073,134153036538004),(1074,74356907868128911886516256),(1075,139100368904345),(1077,1728678),(1078,9335052421375286984858),(1079,17114218662),(1080,1148557009039884445),(1082,14429864102),(1083,972888030699487377),(1084,118760745934993),(1087,972888030967963781),(1088,2271904730338006202848682145497134),(1089,4169432588350818648072),(1090,118757524643975),(1095,309520072839564499570345345060),(1096,572010484829143110),(1097,8560320698775009263749),(1099,436899746758762513),(1100,563003284634443793),(1101,572010484829167686),(1102,572025879938302044),(1103,436895898602479645),(1105,140204578291884),(1106,508960090515308561),(1107,684616420914790424),(1108,103912372674652),(1109,2089211),(1110,8412616116498780954676),(1111,1144031963700273247),(1112,134153036538020),(1115,9371909846632638414880),(1116,118761551470745),(1118,225),(1119,572025878461734974),(1120,2576128491667288936085707345477676),(1121,7969952822025031950489),(1122,4280081520999218651204),(1123,436900846605959197),(1124,436900847075696665),(1125,1153061709319946478),(1126,9003038028203050565764),(1127,463926292795432998),(1128,563017031214735452),(1129,1144013817664757800),(1130,9224480056518695886995),(1131,117108659953811),(1132,999898082852634654),(1134,436896998315434013),(1135,436900847075696657),(1136,9335025395928627650713),(1137,17114734814),(1138,2353021987840693798823959604543492),(1139,1008926177124515936),(1140,262470492037476332790507159556),(1142,609133602681335011797570863156),(1143,4353927054535982473286),(1147,77681158607051135160295560),(1148,572024230469492830),(1149,118759403757715),(1151,12617883793),(1153,118761685827731),(1154,454910297112084500),(1155,4280131071041889673252),(1157,1099003666021966005),(1159,122060287959250),(1160,633901773564580930594388123824),(1161,2015443),(1162,15503605935),(1165,9445881521098861633714),(1166,14496768133),(1168,8449581680390569533588),(1169,69827377741886),(1171,39),(1172,15503605926),(1173,463922444504809545),(1174,76473782561666368001245357),(1175,8818075149170713051206),(1178,1892533),(1179,135255433822343),(1180,35667149065321336745304102),(1182,896273505820680200),(1183,562996688168656916),(1184,211),(1185,572025879736934494),(1188,1067447680156934276),(1191,17047535735),(1193,14899601567),(1194,9335178530960543547549),(1195,8191327264454321799303),(1196,344406301240456781604946178421155097722960),(1197,9002984002601856114836),(1198,1139528917520195737),(1199,2097327),(1200,67103352950438944727679108),(1202,245),(1203,38387896309805347112812623),(1204,119687567288493311217205314),(1205,436900847075713049),(1206,73752444949314401467441285),(1212,56826191711672146827321412),(1214,130307430064260),(1216,123314603042287727034376258),(1217,4685896383670841393178),(1219,1761461),(1221,671100121857540164),(1222,522470889196527684),(1223,572010485097603104),(1224,1153061709319749847),(1225,1067415241476603984),(1228,563003285440167968),(1229,138546250604604),(1230,572025879736918076),(1231,563013731270221853),(1234,2271892346101135253292025345753104),(1235,1040453574143418569),(1238,572025878663061566),(1242,16980025508),(1243,69826908086366),(1248,118761685827679),(1251,2271899778577775274351287710793772),(1252,2271899778577775274351287710793789),(1253,563003286044188704),(1254,9076883579334148505775),(1255,972895731106521223),(1256,4949442797771027061301771655233544),(1258,122408425186410819356295234),(1259,119688342092277903713206338),(1260,8855446076609772716231),(1262,436900845800652817),(1263,959366236432547868),(1264,70125667467949770584162437),(1265,563013732344234075),(1268,436895898468065297),(1270,436899746758729745),(1271,62871669684270893469147278),(1272,35062686146509021792247844),(1273,139100904816668),(1274,1004367593928802374),(1275,972888032578576517),(1276,9445872513900143747292),(1279,8449599694788474871961),(1280,118760745934983),(1281,118759403790489),(1282,15503605895),(1284,531485236149411910),(1285,4686004481607642964038),(1286,140754602827983),(1287,1892487),(1288,1135039063399170237),(1289,1108007568822436055)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2740289,get4 s2740289 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2740289 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x130c26082390529 0x179c2548541055a 0x139c378876b0ec6 0xab611e82fe852b) (w 0x142c28284ff0529 0x7c1d182d30582 0x9c44c582d6852b 0x1cbc0d0c1a1060a)) (q (w 0x19841c787ef113e 0xb4e2eb81f10cc6 0x1d8444f81a10e2d 0xe3c0f882d30a0e) (w 0xd0c33185d709ce 0x1b420d0c661037a 0x21642e081e902d6 0x11c1a3416b8b4e))) (q (q (w 0x207424280a5016e 0x175c1c783a91122 0xd74023c4130892 0xe9433187ef02d6) (w 0xd0c14685690cb2 0x19840de85e70952 0x1ee435d40a589ce 0x11c38b80cb10b2)) (q (w 0x141c05240478ec2 0x6841fb828d008e 0xd0c33184e70952 0x6f42f38659074a) (w 0x141c40140478cc2 0x18d40c440a58eca 0x12a4023823d0472 0x6f41f885e7014a)))) (q (q (q (w 0x198400f84e7000a 0x142c04a4047852a 0x7c14a8661008e 0x1dac03a8762808f) (w 0x227c3f740958eb6 0x7c2738094816f 0x254330876a812b 0x7c27c84f109d6)) (q (w 0x24443b04095808e 0x1bec46e875b0ec6 0x8bc3b5801f09ce 0x13c427c809513e6) (w 0x1d54023801f09d6 0x7c27c80950472 0x2dc3c2416b808e 0x5ac33086630e5e))) (q (q (w 0x8fc11c801f09e2 0x256023838f012a 0x11c04a84f7003d 0x1d62898074808f) (w 0x5400780130d81 0x11e3968046812b 0x101205bc61d0df5 0x15b4158416b850a)) (q (w 0x68627789068313 0x7a62a584350c6d 0xf9a146c5790ea5 0x22400342958ab6) (w 0x1360dd804c8113 0x1baa0ddc0cd04c5 0x181c3a7426387c2 0x6e628981b88563))))) (q (q (q (q (w 0x2272169c5f5108d 0x18244e642d78ba6 0x6262888188860b 0xe4a0f4c5e703d1) (w 0x17fc424426584ca 0x2600280088687 0x64a111c5df0445 0x113c24b41938462)) (q (w 0xd1e2ff89388463 0x4a2130c26104fd 0x14740d2412984ce 0x99e2fd849e834b) (w 0x18aa13fc51f0529 0x178431c42958ba6 0xe4e2f088e486bb 0x25f201ec5d50079))) (q (q (w 0xee425e82410016 0x7e42e3863f0b9a 0x3640fa85eb0866 0x13b41a142418486) (w 0x4a629081288487 0xf211dc65d0475 0x9dc482403d89f6 0xe960ad83468687)) (q (w 0xd4e1a9805b11d1 0xf161b385750b35 0x16ec1f3c5c70411 0xb0c1a982c487e3) (w 0x8cc48543538a12 0x2e43ba42338bd6 0x13ac3b240b98e3e 0x1fa2202c79f0ec6)))) (q (q (q (w 0x1c1a20cc76109f2 0x1daa20dc6f509f2 0x201a216c4f109f2 0x1dfa22cc76f09f2) (w 0x1dfa24bc77d09d6 0x18da24fc78509e2 0x7ec41844ad8c36 0x224c01983b283f7)) (q (w 0x75433944af8526 0x5a40c544b984b2 0x131e0418136897b 0x114622883951305) (w 0xb12062c0c50eb1 0x5413444cf8536 0x56149828f0026 0x13b6211842f00a1))) (q (q (w 0xae018802b0135 0xc44018c8bd0ef5 0x26e03f809a89df 0x1e52288c6990da9) (w 0x11e409b45218846 0x186c4fc4479825e 0x117e22f864c8a47 0x12622b4c57b104d)) (q (w 0x83c381449986ca 0x3d41ce87668adb 0x3d61f5828b076a 0x3d2145c28b05e5) (w 0x69c4f740f5909a 0x2144f7456f813a 0x8f411786690d06 0x6be11c81ae810b)))))) (q (q (q (q (q (w 0xb9a117c8530661 0x2294372423d80de 0x23e42d5821685cf 0x1e142e4870c842f) (w 0x99e0ad82668663 0xa5a2bac0d30771 0x171447083b907d6 0x334190812512aa)) (q (w 0xa5e11f84330bd2 0xab410181ed0fe9 0x1b943bf82ad8c12 0x71c0a085c90643) (w 0x19640238623045e 0x9e444141c7814e 0x249c1a3427980b6 0x6dc2b2457b8892))) (q (q (w 0x23fc17f457d8c8a 0x166e2e4877e8b2f 0x1c640e3c1c70d29 0xc4419882970efa) (w 0x169e025820f0c96 0x34c3f681c702b9 0xc4419886230b4e 0x192c14b804b041e)) (q (w 0x71e43c86e482bb 0x50419045a7914a 0x1c6441782290b4e 0xcc4311822f0eea) (w 0xa5c025820f0622 0x192c05380470cb2 0x1c1a0aec5c902ba 0x31c36d8229140a)))) (q (q (q (w 0x1c344da803303e6 0x57418c88a7028a 0x12c10783110c46 0x1964117415d8c96) (w 0x11c3118449114e 0x29c107869503e7 0x12c32583110f0a 0x50415686e4852f)) (q (w 0x1cc2e38936855b 0xbfc2a6807912aa 0x10cc09280f3004a 0xab40d78719109a) (w 0x85c2cd8609052e 0x1e1410781f30582 0x29c32c822f0c96 0x188c023804b0622))) (q (q (w 0x1ce036814e804b 0x20bc37c8a010eb2 0x57402380250eea 0xc44025820f03e6) (w 0x7fa012c5c9014e 0x2814383807984ce 0x36c06381e70db6 0xc6445381450e1a)) (q (w 0x7cc3258623004a 0x29c188804b041e 0x942838330804b 0xc44025820f0c96) (w 0xb0c00e8164804b 0x1ab44b4401d858e 0x13dc3ba40a7803a 0x3442db40c78efe))))) (q (q (q (q (w 0x516429871081b7 0x39607282a70785 0x13ba070c39701c1 0x5620a7c02503e2) (w 0x1c0c0a7877b01a6 0x1d8410780250c46 0x1d82012c8bd004a 0x213407e414f8ada)) (q (w 0x137c2a4818a81fb 0x170c30f8621060a 0x19742b58171030a 0x57648983d282b3) (w 0x36e1d980db0761 0xf020b2c50910ad 0x5c60f283290b5a 0x6162dd85c110b5))) (q (q (w 0x1de20f2c41f0935 0x1b120f9c777008e 0x1262117c025008e 0x8fc042426788c6) (w 0x12a425e84e4810b 0x1d7c28087d8852f 0xcd400982be854f 0xab62d8882a8027)) (q (w 0x1dda0f2c45d03c9 0x18c2190c5d70bb2 0x11ea198c62d0b3e 0x10061e883d50802) (w 0x107e372806f0ee9 0x14e010805303ed 0x10ce2dc85cd12b5 0x10619880410c4d)))) (q (q (q (w 0x246a10bc449042d 0x66c0c588a30432 0x66e3d4825b04ae 0x69210cc1ed0df5) (w 0x267c315845d8c22 0x184c22e4463882e 0x11c4235805088bb 0x1de401281f288d7)) (q (w 0x586184816083e7 0x182c293883707a9 0x19aa238c3df0732 0xe4408a44998bae) (w 0xe460a089dc822b 0xafa24dc225002d 0x168c1d444bd866a 0x9cc298881e89df))) (q (q (w 0x134c02484d08a13 0x1526208803c8093 0x189a2b6c40b13c5 0x83c36d44a7894e) (w 0x13be2eb84ee8b37 0xa522cfc5310c4d 0x9ac1ec45a3880e 0x182c1ea45a784da)) (q (w 0x176630583d88b6f 0x138c26f81c10afd 0x138e30788d08383 0x1ac4024457f8822) (w 0xc443ac45df8d72 0x1aea309c9870bf7 0x1aea30ec6db041e 0x277c1dc462d8416))))))) (q (q (q (q (q (q (w 0x18be2f88407082e 0x9b413488c30b35 0x18c600f86c50d76 0xbec04a83eb0b35) (w 0x18c435d82ef05ea 0x7c362862d0eb2 0xbbc17a86130fbe 0x25635d850705f6)) (q (w 0xeca28dc51b09bd 0x239c06e83e90376 0x166e203840b081a 0x230c215849b0eb1) (w 0x1212316c3e90762 0x18b447383590886 0x2344315885f0bda 0x9b413486110b36))) (q (q (w 0x141400f86c50ba6 0x184c3ef822f0d8e 0x25417d82ef05ea 0x5442fd459b8c3a) (w 0x69431081ad0316 0x18040f182150b9e 0xefc09486d90b5e 0x1324356801d0542)) (q (w 0x1b3c22389690bda 0x121442f852d0a62 0x234431586270a32 0x9a412f86a904de) (w 0x7c36285d304da 0x17e411786c70a0a 0xbbc17a86130fbe 0x2541ac859b05f6)))) (q (q (q (w 0x9fc28d86d88253 0x14bc2c2821f0aae 0xee42d885ed0d7a 0x1d6406e82230376) (w 0x101c20a862f082e 0x9bc2c083590252 0x9b4135826904be 0x7c36285d30582)) (q (w 0x1f7c11786c70a0a 0xbec17782f50c26 0x3762cd861d012a 0x1af400b82250ee5) (w 0xec41d985ed019a 0x230c3ac822f0d8e 0x9b406e88e707d2 0x141400f86c50c3a))) (q (q (w 0xbd430987df012a 0x5e13482fb05de 0x101c215849b0c55 0xfa44618759002e) (w 0x9b413480dd11ce 0x141400f86c50ba6 0x184c3ef822f0d8e 0x25417d82ef05ea)) (q (w 0x6cc02040178c3a 0x18942c2858b031e 0x13240a881928083 0x14bc22e885f035a) (w 0x1cec02083310a5a 0x121408884470896 0xfa4473843d06b2 0x17c446180d30772))))) (q (q (q (q (w 0x1aa413783110eb2 0x174c136826904be 0x254282801f0d8a 0x5c30786cf0c3a) (w 0x184c3ef822f0d8e 0x5e17d82ef05ea 0x101c2fd85f10ae9 0x7c362861d002e)) (q (w 0x184c3ef80950a0a 0x9a417a82ef04da 0x33c36b401785f6 0x34c4144041817e) (w 0x1a403186d681bb 0x196032809a8253 0x4662f08119074d 0x1dba0c7c4150915))) (q (q (w 0x6963888193841e 0x1b3c1ef86b50dd9 0x1f5401981a50182 0xce0d287d50d0a) (w 0x11641c2815105fd 0x89c299833082a3 0x105c09c88b6834b 0xc443c485f1028e)) (q (w 0x1d143f28025102e 0xe920a3c0330faa 0x19c40ff87c30882 0x1e241f5817b02a2) (w 0x1c440a3831101ee 0x1f943f987d50326 0x82c0a240338066 0x22f4019876f0326)))) (q (q (q (w 0x51611c8a108067 0xf520a3c4411395 0x19c3ac41518b62 0x9c18c80c10327) (w 0xbb417b843c804f 0x1ef4157800e8367 0xcdc1898050801f 0xa3c21441bb87f2)) (q (w 0xde41b6805083c7 0x275c30a88f8842b 0x87e35786b10d26 0x13440ad829b08c9) (w 0xccc2ef422389a6 0xddc028422f849a 0x4cc39b425f86d6 0x99e133805084d3))) (q (q (w 0x1ddc38c841111bd 0x19c04a80c1017a 0x3ec48e80f7083e 0xe2c3bf40678eea) (w 0x95204ac29b0566 0x112447642558432 0xd642c2426b8882 0x576220815c84db)) (q (w 0x1df2137c21f0091 0x155c423428f91a2 0xfb410e85a285df 0x132c372425784ae) (w 0x1da438c85510282 0x183c12b877b0822 0x139c30481590f12 0x142c3ba80470f0e)))))) (q (q (q (q (q (w 0x1bdc00f84f90efe 0x1bec12d4257841e 0x1e24301820303da 0x3a212bc2570ef2) (w 0x19a405b40e986e6 0xd3c24240b783ae 0x1b24365869113aa 0x150c2b941d78a76)) (q (w 0x1dd428587548667 0xacc0dd82dc869f 0x13e43aa436b934e 0xdac1bbc77f06db) (w 0x139c1a7828909e6 0x125c1cc884486d7 0xd3a1b5c36b0f62 0x1d521b5c36b07ba))) (q (q (w 0x12221bcc6f7041e 0x22a43c343858276 0x1dd42828784874b 0x1de400f87768763) (w 0xf8e1f183e9077f 0x86c1e882cf0979 0x10f2006c011001a 0x1d64098810b01fe)) (q (w 0x6ec048806900c6 0x24f41ec40918626 0x10dc08280ad0b82 0x3407883df0876) (w 0x142c21f87790742 0x2443aa87590e6e 0x101c1a4806900c6 0x1dd402a83130376)))) (q (q (q (w 0x6ec09b400d8ef6 0x113c24240918676 0x101c1a480910e6e 0xf7c1e740918ef6) (w 0xf941e840f18732 0xba2082c1430dee 0x1e22085c1bb0672 0x24623e810b0122)) (q (w 0x2443bd849107a1 0x2460f983350376 0xd24245813904d1 0x1c641ff81bb080e) (w 0x1dec1898051084e 0x1b92048c091037e 0x243a085c37d112e 0x5641fb41bf87ca))) (q (q (w 0x86e1bb860509ce 0x12fc3bc81bf069d 0x101c1a4821b0f12 0xfec18c877b0376) (w 0x86e0488313086e 0xb3e01080530579 0x86c1a7837b07ed 0xd9413180508437)) (q (w 0x97c1b283b084c7 0x86c189841d00a2 0x17b4254862885d3 0xdde27387a50512) (w 0xc4c20383490216 0xd3c174877b0122 0xec610d84250e32 0x1c641d8810b093d))))) (q (q (q (q (w 0x1dec2038349084a 0x42e1a7821b05d2 0x1441b38377093d 0xc4c10d834f0216) (w 0x10fc46c410b8122 0x14419d83650ef6 0x1de418984070692 0x9a210dc1bb134e)) (q (w 0x10741ff877b087e 0xd244d387790436 0x94a10dc1bb080e 0x35409a848d0126) (w 0x183c254828e8127 0x101c04987890382 0xb641ff83fd0f0e 0x6ec15983fb079e))) (q (q (w 0xbdc1c3843b0c0e 0x1de41318091086e 0x1e1410d8777003e 0x4ec39b83130216) (w 0xf3c1f286f70916 0xacc3bd843707f6 0x7c3bc860704c6 0x101c1a4821b0eee)) (q (w 0x42c04883130376 0x46e08d81308127 0x20d408d86830131 0x146439b87890c02) (w 0x1dd42038349087e 0x3419d83390ef6 0x22f41c081b30712 0x6ec18c83130126)))) (q (q (q (w 0x3c2006c0910f0a 0x10dc00687790c0e 0x22f41c089d905ee 0x24c04883130376) (w 0x17c3aa400d8632 0x181c1e7829b058e 0xfec3bb801f0ef2 0x97c3ba86e5083a)) (q (w 0xd24248837b06fe 0x24e006810b0376 0xbea08dc65d0c99 0x23408f80bd0192) (w 0x1cdc1ec81310576 0xf6c10e8485089e 0x243c1f983ff0c0e 0x6ec3c3877b07f6))) (q (q (w 0xbdc1c18349080e 0x24421d8313086e 0x46c3c4408d8126 0x24c21b83fd011a) (w 0x6ec00680910626 0x1b94082848a811b 0xd24046837d0566 0x1dec00681bb080e)) (q (w 0xf7c487408d8126 0x109438c813f0dee 0x27b437b40bd8732 0xcd41b780f10dca) (w 0x1dec0dd84070692 0x3404686070126 0x14405e848a8193 0x101c1a4808d0192)))))))) (q (q (q (q (q (q (q (w 0x24c3bd83130376 0x2f61fe811a811b 0x180405e823b0879 0x1de424284490f12) (w 0x6ec2038349011a 0x24c3bd800d0626 0x4f4245400d8122 0x3c1fd81be811b)) (q (w 0xf941e881bb0626 0xffc09940938376 0x1b9439b836900a2 0xd2424587990276) (w 0x1bdc18981bb080e 0x162205ec7850126 0x14c413f80c98f9e 0x13bc2d5821d0c4e))) (q (q (w 0x2d44cf81a50752 0x107421087770e32 0x12541b2805107ea 0x1dc43c280bd0ef6) (w 0x174c18984070692 0x1dfc08580910f0e 0x1dea05ec093001a 0xdf41bd86e513da)) (q (w 0xd2404986f7017a 0x3b418c4093880e 0xffc0dd8268817b 0x1e2432e825a81e3) (w 0xdbc02880f1089e 0xd2424281df0626 0xf7c1e840f1880e 0xe0c17b8335086e)))) (q (q (q (w 0x11f405e86f701e2 0x24c04883130376 0x37e06f895681e3 0x124412f83fb121d) (w 0x3c6078877b0376 0x134406f80b50b41 0x37e2fb829b097a 0x159c3c484a107b5)) (q (w 0x9fc2c481c501be 0x1c64284899f034a 0xfd420e84210eee 0x6ec20383490ee2) (w 0x3c43c2810b0ba6 0x343bf80930eea 0x37e24a80910f0e 0x32208dc5b50c79))) (q (q (w 0x1e241ed87a1043a 0x14400983390236 0x101c1a4849501be 0x1e1408583130376) (w 0x1e1c006809301e2 0x182c1e740138122 0x276417b84370732 0xc4c0dd80130702)) (q (w 0x4e048809301e2 0xbdc21b83990bb1 0x4c248838113b2 0xc4c0dd809301e2) (w 0xcec46c40138122 0x10943bd8051087e 0x6ec20383490856 0x1de400f87770626))))) (q (q (q (q (w 0x222049c10b0026 0x10fc21e873707fa 0x3262c0840708fa 0x125420e8a0d00a1) (w 0x6ec1a480c90ef6 0x1ddc00680910626 0x42c0098779003e 0x107412f40938126)) (q (w 0x194c2c8825a8193 0x6ec04987850cba 0x16240e588c08127 0x267c37288f90a62) (w 0x1c6410a87850f42 0x1dec215841d0192 0xf6c16b8197097e 0x1ddc04987890c1e))) (q (q (w 0x1dfc0098779003e 0x1e1c2e9810b001a 0xd243c087710122 0x15142b9400d880e) (w 0x246356801c8027 0x24e2fb87ab0efd 0x1d6330866900e9 0xf14006852300a1)) (q (w 0x2dc03a80e90b3a 0xeec2a084e70cc2 0x11cc02840c987ee 0x198405b40df88da) (w 0x8e0118260816f 0xf14028800d0959 0x198403a80e90b3a 0x179c2a08513016e)))) (q (q (q (w 0x1cdc06f846080eb 0xe1c209848b0272 0x19a40d786630ef6 0xbc430d863f0c6e) (w 0x341a481f305ee 0x3c63d0878881d3 0x1c64438810b8dc2 0x122c20784090826)) (q (w 0xac4372877b020a 0xcdc19c836906ca 0x1dc4028800f064a 0x1d43c284ab0192) (w 0x3427987770692 0x6ba08dc62303e6 0x1dec372863f13d2 0x5ac1b883750b86))) (q (q (w 0x1d42f380e90236 0x3427987770692 0xa7408540e983e6 0x103c20484130e32) (w 0x1b943bd81050916 0xce41b483650562 0x1440078325066e 0x179c25580c90ee2)) (q (w 0x1ddc1a480750f0a 0x188c0f9800d09e6 0x155c15887a08217 0x17d422789590237) (w 0xa7408187890e6e 0x179c0648719035e 0x47e03a878503e6 0x161412787ab01e1)))))) (q (q (q (q (q (w 0x4e409f87370dee 0x1e1406481f30916 0x1e240fd877e81e3 0x3c2098c5f50bee) (w 0x1ddc03a811f0826 0x3c60f9839f09e6 0x1dec1f0866303c9 0x14b418a810b01e2)) (q (w 0x7cc1a4800d01d2 0x7940b9826681d3 0x4d60f983e10cc6 0x12120b9c6030545) (w 0x6bc2e2826b0826 0x264c1e48637055a 0x2cc0d784b8834b 0xd7c372841f0dee))) (q (q (w 0xb741728271034a 0x1dec3c280e90582 0x13cc0648777026a 0x7cc03a811b0bce) (w 0x69604284b88167 0x9344c781d10a7d 0xd7c0a185890b0a 0xf9437b81a50dca)) (q (w 0x5cc3c4811b0166 0x1e1407484ab0ee2 0x1ddc09a877b00ea 0x188c0f984f30192) (w 0x1b82059c3250bce 0x37c082824d131e 0x1dc41af82310e6e 0x46c3c284ab0192)))) (q (q (q (w 0x41631181f300ea 0x179c31f85bb0f2d 0x14b40958586834b 0x7cc06f8085034a) (w 0x6ce0e78754834b 0x18fc379852d0b0e 0x231c3068249035e 0x113c1d586450b4a)) (q (w 0x9344c781a50e6e 0x1b9408d87810ee2 0x2cc32c8789020a 0x32403a8785064a) (w 0x4d43bd85e70262 0x3a40f984f30eee 0x1cdc06f84c6834b 0xbf437b81a50276))) (q (q (w 0x19643c481050dca 0x14400783250166 0x1ddc09a877b01d2 0x18fa059c1f309e6) (w 0x170c262802f02ae 0x152c0b582850646 0x1d2c39b41578bce 0x19643c4856f0102)) (q (w 0x69633481d5047e 0x6ee0ea80810add 0x113c0e5c9910f11 0x4e446381cf8882) (w 0x104c0d281bb0e6e 0x1ddc11f8669035e 0x1bca0d2c1f309e6 0x113c1d581b10366))))) (q (q (q (q (w 0x8020d8c7710f02 0x40c43689ef021a 0x7140d8873701be 0x3c42c38355069a) (w 0x1e24296854d0236 0x1e140d288310c7e 0x179c09880c900ea 0x186c0f9839f07ea)) (q (w 0xd7c4f4811e81e3 0x55c05980f10dca 0x13cc3bb81350ef6 0x3a403a878503e6) (w 0x3c61f288788167 0x8340a086f70dca 0x1c640f984070916 0x1bda086c0b3084e))) (q (q (w 0x1c640f9813f01e2 0xe9a078c0b3084e 0x70208fc4990046 0x1dfc30382b30952) (w 0x93c22d811b0092 0xb040f983bd024e 0x1abc17b80750192 0x1dc43c083f50d26)) (q (w 0x196430186508263 0x16b409888c6826b 0xd34372811f01e2 0x43439b835506be) (w 0x4d43c485f50e96 0xfe438c87770642 0xfd430d84270846 0x12ac16081f30f02)))) (q (q (q (w 0x1d43c280b3080e 0x12a4137877e81e3 0xe8c21c816b0946 0xb041de87810ee2) (w 0x17d423e85e70192 0xd341aa81f30236 0xb72086c0750f0a 0xf741418289001e)) (q (w 0x1b941f2823c823f 0x122c10681410dee 0x44421c810d050a 0x47c3bb847d080e) (w 0xbf418c410d83e6 0x113c4b5411183e6 0x41408886e48263 0x10d4028800f064a))) (q (q (w 0x47c3bb810d0e32 0x8c1d4410d83e6 0x1c5438c4111874e 0x1104235843502af) (w 0x186412781350e6e 0x47c3bb810d0f12 0x2cc07481f301e2 0x2cc058877a8167)) (q (w 0xa2401382de8167 0x9ba013c7770e9a 0x19144ac85a906aa 0x1214181821e81d3) (w 0x16ac2038049074e 0x270432280e90b52 0x175c08286e5010a 0xb041de87810ee2))))))) (q (q (q (q (q (q (w 0x1dfc2fb85e70192 0x22f43bd80b30a1e 0x42c15783250f0a 0x1d408d82ed05ee) (w 0x7cc157802703e6 0x9e17682f70216 0x9c3c4865902e5 0x55c3bb402783e6)) (q (w 0x1104235828303d2 0x186412781350e6e 0x22f43bd81f30cb2 0x16a43058222810b) (w 0x17dc06481f311f2 0x7cc27684f281d3 0x16b423f811081e3 0x416126822f0dc2))) (q (q (w 0x40c05788770169 0xc2c3728051075a 0x161437081d30602 0x41424184810b12) (w 0x1114226844f0e6e 0x3c43bb832101d2 0xef43c08771004e 0x1d5425580c90582)) (q (w 0x2cc287877f0bee 0x46c3c288bd0ef6 0x7cc03a80850f12 0x172c43a40278c46) (w 0x1fc0c3816f0992 0x27e04f80a10102 0x27c39b844f0709 0x7140e9852d0dca)))) (q (q (q (w 0x27e3aa85890b0a 0x191422284830209 0xd3410f80490b52 0xc8437b809f06aa) (w 0xb6416a82db0eee 0x46c01383dd07ca 0x22f43bd80850f12 0x2cc287877f0bee)) (q (w 0x7cc1de87810ee2 0x12ac06482c10c46 0x9e03a87850bce 0x8ba03ac06d0ecd) (w 0x37c1e84085931e 0x1ac01582de813f 0xcdc1a288a50dca 0x240c4e083cf002e))) (q (q (w 0x2c43bd860b139e 0x25040f98051001e 0x1c6411686e48057 0x2c43bd813f0286) (w 0xd141e7406b8056 0x145414c86070d86 0xda417e82df12ba 0x4e4372841f0e32)) (q (w 0x1bdc04f8737027a 0x144007802b00d6 0x160401382c103e6 0xae058877b1282) (w 0x109c31d85b10801 0x1dec09c8719035e 0x159c30d82f70162 0x18ea035c73703e6))))) (q (q (q (q (w 0x1c640d7842702a2 0x1482059c61b03e6 0x2d630d87770d0e 0x11044e080950395) (w 0x3a6013877d03e6 0x93c04f80950f11 0x3c6013877d03e6 0x1e24301846b0ca1)) (q (w 0x1ac4634103812a 0x3a407881030166 0x186c4a0877d03e6 0x9c2c0802b016a) (w 0x232a015c0b10ef6 0x20b43c485570c06 0xacc3bf85f7012a 0x9c3be80c90536))) (q (q (w 0x73c0f9406b83e6 0xc5428a82dc8167 0x6bc21a83170792 0x160405987150e32) (w 0xa0c3bb802700d6 0x2c43bd81f30056 0x104c0d783c88167 0xb8c242852d080e)) (q (w 0x1e84137834d089a 0x1cdc12787890716 0x1dc43bf84a50166 0x160416083bd0f02) (w 0x9c3be80c90602 0x7cc01582830eee 0x250442280b10ef6 0xa1c17340b383e6)))) (q (q (q (w 0x240c39b80170276 0x1bdc220824f139e 0x17d404983cf0f12 0xac03580b30be6) (w 0x2c43bd894103e6 0x7cc04a85b68057 0x1e244a080270efa 0xc62013c02b0cb2)) (q (w 0x9e0f9802707ca 0x9e013864b0f09 0x1c62015c2731189 0x12142038413096a) (w 0x1dc429e844d0696 0x188c01387750b02 0xa6c2ec406b8a5a 0xe3424282c30882))) (q (q (w 0x1ac1ae840f0cee 0x7cc4f884b1032a 0x9c3ba84ff131a 0x11fc2be864680d7) (w 0x2ec00182810586 0x1a4c33c86b10d9a 0xb0a001c6910d72 0x11341a58645065e)) (q (w 0x6c14082c48127 0x1ae400186b10002 0x76c1a184130126 0x16a42d684a50056) (w 0x1dc4456898d00d6 0x16040f983bd0f02 0x1eb43be84ff0bea 0x26a000c0270eea)))))) (q (q (q (q (q (w 0xd2c242400380c6 0x5f4169401b889a 0x248c1ed82130c4e 0x1b8c3ba402b8c1e) (w 0xe3c221811080d7 0x11042278056812b 0xe641ee89ce8137 0x3444b640b18eea)) (q (w 0x2d606885948167 0xa6c3ac80c113a1 0x2cc239809f0dce 0x17a4276842f0eea) (w 0xdac02a8399004e 0x1d6205dc3df0e6e 0xb1405982710b1a 0x1b9c1e9829b0b62))) (q (q (w 0xf7c1cc80df013e 0x1bec04e409f80aa 0x2b43c28109025a 0xb4c24284330b06) (w 0x25843ac84410182 0x2264372806300d2 0xbb4218831f0e32 0xe6416082d7013e)) (q (w 0x1cdc006840706d6 0xf7c1d183bd08d2 0x210a006c0bb0f0e 0x2c4036875903de) (w 0x20fc23d406d8eea 0x7bc48182b907f2 0x49c1ef84710a4e 0x27e03682c108fa)))) (q (q (q (w 0x16c413884cf07a9 0x27c056c3b50766 0xf7c1cc87590182 0x27e036836b00aa) (w 0x1b9c37284410dc5 0x2c603683df00c6 0x16c41ad813d10c9 0x27c03480b30dca)) (q (w 0xf7c1cc806d0162 0xe6405640698062 0x1b944e08390813f 0x3043ac8885009e) (w 0x3405a809f109a 0x1a445e877b00da 0x1541ef83a306d6 0x13e0ef80a0801b))) (q (q (w 0x361ef800d01f5 0xde2034c0d70189 0x4fc015406d801a 0x202204fc5d3090e) (w 0x1e9a050c69b0d4a 0x76424640ad82b6 0x1a6034807b024a 0x48a058c5d30939)) (q (w 0x2ce0ea8683091a 0x2d61e583cd0cad 0x181405dc3e70cad 0x3261938170818b) (w 0x35e1ca839706a5 0x1a0a032c37500c9 0x176c2b640e98ff2 0xf042d6805c81e3))))) (q (q (q (q (w 0xcf419f405d8786 0xadc2f24103857a 0x5c36841058c12 0x42e107870c8213) (w 0x4363af820f0e01 0x1302088ca0f0211 0xbd208dc5ed002a 0x4ba08fc0c101a2)) (q (w 0x1bc17d8087021e 0x247406080cd023e 0xfac50080f701f6 0x30617f81830302) (w 0x4a039c3eb00e5 0x10a009c5ed0512 0x7ac00b40438426 0x7d42f7815503f2))) (q (q (w 0x16a44978656802f 0xc1c3a840cd8c1a 0x211a087c16105ae 0x292091c8bf036e) (w 0x19742b840a5885a 0x49e32f8568824b 0x56209ac9ff0515 0x182414b41518c0a)) (q (w 0x10e28e804282ab 0x9e20abc51f0a21 0x17fc06441598a06 0x46613b81188193) (w 0x146a06dc5ed01b5 0x11042d3416b8c12 0x2864db80a082e3 0x5ce3e084f71009)))) (q (q (q (w 0x5f63b685071025 0xe9c1d4831b0045 0x60e14283328047 0x61e32d861f08bd) (w 0x6563fe85010ed9 0x6963e0850b0ed9 0x1d520d8c9350ee9 0x6c60d8850b126a)) (q (w 0x23e3e1808f0f6d 0x6dc2c1832b02ad 0x248c16984850ac2 0x19603d80648367) (w 0x6ee196832f05a5 0xb4a0e0c3090b3d 0x17420e2c32b0652 0x272a0e5c06f01a6))) (q (q (w 0x60c01c41cf8892 0x46201cc5b30c3e 0x5f400f41838826 0x227c3b4873083a3) (w 0x13e440289350f0e 0x7c1c781d10eda 0x94a0e8c8bd0fe2 0xa6c24684df0b1e)) (q (w 0x1e1c44f889b0e62 0xe3c3048935060a 0x199c3f8881709ce 0x201425488bd03a2) (w 0x7c0ca876d09f2 0x110401c800683a3 0x8439a829b0782 0x13e4402856b0952))))))))) (q (q (q (q (q (q (q (q (w 0x1db40be8195034a 0x17e400f84e703a2 0x11bc3284039871e 0x83c387417d8c3e) (w 0xf9403841958eda 0x6e417082dd0052 0x1552014c28506e6 0x1fc2038c39b083a)) (q (w 0x5cc2bd41a5917a 0x205c0fe8609100a 0xf7c3f183eb0f82 0x79c41f88b9034a) (w 0x6961f28a0082e7 0x1f4c01c89870fc5 0xc3c132417382e6 0x6e613b83ad0686))) (q (q (w 0x2d20e8c9350fb5 0x26040c740b58926 0x1574223844305d6 0x304026825a831f) (w 0x1ddc32e80fb03fe 0xaa026c775105e 0x2c2060c4870272 0xaa0eac53705f2)) (q (w 0x114424383db0226 0x48a0ecc4490816 0xd7c04641238892 0x1dd420f8120811b) (w 0x212c20b884c8243 0x14ac15541db890a 0xd641a8869b0da6 0xaa40da81db0192)))) (q (q (q (w 0x24ac1a385ad072a 0xa843bb87710f02 0x183400341db8bfe 0xd44161830b0c4e) (w 0x1e043668693082a 0x110c22384410ee2 0x1a0f2c4490f12 0x11243c484411156)) (q (w 0x135c0af875483d3 0xa842fb81e90aae 0x155c504415f89ee 0x7a62fb82a109ee) (w 0x1c15585e307e1 0x13dc0af81e903ca 0x7cc3c385d30bee 0x111c22082a1077a))) (q (q (w 0x1720afc4490f12 0xd4435c868d041e 0xf0c1ca80ef0192 0x1dc43c0815f1256) (w 0xa8437b84f70bee 0x1dfc14d816a80bb 0x12cc0d082c70946 0x162c2ab817502ee)) (q (w 0x12ac3ba83590b0a 0x1dec2ea84fd0b02 0x71a077c52f117a 0x3bc160882f03a6) (w 0x107c07d415f8632 0x13f4417815f091e 0x14bc45e877b0632 0x6fa0afc0ef0582))))) (q (q (q (q (w 0x5d6220816b9282 0x21e4372835f090a 0xe8c20883bf07ca 0xc6427e80ef02be) (w 0x6e2077c8bd0ef6 0x162c0b280af0abe 0x15402c817701e6 0x9143c481591106)) (q (w 0x1dd43bb835904ee 0x1e1c0f9802700da 0x22f43bd831901de 0xb2202ac4fd0f02) (w 0x1e1202cc2750a6a 0xdcc4f040ef80aa 0x1d415a800f0eb2 0xf4c1e88a130742))) (q (q (w 0xb5c021862a801f 0x1dea079c60f0ba6 0x5b43ac4159820e 0x1df400080ee82bf) (w 0x9ec2cb86e48003 0xf6c10e8775115a 0x1ddc00087870822 0xeec3c480bd02b2)) (q (w 0x1b9446f802a81df 0x3bc1f2887902ba 0x41df87870822 0x1e2430487810776) (w 0x1bdc190877702b2 0x25043d54001817a 0x3be05e86f7077e 0x3c01480df0801)))) (q (q (q (w 0x11f41f282b310f2 0x41405e86f702b2 0x425481890a1e 0x4f40e7400f8c12) (w 0xa423c87368053 0x1e2423e86e5010e 0x69c2cb40298ef2 0xdf4037804f05fe)) (q (w 0x624182800f0052 0x1bdc3bb81590c12 0x143c2548105017a 0x3e01387870002) (w 0x3e00783f701dd 0x1e1c0d785e71259 0x121420384110826 0x6a42614029896e))) (q (q (w 0x5c426d859702a6 0x7bc2ec816d0e72 0x25040ff81370b72 0x110422787371086) (w 0x60425487890c12 0xbbc3c3404f85fe 0x15140ee864b0b32 0xd241ac87850a1a)) (q (w 0xefc17f804f0052 0x400787750362 0x1e240ac85f50eee 0x151428c87848003) (w 0x1dd41dc84c9080e 0x1cc068829302a6 0x7fc2e6816d0eb2 0x182425b88d50406)))))) (q (q (q (q (q (w 0x343c481590ef2 0x17b425480bd0dee 0x1e440ab400f8002 0x6e2fa801b07b6) (w 0xee444082710125 0x1dd400d8407082a 0x5b43ac807301a2 0x48c2dc85cd03de)) (q (w 0x76410181ff09d2 0x3c3be83bb00aa 0x1dc43c082ff031a 0x11242fa8609099a) (w 0x183c2e981590ef2 0x400681f30f0e 0x1d5405e86f70f12 0x3623a80ba8003))) (q (q (w 0x17141c689f50cad 0x5440cd8000801f 0x402a87850cba 0x1e2c028401b8eaa) (w 0x14200ac5ed002a 0x15ac0c3865b0f1a 0x62c45182cc8053 0x130418e8628809f)) (q (w 0x17b41f5828901b6 0x21e0f983f7077e 0x12a42f68013009d 0x164a009c50f051a) (w 0x111c32b80950c1a 0xe3c20883c10882 0x1dec00780130eee 0x15ac01080290536)))) (q (q (q (w 0xb042878735010e 0x17e400086090f02 0x7cc3c385d30ef2 0xc6400d877d0952) (w 0x15140cc84c2801f 0x5a408183351146 0x14c2868021059e 0x4e254860903ee)) (q (w 0xf0402d84530011 0x35c1628353078e 0x1d6413880a30496 0xbb419286170c52) (w 0x138414d816d057a 0x18243b887810596 0x17b425487550002 0x7cc3c281b1077e))) (q (q (w 0x263bc87750bf2 0x2426d833d0189 0x17b4009831901da 0x6c3be81b1077e) (w 0x442004c001001e 0x2415e80110016 0x6c41df85ed0026 0x6c3be800f0002)) (q (w 0x1d640f7883e8013 0x13940b680010023 0x1df425486090012 0x54c00a40218036) (w 0xa630f88a3002b 0x540aa81ed107d 0x6c41df80090042 0x6c3be84a9001e))))) (q (q (q (q (w 0xfe41dc40538002 0xa432b80530736 0x401080d10526 0x6c41df85ed0632) (w 0x242728169001e 0x6c3be84a90c12 0x4e436187188043 0x1dec37186950dca)) (q (w 0xcdc1a284670e6e 0x129a014c44108ee 0x228c1dc8153080e 0xa432b85c50c1a) (w 0x442f685d30526 0x5a40b68021023e 0x4c3c2800909ca 0x7cc3c380010c12))) (q (q (w 0x17b43ba83190952 0x1df400781b1077e 0x153c08d40098036 0x1d6446a861f00a2) (w 0x12a4304816d09b2 0x7fc00085770bda 0xefc2f684a9009e 0x15e400d877d0362)) (q (w 0x4600780010012 0x17341ce815f0411 0x6c41df86090022 0xf8c3bd4011801e) (w 0xc742c284af06b2 0xa4c2f684c10a5a 0x4c26c89288027 0x12a42e6839b00a2)))) (q (q (q (w 0x1dd42b587850aae 0x1df40d883bf0632 0x242bb80110036 0x9b2009c00f0002) (w 0xf8c264877b0a5a 0x4c02783b702a6 0x1e1400880d10526 0x242ab85790ad6)) (q (w 0x1dd40d883bf0bda 0x1df42548319001e 0x195a004c0010036 0x11aa007c3d909ba) (w 0x16e40a9800f0522 0x25040ff82ff0b8e 0x12a40008609107e 0x1d543c280550efa))) (q (q (w 0x197412b400f8012 0x1ddc00780118c86 0x243aa800100da 0x7fc0f7815e8013) (w 0x60048001107e 0x2630589130bb1 0x13a2007c07f0eb1 0x21fc0c940138f42)) (q (w 0x1c643bb83eb01fa 0x6e3bb871911ae 0x1a24022839701d5 0x120c17583471256) (w 0xc1c313402186a2 0x3f2014c415090a 0x4f409c882f083e 0x112c3d184870dee))))))) (q (q (q (q (q (q (w 0x13e1f58524808b 0x1dd4063896503b5 0x105c3bb8719009e 0x43bf84070822) (w 0x13e1de81f30f0e 0xd64029c8390f11 0x16e000877f0a56 0x16c022836d003d)) (q (w 0x4e43728719045a 0x13c2428487027a 0xc6422580010efe 0x113c0088788808b) (w 0x4f404684870f0a 0x26c013806a80b7 0x16c3aa406b8f0e 0x1b43bb806b0822))) (q (q (w 0x2d202dc0450ef2 0x7fc1ec890f0b8e 0x1e243058941107e 0x1143bc8441089e) (w 0xd64060805280d7 0x1bdc38c8121045a 0x121c242813b0272 0x16c37283210f02)) (q (w 0x1de403687770822 0x1e22022c06b008a 0x9143c2805380f2 0x9c063877f0c96) (w 0x1143c3809b0002 0x16e3308162808b 0x1e143d0812b10ad 0x1e1c02b81af00b6)))) (q (q (q (w 0x4cc3bb81010822 0x13dc022873700da 0x15e38c80010efe 0x90c46781b50075) (w 0x8ec00e878500aa 0x1e2434686ad0c0a 0x11fc2248969058e 0x7c3b887810882)) (q (w 0x13dc160879d02c2 0x17201dc0010efe 0xec34a804f809e 0xee000877f0ef2) (w 0x1a543c385470f09 0x1ddc22080df0822 0x1c6401d806d00ae 0x7ca01dc0450e6e))) (q (q (w 0x105c3bb878700da 0x1e2201dc03b0826 0x15e220844911c6 0xafc004405b8f0a) (w 0x1de409b808300fe 0xd6c1ac86e500b6 0xec243848b0882 0xb0402287370002)) (q (w 0x7fc4a980c28013 0x1e1a01dc001026e 0x94a035c7190a8e 0x1e140ef864b074a) (w 0x1e241ad83590dca 0xec2208475090a 0x17203cc0450e6e 0xd641ca802101da))))) (q (q (q (q (w 0x121449586410192 0x13dc02287710f02 0x1de400480010efe 0x704053402180f2) (w 0x1e2430280cd11a2 0x120c224805b0586 0x1e1c2e980210882 0x1de40f9801f0f3a)) (q (w 0x17dc3b8878100f2 0x43bf84f70582 0xd043bf40218012 0x2401084810002) (w 0xec23a805280b7 0x11439b805b0ef2 0x1204000877f09ee 0x1aa029c0090042))) (q (q (w 0x1ddc06f84130822 0x1de201dc06d0076 0x14c3c2803b009e 0x1dfc00480210902) (w 0x2602287370002 0x860ef837d0b79 0x6e208801b0631 0x1cda01dc06500d1)) (q (w 0x1e1c20b80450036 0x6e0048775004e 0xa431581d90141 0x1dc43c081c50c1e) (w 0x114000877f0bee 0x1dd401387870ba6 0xea027c4850012 0x50c38c86e50862)))) (q (q (q (w 0xefc02686f7027e 0x1d5402884f90022 0x181432e812502fa 0x12141a4804f0f12) (w 0xef400d8057090e 0x11439b80010efe 0x238a00dc0090eea 0x44c08a403b88ea)) (q (w 0x18ac2b180a10086 0x183c169820705ae 0x177401d8789038a 0x17dc3b88487090a) (w 0x11439b80010efe 0x1b43bb84110ba6 0x9c3c3801b0ef2 0x1d6201dc0090eea))) (q (q (w 0x77c1be807f00ee 0x50c38c86e501fe 0x1bec1294043827e 0x129402485610422) (w 0x275c0eb86b109d6 0x18ac10e8197134a 0x1114226860f05ae 0x177420885d30bee)) (q (w 0x443aa40499332 0x1bdc02180490f12 0x1104099813702d6 0x1de403687770076) (w 0x1dc43c087850036 0x11439b80010efe 0x243ba80270f0e 0x7242e388428023)))))) (q (q (q (q (q (w 0x16b4042401b8c16 0x111427185590046 0x934194801b0f12 0x1b43bb84111332) (w 0x17dc3b887810ef2 0x1dd401387870ba6 0x43bf84f10012 0x1cdc09680110b02)) (q (w 0x171c400401b808a 0x43c486050392 0x250a011c737025a 0x1dfc01180130036) (w 0x9c3c380450002 0x442c080090eea 0x1ddc0a381328037 0x1e1c022873700da))) (q (q (w 0x8e0048775004e 0x6437288d7001d 0x105c33a835f0e32 0x121c07280e10912) (w 0xefc0c781330882 0x1e0400d80230ef2 0x11439b85f70ee2 0x243ba80270f0e)) (q (w 0x43bf801109e2 0x1ec059809c801f 0x11bc23b86e500a2 0x1e241a4835f0e32) (w 0x250c2448407082e 0x43bf8441090e 0x9c3c380450e6e 0x4dc00880090eea)))) (q (q (q (w 0x3e0228737001e 0x7b41df80150315 0x21bc006846f0b96 0x1e1f88605000e) (w 0x156412c84830399 0x11f43c486671286 0x243ba80270f0e 0x1dfc00884f10b02)) (q (w 0x1c08b400d8002 0x12340b7800d10de 0x70c03f80810106 0x1df4000877f09e2) (w 0x50c372875500aa 0x1604007813f0e32 0x1e00880450e6e 0x1441ba807b0139))) (q (q (w 0x100c4a1878908ee 0x4dc09780e90882 0x50c38c86e5000e 0x43bf800f027e) (w 0x9c3c380450e6e 0x1e00880090eea 0x11d41df83eb00cd 0x20fc2e380890882)) (q (w 0x243ba80270f0e 0x1dfc00884f10b02 0x1cdc00386f70002 0x5d43bc400d808a) (w 0x343c480131286 0x442c080070dee 0x243ba80270f0e 0x601880010efe))))) (q (q (q (q (w 0x1e1a684470909 0x1c52004c1ab1291 0x1b5a006c73d115e 0x154a007c757017e) (w 0x8ac004802d0042 0x59c001807f07de 0x16ec09486d701f6 0x7f405f80cf0b62)) (q (w 0x1a5c28b875703fe 0x2647b822a8007 0x3e0738885001d 0x1c0437480030e79) (w 0x4fc0a081390692 0x104c1d18487090a 0x1f62001c7d70e46 0x33c017803d098a))) (q (q (w 0x2040b9809900fa 0x8d411c8251028a 0x463f086970456 0x1f64119854902e5) (w 0x1f5c3e280170fea 0x72c08e80cf0016 0xb6420980108017 0x2439182d106ea)) (q (w 0x1f140378697046e 0x72c08e87d7001e 0x94a005c7e10016 0x1a5c0ef837d0012) (w 0x1104001400980de 0x2fc36b807f026e 0x2400587570196 0x260e587c5023a)))) (q (q (q (w 0x17ac05b890b0df5 0x8e4330825d0472 0x3e2fb81d08017 0x2008c7490001) (w 0x8e400040138456 0x5e0b98194802b 0x1f4a00cc1e71049 0x1f4200dc7e30072)) (q (w 0x422010c025008e 0xf944fb88fb034a 0x9e085876a8047 0x84333895f007d) (w 0x8e28b80230fc2 0x8e01183110001 0x9a016c0a5003d 0x8440940238046))) (q (q (w 0x22f401187be8043 0x9e12a82028047 0xbe0f385f11199 0x13ba018c9870001) (w 0x199438f84130172 0x192c3e0403b843a 0x182c3da403b8076 0xec3788027003e)) (q (w 0xc4449a8000804f 0x2e411284ee8077 0x210c38f81e70002 0x7a01ec71f0826) (w 0x10e3da803f8de2 0x9c33087c1007a 0x86412940278076 0x10c047821d1086)))))))) (q (q (q (q (q (q (w 0x1da432e864b0f82 0x94a01ec7b7004e 0x23c10e82ff03ba 0x1da432e864b0f82) (w 0x22f401e87b7004e 0x7f400040278046 0x1f0c04b871e807b 0x79c3a4864901ba)) (q (w 0x1f043d987b70002 0x8c01383110c96 0x19240004027917a 0x1bf4107875a8087) (w 0x1adc29d4027804e 0x234a022c30706c2 0x44648049841e 0x190c024404d8c86))) (q (q (w 0x13e11b82528093 0x27a028c72b013d 0x6140fe40538e82 0x13e11b804f0df6) (w 0x4027872b0055 0x13c028402b8ba6 0x12409880530002 0x1260008023009a)) (q (w 0x1d72026c20f0e2d 0x105c0268649041e 0x5c00080490822 0x5cc38740498002) (w 0x13e4c38700809b 0x1bbc32486ff003e 0x24d420d40518002 0x13a028c00100a2)))) (q (q (q (w 0xa40d940538892 0x89c11081d905ae 0x105c30785d307b6 0x144029804f00ab) (w 0x13e00280010e12 0x3da028ca030dbd 0x121c2088417109a 0x261c457887900a2)) (q (w 0x1463218001009e 0x213439080ab0ca9 0x42038411082e 0x1d5c0a486de80a7) (w 0x1b7c0ef81e080af 0x14c24380570196 0x79c457805107d6 0x402789870c86))) (q (q (w 0x7140a0804480a3 0x1214255802b032e 0x87437d890b05ae 0x16c401183db03c2) (w 0x14a015c00103fa 0x101c208841701ea 0x1140158486808b 0x13c02881fd0b62)) (q (w 0x9c00081e70046 0x11040bd402b917a 0x9c00080510056 0x1c82015c023117a) (w 0x132022c411082e 0xae00080490056 0x1f1c0698073005d 0x2482017c30d003e))))) (q (q (q (q (w 0x16fc3e3883b01a6 0x24d420c81fd003e 0x261c3eb402f805e 0x106400f402f805e) (w 0xac017814e8093 0x9e0008027117a 0x1b34349853902fd 0x134c26a832f0556)) (q (w 0x18ac4cf85a90c22 0x253c2e984170662 0x116440b8733100e 0x245428b880f0f5e) (w 0x79c0ad822b035a 0x7fc11b821d0116 0xcc2f888b08057 0x24d422c402f8faa))) (q (q (w 0x7c4c387e4809b 0x22f4015802f009a 0x2c00080270a2e 0xc44011c0230002) (w 0x14bc2ed888e804f 0x11c0a580388057 0x1364bc8000805f 0x2027c2370001)) (q (w 0x36400040519172 0x15e065800080a7 0x202dc0d30001 0x17c4000405d83ea) (w 0x19e0f3800080cb 0x2034c5170001 0x218c000406b9186 0x1be2e4800080db)))) (q (q (q (w 0x2039c1a30001 0xbcc00040778976 0x1ee0f8831880f3 0x203ec5290001) (w 0x20f4000407f90ce 0x20e0bd80008103 0x2042c0ab0001 0x674000408787ae)) (q (w 0x22e12080008113 0x2046c1350001 0x72c000407180e2 0x24e0b98000811f) (w 0x200cc0190001 0x3c00040038006 0x2e0058000801f 0x2020c0410001))) (q (q (w 0x5c00040098012 0x7140dd82c68003 0x2561ed87e4802f 0xe204bc8bd0fad) (w 0x104404b4039808e 0x78c09387de808f 0x1c602d807107d2 0xa7c22080d50fb5)) (q (w 0x1f841ac845d090a 0x4430685a90662 0xfac00787b5052a 0x1f8c3eb841700a2) (w 0x540d680710e46 0x1e4c10e8013009e 0x3e02d85ed00da 0x14602d85ed00d9)))))) (q (q (w 0x25420b83af0fad 0x1c8c10e800f00b6 0x14400a87e3009e 0x1a43a587e4801f) (w 0x22f43eb87c50826 0xfbc004873d001e 0x104391806301f6 0x3c45e875700ae)) (q (w 0xb5c4e4862a80a3 0x1f8400587e30c1e 0x1114245835f06ae 0xc2098141089a) (w 0x175c3c987dd0e46 0x21441f87e50fae 0x22f43e284ab00ce 0x3e02886e9001e))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16912449588),(1,67707741807496006159999028),(2,548888),(3,508960090381541455),(4,64684947656656755209453620),(5,16980516916),(6,76774685463614573492477981),(7,1031441972680376372),(8,17114734644),(9,12685000756),(10,16980090932),(11,4686036001855554265096),(12,117108995465268),(13,138552828133500),(14,802216581217963559589350285382),(15,6980034645),(16,131949717749847),(17,7516782644),(18,16980287575),(19,917576),(20,4612235521360111845453),(21,4612194982366663901220),(22,131956831084629),(23,53332153114644),(24,1761332),(25,139649050722388),(28,8322211925),(29,231),(30,2015284),(31,126457259679829),(32,7895895596213285339188),(33,14295474228),(34,954848891298914397),(35,963839045975851093),(36,1035951066040688725),(37,40),(38,56823350899569048402034740),(39,12684861492),(41,117108525670452),(42,2576175536713696800434196635353117),(43,86321931657268),(44,4612154448319139618824),(45,117108257234996),(46,103365100077108),(50,16443416628),(51,1466420),(52,2089012),(53,7969952822025031721012),(54,134153036267572),(55,139102516355124),(57,689132665597231156),(58,950370032562618505),(59,527425932573027166887678550068),(60,1026937823297568820),(61,1245237),(62,4612140935321771122740),(63,139098758258740),(64,1026941671856873524),(65,14899470388),(67,135802303709236),(68,1139500876215558196),(69,139102516387892),(70,990909029500002356),(71,959377231817351220),(72,982955826953629079724622422086),(73,138548733771828),(75,14362083414),(79,314474552821496191459587948569),(80,21104030026468258290026874974685863966),(82,16108011625),(84,138553766846531),(86,91816133959750),(88,69827377856572),(113,572004986935042073),(120,563009333828001883),(121,38388006873148707509223452),(131,1843241),(134,14362542166),(135,4686036001855420047430),(140,3837377681477190885412),(145,4686036009553343733807),(167,15033630816),(193,31435797989179145870147613),(202,16912679036),(207,4899495977),(221,69827377619015),(222,16107995241),(226,69827377635407),(234,38388006981257641843245101),(258,85770363109404),(267,4685981958111478079561),(276,4685981958661636603991),(280,572019281592836113),(291,4685981954811332124701),(339,125358687723606),(361,69827377872990),(392,53),(408,68726725247036),(433,2271892347914856037619194541916176),(457,262473817100029646078455365636),(493,69827377725500),(514,15436906601),(561,20771540473460729793991271328740917277),(625,572025879736918108),(628,572025879535558743),(661,572013784035156041),(690,13503521126143398363182),(701,4685941425714831745097),(703,4686036006804833181781),(805,2072817),(834,118211795427476),(840,14352044320389790793794),(841,14499618272979467206722),(860,14610298737421724516418),(888,15436677225),(889,262470492037476332793191841836),(892,1031441426146336915),(910,125357748199465),(918,25),(968,572022030170824763),(1055,2089138),(1061,332152148205239737023341769194789487059014),(1062,689132662241525788),(1063,7379386762146062336052),(1066,8855126288044705611828),(1077,1728678),(1079,17114218662),(1088,2271904730338006202848682145497134),(1111,1144031963700273247),(1118,225),(1143,4353927054535982473286),(1162,15503605935),(1169,69827377741886),(1183,562996688168656916),(1203,38387896309805347112812623),(1229,138546250604604),(1230,572025879736918076),(1238,572025878663061566),(1251,2271899778577775274351287710793772),(1282,15503605895),(1285,4686004481607642964038)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2740289 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x1d41f5805b01f1 0x1aa028c3110df2 0xa241f580510622 0x8a031c07b00a3) (w 0x18e03182c10b02 0x156c15288ef0781 0x102c349406b888e 0x1d6224805480e3)) (q (w 0x18e20280630de1 0x8a03dc00f054d 0x1f6403e804709c6 0x1a43f24047801e) (w 0xf6c10e806c80fb 0x11c3e2805b00ca 0x204391404780fa 0x11c0078407082e))) (q (q (w 0x1ed404787c4808f 0x1ba43218247001a 0x2c3f0873d0462 0x3603e80470fc6) (w 0x34036c07f0e45 0x1ba2006c0470fc6 0x12143da835f0012 0x2040a684070232)) (q (w 0x1ec04580890f8a 0x2c3f0800f0fb2 0x3600680470fc6 0xc03fc06f0f89) (w 0x11c3f1847d001a 0x11c03787e28007 0x340c187c4801b 0x1f6403d80090f6a)))) (q (q (q (w 0x190c00188af001e 0x1fa004c14d00fa 0xd7c0a0848b0826 0x2c3f080090dd2) (w 0x132004c0470fc6 0xdc209839304fa 0x2bc02d80410f8a 0x1ec3ee800900ba)) (q (w 0x1f8c00a800f0fb2 0x1f4001844d008e 0x25c02387e300da 0x2602d86848007) (w 0x8a001c0310005 0x2c049400d8a16 0xde043803c8017 0x1cfa01ec507003d))) (q (q (w 0x118a020c44708ae 0x174c20b8331000e 0x11540e2884a800f 0x4c48a8048808f) (w 0x19c01b80030f8e 0xf6c00887d48093 0x4c0d680070fa2 0x87407680050e42)) (q (w 0x5404980450006 0x32003c037009e 0x12c003801f007a 0x292003c0030092) (w 0x1a4019400d80c6 0x24435c401187b6 0xac03583590542 0x234394872f0e3e))))) (q (q (q (q (w 0x101c20b84150816 0x3b4002899b0022 0x5341d1804f043a 0x174c00185f90032) (w 0x245400680150126 0x19c01b80070026 0x1a4404180408067 0x7442586ab0882)) (q (w 0x1941d180ed000a 0x245400680030bf2 0x19c01b80070026 0x1a450587f2803b) (w 0x1f9c02887b70542 0x640a6821d0056 0x1fa400680030bf2 0x19c0038013122a))) (q (q (w 0x5404980330fde 0x1dc3f9402b806e 0x54049886f10d6 0xce0338037000e) (w 0x1e43f38035015a 0x24543f482a10032 0x19c01b80070026 0xc01585810046)) (q (w 0x5e40ad8032806b 0x271c162819104e2 0x741b180b100be 0x43c203840d008e) (w 0x12ac03487f307b6 0x1c943f482a1006a 0x87407680050fd6 0x5340258065009e)))) (q (q (q (w 0x5404985f90032 0x1c0098915001a 0x16040118067006e 0x81200ec0030056) (w 0x4420b87290af6 0xac2c08023003a 0x13c10e8003001a 0x641d180150126)) (q (w 0xdc0038013122a 0x1f52003c8bd00ce 0x1124114400d805a 0x1a4006801f0f8e) (w 0x1c02d858109ea 0x12c45e8003099a 0x4627c801e801b 0x36160800d0045))) (q (q (w 0x112442a80550015 0x1403487d5042e 0x213c3e6884d01da 0x1c02d87c7001a) (w 0xa005c003117a 0x2c00684cd007e 0xbc49f87248017 0xe40038057015e)) (q (w 0xe00188bd071e 0x1cc3e580671409 0x2c003805b0006 0x1e2fe81228007) (w 0x752005c57f0071 0x147c440400d8baa 0x5627f80588027 0xc200cc5f9008d)))))) (q (q (q (q (q (w 0xa00ec04b0416 0x53c011c04b0416 0xb601187028057 0x1c12017c31100d1) (w 0xc37f40338006 0x2201ac20b041e 0x9400740098622 0x2618880090126)) (q (w 0x740864037832a 0x260048037004a 0x3e188800f0e01 0x6201bc31100e9) (w 0x101c20580130376 0xa437780f300a6 0x26b403a800709d2 0x174c384860f0892))) (q (q (w 0xc400740078622 0x20fc388400f8622 0x1c2402186ef00ea 0x41c033802d0046) (w 0x24002804b001e 0x1c02004c72d0622 0x192001c3110006 0xc4404f40138622)) (q (w 0x618880008033 0xca016c3110085 0x4438340318622 0x1bfa008c04b0076) (w 0x42004c0090046 0x1cb400780090046 0x7439680028013 0xc01280008007)))) (q (q (q (w 0x14ac27f80068003 0x8c0028031004e 0x9a003c0090026 0x1cb4003400f8582) (w 0x82003c0030002 0xc1de801b0c96 0x13fc0134011800e 0x8c01886ff003e)) (q (w 0x5403840138012 0x6dc2b280190d9a 0xb4c00b87c90f9a 0x1840cf8923003e) (w 0x9c295804b0e3a 0x4c0048449001e 0x1e00180070022 0x28400685ad01c5))) (q (q (w 0x3c43c880290de6 0xb4c0db851f133a 0x2a427d89671246 0x183c31184490bfa) (w 0x36004852f0bb6 0x1c2401b802d0ddd 0x1c9a002c023000a 0x1e6c3fb802d006e)) (q (w 0xc002800d0012 0x12a000c001000e 0x40018039006a 0xc400586fe800b) (w 0x7a005c0090046 0x3400487c9037a 0x4002800b0b02 0x22f40158003000e))))) (w 0x401187108003 0x25820f005e 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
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
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h60 h64 h75 h80 h81 h84 h91 h95 h96 h188
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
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
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2740289 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4149,(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R (R u91 Z1389 91) u92 92) u95 95),(R u101 Z2313 101),(R u121 Z3036 121)⟩,⟨Z334,Z1737,Z2439,Z3424⟩,⟨Z647,Z1905,(R u60 Z2662 60),Z3930⟩,⟨(R u85 Z1060 85),Z2058,Z2859,Z4044⟩⟩,⟨⟨(R u1 Z43 1),Z1510,Z2359,(R u121 Z3144 121)⟩,⟨(R Z405 u80 80),Z1773,(R Z2487 u80 80),Z3603⟩,⟨(R Z720 u80 80),(R u101 Z1941 101),(R u37 (R u21 Z2719 21) 37),Z3950⟩,⟨(R u85 Z1107 85),(R u121 Z2106 121),(R u57 Z2916 57),Z4090⟩⟩,⟨⟨(R u1 Z100 1),Z1543,Z2382,Z3210⟩,⟨Z489,Z1818,Z2588,Z3694⟩,⟨Z792,(R u101 Z1997 101),Z2790,Z3975⟩,⟨(R u85 Z1168 85),(R (R Z2191 u44 44) u171 171),(R u121 Z2938 121),Z4112⟩⟩,⟨⟨Z161,(R u37 (R u1 Z1666 1) 37),Z2412,(R u96 Z3305 96)⟩,⟨Z516,Z1867,Z2642,Z3897⟩,⟨Z946,Z2034,Z2823,(R Z4025 u84 84)⟩,⟨(R Z1231 u84 84),Z2254,(R u57 Z2954 57),Z4129⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4155,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R u91 (R Z1393 u75 75) 91) u95 95),Z2330,(R u121 (R u91 Z3040 91) 121)⟩,⟨(R Z374 u136 136),Z1752,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3430⟩,⟨Z656,(R u37 Z1910 37),Z2666,Z3934⟩,⟨(R u85 Z1068 85),Z2062,(R (R Z2884 u64 64) u184 184),Z4049⟩⟩,⟨⟨(R u65 Z64 65),(R Z1521 u32 32),Z2366,(R (R Z3180 u64 64) u190 190)⟩,⟨(R u65 Z437 65),Z1787,(R u121 Z2516 121),Z3613⟩,⟨Z730,(R u37 Z1960 37),(R u101 (R u85 Z2745 85) 101),Z3954⟩,⟨(R u85 Z1111 85),(R (R Z2140 u44 44) u170 170),(R u57 Z2923 57),Z4096⟩⟩,⟨⟨(R u1 Z104 1),Z1573,Z2388,(R (R Z3235 u64 64) u191 191)⟩,⟨Z496,(R (R Z1844 u44 44) u164 164),Z2592,Z3810⟩,⟨(R u21 (R u1 Z847 1) 21),Z2011,Z2795,Z3983⟩,⟨Z1189,(R (R Z2195 u44 44) u171 171),(R u121 Z2942 121),Z4116⟩⟩,⟨⟨Z178,(R u101 (R u65 Z1692 65) 101),Z2417,Z3317⟩,⟨Z530,(R u37 Z1878 37),Z2648,Z3908⟩,⟨(R u91 Z980 91),Z2044,Z2830,(R Z4029 u84 84)⟩,⟨(R u121 Z1268 121),Z2262,(R u121 Z2978 121),Z4134⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4161,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1447,Z2341,(R u57 Z3111 57)⟩,⟨Z386,Z1757,Z2472,Z3517⟩,⟨Z671,(R u101 Z1932 101),Z2679,Z3939⟩,⟨(R u21 Z1080 21),(R u57 Z2070 57),Z2895,Z4082⟩⟩,⟨⟨(R u65 Z68 65),Z1532,Z2373,(R (R Z3184 u64 64) u190 190)⟩,⟨Z466,Z1797,(R Z2562 u178 178),Z3645⟩,⟨(R (R Z772 u75 75) u80 80),(R u37 Z1971 37),Z2767,Z3959⟩,⟨(R u21 Z1131 21),Z2164,(R u121 Z2930 121),Z4102⟩⟩,⟨⟨(R u65 Z126 65),(R u96 Z1647 96),Z2394,(R Z3260 u95 95)⟩,⟨Z500,Z1855,(R Z2615 u179 179),Z3823⟩,⟨Z927,Z2022,Z2802,Z4013⟩,⟨Z1198,(R Z2218 u75 75),Z2946,Z4120⟩⟩,⟨⟨(R Z188 u84 84),Z1712,Z2425,Z3322⟩,⟨Z606,(R u101 Z1891 101),(R u60 Z2652 60),Z3919⟩,⟨(R u28 Z991 28),Z2048,Z2840,Z4036⟩,⟨Z1288,(R Z2272 u124 124),(R u121 Z2982 121),Z4139⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1478 85),Z2346,(R u121 Z3132 121)⟩,⟨(R Z400 u80 80),Z1763,Z2482,Z3525⟩,⟨Z702,(R u101 Z1937 101),(R (R Z2698 u84 84) u124 124),Z3944⟩,⟨(R u85 Z1103 85),(R u121 Z2093 121),Z2908,Z4086⟩⟩,⟨⟨(R u1 Z90 1),(R u96 Z1539 96),Z2377,Z3206⟩,⟨Z478,Z1808,Z2580,Z3665⟩,⟨Z781,(R u101 Z1987 101),Z2773,Z3967⟩,⟨(R Z1154 u151 151),Z2168,(R u121 Z2934 121),Z4106⟩⟩,⟨⟨Z151,(R u96 (R (R Z1656 u80 80) u95 95) 96),Z2401,(R u96 Z3294 96)⟩,⟨Z504,Z1861,Z2627,Z3866⟩,⟨(R (R Z932 u81 81) u84 84),Z2028,Z2811,(R Z4021 u84 84)⟩,⟨Z1218,(R Z2222 u75 75),(R u60 (R u57 Z2950 57) 60),Z4125⟩⟩,⟨⟨Z287,Z1728,Z2429,Z3412⟩,⟨(R (R Z615 u75 75) u92 92),(R u101 Z1896 101),(R u60 Z2656 60),Z3926⟩,⟨(R Z1012 u148 148),Z2052,Z2850,Z4040⟩,⟨(R Z1337 u92 92),(R u101 Z2304 101),(R u60 (R u57 Z3002 57) 60),Z4143⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4150,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R (R u91 (R Z1390 u75 75) 91) u92 92) u95 95),(R u101 Z2317 101),(R u121 Z3037 121)⟩,⟨Z335,Z1749,Z2444,Z3425⟩,⟨Z648,(R u37 Z1906 37),Z2663,Z3931⟩,⟨(R u85 Z1062 85),Z2059,Z2862,Z4045⟩⟩,⟨⟨(R u1 Z44 1),Z1518,Z2361,Z3158⟩,⟨Z406,Z1774,Z2488,Z3604⟩,⟨(R Z721 u80 80),Z1957,(R u37 (R u21 Z2720 21) 37),Z3951⟩,⟨(R u85 Z1108 85),Z2117,(R u57 Z2917 57),Z4092⟩⟩,⟨⟨(R u1 Z101 1),Z1545,Z2383,Z3211⟩,⟨Z491,(R (R Z1839 u44 44) u164 164),Z2589,Z3752⟩,⟨Z795,(R u101 Z1998 101),Z2791,Z3979⟩,⟨(R u85 Z1171 85),(R (R Z2192 u44 44) u171 171),(R u121 Z2939 121),Z4113⟩⟩,⟨⟨Z172,(R u37 (R u1 Z1672 1) 37),Z2413,(R u96 Z3306 96)⟩,⟨Z519,Z1868,Z2644,(R Z3900 u84 84)⟩,⟨(R Z957 u27 27),Z2035,Z2824,(R Z4026 u84 84)⟩,⟨Z1235,Z2256,(R u57 Z2955 57),Z4131⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4158,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u60 (R u28 Z1409 28) 60),Z2332,(R u121 (R u91 Z3041 91) 121)⟩,⟨(R Z376 u136 136),Z1753,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3471⟩,⟨Z657,(R u37 Z1911 37),(R u60 Z2667 60),Z3935⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2063,(R (R Z2885 u64 64) u184 184),Z4079⟩⟩,⟨⟨(R u65 Z65 65),(R u96 Z1527 96),Z2368,(R (R Z3181 u64 64) u190 190)⟩,⟨(R u65 Z440 65),Z1788,Z2541,Z3632⟩,⟨Z741,(R u37 Z1961 37),(R u101 (R u85 Z2746 85) 101),Z3955⟩,⟨(R u85 Z1112 85),(R (R Z2141 u44 44) u170 170),(R u57 Z2924 57),Z4099⟩⟩,⟨⟨(R u65 Z115 65),(R (R Z1574 u27 27) u32 32),Z2389,(R (R Z3236 u64 64) u191 191)⟩,⟨Z497,Z1846,Z2593,Z3816⟩,⟨(R u21 (R u1 Z849 1) 21),Z2016,Z2796,Z3995⟩,⟨Z1192,Z2201,(R u121 Z2943 121),Z4117⟩⟩,⟨⟨Z180,(R u101 (R u65 Z1698 65) 101),Z2420,Z3318⟩,⟨(R Z533 u27 27),(R u37 (R Z1888 u5 5) 37),(R u60 Z2649 60),Z3913⟩,⟨Z981,Z2045,Z2837,(R Z4030 u84 84)⟩,⟨(R u121 Z1271 121),Z2264,(R u121 Z2979 121),Z4135⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4163,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1449 21),Z2342,(R u57 Z3112 57)⟩,⟨Z389,Z1758,Z2473,Z3519⟩,⟨Z674,(R u101 Z1933 101),Z2685,Z3940⟩,⟨(R u21 Z1081 21),(R u57 Z2074 57),Z2903,Z4083⟩⟩,⟨⟨(R u65 Z69 65),Z1533,Z2374,Z3198⟩,⟨Z472,Z1799,(R Z2563 u178 178),Z3651⟩,⟨(R (R (R Z773 u75 75) u80 80) u95 95),(R u37 Z1972 37),Z2768,Z3960⟩,⟨(R u21 Z1133 21),Z2165,(R u121 Z2931 121),Z4103⟩⟩,⟨⟨(R u65 Z130 65),(R u96 (R (R (R Z1653 u80 80) u92 92) u95 95) 96),Z2395,(R Z3261 u95 95)⟩,⟨Z501,Z1857,(R Z2616 u179 179),Z3824⟩,⟨Z928,Z2023,Z2803,Z4015⟩,⟨Z1201,(R Z2219 u75 75),(R u60 (R u57 Z2947 57) 60),Z4122⟩⟩,⟨⟨(R Z190 u84 84),Z1723,Z2426,Z3326⟩,⟨(R (R (R Z612 u75 75) u80 80) u92 92),(R u101 Z1892 101),Z2653,Z3920⟩,⟨(R u28 Z994 28),Z2049,Z2841,Z4037⟩,⟨Z1322,(R Z2275 u124 124),Z2999,Z4140⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1496 u95 95),Z2348,(R u121 Z3137 121)⟩,⟨(R Z401 u80 80),Z1765,(R Z2484 u80 80),Z3561⟩,⟨Z706,(R u101 Z1938 101),(R (R Z2699 u84 84) u124 124),Z3947⟩,⟨(R u85 Z1104 85),(R u121 Z2096 121),Z2910,Z4087⟩⟩,⟨⟨(R u1 Z91 1),(R u96 Z1540 96),Z2378,Z3207⟩,⟨Z480,Z1811,Z2583,Z3668⟩,⟨Z784,(R u101 Z1988 101),Z2776,Z3968⟩,⟨(R u85 Z1156 85),Z2169,(R u121 Z2935 121),Z4107⟩⟩,⟨⟨Z157,(R u96 (R (R (R Z1657 u80 80) u92 92) u95 95) 96),Z2408,Z3298⟩,⟨Z505,Z1864,Z2630,Z3868⟩,⟨Z936,Z2029,Z2812,(R Z4022 u84 84)⟩,⟨(R u96 Z1222 96),Z2250,(R u57 Z2951 57),Z4126⟩⟩,⟨⟨Z288,Z1729,Z2432,Z3415⟩,⟨(R (R (R Z616 u75 75) u80 80) u92 92),(R u101 Z1898 101),(R u60 Z2658 60),Z3927⟩,⟨(R u21 Z1044 21),Z2054,Z2852,Z4041⟩,⟨(R Z1338 u92 92),(R u101 Z2307 101),(R u57 Z3010 57),Z4144⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4152,(R u1 Z11 1),(R u1 Z11 1)⟩,(R (R u91 (R Z1391 u75 75) 91) u92 92),Z2325,(R u121 (R u91 Z3038 91) 121)⟩,⟨Z336,Z1750,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3427⟩,⟨Z651,(R u37 Z1907 37),(R u60 Z2664 60),Z3932⟩,⟨(R u85 Z1064 85),Z2060,(R (R Z2880 u64 64) u184 184),Z4046⟩⟩,⟨⟨(R u65 Z62 65),Z1519,Z2362,Z3167⟩,⟨(R u1 Z408 1),Z1782,(R u57 Z2490 57),Z3611⟩,⟨(R Z723 u80 80),Z1958,(R u101 (R u85 Z2736 85) 101),Z3952⟩,⟨(R u85 Z1109 85),Z2135,(R u57 Z2919 57),Z4093⟩⟩,⟨⟨(R u1 Z102 1),Z1551,Z2385,(R (R Z3232 u64 64) u191 191)⟩,⟨Z492,(R (R Z1842 u44 44) u164 164),Z2590,Z3756⟩,⟨(R Z798 u32 32),(R u101 Z1999 101),Z2792,Z3980⟩,⟨Z1182,(R (R Z2193 u44 44) u171 171),(R u121 Z2940 121),Z4114⟩⟩,⟨⟨Z174,(R u37 (R u1 Z1677 1) 37),Z2414,(R u96 Z3310 96)⟩,⟨Z521,Z1869,Z2646,Z3901⟩,⟨(R Z962 u27 27),Z2042,Z2827,(R Z4027 u84 84)⟩,⟨(R Z1256 u27 27),Z2258,(R u57 Z2956 57),Z4132⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4159,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u60 (R u28 Z1410 28) 60),Z2339,Z3105⟩,⟨Z383,Z1754,Z2464,Z3501⟩,⟨Z660,(R u37 Z1912 37),Z2674,Z3936⟩,⟨Z1076,Z2064,Z2887,Z4080⟩⟩,⟨⟨(R u65 Z66 65),(R u96 Z1529 96),Z2369,(R (R Z3182 u64 64) u190 190)⟩,⟨(R Z455 u75 75),Z1791,Z2547,Z3635⟩,⟨Z765,(R u37 Z1969 37),Z2753,Z3956⟩,⟨Z1129,(R (R Z2143 u44 44) u170 170),(R u57 Z2926 57),Z4100⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1576 u27 27) u32 32),Z2390,Z3258⟩,⟨Z498,Z1848,Z2594,Z3820⟩,⟨Z883,Z2019,Z2797,Z3997⟩,⟨Z1194,Z2204,(R u121 Z2944 121),Z4118⟩⟩,⟨⟨Z182,(R u101 (R u65 Z1703 65) 101),Z2421,Z3319⟩,⟨Z565,(R u101 Z1889 101),Z2650,Z3916⟩,⟨(R u91 Z982 91),Z2046,Z2838,(R Z4032 u84 84)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z2267,(R u121 Z2980 121),Z4136⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4164,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1452 21),Z2343,(R u57 Z3117 57)⟩,⟨Z391,Z1760,Z2475,Z3521⟩,⟨Z683,(R u101 Z1934 101),(R (R Z2695 u84 84) u124 124),Z3941⟩,⟨(R u21 Z1083 21),(R u57 Z2076 57),Z2906,Z4084⟩⟩,⟨⟨(R u65 Z71 65),(R u96 Z1537 96),Z2375,Z3199⟩,⟨Z475,Z1800,(R Z2565 u178 178),Z3661⟩,⟨(R (R Z774 u80 80) u95 95),(R u101 Z1985 101),Z2770,(R Z3963 u84 84)⟩,⟨(R u21 Z1142 21),Z2166,(R u121 Z2932 121),Z4104⟩⟩,⟨⟨Z141,(R u96 (R (R Z1654 u92 92) u95 95) 96),Z2399,(R Z3262 u95 95)⟩,⟨Z502,Z1858,(R Z2618 u179 179),Z3825⟩,⟨Z929,Z2025,Z2804,(R Z4017 u84 84)⟩,⟨(R u96 Z1216 96),(R Z2220 u75 75),(R u60 (R u57 Z2948 57) 60),Z4123⟩⟩,⟨⟨(R Z191 u84 84),Z1724,Z2427,Z3327⟩,⟨(R (R Z613 u75 75) u80 80),(R u101 Z1894 101),Z2654,(R Z3922 u84 84)⟩,⟨(R u28 Z1000 28),Z2050,Z2842,Z4038⟩,⟨(R Z1335 u92 92),Z2276,(R u60 (R u57 Z3000 57) 60),Z4141⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1500,Z2356,(R u121 Z3138 121)⟩,⟨(R Z403 u80 80),Z1770,(R Z2485 u80 80),Z3598⟩,⟨Z715,(R u101 Z1939 101),(R u37 (R u21 Z2710 21) 37),Z3948⟩,⟨(R u85 Z1105 85),(R u121 Z2100 121),Z2911,Z4088⟩⟩,⟨⟨(R u1 Z92 1),(R u96 Z1541 96),Z2379,Z3208⟩,⟨Z486,Z1813,Z2586,Z3670⟩,⟨Z786,(R u101 Z1995 101),Z2777,Z3971⟩,⟨(R u85 Z1159 85),Z2170,(R u121 Z2936 121),Z4109⟩⟩,⟨⟨Z159,(R u96 (R (R Z1658 u80 80) u92 92) 96),Z2409,(R u96 Z3299 96)⟩,⟨Z507,Z1865,Z2639,Z3895⟩,⟨Z942,Z2030,Z2813,(R Z4023 u84 84)⟩,⟨(R u96 Z1223 96),Z2251,(R u57 Z2952 57),Z4127⟩⟩,⟨⟨(R Z298 u69 69),Z1732,Z2435,Z3418⟩,⟨(R (R Z617 u80 80) u92 92),(R u101 Z1901 101),Z2660,Z3928⟩,⟨(R u21 Z1050 21),Z2056,Z2855,Z4042⟩,⟨(R Z1340 u92 92),(R u101 Z2310 101),(R u57 Z3011 57),Z4146⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4153,(R u1 Z16 1),(R u1 Z16 1)⟩,(R (R (R u91 (R Z1392 u75 75) 91) u92 92) u95 95),Z2329,(R u121 Z3039 121)⟩,⟨(R Z349 u69 69),Z1751,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3428⟩,⟨Z654,(R u37 Z1908 37),(R u60 Z2665 60),Z3933⟩,⟨(R u85 Z1066 85),Z2061,(R (R Z2881 u64 64) u184 184),Z4048⟩⟩,⟨⟨(R u65 Z63 65),Z1520,Z2365,(R (R Z3179 u64 64) u190 190)⟩,⟨(R u1 Z414 1),Z1785,Z2511,Z3612⟩,⟨Z724,(R u37 Z1959 37),(R u101 (R u85 Z2742 85) 101),Z3953⟩,⟨(R u85 Z1110 85),(R (R Z2138 u44 44) u170 170),(R u57 Z2921 57),Z4095⟩⟩,⟨⟨(R u1 Z103 1),Z1569,Z2387,(R (R Z3234 u64 64) u191 191)⟩,⟨Z495,(R (R Z1843 u44 44) u164 164),Z2591,Z3773⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z2000 101),Z2793,(R Z3981 u84 84)⟩,⟨Z1188,(R (R Z2194 u44 44) u171 171),(R u121 Z2941 121),Z4115⟩⟩,⟨⟨Z176,(R u37 (R u1 Z1678 1) 37),Z2416,(R Z3311 u124 124)⟩,⟨Z525,Z1870,Z2647,Z3905⟩,⟨(R u91 Z979 91),Z2043,Z2829,(R Z4028 u84 84)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z2260,(R u121 Z2977 121),Z4133⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4160,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u60 (R u28 Z1414 28) 60),Z2340,(R u57 Z3106 57)⟩,⟨Z385,Z1755,Z2467,Z3506⟩,⟨(R Z669 u69 69),(R u37 Z1913 37),Z2676,Z3938⟩,⟨(R u21 Z1078 21),(R u57 Z2067 57),Z2894,Z4081⟩⟩,⟨⟨(R u65 Z67 65),(R u96 Z1530 96),Z2372,(R Z3183 u190 190)⟩,⟨Z459,Z1796,Z2560,Z3644⟩,⟨(R (R (R Z771 u75 75) u80 80) u95 95),(R u37 Z1970 37),Z2764,Z3957⟩,⟨(R u21 Z1130 21),Z2154,(R (R u57 Z2929 57) u185 185),Z4101⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1578 u27 27) u32 32),Z2392,(R Z3259 u95 95)⟩,⟨Z499,Z1851,Z2613,Z3822⟩,⟨Z898,Z2020,Z2798,Z3999⟩,⟨Z1195,Z2217,(R u121 Z2945 121),Z4119⟩⟩,⟨⟨Z185,(R u101 (R u65 Z1704 65) 101),Z2424,Z3321⟩,⟨Z570,(R u101 Z1890 101),Z2651,Z3918⟩,⟨(R (R Z985 u81 81) u84 84),Z2047,Z2839,(R Z4033 u84 84)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z2270 u124 124),(R u121 Z2981 121),Z4137⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4167,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u21 Z1456 21),Z2345,(R u57 Z3118 57)⟩,⟨Z398,Z1761,Z2478,Z3524⟩,⟨Z688,(R u101 Z1936 101),(R (R Z2697 u84 84) u124 124),(R Z3943 u84 84)⟩,⟨(R u21 Z1085 21),(R u57 Z2080 57),Z2907,Z4085⟩⟩,⟨⟨Z88,(R u96 Z1538 96),Z2376,Z3205⟩,⟨Z477,Z1801,Z2574,Z3663⟩,⟨(R (R (R Z775 u75 75) u80 80) u95 95),(R u101 Z1986 101),Z2771,Z3964⟩,⟨(R u21 Z1144 21),Z2167,(R u121 Z2933 121),Z4105⟩⟩,⟨⟨Z147,(R u96 (R (R (R Z1655 u80 80) u92 92) u95 95) 96),Z2400,(R Z3263 u95 95)⟩,⟨Z503,Z1859,(R Z2619 u179 179),Z3854⟩,⟨(R (R Z930 u81 81) u84 84),Z2026,Z2806,(R Z4020 u84 84)⟩,⟨(R u96 Z1217 96),(R Z2221 u75 75),(R u60 (R u57 Z2949 57) 60),Z4124⟩⟩,⟨⟨Z284,Z1726,Z2428,Z3328⟩,⟨(R (R (R Z614 u75 75) u80 80) u92 92),(R u101 Z1895 101),(R u60 Z2655 60),Z3923⟩,⟨(R u28 Z1006 28),Z2051,Z2849,Z4039⟩,⟨(R Z1336 u92 92),(R Z2299 u173 173),(R u60 (R u57 Z3001 57) 60),Z4142⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1507,Z2358,(R u121 Z3143 121)⟩,⟨(R Z404 u80 80),Z1771,(R Z2486 u80 80),Z3599⟩,⟨(R Z718 u80 80),(R u101 Z1940 101),(R u37 (R u21 Z2716 21) 37),Z3949⟩,⟨(R u85 Z1106 85),(R u121 Z2102 121),(R u57 Z2915 57),Z4089⟩⟩,⟨⟨(R u1 Z99 1),(R u96 Z1542 96),Z2381,Z3209⟩,⟨Z488,Z1814,Z2587,Z3689⟩,⟨Z790,(R u101 Z1996 101),Z2778,Z3972⟩,⟨(R u85 Z1167 85),Z2181,(R u121 Z2937 121),Z4110⟩⟩,⟨⟨Z160,Z1659,Z2411,(R u96 Z3300 96)⟩,⟨Z510,Z1866,Z2641,Z3896⟩,⟨Z943,Z2031,Z2814,(R Z4024 u84 84)⟩,⟨(R u96 Z1228 96),Z2253,(R u57 Z2953 57),Z4128⟩⟩,⟨⟨Z331,Z1735,Z2437,Z3420⟩,⟨Z645,(R u101 (R Z1904 u69 69) 101),(R u60 Z2661 60),Z3929⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2057,Z2856,Z4043⟩,⟨(R (R (R u91 (R Z1388 u75 75) 91) u92 92) u95 95),(R u101 Z2311 101),(R u57 Z3013 57),Z4147⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)

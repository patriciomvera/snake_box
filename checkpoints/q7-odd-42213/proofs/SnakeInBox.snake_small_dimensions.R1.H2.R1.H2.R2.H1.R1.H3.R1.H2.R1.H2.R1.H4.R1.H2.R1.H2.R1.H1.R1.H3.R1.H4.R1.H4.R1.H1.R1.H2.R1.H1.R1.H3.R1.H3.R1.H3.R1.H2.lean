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
private def s2719864 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 116557896908816) (lf 57349) (lf 57349)) (lf 1925307) (lf 53331750412305) (lf 909419)) (node (node (lf 110511187370117) (lf 1925155) (lf 110511187370117) (lf 110511187370117)) (lf 4279914870218672078868) (lf 531476438915366934) (lf 9445818464107210014896)) (node (node (lf 99516339626117) (lf 138552827412566) (lf 99516339626117) (lf 99516339626117)) (lf 1613893) (lf 139103322218709) (lf 8523849851)) (node (lf 53328528793629) (lf 7969930299079227113608) (lf 141302345474265) (lf 3326235))) (node (node (node (lf 1409359877) (lf 117657945423896) (lf 1409359877) (lf 1409359877)) (lf 15906349229) (lf 132505178595473) (lf 110016824868412175078228012)) (node (node (lf 87420906365063) (lf 139650057355316) (lf 87420906365063) (lf 87420906365063)) (lf 8254890043) (lf 119311441666201) (lf 4501537042519412064306)) (node (node (lf 18143619751945) (lf 15772467302) (lf 18143619751945) (lf 18143619751945)) (lf 125907571875973) (lf 53332690034775) (lf 563017031415988284)) (node (lf 10773132750418740527108) (lf 1695939) (lf 59930162274341) (lf 3326257))) (node (node (node (lf 7231862348606289805445) (lf 117658213859356) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 62125695672337) (lf 1728595) (lf 69826572574799)) (node (node (lf 1204243) (lf 1925315) (lf 1204243) (lf 1204243)) (lf 139100906021045) (lf 14832853203) (lf 9224480056518695862450)) (node (lf 102815008776339) (lf 98531217785703672605851654) (lf 105784551419033653416149022) (lf 572022031244836926)) (node (lf 1368199) (lf 14027432077) (lf 4353900032388126785574) (lf 3342663))) (node (node (node (lf 40133315338247) (lf 126454441230366) (lf 40133315338247) (lf 40133315338247)) (lf 1466419) (lf 522464291522641940) (lf 8855513644349823500462)) (node (node (lf 46732801187861) (lf 139651399532616) (lf 46732801187861) (lf 46732801187861)) (lf 17248526513) (lf 68725987057741) (lf 16443547829)) (node (lf 990878240020267148) (lf 44535120453701) (lf 122609976598687) (lf 1157564759124345056)) (node (lf 96768164659336) (lf 7449731087) (lf 7584161893) (lf 3309933)))) (node (node (node (node (lf 286727) (lf 15771762704) (lf 286727) (lf 286727)) (lf 4094042157) (lf 53331750395921) (lf 1958123)) (node (node (lf 13490069641) (lf 12080144436) (lf 13490069641) (lf 13490069641)) (lf 1098977826827436180) (lf 135804653084887) (lf 9445818463007429755056)) (node (node (lf 6641530511650192507012) (lf 15033262176) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 46734143692805) (lf 139103322218653) (lf 8523833403)) (node (lf 18143888220177) (lf 8560262142083443753096) (lf 1153045214564942040) (lf 3260709))) (node (node (node (lf 4630814725) (lf 10201423896) (lf 4630814725) (lf 4630814725)) (lf 4228259887) (lf 132506252353741) (lf 139104396091597)) (node (node (lf 113811198713999) (lf 14228676692) (lf 113811198713999) (lf 113811198713999)) (lf 1126003273486450842) (lf 123709622395033) (lf 2007251)) (node (node (lf 10268868744) (lf 16107044971) (lf 10268868744) (lf 10268868744)) (lf 8412634141899923931268) (lf 69825498701911) (lf 139104127525053)) (node (lf 12148056197) (lf 1925339) (lf 4280131071041755185188) (lf 3309885))) (node (node (node (lf 4764803079) (lf 10469859356) (lf 4764803079) (lf 4764803079)) (lf 16174686383) (lf 6107619411) (lf 110620845065368920025317422)) (node (node (lf 12013707411) (lf 16913031292) (lf 12013707411) (lf 12013707411)) (lf 16980091061) (lf 16846151899) (lf 958549)) (node (lf 981886983818403986) (lf 113812943986823) (lf 140202833862875) (lf 1153061709118554334)) (node (lf 15503581351) (lf 15906611405) (lf 9076870068535266394310) (lf 3260747))) (node (node (node (lf 40133852209157) (lf 138549069316126) (lf 40133852209157) (lf 40133852209157)) (lf 12550840499) (lf 121510330671253) (lf 62129856946257)) (node (node (lf 86321931657363) (lf 126458065109076) (lf 86321931657363) (lf 86321931657363)) (lf 17181409456) (lf 68725718556701) (lf 974951)) (node (lf 1302559) (lf 468418346611163204) (lf 8265145767599913156766) (lf 3227907)) (node (lf 127555161342088) (lf 16040730831) (lf 132506789404901) (lf 3309935)))) (node (node (node (node (lf 1106053) (lf 85772107743256) (lf 1106053) (lf 1106053)) (lf 7315365933) (lf 62128917192721) (lf 68727060930661)) (node (node (lf 86321394720901) (lf 117659824472116) (lf 86321394720901) (lf 86321394720901)) (lf 2015410) (lf 1108004270019068102) (lf 1007735)) (node (node (lf 47830836387863) (lf 139653010145376) (lf 47830836387863) (lf 47830836387863)) (lf 97926090784102505085681668) (lf 139103053652125) (lf 17114816731)) (node (lf 10625473221738958618640) (lf 647235) (lf 1859683) (lf 3260711))) (node (node (node (lf 11074084997) (lf 139648178307096) (lf 11074084997) (lf 11074084997)) (lf 7449600047) (lf 132505178546321) (lf 139104127590573)) (node (node (lf 1187857) (lf 15033983072) (lf 1187857) (lf 1187857)) (lf 68723570810925) (lf 1008925627905540248) (lf 2023635)) (node (node (lf 14496768136) (lf 17046683755) (lf 14496768136) (lf 14496768136)) (lf 56630151028807) (lf 69825498701855) (lf 9445872513899808129212)) (node (lf 125905692565637) (lf 6241787981) (lf 9003056068993060733092) (lf 3350935))) (node (node (node (lf 9597689991) (lf 139648446742556) (lf 9597689991) (lf 9597689991)) (lf 11879686289) (lf 14295916691) (lf 132507192058031)) (node (node (lf 46730922074131) (lf 117661166649416) (lf 46730922074131) (lf 46730922074131)) (lf 103915996946589) (lf 53332555817045) (lf 8389566517)) (node (lf 33537319477269) (lf 127008023109831) (lf 123710025162911) (lf 141304359002337)) (node (lf 15637733541) (lf 1695823) (lf 9076870067985174806694) (lf 3342673))) (node (node (node (lf 110510650499207) (lf 1597475) (lf 110510650499207) (lf 110510650499207)) (lf 12550824083) (lf 9003002018649834406036) (lf 508967238281003056)) (node (node (lf 117108525670547) (lf 138552693194836) (lf 117108525670547) (lf 117108525670547)) (lf 565315) (lf 105181121517887267174711324) (lf 7986798679)) (node (lf 34636696870935) (lf 119310502125765) (lf 53332690051105) (lf 3326211)) (node (lf 876591) (lf 13893165199) (lf 16175145191) (lf 3219847)))) (node (node (node (node (lf 1597575) (lf 10201096216) (lf 1597575) (lf 1597575)) (lf 15906250925) (lf 132505178595529) (lf 68727060930605)) (node (node (lf 112710479093893) (lf 12080472116) (lf 112710479093893) (lf 112710479093893)) (lf 434201) (lf 119311441764553) (lf 1007715)) (node (node (lf 10256524826167014998022) (lf 131956697071716) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 125907840344261) (lf 9298167940976811278492) (lf 68727732019293)) (node (lf 811043) (lf 1695949) (lf 1053968771944571074) (lf 3195179))) (node (node (node (lf 13221601413) (lf 10469531676) (lf 13221601413) (lf 13221601413)) (lf 16040452263) (lf 8855378520966094717072) (lf 1957999)) (node (node (lf 936828446616682632) (lf 15436636262) (lf 936828446616682632) (lf 936828446616682632)) (lf 12685107381) (lf 6376087635) (lf 2056371)) (node (node (lf 102815008792731) (lf 139654889193596) (lf 102815008792731) (lf 102815008792731)) (lf 56630687948871) (lf 69825364418639) (lf 572024230805094494)) (node (lf 1324083581831888902) (lf 7315628109) (lf 61029942616135) (lf 3342661))) (node (node (node (lf 13355835527) (lf 116558836432926) (lf 13355835527) (lf 13355835527)) (lf 1450129) (lf 1744981) (lf 140203773452495)) (node (node (lf 46730922074117) (lf 13422649416) (lf 46730922074117) (lf 46730922074117)) (lf 9298010295745849426076) (lf 68725718605853) (lf 16980549861)) (node (lf 3394471143134332092428) (lf 8486430125394151096454) (lf 140202699612375) (lf 141304224686305)) (node (lf 11879620745) (lf 6375989319) (lf 57731273498697) (lf 3318163))) (node (node (node (lf 84122371432581) (lf 15033172003) (lf 84122371432581) (lf 84122371432581)) (lf 4094074917) (lf 1761367) (lf 132507192107185)) (node (node (lf 117108525703317) (lf 126458199326806) (lf 117108525703317) (lf 117108525703317)) (lf 1614019) (lf 139103053766869) (lf 16577781975)) (node (lf 122056462254222) (lf 119310502109321) (lf 53332622835744) (lf 3227925)) (node (lf 1532077) (lf 1712209) (lf 15638241481) (lf 9663963152))))) (node (node (node (node (node (lf 286725) (lf 117657408552976) (lf 286725) (lf 286725)) (lf 128655344124076) (lf 53331750395977) (lf 876643)) (node (node (lf 13490004101) (lf 16107044899) (lf 13490004101) (lf 13490004101)) (lf 846776247694688404) (lf 531472590289027094) (lf 8892402629997261095088)) (node (node (lf 117108525670533) (lf 139652339056726) (lf 117108525670533) (lf 117108525670533)) (lf 46734412161093) (lf 123709890928797) (lf 8389615707)) (node (lf 18144022437905) (lf 8560226109437932765320) (lf 141302345474257) (lf 3326241))) (node (node (node (lf 4630585349) (lf 123155503644696) (lf 4630585349) (lf 4630585349)) (lf 15906218125) (lf 123709085556937) (lf 139104396091621)) (node (node (lf 113809185431687) (lf 13422362691) (lf 113809185431687) (lf 113809185431687)) (lf 4228341811) (lf 123709622493385) (lf 2023669)) (node (node (lf 1677893641) (lf 131956831289446) (lf 1677893641) (lf 1677893641)) (lf 125908377247941) (lf 69825498701915) (lf 563017030879117372)) (node (lf 12148121765) (lf 1794255) (lf 4280131071041755430980) (lf 3277107))) (node (node (node (lf 1105927) (lf 123155772080156) (lf 1105927) (lf 1105927)) (lf 1369121227842879504) (lf 5839167571) (lf 69826572574767)) (node (node (lf 1543675923) (lf 16107044931) (lf 1543675923) (lf 1543675923)) (lf 139100906021021) (lf 16846135515) (lf 2007157)) (node (lf 120407194820755) (lf 98531217821735768159698950) (lf 105785658228184424664121374) (lf 9445881521099734106334)) (node (lf 1892519) (lf 14832738501) (lf 4353927054535982366758) (lf 3162443))) (node (node (node (lf 40133852209159) (lf 10604077086) (lf 40133852209159) (lf 40133852209159)) (lf 3557187603) (lf 522468140014665748) (lf 9372026984762365821102)) (node (node (lf 46732801122309) (lf 117661971955796) (lf 46732801122309) (lf 46732801122309)) (lf 1540272) (lf 53332555702301) (lf 16443416757)) (node (lf 990895282651873428) (lf 57729259987013) (lf 140202699579551) (lf 3162371)) (node (lf 127555161342116) (lf 4058707078566841466894) (lf 62129454227529) (lf 3211631)))) (node (node (node (node (lf 548871) (lf 131951059927056) (lf 548871) (lf 548871)) (lf 7315267629) (lf 62128917192777) (lf 1925347)) (node (node (lf 13490135177) (lf 13087703092) (lf 13490135177) (lf 13490135177)) (lf 1098981675319459988) (lf 9076798002144061571270) (lf 1007733)) (node (node (lf 7822122132367603810436) (lf 15772418144) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 55530236715013) (lf 139103053717709) (lf 17114833147)) (node (lf 53328528777241) (lf 647245) (lf 1153045214564942032) (lf 3309861))) (node (node (node (lf 2508919334607006007301) (lf 15771828248) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 7449485359) (lf 123709085556881) (lf 139104396091565)) (node (node (lf 113810124955783) (lf 14362001475) (lf 113810124955783) (lf 113810124955783)) (lf 1548349) (lf 1008925627905638600) (lf 2007219)) (node (node (lf 118757524668552) (lf 16108052592) (lf 118757524668552) (lf 118757524668552)) (lf 8412670172895966150788) (lf 53332690001951) (lf 9445872513900345131228)) (node (lf 15369412773) (lf 1053962173398220994) (lf 9003074085041039229124) (lf 3211583))) (node (node (node (lf 2617434119) (lf 15771861020) (lf 2617434119) (lf 2617434119)) (lf 11879702673) (lf 5839151123) (lf 110621361578709332567638062)) (node (node (lf 945853788618653843) (lf 17046683715) (lf 945853788618653843) (lf 945853788618653843)) (lf 12684992669) (lf 14967070875) (lf 958517)) (node (lf 981886983952621714) (lf 127008023060679) (lf 123710025195679) (lf 1153061708850118878)) (node (lf 15503515783) (lf 14832738445) (lf 9076870068535266394278) (lf 3293515))) (node (node (node (lf 40133852274697) (lf 139648580960286) (lf 40133852274697) (lf 40133852274697)) (lf 12148170899) (lf 134705007206549) (lf 62129722695729)) (node (node (lf 99516071190675) (lf 14227955796) (lf 99516071190675) (lf 99516071190675)) (lf 2097328) (lf 68725718491165) (lf 974935)) (node (lf 34636831121435) (lf 468414498119122952) (lf 9371954918371161129118) (lf 3252619)) (node (lf 127555161325704) (lf 14027448463) (lf 128108608659657) (lf 3342703)))) (node (node (node (node (lf 1204357) (lf 86871619387416) (lf 1204357) (lf 1204357)) (lf 11879686309) (lf 101553901283135817486237712) (lf 62129722662989)) (node (node (lf 95117487743109) (lf 123157382692916) (lf 95117487743109) (lf 95117487743109)) (lf 16510238886) (lf 1108007568621101254) (lf 974947)) (node (node (lf 47830433718279) (lf 126459138850916) (lf 47830433718279) (lf 47830433718279)) (lf 97926681079912863791333380) (lf 9298167940976811344076) (lf 17114816699)) (node (lf 303139) (lf 745551) (lf 6913040483) (lf 3309863))) (node (node (node (lf 13221568645) (lf 86871887822876) (lf 13221568645) (lf 13221568645)) (lf 11879702695) (lf 132506252353681) (lf 8855504637150434525356)) (node (node (lf 114908697059469) (lf 15301640259) (lf 114908697059469) (lf 114908697059469)) (lf 68723570810909) (lf 1008925627771322520) (lf 2023603)) (node (node (lf 118757524668552) (lf 17047576702) (lf 118757524668552) (lf 118757524668552)) (lf 56630687899719) (lf 69825364451415) (lf 9335178535360133824700)) (node (lf 125906229436549) (lf 7315529805) (lf 9003074083391570215076) (lf 3178821))) (node (node (node (lf 11208302727) (lf 98966650126366) (lf 11208302727) (lf 11208302727)) (lf 16174686381) (lf 14698602707) (lf 140203907735759)) (node (node (lf 46732801122323) (lf 123158724870216) (lf 46732801122323) (lf 46732801122323)) (lf 139100905971885) (lf 68725987057755) (lf 7852564565)) (node (lf 51129505521685) (lf 118211393151111) (lf 140202833862863) (lf 17249067261)) (node (lf 11879637129) (lf 5436465223) (lf 1908841) (lf 3178845))) (node (node (node (lf 10268778631) (lf 13422362659) (lf 10268778631) (lf 10268778631)) (lf 1482805) (lf 9002984002601856041108) (lf 508967238012370992)) (node (node (lf 117110136283283) (lf 139652204838996) (lf 117110136283283) (lf 117110136283283)) (lf 581699) (lf 123709890978005) (lf 17114783975)) (node (lf 52231030431767) (lf 110514274869385) (lf 53332689952801) (lf 3350935)) (node (lf 876603) (lf 16040845519) (lf 15638257865) (lf 83572547584016)))) (node (node (node (node (lf 1597587) (lf 13087473688) (lf 1597587) (lf 1597587)) (lf 12684992677) (lf 114912858284177) (lf 68726792429645)) (node (node (lf 774704907479523460) (lf 15772057652) (lf 774704907479523460) (lf 774704907479523460)) (lf 1531963) (lf 119311441764505) (lf 1007699)) (node (node (lf 1253401) (lf 138553766936676) (lf 1253401) (lf 1253401)) (lf 112713432342661) (lf 9298154428528259072156) (lf 68727732019261)) (node (lf 1351717) (lf 1679555) (lf 1876069) (lf 3244331))) (node (node (node (lf 11074183301) (lf 13087506460) (lf 11074183301) (lf 11074183301)) (lf 16040452239) (lf 8855446076609906966672) (lf 69826572574823)) (node (node (lf 936845489248256140) (lf 876611) (lf 936845489248256140) (lf 936845489248256140)) (lf 12685107357) (lf 8255168603) (lf 1859795)) (node (lf 120407194837147) (lf 56630151012359) (lf 52232641437727) (lf 572024230805094462)) (node (lf 1433767) (lf 14027432133) (lf 61029808365639) (lf 3162439))) (node (node (node (lf 13356032135) (lf 117658348077086) (lf 13356032135) (lf 13356032135)) (lf 1974449) (lf 51132995510293) (lf 140203773452463)) (node (node (lf 46732801155093) (lf 15772221512) (lf 46732801155093) (lf 46732801155093)) (lf 69823216705567) (lf 53332555767885) (lf 16980549845)) (node (lf 121506572230797) (lf 8486466154191170060422) (lf 122610245099679) (lf 17249050865)) (node (lf 15637815461) (lf 7449731143) (lf 7584161895) (lf 3309923))) (node (node (node (lf 9731907717) (lf 15301640227) (lf 9731907717) (lf 9731907717)) (lf 4094074901) (lf 52232641372183) (lf 132507191877809)) (node (node (lf 99516071190661) (lf 14362173526) (lf 99516071190661) (lf 99516071190661)) (lf 1630403) (lf 121510733455517) (lf 2023655)) (node (lf 14899470490) (lf 128107668971721) (lf 53332488618016) (lf 3211543)) (node (lf 1925293) (lf 53331750412361) (lf 16175145161) (lf 98965710602256))))) (node (node (node (node (node (lf 548869) (lf 125353990062096) (lf 548869) (lf 548869)) (lf 1417261) (lf 62127843418185) (lf 1007723)) (node (node (lf 10268844169) (lf 16912449571) (lf 10268844169) (lf 10268844169)) (lf 1098981675319574692) (lf 531476438915268630) (lf 9445818464107209818288)) (node (node (lf 117110136348821) (lf 125359358771296) (lf 117110136348821) (lf 117110136348821)) (lf 55530505183301) (lf 139103322218701) (lf 8389615675)) (node (lf 53328528793625) (lf 8560262138234951729288) (lf 9445746397716005191888) (lf 3178789))) (node (node (node (lf 2483200005) (lf 125354526933016) (lf 2483200005) (lf 2483200005)) (lf 1433647) (lf 132505178579145) (lf 132507057823949)) (node (node (lf 96217938927759) (lf 13423370312) (lf 96217938927759) (lf 96217938927759)) (lf 8254906427) (lf 123709622493337) (lf 2056437)) (node (node (lf 2214797321) (lf 138553901154406) (lf 2214797321) (lf 2214797321)) (lf 125908377182341) (lf 53332690034719) (lf 563013732344234044)) (node (lf 11611185285) (lf 1925327) (lf 4280131071041755430948) (lf 3309875))) (node (node (node (lf 1543577607) (lf 125354795368476) (lf 1543577607) (lf 1543577607)) (lf 1450159) (lf 6107603027) (lf 69826438291535)) (node (node (lf 3422724115) (lf 16107724912) (lf 3422724115) (lf 3422724115)) (lf 12685058221) (lf 14832853147) (lf 1024117)) (node (lf 120409073901723) (lf 118211393167559) (lf 105785658223678075989245982) (lf 1153061709118619886)) (node (lf 15503515783) (lf 15906480325) (lf 4353927053985891008550) (lf 3195211))) (node (node (node (lf 13745036271621) (lf 15771877406) (lf 13745036271621) (lf 13745036271621)) (lf 11289668610479358230546) (lf 121510599237829) (lf 9372022478413690945710)) (node (node (lf 83417800140907063963435012) (lf 123159530176596) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 17181409456) (lf 68725987057693) (lf 2023543)) (node (lf 990895282651873420) (lf 40136939708425) (lf 140202699514015) (lf 3187075)) (node (lf 1044931881714614408) (lf 14027448519) (lf 7047258185) (lf 3260783)))) (node (node (node (node (lf 548883) (lf 138548129792016) (lf 548883) (lf 548883)) (lf 4094009381) (lf 53331750363153) (lf 2056427)) (node (node (lf 7379382255801213173892) (lf 109963242962996) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1458342) (lf 999917878962176198) (lf 958563)) (node (node (lf 7822230220957683957892) (lf 131956428636256) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 55531042086981) (lf 121510330736797) (lf 16980599003)) (node (lf 53328528777233) (lf 630851) (lf 1153045214564909264) (lf 3211559))) (node (node (node (lf 9463472261) (lf 131951596797976) (lf 9463472261) (lf 9463472261)) (lf 4228243495) (lf 132506252353737) (lf 132507057627309)) (node (node (lf 927837190414786694) (lf 14362894422) (lf 927837190414786694) (lf 927837190414786694)) (lf 68723570860085) (lf 1008925627905638552) (lf 2056439)) (node (node (lf 14496768148) (lf 16912449643) (lf 14496768148) (lf 14496768148)) (lf 1630279) (lf 69825498701903) (lf 9445872513900345131196)) (node (lf 15369281669) (lf 1679437) (lf 9003074085041039229092) (lf 3244351))) (node (node (node (lf 4764917767) (lf 131951865233436) (lf 4764917767) (lf 4764917767)) (lf 16174686383) (lf 14430150867) (lf 140203907735783)) (node (node (lf 1220629) (lf 17047249022) (lf 1220629) (lf 1220629)) (lf 16980091053) (lf 9224371956933029675162) (lf 8389566565)) (node (lf 1286173) (lf 118210990497927) (lf 123710025162959) (lf 1148555360443678942)) (node (lf 11879637157) (lf 15906480269) (lf 9076843046387410583718) (lf 3342667))) (node (node (node (lf 9739988966106397196292) (lf 12080021539) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1532083) (lf 9003002018649834406084) (lf 62129722499121)) (node (node (lf 117108257235091) (lf 15772319828) (lf 117108257235091) (lf 117108257235091)) (lf 17181409456) (lf 105180088500219139439820828) (lf 8523800679)) (node (lf 34636831121431) (lf 468418346611163144) (lf 1843297) (lf 3260675)) (node (lf 876589) (lf 14966972615) (lf 15638257893) (lf 3252619)))) (node (node (node (node (lf 1597573) (lf 10200834072) (lf 1597573) (lf 1597573)) (lf 12685025453) (lf 101553901350691461298487312) (lf 62129722662957)) (node (node (lf 95118293082253) (lf 125356405981236) (lf 95118293082253) (lf 95118293082253)) (lf 2015398) (lf 1108007568553951430) (lf 974931)) (node (node (lf 47830836371475) (lf 15301697636) (lf 47830836371475) (lf 47830836371475)) (lf 97926681115943859833552900) (lf 8265136760400524181660) (lf 16846119099)) (node (lf 319523) (lf 745539) (lf 106993846205060452603936802) (lf 3326247))) (node (node (node (lf 10000375941) (lf 10469269532) (lf 10000375941) (lf 10000375941)) (lf 16040468655) (lf 8855446076609906966728) (lf 9298240007368015970476)) (node (node (lf 114910844559503) (lf 15302418532) (lf 114910844559503) (lf 114910844559503)) (lf 68723570745373) (lf 1794139) (lf 2056419)) (node (node (lf 10404369013426501148690) (lf 138554572243056) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 47833655336967) (lf 52232909938719) (lf 9445872510601273245884)) (node (lf 1026919682631049348) (lf 6241755205) (lf 9003074085041038983332) (lf 3227973))) (node (node (node (lf 13355786375) (lf 13087522846) (lf 13355786375) (lf 13355786375)) (lf 11879686289) (lf 14430134419) (lf 140203907735727)) (node (node (lf 15944596496389) (lf 125357748158536) (lf 15944596496389) (lf 15944596496389)) (lf 139100905971869) (lf 53332555816989) (lf 7852564533)) (node (lf 51131384602653) (lf 127008023044231) (lf 123710025097375) (lf 17249067249)) (node (lf 15637815463) (lf 6376005711) (lf 62129454243941) (lf 3277149))) (node (node (node (lf 110511187370119) (lf 14227767331) (lf 110511187370119) (lf 110511187370119)) (lf 4094074931) (lf 9003002017000365523092) (lf 508966138500743216)) (node (node (lf 86321931657349) (lf 123159664394326) (lf 86321931657349) (lf 86321931657349)) (lf 680003) (lf 139103322218715) (lf 17114783959)) (node (lf 122606218076303) (lf 119310502125705) (lf 53332622934096) (lf 3260681)) (node (lf 10994736881380318609442) (lf 14966972559) (lf 132506789388489) (lf 85771570872336)))) (node (node (node (node (lf 106662426886276) (lf 109961363914776) (lf 106662426886276) (lf 106662426886276)) (lf 15906218149) (lf 132506252353743) (lf 68726792429613)) (node (node (lf 918828891648401540) (lf 131953475846196) (lf 918828891648401540) (lf 918828891648401540)) (lf 4228358203) (lf 123709622509769) (lf 1007667)) (node (node (lf 18143619768341) (lf 139653278580836) (lf 18143619768341) (lf 18143619768341)) (lf 125908377215173) (lf 9298167940976408625308) (lf 563017031416119388)) (node (lf 55528894341157) (lf 1794253) (lf 59930162520133) (lf 3309867))) (node (node (node (lf 13221666949) (lf 109961632350236) (lf 13221666949) (lf 13221666949)) (lf 1450033) (lf 8855446076609906933904) (lf 62129856897103)) (node (node (lf 936845489248256136) (lf 1925187) (lf 936845489248256136) (lf 936845489248256136)) (lf 16980091067) (lf 4501428942933745877018) (lf 1859763)) (node (lf 102814874558611) (lf 56630687883271) (lf 69825364418591) (lf 572024230804963390)) (node (lf 11745419399) (lf 14832771277) (lf 4353927054535982596166) (lf 3211591))) (node (node (node (lf 1122313) (lf 123155906297886) (lf 1122313) (lf 1122313)) (lf 16174686353) (lf 522468140014780484) (lf 131407143362735)) (node (node (lf 29139004465157) (lf 131954818023496) (lf 29139004465157) (lf 29139004465157)) (lf 69823216607263) (lf 68725987057749) (lf 16980549813)) (node (lf 121506572181645) (lf 8486466157489704943750) (lf 140202699612319) (lf 17249050849)) (node (lf 15637717129) (lf 5302181903) (lf 62129454243913) (lf 3342691))) (node (node (node (lf 110510650499205) (lf 15435874339) (lf 110510650499205) (lf 110510650499205)) (lf 3557072917) (lf 531476438915366982) (lf 141303419347153)) (node (node (lf 117108257235077) (lf 15772336214) (lf 117108257235077) (lf 117108257235077)) (lf 1728707) (lf 139103053766813) (lf 2023639)) (node (lf 122056462254222) (lf 119311039013001) (lf 123710025212121) (lf 3277079)) (node (lf 1532079) (lf 62127843434569) (lf 1080992019110461640) (lf 13087408144))))) (node (node (node (node (node (lf 155655) (lf 126453501706256) (lf 155655) (lf 155655)) (lf 3288703013) (lf 62128917192781) (lf 1941739)) (node (node (lf 110511187435657) (lf 17046683683) (lf 110511187435657) (lf 110511187435657)) (lf 1098981675319574676) (lf 122610110881991) (lf 9445818464106941382832)) (node (node (lf 117110136283269) (lf 126458870415456) (lf 117110136283269) (lf 117110136283269)) (lf 55531042054213) (lf 123709890863261) (lf 8523833435)) (node (lf 53328528793617) (lf 8560262142083443769480) (lf 1013431976714764496) (lf 3227941))) (node (node (node (lf 4630683653) (lf 126454038577176) (lf 4630683653) (lf 4630683653)) (lf 3288719399) (lf 114912724066449) (lf 132507057823917)) (node (node (lf 113810124972175) (lf 14227767363) (lf 113810124972175) (lf 113810124972175)) (lf 12685107355) (lf 119311307448473) (lf 2007267)) (node (node (lf 144128933447761928) (lf 139653412798566) (lf 144128933447761928) (lf 144128933447761928)) (lf 7822338331541218279556) (lf 53332690001999) (lf 141304224653501)) (node (lf 15369347237) (lf 1794243) (lf 4280113054993776934948) (lf 3178813))) (node (node (node (lf 2617319431) (lf 126454307012636) (lf 2617319431) (lf 2617319431)) (lf 11879702673) (lf 5704933395) (lf 69826438291503)) (node (node (lf 10403094675) (lf 16912449603) (lf 10403094675) (lf 10403094675)) (lf 12685058205) (lf 14967070931) (lf 958565)) (node (lf 981886983952629915) (lf 127007486189767) (lf 123710025195735) (lf 1153061709118619870)) (node (lf 11745419399) (lf 13758931085) (lf 131407277777095) (lf 3244363))) (node (node (node (lf 40133315338245) (lf 131951999451166) (lf 40133315338245) (lf 40133315338245)) (lf 1482931) (lf 119311307415701) (lf 1974385)) (node (node (lf 83418980840616371454885892) (lf 125358553464916) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 2097340) (lf 68725718556749) (lf 1040503)) (node (lf 990895282651824268) (lf 44535120453641) (lf 9371954918371161194702) (lf 3195139)) (node (lf 127554490237064) (lf 14966989007) (lf 7584161865) (lf 3285391)))) (node (node (node (node (lf 9518817198302440767492) (lf 139647641436176) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7315234853) (lf 62127843385361) (lf 1941613)) (node (node (lf 1155085) (lf 116560312827956) (lf 1155085) (lf 1155085)) (lf 16510238886) (lf 1108007568621101266) (lf 958547)) (node (node (lf 47830433718291) (lf 138553498501216) (lf 47830433718291) (lf 47830433718291)) (lf 55531042021381) (lf 139103053717661) (lf 16980598971)) (node (lf 53328528744465) (lf 745549) (lf 1153045214430691536) (lf 3227943))) (node (node (node (lf 10000343173) (lf 138548666662936) (lf 10000343173) (lf 10000343173)) (lf 7449468967) (lf 123709085524113) (lf 139104127590605)) (node (node (lf 927837191354310790) (lf 15033172035) (lf 927837191354310790) (lf 927837191354310790)) (lf 68723570860061) (lf 977398781112287384) (lf 2023651)) (node (node (lf 118757524668552) (lf 16913358972) (lf 118757524668552) (lf 118757524668552)) (lf 47834058006599) (lf 53332689936415) (lf 9445872513900345000124)) (node (lf 125906229502117) (lf 5436448837) (lf 8707908163813707907236) (lf 3309887))) (node (node (node (lf 4765048839) (lf 138548935098396) (lf 4765048839) (lf 4765048839)) (lf 1450157) (lf 14698586323) (lf 132507192058063)) (node (node (lf 15944596496403) (lf 116561655005256) (lf 15944596496403) (lf 15944596496403)) (lf 16980091037) (lf 1810525) (lf 8389566549)) (node (lf 33537319477275) (lf 127007083520135) (lf 140202833862871) (lf 141304359002353)) (node (lf 11208532105) (lf 8707854109071898083468) (lf 9076870068535266164902) (lf 3178833))) (node (node (node (lf 84122371432583) (lf 548899) (lf 84122371432583) (lf 84122371432583)) (lf 1466515) (lf 8117540287063797563540) (lf 508967238281003088)) (node (node (lf 99516339626131) (lf 131955623329876) (lf 99516339626131) (lf 99516339626131)) (lf 1597507) (lf 105181121531399715726917660) (lf 8523800663)) (node (lf 52231030448159) (lf 468418346611146760) (lf 53332690051153) (lf 3293443)) (node (lf 483375) (lf 16040714439) (lf 132506789404873) (lf 3187075)))) (node (node (node (node (lf 1204359) (lf 98966247473176) (lf 1204359) (lf 1204359)) (lf 11879686285) (lf 123709085573321) (lf 68727060930637)) (node (node (lf 112710479126669) (lf 126455917625396) (lf 112710479126669) (lf 112710479126669)) (lf 16510238886) (lf 123709622509781) (lf 974899)) (node (node (lf 47830836371463) (lf 15772450916) (lf 47830836371463) (lf 47830836371463)) (lf 117111747322053) (lf 9298167940976811344028) (lf 2072701)) (node (lf 417827) (lf 12175328519692063703106) (lf 15504023779) (lf 3162411))) (node (node (node (lf 11074117765) (lf 98966515908636) (lf 11074117765) (lf 11074117765)) (lf 11745419407) (lf 8265082710607389065360) (lf 9298226494919463764140)) (node (node (lf 792713258540826760) (lf 15435874371) (lf 792713258540826760) (lf 792713258540826760)) (lf 11658617006051033448476) (lf 6376104027) (lf 2056403)) (node (node (lf 87421711769747) (lf 139654083887216) (lf 87421711769747) (lf 87421711769747)) (lf 56629748359175) (lf 69825364451359) (lf 2089087)) (node (lf 1368103) (lf 7315497029) (lf 1892455) (lf 3293509))) (node (node (node (lf 11208351879) (lf 109961766567966) (lf 11208351879) (lf 11208351879)) (lf 16174686381) (lf 14698569875) (lf 132507191861423)) (node (node (lf 46731190542357) (lf 126457259802696) (lf 46731190542357) (lf 46731190542357)) (lf 139100905906333) (lf 68725718605909) (lf 7852433461)) (node (lf 3394345040695296950284) (lf 7896134315035445444742) (lf 140202833862815) (lf 17249067233)) (node (lf 15637733513) (lf 7449747535) (lf 7047274597) (lf 3211615))) (node (node (node (lf 13490004103) (lf 14362001443) (lf 13490004103) (lf 13490004103)) (lf 33538661834773) (lf 9003002018649834291348) (lf 141303419363565)) (node (node (lf 99516339658901) (lf 125358687682646) (lf 99516339658901) (lf 99516339658901)) (lf 811075) (lf 123709890977949) (lf 2089207)) (node (lf 10671571086) (lf 119311039013061) (lf 53332622934048) (lf 3178773)) (node (lf 1433773) (lf 16040714383) (lf 16175145189) (lf 86871082516496)))) (node (node (node (node (lf 1089541) (lf 116558433779736) (lf 1089541) (lf 1089541)) (lf 12684992653) (lf 123709085573265) (lf 110016382146554406048989228)) (node (node (lf 918828892453707908) (lf 138550545711156) (lf 918828892453707908) (lf 918828892453707908)) (lf 4094124059) (lf 123709622509721) (lf 811091)) (node (node (lf 18143619768329) (lf 15435915366) (lf 18143619768329) (lf 18143619768329)) (lf 117111478853765) (lf 1826911) (lf 563017031416119356)) (node (lf 55528894275589) (lf 1925325) (lf 59930430971973) (lf 3326251))) (node (node (node (lf 13221798021) (lf 116558702215196) (lf 13221798021) (lf 13221798021)) (lf 62125695688721) (lf 8855446076609772716176) (lf 62129856897071)) (node (node (lf 936845489248239752) (lf 1597547) (lf 936845489248239752) (lf 936845489248239752)) (lf 103916399665309) (lf 14967087323) (lf 1728691)) (node (lf 120407060603027) (lf 98530627489893313900199942) (lf 69825364353055) (lf 572024230268092478)) (node (lf 15503581351) (lf 15906513101) (lf 4353927054535982596134) (lf 3227975))) (node (node (node (lf 13745036271623) (lf 125354929586206) (lf 13745036271623) (lf 13745036271623)) (lf 16174686353) (lf 522468140014780436) (lf 140203773255855)) (node (node (lf 46731190509573) (lf 138551887888456) (lf 46731190509573) (lf 46731190509573)) (lf 1432179320012783646) (lf 53332555767837) (lf 16443547861)) (node (lf 846763051944411276) (lf 1646665) (lf 140202699579599) (lf 17248952545)) (node (lf 15637815433) (lf 7449862223) (lf 7047274569) (lf 3178861))) (node (node (node (lf 10268778629) (lf 876579) (lf 10268778629) (lf 10268778629)) (lf 33538661720085) (lf 423386199232135190) (lf 132507057660081)) (node (node (lf 117110136316053) (lf 131955757547606) (lf 117110136316053) (lf 117110136316053)) (lf 1859779) (lf 123709890928845) (lf 2056315)) (node (lf 14899470478) (lf 8560262142083443769540) (lf 123709890961617) (lf 3326231)) (node (lf 1925295) (lf 62128917192783) (lf 893035) (lf 109960827043856))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa5249dc33308f9 0xa2a146c28d0d66 0xa42141c2830d56 0x6a4141428b84ce) (w 0x1c0439e42958202 0x24fe2218480927b 0x250638e869b08b9 0x250e34a869b0e79)) (q (w 0x11fa4a2c7570b1d 0x1cc223fc4850d2a 0xa1a242c7350d4a 0x157c2454695858e) (w 0xccc23f47318dea 0x251e27085768e6b 0x16d24a4c239052d 0xb8a2d7c5af0d4e))) (q (q (w 0x8ec05645b583a6 0x1acc35e85ca9297 0x253e31d873a929b 0x254635886b70e85) (w 0x11c4311803d0651 0x1b6c386872b08da 0xa9c0a54953889e 0x11ba0a5c16102ce)) (q (w 0x11c20b0c4770d52 0x11be36d872b0d6e 0x11de36d870b0e55 0x123a4aac44308bd) (w 0x1c0439049578dea 0x1234358849292b3 0x124e3518286891b 0x256e083831f08e5)))) (q (q (q (w 0x526137826d0291 0x22523c8c7e70f21 0x257644e889f0c46 0x16f24afc6ad0e55) (w 0x129c44749618b26 0x1d4c3974963911a 0x3fc23849658e16 0x25a63f887c492cf)) (q (w 0x25ae16486dd12c9 0x23924b6c7570b11 0x233a4b7c8d3094e 0x25be4b784a9094a) (w 0x2284226856312ad 0x25c64488853111e 0xa324b9c5db0ce5 0x1a7c2d349758386))) (q (q (w 0x25e637b829092ef 0x17324bdc5f90b55 0x25f61a586f90386 0x12424bfc6fd0521) (w 0x1c0439c49818696 0x261634d87389307 0x1b24231498788fa 0x11b24c4c4df08c7)) (q (w 0x12a4488498b862e 0x1c2c396498d91c2 0x259e3718966931f 0x68c0d589170405) (w 0x264e38782a89323 0x1cea4cac5d71209 0x1dec08c49978dce 0x20dc07f883e8ef7))))) (q (q (q (q (w 0x266e12782029333 0xbb24cec31702c1 0x10b42c7499f84b6 0x20f425488429343) (w 0x233c07f888c9347 0x269e36d888e934b 0x26a645080ff11e5 0x23ba4d3c6dd134d)) (q (w 0x1f2a4d5c89d01fe 0x7d41cb879d0fb2 0x3cc1358286935b 0xf741f08986935f) (w 0xf861a6801c87bb 0x1cba4d8c1a30505 0x26d636e89b38592 0x1e7e0fa87730f3d))) (q (q (w 0xa324dbc44d08e1 0x110c23049b98382 0x26f607481289377 0x80a4dfc26f0521) (w 0x3e444749c18e1e 0xa1a4ccc99901ee 0x147c2bc49c384ce 0x1dfe3b9877e938b)) (q (w 0x271e28886290909 0xc5c28680f102c1 0x20b42f088249393 0x2736137801c9397) (w 0xa1a4e7c6fb0b9d 0x6ec14642d585aa 0x27164e2848e93a3 0xf824e9c4dd105d)))) (q (q (q (w 0x96c0f543e185f6 0x275e307848493ab 0xbb24ddc6c91375 0x276e12d89d98eb6) (w 0xa4a4eec7070e79 0x13324efc6b10d7e 0x1bdc14949e18e1a 0x1e763ce81f493c7)) (q (w 0xa4a4f2c63b0e81 0x70c37d834f139a 0x115c09f84cc939b 0x164c31d85bc827f) (w 0x27a612981ea93cf 0x1a224f5c25b05d5 0x5fa4f6c62b04a6 0x215400e49ef8aae))) (q (q (w 0x27c637e829290ab 0xb5613386dd05a9 0x17ec4f9c25b03d1 0x27de16782ec93eb) (w 0x27e627282b30e41 0x1b024fdc6110e49 0x14344ce49fd8986 0x2806043812a93ff)) (q (w 0x4ca501c0870261 0x132c2b34a0581ea 0x281e18e85b08997 0x1d0a38ac7150d81) (w 0x1fb43b44a098e16 0x16c410e86349417 0xb4c1014a0d8b56 0x28462678474941f)))))) (q (q (q (q (q (w 0x1f1a160c2c1141d 0x282e1cb800f1416 0x1f1a507c6b90e99 0x1a642d24a138fda) (w 0x285e155871e942b 0x2866377852908f9 0x286e09d84fd0999 0x16b250ec62f0b55)) (q (w 0x1c3c3604a1f8c5e 0xb5c1014a2184e2 0x1dcc3b842c38586 0x1dc613580ca85af) (w 0x11743b9c69f0b45 0x289613686c09447 0x80a513c0ef05a9 0x40416a4a2984da))) (q (q (w 0x110c377847c9457 0x28be380871c945b 0x1b5c26f80e108bd 0x28ce205857a9463) (w 0x15e251ac7130405 0xc1c22e4a378822 0x28ee06b88369473 0x3a51ec3f90af5)) (q (w 0xb923b4c76b0ed2 0x4e40bd476b8466 0x29061558720947f 0x290e46a861111b9) (w 0x2252522c4530e29 0x1c72523c88d060e 0x28a41484a49876e 0x99c1424a4b8392)))) (q (q (q (w 0x293e0df8202949b 0x2fa528c13902c9 0x9641714a5384b2 0x295e18085b094ab) (w 0x296638982710d81 0x7d252dc40b06d1 0x1a642d1479b8f36 0x1f1e3e3839694bb)) (q (w 0x80a52fc2b90405 0x1c8215fc2d1057e 0x298622e82d18d36 0xda2531c51f0e99) (w 0x2882532c3070bc6 0x36c51d4a2188aa 0x102c20887fe9477 0x29a631885ac94cf))) (q (q (w 0x3a535c69d0e79 0x117a3b1c7650ec6 0x137c2bb476589be 0x29be0c5857694db) (w 0x28d2516c5291459 0x1bfc5314a358c1a 0x29c60e682e294c7 0x16c2539c70b0e89)) (q (w 0x184438e4a75864a 0x58a53cc6cd14ef 0x1a743904a7b826e 0x29fe192816094fb) (w 0x2a06228826f0d81 0x9bc07881370195 0x5fc4294a8388a2 0x1b5c26f8954950b))))) (q (q (q (q (w 0xf0421a4a8781c2 0x2f2544c0bd016e 0x143c2384a8b810a 0x2a3e09b8176951b) (w 0x123a548c1810aed 0xac438f4a93889a 0x25a43eb4a958c32 0x15162a28969872e)) (q (w 0x2b254bc7130e99 0x22c0994a99846e 0x283e50789789537 0x27ea52fc2c514bd) (w 0x97454549fb8d9a 0x2a760c685769517 0x1b4407084e912a9 0x1a1c1df8680953f))) (q (q (w 0x2a8e24588909543 0x120c552c69f0b79 0xb9c1258a5e954f 0xb241734aa985d6) (w 0x293401d84929557 0x2f2556c6a304ce 0x18ec39c4aaf814a 0x2ace274845e9563)) (q (w 0x122a55ac65b0405 0xaec1014ab78a9a 0x2ae617582e7042a 0x122a55dc63b0ce5) (w 0x124255ec4530a8e 0x2b0637e8abf88aa 0x2b0e37e854f0e8d 0x2b16164892f14bd)))) (q (q (q (w 0x2b1e15d82cb0405 0x16fa564c6d308c1 0x13a43904acb8b26 0x2b3e3678acd8e02) (w 0xa0a568c05b0525 0xfbc3314ad38336 0x191432389ac95ab 0x2b6634f85c095af)) (q (w 0xa4256dc5970b95 0x18ec2df4add8d7e 0xbac1268ab895bf 0x1414211858e95c3) (w 0x10742a6858c95c7 0x151c27b858895cb 0x2ba60408a0495cf 0x1c7a575c2b31599))) (q (q (w 0x18442d44aed8c22 0x24e429e886895df 0xbc0964af19202 0x103c1b74af38262) (w 0x2bde11982ea95eb 0x33439786b9050d 0x2be622e8461099e 0x170257dc1c9051d)) (q (w 0x2bfe2c98afd8666 0x2562580c6390b79 0x2bdc1474b038d8a 0x2c1637b828a95ef) (w 0x24f2583c1390551 0x1bec1494b098dce 0x2c3624b8a929617 0xa0a587c3010b4d))))))) (q (q (q (q (q (q (w 0x2b4a588c02f0062 0x1d5c5614b13819a 0x2c5609c81629587 0xa2a58bc6a30515) (w 0x2b6423e4b198df6 0x1b1422f4b1b8666 0x1cb258ec4e90886 0x18ec4744b1f8c46)) (q (w 0x1b9c4f24b2191de 0x2c8e199848293cb 0x1732592cacf11d1 0x1b245594b2780aa) (w 0x2cae375893e9653 0x260a596c0ff08e5 0xb845574b2f8c76 0x2cce56985a89663))) (q (q (w 0x2cd635386bd0509 0x1af41444b378b5a 0x10b43434b398d4e 0xf3404f4b3b8bea) (w 0xb5e16b800e967b 0x1d1259fc24d14bd 0xa4a5a0c6a50d46 0xccc2e14b438396)) (q (w 0x2d1e052817e968b 0x1d125a4c0a10179 0x1ab41454b4b8c72 0x2aee2078aba969b) (w 0x255a57dc6fb15f5 0x6dc1464b4f8a9e 0x2d4e31d867096a3 0x1d32569c2ab15a5)))) (q (q (q (w 0x8dc0bf4b558c72 0x8cc1464237851a 0x2d662c985c096af 0x2d6e30786ff0e65) (w 0x1d1257fc6f115fd 0x18ec2e14b5d946a 0xbaa5b0c33316bf 0xaf41018b5796ae)) (q (w 0x14c1464b63859a 0xb3415e820296cb 0x1aac351829096cf 0x1b5c0708ab296d3) (w 0x7dc0fe82d896d7 0x2d9c11a8a7296db 0x2dc635c874496df 0x2baa5b9c5970b91))) (q (q (w 0xcc2394aeb8da2 0x1d1c32a8a3496eb 0x284c3da4b778e96 0x2de61898a13872e) (w 0xb9a5bdc6110c2e 0xbb259fc2eb167e 0x1ad42d94b7d84ae 0x1d24356874a96ff)) (q (w 0x213455989348e93 0x237c183891a8e97 0x252e1fb894a9567 0x199202bc0571531) (w 0xbec1ae46658c12 0x1986304866086bb 0x16621acc2fb06b1 0xbec1ab459985fe))))) (q (q (q (q (w 0xcae17c832a86af 0xca2193c2f9064d 0xbec1ad432985f2 0x198e304866286b7) (w 0x18d2319c6070c65 0x181c31b46358c0e 0x2a663048ad48c6f 0x188234ac0f70d29)) (q (w 0x17fc30f46218bfe 0x124e35984928c3f 0x9920dcc1950371 0xbc418a4265832e) (w 0xc4e1788312862b 0xd0a19fc2f3067d 0xbcc1a0434385e6 0x6860c981a08683))) (q (q (w 0xc42325c6010c95 0x1804324431185e2 0x165630185948c93 0x281a50fc6d9143d) (w 0x1b645344a078dbe 0x29d636f8a7494d3 0x2bfa56ac6e31659 0x1bc449d4aff8bb2)) (q (w 0x292e37d8a4a965b 0x254a5c0c6b115b9 0xbec4e64953874e 0xf7629c83dc939b) (w 0x2dba5c1c4e51521 0x17fc5bd4b6f85c2 0x2b5e3008ad696f7 0x2be255dc5dd1575)))) (q (q (q (w 0x1bc45914af98dba 0x1dbe3b7800e9647 0x3a3b3c767001d 0x1e5c0fa400f8eda) (w 0x7d63cc81f48edb 0x9923cbc7a304c9 0x1f0c1cb42658f4a 0x1e8e3e283968f33)) (q (w 0xe5a3d2c7c9072d 0x1f341cb47c38f96 0x1f163ee8594872f 0x1eea2cac7db0b29) (w 0x1fbc3b647bb8fde 0x1e663f787988edb 0x7d23b3c7f10ecd 0x1fc43d141f58fe2))) (q (q (w 0x1de63f687788f47 0x1e3a3c3c7ed0f0d 0x1fb43da478f8fda 0x1efe3f687be8f6b) (w 0x1f923c4c7e70f11 0x1f9c3ba47c98fce 0x3e3f3800e8eeb 0x1eda3d2c7e70f49)) (q (w 0x1f643b747b78fb2 0x1f0e3ec87c28edf 0x1e523c0c7b10f01 0x1ec43c147958f62) (w 0x1e863d887a08f07 0x723d8c8c10039 0xbf400e43a18742 0xbe617c801c85fb)))))) (q (q (q (q (q (w 0x723e5c8710039 0xbbc00e47cd917e 0xbee17d801c85df 0x7217fc2ff0039) (w 0xe9c00e439b8736 0x1f6645a801c874f 0x723edc8a50039 0x232400e47dd9152)) (q (w 0x1f9e466801c8fcb 0x723f6c8c50039 0x22e400e47ef915a 0x206e40d801c8fe3) (w 0x72438c8b10039 0x1ff400e488b9116 0x7641d801c8ffb 0xeaa00dc01b0755))) (q (q (w 0x641d54015802a 0xeae0cc87c48033 0xa322cac1990b29 0xe744a947c59496) (w 0xf7637783dc9077 0x16ca452c2f116f5 0xe22454c7250c1e 0x22b621685f5063a)) (q (w 0x1732458c6cd15d9 0x2b2a45ac1c30df6 0x1cba45cc63b16a2 0x230631988bf8442) (w 0x11c40b083c50d6e 0x11be280846f0db6 0x23160f382130369 0x23260d5826b0511)))) (q (q (q (w 0x23364468333112d 0x11fc22583350ed1 0x14d43e149538902 0x18ec44b4a4b8a76) (w 0xc1c4704aed913a 0x6a41444b7b923a 0x22742f08894970b 0x17842f388d4970f)) (q (w 0x246c2f089349713 0x239c2f088ee9717 0x175c2f08922971b 0x277c0e082fc971f) (w 0x2306460872a9723 0x2e4e36286c71235 0x22525cac41d0b09 0x23025cbc6c70d96))) (q (q (w 0x22525ccc46d078a 0xa3a5cdc88d0bca 0x19342f88b9d929a 0x172a5cfc1c30dee) (w 0x165c3268ba18386 0xbaa5d1c6f70bee 0x92c1754b6f96de 0x11d25d2c2e716ce)) (q (w 0x2dbc1734ba78602 0x2ea601d828496df 0x1c725d5c7b30621 0x2eb636685a50d32) (w 0x2ebe22384451415 0x15ea5d8c40b06dd 0x66c2d34bb3880e 0x1174066869f0506))))) (q (q (q (q (w 0x18ca5dac6d308c6 0x1cbc14283c9043a 0x2ede35686b30e5a 0x121439782191381) (w 0x2ee638587469383 0x2eee12a824b0405 0xe5a4eec52313b9 0x12f25dec3ff080e)) (q (w 0x184c3374bbf8e0e 0x2f0e29285769783 0x286a5e2c269160d 0x286e386855b08a6) (w 0x18825e3c0d708bd 0xa2a310c7c30fc2 0x16743504bc98dfa 0x134429185768b3b))) (q (q (w 0x2f3637a8bb89797 0x1cba5e1c4d11785 0x2840bf4bcf8e1e 0x2ece26d8bb297a3) (w 0x2f325e9c0a105f1 0x1cc25eac7530ac6 0x142c4c54bd7868a 0x19bc5ad873897b3)) (q (w 0x2f6e04880be96b7 0x2f76048807d017d 0x2d225efc7531771 0x183c337407180e2) (w 0x2f8616d873c9693 0x64c0cc85a510f5 0x2f961ef866e97c7 0x231c5f3c6110b45)))) (q (q (q (w 0x2fa617882f71166 0x22c25f5c4dd0af5 0x1e9c15b4bed8e02 0xa86150876d0f4f) (w 0x2fbe30884dd1759 0x1c9438e86050541 0xf1c01c83288543 0x2fce302871c97e3)) (q (w 0xabc5fac7050e41 0x2fe637a874c97ef 0x1cea4adc6e312b5 0x11725fdc2290456) (w 0x263a5fec2f505e2 0x1d541744bff8ea6 0x1f3e3cc87ce9803 0xd2c2454c038826))) (q (q (w 0xb5c3dc4c058df2 0x1ee617880270622 0x301e2268499091d 0x2dda604c6030b49) (w 0x302e3aa82e5058a 0x2fca606c7a1072d 0x8243924bf38bfe 0x304602685c0981f)) (q (w 0x304e11582271595 0x117c231830d175d 0xf7c2de4c1597fa 0xb1c4274c1787b2) (w 0xb244e14c198592 0x12c6084c1b8dba 0x307632686869823 0x293260fc5930b45)))))))) (q (q (q (q (q (q (q (w 0x1ce2610c6dd0592 0x24da611c6050c02 0x1ee2612c7530eb6 0x1d5449c47b988b6) (w 0x168a612cc25126a 0xd2c2e44c278772 0x30ae22684749853 0x2d62616c4310705)) (q (w 0xf5c39c4b598dd2 0x3022617c52d0af2 0x82438f4c098bfe 0x297438f4c318c3a) (w 0x30d601f82f89867 0x30c261bc40d06dd 0x1f6250ac61d142a 0x30c600a801b0032))) (q (q (w 0x2b2a607c20b181d 0x41c3f24c398dd2 0x30f614e82b69877 0x288a61fc51f0919) (w 0x1cea620c3af0766 0xf0c28c4c438e12 0x18ac4c74c4588e6 0x31260db8296988f)) (q (w 0x2502625c01b05f5 0x2dda626c3af0766 0x187a5bec75516fa 0x844627c7c30fc2) (w 0x314e3f5864898a3 0x1c8262ac4dd0aed 0x95c5bb4c578e06 0x302e3aa86f71816)))) (q (q (q (w 0x6c00a80190fdd 0xd342484c5991fa 0x113424a4c5b8dfa 0x317e222845c98bb) (w 0x1cfe3a086910e7d 0x2dda3a0c70f0e65 0x9345ae4c618eaa 0xdaa631c75504ae)) (q (w 0x4144e14c658616 0x1922633c6e3058e 0x186c38e4c698fd2 0x11346024c6b8d9a) (w 0xf0c1944c058932 0x4c079847108e6 0x31be387872c98db 0xdaa2e7c6510b9d))) (q (q (w 0x30d2638c4730602 0x13942bb4c358032 0x14b429187c298e7 0x14b429187c698eb) (w 0x23cc2b1885898ef 0x31e6308867490b3 0x10d263dc3ef0e99 0x10242bd4c7d87ca)) (q (w 0x95c126820298ff 0x320e20685789903 0x2982642c3550921 0x72643cbb50556) (w 0xa0a644c105020e 0xd346254c8b858e 0x643f64c4b868a 0x168a646c92b0036))))) (q (q (q (q (w 0x3cc17d4c8f875e 0x324e226895a9923 0x1c7264ac31b0711 0x3cc6444c978e06) (w 0x166630585989913 0x32661c3803306fd 0xa1a64dc0f308e5 0x109c1c04ba99752)) (q (w 0x218264ec07d0636 0x115417e4c9f8c76 0x328e32a87449943 0x18a6314850b08ed) (w 0x168a652c06b186d 0x329e36683050c36 0x15e2654cbfd114d 0x13c19f4c17982e))) (q (q (w 0x1ede3db87e09957 0x844013861f0626 0xc344a04cad88be 0x16f2657c6cd0c36) (w 0x305c658c3d707a6 0x32ce3f1864a982f 0x228a65ac3370371 0x32de17982f106d2)) (q (w 0x15e2643c6cd190d 0x6ec1474cb98a5e 0x32f62ac848a9977 0x32fe32685ef0b91) (w 0x330618780d908c5 0x1a643a686390b7d 0x330e37487210dfe 0x171e2e383ef06b1)))) (q (q (q (w 0x145a662c52b0aed 0x320a28bc51d073a 0xb404f451d831e 0x16fa663c0bb017a) (w 0x105c2c64cc996a2 0x2cba666c5551997 0x57404f4b2f8dda 0x2f410b80350796)) (q (w 0x12a450140358172 0x85e1f6835c82bb 0x333e04080fb0265 0xb9a668c75d1555) (w 0x33563ae8cd396c6 0xb9a66bc6230e55 0x336e3ae8cd9859e 0xbaa5b7c6f716dd))) (q (q (w 0x337617382bd1902 0x2d0a643c307190d 0x1b346194b438df6 0x337e18386111867) (w 0x18ec670cb510b85 0x2ae65ab8ab899c7 0xccc6714ce58eae 0x1bcc3268c6299cf)) (q (w 0x153402a835898c7 0x2c9a674c48f0922 0x18943444b2780a6 0xb9433c8bfe99d7) (w 0x19e6539865516ce 0x2dba676c5311705 0x1d4c5394b6f8ea6 0x33763ad8cdc99df)))))) (q (q (q (q (q (w 0x4ca678c40b0af1 0x277c2484cf380f2 0x33de03a82fc99eb 0xd6267cc4110af5) (w 0x1bc0984cfb87da 0x18f419885bc99fb 0x340628f8a6c99ff 0x270a681c0eb0259)) (q (w 0xda2682c6e301fe 0x2ce42d84d078666 0x342e37584809a13 0x34363b187b30625) (w 0x2552687c94b0e99 0xa42688c6c9019a 0x176c5a94d138d56 0x345e056817e9a2b))) (q (q (w 0x33c25efc6f717bd 0x346e0c08d198a62 0x15d2687c6b91a1d 0x29041714d1d8a56) (w 0x347e16582e29483 0xa340db8ad91659 0x2b6619985df0dd6 0x2c0c690c2ab05c5)) (q (w 0x34961558b029a47 0x1d1c693c6b912f1 0x15d2694c6f70eaa 0x9f42d34d2b8816) (w 0x15e213ec6d308c2 0x1b4c51c4d2d8a56 0x321e2f28c869473 0x34be07a80790251)))) (q (q (q (w 0x24fa698c44d0921 0xfcc3304d338de2 0x2dc65b889e29a6b 0xbaa69bc1850aed) (w 0x259269cc2bb1776 0x332269dc2cf0a1e 0x332631d87390d32 0xb5a69ec0db08bd)) (q (w 0xe5c4a9810f0226 0x8641724d3f8f8e 0xf761ee83e28433 0x2ac21f1c641065e) (w 0x1b345f34ab18dda 0x3036606824297cf 0xb9a6a0c44d08d9 0x8d45634d399a72))) (q (q (w 0x350e17582e70e92 0x1d243a389491469 0x351618385a69293 0xb9a6a3cbbb05c5) (w 0xc742364d498ebe 0x14042424d4b8946 0x353e21686889a9b 0x16926a8c30708c5)) (q (w 0x15da6a9c5930baa 0x265a6aac4d30a42 0x12e422f49978e02 0x17845f444b9896e) (w 0x1d7c59f4be99166 0x117445e84dd115e 0x231c17882f50d92 0x1b2406d84609aaf))))) (q (q (q (q (w 0x22226acc2f105ea 0x2be26abcd591aae 0x1b246ab875b0592 0x356444482f105ea) (w 0x165c3604af99186 0x11b401e84709aaf 0x281603f8a049ab7 0x2ff26aec18b0af5)) (q (w 0x26226afc4dd0d9e 0x8ec0bf498981ae 0x358e0c38a369ac3 0x5824b3c4a512cd) (w 0x11c26b2c103063e 0x296a6b3c48f0d46 0x35a617882f30bce 0xbc436385e10b45))) (q (q (w 0x17226b5c61105ee 0x6ac1414d6d868e 0x1bcc32687429adf 0x1dd4207806c9ae3) (w 0x13bc3ac87d51186 0xe340058005118e 0x1d22002c56d072a 0xfac0bf406d8aa6)) (q (w 0x1dd61678484871b 0x26026b9c25b13ed 0xc7423949818df2 0x35de5ac88b69aeb) (w 0x228a6bcc461114d 0x1cca6bdc8b71302 0x4aa6bec6db0a1e 0x35fe07a8167005a)))) (q (q (q (w 0x360624783ed0921 0x11ca6c1c0850251 0x11c26c2c4710786 0x13fc0b04c45988a) (w 0x362603981e89b0f 0x2f626bac6df1ae9 0x113424c8d8b8db6 0x363e0c78a369b1b)) (q (w 0x2a3636d80f91519 0x335a6c8c4190711 0x108c2c34cd78db2 0x365631d89969b27) (w 0x1a226cbc2c71add 0xc740b04d9984b6 0x367622884709b37 0x18d2637c62318dd))) (q (q (w 0x11446ba4d9f8446 0x368e2cb85b09b43 0xdaa4d9c75d1365 0x2c7a6d2c2f105e6) (w 0x1b6c69d4b1f8db2 0xf9c1f487489a77 0x11b435b872a9b4f 0x36a636d83bb077e)) (q (w 0x123a110c2210c69 0x3b4177463588a6 0x10643434dab81fa 0x17d418e837e9b5b) (w 0x1a026d7c3450832 0x1fc1774db18cae 0x137422e4db380e6 0x3fc24d89b69b6b))))))) (q (q (q (q (q (q (w 0x350618e8d40936f 0x22da6bcc0ff1af1 0x16aa6dbc5df12ea 0x1b644634db98d76) (w 0x23226ddcd5f0b56 0xa4a464c6e101d6 0x3346bc4dbd84de 0x36ca6bcc2f105ea)) (q (w 0x33423088a701da 0x4c417882f5025a 0x36860768da09b7f 0x36e26e0c0750261) (w 0xa1c56a81610e52 0x229c444826701fe 0x1b1436486cb118e 0x17e46dfcdbf0d86))) (q (q (w 0x3b46d981309b87 0x371602e81309b67 0x37262e98dc79b4a 0x36fe6e188a31b7e) (w 0x228a6e1cd69115d 0x22f43e24dcb8952 0x87610e8dba9b9b 0x189c6ddcd691185)) (q (w 0x165c6e6821d0b5e 0x126c45386e9116e 0x127c45784a11146 0x8766df86eb1156) (w 0x228c10e85e91b75 0x22dc24f84a1115e 0x36fc37586e91156 0xa4c35585b0843b)))) (q (q (q (w 0x1bec6e681c3034e 0x4a26ddc5ed0b2e 0x373e2308dcd819a 0xbd46e8cda500ba) (w 0x374e36485df05e2 0x16f46eac22f0c95 0x1df46b487c90b82 0x120c23e852b0232)) (q (w 0x2c17a839105e6 0x177c08d82f7001a 0x126c45788ab1432 0xbcc6e988a7094a) (w 0x1bdc3a6400b85ea 0x18e41c8c70b001b 0x16f446388cb0a3e 0xbcc6af8a1908fa))) (q (q (w 0x16aa3e4c2f705ea 0x1af43a3874d0cee 0x1bdc4bc86b90d56 0x286423e88cb0a3e) (w 0x176c46182f505e6 0x22ac45387c90ba6 0x12a425084a7115e 0x8746df800b1146)) (q (w 0x35da10ecdbb116e 0xa340db86778386 0x87445982f30bc2 0x232c3268a0e8f93) (w 0x11f437d851f0a52 0xbd41798a0f916e 0x2d626afc6eb1186 0x357c2eb82f316a2))))) (q (q (q (q (w 0x87445987c91abf 0x22ac24d812c8f93 0x1540984d698f92 0x11342488d691b56) (w 0x1f2445586fd0936 0x17942eb8d7a9ad3 0x369404588a29aef 0x3340978d7b80ba)) (q (w 0xbc417a8d7708c2 0x1bf456e88a70d8e 0x179417986769aef 0x9f44444677836e) (w 0xbd433b829304ce 0x179445382f705e2 0x35a46bb84a11146 0x22cc3e488ab0dfa))) (q (q (w 0x22c1c4427d843a 0x230c4518677885a 0x87445985e10bca 0x22ba3e4c27d115e) (w 0x228a33bc27d0cee 0x230c33b8d699b8e 0x1f2410e88b31ad6 0x228c2f28dd08cef)) (q (w 0xbd425284a9114e 0x1b1c13e88af05e2 0x19da6b5c21d1166 0x4c233bcd6b1b92) (w 0x35ae6b58d778116 0x19de6b586771145 0x232c2a787511799 0x22bc37586e71156)))) (q (q (q (w 0x174c3e4475184fa 0x140436d846c8f93 0x1f246bd81309ad7 0xfe4002858a9af7) (w 0x32dc26780e10a3e 0x32a4230847d06d6 0x46c17882f505e6 0x19dc46387510d8e)) (q (w 0x1294453849f1156 0x35ec25488a30bca 0x874459827d115e 0x19de0e18292800b) (w 0x22cc2f28dcb0f91 0x9f613e88af043a 0x169c0cd8b170511 0x1b1c17b82f11af2))) (q (q (w 0x2224133821d1166 0x33d2002c27d000a 0x87637e805300aa 0x371a13ec4a51b85) (w 0x1418e88a30bce 0x1418e88a304fa 0x1b3438b8be884fb 0x4b213ec27d1166)) (q (w 0x1f2625287519b66 0x1d46455849b0ea1 0x9f43e488af1abe 0x2a4e37e8a928f93) (w 0x22ac375800b141d 0xbcc252849b115e 0x1418e88a305ea 0x9f446187c91166)))))) (q (q (q (q (q (w 0x1418e8d6884fb 0x36dc13e87c91166 0x1f24459831d1146 0x1bac23e427d800a) (w 0x283e07f8c1a8f93 0xbcc50c8cd5115d 0x4c2654c2f5117a 0x32a43a84cb7843a)) (q (w 0x263a3a8c27d118e 0x8e45b382030432 0x1d4c148828d04da 0x1d4446586f719de) (w 0x9f446386db117a 0x99c37082888433 0x2c1bc88a284fb 0x1ba4002812d0252))) (q (q (w 0xbc417a8461019a 0x22dc10c88a70d92 0x12a46bb400592ea 0x866254812c8017) (w 0x9f21bcc1410551 0x119c2d847518356 0x229e16388389147 0xdfc64c83c50655)) (q (w 0x5400d87dc916f 0x1f7245ec8ed0032 0x32824c7c0eb01f6 0x1be4246848f06aa) (w 0x3a407a87dc9933 0x32a611a86629943 0x33560d582690509 0xcaa4cdc2451335)))) (q (q (q (w 0x1722195c03d08d2 0x12dc1cb44698de6 0x1bec5124cf58772 0x170411781b8944b) (w 0x165c45a4d5f8b7a 0xdb408f85789ad3 0x33fe2ee8cfe823f 0x1d0610182c30e81)) (q (w 0x35e606980e305ad 0x206a6bdc4dd14c1 0x20ac00a80190036 0x114407987709b4b) (w 0x105c21180188ee3 0x177c2f389229b57 0x24ac00a8c8c9b67 0x36de02b828c991b))) (q (q (w 0xb601b802d03c1 0x24326a0c6df1a81 0x1cdc612875709ca 0x1bd42298cbc9b77) (w 0x36fe0768472997b 0x1c826e1c70113f1 0x129c0994dc78562 0x15e26e5c08b1b93)) (q (w 0x12026e8c40d030e 0x21c2554dd38222 0x7926ebc129025a 0x376603d81a504a2) (w 0x35a26edc49f0919 0x13fc4c54d698bda 0x8ec1fb86609317 0x37761e983408477))))) (q (q (q (q (w 0x4b457980e90f95 0x175c3a8887a9bbf 0x6543788afc9bc3 0x2b7c43e4afd8332) (w 0x21da6f2c8831bc7 0x2b7c4414de79792 0x17b42fb8de49bd3 0x1b9c2e98199032a)) (q (w 0x21cc2fd88829bcb 0x2f8c2d383070c22 0x6640c98de510f6 0xcfa6f5c6c50ba6) (w 0x170432287990892 0x17bc3dd887d0b7e 0x184418888830f66 0x21ec5f185a70c36))) (q (q (w 0x65c0ca8de50d42 0x6640c980090006 0x1b142e9887f10de 0x37ac1af87010dce) (w 0x2637e8d308007 0xc4637181071709 0x17c443e8afd1bcd 0x21ec5f186111106)) (q (w 0x174c00188731bca 0x126464940038d8a 0x1eee2a78dda867f 0x21be0cc81931a89) (w 0xe0018b05110d 0x21bc43985f31bc5 0x1b1c2e98199032a 0x26e43e5487f8dce)))) (q (q (q (w 0x21fc43a80f3170b 0x1b741648ba91836 0x278c44381ab10f6 0xc4428c2103a2) (w 0x276444141d184ce 0xb2461081db03a2 0x19da001c003110a 0x3ec5c241d18df6)) (q (w 0x22c09441db81d6 0x2bf443fc8730cef 0x21f46f086fd10ee 0x76e14581db0df6) (w 0x15e24ecc6111759 0x1fe443c8529031e 0x1a0c1fc8431085a 0x18e431d888304b6))) (q (q (w 0x2bf42df860f10e6 0x1b1c0cc819517c6 0xc0d5887b0bae 0x221c37281db102a) (w 0x21f437e88770dee 0x297a001c28b0df6 0xc14281db93a2 0xa2c35182671102)) (q (w 0x1fe606b8b1c8007 0x1a0a649cb17050d 0x72456d4d45885a 0x1a8438088868393) (w 0x376e364895495b7 0x2a426f0c4df1521 0x26142404a918a62 0x6400d87ca930b))))))))) (q (q (q (q (q (q (q (q (w 0x12646ba4de3802a 0x17e459b4de5889a 0x165c6144b378356 0x6543ad8de89853) (w 0xf141934de78332 0x37ae35b84949bd3 0x65456f4ded8e9a 0x14a439c4def8332)) (q (w 0x13744aa4df18e02 0x173e0df85ce92ab 0x37ce37082b919a9 0x20d26fac3610ae9) (w 0x33407c82810566 0x21b43688193032e 0x129c54d8df78006 0xd5a6fcc87510e6))) (q (q (w 0x4a26fdc5cb07de 0x9bc3e54dfd80e6 0x37f4094829300fe 0xd6c6ffc6fb0386) (w 0xd6e6fe835f08f2 0x21f257ec5df15f9 0x21d46fb8afd1bfe 0x18e43374df99bf2)) (q (w 0x38060c785769bff 0x380e36f831d08e9 0x21b26fdcdfb1169 0x2054702c0030532) (w 0x6146624df99bf2 0x194e3298dac998b 0x7aa6d6c2991029 0x80c03f8e07834a)))) (q (q (q (w 0x7040dd899b0f96 0x25e4146826f04da 0xefc2d54e099102 0x3836136828e9c17) (w 0xa3409481d71c11 0x21e426e845f019a 0x22045b5883519ca 0x21b46fc84430da2)) (q (w 0x6640cb8adb0006 0x21b46fc84430da2 0x3841404adb8006 0x1b440c981970566) (w 0x7a26fcc00310da 0x36b2707c1c304b2 0x2b6e001886d15b6 0x21ba4d0c4a91341))) (q (q (w 0xc43686d70bca 0x268443d887310df 0x20d2708c75919ae 0x133c284845f01c2) (w 0x384e001886d0dae 0x21ec36c8b630e5d 0x2d8e37f88851102 0xa045f182ab13ad)) (q (w 0x65c5b1859b0bc2 0x205470888830dae 0x38456d88850dfe 0x1d74001886d0326) (w 0x1b5c0cc81970d42 0x384c702800310da 0x64e56d88850886 0x65e1e682230c65))))) (q (q (q (q (w 0x22140c98cdb1069 0x35a443d419395b6 0x2bf4437835b10fa 0x22c255435b90fe) (w 0x205243fc12d0252 0x2e121adce0506b6 0x20d41ad80f501d2 0x20540c988791462)) (q (w 0xc43684431c0a 0xd6e15582e48327 0x2aba4ebc65516cd 0xf9c2c74247848e) (w 0x2d8e4408cd2955f 0x7225c2c7070d41 0x9b458341c98df6 0x2e4427c846c97c7))) (q (q (w 0xf941ae80110032 0x36842fc83850712 0x21cc253808b063a 0x11e444085b715fa) (w 0x22140c988750db6 0x21b414c881515b6 0x6b43e54b918006 0x129c6d0834f140e)) (q (w 0x266a669c5ed0b2e 0xd5c5688d8904da 0x17b42e583ef19a6 0x1bec6b485970386) (w 0x36e45ec4cd39102 0x18bc43984a70bf2 0x21f45c88afd0646 0x21d436d847919a6)))) (q (q (q (w 0x205456d88850326 0x64e001886d0532 0x221c57ec6f719dd 0x6542df8def0c72) (w 0x25d443e41958332 0x64c43d85e1032a 0x220a0c9cadb110a 0x2b6c442819319ba)) (q (w 0x378a0c9c6eb1102 0x175c5ac41959102 0x25f62cb897c8333 0x260201fc03f064d) (w 0xb3c4e34adb8942 0x2d665b18884938f 0x2d625b1c4290b1d 0x205424d812d1bee))) (q (q (w 0x21dc001886d0532 0x2ae441a4b918326 0x22045c888751bf2 0x1741b74ab996b2) (w 0x9bc01887ca96b3 0xd5414981e903c6 0x21dc37c8d690386 0xd442e58ca90326)) (q (w 0x165c6b481c30bda 0x21bc6f3887b10fa 0x221c44186e70bce 0x1bf455c87530eb6) (w 0x1284439849b10ea 0xc4368299102a 0xb8a437c19310ee 0x2c0c3b082ab04b6)))))) (q (q (q (q (q (w 0x127c43c84dd0e6e 0x21d455c886f110a 0x20540c988770936 0x21ce001886d0532) (w 0x6ec0ea8ac705c5 0x20d44408e09051a 0x21d443788851bf2 0x20540c988770936)) (q (w 0x21be001886d0532 0x21be4378873110d 0x20d40768df910e9 0x4c410e8ddf0f96) (w 0x21dc437812d15e6 0x176c6f347cb8326 0x1d6c441897510fa 0x1b9c55c87cb110a))) (q (q (w 0xe001886d1b5a 0x1afc0018979110d 0x37e43a988848f97 0x3d407e883510ea) (w 0x7041cd807f025e 0x25e4146819504de 0x20544ab85590abe 0x64c43b87cb1c0a)) (q (w 0xc443886f1572 0x64e28f8cf08007 0x1652002c0051031 0xbdc1d5419585ee) (w 0xf361e68d9e8757 0x12195c3c30655 0x3fc4c745959ab2 0x205624c8d408f97)))) (q (q (q (w 0x26da40cc4a71b41 0x1d6c4e348358dc6 0x21be25188ac90db 0x352a439c5d71871) (w 0xef46d448758dbe 0x21e636c8c6e90ef 0x36ba43dc6dd1365 0x17fc67a487d8932)) (q (w 0x220e3708cd49103 0x25f22e7c5f10b9d 0x13e441d48858bda 0x17562ea89e69077) (w 0x32ba443c6e318d9 0x2be400248ad89ce 0x25f63708b3692af 0x2eda4c7c6d11b85))) (q (q (w 0x1b3c53049b38d46 0x18862ff8620936f 0x31024e3c6d31445 0xec463549e78da6) (w 0x298634782d09447 0x2fa255cc755167d 0x1d745d24af99726 0x2a9e3788aa6966f)) (q (w 0x31325c8c5e117cd 0x81c50a4ba58d9e 0xf8e29c83e2942b 0x26124a4c6f71291) (w 0x1d5433c49858dde 0x2ede3628cc28cf3 0x10f621f83990879 0x221a21fc6ed0ba9))))) (q (q (q (q (w 0x1bbc6f845d588a2 0x279e1d889e6910f 0x28525d2c4e71749 0xff41f14a158d9a) (w 0x20142eb880687c7 0x2f660d18c2087fb 0x2f9e26884db072d 0x59a5f4c01b1869)) (q (w 0x30d62428197832e 0x121261cc0031a19 0x43c2414c41878a 0x313637883330896) (w 0x16242c5842d095d 0xc403982fc98d7 0x31be19985bc98db 0x11045d34ca98b26))) (q (q (w 0x30c25d3c47d06d2 0x1bdc3604c31922e 0x12c2e14caf8e16 0x65419a863b0906) (w 0xf8c1cb87c305ae 0x1a4e001869f0d26 0x117a3bac7530ee9 0x6e2346c69f0d1a)) (q (w 0x43c2404cc3808e 0x1cc0e081e699a7 0x147c6fa85c099ab 0xd7c25584950d1a) (w 0x440864cf588c6 0xce45054d0d802e 0xc699847d021e 0x1e8c3eb85429417)))) (q (q (q (w 0x1f5e267857a8a87 0x3242699c6130b45 0xdc42384c91820e 0x11721b8cc9108ea) (w 0x3926a0c4e71492 0x39600187630eee 0x4ca3bbc0fb19e5 0x99c1884cf3894a)) (q (w 0x35660c6857a9a97 0x11d26cfc4e5081a 0xe9c17c8da18a32 0xca423a4da98736) (w 0x14c429589029b5b 0x216c294886a9b5f 0x179446e4daf9b5e 0x36a25c4cb891232))) (q (q (w 0xa2435f8dc39bfa 0x3fc37188c90356 0x232616382c91a96 0xa2435f826b1b85) (w 0xb246a580ff0dc6 0x31b40944dc3858e 0xca428c847508a2 0x3fc371839f0752)) (q (w 0x377e16382c9094e 0x51c1ce84c51b59 0x4a20a3c4510ee2 0x1b8c0a34dad81fe) (w 0x1b8c6368da8828f 0xca46d04c6d81fe 0x378e32d89ce9b43 0x15ec205840d1015))))))) (q (q (q (q (q (q (w 0x237c52187249bcf 0x354a521cb931bce 0x306442688470c22 0xb245c982c7108a) (w 0x20344ec880a9727 0x2e4c0c6880507fa 0x1d846f18a430592 0x35821fec2c90556)) (q (w 0x159e3aa86830ace 0x133c1e483bd07fa 0x237a4ecc39905d6 0x13946dd8b8b1762) (w 0x1d841fe8de31726 0xc041e283bb0ace 0xe641ab89d908ea 0x51c0a182eb1b42))) (q (q (w 0x1cc63684510ee2 0x1740ee81cf010a 0x377c52f899b1b5a 0xb1c4648dc30336) (w 0x3fc37182c90572 0x51e24d84a71a96 0x270a1e2c65b0e99 0x51e07f81470dc6)) (q (w 0x34120dec1bd03c1 0x51e0a3890b03b6 0x31b20edc0ff0259 0xb246a581e91b12) (w 0x76409943fd858e 0xff404585d48acf 0x51c2b381ab03d2 0x6f410143fd81fe)))) (q (q (q (w 0x36a41d480731336 0xb1c35f826b188a 0xa2416282c90572 0x352c07f86e30506) (w 0x73c09741bd828e 0x159e0a380ff037a 0x34141fe81dd025d 0x3fc0a381bd0ace)) (q (w 0x1fdc0c68832828f 0x6040c387f4837b 0x182455a41bd837a 0x23721fec6f30ba2) (w 0x1ff22b3c411081a 0x202400c80150036 0x232655785888ee3 0x19ca4ecc4dd0ae9))) (q (q (w 0x278a521c227045e 0x82c3104aaf8386 0x123255ac66f0ce6 0x18544d64b8b80aa) (w 0xc2d385a5076e 0x1be41a58abc9727 0x1c1c299873898db 0x44429e89849a0b)) (q (w 0x44429a84809ac3 0x14cc29c89ac8903 0x1aec23a4d898006 0xec42bb46a78d4e) (w 0xc56b4da18af2 0x1d8e001876295af 0x1d9a007c003001d 0xc5d747678006))))) (q (q (q (q (w 0xb5e00182d6975f 0x1dba3b4c0030ed1 0xc3ce476f8006 0x1e7e001879e8f3b) (w 0x1db23cdc0030f35 0xc0fa476d8006 0x254e001895283eb 0xa8260ac0031829)) (q (w 0xc4d642a18006 0x1ee600187b8935b 0x35e269fc0031a7d 0xfec4d640038006) (w 0x1a5e34b8a6a9af3 0x1cc535c1c103d1 0x26b418285a29b53 0x209c04288069b5b))) (q (q (w 0x370e3d287d49b77 0x1e72614c5eb1851 0x17b42e54ddf8ede 0x20326f1c5970386) (w 0x32ea6f3c8df081a 0x1ccc3a086ad0d72 0xa4c0dd82028e83 0x37be35686b90e1e)) (q (w 0x37c63cd878f0371 0x21c26fac40b0ce5 0x242c00d80150032 0x37e616b83969bef) (w 0xa14588826b1035 0x38262058b789c0b 0x1154708c6fd091d 0xf0e1e18c409c27)))) (q (q (q (w 0x20924ebc9d719dd 0x1aac30786110b66 0xc40f14c418d7a 0x1ba44934e1583d2) (w 0x127c2c74e178dce 0x386e5c5812a9c33 0x387664c83590919 0x1e45dd8093016d)) (q (w 0x1ce41ea866e9c3f 0x9fc2d44e218c82 0x1b2c18385e508c2 0x14e4197847c9c47) (w 0xc1d54e258dce 0x1dea1d5c333066a 0xd542e6477b8ece 0x28020e2c6f9038a))) (q (q (w 0x30c0724a018942 0x149c29087c681cb 0x277637789dc9c4f 0xa344bc81bb1451) (w 0x38a61818df89453 0x3f4715c4a702c1 0xbc1c04e2d863e 0x374a717c31f02c2)) (q (w 0x17426e9c6ef0a7a 0x96c4954e318386 0x36c096882a9c67 0x16b271acddb019a) (w 0x181c1cf85ab007e 0x1bec6f1403f8c16 0x38e626e845e9c6f 0x2e8271dc05506ad)))))) (q (q (q (q (q (w 0x2e8630586090df6 0xd0271ec5e90b95 0x1cb271fc7c70f7e 0x3906303860d0dba) (w 0x33e2719c5db1c65 0x1c044a74cf9831e 0x390e14c889a929f 0x181c18e86df0b55)) (q (w 0x137c2bd4e458c16 0x63c2bd4e47831a 0x392e39987609c93 0x23f2726c6f70e89) (w 0x1d2437a857d1c6a 0x1c0444d89330e8a 0x133c28d8721058e 0xea41cf86090c1a))) (q (q (w 0xb9c15588ed0d92 0x1834726457d925e 0x18644d64e358c12 0x393e19681989c9b) (w 0x4c2728c0fd19e5 0x39560458e538942 0x21940c38cf111b6 0x1bd43a6851f0ac6)) (q (w 0x4a272bc6090c1a 0x23b42da8e5981f2 0x137414682910292 0x147c2b4857502ee) (w 0x395c37b8db70e9a 0x37dc208860d0c12 0xe943b88e350eae 0x320a4c39f0752)))) (q (q (q (w 0x63c2bc85698a3e 0x37dc20881491b4a 0x1dc471a82e10eae 0xe7c1d483a504b2) (w 0x1834304825b1256 0x52457e892e8293 0x2b1472141498c12 0x181c0ff860d0e5a)) (q (w 0x10444b9472d925e 0x1dc411e875d1bee 0xe7c1d483a504b2 0x24cc12d892b0c76) (w 0x31245654e578292 0x1a8c35586d91862 0xea41d28e570e5a 0x24bc31d86ed073e))) (q (q (w 0x24cc12d892b1c66 0x3f4099472d8292 0x242c00588da9caf 0x8f44b98411081e) (w 0xea41d282590ee2 0x96c495863b073e 0x20ac72dc1491266 0x15f42c5472d8e5a)) (q (w 0x245c48585f91c8a 0x147c30883f90822 0x18ec5588b5312e6 0x1b022bec7010e2e) (w 0x182c306844d0dfa 0x15f272ec6e304ce 0x24ac0a489331c66 0xe9412c877104b6))))) (q (q (q (q (w 0x1cb411e839f0752 0x236c20789728afb 0x9643b8823d0afa 0x18ec1cf83a9074a) (w 0x524499825b1256 0x236c4be8e428afb 0x25cc308840f122e 0x18ec30385db16a6)) (q (w 0x396c6d289331256 0x524396857d05c2 0x8f412c825b0ee2 0x5261d483a5073e) (w 0x24bc0ff8ac51c81 0x1cb65d089208afb 0x3d409441498292 0x25f64df87b08ee3))) (q (q (w 0xa32719c6f319dd 0x1ec20a4c14903aa 0x2b12720c0eb01f6 0x1cca566c2ab159a) (w 0x15f43ae86dd0a2a 0xea41cf860d125e 0x3b409743a98c0e 0x245c4c885ac9cb7)) (q (w 0x182c303820103fe 0x39864ef848e9cbf 0x182c30486fb1c61 0x2c3e58784749cc7) (w 0x397e48b86e11cbd 0x399610682110b49 0x177c48b8e4511b5 0x1aac1474e458bae)))) (q (q (q (w 0x128404383869ccf 0x39ae07487b09cd3 0x39b60d087870f35 0x39be38184d70e39) (w 0xa12738c4a50259 0x1242739c6a30d66 0x16c1ac4e7580b6 0x23f419988da9cef)) (q (w 0x26b273cc49f0952 0x3dc43f4e7b8c7e 0x39fe380871e9cfb 0x1e4a740c30f1415) (w 0x1ec2741cd5f0ede 0x3a16681877719fa 0xbaa743c2c71095 0x3a1c1764e898292))) (q (q (w 0x3a360a4818b1d17 0x26b2747c4e51095 0x14a42ba4e91853a 0x4b274ac40b1d27) (w 0x8743d84e9781f2 0x117a74cc13115e6 0x13947454e9b8882 0x5244858e8d0af6)) (q (w 0x1d5471a4e8b87f2 0x3a2e745857c9d1b 0x24ac30485f10d01 0x390a74ec1490c0e) (w 0x181c30486851d16 0x245a745c92b0292 0x397447683070bee 0xdb41b7833311fa)))))))) (q (q (q (q (q (q (q (w 0x1ac1fc86810ba6 0x10b446d84331012 0x52430386090d0a 0x24847458e431256) (w 0x301a745c82b1d3a 0x14a447688fd0dfa 0x15ec2bc84dd0a3e 0xfe42188809031e)) (q (w 0x181c30481490d06 0x3a7e26e8c869d3b 0x23b2750c52915b1 0x390c72f8e5d1d3e) (w 0x2e844908ea111fa 0x3a344998e9d11b6 0x1d7c485875b125e 0x397447e4ba19256))) (q (q (w 0x3a3c5814e439d42 0x23b272ec2ab058e 0xa6444d8e9f1c86 0x17c42fb8921122e) (w 0x3a34499875b125e 0x24ac5d0875f1216 0x14b432287389c87 0x390c2fd88da9d1b)) (q (w 0x24ac4158e8b1742 0x10563e784149743 0x19d23e7c33d0331 0x1cca4f3c61313ce) (w 0x1c72721c84b059e 0x376a745c703096e 0x2ef2747cb2b023a 0x3a762bb857909a6)))) (q (q (q (w 0x3a8e087811305ad 0x3a9638282ad0e3d 0x15f444d82991055 0x15f6497890b0eba) (w 0x38d2104c2091359 0x2cbc4998ea78eae 0x15f448589751242 0x1b842d9457d9742)) (q (w 0x19ba4c8c9171322 0xb8a754c6730416 0x7fc14c889b158a 0x38d2755c82b0292) (w 0x3a3c62a4e358ea6 0x13945374ead89ba 0x3ab44768c671096 0x3abe5e488fc9d5b))) (q (q (w 0x3aac14c889b1d5a 0x15ea2bec82b0afa 0x398c4904ead89b6 0x264618089909cc7) (w 0x19ba758c3b10ce9 0x3ace30b871d0762 0x7fc1638acd1095 0x19ba566ceab0d8a)) (q (w 0x18340064eb58c22 0x3cc3d84eb78c12 0x23b448b83110ea2 0xb8c1558acd1162) (w 0x99c5d081491372 0x24cc38082991136 0x15f428f882b1d6e 0x3904096457d9d56))))) (q (q (q (q (w 0xccc73c88db1b82 0x6dc4908b5f0afa 0x1b9c145828d0df6 0x2b362218d409057) (w 0x1d7c4954b5f8d8a 0x20ae0a482eb1056 0x23f424f8d031d31 0x582415c57d1056)) (q (w 0x40c53f4ba18066 0xcb473c8e6294ff 0x1d741754d418afa 0x6dc2e14e418292) (w 0x2484671892a9cc7 0x350474489750ebe 0x2bac4764d418dce 0x1ec407480ed1096))) (q (q (w 0x4b4579813100e6 0x226c6a08e41125e 0x20ae485857d1056 0x20ac4998ea71215) (w 0x24ac6a288da9057 0x181c30485db0bbe 0x20ac2e9890b0292 0x20ae41585d30e5a)) (q (w 0xb2450786950751 0x99c2be87170dba 0x52472e82e28753 0x1a642df490b9056) (w 0x350631d8ab115d7 0xa344ba81b71242 0x351641585290dd6 0x24ca720c75b125d)))) (q (q (q (w 0x242c4974d459a8a 0x372a1d4c9330752 0x236c476890b81f2 0x24bc5818ea109ba) (w 0xb8c3ad82ab05b2 0x52410081fb05d6 0x2484499882b0afa 0x351449583a912ea)) (q (w 0x24ce03f87708753 0xb8c16c89b912fa 0x7ec37b8e35160a 0xea42be81490402) (w 0xea62708c7e83f7 0x31fe11682310b7d 0x4a424d8033064d 0xe7e2be839f025a))) (q (q (w 0x5240c68e8705c5 0x13747204d459056 0x20d449588ed0d0a 0x15e426783f90822) (w 0x181c3048d450aee 0x1826415857d0292 0x21964328a8f1095 0x61c0c680ad0f62)) (q (w 0x4ac40480750102 0xe940ff84a11402 0x35ea495c82b0afa 0x2b1446d8e9f1322) (w 0x202474282e30942 0x51c47686c90c12 0x182c303820103fe 0x23f4415856d0292)))))) (q (q (q (q (q (w 0x2192100c57d03f6 0x2b43d880e11ba2 0x21403988ed1012 0x4a446d849b00fe) (w 0xe940ff892b025a 0x2b6066882b0afa 0x20220ffc4a11535 0x7fc46d840d1b06)) (q (w 0x15f441580ad0af2 0x393c48b40ad819a 0x15f425085f90922 0x137c721892e83ff) (w 0x23b467a84cf09ba 0x236c73b84910936 0xa040cd81eb03fe 0x181c1d2860d015a))) (q (q (w 0x1b2c415856d0292 0x1aac13081b71702 0x7044be807f0522 0x70c49086e90dfa) (w 0x15f40fd88fd051a 0xe7a056c2011136 0x7fe2be812d0942 0x2b4155814905c5)) (q (w 0x5261838976815b 0x8062be80f51cd5 0x8021cfc1fb1d5d 0x7742d942019372) (w 0x125448b86a3007e 0xdb41b7832d060e 0x20243d8840d08aa 0x17403f808500e6)))) (q (q (q (w 0x236c10081ff0252 0x23f430586071caa 0x1164056851f03f6 0xd6201fc57d1056) (w 0xa3424a81c31caa 0xe9437e8a310882 0x2b428f81fb11fa 0xfc425857d1056)) (q (w 0xfe4dc839f1136 0x23b40ffc49b1525 0x7ec47e857d007e 0x1da201fc0ad0a3e) (w 0x80443f40ad81c6 0x15f441584590ada 0x397c2eb872c83f7 0x226a100c03f0ba6))) (q (q (w 0x20ac221884b1462 0x7ee47e81fb0402 0x1cb2100ce550af9 0x7ec10088db0bbe) (w 0x1cb20fdc03f0ba6 0x174c0fd88ed1c8a 0xf54339403f807e 0x13407241fb87be)) (q (w 0xb5c19e848281cb 0x185c33a42019d46 0x309c22e439f974a 0x1e5c35043a5861a) (w 0x13ba2bec60503e6 0x13ba303c7a50faa 0x184430344ef8726 0x18ec5a983391a0a))))) (q (q (q (q (w 0x15f2304c6eb087e 0x135c62b457d8c06 0x187438f460b8d92 0x1cb658288508c1b) (w 0x252a3cbc2a304c9 0x1d2409d842f1b56 0x1d5c4f7817b0b16 0x2492217c03f0aae)) (q (w 0x1d5c17347a59632 0x214416384928f63 0x25223eac9e3051e 0xb1442188510eae) (w 0x20261338283058e 0x35c0cd88a70505 0xbdc23085a7019a 0x31ac61a42f785e2))) (q (q (w 0x3412415c75d0a12 0x1c1438f484b8dd6 0x226e16482e290cb 0xba2453c66f1251) (w 0x37fc3a648db847a 0x1ec616387b091db 0x23f64288c0b1099 0x228248bcc1b1235)) (q (w 0x10bc450492192f2 0xf6c1978983111a 0x1bac26784d7072e 0xb7a217c89905e6) (w 0x260c584829d0462 0x992497cb031257 0xb3c41542658ede 0x2df41658b769057)))) (q (q (q (w 0x1c0456683969297 0xdfa4bbc5330a72 0xb524bec5ef085a 0xcbc6fc42d581ee) (w 0xb5442849918612 0x2806356829093df 0x1732547c75319b1 0x27bc41841cb8396)) (q (w 0xf4c1ed866e93df 0x2a6e58b89c29527 0xe5a58bc70917c1 0x1cfc39e83db0e0e) (w 0x26441d58b8496a7 0x34c22183070606 0x10b42fa837e8757 0x1ae41484b778952))) (q (q (w 0x2e163ae82e696fb 0x2f8601f8cdd1231 0x336c41e8b771099 0x6043bd4be197c2) (w 0x30c0028a6d01be 0x309e60d881681bf 0x1ce43cb83db0f85 0x1a5e611869d0d2e)) (q (w 0x2d4c1e9816d0af1 0x1c2414e873c8f2f 0x136c3cb8be6986b 0x165c23447979846) (w 0x65262bc5e90c9a 0x31ae19783330f86 0x33d627384d70f8d 0x224a1c5c38b09dd))))))) (q (q (q (q (q (q (w 0x20ca277c911160a 0x20da682c8690a12 0x9c072472d8e5a 0x1b24595845d08fa) (w 0x39600284430dd6 0x2cac23e804d01bd 0x37e07284430dd6 0xfc4288ae1126d)) (q (w 0xc0c19a899081cb 0x120c08b80029323 0x110c1818991072e 0x14ec29a8d4581a6) (w 0x38d61db86749bff 0x12dc30383b91d61 0x38d41cb4e4183f6 0x1d744884e35977a))) (q (q (w 0x243c672884e9c87 0x390a722c03f1272 0x193471e4e438ea6 0x1d1a71ec6f30b2e) (w 0x9fc3924e4f8dee 0x14ec08c84829cab 0x3c1cb877d07b2 0x38c00284430006)) (q (w 0x3084449400f81a6 0x2f7c450477d921e 0x397e35a85aa9cbb 0x2aaa735c5e90b55) (w 0x39aa555c8a11c86 0xfc1014e6b8b2e 0x1f1601f87c48407 0xafa161c03f0585)))) (q (q (q (w 0xfc50642bf807e 0x297e01f8a5e941b 0x2cfa563c03f158d 0xfc5b34b3f807e) (w 0xb0601f82c096cf 0x270200ac03f0029 0xfc5dd49c1807e 0x6601f80189777)) (q (w 0x19e200dc03f0035 0xfc5544679807e 0x320601f8c809553 0x337255cc03f1571) (w 0xfc5b74cdd807e 0x2b8601f8ae096df 0x351a625c03f1895 0xfc69c4d47807e))) (q (q (w 0x350e01f8d429a73 0x339259bc03f166d 0xfc4cd4ce5807e 0x36ae01f8daa9337) (w 0x1d025f4c03f17d1 0xfc70f4741807e 0x293e01f8a4e9c3f 0x28a24ebc03f13ad)) (q (w 0xfc6f74a29807e 0x37be5f9892c807f 0x227273cc1291061 0x1b246da4e858eaa) (w 0x14061877a9b6b 0xb9c32d8ac48187 0x2432743c7570e92 0xb1c4e14e899816))))) (q (q (q (q (w 0x1d7c59f4e999086 0x376a753c84d167f 0x8f41714eab89ba 0x3ac63ab8d429d5f) (w 0x1a5275bc0151115 0x193423446958dc2 0x2eb456987249d73 0x3a244884ad38c22)) (q (w 0x399415b4e899126 0x167638c859c856f 0x24923b6c76d0f4d 0x1e9e48789391d0e) (w 0xb9a743ce5d113d 0x1d7475dcb5716ce 0x2d665ac81289d7b 0xe5a75fc01b0fc9))) (q (q (w 0x2ff4068830d0402 0x110c660845f08ba 0x248a760c6eb0d92 0x99c5574ec39816) (w 0x682761cec31d8b 0x18445f78725041a 0x70c76089269d8f 0x99c06680d70faa)) (q (w 0x2c1441889391d56 0xb9a3eac5210a4e 0x99c37b8af714be 0x20c42778af78eae) (w 0xf7c4b044ef84e6 0x2ff4186854307b2 0x1bac364844308ba 0x9cc3d88e8897fb)))) (q (q (q (w 0x9cc3d2872d1d6a 0x150c1ea83df01ae 0xbdc22f845d061a 0x147c364844317fa) (w 0x1e4c0f781b885ef 0x16fc19e876f04ca 0x992396c59312c2 0x192c0f7822f0f9e)) (q (w 0x31410087eb0e5a 0x110c3508cc108be 0x7be2c986eb0d92 0x1cb62c9872d0d41) (w 0x243a0f7c27303dd 0x18e43a4875714ee 0x330422f80c50e5a 0x1bac36484430d42))) (q (q (w 0x31613981ef0b26 0x3147618a770f4d 0xbdc1c983950976 0x322a062c51f0d92) (w 0x35c5d688510336 0x24dc3088ddb019a 0x31449c8911167e 0x266a062c7d509de)) (q (w 0x7be17582e70572 0xae63ab87551219 0x68c16286a51499 0xbde13389491c9e) (w 0xe5641183938eae 0x23f2396c2c7133d 0x241a3c9c72d178e 0xe541c98ec51d82)))))) (q (q (q (q (q (w 0x14d429d852b0a3e 0x1d7c3c94395818a 0x20c43648443126e 0x2eb40cd88088f27) (w 0x18446ed80cd01ae 0x20c449c89110f26 0x147c062852b072a 0x2fbc3088e54818b)) (q (w 0x20446a18755105a 0x20bc40b8eab01c2 0x1d544f543958d92 0x36c3d3c89d0f27) (w 0x3aac14c889e8f63 0x389c3c38ec68f9f 0x222444f8db5061a 0x1f3c06d80d90f62))) (q (q (w 0x147c3648443072a 0x1c4c4cd4395818a 0x208c3ab8e4f05d6 0x28ec75888928e27) (w 0x1c4e3898ddb01b6 0xe561ca80c50a3e 0x1b244508d3d1061 0xb9c1228ac68f63)) (q (w 0xe543d847cf85d6 0x2372062c443018a 0x1d546da83070cee 0xe560668443184a) (w 0x22740708d431099 0xe54404c9eb0fab 0x395476343958a3e 0x237a47ec61117de)))) (q (q (q (w 0x389c3c388fd0cee 0x28e422e830f061a 0x143648443072a 0x33458280c50236) (w 0xae440443959bb6 0x150c1ea8be48cef 0x237a3c3c6111d16 0xc343c3890f0432)) (q (w 0x143648a3908ba 0x147c22186770236 0x3340628395160a 0x22c73c43959bb6) (w 0x36d47558b7b019a 0x19de08d859b0886 0x23823c3c75f13d5 0x110c06682191472))) (q (q (w 0x19dc404c9111bb6 0xe5606283951272 0x33456982b905ed 0xe4c48742f78d92) (w 0x243217bcddb05ee 0x2eb233bc2b913d6 0x1b2433b86111caa 0x237247ec8931bb6)) (q (w 0x1d5c22189eb1472 0x9fc523494991fa 0x18445d689c70e4a 0x1b2406682191292) (w 0x14ac6ed88fd0b36 0x86451c88de91fb 0x23f422f890f019a 0x147c17b86c90886))))) (q (q (q (q (w 0x202406283950a56 0x3161ca852b018a 0x35bc06b82c71099 0xbde0668919105a) (w 0xbc42bd8bb31c11 0x8ac0a882a0872b 0xe7c392866f181e 0x9c1788b79114a)) (q (w 0x4844c8836c82a3 0x1c92090c2f101a2 0x1b8415582891882 0x4844128d6f0356) (w 0x9cc1ca857302a2 0xc0406685210a4e 0x1b242218db5004e 0x17dc3708d088543))) (q (q (w 0x2ae417b48098356 0x35c60c42f78542 0xbdc48d882f1ade 0x1b24221845f019a) (w 0x334404893685ef 0x36d475582a10602 0x110c17b8939123a 0x365c42142a1818a)) (q (w 0x13bc06b8af7120a 0x1c143b642f7819a 0x35bc163885089df 0x334418891d01ae) (w 0xa8406282f71013 0xbde0dd8a5e8543 0x2b1a150c2a11bb5 0x96c3a48c010caa)))) (q (q (q (w 0x28d45f148fd8eaa 0xb8c122824f1336 0x1c141db8e4c9293 0x2b1c3908725044a) (w 0x252440849c78556 0x23f441689c701c2 0x204c6da80e11022 0x110c002882f102e)) (q (w 0x4840a849498d92 0x23f444e83950ae6 0x36406d889f1b6a 0x149c29089491476) (w 0x147c36484430a56 0x110c38987b08243 0x110c3d881210a3e 0x3ada090c0c50542))) (q (q (w 0x16b2150c01b0032 0x1c4e2fb81a70c4e 0xdb2090c1211bb5 0xc4c8819100c2) (w 0xe7c71a8b790f06 0x34c0708027000a 0x11642b6887e873f 0x22a24a4c0cd08f2)) (q (w 0x2ce4155845d0602 0x243c0d586e11ade 0x1b242218949120a 0xe4e28f80cd0726) (w 0x25261718a3f1335 0x271e1af84ab0259 0xaac39283b716f2 0x36d44338949148f)))))))))) (q (q (q (q (q (q (w 0x15b429585270a42 0x1b24221847908b2 0x24d408d80050a3e 0x2f1c15c87d4978f) (w 0x227407080e3109a 0xe4c3c980cd0a3e 0x54215cc0c50242 0x33422c889f138e)) (q (w 0x213c11e839e82a3 0x38408d894905c6 0x21a4757839e8fab 0x9c1ca811b0faa) (w 0x1f56364844308ba 0x26b43c1823f0321 0x303c38283b7072e 0x141cf87210e4a))) (q (q (w 0x110c22e8027072a 0x28a24e3c0e10d92 0x271c4278bc78596 0x38408d87d50556) (w 0x9c1ca857302a2 0x14ac293852108ba 0x1b2422184790ada 0x31409083930a3e)) (q (w 0x8f40fd41518572 0x1c8437f8e4e8fab 0x224c3ab82e70556 0x271e28f86c9113e) (w 0x1d5c42e89491085 0x3ac44d14be385ce 0x174045836d0956 0xf641ea812d0252)))) (q (q (q (w 0x1c9425d83b70a86 0x11e422c845d0e42 0x2f8c155811b000a 0x2f8e22186c90a3e) (w 0x2f8c4878eb1109d 0x9ec3924be38a3e 0x110c22e8d45114a 0x14ec07186eb0d92)) (q (w 0x351422e427b8a6a 0x9ec487821911be 0x110c5f1853b0a6a 0x46c00286eb0d92) (w 0xae40a889c701c2 0x48406680c50726 0x69c31385ae82a3 0x291c171427b8bee))) (q (q (w 0x149c2908db5004e 0x110c23c84590ada 0x33408d80050d92 0x2d5c52f42b984b6) (w 0x228407080e48727 0x24443af82ed0726 0x39649b825b0572 0x37cc15cc99b05d5)) (q (w 0x14d611e82ea8727 0x15cc1c988a1073e 0x149c2908761072a 0x247408d856d0a56) (w 0x39422e80270cce 0x54406281211272 0x22a21c9c6c90886 0x1b846b78b390556))))) (q (q (q (q (w 0x160417343958356 0x57c283809d140a 0x93c4cd813902c6 0xe7e43582e304b2) (w 0xf54241804506d9 0x1e6c2a189910ed2 0x89425d87050c32 0xaac56387210e4a)) (q (w 0x34c6ff8851073e 0xc0c1ca88a101c2 0xe4c488821911c2 0x39422e8301004e) (w 0x3340a88939123a 0x31437586c90886 0x376c090811b000a 0x360c687817e818b))) (q (q (w 0x39637b8dfd12f2 0x48628f8bdf0189 0x270a0a8c99b05c5 0x1b741648ddb019a) (w 0x31422181210f62 0xae615e82b88727 0xe561648753133d 0x11641cfcd1110fd)) (q (w 0x16062b684bb88f2 0x2aac0708cd910a1 0x4842c0845f1c86 0x31436484430726) (w 0x204c06d8852818b 0xe4e6088d5e8243 0x3afa3d8c5ed1b45 0x224a454c0150032)))) (q (q (q (w 0x16ba4e3c82301b6 0x120a502c5f70c46 0x86441e4a47866a 0x2ce611d817e9557) (w 0x2d5e41680db1139 0x28ec40880e1102d 0xf1637983c49477 0x16ba5f1c5fb1a9d)) (q (w 0x7a25f2c1eb0cfe 0x2bba5fec25d0bf6 0x6ac3d84c018336 0x13747434c418dc2) (w 0x322e58280c50a3e 0x20dc6458ce51125 0x3a1c58280c509d2 0x208a645c51f160a))) (q (q (w 0x13746458cd98532 0x11e443f4d09818a 0x3a407a88709a1f 0x11644dc8d0f1a23) (w 0x137427488431a12 0x2f7c4174d09818a 0x3424645851f0532 0x2dbc07288689a1f)) (q (w 0x350e4dc87e481cb 0x39407480f516de 0x3945b7884e81cb 0x343c29580c509be) (w 0x2f7a072c51f1a12 0x3944878d0f8a3e 0x93c51a40e59a12 0xb9c72782eb16da)))))) (w 0x1c5c6728d098eae 0x39428f8c8b04e6 0x35145ef8e449a8b 0x3516072856d0a3e)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,15089819494550180372486),(2,548888),(4,118761685950662),(5,15101141145),(6,140204511707358),(7,160630891384678872741281714289239547617286),(10,119860593524869),(12,119860593524871),(13,119860593524883),(14,702641815212294172),(22,96768164470917),(26,8154397711225463095432),(31,16980598956),(43,113260906021007),(54,1153061708313141455),(56,7674750854955969683591),(86,119989023840511190087385094),(97,1106912743459423043588),(98,38085074496031039651766357),(111,240188780772717486578908463125),(114,631417124530499304748625879125),(143,257520848090832965900962045975),(144,6641539518845151330325),(159,9224371956933029240979),(163,123159597981849),(164,35062686146501874832449572),(165,66498963570875804693971084),(168,1540282),(174,123708548259985),(176,990910679573102740),(201,1004364845820747808),(202,222108194734179),(203,72544293960510362747117716),(204,56631627399206),(208,1315079681447600132),(220,161631296610310),(222,711654512695975969),(226,1044962122311327879),(228,1071984270167023791),(229,9076843046387410583687),(232,1892530),(237,118761551470745),(247,2097333),(250,1769972931565568044),(253,508963938873499696),(255,122060220833945),(256,8295797712875854511016283685928964),(257,12483674284),(260,2150158270771006118243477641109550),(267,1035950524204638342),(268,123708548259988),(270,118761685328007),(272,1135039063399170237),(283,14899601567),(285,131957436235919),(291,936844940431990920),(306,19949416080169151068422148),(317,132506520682669),(318,125906229428372),(321,103366241058964),(325,2015413),(326,166),(330,103366241001605),(336,981897982156111924),(347,6409528668278840055860658354683932),(348,17181941949),(351,103915996954781),(352,139100905971886),(353,139100905914525),(360,563013731270418492),(362,139100368904345),(363,1842008532686258180),(375,80273342496835),(379,12685058215),(380,108311694327940),(381,109411205955716),(382,116008275722372),(383,124804368744580),(392,117110136520837),(393,11953940561512800755716),(394,11953940565911115702276),(403,954875284611965060),(404,1026932878649892996),(405,125359158239381),(415,968391031363379333),(416,12027736546106405347334),(417,12027736550504854511622),(427,963883583378350214),(428,1035941177416278150),(429,17181311037),(430,1035945575865442438),(440,604181237950603220591672991878),(444,9224218816401005338771),(453,12839492374438441771036),(454,122059818131615),(456,140204713033950),(457,88860401641707632467689495),(458,140204713058485),(459,15053020595190753755202),(461,112709740839044),(463,67707742059730021288435797),(464,113809252466820),(466,35062686146509021792321613),(467,120406322233476),(468,563003284902903825),(469,95043462333967462457727414593742225031099345015054342),(481,1153060606586691772),(482,1148555359436914863),(486,138554573168781),(494,38387453479846891496267846),(496,968384434159108228),(497,572019280922140745),(510,77077544414117043620905126),(522,2271892347914856037619194541916176),(535,37270800830802584883437126095496419287932628164660),(542,1080987069898621072),(543,572019281996062790),(561,50583239688212),(564,9408911461862038323398),(567,633901773527669425848832401556),(571,9445881522748330311893),(575,51682885550102),(576,4353841476795803885593),(578,1153060608667254972),(582,122060287959238),(585,135802303979668),(604,522469789684899860),(605,1008890435345244245),(613,9371954918370892693659),(631,309522188201282710365987504156),(651,1135030266232471708),(654,436900845800595473),(666,2097201),(673,2555846082366163931527589801771038),(674,2555846082063747991168796903096350),(691,1080973868241920017),(692,140204511707231),(702,120896935915540699075215378),(704,689104075476361301),(714,5704802357),(716,15436906723),(718,2535593389368600766685292511404082),(727,1062977070777794724),(730,12617834633),(739,1076488417469587590),(743,1108018014988058799),(746,8412688192242479177875),(771,2515281263158786803703400460992540),(772,11601929382714764521210639624295341629657546358812),(773,68725584339004),(774,4612235521360380002349),(783,13429734148748914294828),(784,307042076661112988414421516332),(788,9445881522748665798861),(793,1080994217999302828),(794,1108007568822436055),(795,1135037413527748780),(804,13503521126143398363182),(805,13503584177088541343790),(809,77380661380308926490812592),(816,1080995317645164718),(817,1144046262788145326),(818,1144045712428351662),(827,140202765844576),(828,1148557009711169777),(838,54432000286740),(841,11601929382714764460358457239573048944642750562308),(842,1031423832416821401),(843,21103887990178701400275674759837409298),(851,1022438075987951764),(905,1099010815599329453),(906,74357940935341590908985522),(918,140753663074461),(920,9408812373322977894598),(922,463922444504735766),(927,69826371108926),(928,76473561164703736517722269),(932,140754603065566),(933,623994321104915166432152141844),(936,15369412756),(945,1751936540138848260),(946,4280081520999218257940),(947,1769950938648330244),(948,1787965337157812228),(949,140750106255527),(950,32038784983802034472189980),(951,1823994134176776196),(952,86321931550853),(953,4280131071041755308100),(954,1148557009039884445),(955,972877035583185029),(956,3252501),(957,19948382936384840604368900),(958,1008896484806754356),(959,3350807),(960,3350811),(961,3350817),(963,1974497),(964,3285285),(967,3252519),(968,3285287),(969,2089201),(970,3350823),(971,555361926702969179923416419251334754328599),(972,14352044320389790793794),(973,1783483730447679532),(974,1819512527466643500),(975,1842030525603495980),(976,3350833),(977,14499618272979467206722),(978,138550612820070),(979,140199813054516),(984,1099005318040944804),(986,3252549),(987,2990405),(988,28110329535436439895031814),(989,1148541614467629209),(991,3252551),(993,14942340130748496445506),(994,1892524),(995,14610298737421724516418),(996,51682885648454),(997,815235655193903188),(998,80273342496875),(999,2097309),(1002,797199263431647311),(1003,121502545084448),(1004,1026900988382969956),(1005,900800198816596040),(1006,954843394345042004),(1010,1134987379439861884),(1011,1143994578694602878),(1014,1080944183911415920),(1015,963850593599782998),(1016,1035908187637710950),(1020,562997787881611289),(1022,657604719426961424),(1028,76773467951500054755975189),(1034,1031445275377049801),(1036,1031441426146336915),(1037,684627416702812184),(1045,5132014198392055422242505721315476),(1050,990910129817165977),(1053,77380587593325485431103688),(1061,69826371084375),(1066,711649014467035166),(1068,8228216247351033626654),(1074,563013732343971899),(1078,139104395829405),(1079,8892362091552025682056),(1080,1008886589873487968),(1081,60480052568102),(1082,8449622216635707965641),(1083,9445872495206566863053),(1084,9445872508951535780027),(1085,1139548159779504309),(1086,8892362086054467592393),(1087,1008923978503495828),(1088,15053034108739421585474),(1089,125906699378869),(1090,127008962699465),(1091,572025879535558743),(1093,810728206269186100),(1101,16980025520),(1105,604184865318429941228973097109),(1106,309519165997544756919897989124),(1107,8854932610720404930640),(1108,1135026966690889852),(1110,68726255427661),(1112,563017031214735420),(1114,127558852821190),(1115,586853704731496090487578239174),(1116,4686004481607642964069),(1118,981901280825409620),(1119,77380587633871627382128813),(1120,633901773896676373164203933900),(1122,70126110063691354535428228),(1124,1153045214430691535),(1126,8486403092793753395252),(1133,17181409329),(1142,631424986976067800034003714128),(1150,140203907596445),(1157,117111478526105),(1163,1026920230775914596),(1168,98967992909876),(1173,96114288695372572531335198),(1175,96114288695372572531589150),(1177,10537345157),(1181,4353895523839958990921),(1182,572025880072405054),(1183,531476438915391510),(1184,4612208495363965493316),(1185,69825297276990),(1186,1148541614803321040),(1187,563003286044123168),(1188,122058408452253),(1189,9445881518900375175325),(1190,1071984270166614182),(1191,4686036009554417606718),(1192,1153061708313116883),(1193,982960057972650308992139182084),(1194,4612208489316315996180),(1195,7516889155),(1196,572025879938170940),(1197,7969952822025367494789),(1198,8744567407048492089396),(1199,9445872512251077689564),(1200,4353927054535982620742),(1201,8006697660041149349940),(1202,1148557009576755388),(1203,8302025742199402438809),(1204,12950091770787864870978),(1205,140204712886453),(1206,1148541614937571544),(1207,977365238222061640),(1208,65288635654557348558962718),(1209,508967237945262128),(1210,231),(1211,8275537592843072004576358370549826),(1212,2089138),(1213,9003074083391570256068),(1214,72846304040972138493558980),(1215,1761458),(1216,1040450275608510665),(1217,572025880072536158),(1218,572017632124526614),(1219,4686004479957704302662),(1220,436895897662758937),(1221,73752777004220180550230217),(1222,9371923354684687646792),(1223,572025878662783005),(1224,2150158273491421285300415744196626),(1225,1139514072368562330),(1226,1026943867390058592),(1227,69827377872958),(1228,689132662241525788),(1229,1523889),(1230,8117540287063462060180),(1231,17181843644),(1232,9445818456959310438553),(1233,8006589573650897764380),(1234,7379386762146062336052),(1235,139104663273524),(1236,9371635122109512581172),(1237,8855126288044705611828),(1238,262470492037476332793191841836),(1239,1098995419684708499),(1240,103366241132692),(1241,77380587620358628872519861),(1242,1153060609606779061),(1243,563000536661000252),(1244,135),(1245,47834460618772),(1246,86321931640968),(1247,2015379),(1248,77380587606836832189685934),(1249,134153036538004),(1250,74356907868128911886516256),(1251,8264952076524132671509),(1252,7969952819276588228755),(1253,1080989265095893016),(1254,127007083520132),(1255,1071984270166769830),(1256,175),(1257,9297843613625530097688),(1258,132506721747080),(1259,1148557009711145149),(1260,563003286044188752),(1261,16980517052),(1262,572010485097619518),(1263,1728678),(1264,9335052421375286984858),(1265,17114218662),(1266,572019281996005438),(1267,4169432590550647283760),(1268,1085495065156288648),(1269,2097393),(1270,9445872508951737270445),(1271,9372085499664435216408),(1272,14429864102),(1273,132506721763464),(1274,132504641388680),(1275,140754468339869),(1276,4612235521360111509533),(1277,563012082607030332),(1278,74357940935342691024781490),(1279,7969952819276588228756),(1280,2056370),(1281,118760745934993),(1282,1139543212245418148),(1283,8560320698775009566884),(1284,9445881522749001547998),(1285,10779756655022886570788088330953265099869750607876),(1286,623995533130310267332200071364),(1287,139102516584601),(1288,9002970490152766570589),(1289,11990861078954968186946),(1290,563007134804353069),(1291,851249057237991532),(1292,572010484829143110),(1293,1139531116677685405),(1294,76473561146694288360972484),(1295,9335097462319832735908),(1296,76473634987712128721838227),(1297,563017030409265229),(1298,9224471042172615540923),(1299,139100368904339),(1300,2089132),(1301,139100368904325),(1302,572010484829167686),(1303,572025879938302044),(1304,436895898602479645),(1305,508960090381426720),(1306,140204578291884),(1307,508960090515308561),(1308,454914145604223049),(1309,810733705034899477),(1310,114905475416096),(1311,122058341343389),(1312,792702262082175068),(1313,508963937866604583),(1314,74357940935341591244529842),(1315,4353823459647911280647),(1316,4612235521359776161861),(1317,122407650373614628820762655),(1318,134153036538020),(1319,127006076666023),(1320,8117414171977157157004),(1321,114358941221000),(1322,1540241),(1323,9003056068993060470853),(1324,77078097897519442973646995),(1325,4169432588350818664516),(1326,4538421519069932724292),(1327,12685058222),(1328,68725651431484),(1329,1148553160882610271),(1330,4169419070955336572998),(1331,900799097895395409),(1332,9335097462319832473764),(1333,127555161096327),(1334,436900846605959197),(1335,436900847075696665),(1336,12617834661),(1337,1153061709319946478),(1338,8560320698775009263749),(1339,4612235521361185644636),(1340,563017031214735452),(1341,8117414156583860076691),(1342,563013731270230067),(1343,8449599696438547423365),(1344,9224480056518695886995),(1345,117108659953811),(1346,999898082852634654),(1347,436896998315434013),(1348,594278926303840326245927731336),(1349,1085481869674422414),(1350,9335025395928627650713),(1351,17114833053),(1352,572010485164269597),(1353,508966138500735047),(1354,4612235521361185251373),(1355,1148553160883421371),(1356,1144046262788087982),(1357,12617949332),(1358,436900847075696657),(1359,562997787881807901),(1360,9445818464106941358256),(1361,609133602681335011797570863156),(1362,4353927054535982473286),(1363,4058752127208035762198),(1364,17181352081),(1365,8301737478833740251164),(1366,135802303979653),(1367,17114652850),(1368,572024230469492830),(1369,9298185943824139460677),(1370,20605326119329653072614739004164243522),(1371,74357239914028594649227462),(1372,17114734773),(1373,4685981958109867147281),(1374,9076811514592278274246),(1375,1108004270018969747),(1376,118761685827731),(1377,140204511600855),(1378,103915996954748),(1379,12685000861),(1380,454910297112084500),(1381,4353927054535982620710),(1382,4612235521359440683085),(1383,572025877857533981),(1384,135253286338695),(1385,448179029088841898906497097820),(1386,7969952822025031950489),(1387,314470321470415540720478142508),(1388,56631157776457),(1389,1040449725517078681),(1390,2015443),(1391,38387748713329811161628710),(1392,17181843613),(1393,9445872500154570481865),(1394,9445818456959042117839),(1395,9445746396066469306525),(1396,972888030967963781),(1397,4538430527368699109414),(1398,8855473082259450224692),(1399,37783212016546201601605668),(1400,9372081014208897974367),(1401,14496768133),(1402,4169432575156343152648),(1403,17114603701),(1404,138553766846531),(1405,15503605935),(1406,17114833134),(1407,463926292795432998),(1408,8818075149170713051206),(1409,69827377725500),(1410,2089141),(1411,9224218816401005338781),(1412,69827377741886),(1413,15503605926),(1414,1108009218291196117),(1415,40545916528978668292919869428718125092),(1416,103366240837765),(1417,103366240018453),(1418,8117414171977157157012),(1419,572022030170808351),(1420,1892533),(1421,35667149065321336745304102),(1422,562997787881611284),(1423,9445872513900143747260),(1424,8855473099851636269140),(1425,463918595878494230),(1426,69521056619354309393874973),(1427,9076843046387410083975),(1428,562996688168656916),(1429,51682885672982),(1430,463922444504809545),(1431,572025879736934494),(1432,77681158607051135160295560),(1433,465520164125399268087636467780),(1434,124807187701924),(1435,16980385937),(1436,1080995317645295775),(1437,77380144857962415681773744),(1438,1067447680156934276),(1439,16175079605),(1440,140754603122926),(1441,15503605895),(1442,35667370430758768689618982),(1443,122057536037009),(1444,1067415241476603984),(1445,1153061709118619759),(1446,2056373),(1447,1148541614534877394),(1448,39),(1449,8275537590727082831315641160974398),(1450,1148555360443547759),(1451,8855247886883912065045),(1452,5645370276479947579460),(1453,344406301240456781604946178421155097722960),(1454,9445881518900173455532),(1455,563017029469773901),(1456,314472437459597813035324481574),(1457,9445818456959310561485),(1458,1122439),(1459,16980091054),(1460,245),(1461,562996688168853533),(1462,1135011022027219100),(1463,2089213),(1464,1153061708850118822),(1465,9076870068535266418886),(1466,73752444949314401467441285),(1467,72846230253987597116801177),(1468,2150183033198643116711202311913476),(1469,9371972920119111884869),(1470,2056438),(1471,9261364533069014925476),(1472,211),(1473,563003286043746333),(1474,16980385980),(1475,1080989266974941236),(1476,131956697792617),(1477,999917878961578119),(1478,1080989269122424916),(1479,131956831232101),(1480,563012082607079492),(1481,1293597046759004971236982133828322460260745252),(1482,77380144799411771899838671),(1483,15302295669),(1484,348491185633614272747359012979740235178194),(1485,1026930678283706420),(1486,1108016365787996326),(1487,17114734823),(1488,8117540287059636330629),(1489,140203907670245),(1490,68725181653069),(1491,332152148205239737023341769194789487059014),(1492,1098981675319574661),(1493,14315051745353585434628),(1494,4612172464368527310884),(1495,262468981064678267941168398340),(1496,4169432588350818648072),(1497,508960089911697440),(1498,56826191711672146827321412),(1499,5172623582530499508263138301018150),(1500,1153061709319946462),(1501,12483698833),(1502,123314603042287727034376258),(1503,4685896383670841393178),(1504,4169459613798752714829),(1505,436899197338517535),(1506,9224218816401206665373),(1507,17114308765),(1508,1761461),(1509,572010485097603104),(1510,1153061709319749847),(1511,9445872510600199241915),(1512,122056462180487),(1513,7268733317656396030084),(1514,140204712845471),(1515,9408812373322977894601),(1516,16980025517),(1517,7674638254518985359493),(1518,7674750854955835465861),(1519,17114833118),(1520,5132006762590610922095719823769628),(1521,9445818463006959935664),(1522,72846340952470835795624072),(1523,123314344747336099095494722),(1524,981897982156251301),(1525,563003285440167968),(1526,572025879736918076),(1527,37783101295547713162223652),(1528,125357748953229),(1529,68727262240860),(1530,563013731270230075),(1531,563013731270221853),(1532,1148555359906676951),(1533,572024230804594735),(1534,1085478022256140424),(1535,1148557009576886460),(1536,49872802267601567006629956),(1537,2271892346101135253292025345753104),(1538,1040453574143418569),(1539,1108007568553976009),(1540,522476387627212836),(1541,140203907596469),(1542,2150158270771006118236879765995536),(1543,563013731270139949),(1544,4353900032388126400519),(1545,4353900032388327940143),(1546,2353021987840693798823959604543492),(1547,35667149065323536439697440),(1548,103915996545052),(1549,16980025492),(1550,77380661380308928101482672),(1551,4280131071041889673284),(1552,16980025508),(1553,69826908086366),(1554,141295700902000),(1555,1139494278540984344),(1556,9076870067985376272585),(1557,9003002018100078477460),(1558,72846340826363998915141768),(1559,4686022498754461556768),(1560,1026940575633997924),(1561,4612172464368527114300),(1562,572022030170824763),(1563,3837359656632179630088),(1564,247610980104290664207699984388),(1565,76170185763930494244798588),(1566,11658626014899555631132),(1567,118761685827679),(1568,127008962543797),(1569,572022031244574779),(1570,5111771402567281864138860839272596),(1571,77380661434358721370620077),(1572,16510238759),(1573,8043748802220925706372),(1574,463918595274121235),(1575,2271899778577775274351287710793772),(1576,2271899778577775274351287710793789),(1577,15053047628335000698926),(1578,563003286044188704),(1579,1148550411634647238),(1580,981902380337037398),(1581,972895731106521223),(1582,1108007568553976006),(1583,522468140417458244),(1584,1148553161084747948),(1585,140203907670193),(1586,3837377671030823256069),(1587,14295670941),(1588,14905473675745324285998),(1589,2150183035919168982243682177048642),(1590,8523409192380991725769),(1591,35667370430758769427931209),(1592,4949442797771027061301771655233544),(1593,563003286043754525),(1594,122408425186410819356295234),(1595,119688342092277903713206338),(1596,4612194982366664065072),(1597,9408965512753544028359),(1598,8855446076609772716231),(1599,4353900032388126728239),(1600,16174760113),(1601,436900845800652817),(1602,9076838534540707905671),(1603,6678284360167790911561),(1604,959366236432547868),(1605,631387505110039971237869559860),(1606,1080983771162443888),(1607,35062833733974060490694733),(1608,959376134184804486),(1609,103366241173652),(1610,70125667467949770584162437),(1611,563013732344234075),(1612,1040453574210543748),(1613,73752444949314404689027219),(1614,7969916788280344584325),(1615,8486213912474090856478),(1616,7822126636516986896468),(1617,9445881521099734130863),(1618,3837359656632179695633),(1619,4612154448320548937801),(1620,35667370430758769629257801),(1621,12027664488512367419431),(1622,157909629654286698483545790378371950616637),(1623,9408979022453182972082),(1624,4353900032388126875727),(1625,14462814868921438027822),(1626,10847149426239775031335),(1627,118761685459079),(1628,436893149621911583),(1629,16510238895),(1630,1148538315999994054),(1631,77078097884011393944461510),(1632,454914145603756037),(1633,161631296610313),(1634,436899747228540953),(1635,62871669684270893469147278),(1636,4686004481607642964062),(1637,9445746397715736682697),(1638,9445746394416597770399),(1639,972888032578576517),(1640,16980385973),(1641,4353854987594685947923),(1642,127554355929223),(1643,9445872513900143747292),(1644,123155503644725),(1645,16980385949),(1646,2072817),(1647,37783101295547712356819004),(1648,531485236149411910),(1649,4686004481607642964038),(1650,17114603677),(1651,38387748713329811161538633),(1652,609136020865042665328319463561),(1653,77380144830940816776732848),(1654,572025878662602781),(1655,140204713099502),(1656,508960090515644448),(1657,1013427024415588488),(1658,119688268305299409180672066),(1659,7785431306752970793092),(1660,508960090381033489),(1661,1035950523265114246),(1662,118757524643975),(1663,4353940564784773193801),(1664,1004356048922083357),(1665,118759403757715),(1666,8302030215556687446044),(1667,3837386685927331012676),(1668,9408974508407926456476),(1669,51682885648406),(1670,954862087519248519),(1671,17114832991),(1672,8264848494286016135264),(1673,2015477),(1674,572019282331623472),(1675,8191282205918462345350),(1676,4685981954811332132895),(1677,4685981954811332124701),(1678,436899747228942367),(1679,11812577437),(1680,1441853),(1681,96765547094108),(1682,103912372674652),(1683,2089211),(1684,17114734814),(1685,508960090515800137),(1686,436896997979717663),(1687,86321931624581),(1688,1108004270019092678),(1689,35063018201414797586178116),(1690,1080995317645303982),(1691,436900847075713049),(1692,17181155473),(1693,140204712829085),(1694,4280059003001081602073),(1695,160630891364396463137371789459258297491460),(1696,38387748713329811161595942),(1697,138548264075388),(1698,631387505110039971237869559836),(1699,12617990289),(1700,16175079612),(1701,14295670917),(1702,9445872506202488479932),(1703,77380144848956865694474416),(1704,454914145604149268),(1705,4280153591239049781284),(1706,563003285842878496),(1707,75566940623003906559590578),(1708,436899746758762513),(1709,9003002018649834406021),(1710,436899746758762521),(1712,572017631654305817),(1713,508960090515300369),(1714,8117540287063193264261),(1715,67103500528900082706825364),(1716,15504023750),(1717,9335065929974743187652),(1718,74357719601440902302261449),(1719,125906699329684),(1720,9445881521099398504670),(1721,140754468872349),(1722,8449581680390569533588),(1723,14497161369),(1724,17614238560735380151456110419145769004),(1725,4612208489316181639228),(1726,9335178530960543547549),(1727,8117540273316345094277),(1728,1108004270019068111),(1729,10268868753),(1730,9002984002601856114836),(1731,8302007727800557535380),(1732,2576128491667288936085707345477676),(1733,9335025395928628043977),(1734,1139528917520589001),(1735,508960090515251217),(1736,72846340893922941463986312),(1737,8302034753247350726857),(1738,572025879736934462),(1740,1153054011597586640),(1741,8449599696438547783828),(1742,9003002018649833898131),(1743,563003284634443793),(1744,53332622811168),(1746,981897982155882520),(1747,140754602827983),(1748,127555161235591),(1749,1013429776953188487),(1750,10597091255186772397815503801025967503148503646252),(1751,1144031963700273247),(1752,77380144848956864486310063),(1753,131956831232073),(1755,13825605775),(1756,9003074085041039106244),(1757,1035903237687017488),(1758,16510140563),(1759,73752444949314404688797843),(1760,118760745934983),(1761,12876304794493026664514),(1762,14496768009),(1763,4612235521359775965229),(1764,959377231817375880),(1765,117111478493332),(1766,10268770325),(1767,5645316239881824518212),(1768,436900845800644625),(1769,572004986935042073),(1770,13503584177088541343783),(1771,8265105231900637823121),(1772,1044930232447017093),(1773,50583374045204),(1774,12027736547755672788998),(1775,262463237744553761983627837444),(1776,436900846605951005),(1777,135255904018661),(1778,1031442526463664276),(1779,9298059812248247607377),(1780,1067469673342738564),(1781,1130538761300140230),(1782,9408947493956988100806),(1783,138546250604636),(1784,3910970977696532979718),(1785,15369461941),(1786,4169459613798484222000),(1787,1008926177124515936),(1788,262470492037476332790507159556),(1789,609136625549358436973267959942),(1790,10268868743),(1792,436900847075663889),(1793,8449599694789079015572),(1794,604171565363247490315808981016),(1795,1044931882184147077),(1797,73753035317191154398240964),(1798,16510312614),(1799,127558852157576),(1800,122060287959250),(1801,122060287959187),(1802,127555161342085),(1803,17047535735),(1804,9445746396616157954201),(1805,8191327264454321799303),(1806,67103352950438944727679108),(1807,6862968002277859770501),(1808,38387896309805347112812623),(1809,32644723754748930249170997),(1810,572004986935435337),(1811,119687567288493311217205314),(1812,17614096571487847391846150224063021060),(1813,8117526769666905809044),(1814,990909029500002437),(1815,66498890031625530464845957),(1816,1108016365720846534),(1817,140204713033959),(1819,15973802213),(1820,4612208489316181753876),(1821,963883583378350217),(1822,1148550411634647206),(1823,2150187984958800258232302042628102),(1824,20605326109426132610780269359451734044),(1825,141304223744096),(1827,436895898468065297),(1828,436899746758729745),(1829,5213208217245303090150053991121084),(1830,20771479616327491572077834781940203566),(1831,140754603163870),(1832,1013427024415490181),(1833,118210990121096),(1835,972894627769155717),(1836,117108525703304),(1837,972894627769245832),(1838,1139532763596046388),(1839,9261364533069216522436),(1840,1108007568621101222),(1841,6161744005855139651654),(1842,4280113054993776877613),(1843,16510787750),(1844,70125630574459423940616337),(1845,9003096605238333579460),(1846,32038674276312695781498884),(1847,563013732344225877),(1848,123709353566356),(1849,135802303979684),(1850,9076770979996205637767),(1851,1035941177416278183),(1853,18777597050402363529304283675741339692),(1854,8265105231902516945049),(1855,572025879938302012),(1856,88307766517957015358844655958082086562537603932037126),(1857,2393581855892524201326361998049284),(1858,1157565304047271988),(1859,999898081779482676),(1861,563013732344258651),(1862,4686022498754864357455),(1863,3468402264857574121497),(1864,2150158270771006118244577354039340),(1865,572010485164728400),(1866,4685981954812607651913),(1867,118761551274137),(1868,9003020013802527391772),(1869,950323299224297492),(1870,1010196855158174857030877593632),(1871,6678284360168126455881),(1872,572013784035156041),(1873,15089828501747556081668),(1874,563013732343963701),(1875,1013409432430575644),(1876,508967238012370989),(1877,563003285574426644),(1878,436895898468458528),(1879,1540145),(1881,37783433390990833404936269),(1884,9408924972660920434886),(1885,2097405),(1886,2072801),(1890,17114652853)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2719864,get4 s2719864 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2719864 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3422523c117148d 0x394139851f17be 0x3966a28c8b029a 0x232c2a187d505c5) (w 0x1f564888b3f126e 0x116c4048c010505 0x13a442882c7019a 0x66c73982909013)) (q (w 0x99c221859d1aa6 0x214459f8937058e 0x137448888a109d2 0x1b840d58a4c9803) (w 0x1a74106871e9917 0x18446a98c010342 0x13744888b3f126e 0xb1c645891d061e))) (q (q (w 0x300645084e910a2 0x118460081d1124d 0x24dc13384431012 0x1b243ea8a4b0f16) (w 0x13744888b3f0dd6 0xb1c46584e7096e 0x228406284e910a2 0x3dc649478b81ca)) (q (w 0x13a442882c70f16 0x3944508267018a 0x351a3eac2990f17 0x6ec6db8139158e) (w 0xa341e8817f02f6 0x232c28f886b0a86 0x26346bb88e08a87 0x26366b489269013)))) (q (q (q (w 0x4542418b23065a 0x232c1848b7b0ed2 0x110c3758a4706be 0x291c00784609497) (w 0x14ec67a88091496 0x110c3ea88310a86 0x232c25b86eb0d92 0x13a442884dd09ce)) (q (w 0x14ee3c580e5018a 0xb3c0a8c13902a1 0x36bc26f885102f6 0x3aea2a1c51f08f2) (w 0x3142a1878b9c86 0x316072853b1272 0x3aac62a8e8f01bd 0x2c145b7889e81cb))) (q (q (w 0x2abc330453b81ca 0xfcc355824504b6 0xb3c677896505ca 0x227c41b86f70ea6) (w 0x137c2678b051d0e 0x14ee062853b09ba 0x150e514824f1a3d 0x1f561398eab1476)) (q (w 0x34f2465cb6f105d 0x1f544658a478d92 0x2a3c40847d58886 0x137c26e8299105e) (w 0x30a29dc53b0faa 0x37c6ed47d581c6 0x292e066887e81bf 0x137c5b78543109d))))) (q (q (q (q (w 0x14ee29d858109ba 0x5400d80190039 0x2a3e1278a288a87 0x224c600c75705d6) (w 0x4dc0bd4d09960a 0x342629d8d089a3f 0x222a69ec7030979 0x5ec03f8073026e)) (q (w 0x17e444a4d458252 0x215c51c885e9abf 0x241c6b489049473 0x14ec66c8d089b2f) (w 0x210c688887e9b47 0x1d4c16682e49b6b 0x93c6da8a9f121e 0x11e422c8a291372))) (q (q (w 0x14ee684853b1b46 0x14ea54fc24f05d5 0x35a4492453b9802 0x9bc0e84d099566) (w 0x2a7e3ab8a9e9b47 0x17c432682530d01 0x37fe00588de9b6f 0xb8c2da81d50709)) (q (w 0x297c53882849c13 0xa3414581bb0d46 0x16c271ac8a104ce 0x38d20eac1d5039a) (w 0x38d629d88310532 0x37a722c4dd0b01 0x37e45089ef09be 0x24e24f7c4df10a1)))) (q (q (q (w 0x3144888e4501be 0x37e29d8e350236 0x99c0e8893b124d 0x37c2b688090dd6) (w 0x38d406284431142 0x26e43f340df8a76 0x2144722c0f501d2 0x21fc0668ddb09be)) (q (w 0x11e471a853b1222 0x388c6194e5588b2 0x22d42f889370c22 0x74448e8b7b0d7a) (w 0xcb419989271ad2 0x110c23e835f0886 0x31406f88090dd6 0x14ec71a8e550ada))) (q (q (w 0x3143c58938818b 0x31629d8e550ada 0x37e1618b150405 0xb0e0e886bd1169) (w 0x1374072453b8be6 0x309c41740e58a52 0x3a8c1e983968f17 0x3642bc8bcb1b42)) (q (w 0x4761798529023a 0x33408e80e50f15 0x31450c85291656 0x306c3d240e58886) (w 0x35bc48b830f1416 0x1e2c37584431832 0x202630785a48f17 0x2f643a085930336)))))) (q (q (q (q (q (w 0x209c41286dd1842 0x322c58c882f1022 0x3a0448d47419832 0x245e37584430f4a) (w 0xefc45b81dd0701 0x26d4399875b0c66 0x245c36e8c2117b2 0x99c6458a010e82)) (q (w 0xc0436484591832 0x245e4dc87da916f 0x20f446f8a2b01de 0x15b4256878b116e) (w 0xcb4179845908f2 0x14a45958a19009a 0x133c23083b51d56 0x39422f84df09a2))) (q (q (w 0x1e2e36480c50886 0x38941848d3f0e81 0x286417985290f16 0x133c23083b51d56) (w 0x39422f84df09a2 0x1bac36480c50886 0xa34704888c8e83 0x20dc08782cf1322)) (q (w 0x12b43a08817113e 0x2cac22c84790ada 0x286419682f30a52 0x134423083011d56) (w 0x110c072845f09be 0x2cca072c6c9018a 0x22c453b82ab08b6 0x1e1c412882d0c22)))) (q (q (q (w 0x33436488230ea2 0x1fc42f988b4821f 0x99c1638c928e83 0x22de0e888468f17) (w 0x25dc10082670f16 0x344066844305e6 0x1c0408787f901b2 0x31407286eb0d92)) (q (w 0x1b2475189769403 0x255c3a88af892ef 0x364500848312ee 0x1c5c0728443021e) (w 0x33437580c50e02 0x253c14e82b6821f 0x22dc42288b10b26 0x2cfc13387510e96))) (q (q (w 0x1e2c38087171086 0x118417887c30f52 0x1bac56685390886 0x2c7429986c90e02) (w 0x7443f842b7818a 0x8f412d87ed0c12 0x99c4dc82e30fb2 0xb1c07781011916)) (q (w 0x1b243808acd05e2 0x8f4304478b818a 0x182664582e3108a 0x18244a7c9d114bd) (w 0x2cfc133874b116e 0x1c5c15b878b1086 0xbc422f8701159a 0x394364844308c2))))) (q (q (q (q (w 0x43e062810f163a 0x58a15bc6bd051d 0x2744563416382a2 0x1fe441b89490c13) (w 0x147c087881710a6 0x272087c0c50a7a 0x57c17183cb04b2 0x2bc204ec15102c6)) (q (w 0x147c04e885d1056 0x210c668884e8f17 0xa0c0d181a90f16 0x20ba3c5cc191ade) (w 0x35c415c82319a2 0x1e2e06684590f16 0x2a6c45bc9d11589 0xaa40dd820292af))) (q (q (w 0x31c4c942a9851a 0xb240d488711336 0x1df44dc82671136 0x2ab4624489b921e) (w 0x30431d810b10e6 0x120c02f82d71c7e 0x5340c48ea3024e 0x3904183830f072e)) (q (w 0x964406846113ce 0x24d41718ddb047a 0x334459f88c71236 0x1bac364844308b2) (w 0x20ac06285390a66 0x226c45b8c8b04ce 0x11e439b878b12ae 0x394062853d021e)))) (q (q (q (w 0x626063817a80bf 0x224c3c5cebd113d 0x17e08780e500be 0xa2c0dd8a5f0925) (w 0x652087c0cd051a 0xa8c2ce86a10b76 0x1c0439c8c3510ca 0x1a842dd8e3e8547)) (q (w 0xb7c08a86971322 0x1ebc118804d0d92 0x1ce41ed82f10f86 0xa8c22186eb08fa) (w 0x1ce417883db0f86 0x139c26b846108fa 0x1c045848ddb1656 0x31437586c90886))) (q (q (w 0x24d466487a48b3b 0x255c44d8b3f19a2 0x167407280c50dd6 0x24ba087c05f021e) (w 0x214c23e87ad085e 0x4447518acd0ed2 0x110c3808b2b0226 0x10be44486eb0d92)) (q (w 0x3642178cdb113d 0x10be40b8a3b01a2 0x224c217859d0f15 0x314072805f021e) (w 0x21143088ea680bf 0xb1c567871f1086 0x14a43a88a9b0556 0x1cb2072c6c90e02))))))) (q (q (q (q (q (q (w 0x394062410f8ebe 0x10be066895701cb 0x7234bcc6b0d41 0x1cb607580fb1372) (w 0x10bc58e80e501ee 0x350a217c95701cb 0x7aa3a8c89b19a2 0x6ac6f985f91336)) (q (w 0x3ac07d87508f4b 0x14a402f80e5085e 0x74c09440e5818a 0x10be14681d385c6) (w 0xaac5678d45106d 0x14f4429851f085e 0x1d4607280c500be 0x3a43d6c9b91115))) (q (q (w 0x2c74415c83701ea 0x3af444f8751019a 0x31429480e51126 0x7044fa40e580be) (w 0x39f4396887e8ea3 0x11642b6858109be 0x764171472d88f2 0x2bd463441d98506)) (q (w 0x116c199889b8f86 0x2c0c4d187f509ae 0x76415582c7159e 0x17404283db0462) (w 0x4a4096847d1306 0x1c04584859d159a 0x31437586c90886 0x394396811b000a)))) (q (q (q (w 0x21c20ecc95700be 0x3422396c72d1372 0x4c425488df0666 0x11f419687e500e6) (w 0x1bac364844308c2 0x3ec2ce872d19a2 0x17c0ec80cd01d6 0x137c2c041d981ca)) (q (w 0x11e422c887e8b03 0x16d40ef89ce8e5b 0x77e4c1863905c6 0x1bac0ef8b85113d) (w 0x135c22d889a83bf 0x260c5818acd0462 0x143808b090b3a 0x314712805f0236))) (q (q (w 0x1bac364847d0666 0xaac3c580e50886 0xcb446687fb03be 0x4a423e805d010a) (w 0x86444686eb0886 0x31402f80e50e5a 0x160441541df83b2 0x7640ef805f1126)) (q (w 0x3342ce889f1d7a 0x17e07281d903be 0x38a2072c4a91b81 0x36416b41d98612) (w 0x1d043ed41df81a2 0x35a4412458185fe 0x347c3ed459d904e 0x120c022836a8b6b))))) (q (q (q (q (w 0x37fc4874045866a 0x20f44d18d768e5b 0x1c0426b86968e83 0xbcc37586c90886) (w 0x35a454c8de28d2f 0x1554150478b8df6 0xec45ac482b8a96 0x11423080cd001e)) (q (w 0x17c37586c90886 0x226e08d80c50a66 0x243245bcebd1249 0x20ba463c90f19ba) (w 0x3c27385890eba 0x11423080db138e 0x9cc37586c90886 0x14cc294851f00be))) (q (q (w 0x11e425784cf018a 0x3e44d845906be 0x1161998975116d 0x1b24221800f08b9) (w 0x4a403f85b4801f 0x37f410c8aab10ae 0x16d606680e1095f 0x17c364844308c2)) (q (w 0x314007853d0a3e 0x234c0458dce9137 0x14a436484431136 0x58a007c00f018a) (w 0x33451d81210c12 0x9cc364844308c2 0x3c062853d00be 0x3af4417400f899e)))) (q (q (q (w 0x1b244e384609137 0x3c22e492f84e6 0x2b82007c6c90886 0x28fc10149578ebe) (w 0x2526563894892ef 0x5424c9c237109a 0x2d8442349a3958e 0x5ec0db81c31346)) (q (w 0x1e1c4c98237051a 0x264e06286eb09d2 0x1740948d0d1a2d 0xfe420e843306da) (w 0x268e11b875f0b16 0x1144d18ebd1269 0xccc6b488b6808b 0x8b439d49a3865a))) (q (q (w 0x170c34c804b0372 0x1e2c45b863b18de 0x199c39b89a30906 0x268e75e8ab2916f) (w 0x268c45b851f0089 0x11644c98607029a 0x17c13986eb0886 0x1e8c3c684cf0a52)) (q (w 0x31429c8533076a 0x8dc005800f05e2 0x3a448b40458a3e 0x13a43a084af01ea) (w 0x3af439644af8016 0x14a428f8045095e 0x2182022c0c50a7a 0x120c591832d1ad2)))))) (q (q (q (q (q (w 0x1a8413081d0895f 0x219c671819510c2 0x217c257847b12ae 0x1c0429e8443060e) (w 0x65637586c9018a 0x20cc0ca800b10ad 0xed43e1853d09d2 0xbc406285390a66)) (q (w 0x65475e8868832b 0x3c02280c50a7a 0xaac066842e808b 0x6560628b031bb6) (w 0x347c2c587590fc9 0x142468f87e488f7 0x1fb223dcdfd08f6 0x11ee6fe847b1a3e))) (q (q (w 0x2814257c1cf0519 0x11ec4278845109a 0x36ea23dc07f0602 0x103c60888050f16) (w 0xfe423d86670d26 0x264402e848306da 0x3846e680031b06 0x110c6ed80cd01a6)) (q (w 0x17c06287370dd6 0xc2411b811b05e2 0xc0c1cb83070606 0x1140ca82f10a3e) (w 0x3142998539001e 0x6542da8dda832b 0x31429e851f00be 0x166c3494195808a)))) (q (q (q (w 0x255c51c885710ce 0x38c3508acd0432 0x9dc41980cd01a6 0x1c0458182b31bb6) (w 0x31437586c90886 0x1d64433427780be 0x1fdc1fc840f0b16 0x341402e808506da)) (q (w 0x34c0708dcd1322 0x21a4178805f1bb6 0x376c066821910ae 0x147c022819504ee) (w 0xbc406285330a7a 0x26e46884045801e 0x11645b5884310fe 0x11402f844308f2))) (q (q (w 0x4320cac0c50a52 0x4c4096807f0312 0x11e422c835f0956 0x217428f805f04e6) (w 0x53406285290a7a 0x21cc00f83128313 0x31c48388710c76 0xa340bd81b70386)) (q (w 0x1e643d980c5118e 0x217443f8d0d05e2 0x9cc22c814d08f2 0xed4303818900be) (w 0xbc429c85330a3e 0xe7c06285290a7a 0x11e422c8045032a 0x98c34b400f801e))))) (q (q (q (q (w 0x11618382f11322 0x206a0c4c29900bd 0x252440841958532 0x190c3384263846e) (w 0x147c14c826284ef 0x17c007844316d6 0x98c14c881284c7 0x17c062800f0a7a)) (q (w 0x62444d882284c7 0x98c00780c50a52 0x38c3b48cf4801f 0x626230845d01a6) (w 0x20f4074813d0195 0x80c358800b0fb6 0x26e44e882911b6a 0x20444ab882c84c7))) (q (q (w 0x98400f82631046 0x44408a86a105ae 0xb7c59785bb040a 0x1eac15183410f3a) (w 0x1f0c1cb80450f7e 0x135c67a84dd0f46 0x1c04566847908b2 0xf6c0c4823116d6)) (q (w 0x165423e804d1306 0x11622186c90dd6 0x30d406980e31bbd 0x114581845f1b8e) (w 0x11f44c1804d0462 0x1c0458485951656 0x31437586c90886 0x2492022c00f00be)))) (q (q (q (w 0x6260e1884719b6 0x9b40c4833304c5 0x27443cd82050406 0x15b423c82dd051a) (w 0x37fc31d8be08313 0xe94193836f0682 0x2d4c34c83ad0762 0x1fc0c4873f0e7a)) (q (w 0x1f4c1c5812900ba 0x1da416b8b170f7a 0x86406187670ec6 0x384071832d009a) (w 0x118423e80cd01a6 0x1b2422184591656 0x3c02f80c50dd6 0x15b408d8005008a))) (q (q (w 0x6262f882c28187 0x1182102cebb1bfd 0x110c23c84591496 0x20ba061c0c30d92) (w 0x86606d8a3b19b6 0x9cc364844308c2 0x98e061804500be 0x1e5a10cc2730431)) (q (w 0x38c026877b05ae 0x118423e80db01a6 0x1b2422185951656 0x3c02f80c50dd6) (w 0xa8c131892e8547 0x30e02f84430186 0xd7c1998ebd1a11 0x1d741024263865a)))))))) (q (q (q (q (q (q (q (w 0x11f413182059bfe 0x11400786eb0886 0x1b6472f42638186 0xa8e66b85f70c46) (w 0x17c161c2991135 0x78a131c263008a 0x1fc2189ce15036a 0x4c403987d91ad2)) (q (w 0x46c3bd80c115e6 0x365c2688991022a 0xc2418383330956 0xbc423c845906be) (w 0x13419682630186 0x2cac22186eb08fa 0x1d6c6b94341801e 0xe2e46f88dd107a))) (q (q (w 0xec42780e90fc9 0x7ac6d4887f19ba 0xe7e045825b0bf6 0x3d407489b90fd9) (w 0xe2c1cf884d10fe 0x231a1c5c47908b2 0xe2e221838b1462 0x4c413780730fb5)) (q (w 0x235c16781d11afe 0xe7e25588df107a 0x3a41d2c9b90fe1 0x11ee423887f01ea) (w 0x133c22c839f0a76 0x14ec483439f865a 0x33241cf8a3111a6 0x11f419683410716)))) (q (q (q (w 0x314375844308f2 0x98c022800f00be 0x134469f859c8683 0x389419683331b2e) (w 0xc1c375844308fa 0xe2e1da82f10612 0x33245b389db1219 0x234c29d890713a2)) (q (w 0x3374416439f921e 0xd040228299105e 0x2d9c3b0450980be 0x8f44e882eb05c6) (w 0x38fc1e983db0ce6 0x134428486671992 0xbc40228737073e 0x11f4026832d076a))) (q (q (w 0x1bac1c58b2b0886 0x3c06182630682 0x5c425e40c3818a 0xeac0ec8b530d3a) (w 0x34c22e83031c4a 0x1bac23e804d0006 0x5c622186c908be 0x11f402687d5040a)) (q (w 0x11400780c51656 0x117c3758a47000a 0x17c06184430d92 0x104a102c0c30976) (w 0xf4c1d78ddd1992 0x208c2bb8575030e 0x1f043e881710432 0x11f402680030faa))))) (q (q (q (q (w 0x1b245958ddb08ba 0x14022800f018a 0x1bac02f80c3148e 0xda2001c2050886) (w 0x3204174400f8762 0x31bc0e8891e808b 0x17e30186010dd6 0x992061c00304ce)) (q (w 0x245406085a3061e 0xaac14a8c8b0f9a 0x17fc274871f1092 0x22ec30181f30c0a) (w 0x2c6448f40c59132 0x15f43c881b90b7e 0x2264301860103e2 0x24546b4891e82e3))) (q (q (w 0x120c604832d067a 0x1e2400081130342 0x60f6857d02e2 0x376c0628ebd1259) (w 0x20a4000800701a2 0x14a448489b90016 0x1b2422186a10e72 0x180c30086050dd6)) (q (w 0xc44c80c311b2 0x70c2df891e8003 0x1e3018601036e 0x24c437b86eb0526) (w 0x226413380010187 0x98402f40018006 0x180c22186050d42 0x17e37580030d92)))) (q (q (q (w 0x31629489e31261 0x242400582991051 0x1a841308007018a 0x1bac00086030c0a) (w 0x17c46c84430d92 0x1ce406140018006 0x1a8413086010002 0x1b2422186050dd6)) (q (w 0xdaa000c0030c06 0x2a642e5400394ae 0x16bc1e68040800f 0x24fc08e847c80bf) (w 0xe02061c6ef0886 0x1db2062c4230636 0x5c6118811d8422 0x2d520f6ccbb14bd))) (q (q (w 0x6ec51a41f18a3e 0x99c0f641f38d82 0x81671d81e883db 0x2ff210cc1a714d1) (w 0x26c404e42638112 0x172a132c2c7052a 0x28d45e2431b8ca2 0x1d6466b43418406)) (q (w 0x188c2fb85ac8717 0x2cd45348202873f 0x7ac11982c11106 0x22c2fc823383ce) (w 0x297453b43ab8356 0x1fc03987e48763 0x1cac1df858e87b7 0x6ac11944139182)))))) (q (q (q (q (q (w 0x9de5fd82768467 0x16c42d6803d1bd1 0x1abc35982890977 0x14261128202897b) (w 0xa0c13481a30405 0x1b3c71c4269850e 0x14ee30b8e4c850f 0x2e4a2bec6cf08b9)) (q (w 0xb3c41b458b8d32 0x168e1cd86328b3b 0x12ee6b78b350975 0xc6e1018a4f0635) (w 0x141627a85050541 0x25341f78c810409 0x70c0e8818904da 0x16d6199843e8313))) (q (q (w 0x16ee0bf823b0e99 0x16c219ac3351bf1 0x15f2302c6a30d5e 0x38344cd457d860e) (w 0x2abc2a986608c0f 0x93c51a87468d27 0x1cb621286888d2f 0x1d1434b826d0d25)) (q (w 0x141c6d24693946a 0x1d0627488108d2f 0x393c5a081bb1a69 0x1d9e35586a513c6) (w 0x37e23b6c19b0501 0x80a3bdc33d0672 0x181c0f44789814a 0xb3c12289c08c0f)))) (q (q (q (w 0x397c395478d93ee 0x1e4636c862f0632 0x2a9a3cbc6ef1275 0x21423cdc113067a) (w 0x1bbc66447c181c2 0x201616789648fa3 0x1c2c3a283f31771 0xbac15e8bba9107)) (q (w 0xbc40ec489b85ce 0x22de3788c6e83b3 0xa3a45dc2390cc1 0x2043b8426184c2) (w 0x190c320858a918f 0x162e58b873f0e7a 0x181a39ec3ff0ae9 0x16c248bc6fb0386))) (q (q (w 0xc9a0d9c3210366 0x106434443278786 0x1c34640831917d2 0x2c2a2d6c5ad0b56) (w 0x266c0f4492f84da 0x21e435a85ac9277 0x16b631186d9163e 0x24fe5b3865b1c65)) (q (w 0x172a4a4cb6f126d 0xc9c2d5494d8cb6 0x165c1cf8623035a 0xb343e243278db2) (w 0x264611c828c873f 0x264e19081ad0f61 0x21fa4d1c9330fd9 0x8643e249b181d2))))) (q (q (q (q (w 0x2a1c23d47c58b2e 0x22c48987a5112e 0x209c46b8b8f120e 0x44ba847908b2) (w 0x11ee75d875d0eb6 0xd7c6d987c51711 0x174c75d875b08f6 0x8d4330447b8002)) (q (w 0x21344d889a28f8b 0xeac44e89b91462 0x23744168919121a 0x175c75d875b0eba) (w 0x11e422c80010bb6 0x21d5c47b0886 0xeae23d83ab0bbe 0x17320e4c2350391))) (q (q (w 0x17d42d64007800e 0x11ee34c8ab0846b 0x6c00a80190fb5 0x26c658c89128b5b) (w 0x24124e3c2991141 0x6ec18949cf9d7a 0x279e4e88b668627 0x225c4c989cd1ad1)) (q (w 0x2e1c44e85db0db2 0xeac0008299111a 0x2e3a4e6cebb0eb6 0x3aec3ad80011632) (w 0x176c48949f7939a 0x322c58c8a019232 0x1d6c00089cd13ee 0x27364e682c91d76)))) (q (q (q (w 0xc9c340865116cd 0x227444b895d04b6 0xa642e987171736 0x179c2f285df064f) (w 0xd7c1d584590002 0x19741024651939a 0x1e2c71b81c30392 0x2e242e98597116a)) (q (w 0x19443ad80011b66 0x1cdc4e6835f08f2 0x81643c8c808393 0x26c425dc1ab0975) (w 0xb2436e835f08b2 0x42ef85d30bca 0xeaa0e4c9cd0392 0x30942f285df064e))) (q (q (w 0xd7c2f387170392 0xc9e22c8001139a 0x12ec48e83951231 0x174c19386dd0592) (w 0x72400085e70bca 0x72622c89cd06be 0x1bcc1018a4f1299 0xe5618c8a1c864f)) (q (w 0x80a1d5c1a713d1 0x193c6b644bb8c56 0x19463308a728c57 0x197631785110e55) (w 0x14142c48ae31055 0x220c328478b999a 0x20ae31e8e7a8ca3 0x328243ccb390019))))))) (q (q (q (q (q (q (w 0x1274636494d81f2 0x26c637c8c2892bb 0x396a3dcc3b50f71 0x1b9c4c149cd8936) (w 0x28163628a2e93ef 0x18aa0d9c6e10365 0x1b6432e462b8bde 0xbd617a8bae8cbb)) (q (w 0x1202505c6d11b8d 0x1bc465444818892 0x28be1788c38943b 0x2a5251cc6fd1cc1) (w 0x1bb47464a3f8da2 0x292e3668aee948f 0x1f5215fc2bf0681 0x14c46b1434181b6))) (q (q (w 0x295e3678d7a8fab 0x2c6a1b8c6e306e1 0xbc45bc4a5d8de2 0x12f635184bc94d3) (w 0x1dea29dc5ff0a75 0x1bb46a042f385e6 0x20ae300882a8ef7 0xb9a53bc6c50e41)) (q (w 0x17c40c44a878ea6 0x2a563698c148313 0x2b4a100c6f10401 0x30245c94a998d8e) (w 0x28762ec8a1c9537 0x2a624a5c7551295 0xc1c5644a998bc2 0x121438784ba954f)))) (q (q (q (w 0x195c34344bb8e5e 0x13d420946578832 0x1ae414b46878e1a 0x25da559c6ad1557) (w 0xcac1c04ac5968e 0x9843b6432b8266 0x20f4070888c84c3 0x13d42a585888edb)) (q (w 0x1abc35e82909593 0x24742eb8926959b 0x22542eb889695a7 0x26564ca890695c3) (w 0x286419682b70b99 0x22c4f442b78df6 0x22c1d58a2893d3 0x16e62dc847c8757))) (q (q (w 0x286641285d7104d 0x1b741608bcf0405 0x17942eb88d68583 0x23542ef891295df) (w 0x5417f48d595de 0x2802577c0190036 0x9b41934a01971e 0x2bc60e18b0b0d7a)) (q (w 0x2c5644e85db112d 0x1c9c3948cbb0581 0x99c0d585af0c0a 0x2372160cc8b05a6) (w 0x235a169c82d0116 0x1caa393c8dd0bb6 0x2f7c41847298e1a 0x204258dc51f0a52))))) (q (q (q (q (w 0xb9c3f982cf031a 0x24fc4b24b1d9136 0x29d401d8160963f 0x92c4e04b23864a) (w 0x22fc23b49c185d2 0x2ea45fc6db0e16 0x29c0bf4b339776 0x165c2f58a069673)) (q (w 0x5fc1f380bc8bd7 0x4242384b53814e 0x1c342278a811ab6 0x1bec6fd4b558db6) (w 0x6b453a4b598386 0x18e45ce4a758b2e 0x14a415b869b0e72 0xbec45a42b78df6))) (q (q (w 0x11245df4b6185fe 0x24fc5434b798a66 0x174435e8b0a927f 0x11fc4c2832d0c72) (w 0x3c444549858df6 0x29ee0788a7a950f 0x33345648ae31b49 0xdaa564c75d1026)) (q (w 0x179c3374ae3865a 0x2dee2518d9a9617 0x38dc1968639130d 0xbe24c3c6ef1ad2) (w 0xc9419180190036 0x1bbc0e182b6971f 0xdb41828334856f 0x1ecc18a430586de)))) (q (q (q (w 0x2e4e2f982b6866b 0xa825cec18510a5 0x2e25d7c4f90a16 0x254a5dfc0390066) (w 0x21c208bc769022e 0x2e25e2c0ed01fa 0xbe46b54bcf8142 0x6400a801b05fa)) (q (w 0x163c464883b0852 0x1d6425285011342 0x26863cf8c528eb3 0x35d25f0c6f71105) (w 0x188c18e85f51b72 0x13e44604be98db6 0x13e4227846c97fb 0x3b43f64c098db6))) (q (q (w 0x1bdc4e886509823 0x22fe45f8a28982b 0x20c260cc08b13e9 0x1a7c5874c278532) (w 0x132c0bf4b0f8882 0x132e0528b5302ee 0x267a0d1c1a30509 0x1c345c7499f8592)) (q (w 0x335a151ccd70546 0x1adc2364b538e1a 0x1a3e3478b0e9853 0x274425dcb670975) (w 0x224a619c6db161f 0x142c6fb4c398532 0x36c41014c4989f2 0x1ad438782191902)))))) (q (q (q (q (q (w 0x1a12629c5f70c46 0x287440e4c698852 0x314c1514c6b904e 0x31b62538d8a98a7) (w 0x11b2637cb6f1221 0x3b443b801905f2 0x163c34386b701fa 0x1b6c252841308de)) (q (w 0x129446444138a02 0x1b632f806c88df 0x397232fc501117d 0x36cc39346878532) (w 0x22845a689b48e4f 0x161620b8584917f 0x104a4dac6610e91 0x3532209c50108de))) (q (q (w 0x1ae416481a30c66 0x18ce36d85011182 0x209a460c25905d5 0x62c41347598eb2) (w 0x114467b4c93908e 0x129c71684710256 0x331a650c9990257 0x331a10fc0bb043e)) (q (w 0xaf45b38bbb0152 0x6343f942cd859a 0xb242ce4ca99022 0x332604383888b3b) (w 0x20647168dc110a9 0x333642b8813094e 0x279455882a505bd 0x334651b87fa85bf)))) (q (q (q (w 0x1e5e558869b0f2d 0x30a636d8c290e5d 0x11d266bc1b70ef5 0x129c5f84cdb81fe) (w 0x35f435b8a8d08ea 0x1b6c07c819702ce 0x45a0cbc2cf0a1e 0x13c208ac953022a)) (q (w 0x9b46a341179b86 0x225c37d839f0522 0x65c422439f8ff6 0x1d4c0cb885092a7) (w 0x18f419c8960951b 0x3416611893097e3 0x1dec4f2822d05bd 0x14a45a88a5c85bf))) (q (q (w 0x1ce411886489a13 0x24c2324c69b1286 0x3e40b049438ea6 0x4ae07c812a9a23) (w 0xccc34f839308fd 0xc747154d17965a 0x34fe0408e569a6b 0xb8a6a0ccd70519)) (q (w 0x3f46084d4396ce 0x2142658d429823 0x219c40584cb84b2 0x15b44268181031a) (w 0x2e4c3e888609a8b 0x132c4034b9390ae 0xa340db81c30ef6 0x11e40c0818d1726))))) (q (q (q (q (w 0x1f9a5c9c7370ada 0x26a46c14d4d81da 0x291c3e349a9901e 0x345c34d84490f1e) (w 0x20ca6b1cc23165a 0x35da095c8570256 0x360c3ff4d6d894e 0x36626becdcb1af7)) (q (w 0x29c3324d7f8eb6 0x1a0c0428a8b048e 0x7a40df8b66848f 0x143c3c64a8b85c6) (w 0x1b6c38b884d184a 0x37f453d89a28f1b 0x219c28780f9059e 0x29ee5b78d449347))) (q (q (w 0x2dbc4d48797073d 0xe7e2b681c9028e 0x2e9a4d4c189124d 0x248c1998d630806) (w 0x1e3428780f9130e 0x1e5c4c388468f1b 0x201a6a2cb6f10a2 0x362e0c38d6914aa)) (q (w 0x129c04585f90711 0x35b441e4d97863a 0x3e416781629b33 0x4ae36d812b1b32) (w 0x15d441e83f91b2d 0x150a0b1c4cf0a1e 0x365c2138c090836 0x20f43fa831d094e)))) (q (q (q (w 0x3b426587fc9b33 0x33346be89b901fa 0x33365b7811b08f2 0x365c42b84cb0ffd) (w 0x3334267857507f2 0x11e40c0818d16de 0x34d46bd4ccd8ada 0x4ac0c38d9901f2)) (q (w 0x2272095cccd02c6 0x33360a3816399ba 0x11f25cbc147172d 0x23c324802b06ce) (w 0x345c185819f01ba 0x1f8c08a80bf184a 0x21412c88c10f2a 0x202c1cb87a30f8e))) (q (q (w 0x337448c889d1252 0x142b68717028e 0x10341fd83f90236 0x2132015c6eb09aa) (w 0x132a06eccdd032e 0x202c4338ebb0ea6 0x10342b6847919ba 0x15dc6d080dd0056)) (q (w 0x162a015ccf10af2 0x7840b6819b13ba 0x1e5c42381c3130a 0x3aec0428259151a) (w 0x65c424884d0fea 0x61c0c0811b000a 0xac0c08cdd12a6 0x376375856d172e))))))))) (q (q (q (q (q (q (q (q (w 0x70c37d826103c1 0x21412c879710c2 0x201a08ac7f710d6 0x6dc0e184cb14ba) (w 0x2dbc2b68479051a 0x5b408a839e82db 0x2e5c23c8a7b16de 0x53466e80dd0ada)) (q (w 0xac0aa8153031a 0x11e40a68a7b1a56 0x211a06eccdd0056 0x21443cb826192ea) (w 0x3745b7819714f6 0xae015847919ba 0xfe41f487d70545 0x1d6c12d8d7f0d02))) (q (q (w 0xac06ec6230bee 0x261c6b189228547 0x143758da11292 0xa8c0158cf10236) (w 0x91e12e82468547 0x16746b78d830ff5 0xc2e0c081871332 0x17b404282591515)) (q (w 0x167404e883686cf 0xd9c3fd818d1332 0x165c2f68a750432 0x2dbc4508797112e) (w 0x7241858ccd10a6 0x1e3453d409d8ada 0x46c00286db08f2 0x1bac01582a30302)))) (q (q (q (w 0xb3c6c5430b99ba 0x3e45d3832d0666 0xc2c2058d450a1e 0xa8c37586db0302) (w 0x268c53d430b8056 0x5b408a436799ba 0x6340aa815316de 0x10ba08ac40b0aea)) (q (w 0x4546a280f9059e 0xa8c23c86cb06ce 0x9f208ac30b0056 0x45404e81ab01fe) (w 0x2c3a015c02b0546 0x1fb204ec6db0eb6 0x38b409780ed1b82 0x46c46e82d3094e))) (q (q (w 0x1f444ba88d6822b 0x4546b68b6f11c2 0x15dc267802b013a 0x23845c9883c813b) (w 0x33745b7819714f6 0x2746b6812b08f2 0x287448f402b8056 0x1804453409d8c02)) (q (w 0x8bc65941158bfe 0x27450e8aff0f46 0xda40118314813b 0x2bfc493412b86da) (w 0x247414681b70386 0xac294851f17be 0x4ac3da8e2682a7 0x5b61b483b502ab))))) (q (q (q (q (w 0x15ea0cbcd0f0055 0x91c407416d82da 0xccc0b683f9081a 0x17dc31181891352) (w 0xd7c08d80050392 0x36bc29489310b36 0xccc4c6424788f2 0x102c49b427d865a)) (q (w 0x140e4824702da 0x9f4498859b0236 0xac0a981970a52 0xb8c18081d482db) (w 0xa345b38369159a 0x15cc36d815304fa 0x11e46d7851f046e 0x5b40158529032e))) (q (q (w 0x5b635d839482a7 0x54c0cb8d6d11c1 0x20ca015c02b0a52 0x54e409818b1a76) (w 0xc4a0cbc75b133d 0x96c2fd84bb13da 0x37636d80dd0eb6 0x209c66e87d11059)) (q (w 0x2c6c5b7883112ea 0xc741c141d58056 0x17e411942478bf2 0x9f614c81d48467) (w 0x133c6b180dd1119 0x15e42bb8da107f2 0x227206ec8890dd6 0x9f445080dd0fa2)))) (q (q (q (w 0x9f444b40dd96de 0x1fb206ec0dd12ea 0x75213ec0770106 0x374294851f0d0e) (w 0xa8e19685c281bb 0x1cca169c19701b9 0x1b1c2c98b4d1012 0x3084645819b1232)) (q (w 0x15dc26782d30592 0x168a169c0dd0db6 0x2d3414687330382 0x306c5ec8c8b01e6) (w 0x352c33386db0592 0xb4c2bb84cf01ba 0x26e407987e685a7 0x147c5ef8d4b1836))) (q (q (w 0xb4e06e82d30a52 0x352c60d80f30749 0x37458c80dd05a6 0xb4e66e884c81bb) (w 0x276c185ca551015 0x62c169c2d3059e 0xc4e0ea80dd031e 0xd9e16787d110a1)) (q (w 0x1f441cfca55101d 0x62c5b7831306ce 0xc4e0ea80dd031e 0x1c2c37b85bb02a5) (w 0xd9e167839e82a7 0xb4c333815310a2 0x29520a9c51f0a52 0x324c40382d3859e)))))) (q (q (q (q (q (w 0xac4ba81530626 0x3740c781850316 0xa6458a402b83aa 0x209c2ed882c81bb) (w 0x640b68c6c82a7 0x30241c283e506ba 0x1b6c253808b1b2e 0x1c9c0a9816d863a)) (q (w 0x16aa0eac5d31402 0x2e3c00a801905fe 0x20ec43b83e90036 0x96c3ad8d7f0d02) (w 0xbf2189c6230db6 0x177c470439f802a 0x177c44643a5924e 0x177c40e442f912e))) (q (q (w 0xb0406e44cb904e 0x280439381d5063a 0x337401585d308f2 0x22c497893a8057) (w 0xae4ba802a81bb 0x3382160c4a71a21 0x135631d83330dd6 0x163c43b8b370871)) (q (w 0x11be280846f094a 0x2bb46b0878b10a5 0x1541bf458b9142 0x16d463745a38712) (w 0xac486890511a6 0x37c40ce8a9a8c93 0x279458b833d045a 0x14f421f8acb1096)))) (q (q (q (w 0x164c36386eb0c76 0x33746b686488d03 0x30ca343c02b1046 0x1a1c3ad878b8a02) (w 0x104e3ae84128f1b 0x1a023ebc78d0d0e 0x20a400286eb17e2 0x128c564882d104a)) (q (w 0x1a063ae865f1062 0x18cc16483171851 0x128c34088170c67 0x197c418863b18d6) (w 0x1f5c412882d0eba 0x1a1c280878d1402 0x1a040cb8c388d03 0x1a1e3ad878b0056))) (q (q (w 0x16d644685b51139 0x1e2e3ae8501117d 0x1e2c2da8b4d10f5 0x1d7432f85010532) (w 0x16d601589cf0c92 0xb2413389b3051d 0x2b2c0db82991126 0x243460a89110c76)) (q (w 0x2804340802b120a 0x390a324c6eb0d0e 0x241448686491172 0x1a1c500802b0dd6) (w 0x1d7428086328c93 0xa642c546338946 0x1d74251865f0c66 0x1a1c34085b50c92))))) (q (q (q (q (w 0x106421280148b17 0x18ce0348c648b6b 0x44e089833d08fd 0x3a0a19ec44b19a5) (w 0xe2a324c333189a 0x31ba1c5c50118a6 0xae45c2465f8056 0xae60158e430cbe)) (q (w 0x243232fc5f902d9 0xccc3758cdd19c6 0x208c32f802b11a6 0xae42c5802b08f2) (w 0xe2e3ad838a8573 0x208a15ccebd0571 0x177c1c588d302da 0x162c15c85d303aa))) (q (q (w 0x1df20b6c4790056 0x1c5c14c88930356 0x162c0b68ebd0056 0x1d7432f846e82db) (w 0x241c23c87590826 0x7560b688270056 0x21ec387899b05c9 0x1d7414c88970592)) (q (w 0x5b401589070a02 0x4ca015c97503aa 0x1274245416d9332 0x1bf456186b70a9e) (w 0xd2c2f985cc83ab 0x24a420581148573 0xe2e4ba891e822b 0x1712209ce770519)))) (q (q (q (w 0x180451c81b70dd2 0x153c3dd832d0c06 0x1bf45be8ac288df 0x171614c88988b17) (w 0x2f8414686791175 0x180e498894319de 0x197e4988b050b89 0x19e622684970915)) (q (w 0x180a32fc65f1051 0x180e37e85b716d2 0x1f32237c49f08dd 0x2e041378e7515e6) (w 0x1a0637e8979051a 0x23ac26e86cf1bdd 0x11bc48486810936 0xe2c32f8603125a))) (q (q (w 0x123a1c5c8fb1262 0xfc40bf446f95ba 0x218c301c9751cee 0x127c25089090a62) (w 0xa3428f848f092a 0x341437e82910d7e 0x33a232fc6e70e6e 0x193c5b9468188aa)) (q (w 0x1a1e354848a8c9f 0x23ea0e6c1cd05c9 0x110424a46a99792 0x1aa42e288288eb3) (w 0xe2e47d838b0cbe 0x15562aa838d0b0d 0x11c421c80c717a5 0x113c2c3817b02fe))))))) (q (q (q (q (q (q (w 0xc742aa8b8f0a96 0x187a2a5c3250646 0x1a7c23e4555876e 0x2c1a2e2ccb107aa) (w 0x123a32fc6ad0d66 0x13d42c446a98d46 0x1df614c881e89eb 0x22423c5c2991041)) (q (w 0x399a3c6c88f0392 0x152472747bb8d46 0xac0e487dc8a93 0x1fde1a2848a8faf) (w 0x307a2c2c54d0b09 0xb3c1664809860e 0x20ee3738902859b 0x1fde2a6849d0fed))) (q (q (w 0x21de24e854d1995 0x1be424586bb0ba1 0x181435d848a90f7 0xd62453c6d90b62) (w 0x257a45cc3e50032 0x151c27a48bf8d46 0x1a1e351868689eb 0x24be36486cb111d)) (q (w 0x1a2e391868b0e49 0x123424884c70ad5 0x17762ee8d06898f 0x11a632c835108d1) (w 0x1c8e3fd80871119 0xde638782bd06f1 0x1c3e62b805b1c79 0x250e5c784ff08d9)))) (q (q (q (w 0x252635586bf1b09 0x122a4a9c18d18e5 0x1c724afc6b30d7e 0x2f02277c68b09de) (w 0x14a43cb4985880e 0x261e1368c808f2f 0x263638287030a75 0x2cb24cfcca71359)) (q (w 0x2d82299c4490a66 0x70c0f38cd500fe 0xac47241e79b46 0x297c13449a38392) (w 0x157c2ac82a084d3 0x2244015878c9353 0x26ce24f858c8f1b 0x4aa007c3b5001d))) (q (q (w 0x1502336c6110cda 0x33ec248454192d2 0x126c22686fd03fe 0x1d96364876492d3) (w 0x37b21ecc3d91359 0x5fc37a83f107ee 0x2b606980ac87ef 0x34f24e7c44708bd)) (q (w 0x177c1b649db888a 0x27b60c68c8293bb 0x19e251cc2b30039 0xf941ac4a7b86b2) (w 0x2a36530845e9517 0x26ce3ab854f1365 0x250618186171281 0x2a6e3a685c70929))))) (q (q (q (q (w 0x16f2564c2991115 0x325a583c5bf1956 0x140c0b04b0f89a6 0x2cde28181089637) (w 0x2d362a384f30b11 0x29ee1d1854714f5 0x2a325b9c60f1409 0x12940ca4a8d8d92)) (q (w 0x12525c2c7570b1e 0x185c38e4b938ac6 0x99c36e8cae972f 0x1fc431c8e309783) (w 0xbec17f89e50e7e 0xbf417d84948e7f 0x82c67f89ac93cb 0x19bc1168699054a))) (q (q (w 0x18ec3bd89731562 0x5da105c5e70dce 0x644058805702a2 0x19042e883970f06) (w 0x1fc475786730c72 0x1f942a182cf0416 0x137426d84d109be 0x179c2058cf10aea)) (q (w 0x15ac3ee87db02d2 0x127c24d84a11bee 0xbec17787cd05fe 0x1cdc1cd83a70742) (w 0x12420a8c51f0236 0xbf417d81918dfa 0x82c24481508417 0x8b637e849482a3)))) (q (q (q (w 0x54617e82fb02a2 0xa9606880d90edd 0x17342e482390cc5 0x5460a881948913) (w 0x7b414781cd1499 0x1c0453c41cd84ce 0x222a3b7c4dd0c83 0x2c1a0a8cbc902a2)) (q (w 0x1e0e3e3877b8f7e 0x11b25e9c0a5158d 0x28346184c098dc6 0x305633385d30bc2) (w 0x178460a86e11861 0x125428f873e982b 0xbf417d81510dfa 0x102c4ec87e482a3))) (q (q (w 0x19843ed87dd19de 0x12440e184a10936 0xbec333828d13a2 0x37dc28f86f505fa) (w 0xe840a887e70a9e 0xbec24a83a70736 0x5443f386f505fa 0x307e0f68c8a8e7f)) (q (w 0x1bd4614c2991116 0x1cfc40d81510fce 0x1b8c0d181f29867 0x222c13381ed13c6) (w 0x1bd417e82ff0532 0x117c34d8a788347 0x1f9426e8a99019a 0xbfc14c888b1782)))))) (q (q (q (q (q (w 0x30cc3ec86d305fa 0x1cfc40d81a30fba 0x7320d1c1510fce 0xa644458ac30d4a) (w 0x37da0e6c6f50eae 0x1cfc40d81cd0346 0x1f9c1cd83a70742 0x1f5c506415182a2)) (q (w 0x68e17f86df0bf2 0x138426985271359 0x19d42bd85790456 0x129c0ca41cd8cde) (w 0xe841d385ad03e7 0x13ac415473f8736 0x1a2c337819d0e06 0x1b546a98ea51162))) (q (q (w 0x1d9a36ac2b30c22 0x1b543f847678eae 0xe1400e83f90be6 0x369404582c10702) (w 0x1b6c3f285e10532 0x68c3ec873f08da 0xbec17c82ef0cce 0x16b40a88c5905fa)) (q (w 0x68e1cd83a1074e 0x11ac14c8dcb1b49 0xe6c1d083a70b5a 0x22421d42c18346) (w 0x652235c37f070a 0x31643eb851901f2 0xe6c1d083a702a2 0x1b543ec4bc18346)))) (q (q (q (w 0xe141fc85d30bf2 0x74084808b0702 0x2f046b585030fca 0xbec17c82ef08e6) (w 0x68c13985ad05fa 0xe9c1cd83a10582 0x2f062fc8a0c8dab 0x2cda36ac73f0da9)) (q (w 0xe1423584730116 0x1fc42f982c103e6 0xbe433381a30daa 0xe9c2d682fd05f6) (w 0x68e139839b0742 0xbec00085db0b01 0x5440d18c590fba 0x68e1d0839b074e))) (q (q (w 0x133c2728c8908e9 0xaac52641f38dc6 0x18445d6868b0336 0x2834235c7d90583) (w 0xbf40f986e30cce 0x43ee84a31bee 0xbe40d1888b182a 0x31643eb87e505fe)) (q (w 0xe841d385ad02a2 0x17e423545818736 0x128c6fb81f30b02 0x1b8c3f285ad05fa) (w 0x1f5c60a80010fba 0x54462c82ff05f2 0x222c1d3839b0742 0x2f04618446b8346))))) (q (q (q (q (w 0x11ac23684cf0582 0x1f9400087dd0dc6 0xbfc33387d7182a 0x54462c82fd05f2) (w 0xe6c1d083a70b5a 0x339a0d1c1a31116 0x31640d186eb0bce 0xe9c1cd83a102a2)) (q (w 0xad413b89ac8583 0x11ae27584d9055e 0x22c426784751912 0x31043ec8a790c22) (w 0x1c041f182c10fe2 0xbf417c82ef0f9a 0x1f942f380010fba 0x54462c86eb0fae))) (q (q (w 0x68c1d3839b0742 0xb0458287e68583 0x2b22160c1951116 0x1f7440d82c10dc6) (w 0x54462c85e70002 0x68c1d3839b0742 0x12944a681608583 0x134c26c8df70a86)) (q (w 0x28e444543e3899e 0x12942368ad50a06 0x102c290857489b3 0x1b7c26c8df70b03) (w 0xf8c53c87211862 0x1b1417e82f90e06 0x1f942f380010fba 0xe840a88c590fae)))) (q (q (q (w 0xb040d183a70736 0xccc2f687f087c7 0x1b7c50687b50256 0x136661886171c4e) (w 0x199c53c871d0aea 0xbe417787cd05fe 0x179c00087dd0d8a 0x54462c87d70fca)) (q (w 0x102c1d3839b0742 0x38c43f845ad8346 0x19bc75286391056 0x1a8c36f87d90c22) (w 0x150c51f894d08ea 0x13840f984e51116 0xbfc20585ad099e 0xbf417d82f905de))) (q (q (w 0x179c00087dd0d8a 0x54462c87d70fca 0x68c1d3839b0742 0x22c20f9c3e30582) (w 0x3e43ec801d0566 0x1f9423681610dbe 0x129456a888b0fae 0xb0417e81f31bee)) (q (w 0x68c2f380010fba 0xe6c1d0815118b2 0x1c822a1c2f9074e 0x150c26785031472) (w 0x37dc2528ad51116 0x1b1417e82f903e6 0x1f942f380010fba 0xe840a88c590fae)))))))) (q (q (q (q (q (q (w 0xb040d183a70736 0x11d4679851883e7 0x66c14080cd03ba 0x30c436f8a0d0b66) (w 0xacc345860f0c22 0xbe417f8667003a 0x43ee86c505fa 0x31643eb87e50bce)) (q (w 0xe9c1cd83a102a2 0x7cc34e82c10346 0x1a2c30884d883bb 0xbbc3e682ff0cce) (w 0x179c00087dd05f2 0x1f5c3f2840b0aea 0xe6c1d0815118b2 0x19d226cc1a3074e))) (q (q (w 0x1364155871b1d5e 0x7cc0d185e70816 0x54462c87d70fca 0x13661d3839b0742) (w 0x13646fb84a51635 0x1f7417c81dd129a 0x31640d185e70002 0xe9c1cd83a102a2)) (q (w 0x8ac27741dd8582 0x1c6c3378675181e 0x16cc0d782be89b3 0x18444c68c31044a) (w 0x215426c868b0c1e 0x15d40a685270a56 0x12946fb85190816 0x1b8c56a80ff08ea)))) (q (q (q (w 0x1f3417f81dd1116 0x1b1417e82f905de 0x68c2f380010fba 0x7cc38087e70582) (w 0x54462c87d70fca 0x6be1d3839b0742 0x1f220eec6e319b5 0x7344d68571065e)) (q (w 0x19bc33a819d0456 0x1f6420584e10b4a 0x11d425286df1bee 0x1b1417787cd02c2) (w 0x1c1434d869907c6 0x1f5c3f281f30e32 0x6bc26781dd1116 0x179c00087dd0582))) (q (q (w 0xe840a88c590346 0xbe417e83a70736 0x1d5c4608438839b 0x742728df7170a) (w 0x77444581cd01f2 0x1c043f381af099e 0x43ee82c103e6 0xd7c3eb85e70fca)) (q (w 0xbf40a88c590346 0xe9c17c83a10736 0x1a6c24141518cce 0x382c50641af8d22) (w 0xad438f41cd86fe 0x11ca0eec79f0a76 0x11ac45841f381fa 0x18443808a051c42))))) (q (q (q (q (w 0x3ac07d87ee857f 0xcbe2748c868583 0xf8e03c806f0fdd 0x11ae039807f0fdd) (w 0xa063678a7d0501 0x1172241c4dd1271 0x19220a4c6d30292 0x136603480630de2)) (q (w 0x100c277c4e10af5 0x16b61a8864e8a87 0x1926148826d0405 0x9bc327c1c313e1) (w 0x12fc1f68b8e8d3b 0x1be42268c990922 0xfbc1f9848c8dab 0x1c6e35c80ca8e33))) (q (q (w 0x1cfe28684fb0029 0x1e7e37c8351156d 0x32123e4c6e31935 0x13fc5b147d78df2) (w 0x26bc0e087e690ab 0x6a44e8828d14be 0x253647989c70dc6 0x1a2a3e4c4510f91)) (q (w 0x35324e3c2b50c32 0xa340e781290076 0x253441888f31372 0xc561d78314929b) (w 0x25f21d7c5470c69 0xc7c0f94a398696 0x28fe27d847083e7 0xbea110c2c90441)))) (q (q (q (w 0x315253ec03b0192 0x18b43964ab78a3e 0x2b2635184908e5b 0x2b5624c844d1316) (w 0x146258dc0751115 0x5259bc3990746 0x293a5b1cc4b068a 0x86415c888b1442)) (q (w 0x165c4c981c50df2 0x174c5c38b150db2 0x2c54602888c8433 0xa8215cc6670bce) (w 0x264e25f83e7077a 0xa82191c3231b0d 0x107c1504a2189e6 0x1c1c558442b8856))) (q (q (w 0x1ef43df87a318ee 0x2ecc60b8782970b 0x2f0600881088f07 0x107620e84290541) (w 0x1b143808a1705d1 0x1e3444f86890c1e 0x4c2174c25b08f2 0x1ac4478817094a)) (q (w 0x1fec4ee800100ba 0x10cc446842f119a 0x225c17483f9085a 0x10ce0bd885285d3) (w 0xa9c4c1851f0a7a 0x2bb417582e71336 0x227c44b86ed05d2 0x2252153c4790f1a)))))) (q (q (q (q (q (w 0x103c308888d1b2e 0x19cc33887fb07f2 0x16aa174c23d04b2 0x183c36f8acd0a96) (w 0x2c0c38f8895099e 0xba417182ab1162 0x22743628701094a 0x164418e81cc85d3)) (q (w 0x170c2df832d119a 0xfe43398bfb0372 0x2bb438086ed0b0e 0x227c44b8b2f0a3e) (w 0x33820dcc6df113a 0x6e425181cd919a 0x22c45818895099e 0x1f1c3c78001111e))) (q (q (w 0x212c44c8b2f0a72 0x225c3768eb31112 0x1b1458a8aed113a 0x11e43c6889f0e02) (w 0x1b7c2c885aa8373 0x223444a8c7f063a 0x2aec30786110a76 0x295411e87fb0ce2)) (q (w 0x6e4155829d05c6 0x214c17488170f36 0x1cec597853d0a72 0x225c37688891096) (w 0x11e43c6889f0e02 0x44478aed113a 0x6e6153875f162a 0xdaa153c6fd1619)))) (q (q (q (w 0x77e22d81df066e 0x354a174c5850541 0x1b1c30a8d15040e 0x261aa8008881f) (w 0x223c41b84dd1539 0x1d40d180ed01d2 0x4c4579812d0e46 0x10fc44b41a3911a)) (q (w 0xb922a5c32d0696 0x1c822c2c7450f8a 0x2b1c1128725131a 0x261c17246158556) (w 0x147c2948aa28f37 0x11be28f846e8f8b 0xa824c3cb85160d 0x29e444a413b8276))) (q (q (w 0x285e26e8cc493bb 0x81254ec42519d5 0x15d2102c24d16ce 0x1f843cc8c750802) (w 0x32a126c61f0fbe 0xc5c150440184e2 0x11343cf8a3912ba 0x21f44c58a208c3f)) (q (w 0x187c57086df102a 0xa8230fc497089a 0xebc3efc6df1286 0x10bc5cd86f90f3e) (w 0x187e22684970c3e 0x32424784c90d81 0x11c436a84728993 0x1be436f844d0992))))) (q (q (q (q (w 0x1be42d644c98b2e 0x1b063128e6a8b5b 0x13242d682a1171e 0x22740e28a751116) (w 0x223421785e70b2e 0xdfa2d6c6df0ba6 0x1b56602834b1326 0x1f861bf89930919)) (q (w 0xa8427d8d59106d 0xfe421884250ff6 0x21f640a887d099e 0x20c4a1ce131115) (w 0x1f841a6887d0712 0x1fea3f0c31d102a 0x365c04488171c02 0x1f8428f89930712))) (q (q (w 0x205426786d5162a 0x16b62e985ad063a 0x2e6c570844d1301 0x1c6c26645ad8b5a) (w 0x11945c7855b0286 0x222a0a1c44d08ce 0x11960e28a750d3a 0x2e6c21785d30b2e)) (q (w 0xc9a233c5ad0932 0x151c3ef432794b2 0x2c545c382b90f3e 0x224c24b861f113a) (w 0x132215cc44d08ce 0xec3d844678026 0x24445832508e6 0x2636f844d08ce)))) (q (q (w 0x11b41e485ed0b55 0x113400482a1171e 0x15e2004c5970dbe 0x36040044467830a) (w 0x2e72004c6f9089a 0xfcc3318cf10ac6 0x121c2e685c9037e 0x22742cb86f90a3e)) (w 0x1c4454041bf8bda 0xc9c0d385b1171e 0xc9e2f685970dbe 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,6980034645),(1,4949482416688577839797037869613064),(2,548888),(3,628947897750361596845895303334),(4,69823915664426325121597492),(5,15101141145),(6,140204511707358),(7,468425493705203782),(10,119860593524869),(12,119860593524871),(13,119860593524883),(14,702641815212294172),(21,16980287575),(22,96768164470917),(26,8154397711225463095432),(31,16980598956),(34,140753663131834),(43,113260906021007),(47,5111761501465224958596606862622853),(54,1153061707440578735),(56,7674750854955969683591),(78,313080715180081920597080500675855549800514),(86,14647097636781151133702),(97,314468810091798113996593373205),(98,68010047270111171421732997),(110,1044962120633204889),(111,76472675441738631336927380),(114,123708548259975),(135,132506252124317),(137,463922444504342535),(138,1080922741421121609),(139,2515281262251981731506388558430236),(142,32947139568993738032529436),(143,257520848090832965900962045975),(144,6641539518845151330325),(149,802216581217963559589350285382),(157,62267206792470830632886324),(159,9224371956933029240979),(161,567042130151477591215183224979),(163,123159597981849),(164,31435797966661147733557284),(165,66498963570875804693971084),(168,80273342496881),(169,1080990364607520792),(170,1182081069604079713180101155827970467391127618),(174,123708548259985),(176,990910679573102740),(177,139100301426740),(182,7969682565357942243356),(184,274855635860932423614562992156),(196,132506655047880),(200,118761685926086),(201,1004364845820747808),(202,684627416702812213),(203,16980517045),(204,56631627399206),(208,1315079681447600132),(209,4381446179048928343709653798551604),(215,67625804152854),(217,8560320698774204096645),(220,70126184053331279255101492),(222,711654512695975969),(223,326709458347703200456582151996480606863385),(226,1044962122311327879),(228,16979255381),(229,9076843046387410583687),(230,4665449439261614159330676289757236),(232,1892530),(233,103365301444756),(234,1148541614467653830),(236,262470492295739760873408970758),(237,118761551470745),(238,4560672554556052876716265463093521489265541149),(239,67958890910146362530300894817481302024),(243,127558852313241),(246,16510329013),(247,2097333),(248,1148555360442638431),(249,73752444949314405024342149),(250,1769972931565568044),(253,508963938873499696),(255,122060220833945),(256,1012666085185398941849200246788),(257,12483674284),(258,1153060609002873009),(260,2150158270771006118243477641109550),(261,972895726811005060),(267,1035950524204638342),(268,76473413496165108768645172),(270,118761685328007),(271,62871669742819887648219278),(272,1080994216388567221),(278,122060220809414),(281,1139536613296480392),(282,9445872508951535886524),(283,14899601567),(285,131957436235919),(291,8449568166842304348296),(294,1416249784719956775523943250324595044948213777),(304,10469818396),(305,132504641388689),(306,99516473909396),(308,134152566718612),(315,38387896309805347112812591),(317,132506520682669),(318,1080974421286527088),(320,37782326446705681499455508),(321,103366241058964),(323,563003285440184340),(325,2015413),(326,166),(330,103366241001605),(336,981897982156111924),(337,7342335626572550955046),(338,14942245541958624911366),(339,123709958054101),(340,1126003272882421914),(347,1044962115666583639),(348,968391029953470516),(351,2576175540341064609140986591330333),(352,7896021699202881994838),(353,123705259687989),(358,9334989363832671412369),(360,563013731270418492),(361,16979828881),(362,139100368904345),(363,1842008532686258180),(367,96114288641321681025744926),(372,42539859952037641271465358232233869364),(375,80273342496835),(377,262474421489161483201370275844),(378,32039670540121858879045636),(379,12685058215),(380,108311694327940),(381,109411205955716),(382,116008275722372),(383,124804368744580),(386,1182081069770091215976833608105109136569597956),(389,131954012717072),(392,117110136520837),(393,76473450466229845432639688),(394,11953940565911451246596),(397,74357830281905344559399084),(401,8449622214436684669076),(403,631423777496877443373361381523),(404,1026932878649892996),(405,564567459035597412695129923720),(407,6678284360167321051165),(410,14315123807345938309124),(414,531476438914899987),(415,968391031363379333),(416,3136185199805092503558),(417,12027736550504854511622),(427,963883583378350214),(428,1035941177416278150),(429,17181311037),(430,1035945575865442438),(435,1144053404110143504),(440,66498779337646440900370566),(444,1139513522008613011),(453,876630),(454,122059818131615),(456,140204713033950),(457,88860401641707632467689495),(458,76473561146694288360972489),(459,15053020595190753755202),(461,112709740839044),(463,8043730788922128744582),(464,113809252466820),(466,1144040762612105321),(467,120406322233476),(468,563003284902903825),(469,9408924972660786012313),(471,1108009218089877719),(472,309520072839564499570345607236),(481,1153060606586691772),(482,1148555359436914863),(486,138554573168781),(492,2150170653798176453410861072367660),(493,1134991228535906428),(494,38387453479846891496267846),(496,968384434159108228),(497,7895895594564756512854),(507,1148539965200261279),(510,77077544414117043620905126),(512,945858736420978835),(519,572019281996062765),(521,126457663258823),(522,2271892347914856037619194541916176),(526,8892344073304956895284),(533,8302016732799110881332),(535,1035937877538447412),(537,999898083657941022),(542,1080987069898621072),(543,572019281996062790),(561,50583239688212),(562,574474002144125909874588942388),(563,436900846270406681),(564,9408884439714182652111),(565,963854442695827542),(567,135254427492447),(571,9445881522748330311893),(573,572019281996046430),(575,51682885550102),(576,531474789647507481),(577,9372080965826292457557),(578,1153060608667254972),(580,628947897750361596845895565510),(582,122060287959238),(585,135802303979668),(599,1351817),(604,522469789684899860),(605,9445872510601608790190),(606,74659729681894429093699748),(611,628947897159993720095716720798),(613,1035937875659399192),(618,4685981958661636546633),(620,257522661627167865631523676169),(631,563003285104599072),(634,9445872500154771898583),(642,9335065932723052249140),(644,12483657775),(651,1135030266232471708),(654,436900845800595473),(665,572013783632502857),(666,2097201),(669,309519165997544756919495245870),(672,2150173131189928875084353894891550),(673,563003284903239712),(674,2555846082063747991168796903096350),(676,1153061709118447835),(677,532374972757764012418553126964),(682,13429734148748914237484),(691,1080973868241920017),(692,140204511707231),(702,4612140932572992127049),(704,4169401060405856100425),(706,633902378359595187678180131004),(709,17114603735),(714,5704802357),(716,15436906723),(718,139100904914972),(721,8560262142083443753095),(727,1062977070777794724),(730,1085487370991116421),(732,35667407328750516205969490),(733,77078245480486929828659359),(738,35667149065317488052002886),(739,1076488417469587590),(743,1108018014988058799),(746,8412688192242479177875),(750,4169428079254102941764),(757,1040457422299799716),(769,999909081795059871),(770,1112516666678870180),(771,135255500832904),(772,1548445),(773,68725584339004),(774,4612235521360380002349),(778,467988789800502116219720679490),(784,307042076661112988414421516332),(788,9445881522748665798861),(789,9076883578784056991945),(793,3837377671030823395333),(794,1108007568822436055),(795,1135037413527748780),(800,572025879736918108),(804,16510206124),(805,13503584177088541343790),(807,15503909042),(808,77380661434359820815483054),(809,77380661380308926490812592),(811,77380144830928721678827695),(814,9445872513899338244253),(815,1112492474604183709),(816,1080995317645164718),(818,1144045712428351662),(822,53836269410296945255788731606604759089),(827,140202765844576),(828,9076811516241478590662),(832,609136020865042665327647940745),(835,1103503968993730758),(837,68726725247036),(838,54432000286740),(839,604181237950323944081884602404),(841,5192928282312656529338502087033004),(842,1031423832416821401),(843,68010231796101449700802584),(851,1022438075987951764),(852,1103503968993730770),(864,9003096602489420095684),(903,1148550411634647175),(905,1099010815599329453),(906,74357940935341590908985522),(908,131406136795343),(913,6641516992599805034512),(915,131956832010345),(916,9445872510601273245915),(918,77380144830927622167199917),(920,9408812373322977894598),(922,463922444504735766),(926,508960090515800143),(927,995412629462950021),(928,5756068766866458976280),(932,140754603065566),(933,623994321104915166432152141844),(936,132504641142919),(940,1108007568553853011),(945,1751936540138848260),(946,436895898602283028),(947,1148552611261890785),(948,1787965337157812228),(949,140750106255527),(950,7379508363184359145493),(951,4686036006804833181781),(952,86321931550853),(953,4280131071041755308100),(954,1148557009039884445),(955,972877035583185029),(956,3252501),(957,8052408799748281934146212305944648),(958,116558433779765),(959,3350807),(960,3350811),(961,88308406002982763132865663129140931158206651082227744),(963,1974497),(964,837764099362398351),(965,117657945423925),(966,139102583685172),(967,3252519),(968,77380587552798586611278025),(969,2089201),(970,3350823),(971,4685981958111478079561),(972,14352044320389790793794),(973,140753663131827),(974,1819512527466643500),(976,3350833),(977,14499618272979467206722),(978,125907571744904),(979,140199813054516),(982,98965845475380),(984,1099005318040944804),(986,3252549),(987,2990405),(988,3431418694817707868166),(989,2007206),(991,3252551),(992,9371648620261259255829),(993,14942340130748496445506),(994,4990007616071193459708759317930036),(995,14610298737421724516418),(996,972894630655205523),(997,815235655193903188),(998,80273342496875),(999,2097309),(1000,4685981958661636603991),(1002,572019281592836113),(1003,1040450275608510599),(1004,1026900988382969956),(1005,900800198816596040),(1006,954843394345042004),(1007,4645228938148338070026940874915892),(1010,1134987379439861884),(1011,1143994578694602878),(1014,1080944183911415920),(1015,963850593599782998),(1016,1035908187637710950),(1019,9076811512392852299977),(1020,562997787881611289),(1022,657604719426961424),(1026,1148557009576755357),(1028,35062833733975160203681865),(1034,1031445275377049801),(1036,1031441426146336915),(1037,684627416702812184),(1045,279808000370424893023302664236),(1050,990910129817165977),(1053,139652338999382),(1061,69826371084375),(1066,9445818456959042101453),(1068,8228216247351033626654),(1074,563013732343971899),(1078,139104395829405),(1079,8892362091552025682056),(1080,1008886589873487968),(1081,60480052568102),(1082,8449622216635707965641),(1083,1153045214095073481),(1084,9408965509455546138783),(1085,71939609662750368669941926),(1087,1008923978503495828),(1088,15053034108739421585474),(1089,1153061709319946447),(1090,127008962699465),(1091,572025879535558743),(1093,810728206269186100),(1101,17181941905),(1105,604184865318429941228973097109),(1106,309519165997544756919897989124),(1107,5132024103121295533908185363021988),(1108,1135026966690889852),(1110,68726255427661),(1112,563017031214735420),(1114,127558852821190),(1115,4058752127208774099017),(1116,8486484173537817460935),(1117,1080995317645164711),(1118,981901280825409620),(1119,1153060609405583580),(1120,2097297),(1122,70126110063691354535428228),(1123,110511455936645),(1124,1153045214430691535),(1125,140197934104600),(1126,8486403092793753395252),(1130,126459139653737),(1133,17181409329),(1142,631424986976067800034003714128),(1150,140203907596445),(1157,117111478526105),(1163,15571148936),(1168,98967992909876),(1173,96114288695372572531335198),(1175,14228553845),(1177,10537345157),(1181,127555832430728),(1182,572025880072405054),(1183,17114833127),(1184,37783212016539603458170953),(1185,67103352950424646647316532),(1186,1148541614803321040),(1187,563003286044123168),(1188,972894631259168916),(1189,1148553161084747933),(1190,139649050722388),(1191,1548469),(1192,1153061708313116883),(1193,563003286043729937),(1194,4612208489316315996180),(1195,16175079581),(1196,572025879938170940),(1197,7969952822025367494789),(1198,1040455223679312073),(1199,999917878962077875),(1200,4353927054535982620742),(1201,8006697660041149349940),(1202,1148557009576755388),(1203,8302025742199402438809),(1204,8486470664937689784454),(1205,140204712886453),(1206,1148541614937571544),(1207,977365238222061640),(1208,65288635654557348558962718),(1209,508967237945262128),(1210,231),(1211,999894786331893917),(1212,2089138),(1213,9003074083391570256068),(1214,72846304040972138493558980),(1215,1761458),(1216,1040450275608510665),(1217,572025880072536158),(1218,4169459613798752854093),(1219,95043462300521792335104144953062281013411583787335746),(1220,436895897662758937),(1221,73752777004220180550230217),(1222,37783470270965980770877486),(1223,572025878662783005),(1224,1958063),(1225,1004424226965717044),(1226,1035953273654026336),(1227,69827377872958),(1228,689132662241525788),(1229,1523889),(1230,8117540287063462060180),(1231,1393940871913751135491817438233121715793543212),(1232,277332120402588641210264829996),(1233,139103254085719),(1234,7379386762146062336052),(1235,139104663273524),(1236,9408843898519966613556),(1237,8855126288044705611828),(1238,262470492037476332793191841836),(1239,1098995419684708499),(1240,1071983720276877513),(1241,1148541614467711129),(1242,77380661375804228358488238),(1243,563000536661000252),(1244,135),(1245,47834460618772),(1246,86321931640968),(1247,2015379),(1248,9445872510600199241873),(1249,134153036538004),(1250,74356907868128911886516256),(1251,563012082002665501),(1252,7969952819276588228755),(1253,1080989265095893016),(1254,968391028141875336),(1255,522468140014272531),(1256,175),(1257,9297843613625530097688),(1258,132506721747080),(1259,1148557009711145149),(1260,563003286044188752),(1261,4612109407376003211290),(1262,68915413108917429611495476),(1263,1728678),(1264,9335052421375286984858),(1265,17114218662),(1266,9076798001589674623108),(1267,2072765),(1268,8892375589154083602585),(1269,2097393),(1270,436900845800628241),(1271,9371648620262064889941),(1272,14429864102),(1273,132506721763464),(1274,132504641388680),(1275,69827377872990),(1276,4612235521360111509533),(1277,563012082607030332),(1278,74357940935342691024781490),(1279,7969952819276588228756),(1280,131956832239721),(1281,118760745934993),(1282,69827377856604),(1283,8560320698775009566884),(1284,9445881522749001547998),(1285,563017029805056045),(1286,623995533130310267332200071364),(1287,139102516584601),(1288,9002970490152766570589),(1289,11990861078954968186946),(1290,563007134804353069),(1291,4612122915425703157785),(1292,1035953268822188056),(1293,1139531116677685405),(1294,495452590638293065),(1295,9335097462319832735908),(1297,563017030409265229),(1298,9224471042172615540923),(1299,139100368904339),(1300,2089132),(1301,139100368904325),(1302,572010484829167686),(1303,30225949719762040749342724),(1304,436895898602479645),(1305,508960090381426720),(1306,140204578291884),(1307,508960090515308561),(1309,810733705034899477),(1310,114905475416096),(1311,73752555643291296035217556),(1312,792702262082175068),(1313,508963937866604583),(1314,74357940935341591244529842),(1315,572024229798355023),(1316,4612235521359776161861),(1317,4612194982366663966756),(1318,134153036538020),(1319,127006076666023),(1320,8117414171977157157004),(1321,114358941221000),(1322,1540241),(1323,563003285440069692),(1325,4169432588350818664516),(1326,3837386689776091471910),(1327,12685058222),(1328,68725651431484),(1329,1148553160882610271),(1330,4169419070955336572998),(1331,900799097895395409),(1332,262473514794756239832910438404),(1333,127555161096327),(1334,436900846605959197),(1335,436900847075696665),(1336,12617834661),(1337,1153061709319946478),(1338,1044962122512638085),(1339,68727664771132),(1340,563017031214735452),(1341,609136020865056176127402901638),(1342,896314743211597958),(1343,8449599696438547423365),(1345,117108659953811),(1346,999898082852634654),(1347,64381941429492603098791988),(1348,594278926303840326245927731336),(1349,1035942826683719814),(1350,563000536660934676),(1351,2089137),(1352,572010485164269597),(1353,508966138500735047),(1354,262473817100029646078455365636),(1355,1148553160883421371),(1356,6678387956154769383516),(1357,5172633493308353737199370406264966),(1358,77380144830940816575373488),(1359,17114603693),(1360,9445818464106941358256),(1362,4353927054535982473286),(1363,454910297112125460),(1364,17181352081),(1365,16846340262),(1366,135802303979653),(1367,17114652850),(1368,572024230469492830),(1369,2056358),(1370,20605326119329653072614739004164243522),(1371,1004371442890612768),(1372,17114734773),(1374,9076811514592278274246),(1375,1108004270018969747),(1376,118761685827731),(1377,140204511600855),(1378,999893685947834513),(1379,12685000861),(1380,1103500670391697606),(1381,4353927054535982620710),(1382,227),(1383,572025877857533981),(1384,135253286338695),(1385,1144040764491153513),(1386,8302003224200930205894),(1387,314470321470415540720478142508),(1388,56631157776457),(1389,1040449725517078681),(1390,2015443),(1391,38387748713329811161628710),(1392,1035953270701236276),(1393,896273505350877192),(1394,9445818456959042117839),(1395,9445746396066469306525),(1396,972888030967963781),(1397,4538430527368699109414),(1398,8855473082259450224692),(1399,124809201172684),(1400,140203303690412),(1401,14496768133),(1402,4169432575156343152648),(1403,17114603701),(1404,138553766846531),(1405,15503605935),(1406,17114833134),(1407,463926292795432998),(1408,8818075149170713051206),(1409,69827377725500),(1410,2089141),(1411,6612357717889013334045957464637512),(1412,69827377741886),(1413,508967238280806473),(1415,563013732344275035),(1416,103366240837765),(1417,103366240018453),(1418,1080990366486569012),(1419,572022030170808351),(1420,1892533),(1421,60755163952632667999076404),(1422,9445872460014408704024),(1423,1148557009576845532),(1424,8855473099851636269140),(1425,70126147164368727669645445),(1426,69521056619354309393874973),(1427,9076843046387410083975),(1428,562996688168656916),(1429,51682885672982),(1430,463922444504809545),(1431,572025879736934494),(1432,77681158607051135160295560),(1433,936850986806395020),(1434,124807187701924),(1435,1135030266232430748),(1436,122059683520657),(1437,77380144857962415681773744),(1438,1067447680156934276),(1439,16175079605),(1440,140754603122926),(1441,15503605895),(1442,35667370430758768689618982),(1443,122057536037009),(1444,1067415241476603984),(1445,1153061709118619759),(1446,9445746396066469306581),(1447,1148541614534877394),(1448,39),(1449,9445872508951536042203),(1450,42041825399075859549224677078560112792),(1451,8855247886883912065045),(1452,8560329705974331408518),(1453,344406301240456781604946178421155097722960),(1454,9445881518900173455532),(1455,563017029469773901),(1456,1044962116941955204),(1457,981902929958609095),(1458,1122439),(1459,16980091054),(1460,245),(1461,562996688168853533),(1462,1135011022027219100),(1463,2089213),(1464,1153061708850118822),(1465,130300651741276),(1466,73752444949314401467441285),(1467,72846230253987597116801177),(1468,572007736318550042),(1469,8449622216635707891860),(1470,2056438),(1471,9261364533069014925476),(1472,211),(1473,563003286043746333),(1475,1080989266974941236),(1476,131956697792617),(1477,999917878961578119),(1478,1080989269122424916),(1479,1031444175731146949),(1480,563012082607079492),(1481,9408947481311798935711),(1482,77380144799411771899838671),(1483,4612235521361185570893),(1484,348491185633614272747359012979740235178194),(1485,1026930678283706420),(1487,17114734823),(1488,8117540287059636330629),(1489,140203907670245),(1490,68725181653069),(1491,332152148205239737023341769194789487059014),(1492,1098981675319574661),(1493,14315051745353585434628),(1494,4612172464368527310884),(1495,9335047913926496256052),(1496,4169432588350818648072),(1497,508960089911697440),(1498,56826191711672146827321412),(1499,5172623582530499508263138301018150),(1500,1153061709319946462),(1501,12483698833),(1502,123314603042287727034376258),(1503,936857034120347781),(1504,6641530511650192507015),(1505,436899197338517535),(1506,8265100695865148883040),(1507,17114308765),(1508,1761461),(1509,572010485097603104),(1510,1153061709319749847),(1511,7674561686727914750087),(1512,122056462180487),(1513,851267751284711567),(1514,140204712845471),(1515,9408812373322977894601),(1516,16980025517),(1517,7674638254518985359493),(1518,7674750854955835465861),(1519,17114833118),(1520,140754603188431),(1521,9445818463006959935664),(1522,72846340952470835795624072),(1523,123314344747336099095494722),(1524,76473450452711899523522708),(1525,563003285440167968),(1526,572025879736918076),(1527,37783101295547713162223652),(1528,35667481111223211886567503),(1529,68727262240860),(1530,563013731270230075),(1531,563013731270221853),(1532,1148555359906676951),(1533,572024230804594735),(1534,5192923331761572848961158559473868),(1535,1148557009576886460),(1536,2089185),(1537,2271892346101135253292025345753104),(1538,1040453574143418569),(1539,1108007568553976009),(1540,8117540287063797563573),(1541,140203907596469),(1542,2150158270771006118236879765995536),(1543,563013731270139949),(1544,8855396506223854534768),(1545,4353900032388327940143),(1548,132504641388697),(1549,16980025492),(1550,77380661380308928101482672),(1551,16510656693),(1552,16980025508),(1553,69826908086366),(1554,141295700902000),(1555,139648178307125),(1556,9076829488853109735449),(1557,9003002018100078477460),(1558,72846340826363998915141768),(1559,4686022498754461556768),(1562,572022030170824763),(1563,3837359656632179630088),(1565,76170185763930494244798588),(1566,11658626014899555631132),(1567,118761685827679),(1569,572022031244574779),(1570,5111771402567281864138860839272596),(1571,77380661434358721370620077),(1572,9335061429123894853728),(1574,463918595274121235),(1575,2271899778577775274351287710793772),(1576,2271899778577775274351287710793789),(1579,1148550411634647238),(1580,981902380337037398),(1581,972895731106521223),(1582,1108007568553976006),(1583,522468140417458244),(1584,1148553161084747948),(1585,140203907670193),(1587,14295670941),(1588,77380144857966263972503728),(1592,4949442797771027061301771655233544),(1593,563003286043754525),(1595,119688342092277903713206338),(1596,4612194982366664065072),(1597,9408965512753544028359),(1598,8855446076609772716231),(1599,4353900032388126728239),(1600,16174760113),(1603,6678284360167790911561),(1604,959366236432547868),(1605,15369470133),(1606,1080983771162443888),(1607,35062833733974060490694733),(1608,959376134184804486),(1610,70125667467949770584162437),(1612,1040453574210543748),(1614,7969916788280344584325),(1615,8486213912474090856478),(1616,604181237950562661799029014556),(1617,9445881521099734130863),(1618,3837359656632179695633),(1619,4612154448320548937801),(1620,5756068777312087449624),(1622,157909629654286698483545790378371950616637),(1626,10847149426239775031335),(1627,118761685459079),(1628,436893149621911583),(1629,16510238895),(1630,1148538315999994054),(1631,77078097884011393944461510),(1632,454914145603756037),(1633,161631296610313),(1634,436899747228540953),(1635,62871669684270893469147278),(1636,70125667467947571225501841),(1639,972888032578576517),(1640,54406975053911631728115744),(1642,127554355929223),(1643,6161784539901053427806),(1644,123155503644725),(1646,2072817),(1647,37783101295547712356819004),(1648,531485236149411910),(1650,17114603677),(1651,38387748713329811161538633),(1652,609136020865042665328319463561),(1654,572025878662602781),(1655,140204713099502),(1656,508960090515644448),(1658,119688268305299409180672066),(1659,7785431306752970793092),(1660,508960090381033489),(1662,118757524643975),(1663,4353940564784773193801),(1664,1004356048922083357),(1665,118759403757715),(1666,139645896450142),(1668,4685941425714831745097),(1669,51682885648406),(1670,954862087519248519),(1673,2015477),(1676,4685981954811332132895),(1677,4685981954811332124701),(1678,436899747228942367),(1679,122056462278803),(1680,1441853),(1681,96765547094108),(1682,103912372674652),(1683,2089211),(1684,17114734814),(1685,508960090515800137),(1686,436896997979717663),(1687,86321931624581),(1688,1108004270019092678),(1689,35063018201414797586178116),(1691,436900847075713049),(1692,17181155473),(1693,140204712829085),(1694,4612109407376003186714),(1695,972894630990520453),(1696,572019282063188062),(1697,16979984558),(1699,12617990289),(1700,16175079612),(1701,14295670917),(1703,77380144848956865694474416),(1704,454914145604149268),(1705,4280153591239049781284),(1706,563003285842878496),(1707,75566940623003906559590578),(1708,436899746758762513),(1709,9003002018649834406021),(1710,436899746758762521),(1711,1049449226176331828),(1714,8117540287063193264261),(1715,67103500528900082706825364),(1716,15504023750),(1718,14295834777),(1720,9445881521099398504670),(1721,140754468872349),(1722,8449581680390569533588),(1723,14497161369),(1724,17614238560735380151456110419145769004),(1728,1108004270019068111),(1729,10268868753),(1730,9002984002601856114836),(1732,2576128491667288936085707345477676),(1734,1139528917520589001),(1735,508960090515251217),(1736,72846340893922941463986312),(1737,8302034753247350726857),(1738,572025879736934462),(1739,1031441426616492185),(1742,9003002018649833898131),(1743,563003284634443793),(1744,53332622811168),(1745,1892499),(1746,981897982155882520),(1747,140754602827983),(1748,127555161235591),(1749,1013429776953188487),(1750,10597091255186772397815503801025967503148503646252),(1751,1144031963700273247),(1755,9445881516151260635309),(1758,16510140563),(1759,73752444949314404688797843),(1760,118760745934983),(1762,14496768009),(1764,959377231817375880),(1765,117111478493332),(1768,436900845800644625),(1769,572004986935042073),(1770,13503584177088541343783),(1771,8265105231900637823121),(1772,1044930232447017093),(1776,436900846605951005),(1778,1031442526463664276),(1779,9298059812248247607377),(1781,1130538761300140230),(1784,3910970977696532979718),(1785,15369461941),(1786,4169459613798484222000),(1787,1008926177124515936),(1793,8449599694789079015572),(1794,604171565363247490315808981016),(1795,1044931882184147077),(1798,16510312614),(1799,127558852157576),(1800,122060287959250),(1801,122060287959187),(1802,127555161342085),(1803,17047535735),(1804,9445746396616157954201),(1805,8191327264454321799303),(1806,67103352950438944727679108),(1807,6862968002277859770501),(1808,38387896309805347112812623),(1811,119687567288493311217205314),(1814,990909029500002437),(1815,66498890031625530464845957),(1819,15973802213),(1826,1144000627283763326),(1827,436895898468065297),(1828,436899746758729745),(1829,5213208217245303090150053991121084),(1831,140754603163870),(1832,1013427024415490181),(1833,118210990121096),(1836,117108525703304),(1841,6161744005855139651654),(1842,4280113054993776877613),(1844,70125630574459423940616337),(1846,32038674276312695781498884),(1847,563013732344225877),(1848,123709353566356),(1849,135802303979684),(1851,1035941177416278183),(1855,572025879938302012),(1858,1157565304047271988),(1859,999898081779482676),(1861,563013732344258651),(1864,2150158270771006118244577354039340),(1865,572010485164728400),(1866,4685981954812607651913),(1867,118761551274137),(1868,9003020013802527391772),(1869,950323299224297492),(1870,1010196855158174857030877593632),(1871,6678284360168126455881),(1872,572013784035156041),(1874,563013732343963701),(1876,508967238012370989),(1877,563003285574426644),(1878,436895898468458528),(1879,1540145),(1881,37783433390990833404936269),(1884,9408924972660920434886),(1886,2072801),(1890,17114652853)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2719864 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x61444e8d191141 0x11342348326890f 0xc9e2f685970df2 0x9c41d68a450541) (w 0x172c3d98a4f0256 0x1a403186390ec6 0x1164444836d1616 0x2274205859b0572)) (q (w 0x1ec40d3832d0182 0xd440a185ab0c1e 0x214c22686f9092a 0x224c0df8327090e) (w 0x223424d8817092e 0x71453a888b0932 0x17b436f85970012 0x242f484648013))) (q (q (w 0x349444f40098b2e 0x1a403187688287 0x10bc2168b1480c7 0x22342f3889c837f) (w 0x2244000888e864f 0x11a624f84a508cb 0x121e1f5899302fd 0x121c42985310ae9)) (q (w 0x121e44984cf07f2 0x1326226849b0915 0x63c40b84a10919 0x264c1f48390899b) (w 0xe4424388a08723 0x15fc24643918ada 0xf944c983911126 0x60421943918f1a)))) (q (q (q (w 0x264c26783f90af6 0xa8427e8837098a 0xe442828893077a 0x10c46ac87fa8723) (w 0x224c2678a3c890f 0xb8c5e9817c8a0b 0x61442985ad84b2 0x141440b818f0ff6)) (q (w 0x145c1de8513098a 0x141644983911326 0x2e6a2e6c1850af5 0x17a621a842f1746) (w 0x2b8230fc4a11c21 0x10ea331cb87173e 0x368c5788b611bb2 0x35a41a78ba30386))) (q (q (w 0xef42f486630ba6 0x1a741d58b148d3b 0xef42e985e90cc6 0x24cc6d18b608757) (w 0x187c24a842f06aa 0x228474988910dfa 0x264c26783f90756 0x130428288930ba6)) (q (w 0x145c1de85130746 0x1c3c1ab43ab8722 0x10d42178b9b18ae 0x179c4f5889c8a0b) (w 0x17a61d58583111a 0x198e41b87f9102d 0x105c15084f71aee 0x227c1de88910bd2))))) (q (q (q (q (w 0xeac2bf888f0722 0x105c4ae82a08bd3 0x227431a841c8d3b 0x1be434e888d0bce) (w 0xeac2bf81bf0bd2 0xc9a0dfc3bd1326 0x13cc150841d082e 0x38da193c1bf077a)) (q (w 0x10bc1de82a107d2 0x3a4c45043ab9736 0xfe41d583a30a0a 0xc9c44983bd099e) (w 0xeae0df82b91122 0xc7436f85971419 0x121c282c5d3170e 0xe441de84cf07f2))) (q (q (w 0x20dc1d583271126 0x31822f4c1bf09f6 0x121c58a46d58dee 0xfe427d88370bd2) (w 0x6fc1938893099e 0x141458a43278756 0xeac19382a10832 0x6fe1c883bd037e)) (q (w 0x105c4498d1d1509 0x133c1fc82a107d6 0x264c6028891077a 0x224c68e8432864f) (w 0x224419384f3098a 0x264c26783f9180a 0x2b1c05a82e2864f 0x277205ac3c502fa)))) (q (q (q (w 0x228424487010b2e 0x130c44f84cf016a 0x1304245837b098a 0x145c37c89930696) (w 0xe4428983a30876 0x223c00088910d3a 0xef40df889d064e 0x205c2bd818510a6)) (q (w 0x144c260848b0942 0x1be434e834b1126 0xc9c44780011122 0xef44c984cf07f2) (w 0x144a05ac1bf0722 0x10d463e83a318ba 0x2d41c883bd1326 0x1be4247417d8df2))) (q (q (w 0x17242f68894864f 0x223c1f483e50afa 0x1aec229844d0542 0x5f42bf83270882) (w 0xef44c984cf0df2 0x2d44468391113e 0x13cc1c682a082fb 0x444783bd1326)) (q (w 0xc9e0df817d1122 0x18543798a971a8d 0xf441f48b371142 0x224c21a843d1d2a) (w 0x22240be8891064e 0x1b141de8993099e 0x22341c8889f113a 0x1734449417d816a)))))) (q (q (q (q (q (w 0x214c40b84cf07f2 0x70c43d432782fa 0x33c1828894871b 0x49c2408e3701aa) (w 0x4444478503106e 0xe3444880010dd6 0x107c3fd806b0306 0x22241e883e907ca)) (q (w 0x6fc4c983f91132 0x214c05a888d102e 0x33e193857f02fa 0x2b0c1558b031141) (w 0x4448825905da 0x10e427984c3111e 0xc9c2c180cf0542 0x227c0df83bd099e))) (q (q (w 0x2242067c0b50722 0x130444780011c22 0xef44c982a109e6 0x267a06ac57f037e) (w 0x1c0c382823f0482 0x184453c86750d32 0x5f471b889482fb 0xf441fc88991112)) (q (w 0x35420f87fb07d2 0x227c44e81bf099e 0x35605a888d0722 0x2da0adc15b02f1) (w 0x1bcc54b815b1776 0x347474a88531142 0x224c44684cf07f2 0x10f404283eb07d2)))) (q (q (q (w 0x2d406a8435166e 0x22744c980cf077a 0x1be4264417d8722 0xe8c289817d1122) (w 0x264c06a843518fa 0x33c05a8391077a 0x2d42c189ea816b 0x3563aa8d70819f)) (q (w 0x57c07480f5074d 0x12540bc83550166 0xaac2ba853110a6 0x12cc26286f91606) (w 0x227c44984c11c22 0x10dc1fc84cf1326 0x145c1de85130746 0x2282059c0cf0722))) (q (q (w 0x144c26180b301aa 0x2d41c883bd019e 0x13342bd40b39326 0x2cc218834b0ff6) (w 0x2d44c984cf07f2 0x3842059c0cf1126 0x20dc0c588170936 0x205a0afc44d09f6)) (q (w 0x108426487fb1c92 0x264c26783f907ca 0x2cc37c80cf1126 0x57c2bd4179816a) (w 0xfe405981790542 0x224c1de8993099e 0x130c06a40b3819e 0x57c4a5851882bf))))) (q (q (q (q (w 0x15d429488a10de6 0x133c1fc80b31122 0x224c05a83bd1326 0x15ea059c391019e) (w 0x130430f40b5830e 0x12344c983bd16c6 0x5ea067c9930942 0x214c20d82a1098a)) (q (w 0x15ec67c81850ff6 0xef44c984cf07f2 0x57e44e80cf102e 0x20ac0bcc8db0ce5) (w 0x1a6c155871d0c2e 0x2fdc4e3845f151a 0x13dc44788371476 0x105c15084b509e6))) (q (q (w 0x22740af88930b06 0xef426783f91112 0x6fc1c8889f0d8a 0x57e06780b3112e) (w 0x10b43fd8e491125 0x33c40b815f0862 0x16b2067c4cf07f2 0x214c21082a1098a)) (q (w 0x63c0c288370ff6 0x15ec1de89930316 0x10ca0afc4cf07f2 0xbaa0bec4c51326) (w 0x5f429888a10eaa 0x97c1de84210542 0x5f626783f90aea 0xf94289849b0919)))) (q (q (q (w 0x205c0be84370746 0xef44c9856d02be 0x386a0afc0cf0722 0x1304708417d9a1a) (w 0x224c4c9857f083a 0x28ec346415f82be 0xcb454585bd02fa 0xd6c581417d8dd2)) (q (w 0x8f40be8cbd1142 0x2fdc4e3882b0ce6 0x13dc44788371282 0xfe444484b509e6) (w 0x6fc3628993099e 0x33c446815f113a 0xe4444f80b3112e 0x2544398417d8b06))) (q (q (w 0x2bb415581788307 0xfa40c188a11606 0x160c0be82a11172 0xef44c984cf07f2) (w 0x33c0af889d037e 0x5e61c8889f0166 0x144c22686fd0915 0x5e421a8c7d0746)) (q (w 0x33c0af83bd1326 0x113411641798722 0x10d463e83a30a26 0x33c0af81790afe) (w 0x33e1c883bd1326 0xa8468e83eb1509 0xfe428184fb1126 0x223c1de8993099e))))))) (q (q (q (q (q (q (w 0x6fc06788910002 0x214c261887882bf 0x133c2b68d1d0a32 0x369c15041798cce) (w 0x5e4449858309e6 0xe441de899307f2 0x2244000888f0166 0x57e0af81bf019e)) (q (w 0xbaa0bcc4f30839 0x22743aa87490cf6 0x36220afc99302be 0x2ac430b8673047e) (w 0x22745768bf70ff6 0x13cc0bc88370856 0x84474988930a06 0x22843808b03140a))) (q (q (w 0x2244000888f02be 0x6fc0598897019e 0x22241c8889f0d8a 0x2ce26783f91132) (w 0x33e1f483e50305 0x22820afc5931721 0x225a0bcc51f165e 0x8d20bec6e915b6)) (q (w 0xbb20c1c75b16ce 0x173c3ad825b16ce 0x86457086f90696 0x2d4c15041bf8f1a) (w 0x2a7434486570166 0x174c3ad82050306 0x1e3410c81bf0c46 0x156c2b082a0837f)))) (q (q (q (w 0x8163ad82048433 0x1ca211ac02714d1 0x1a2432b82a10166 0x8143ad8183153a) (w 0x60e36c86230bea 0x6044298219168d 0x224c21d84df0af6 0x1cac5b3859d0eba)) (q (w 0xe8c1ce870d0e66 0x81605983f90f1a 0x2ad411fcaed1141 0x137c41b8775060b) (w 0x13342bd84db09a2 0x105c4d887fb1126 0xf441f383e90836 0x6fc44482a116c6))) (q (q (w 0xfe40c1889d0b36 0x1e340598815111e 0x391c2ce43278e2e 0x1ad444987fb0e66) (w 0xc9c1ca8423084e 0xfe40c186d9040a 0x1e340598815111e 0x20dc4028304840b)) (q (w 0x15ec26d84d109be 0x26c43fd8893099a 0xf9c1f4841b082e 0x22241508b6307a2) (w 0x227436c859b037e 0x205444783f90306 0xc1638b878d0166 0xc9e31c89b115d9))))) (q (q (q (q (w 0x214c373853116b6 0x16744028a1b1142 0x1e3436c81bf106e 0x8fa1c6c183113a) (w 0x205c3378bd515b6 0x15ec0c0818b10a6 0x8fe44e81bf0f1a 0x1ba44508b1f112d)) (q (w 0x137c11f43918dce 0x20544478183071a 0x13d211fc78d08a6 0x8fc449849d0eba) (w 0x81430783bf060a 0x8163c683f90166 0x1d7427a879105d1 0x220a174c78d093a))) (q (q (w 0x137c2ba43058dea 0x22fc2ce86b70f8a 0xeae5a484850e56 0x205c4c4859d1381) (w 0xeac20887fb0e46 0xd7c1bf83870602 0xba4449889d040a 0x1b6440a81bf111e)) (q (w 0xe1e3c68183064e 0x18821d5c2cd1381 0x19bc5d98bcb0482 0x1fec208818f0ce6) (w 0xe1c25088170756 0x222418288a1064e 0x60c44e82050b36 0x6fc44782e91126)))) (q (q (q (w 0x1b6438b878d102a 0x2f2c55a424187a2 0x214c10c84cd1766 0x6fc44484110faa) (w 0x60c193889d0b36 0x37aa1c3c7170f1a 0xeae36c87330d5a 0xeac3078eaf0ce1)) (q (w 0xb363c68219059a 0x1e0c1d5c885112d 0x214c29887390d32 0x22644448bcb059a) (w 0x1fec193835f08f2 0x9043a988a1070e 0x6fc0c1889d07a2 0xba444986d90722))) (q (q (w 0x8143c68815111e 0x214c10c8b38859b 0x39a440b82cd030a 0x1d4c45083870ff6) (w 0xa845b183d10482 0x223c1748893040a 0x24ea120c78d102a 0x16fc04d81b70112)) (q (w 0x228416782bd0c76 0xdc3998897034e 0x16442cb85af0ea6 0xc643c883cf0d6a) (w 0x60c44e862f072a 0x26e36c8391037e 0x87c0528a9110a5 0x92c16787531142)))))) (q (q (q (q (q (w 0x29410f42bd96ce 0x2f34450421f8496 0xf3e28f8531059b 0x87c429818114da) (w 0x2d9c2ce84df057a 0x1e3440a888f059e 0x1a6458383aa843f 0xd7c23c85310e72)) (q (w 0x222444c87a30f7a 0x331c0a28788857b 0x214c10c8a1b13c2 0x101c1ff823d057a) (w 0x18c4193823f0ce2 0x259439988a10c1e 0x6fc0c1889d043e 0x114c25a86d90722))) (q (q (w 0xe320a2c70d0f1a 0x5143fd84111c8e 0xba4449809b0482 0x22743c68815111e) (w 0x280a04dc2050306 0x205c3fd81458942 0x133c2bd8d5d031a 0x26c27e88370f1a)) (q (w 0x62c0a28816843f 0x26c27e88370f1a 0x1d9411a845c828b 0xd2c2cb8488847f) (w 0xc9c58388970df2 0x11e40b48bd50a8a 0x60c0df835f0f1a 0x12d43d187bd0746)))) (q (q (q (w 0x1d1a120c8891132 0x29b215ec7530dea 0x8fc0a2869f0482 0x101c20883ff0ff6) (w 0x1b9c548821f10a6 0x223c49782bd1142 0x13f427c84bf106e 0x1e3444c84b50e1a)) (q (w 0x26c267859b06be 0x225a0a2c183113a 0xe542c88597130e 0x226444484590a2a) (w 0x1b640df835f08f2 0x1e3419386e70ada 0x60c44e83ff080e 0xc745b1837e843f))) (q (q (w 0x332211fc4991b1a 0x63440b87fb0942 0x87c18c857b1aba 0x15b4267814d0a2a) (w 0x87e3c6823f111e 0x29c044815b0171 0x9062988d3682b7 0x39a440b815b10a6)) (q (w 0x2d8c1e883870ff6 0x87c41b85110542 0x1e3411f888f099e 0x117411a845e82b7) (w 0x101c1ff869b0e0e 0x56c28f85750e72 0xd7c44c86e7064e 0x60c44e84cf0b36))))) (q (q (q (q (w 0x1e3411f888f125e 0x14446f0883682b7 0xaf4429851f1352 0x56c450870b17aa) (w 0x1e340a2823f111e 0x224a04dc09b040a 0xc1204dc09b1d7a 0x14c423341458ea6)) (q (w 0x26e2fc809a82b7 0x33da0c1c6bf0929 0x3343b242058102 0x8fe5e58782843f) (w 0xe02174c2190919 0x28dc3fd807d177e 0x122c0a883e707ea 0x1bf462d8ac1187e))) (q (q (w 0xa845b18ebd1126 0x1fea03ecb810f1a 0xba442981871182 0x224c3c68b6300fa) (w 0x1a8c263407d9d7a 0x20dc2ce84fd0e5e 0xe8c75e88930302 0x214c3c68cbd0e1a)) (q (w 0x13f4564872e860b 0x1c343c688370b3a 0x223c4d38bfc864f 0x152c16643878e1a) (w 0x22543c6851f187e 0x152c45042cd8136 0x22543c68bd505d2 0x26a43a3438d8136)))) (q (q (q (w 0xe462a588a10dea 0xe44193830514d9 0x22543c682cd071a 0x1f41c3870d1702) (w 0x3af4449809b0cce 0x18e437a8a7280fb 0x1ba42a589611142 0x6fc196834b112e)) (q (w 0xb363c6809b112a 0x28da182c3cf0f19 0x22440b87fb030a 0x12141df83810116) (w 0x20dc2ce85110786 0x223c16683051bc2 0x224c3c6807d1b1a 0x167424243059d7a))) (q (q (w 0x15d430784cf09be 0x261c1ff852d1526 0x2f54450843f15da 0x225c2c9830510a6) (w 0xd7c23c88991112 0x22540df83ad0cce 0x1f46c6888f0136 0x260475e88930f1a)) (q (w 0x3342182c78d1702 0x214c0a88185193a 0x147c5ea8c5b1582 0x5f424588a1102e) (w 0xb3418286e50dce 0x224c5c0878d00fa 0x152c0c8407d9d7a 0x2e0404d88950f1a)))))))) (q (q (q (q (q (q (q (w 0x1f603e87531142 0x1c240fa87ab05bd 0xffc2968a471486 0x103c2df8985130e) (w 0x5a45ea88a115da 0xd7c23c88991112 0x1ba42c9878d0cce 0x6fc75e8893112e)) (q (w 0x33ba0bec09b112a 0x18e457688a10dea 0x214c0c28bc30f06 0x225c374859302fa) (w 0xd7c23c88991112 0x199c04d8895037e 0x12644478ebd1126 0x1e3403e84a1102e))) (q (q (w 0x5f6450893f0137 0x1fec2f980891c1d 0x3af4449817d0faa 0x4e4599417d8136) (w 0x59604b816502ea 0x15dc41b859d099e 0x109c24c888f14da 0x205c28f8d8f0ff6)) (q (w 0x3af4449807d0942 0x5920c8c78d0432 0x62c41b859d0a22 0x363c3fd84270322) (w 0x128440b851f0432 0x1f475e88930f1a 0x2e040be8853045a 0x1e3404d834b0f1a)))) (q (q (q (w 0x1bc5e7407d82c6 0x58e0e88e768137 0xd0a0b2c6f513ad 0x5f61b4836f0092) (w 0x64629683fb0ae9 0xa7438e817113ed 0x5c63808b091606 0x3a5a0dfc07b17b5)) (q (w 0x23140f441f58936 0x16340598588859b 0xc166e8888c85bf 0xc9e06c82f508b9) (w 0x311a1a1c6f518c1 0x1d6c37a834313ae 0x1fec2b18bd08687 0xe1e0c2818f10a6))) (q (q (w 0xc4e44e85f70625 0x2fa1c6c6fd1b79 0xe34445807b005a 0x1d6c4d384ba805b) (w 0x133c26f84e5113e 0xe5656382e28723 0xb40dd8391106e 0x169c44a402d84be)) (q (w 0x1ee401283919c06 0x194445812701e2 0x225c08982f3003e 0x444781c10386) (w 0x2234267847f1132 0x39c0138390804b 0x66c445812701e2 0x78c70a805d00ee))))) (q (q (q (q (w 0x17ec3bc802513ea 0xf4c267888d0f8e 0x15e42bb8da11ba2 0x110434f844b08fe) (w 0x22240008d0b111e 0x224c0a6825b1132 0x91a012c11112ae 0x11d2032c0770692)) (q (w 0x1b7c18e845101e2 0x165c593860681cf 0x14c474343498df6 0x126462d43918a3e) (w 0xf0e44683ab889a 0x2e821e7c0fd16e9 0x3b409643e781fa 0x13fc1f3888b07ff))) (q (q (w 0x7fc2a685470542 0x2d220dc0730936 0x3b4638441d881a 0xba45c5832d1116) (w 0x142c44683cf0ac2 0x113403e86db175e 0x126c42982b900ba 0xc046df888a883f)) (q (w 0xcb4351836b079e 0x8641748b8b091e 0xba602e849b089a 0x5040ba8c810175) (w 0x252433480cb113a 0x147c07689f70aea 0x1bc03c8e1d1116 0xf2c41b8d9f0ff6)))) (q (q (q (w 0x281417483990a1a 0x133c15c844d06be 0x11e44b888530166 0x107c44f849b08b2) (w 0x506137897e8197 0x22341e180811116 0x12fc4bc856a8103 0x7fc1378ac106a2)) (q (w 0x15b40b4849b12d2 0x1242174c08106be 0x584351830115c6 0x3b417483cb88e2) (w 0x17424d844d1116 0x3742174c0810572 0x1bc5c587fb0a3e 0x271220fc0810936))) (q (q (w 0x1fec351840d030e 0x107c1748079079e 0xba624d844d0102 0xba6174841b1125) (w 0x27b21e5c44d0795 0x33f402a87fb187e 0xf2c4cc80ed1116 0x224c04080cb07ce)) (q (w 0x116415c82e90836 0xb7a040c05d0936 0xba62a780cb8eae 0x2fa1e7c5251359) (w 0x20409843e784be 0x40c54340818936 0x143453788368837 0x34dc429441f899e)))))) (q (q (q (q (q (w 0x205c20f82190843 0x107e267851f0102 0x1534215c4ff0541 0x107e25f841f1126) (w 0x12444f881c31ced 0x151c2a682a1062e 0x11c435586a302c2 0x2272219c44d083e)) (q (w 0xda405f840b04ba 0x12441e5832d00ba 0xc5c4468ca50ff6 0xc0435183bb078e) (w 0x20440b889302c2 0xf2e15c844d08e2 0x187438f820d0b51 0x251c61784d3135a))) (q (q (w 0x214c0c282db0aee 0x260c11883cb0432 0x1c0421988931612 0x1b7c180889f112a) (w 0x11c40b086c30db6 0x2264444851f083e 0xae40408817089a 0x102c18943cb8dce)) (q (w 0x227c28788371aba 0x22342678081102e 0x104c2464313863a 0x9742fb86830e32) (w 0x148c1148e90883f 0x2cbc6fa8d950c2e 0x84420f889d15da 0xc4c5818a050c1e)))) (q (q (q (w 0x223465281910ff6 0x2224004831d112e 0x20440b82b91132 0x224c05984cf0602) (w 0xcc01c83e68453 0xd7c65283290ff6 0xc7c4a140398602 0xc4e1e5888d0786)) (q (w 0x1c0453c80391139 0x29c5df4039912a 0x62c2bb853110a6 0x227c2878baf106e) (w 0x329419487fb0072 0x2cc114831306be 0x205c44982b9099e 0x359c18083cb0102))) (q (q (w 0x5c201cc3cb089a 0x1aa423940b38316 0xe61e5844d0072 0x1cea114c3cb054d) (w 0x8a401c431398fe 0xe43548d848073 0x384201cc44d0796 0x20dc0c585770a3e)) (q (w 0x133c27f850d1126 0x8a60408817089a 0x2ce36280b30aed 0xc7e3e187af1255) (w 0x20dc194c9b90835 0x147c05984e50797 0x113444c86fd091e 0x224c04088170072))))) (q (q (q (q (w 0xca6194803887cf 0x15dc678802d1139 0x62c00b8e1d0a3e 0x1fec19488370212) (w 0x356c18083bb194a 0x1f436d888d08da 0x113444983e7113e 0xe415c8081102e)) (q (w 0x2b02194c2290732 0x1fea1f3c36b065a 0xf9c02e806b14a6 0xf41dd83c70212) (w 0xeee40b814d0602 0x2041dd8b6908d9 0x113411480390572 0xeee0db81988453))) (q (q (w 0x1aac44b832d13e2 0x22544c5898115aa 0x11341cc83290fbe 0x8a444643c7873a) (w 0x1d7c42a4229878e 0x17f467482cc878f 0xeac1e386fd0382 0x20dc20d81030fae)) (q (w 0x113419487df0452 0x8a61ce83990072 0x2ca166cad712c1 0x58c149432989ca) (w 0xa845d78b550d7a 0x227c03e8d810922 0x113444c814d0652 0x205c37e846f0452)))) (q (q (q (w 0xe601c83cb0102 0xa8200bc0171781 0x224c15385470a9a 0x2ca01cc2290072) (w 0x337402a889f005a 0x102c44e8899017a 0x22340ad825907f2 0x125c44985310932)) (q (w 0xb604088170072 0xfc40adc9d1015d 0x113424a802d00b2 0x1fea016c8530dfa) (w 0x214c298802d0a3a 0x125c4498499111a 0xb604088170072 0x8b402cc6030519))) (q (q (w 0xe424c844d005a 0x5ec053813a805b 0x214c41b813b82fe 0xe520b1c1850316) (w 0xca441b822993a2 0x2952194c2591132 0x227c1cec9d116ce 0x205c28e87fb0652)) (q (w 0x125c449802d0a3e 0x20401c8499111a 0xe63628e7e805b 0x92c5dd8ac714a1) (w 0x59c1658ac48653 0x106c01688a10ac6 0x228424b82e88597 0xe1c16542e9805a))))))) (q (q (q (q (q (q (w 0x614429802d1142 0x20440b82e91126 0xb2c04b81628597 0x224c0c288530ac6) (w 0x2284040881705d2 0x1fec0c58837005a 0x205c1748893031e 0x64c5e641638102)) (q (w 0x1d4c44689d7113a 0x227c03e86db12ca 0xb445086f509ca 0x64e41b84cf02c6) (w 0x301a165c7110e8d 0xb445083878dea 0x1b7c1928c2a8757 0x1a943aa8742878f))) (q (q (w 0xc042058c2b113a 0x1f1c031836b06da 0x226444483d107de 0xae401688a10dea) (w 0x20440b82e91126 0x1c4409f4063865a 0x223406080630542 0x1bd424a841b0756)) (q (w 0x18e226802d1142 0x2274205861111d9 0xe8c388835901aa 0x34ec44f82b90dea) (w 0xba4449802d1142 0xf1c44a83ab111a 0x81c0d040c18836 0x102c30885a50cea)))) (q (q (q (w 0x25840cc822f0c96 0x1e143f486e90b26 0xd443cc87c3112e 0x225406082a107a2) (w 0x18c445801f078e 0x222420d8495065a 0xae437a844d1132 0x228469d889f0d8a)) (q (w 0x22341748893005a 0x36da031c9b90756 0x3063aa8c610c5a 0x8ac50a83df1819) (w 0xdb433a866f00d6 0x2274205861119e2 0x1bd444c88890182 0x58c15c802d1142))) (q (q (w 0x2444a82e91126 0xcb41ac8081102e 0x26e424a8399111a 0x1bd422683ab00c6) (w 0xb44508d3b113e 0x147c67887a68013 0x22840b182e91126 0x106c0b04063805a)) (q (w 0x22341e18499062e 0x134c00489a900c6 0x64c69d889f09c2 0xb445082e91126) (w 0x1d3c3144009899e 0x1ae1fd8cb880c7 0x10aa060c74f1771 0x1dcc55340d589e6))))) (q (q (q (q (w 0x1d320c9c3070c22 0x17120d0c6f71556 0x1bac41d420787a6 0x15543db83148573) (w 0x83e014820f0b42 0x2c3a04ec5b70139 0x398c14b43158d9a 0x123c24686bf065a)) (q (w 0x11f434f83928757 0xfb463d439388fe 0xd3c0e5435786ae 0x115c4fe41cb8df6) (w 0xf0e22b8714869f 0x16aa1e3c1510fd9 0x223a1e5c6df171e 0x5a1e9c89f0cc6))) (q (q (w 0x113c239846d09f6 0x111426b8d3c87bf 0x3762f980dc87cf 0x37220dc4a71a7d) (w 0xa7408e40dd8386 0x6646ea8960823b 0x1b7c6ab441f8dd2 0x15e42698d788857)) (q (w 0x26d2219cda10aee 0x32ec55787570a9e 0x77c38e44398dfa 0xb6c1cb81270a76) (w 0x14fc29b816f05ba 0x1c045978d951d66 0x5be1938462824f 0x1184450869f15bd)))) (q (q (q (w 0x227c274883719ca 0x1ba436485e71d7a 0x102c1b08b511126 0x34406c876883bf) (w 0xd840b781df19ea 0x1b244448899080a 0x3661988337102e 0x118423184e705e9)) (q (w 0x1a61b780690246 0x2cbc2a08173024d 0x3394450863b1b2a 0x2ca422f883709ae) (w 0x48e44988891132 0x365458186191879 0x7643d488a11cde 0x34422d82a519ca))) (q (q (w 0xbd40918a3b01ae 0x1a41b283030612 0x226419b833101b2 0x179c00086c91112) (w 0x224c40b8ebd113e 0x1a64580874c80d3 0x115444540d18dfe 0x1d4c5f040d999d2)) (q (w 0x49e2808c488247 0x26ba036c75700d9 0x1544153416f8dc6 0x77e0fc8e1e82e7) (w 0x15220fcc4a31315 0x1b4475242a58e22 0xc262fa8a9c854f 0x39ba067c55f019d)))))) (q (q (q (q (q (w 0x1bc45f843278d9e 0xd96369880886c3 0x4721fbc56507ed 0x18044d0411d8bfe) (w 0x81e3788206880b 0x27920a4c3070291 0x178415f443b8a3e 0x10f6335866c857f)) (q (w 0x267218fcc23063d 0x177c492445781e2 0x175c48d446791be 0x2dcc5f1446f924a) (w 0x1794408881d09d2 0x2094087875f04b6 0x72441780011396 0x1d7c59d881c821f))) (q (q (w 0x8e441381530bbe 0x266c1628a5f149e 0x14c70244739be6 0x266c0f181eb08e6) (w 0x43c6f986e10356 0x30a2087c0010ba6 0xa147398b110192 0x14c17b86e10506)) (q (w 0x37cc4cd81e303d6 0x4029c1ab0ba6 0x175c37d88468193 0xa16163884503da) (w 0x2b3c23786fb03d9 0x72400082ab050a 0x2c646a48a00850b 0x43c0648001050a)))) (q (q (q (w 0x352437b81ec8193 0x20c2087ca0115a6 0x43c60f80530dee 0x14e00080c91632) (w 0x339451d8b291021 0x110c0e4882f1062 0x33941e940c980a6 0x116406482991142)) (q (w 0x2042064c0530392 0x20bc0a9895716d6 0x110c0e481b90532 0x32400085d300a6) (w 0x1e1c5c4405392ea 0xd245ac40c98016 0x1e1c39385970386 0x14c00580c90ba6))) (q (q (w 0x2492005c00108f2 0x8d2029c9350bb6 0x32622e845f17e6 0x317a087c3190d81) (w 0x135c3058327195a 0x8d63648443071e 0x3692142c5b91305 0x3221a4c8310ca6)) (q (w 0x167c62f438f96be 0x426b8327046a 0x177c42342358d92 0x541e34327907a) (w 0x7742768a0487a7 0xe5c38086c50a76 0x3ab20eec7990fa6 0xf5c202445d8806))))) (q (q (q (q (w 0x15d456b82310cd2 0x3672202cb0913ee 0xac474447381e2 0x2e5a240c8f90392) (w 0xf544fb4485876a 0x1c4c10143d787ae 0x122656689d1090f 0x121e35e826d090d)) (q (w 0x122e148826d0911 0x12ee04380ff1b91 0x130620881871a59 0x127c478800b1201) (w 0x140c6b244c5894a 0x113c2798874898f 0x37cc4cd81e28993 0x2c6423744cd8356))) (q (q (w 0x13d626f814889db 0x30a27bc0831c0d 0x2c4878529125a 0xb1c64584ec8187) (w 0x137c14c884f113e 0x2c48785290aee 0x307c27644fd8002 0x13b614c889f0dee)) (q (w 0x13f600084fd1272 0xdfa276c4ed0001 0xcb41b188df0862 0x174c4dd8301145a) (w 0x116408d84ad0002 0x13f40c7880d08f2 0x24e4061800b121e 0x1d843e740c389da)))) (q (q (q (w 0x213c27680c306c7 0x2c48784fd0316 0x44ba80528187 0x87c43f44ad93d6) (w 0x20bc221845908f2 0x2c487884f0186 0xf6c53587e4843f 0x87c499887f01d2)) (q (w 0x11e4256876104b6 0x42e9800b08b2 0x28a210fc0c3105e 0x1f9466a8da90426) (w 0x119c4f480528427 0x11ba0f3c5d303ce 0x6940d382131b46 0x451485d303ce))) (q (q (w 0x30e10f80c3105e 0x1daa0f3c1ad03d5 0x1314096421396da 0x87e06188f1028e) (w 0x259a1edc7551839 0x2402256c44f09e6 0x3fc27f8835043e 0x24042a68e10898b)) (q (w 0x87c480844d043e 0x129425684c51152 0x342210fc0ff121e 0xa2c37d892508ce) (w 0x240425388df1272 0x25e40ed821f0936 0x111c0ec421f84ce 0x1316231845f088a))))))))) (q (q (q (q (q (q (q (q (w 0x27c2276c4a11b81 0x2f2448044fd84ce 0x87e10f88f10186 0x118c55383b905e9) (w 0x139c20a42f5860e 0x2c6447c441589ae 0xe5c5de84ee8a03 0x13be74e85270a42)) (q (w 0x5c2282c0f90265 0xe2287c5770302 0x5c2288c61d1cca 0x2de42bb8b03029e) (w 0x4ea0b8c52909a6 0x214c28687fb0ac6 0x205c0c28163031e 0x4ee01688a10102))) (q (q (w 0x58e28f85630841 0x205c0c5813b106d 0xd6c390413b8102 0x1d5436287470dfe) (w 0x10343fd889d04be 0x22840b186f51466 0x15ec0408817005a 0x22321adc0090276)) (q (w 0x240b1835b180e 0x228437a8081102e 0x58c1a1435b805a 0x242bd840b113a) (w 0xb44508081102e 0x223422c89a70276 0x261ad889f00fa 0x1a2c4c6852f0e79)))) (q (q (q (w 0x104405a413b8e42 0x15d40f88672816b 0x22343918e5282c7 0x2e9c272899883e3) (w 0x3a8432543438aea 0x102c20187c30fd2 0x22dc1178343040e 0x2cb452e869f0892)) (q (w 0xccc44788891132 0x1bfc00643438de2 0x100c1b483b70e3a 0x22643f187a309c2) (w 0x1484293851f1112 0x321adc5291142 0x2284210c51f1a4e 0x1b7c24345138a52))) (q (q (w 0x28740db8895052e 0x89428986390b86 0x119419986e9113a 0x228437b85df08f2) (w 0x18e467045138a52 0x145637483330bbe 0x343258e631565 0x177c289851506b6)) (q (w 0x1e3444f86c50dd2 0x149c28f833308f2 0xe4a1adc5291142 0x81c20187c70f1e) (w 0x2cb423f8449023e 0x1ba4444889906b6 0x47e19988170bbe 0x187a065c0cb1125))))) (q (q (q (q (w 0x144e28f835b9702 0xa8228ac7991755 0x153c2a9846503f2 0x2d043a287490d6e) (w 0x145e37b8757054a 0x145438284dd14f1 0x14763088315135a 0x121a29dc0831929)) (q (w 0x1d5c15244878d56 0x80c51a8a24854b 0x152613789788a8f 0x152e37e8add0459) (w 0x221a2a8c0a11115 0x2ba458d455595da 0x20dc44784a702da 0x156e44788371506))) (q (q (w 0x1dfc025844b0231 0x15cc1cb8a5d165a 0x19e444841198806 0x1c72225c32d119a) (w 0xece27085750766 0x6044b1872302d9 0x33142bb8817030e 0x2da41a1416d8a56)) (q (w 0x20dc485888d085e 0x133c26e84e5111e 0x1e3444f8975112e 0x3a14450434388f2) (w 0x225c750840b0ac3 0x26f4445456b92ea 0x2c5412d89b9037e 0x15ac0b687230002)))) (q (q (q (w 0x6043fd88371a72 0x15d42bb83f9030e 0x5b629589750686 0x7040dd83d1015d) (w 0x2241318c03017a 0x6fe33383f90162 0x1b7c17182bb0911 0x6fc3fd802515c2)) (q (w 0x5a4444889904b6 0x205c0888735111a 0x227c3628975112e 0x2252012c4790f1a) (w 0xb8c12382ab1162 0xe4c12c8089065a 0x342c3ca87fb0d36 0x227458a84ef0982))) (q (q (w 0x36844448899004a 0x1ba450b888f1aaa 0x22340c2857907f2 0x25d444b81110e6a) (w 0x331427288370a56 0x1e3444f816d102e 0x1e4c450402588f2 0xe4403e830482db)) (q (w 0x14c40b641bf913e 0x137405a8577113a 0x244478187037e 0x22920dfc0251122) (w 0x89c013868b1bea 0x2edc09d8a8d0c7e 0x227458a82ab136e 0x222412c879305c6)))))) (q (q (q (q (q (w 0x24bc37e8975112e 0x223c26e81bf0ff6 0x147c01288910012 0x14c445085250a5e) (w 0x102c2878560804f 0x205c41b81f11a72 0x15dc2ba81850302 0x6fc3fd892f1132)) (q (w 0x2244004888f09ba 0x2282012c027004a 0x2dbc44e80279a82 0x1f4217889719ba) (w 0x9444f839112ea 0x1163ad8044804b 0x22745768eaf1be9 0x227c743859d008a))) (q (q (w 0x5ec447813909ba 0x177c01288530012 0x11641b8975112e 0x287457f822f1985) (w 0xdb43c787b50256 0x222444c856f1c4e 0xd7c466800f0002 0x4ee4ba88970bbe)) (q (w 0x33c40c2c343023d 0x25d444b88910276 0x227c436889c8277 0x147c10c84dd19e2) (w 0x4ec0048045111e 0x1160128853106e 0x223c44f80090f19 0x11602284df09ca)))) (q (q (q (w 0x147c2948d291141 0x152a0dfc89d0277 0x5fc05380a106b2 0x102c3fd81bf1122) (w 0x15dc2bd851f081a 0x944298975008a 0x16424a404586be 0x227a02cc6fd1702)) (q (w 0xb8a0f8c83710da 0x227412f8cdd0286 0x2284206840b0ff6 0x16428f85630aea) (w 0x50e1af802510a6 0x112408c811b023d 0x2cb439a82070816 0x9444488990aea))) (q (q (w 0x1144ba88970bbe 0x55208cc1431122 0x1bdc0688a79090a 0x14a40df83691142) (w 0x1b1408c851f0ae6 0x1e3400088cd113e 0x222444c81431122 0x225c2ef835f0dd2)) (q (w 0x225a068c04512ea 0x3442b8897515b2 0x158c0134119808a 0x214c08c889100b2) (w 0x225c2ef835f004a 0x114068857112ea 0x137c26e81f0804f 0x2402c888f0432))))) (q (q (q (q (w 0x1640c2889080b3 0x3442b88027113a 0x25d444b835f008a 0x1c2013c02510a6) (w 0x1eb2022c25f0862 0x223c41b8a83003e 0x1f444f84e509ba 0x291c0b64059911a)) (q (w 0xbcc1cb847d0d36 0x44c19e805905ae 0x225c37488891132 0x205c26984e112ea) (w 0x9442984dd0ab6 0x223403e889f09ca 0x23f44504059804e 0x20dc02c851f0a52))) (q (q (w 0x223403e889f09ca 0x5c418f4059804e 0xf5c38083b30e42 0x225c37488891132) (w 0x227c362802512ea 0x15d4013888d00fa 0x16602c813b02da 0x276a038c5631a51)) (q (w 0x191c18f811d029e 0x27dc49e8a050e42 0x1c445083d70e02 0x22242bb8575174a) (w 0x214c4ba88970dd2 0x223c26e86c5004a 0x227c02c88910012 0x1c6013888d00fa)))) (q (q (q (w 0x10c40508bdd1115 0x20dc3fd813704be 0xb8a068c18b031e 0x2c1c56b829b1902) (w 0x9343df85d70b26 0xaac1088c0318ee 0x14b43808a050e42 0x137436286e90a46)) (q (w 0x3440b68beb174a 0x5ec0bf835b102e 0x2444780710a3e 0x226444e80591122) (w 0x214c4ba88971112 0x223403e889f004a 0x1ae44bf4059804e 0x8fa038c6fd0b76))) (q (q (w 0x190431d80c90d3e 0xf5403888a10a46 0x223c26e8beb1766 0x222444c88910012) (w 0x1f444f86c50dd2 0x225c2ed8027111a 0x5d402c866712ea 0x2482038c02510a6)) (q (w 0x228437b85bb0d72 0x326429817512ea 0x3242aa8071165d 0x227c0128975112e) (w 0x199c013888d00fa 0x2adc0bd407180b2 0x944298009111e 0x9c446807d113e))))))) (q (q (q (q (q (q (w 0x1fec54185508013 0xb5c2088837003e 0x44c19e857909ca 0x13bc0bd851f0aee) (w 0x1c4004889108ca 0x214c37488891132 0x223403e889f004a 0x225c02c85db004e)) (q (w 0xca405d400992ea 0x15943fd82a1012e 0xfe420888370aba 0x15e426784e51142) (w 0x225c28f8577165e 0x227c012885312ea 0x164013888d00fa 0x94429800902fe))) (q (q (w 0x29545e387608013 0x63c3fd807d0f9e 0x199c004818b106e 0x1642b68027111a) (w 0x119425381a28013 0x1ae443c851f0ac6 0x223403e889f12f2 0x1642ed8667004e)) (q (w 0x2440b8975112e 0x224200fc02510a6 0x22842aa8b2f0a26 0x199c0048817003e) (w 0x223403e889f00b2 0x264ba8897004e 0x7e4e884870521 0x224a012c08303cd)))) (q (q (q (w 0x278a013c0090f0e 0x18e435c85c3036e 0x1bdc3a48e4f0896 0x225c3748027162a) (w 0x166004889312ea 0xb457681cd1121 0x225c3748027162a 0x44423f402d92ea)) (q (w 0x155c4488853119a 0x162038c51f0a9e 0xb445080710eae 0xb64ba80091126) (w 0x2db410a866116b9 0x32c17382eb0aa6 0x25d437b875719ca 0x2401388931d7a))) (q (q (w 0x22845768ce080b3 0x20444888cd00b2 0x1ba40168817094a 0x2c540048893112e) (w 0x362016c975004e 0x11a465b813115e6 0x119437e80091126 0x25d40138b15005a)) (q (w 0x1d5c038874880b3 0x224c31c8aed1142 0x205c4ba80270012 0x1ba4670407180b2) (w 0x25d444b8027162a 0x164004806900e2 0x225c446802d111e 0xb64ba8027113a))))) (q (q (q (q (w 0xa8406a84231289 0x128c3ab82df0aa6 0xa8406a8d9280b3 0x2bb41d540698946) (w 0x9c58a88970dd2 0x224c24e86fd12ea 0x1c628f802d0012 0x75435c83450871)) (q (w 0x1c4597407d9586 0x1164232807d1142 0x224c75e889f112e 0x9c58a889d0012) (w 0x224a038c02d12ea 0x1c4447800905d2 0x212c75985148103 0xa4450870115da))) (q (q (w 0x11b46a983610ece 0x222444c8b910602 0x128c1af8b150d8a 0x225c2c980811122) (w 0x3af444f861112ea 0x223c0168875112a 0x2274004889300e2 0x147c03440c9804e)) (q (w 0x198428b88a10fa2 0x2c5444e88971976 0x22440168975004e 0x32422786bf0102) (w 0x223c004889301aa 0x35406486b100e2 0x1c444780091126 0x1640bc858680d3)))) (q (q (q (w 0x3af444f8975112e 0x223c2518027113a 0x1a420b83a300e2 0x3260048893005a) (w 0x22840dc82bf1abd 0x324281883700b2 0x225c37488891132 0x244498ebd113e)) (q (w 0xb44ba8027113a 0x2044488071111e 0x1d62004c0690746 0x9e5328aa7065a) (w 0x20b2016c2231679 0x378202cc84d01ae 0x1fba034c85b1b5e 0x392a038cdd701d6))) (q (q (w 0x297c0168035008a 0x71c04d80a10956 0x1ab41f187ef0262 0xa2c07580fb0d46) (w 0x2aa45828dd7051a 0x1165988a5e806b 0x1c63bb8cfd00e1 0x2084401803510b5)) (q (w 0x62c0c6818107f2 0x137c22c85770aea 0x23da01ac8f51082 0x3ec01b8a990b5e) (w 0x29410f80b7013e 0xb1416482e10442 0x137c47f8aa914be 0x21041bb842706f6)))))) (q (q (q (q (q (w 0x21c55482c7008a 0x57447a807111c6 0xb8a01bca550976 0x2aa412f8431008a) (w 0x348a01bc037010e 0x1d54481804584b6 0x87c0a388e309ba 0x27ac3af88f5032e)) (q (w 0x206374850080e3 0x22043cab90011 0xb24004409b94be 0x2861da8a48813f) (w 0x297c134816f1875 0xa340dd81c10dc6 0x125c5a640c98056 0x2cd445182828197))) (q (q (w 0x137c47840d18dc6 0x35e20589d881ab 0x36648080c311e1 0xf1a088c5590595) (w 0x2552089c10301e2 0x23ba06dc6d701b6 0xf8208cc02b0392 0x4763888559027e)) (q (w 0xf1a08fc5590c69 0x4de6678d0309da 0x4da09dc0cd12a9 0x22c3d241378942) (w 0x50e17b84cc827f 0xf1a0a7c26f078d 0x12842768af30282 0x5766e083c682ab)))) (q (q (q (w 0x23fc08c876103dd 0x23fa09bcb05026e 0x2c64500416d9792 0x3704608812c82eb) (w 0x4ec43f4179894e 0x1b2c08c8935121a 0x5e447781370012 0x24d209bc15511fe)) (q (w 0x29c473941198232 0xa64004828b14be 0x4dc416828d13a2 0x23bc0ba8000826f) (w 0x99c13e83110f4a 0x5ec1fa81768277 0x4de09b88dc82f7 0x23bc1348b5708c1))) (q (q (w 0x1104180803d1976 0xe044af86790d0e 0x323420b854d0fee 0x24d43628abd018a) (w 0x1274041811b1d7a 0x17cc48b403d8dfa 0x2c0bc88ee818b 0xf1a0bcc15511fe)) (q (w 0xa3413481c101e6 0x2c47786e313a2 0xcb4166416d82da 0x1d2c01e8bf7088a) (w 0x16428888ad09d2 0x24dc0f68295109a 0x1f437e86e90b26 0x23bc49189191402))))) (q (q (q (q (w 0x352c06287a511fe 0x5b400980830276 0x5e441682990012 0x4dc75e89350d8a) (w 0x18da009c8dd1186 0x353c012853b09ee 0x10b43af825b0bf6 0xa341098648804b)) (q (w 0xa4201ec6fd1792 0xacc01c40598f36 0x3af424e8024826f 0x1bac37488f8804b) (w 0x207c00588208277 0x5e61a3897c82db 0x6162c684bf0b1d 0x63e481800b11e5))) (q (q (w 0x68e420800b107d 0x6e662c800b1179 0x127456083af16c5 0x162c33241bf8dfa) (w 0x1cb431685ef0d0a 0x255c01e81f704ae 0xe64216875f1d7a 0x23e400588e8807b)) (q (w 0x7366058008838f 0x4a0eac2991039 0x2f2400441ef8f0e 0x84e1598a8c83e3) (w 0xecc202816b07cd 0x14c45848c350aee 0x1b2450282110e02 0x2210ac4dd0dce)))) (q (q (q (w 0x182441e42198516 0xaac4708b0309ca 0x237c3c9825b05c6 0x7bc469801319ba) (w 0x8be63380088443 0x123a123c1970011 0x50c645424d9d36 0x2b5c3bd8c768287)) (q (w 0x2c0c51182b5055e 0x23dc2c985d70af6 0x1c0437388ab11f2 0x2f2429685230a52) (w 0x62c2fd8b190286 0x4c53785290716 0x21020c5c0090442 0x96c5e482e3058e))) (q (q (w 0xb8a12bc0130a52 0x21240594263858e 0x2ce43180b284fb 0x98c640865f0515) (w 0x2cc004827d058e 0x4c0c582570482 0x274413440b38012 0x98c41f86e31912)) (q (w 0x1374272825b1372 0x2ce00980090166 0x126462d8c8908e1 0x1d420c5c6e3089a) (w 0x32406c424180ee 0x2cc5e480c99202 0x87c41740b38012 0x98e58c8a1884af)))))))) (q (q (q (q (q (w 0x4134cbc91041 0x244088c67103e 0x9f4645826284fb 0x98e0048811058e) (w 0x101213ec52904d1 0xabc0b88a050766 0x1c043628b03056a 0x9f4134817189ca)) (q (w 0x14004882904c6 0x13944cc887e84c7 0x97c691426989ba 0xa56022801284fb) (w 0x13742728ca104d1 0xa2c3518295099e 0x88400482631792 0x139441f426383de))) (q (q (w 0x98c12b426989ba 0x21c2059c0090166 0x265212bc16f0482 0x239400085d30286) (w 0x1bf437d88f504ae 0xa2a12bc94f0516 0x2cc4a78257155a 0x2411081ef0026)) (q (w 0x25343718a4c8167 0x50c569422191e6 0x240a0a1cb190ba6 0x8840a180011792) (w 0x240598b05129e 0x2ce0098009032e 0x23d20a1ccdd0025 0xf0c00d41979346)))) (q (q (q (w 0xf041f484348443 0x61434b858e84af 0x1360268340830b 0x98e0e48eab0185) (w 0xec2145c4e50e49 0x34214ac6110d9a 0x39946d640d18356 0xa865da80088537)) (q (w 0xe7a15dc44f147d 0xb1621184171b56 0xb2600d801907a5 0x64c52582ab1625) (w 0x178c18386d319be 0x19642af8a088327 0xb362b3880a8597 0xb2216fc019073d))) (q (q (w 0x2c7c170c4f90a16 0x886138822085d3 0xcd2179c4230591 0x114416242f78f32) (w 0xc7426488750712 0xa163768284860b 0x4aa163c2c70011 0x22095c6110c2e)) (q (w 0x126422b41db83b6 0x2ea400443118a1a 0x137410a8b028653 0xf5c1f389ac842b) (w 0xecc10882dd02d6 0x24f453b85770aea 0x2c5c26e8701140a 0x5ae37385310d92))))) (q (q (q (q (w 0x22082c1050011 0x9ac00440f781ee 0x9ae3528b7e8423 0xcd63218bfb0ce5) (w 0x33a19ec5db0fa1 0x22067c9b30eae 0x3fc00442898512 0xa0e141800881ff)) (q (w 0x22084c2730211 0x9cc08641018202 0x3be0778008821b 0x22075c0eb0011) (w 0x3ec00440f381e6 0x41e083800881f7 0x221a0c6dd0011 0x1b8400443438dc6))) (q (q (w 0x6a60d48008868b 0xb62133c2670011 0x6ac00442d984e6 0x6d613981b48357) (w 0x221a3ca4d0011 0x2c14004435b9456 0xdde1398b6c86c3 0x221bdcc1b0011)) (q (w 0x270c00443919842 0xe7e2ea80088727 0x221d5c95b0011 0x283c00443af92d6) (w 0xed63e580088763 0x2219fc33f0011 0xdc400443c197b2 0x51e0a3800886e3)))) (q (q (q (w 0x221e1cc870011 0x9cc68643d39922 0xf8e74f800887ab 0x48216ac2d50011) (w 0x7b4004412184e6 0xf9e34a800883db 0x221f4c7a50011 0x9cc51d43f59d8a)) (q (w 0x108e6458008880b 0x22217caf70011 0x3a640044435967e 0x112e24980088873) (w 0x22132c2650011 0x289c0044457897a 0x1196139876c88c3 0x220d9c1b30011))) (q (q (w 0x302400442338466 0x11c63e4800888d3 0x220b7c16f0011 0x9cc1ef447f9632) (w 0x5e139801687bf 0x22139c4ad0011 0x13f400444858976 0x87e10f8008890f)) (w 0x22197c32f0011 0x35806a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,6980034645),(1,4949482416688577839797037869613064),(2,548888),(3,628947897750361596845895303334),(4,1474612),(5,15100207189),(6,140204511707358),(7,468425493705203782),(9,16107044936),(10,119860593524869),(11,702645114753835061),(12,119860593524871),(13,119860593524883),(14,702641815212294172),(15,16510755045),(18,1085491219684466821),(19,4990022472859685856490352504545300),(21,16980287575),(22,130302598029444),(26,67707741807496006159999028),(27,64684947755739246083842134),(28,69827377856572),(30,1085491219684499657),(31,16980598956),(34,132499674996828),(38,3136266277243238670357),(41,1135039062928752745),(43,113260906021007),(44,140753999110332),(47,5111761501465224958596606862622853),(49,1148557009375371469),(50,8449568166842707026055),(52,76774685463614573492477981),(53,436892599463444511),(54,140202833731759),(56,1085485170088419414),(62,1148549861476065481),(64,117659891851350),(67,17114734644),(77,12685000756),(78,20937612818534210775861838628795260994),(79,16980090932),(80,563017031415865413),(86,14647097636781151133702),(89,7516782644),(90,508960090381082641),(96,1148557009711145182),(97,138546787311701),(98,15503794312),(100,138552827879548),(101,1153045214363574485),(103,9408852906269715587225),(104,8560320693827207135413),(106,9298113844446847803421),(107,4612194978517903646793),(108,138552828133500),(109,4612122915425703338009),(110,15503794329),(111,76472675441738631336927380),(114,123708548259975),(115,8449599694788474675347),(117,84122639949876),(119,86321663205428),(121,117107988783156),(123,86321931657268),(125,84122639835188),(127,117108257234996),(128,86321663090740),(130,117108525670452),(131,117107988668468),(132,5756068780064155664437),(134,7822122130718134927413),(135,9003096602489420095689),(136,1153061708849963223),(137,1080981019094589574),(138,1080922741421121609),(139,2515281262251981731506388558430236),(140,131949717749847),(142,631415919036265033522105000068),(143,1148553159608303831),(144,5829855721168379822101),(145,17114833103),(147,1139532216055480416),(149,6571810230749138825169523169632326),(155,572025879400980509),(157,15436791927),(159,125907571744921),(160,1761427),(161,16979460168),(162,140204712845519),(163,123159597752372),(164,3837377681477190885412),(165,66498963570875804693971084),(167,131953408917636),(168,80273342496881),(169,1080990364607520792),(170,131955825385625),(173,113260302033030),(174,8855410043411284246660),(175,563012082741321796),(176,990910679573102740),(177,5172633493303925987132044978290736),(178,1148557009375387837),(181,38388006936217796204838943),(182,1013427578130858008),(183,117110606028852),(184,2576175536713696800434196635353117),(185,123709488275615),(186,131956697636969),(188,72846304040972138896236740),(189,13892837530),(190,807168341448901064183173947460),(193,1108007568553853107),(194,633893310161398325464683184152),(196,132506655047880),(197,8117535783463566090268),(199,1144038014773264510),(200,572010485164662857),(201,6678284366765464657993),(202,684627416702812213),(203,139103255052384),(204,56631627399206),(208,140203706269862),(209,1013427578130890780),(212,11074052148),(213,15369281588),(215,67625804152854),(217,8560320698774203703348),(218,1026915284114505781),(220,8302016735550037934284),(222,711654512695975969),(223,1013428127350202515),(226,1044962122311327879),(227,1035951623716372582),(228,16979255381),(229,1044962122311213191),(230,140203907596340),(232,1892530),(233,103365301444756),(234,109961363914805),(236,262470492295739760873408970758),(237,118761551241268),(238,1416267480067650652310865052586768851905495086),(239,779206857906569349),(243,1044961019443609733),(246,16510328884),(247,15100411976),(248,1761332),(249,73752444949314405024342149),(250,118211795460249),(252,9003024534998502449353),(253,508963938873499696),(255,122060220833945),(256,1012666085185398941849200246788),(257,12483674284),(258,950370032562618505),(259,468430991934496847),(260,2150158270771006118243477641109550),(261,972895726811005060),(263,4132561611055247695909),(264,12013690932),(265,4612100396325907177492),(266,4686035998007666163743),(267,1035950524204638342),(268,2015284),(270,118761685328007),(271,138548733771828),(272,74357940935334443680751763),(276,1441949),(278,122060220809414),(279,14295474228),(281,1139536613296111668),(282,4612190471619271630920),(283,14899601567),(285,131957436235919),(287,95043462300521792335104144953062281013415431809548320),(288,16174882951),(291,16980516916),(294,609133602681357484709825388564),(299,8855513638850856026253),(304,10469818396),(305,53332153114644),(306,87421711712308),(307,1466420),(308,954848891298914397),(309,1130533264211607716),(313,1013430326977044532),(315,38387896309805347112812591),(317,132506520682669),(318,1085447233313153116),(320,37782326446705681499455508),(321,103365100077108),(322,38388006931717495716503634),(323,563003285440184340),(324,1098976176620339252),(325,4612208495364300832797),(326,166),(330,4612194982366664163396),(333,10597091255186772397815503801025967503148705071150),(336,56823350899569048402034740),(337,7342335626572550955046),(338,17114603739),(339,68726724976693),(340,1126003272882421914),(347,1044962115666583639),(348,17047404663),(349,9002997515050206601364),(350,1148557009979424983),(351,314474553264290113420328976413),(352,7896021699202881994838),(353,123705259687989),(354,8302016733900569125010),(355,12684861492),(356,131956026753228),(357,77380661434359820211380431),(358,8855337954478413062225),(360,563013731270418492),(361,16979828881),(362,139098758258740),(363,1842008532686258180),(364,9298010295745312423989),(367,981900731069595794),(368,1139542661952872654),(372,77078356151944172898263246),(375,80273342496835),(377,8855450585157538005193),(378,2211045120614873819911350741155844),(379,2150183033198864486649485104529412),(380,108311694327940),(381,109411205955716),(382,116008275722372),(383,124804368744580),(386,574473397533615128922316939400),(388,9445818459157327061168),(389,131954012717072),(392,7933059331129169125523),(393,314473646569911890550188687407),(394,563009333828001883),(397,74357830281905344559399084),(399,21104030026468258290026874974685863966),(401,8449622214436684669076),(403,1035937875927834652),(404,1098981675117879348),(405,564567459035597412695129923720),(407,4612140928723895877661),(410,38387896309805346844180527),(414,572019281996005463),(415,968391031362986036),(416,16980549684),(417,16443416628),(418,16443547700),(419,134153036398644),(420,42540184500301860198256344425569435672),(423,74357940935342691024519315),(427,77078245480472634164043910),(428,1035941177416278150),(429,139098758094900),(430,1035945575865442438),(432,2089012),(433,1144052859925168285),(434,3984965150914137202761),(435,1144053404110143504),(440,66498779337646440899985460),(443,1135011021691519029),(444,1139513522008613011),(445,16979755060),(451,1148539965200310473),(453,876630),(454,14429765779),(455,170161456540412081538814588936055421517896),(456,16979886132),(457,134153036267572),(458,11812585629),(459,15053020595190753755202),(461,112709740839044),(462,2072721),(463,8412688192242478899252),(464,113809252466820),(466,1144040762612105321),(467,120406322233476),(468,563003284902903825),(469,7969952822025367101492),(471,140204712886324),(472,139102516355124),(473,4612235521360111845453),(474,689132665597231156),(477,91816133959750),(480,16979959860),(481,4612140932572992053300),(482,1148555359436914863),(483,131951194325124),(485,71335183677961896652873934),(486,138554573168781),(487,17614238573113873849913672600012554271),(489,959376132037197876),(490,954848892909838389),(491,69827377635407),(492,2150170653798176453410861072367660),(493,9408924972660920287408),(494,38387453479846891496267846),(495,604180935829842289423585173557),(496,968384434159108228),(497,4612140935321771122740),(499,1031422181740060724),(500,125907571376180),(506,17114652724),(507,140202162643103),(510,77077544414117043620905126),(511,118761551241363),(512,945858736420978835),(514,702645110458195989),(519,572019281996062765),(521,126457663258823),(522,20771459326487225480858085001590751248),(525,117111478493317),(526,436899746289016849),(527,906210194052755325548975734854),(528,17114710111),(529,15369470004),(533,75566940564456010818404530),(535,17114603572),(537,20771337609746077662833545067477958688),(538,16175079476),(540,9003019995657095512092),(541,9076766438458326548575),(542,6571810230749138735093132105924657),(543,572019281996062790),(549,135802303709236),(555,74659729681894429093560372),(558,436895898267099168),(560,139098758209588),(561,50583239688212),(562,7379400237759766896661),(563,1135033563357347945),(564,8117540287063797563444),(565,963854442695827542),(567,1135033565236396137),(568,972894630654926900),(569,9003002018649833971859),(571,9445881522748330311893),(573,572019281996046430),(575,1892404),(576,139103657705574),(577,9372080965826292457557),(578,959377231817351220),(579,14429765684),(581,135256306753765),(582,122060287959238),(599,1351817),(604,522469789684899860),(608,508960090045538321),(610,287234129043011769866463117318),(611,8302007727800288780421),(612,1031448024424554697),(613,1035937875659399192),(618,4685981958661636546633),(620,257522661627167865631523676169),(634,31435797989179145870147613),(642,972894628037730440),(644,12483657775),(648,38388006981257641843245101),(650,2150158272584468679683760567369732),(654,11419241678047903074185350767632374893690214514692),(665,572013783632502857),(666,2097201),(672,2150173131189928875084353894891550),(673,563003284903239712),(674,2555846082063747991168796903096350),(675,77078024051996352979517612),(676,2089107),(692,140204511707231),(704,4169401060405856100425),(706,633902378359595187678180131004),(714,5704802357),(716,15436906723),(721,8560262142083443753095),(727,1062977070777794724),(730,1085487370991116421),(739,1076488417469587590),(742,436899746758778905),(750,4169428079254102941764),(757,1040457422299799716),(770,1112516666678870180),(773,68725584339004),(774,4612235521360380002349),(784,307042076661112988414421516332),(789,9076883578784056991945),(793,3837377671030823395333),(800,572025879736918108),(804,16510206124),(807,15503909042),(808,77380661434359820815483054),(814,9445872513899338244253),(816,1080995317645164718),(818,1144045712428351662),(827,140202765844576),(832,609136020865042665327647940745),(837,68726725247036),(838,54432000286740),(839,604181237950323944081884602404),(841,5192928282312656529338502087033004),(851,1022438075987951764),(874,140203907596460),(915,131956832010345),(927,995412629462950021),(928,5756068766866458976280),(951,4686036006804833181781),(952,86321931550853),(958,116558433779765),(960,3350811),(963,1974497),(965,117657945423925),(969,2089201),(970,3350823),(971,4685981958111478079561),(972,14352044320389790793794),(974,1819512527466643500),(976,3350833),(986,3252549),(989,2007206),(991,3252551),(992,9371648620261259255829),(993,14942340130748496445506),(995,14610298737421724516418),(998,80273342496875),(999,2097309),(1002,572019281592836113),(1004,1026900988382969956),(1005,900800198816596040),(1006,954843394345042004),(1010,1134987379439861884),(1011,1143994578694602878),(1015,963850593599782998),(1016,1035908187637710950),(1019,9076811512392852299977),(1022,657604719426961424),(1034,1031445275377049801),(1036,1031441426146336915),(1037,684627416702812184),(1045,279808000370424893023302664236),(1066,9445818456959042101453),(1068,8228216247351033626654),(1074,563013732343971899),(1079,8892362091552025682056),(1080,1008886589873487968),(1081,60480052568102),(1082,8449622216635707965641),(1083,1153045214095073481),(1088,15053034108739421585474),(1091,572025879535558743),(1101,17181941905),(1106,309519165997544756919897989124),(1107,5132024103121295533908185363021988),(1112,563017031214735420),(1114,127558852821190),(1117,1080995317645164711),(1123,110511455936645),(1124,1153045214430691535),(1125,140197934104600),(1130,126459139653737),(1177,10537345157),(1190,139649050722388),(1193,563003286043729937),(1195,16175079581),(1196,572025879938170940),(1200,4353927054535982620742),(1204,8486470664937689784454),(1206,1148541614937571544),(1207,977365238222061640),(1209,508967237945262128),(1210,231),(1211,999894786331893917),(1212,2089138),(1213,9003074083391570256068),(1215,1761458),(1217,572025880072536158),(1222,37783470270965980770877486),(1223,572025878662783005),(1224,1958063),(1226,1035953273654026336),(1227,69827377872958),(1228,689132662241525788),(1233,139103254085719),(1234,7379386762146062336052),(1237,8855126288044705611828),(1238,262470492037476332793191841836),(1241,1148541614467711129),(1244,135),(1247,2015379),(1252,7969952819276588228755),(1253,1080989265095893016),(1254,968391028141875336),(1255,522468140014272531),(1256,175),(1257,9297843613625530097688),(1258,132506721747080),(1263,1728678),(1265,17114218662),(1267,2072765),(1271,9371648620262064889941),(1272,14429864102),(1273,132506721763464),(1275,69827377872990),(1276,4612235521360111509533),(1277,563012082607030332),(1279,7969952819276588228756),(1280,131956832239721),(1282,69827377856604),(1283,8560320698775009566884),(1285,563017029805056045),(1286,623995533130310267332200071364),(1288,9002970490152766570589),(1289,11990861078954968186946),(1290,563007134804353069),(1292,1035953268822188056),(1293,1139531116677685405),(1294,495452590638293065),(1295,9335097462319832735908),(1300,2089132),(1302,572010484829167686),(1303,30225949719762040749342724),(1304,436895898602479645),(1305,508960090381426720),(1306,140204578291884),(1312,792702262082175068),(1313,508963937866604583),(1315,572024229798355023),(1321,114358941221000),(1322,1540241),(1323,563003285440069692),(1325,4169432588350818664516),(1328,68725651431484),(1329,1148553160882610271),(1331,900799097895395409),(1334,436900846605959197),(1338,1044962122512638085),(1339,68727664771132),(1340,563017031214735452),(1341,609136020865056176127402901638),(1342,896314743211597958),(1343,8449599696438547423365),(1345,117108659953811),(1348,594278926303840326245927731336),(1350,563000536660934676),(1351,2089137),(1352,572010485164269597),(1354,262473817100029646078455365636),(1357,5172633493308353737199370406264966),(1359,17114603693),(1360,9445818464106941358256),(1362,4353927054535982473286),(1367,17114652850),(1370,20605326119329653072614739004164243522),(1374,9076811514592278274246),(1375,1108004270018969747),(1376,118761685827731),(1377,140204511600855),(1379,12685000861),(1381,4353927054535982620710),(1382,227),(1384,135253286338695),(1387,314470321470415540720478142508),(1394,9445818456959042117839),(1395,9445746396066469306525),(1397,4538430527368699109414),(1399,124809201172684),(1401,14496768133),(1402,4169432575156343152648),(1404,138553766846531),(1405,15503605935),(1406,17114833134),(1407,463926292795432998),(1409,69827377725500),(1411,6612357717889013334045957464637512),(1412,69827377741886),(1413,508967238280806473),(1419,572022030170808351),(1422,9445872460014408704024),(1424,8855473099851636269140),(1425,70126147164368727669645445),(1426,69521056619354309393874973),(1428,562996688168656916),(1429,51682885672982),(1430,463922444504809545),(1431,572025879736934494),(1435,1135030266232430748),(1436,122059683520657),(1441,15503605895),(1442,35667370430758768689618982),(1445,1153061709118619759),(1447,1148541614534877394),(1448,39),(1456,1044962116941955204),(1457,981902929958609095),(1458,1122439),(1459,16980091054),(1461,562996688168853533),(1463,2089213),(1464,1153061708850118822),(1467,72846230253987597116801177),(1469,8449622216635707891860),(1470,2056438),(1472,211),(1473,563003286043746333),(1478,1080989269122424916),(1481,9408947481311798935711),(1482,77380144799411771899838671),(1484,348491185633614272747359012979740235178194),(1494,4612172464368527310884),(1496,4169432588350818648072),(1499,5172623582530499508263138301018150),(1502,123314603042287727034376258),(1506,8265100695865148883040),(1509,572010485097603104),(1515,9408812373322977894601),(1519,17114833118),(1522,72846340952470835795624072),(1523,123314344747336099095494722),(1524,76473450452711899523522708),(1525,563003285440167968),(1526,572025879736918076),(1527,37783101295547713162223652),(1530,563013731270230075),(1531,563013731270221853),(1532,1148555359906676951),(1533,572024230804594735),(1535,1148557009576886460),(1536,2089185),(1543,563013731270139949),(1545,4353900032388327940143),(1548,132504641388697),(1554,141295700902000),(1555,139648178307125),(1557,9003002018100078477460),(1558,72846340826363998915141768),(1562,572022030170824763),(1563,3837359656632179630088),(1569,572022031244574779),(1570,5111771402567281864138860839272596),(1574,463918595274121235),(1575,2271899778577775274351287710793772),(1576,2271899778577775274351287710793789),(1580,981902380337037398),(1581,972895731106521223),(1582,1108007568553976006),(1585,140203907670193),(1588,77380144857966263972503728),(1593,563003286043754525),(1595,119688342092277903713206338),(1596,4612194982366664065072),(1599,4353900032388126728239),(1600,16174760113),(1607,35062833733974060490694733),(1612,1040453574210543748),(1615,8486213912474090856478),(1617,9445881521099734130863),(1619,4612154448320548937801),(1620,5756068777312087449624),(1626,10847149426239775031335),(1627,118761685459079),(1630,1148538315999994054),(1631,77078097884011393944461510),(1632,454914145603756037),(1643,6161784539901053427806),(1644,123155503644725),(1646,2072817),(1650,17114603677),(1651,38387748713329811161538633),(1654,572025878662602781),(1656,508960090515644448),(1660,508960090381033489),(1663,4353940564784773193801),(1664,1004356048922083357),(1666,139645896450142),(1668,4685941425714831745097),(1673,2015477),(1677,4685981954811332124701),(1679,122056462278803),(1680,1441853),(1681,96765547094108),(1682,103912372674652),(1685,508960090515800137),(1687,86321931624581),(1688,1108004270019092678),(1689,35063018201414797586178116),(1692,17181155473),(1696,572019282063188062),(1697,16979984558),(1699,12617990289),(1704,454914145604149268),(1708,436899746758762513),(1709,9003002018649834406021),(1714,8117540287063193264261),(1718,14295834777),(1721,140754468872349),(1722,8449581680390569533588),(1723,14497161369),(1728,1108004270019068111),(1729,10268868753),(1730,9002984002601856114836),(1734,1139528917520589001),(1736,72846340893922941463986312),(1738,572025879736934462),(1739,1031441426616492185),(1743,563003284634443793),(1747,140754602827983),(1751,1144031963700273247),(1762,14496768009),(1765,117111478493332),(1768,436900845800644625),(1769,572004986935042073),(1771,8265105231900637823121),(1778,1031442526463664276),(1779,9298059812248247607377),(1784,3910970977696532979718),(1786,4169459613798484222000),(1787,1008926177124515936),(1793,8449599694789079015572),(1798,16510312614),(1801,122060287959187),(1803,17047535735),(1804,9445746396616157954201),(1808,38387896309805347112812623),(1814,990909029500002437),(1815,66498890031625530464845957),(1826,1144000627283763326),(1831,140754603163870),(1832,1013427024415490181),(1836,117108525703304),(1846,32038674276312695781498884),(1848,123709353566356),(1851,1035941177416278183),(1861,563013732344258651),(1865,572010485164728400),(1872,572013784035156041),(1876,508967238012370989),(1881,37783433390990833404936269),(1884,9408924972660920434886),(1886,2072801)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2719864 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22040c0810011 0x1c400442c18582 0xde01b800880e3 0x22064c0c90011) (w 0x5d4004418b8316 0x346068800882eb 0x2209fc13f0011 0x127c08f40098326)) (q (w 0x4ec1fa82b8823f 0xfd669284228327 0x23da23fc47f11f1 0xfd647f83f50c82) (w 0x11fc2c9863b160d 0x388400487c70f7e 0x108c47b81750c22 0x135c27381a3058e))) (q (q (w 0x23fc38083f509d2 0x10bc21a8193031e 0x36447188ab11f6 0x37446841939d7a) (w 0x23fc2ed85e711f2 0x3760c9878b0f0e 0x68c56380e903a5 0x6dc2df869f16d6)) (q (w 0x18ec4dc828d0fde 0x3644e8897511f2 0x3740c7878b1d7a 0x37647182b90326) (w 0x3340e9c4e90425 0x1fc49981290346 0x3af406c878b01ba 0x23fa06ec8e30326)))) (q (q (q (w 0xb6206ec0dd0f0e 0xb9c17583770d26 0x339454f86f70f26 0x3af40c980dd0eae) (w 0x64e581890281bb 0x68e27d850d0591 0x3a2c14e8bfb0411 0x265c01c8e210ce2)) (q (w 0x1b143738eb31306 0xb740ee42098e02 0x14dc29f854105b6 0x4c4076846a83bb) (w 0x23d406e84a5025a 0xae620b82f28427 0x317216cc69115d5 0x12645eb42db8dea))) (q (q (w 0xbc17d42dd889a 0x1144162837f002e 0x21d418e830516f6 0x335c48942c58992) (w 0x280409b8611052e 0x1bf41af81ef007a 0x1aac18b8469102a 0x384c28f844d03f2)) (q (w 0x1bf424e8abf0696 0x249421f81ee807b 0x20541af803d1236 0x2afc1a5832d1b1a) (w 0xa4a01ec6fd093a 0xf448e89270776 0x1a9456186ab102a 0xd2c196844d03f2))))) (q (q (q (q (w 0xf637e849d157e 0x175c31d86110411 0x2114423885103de 0xd2c01e8839109e) (w 0x20541af8311157e 0x363423c838b0dfa 0x7e43528ac3093a 0xa64408403d889a)) (q (w 0x7bc0a884c71c5a 0x113462d818b06be 0x2b0c613418b893a 0x38b46ad833f0d4a) (w 0x316c1af81ef02a2 0xae20fcc49d089a 0x82624e8e2f157a 0xcb41a5843f1249))) (q (q (w 0x246c0f780250412 0x1bf440a835f0fca 0x3af424e844d18b6 0x7746ca402583f2) (w 0x22cc42f8913165e 0xd2c09b86110c2e 0x199c0a88209067e 0x11641af856d03de)) (q (w 0x316c37e8173102a 0x11e41c5849d089a 0x9601281f90316 0x96012803d037d) (w 0xf601284ff037d 0xb2409bc6fd0fed 0x9427f84f3089a 0x4de226813682e7)))) (q (q (q (w 0xbec17c85fb06fd 0x10b409b8019002a 0x13cc27f803d02e6 0xaa2012c49d004a) (w 0xca41e380c7007e 0x99c1c983c11372 0xf6123809f0682 0xa545fb80291cd9)) (q (w 0x20ba014c611175a 0x724061403f8532 0x31e28e82948187 0x2322038c07111fd) (w 0x4de1cc83a30a36 0x153c4d983bd12d9 0x18942fa85aa82e7 0x3a41cd418b8632))) (q (q (w 0x6ac2d741bf81ea 0x37447a41dd8bf2 0x31620fcc45909ba 0x9cc252832300da) (w 0xf1447c406d81fe 0x26342ba8cff0a3e 0x1a6434588ff0816 0x234453b80870dfe)) (q (w 0x13940ed84a70102 0x1b4420890111ea 0x26c163809f044a 0x1b7c1c988ab0556) (w 0x1b7c1c9406d81fe 0x39c447a408181fe 0x1b407f819309ca 0x240416388410556)))))) (q (q (q (q (q (w 0xe22036c081013e 0x240a040c5f50b6a 0x238c26f83611522 0x216c03680dd11ea) (w 0x1bc09884ab006e 0x375c07b82c11082 0x1c82037c06d01ba 0x24043808a0518a2)) (q (w 0x104420488ff048e 0x63429685230af6 0x23ec420803509be 0x240c47a86c91156) (w 0x166c13383e712f2 0x200c03680dd11c6 0x1e4c47f406d80de 0x21e37f89f880df))) (q (q (w 0x1020c9c2b30515 0x6c60d885b30446 0xb7a0edc3bd0a31 0x25ec1c283bf07ca) (w 0x129c18e86df0bf2 0x2064102844f0d76 0x10446ac42059b2e 0x7cc40c815c8413)) (q (w 0x57610286df094e 0x17d41c2805b1831 0xc74253807502ba 0x88e045838480eb) (w 0x5742fa807505f6 0x2064253820503e6 0xf2a03ac31d0dbe 0x57628c8aef0c46)))) (q (q (q (w 0x1d414c8ca90af5 0xfe4216843119b2 0x17d403a831d06fe 0x1bec21541f3899e) (w 0x113c2618d7514fa 0xd742f5810f0a32 0x1b7c23c802b166e 0x422087c56d03e6)) (q (w 0xec3c584bf1c26 0x62c6ba86230a32 0x1abc35886050b56 0x17d403a831d0dbe) (w 0x43e087801f0ada 0x43c102c07519b1 0x10b410b858c844b 0xbec00d81790ebe))) (q (q (w 0x21bc26484ff0106 0x5e60f9831d044a 0x43c0bc80250409 0x62c4378518821f) (w 0x35d45f486bb00ee 0x1b7c087801707be 0x42200bc075063a 0x58435d84511646)) (q (w 0xc7436f801708da 0x6200bc5f500ea 0x62c084c0771b22 0x11cc35d844f05fa) (w 0xc7436f846d14fe 0x192087c0170bea 0x114416f82fd0832 0x35d4078819480cb))))) (q (q (q (q (w 0x13ec084807500ca 0x17d400b810f0a1a 0x20c0404161863a 0x5c08784fb02c2) (w 0x6cc1d04017863a 0xaec35d82df0212 0x1b7c08289ff1aea 0xc7400b84710bea)) (q (w 0x11a4216815c8103 0xe6c1d082fd06fe 0x5c23885f505f6 0x168a040c081063a) (w 0xeaa084c109084a 0x202087c1b30d76 0x5c087831d0212 0x19fc0f440818bea))) (q (q (w 0x168c02a805b03ba 0x204238810f074e 0x15618e85f5002e 0xe9c02a80770709) (w 0x5c238810f0102 0xbb200bc31d0bea 0xe4155867d0cfe 0x26e41d340558c1e)) (q (w 0x204427d86a701e2 0x16ac577898f0532 0x17d403a86df00aa 0x6ac18e8419084a) (w 0x1bdc2454055835a 0x1544a6805b8dbe 0xdf42fa8be508b2 0xfa202ac017063a)))) (q (q (q (w 0xdf441780818532 0x15603a801700aa 0x154015878b0465 0x5c24c837d00ea) (w 0x208c1be808080ab 0x5c251805500ea 0x5c251820480ab 0x18140f680d08103)) (q (w 0x17d418e80810356 0x1d541844081802e 0x113c03240d184b6 0x42625f86d480cb) (w 0x4243aa80d10691 0x9ec2fa80750e6e 0x20c2068c25b063a 0x20bc12d80d11a46))) (q (q (w 0x126403a88210056 0x34614c84cf002e 0x2ca084c6c50e39 0x344087c35f0cce) (w 0x5763aa8ca281a3 0xc6c0e5822116c1 0x20420b0c6fb0c56 0x32a20bcc82f18e6)) (q (w 0xfc414c81790172 0x1e2c294837506ba 0x2e425783828173 0x15403a80f1005a) (w 0x253431180170932 0x584040845900b6 0xec18e85ab0c4e 0x1b7c2fa818b140e))))))) (q (q (q (q (q (q (w 0x281c01d8075032a 0x7a00bc2410bea 0x19200bc0170d5e 0x380c503818b035a) (w 0xc7436f80170d4e 0x5e08780d10bea 0xf1a00fc529165d 0x5c6f2833f01e6)) (q (w 0xce4552847c805b 0x5c202ac5270c7a 0x12416b405b8a52 0x1962988b168093) (w 0x2c2a027c04f1be1 0x290c16c40818816 0x2e631d86ed066a 0x1bb45fd822705b1))) (q (q (w 0x3c602184c481a3 0x43e37e84550929 0x2b636b80ad0989 0x30c3678443071d) (w 0x1bb431d823e82c3 0x62e31782c882f3 0xf5c322853907b9 0x207c06b881c8367)) (q (w 0x10cc03583ce83bb 0x8162ec836483e7 0xdbc1b480210091 0x12651a81628043) (w 0x208c11e824b04aa 0x58e4168ce505c6 0x35613480d5109d 0x240a10bc2a70f39)))) (q (q (q (w 0x2faa110c8f30392 0x15c0bb4225831a 0x724401405782f6 0x178403841779002) (w 0x2ca038c06d11ee 0x23dc1f181f90c82 0xd84481417b80da 0x5ec0a388e28393)) (q (w 0x238a0a3c56d0392 0x346c03488d1090a 0x216c3ea88030e6e 0x51c480824711fe) (w 0xb5442040698392 0x51c480806902f7 0x1a407b826480d3 0x89e1d888e280d3))) (q (q (w 0x24042b68069006a 0xec44804069828e 0x13d44714233828e 0x1c401b88d10466) (w 0x1a46d7806d11ee 0xde0cd81c90e6e 0x6342bd84df044d 0x23fc01b88030822)) (q (w 0xde0a38901048e 0x137c54a830f0541 0x3fc16088e30086 0x23ec01b8283019a) (w 0x27c03688f700e2 0x1a429681471202 0x51c480817b0392 0xd3469840378426))))) (q (q (q (q (w 0xde0f8803680d3 0x27c1d783c917fd 0x367c428406d8682 0x23ba038c8e1101e) (w 0x102c42c880104fa 0x15dc2ba8181031a 0x299c166409f8a3e 0x5ee123821e828f)) (q (w 0x72646784df1079 0x23cc4778b211be9 0x8662258218844f 0x26a119c35f0165) (w 0x339a10cc21913a2 0x23bc47989a50e4e 0x3fc21a836101ca 0x2c1da86f10b6e))) (q (q (w 0x2072c219006e 0x8cc01b823f8bb6 0xafc1b088f2848f 0x23ac01e88e7043e) (w 0x4fc11982471332 0x46c10c80ff000a 0x5ea01ec0370de2 0x1e5c29489ab02e2)) (q (w 0x46c002836111e6 0xf44d288eb1332 0x39410c80ff11ca 0xe9400040e5806e) (w 0x1cc0d589d4827f 0x42e9872711aa 0x3ac07d80370fb6 0x39401e85b70432)))) (q (q (q (w 0xdc07280010bbe 0x98c5948842807b 0x30c10c80f7019a 0xde01b800b0886) (w 0x163a072c2671685 0x23a2075c4a90656 0x3fc01b83b501ca 0x2ba01bc03d0432)) (q (w 0x9540ef80bf07d6 0x386201ec07903ee 0x1caa03cc5070852 0x139434540af9732) (w 0x369c6fb40e58566 0x1c446318aa107b6 0x1d5432686f30e8a 0xa7462140f78be2))) (q (q (w 0x33e24f80ce81f7 0x764092833706d9 0x118c25c8cff088e 0x1b242f3868d08be) (w 0xbd410241258dd2 0x1f9466e83c682e3 0x76637a8b9282f7 0xde20efc42d0571)) (q (w 0x1acc0c1420584e2 0x44637a81108307 0xb2a06dc0db0185 0x127c0b942198de6) (w 0x87e0128a7a82e7 0x30a119c70b0579 0x1bd408f42478ede 0x46008803c823f)))))) (q (q (q (q (q (w 0x144201ec2350185 0x17fc62742358d8e 0x95617885148497 0x34202ac6f100a9) (w 0x1b9c15f40d18456 0x9962eb841e8457 0x6ca138c4dd0829 0x1b6c05741b38672)) (q (w 0x9ce30b843c815f 0xb12055c0ab02fd 0x1b34014417f8946 0x9ee24f820a8053) (w 0x16c213ec5f7078d 0xa64145c3450356 0x206c13e82f905fe 0x2f40ec815a84fb))) (q (q (w 0x348c3fe87e7010a 0x13742ba83f9081a 0x1f6c3ee8df70a3e 0x126c24f825b092a) (w 0xf1c10586fd0942 0xe6c17e82fb02f6 0x56e13e83a1074e 0x2ca111c4a10445)) (q (w 0x30b213ec1510532 0x206a149c5fb0112 0x1f6c2fd822304fa 0x88e17d83c705f2) (w 0x1f746fb8307186d 0x234105849b093e 0xe841d3839b0162 0x1f6411185e506be)))) (q (q (q (w 0xc4a046c05d02b6 0xe12058c6e70c8e 0xe52105c08b0bf6 0x1ff4112801d0376) (w 0xa4c0f483f910e2 0x1f6c045838316ee 0x174c2eb85df0fb2 0xf1c17d82f902f6)) (q (w 0x1bcc65f42258fba 0x82e253820a8527 0x175c11180010fdd 0x96c11242958fb2) (w 0xa540ad87ef0002 0xbec10587dd06be 0xa4c3f883c705f2 0xa4e1e382ff05f6))) (q (q (w 0xa5637b875516e1 0xa5214bc6f716e1 0x287457f8639036e 0x16dc1e389690fde) (w 0xbaa149c2930fb6 0x1a2c0bd42958ebe 0x3e423a84cf1a42 0xa544388193003a)) (q (w 0x16ac30782fd04b6 0xbe41e386df0bee 0x64e0bd86c505fe 0xf1c1498eb90fe1) (w 0x3a4a14ec2fb05fe 0x1be423a87ef099e 0x1fba150c2f90d46 0x18e444387390876))))) (q (q (q (q (w 0xbf417f82a10b92 0xa860bd870105f6 0x1fbc0da808d03d5 0x199450e81f70492) (w 0xe843ec83c70c72 0xa6c01c408d8fe2 0x1a0c3078315054e 0x291c058808d04b6)) (q (w 0x3e415087f10b26 0x1b9c3808d9f003a 0x1f34177829d0fce 0x17940bd86c5078e) (w 0xe6c21b81930fb2 0x10341af83a10ada 0x25a43f7408d8ffa 0x1fc414987e71d42))) (q (q (w 0x2c60c987d906be 0x2fc04a81b503d5 0x7407c82a107f2 0x97404286e7131e) (w 0x17c414e808d0fce 0x64c3ec83c70162 0x96c1e3401d82f6 0x74046c871052a)) (q (w 0xf1c17d820b0fb6 0xa2a00ec03705f2 0x9ec0dc40b18bee 0x9fc6a8419390e2) (w 0xc1c26e814914ae 0x56c3ec85e50293 0x1fc20adc17b0446 0x174c12d8225116a)))) (q (q (q (w 0xbfc0ad87ef0002 0xbec01b801d0fba 0xe9c1d08193078e 0x65400ec01d0736) (w 0x193417d85c88327 0x6563f382ff078e 0x6520dac1bb158d 0x16ca0cac3c70be2)) (q (w 0x1bcc0ca41b98dbe 0x82e0c981f0832b 0x2d820cac1950fcd 0x1faa111c3c70be2) (w 0x27413284490402 0x232112cc4d0666 0x18cc10382251d42 0xbbc26c8ca706da))) (q (q (w 0x17941e3817b02a2 0x1fc419987d90b26 0x7440d827d0446 0x64c058820b0fde) (w 0x2361e382f905fe 0x792058c6c9139d 0x82a0a8c253034e 0xc6018817b871a)) (q (w 0x5c20bdc07f02f5 0x1ec05f41718662 0x17a0f2c09304a2 0x2ea103c1ad0642) (w 0x3942028c0bf00a2 0x2d9404640bb80fe 0x25d4413420b8262 0x20bc015881e844b)))))))) (q (q (q (q (q (q (q (w 0x12941ff820a8493 0x6940f042518176 0x976039813084a7 0x11346988d810825) (w 0x32f46fb42658dfa 0xcfc238887084f7 0xa2e39f8d6484fb 0x4144ff82bb1bed)) (q (w 0x13ec08e42938686 0x47616e828b197a 0x21ca09ec13d0801 0x25e40db86b91696) (w 0x29d214ac6f7051a 0x76c1c0429b8bda 0x37dc6c6831708d2 0xa7616e844d197a))) (q (q (w 0x31141a58599069d 0xf4c01681270422 0xa741a6837107c2 0x113437a83430756) (w 0xdcc13d402d85ba 0x9f2093c2dd062e 0x1bd4016812700d2 0x1a61f68e76805b)) (q (w 0x243a093c1c302f5 0x73c001427b9346 0x4a436f805d03ae 0x7040cc8bc5120a) (w 0xccc566828d036e 0x35da001c00111ca 0x400188d312de 0x25dc0e081508007)))) (q (q (q (w 0x231c68f823710e2 0x58442e84e91086 0xa140d9851f0a7a 0x65c4878701007a) (w 0x24342eb85d308f2 0x2394221808b0bb6 0x26542ef88d300ea 0x241a001c0030b6e)) (q (w 0xe001803d92ea 0x5460e185f103d1 0x2d14482807511a5 0x447286eb10e6) (w 0x46049801080eb 0x24e4dc8bc51b95 0x234127807f04a5 0x1af435f826f0a8e))) (q (q (w 0x2abc4dc81c30d56 0x172c2f9835682c3 0x196c35c86bd07fa 0x26e40e181f703fa) (w 0x11e43798161155e 0x4220b0c0031222 0x19da007c617001e 0x241c00189110bb6)) (q (w 0x24c472419982c2 0x24e46981990002 0x18e434f84211659 0x244437580750b82) (w 0xccc2ef8b510006 0xe0b089070126 0xf6203ac6f71c19 0x1cec4b0898318fe))))) (q (q (q (q (w 0x1c04376859315ae 0x18740ce85a48127 0x48c6fb41618da2 0x65c088829900da) (w 0x17dc14a890480db 0x26e4438807f03d6 0x57464082030436 0x15244bc86b904da)) (q (w 0x336437a80f7120e 0x1bd402c86f503da 0xb6c259848c81ef 0x6ec14b415d86b2) (w 0x5c23341998caa 0x1a4709419d88de 0x62c23b40699582 0x51411982e10ab2))) (q (q (w 0x1b6c10c82e88317 0x75e2a68b94839f 0x33c08881730591 0x7f624b8b4e83ef) (w 0x129405d85490415 0x6c00c81928177 0x5cc067811f002a 0x6400a808c819f)) (q (w 0x32c42a80158036 0xb9200cc49715ca 0x5200dc25b03da 0x1e65728ae700f2) (w 0x8f405e8257016d 0x2de31c823b12e6 0x1ce039807f0325 0x344dc85c70305)))) (q (q (q (w 0x1ca03fc56312f2 0x2b440ae40cb84de 0x3424686bf07de 0x3637b8563091e) (w 0x121a08fc11511b1 0xc47a415d8382 0x137420585cc82e7 0x34c22d80208417)) (q (w 0x86619d85bc8043 0x2f404b80a30591 0x2644330405180a2 0x2a6a051c12315fa) (w 0x444068dd10a3e 0x1ae40f5807f10d2 0x28a44bc81a5049e 0x15245c0819300e6))) (q (q (w 0x1bd4051890f1372 0x28c46f407f806e 0x1cc3b8407f80fe 0x26e42a4821b8326) (w 0x137405a4233806e 0x8de421884d0fea 0x8da0e9c0e103a5 0x8cc0c98a290022)) (q (w 0x74c0b489b90a92 0xd640ec4011806e 0x20cc4dc8b8107ee 0xdc0e980110466) (w 0x93c12280488023 0x1fa024c2e3047a 0xb3c2c240118022 0x1fe3a9870b0246)))))) (q (q (q (q (q (w 0x1b2091c2991195 0x1b648788230ea6 0x364bf86b90019 0x48e008812303e1) (w 0x6b403d81bb03c1 0x9640b18193158e 0x2d428f87f31c26 0x204441281dd0816)) (q (w 0x137414c8149105a 0x33640e989b90dea 0x28ca03dc1d50966 0x137420580d7024a) (w 0x217442b88670242 0x11e41c5807b1026 0x209c105886080f7 0x1ec483892311ae))) (q (q (w 0x12cc393800d06c2 0x162006c1230022 0x1e4c006401182ca 0x1bd4008882e801b) (w 0x66456340118eaa 0x1663aa881100b2 0x1ee3ab81f70585 0x74c14c8ce51021)) (q (w 0xd843ab81f700f6 0x19e0338af480f7 0x16203dc07b0019 0xa6437a801103a6) (w 0x73400680cf00f6 0x36006854f00f6 0x6dc159809f176d 0xa34478883f01aa)))) (q (q (q (w 0x239437a80a30466 0x3446788e90bbe 0xd843c9800d0efa 0x44067877c8023) (w 0x4c2006c361001a 0x43c5854900e6 0x34255800d0e4e 0x37141b640118f26)) (q (w 0x177c19988e50816 0x1e4c477407b8efa 0x233c47488e300f6 0x4600684ab0022) (w 0x1ee12782450c91 0x322008cc010021 0x2b2c004863915fa 0x278c21181b711ee))) (q (q (w 0x437b826703da 0x447f88f911a2 0x44006813b0e4e 0x6ac22b801a8013) (w 0x1bc00085d311aa 0x3400486670eaa 0x2bfc47340098022 0x7b44f18423036e)) (q (w 0x23a447186f704ce 0x440068009119e 0x361868d328013 0x4626e82d1050d) (w 0x1d14122823903d1 0x6e3a9870b0ca2 0x514088865d0029 0x23d204fc7530e16))))) (q (q (q (q (w 0x1422051c907047e 0x6dc02781a700ea 0x183c2df85bd0b5e 0x111405081091056) (w 0xac4180869b0d3e 0x442318287055a 0x4636486e909ba 0x1a64517863d0431)) (q (w 0x1a2c3908617114a 0x1d626e8a570c16 0x29543f984110091 0x34c07180750556) (w 0x20bc37484dd0022 0x1b240098005104e 0xe2c14c859b0dee 0x7a2024c09f08f2))) (q (q (w 0x9640448a55036a 0xd7c0248cd880eb 0x20ba024c5f902aa 0xa6404fc81103a6) (w 0x240aa804916de 0x12414c81528093 0x22024c00902aa 0x9e434540b582aa)) (q (w 0x20bc26e8611175a 0x1fc5008299104a 0x340203fccd90dee 0x27c3a98bdf163a) (w 0x1b2067c2991022 0x1fc067884303a6 0xd7c0098049016a 0x126004807d0012)))) (q (q (q (w 0x36410380cd0021 0x15244dc801b0326 0x28c2ca86f70116 0x23e447d835f0026) (w 0x242fc80490002 0x4602480010f16 0x1a2c34d827f08bd 0x7e453c861117de)) (q (w 0x36200dc0010d92 0x4447b801b16de 0x4c02480a30002 0x7aa008c00906be) (w 0x1fc400dc1ad151e 0x1b604585491372 0x23e403680db02a5 0x442e985db1402))) (q (q (w 0x241af80130146 0x2c06e40118092 0x46024801100db 0x7b4211404983e2) (w 0x1a2a03ec0110dee 0x2fbc66080c7041a 0x2bf406481f90c22 0x21cc31c863f0c7a)) (q (w 0x1bdc133828f036e 0x208447b8593001a 0x445588fb11f2 0x1b4051807d1402) (w 0x1b2400880370092 0x36004835f0026 0x15244dc801b0325 0x343be85f90116))))))) (q (q (q (q (q (q (w 0x1d4c14a40118012 0x12630880e48037 0x8cc41f801b11e2 0x23a4004835f0026) (w 0x34472801111ce 0xd7200dc00d0efa 0x12a44dc80eb026e 0x33943ab808b03ee)) (q (w 0x3af43be82a503be 0x2400680110036 0x2072004c79306c2 0x193a006c82d0bce) (w 0x20c0ca401184ce 0x25d4004401b80ee 0x1f606980b080db 0x209203fc75501ed))) (q (q (w 0xab45fa40a3806e 0x2d64e683e08163 0x1242063c49b04c9 0x1134045841b016a) (w 0x1bd406040b58932 0x33e1ac822c8183 0x34e03689b9089a 0x1bd41f78b7d17f1)) (q (w 0x1b422680d3045a 0x79a069c06d070e 0x209206bc0830bf2 0x1d4c0e740db8092) (w 0xd54137822281c7 0x70c37a849513c6 0x20bc4fd882481d7 0xb8c1558299105a)))) (q (q (q (w 0xbc0198c2b099e 0x151c12781a503c2 0x1eec35e829b0cb6 0x38c55780eb0342) (w 0x7fc06981c3089a 0x46069801100da 0x4741f089c916c5 0xbe16e84990516)) (q (w 0x7fc00880c1007d 0x21c727403380da 0xa64365875500b2 0x7fc00886f50066) (w 0x734008807f00da 0x1b422681fd0022 0x1d4c0c580ae8023 0x113438580630a16))) (q (q (w 0x7607e801c8067 0x31a01fc9cd0266 0x2dbc417805992ea 0x7c41af806d0532) (w 0x6f4042803e80c7 0x6ec1c6403f8936 0x25c52a814b158e 0x33c440981870fe6)) (q (w 0x158c28f81a30226 0x442af8559002a 0x1b402c882d1372 0x2e0c408407f86be) (w 0x1b402c881300fe 0xd7c00885630a3e 0x164411406380c6 0x442a7806d00c6))))) (q (q (q (q (w 0x30aa02cc29906be 0x26fc0c940639a26 0x68c089806280ff 0x1663c9805880c7) (w 0x113424d80ff1b09 0x1640f840878686 0x20bc6c6881c80b3 0xcc05a88de815f)) (q (w 0x1b437a80af0936 0x442af8559002a 0x147c639403380b2 0x1b400881f5107a) (w 0x106c0c940af80b2 0x974057808b139a 0xe22057c06d0936 0x126440a85f903b6))) (q (q (w 0x1fc408808301b6 0x153c37a89b900c6 0x207418b80130e2e 0x5402c8033015e) (w 0x1b4008855f0ab2 0x7d401f40338f26 0xe0201fc49b04ba 0x20440448427005e)) (q (w 0x60424c83170fe6 0xfc409881d030e 0x158c0368033002a 0x164008855f0ab2) (w 0x11c41f08d30805f 0x207424c833f062e 0x1b437a802f010e 0x442af8559002a)))) (q (q (q (w 0xbe0f8829900b2 0x16446986f50169 0xbc008854f00da 0x442a7802f19b2) (w 0xcc149802c8067 0x16401788d30932 0x1b4008854f0abe 0x1bf420984948023)) (q (w 0x33c428f84530746 0x14c46e8830a805b 0x24dc1678a1b10ce 0xb6008802d126a) (w 0x15ec26e8535044d 0x15b438b87610816 0x2814505824a805f 0x137438081910067))) (q (q (w 0xbc47789370292 0x12d4008802d0a86 0x27bc479402d92ea 0x19c19b8170807f) (w 0x2ad41218307087e 0x18ec05c8df51d52 0x2f9c42387a10042 0x166205845d09be)) (q (w 0x1e5421f8cb51595 0x3aa427188810c42 0x2c8441f80d10102 0x14b402c822711d2) (w 0x102c678857b007e 0x33a02cce17022a 0x644262851f0086 0x213426f80e114da)))))) (q (q (q (q (q (w 0x114c1d188ef126e 0x18e3658011022a 0x102c02c82690af5 0x25d425a801100c6) (w 0x1252016c005005a 0x1bf41a981c113be 0x3a407a87e680c7 0xdb4196810e80cf)) (q (w 0x19a03fc05d00e6 0x102c03f812900c6 0x9a031c0110a3e 0x218431d8ab50dfa) (w 0x137429884b70a3e 0x2f9c0108cf109b6 0x56a043c40b0af6 0x1cc09480f50156))) (q (q (w 0xf4404380899a3e 0x33c408a80630a3e 0xee401781168157 0x18c0558b210102) (w 0x33c42bd84b7022a 0x5341e880050022 0xfcc2e840638816 0x27c44ef86bd092a)) (q (w 0x2061a886f90386 0x8f4114406380c6 0x209c31d8df50157 0x229a057c0111062) (w 0xc1c41285ed035a 0xd4464c817d0602 0x31dc3df80af0b6e 0x147c26e84db105e)))) (q (q (q (w 0x20c42598cf10af6 0x102c031881f1052 0x142b6801108f2 0x147c044406387a2) (w 0x4449b853110ce 0x1154074813c816b 0x254101809102b6 0x14405e80bf0152)) (q (w 0xfe40a3808504b2 0x23bc41680b50af2 0xfc519405180c6 0x16201fc011126e) (w 0x15ec25b82690102 0x14008840b19e2 0x29c12c80bc80c7 0xfe40a38867010a))) (q (q (w 0x213426f857b1522 0xfc03188ef105a 0xb6016801500a2 0x14c446f8a1b10ad) (w 0x23842bd857909ba 0x1d8469c40518022 0x15b429888571436 0x237a031c01111c2)) (q (w 0x18c2bb84dd05a6 0x1461648051028e 0x147c298808910ad 0x18e00888e10af2) (w 0x147c2988b3910ad 0x5e2044c01111c2 0x20446b409188f6 0x18c0a380890122))))) (q (q (q (q (w 0x237446c847900a2 0x4d2028c01111c2 0x23c0ab8159053e 0x2143c08259017e) (w 0x2a443ff83f9177a 0x1194104857b00fa 0x2f2c028883d0392 0x236447088dd103a)) (q (w 0x44002802d119e 0x1ae44f8402d8532 0x1b6431781c10e66 0x9c094891d037e) (w 0x8416786fd00fe 0x133c498806b17ce 0x102c2bd84dd1272 0x2ac0fd40218022))) (q (q (w 0xeb423c80210a8a 0x15ec268851f1262 0x20c467880110816 0x14016801111e6) (w 0x14b44ba80868043 0x26e40df402799e2 0x347c03980518252 0x33c428f802700c7)) (q (w 0x165c50f4027800a 0x59c412803b0bda 0x32640be8099060e 0x20bc05782cf0b6e) (w 0x11e426e80270966 0x133c296851f0ada 0x31dc3df840b0af6 0x846788005023e)))) (q (q (q (w 0xba013c02d075a 0x1f4c01384f112ea 0x14b4291811f0f32 0x102c0108cf10af6) (w 0x53401683ad0022 0x1444164021800a 0x147c4168d1f00e6 0x4449b853110ce)) (q (w 0x21404b8a52804f 0xbe2bc83f9028e 0xb4010882d004e 0x147c03140218532) (w 0x44470853110ae 0x8414c881d005e 0x25d402c4021805a 0x33c42bd852304d2))) (q (q (w 0x9e00280110816 0x2f4017c0a51a85 0x51c433808504b2 0x15ec548893507f2) (w 0x20b442684df03a6 0x8401f802711de 0xbc54440278532 0x51c42b808504b2)) (q (w 0x29b42bd88df0a62 0x20f40e4881d03a6 0x9c46788e10532 0x4401683990042) (w 0x30946b940218ada 0xb61c68072804f 0x9e49c8667004d 0xbe010825b0451))))))))) (q (q (q (q (q (q (q (q (w 0x21440e98cdd1271 0x337406a403b8022 0x263c419403f8af6 0xd640c1405190d2) (w 0x2f44ba897f014e 0xca02cc80d010a 0x148c29687010292 0x14412d80588067)) (q (w 0x166298851f19ba 0x20bc3f9875b1135 0x2b4021803300b2 0xfc1fc840d0ade) (w 0x1174002866718ee 0x84017803b0a5a 0x213a019c4790716 0x10341fd827119ba))) (q (q (w 0x34142bc8a6d0aee 0x1401d86e70066 0xbc01086670022 0x337447840338532) (w 0x20fc00888f3131e 0xce01780210066 0x20f40e9814311bd 0x199c0178033119e)) (q (w 0x391409440218042 0x3c4033402f80fe 0x147c0174033819a 0xca017c0111062) (w 0x15cc01740339262 0x24e40c38366805f 0x37a01dc01109ba 0x26e4127824500ce)))) (q (q (q (w 0x24e401d886b0452 0x15d400884cf09ba 0xee00889370816 0xfec40780331b05) (w 0x9c26e8575081a 0x44418802f0076 0x9bc10d40278d96 0xbe37e89b90522)) (q (w 0xb8a019c07f0251 0xb3c01dc6fd00f6 0x20ba01fc4dd105e 0xec15582cf1606) (w 0x84013802f007e 0x9c017881c804f 0xbc40f40278532 0x2d9a013c299004e))) (q (q (w 0xa34171803b8376 0x24e41ce880e807f 0x4442881d3031a 0x2ad44ba8c9e80b3) (w 0x118c6a888670606 0x14407081d319ba 0xd62028c5951066 0x17044ba88071672)) (q (w 0xcb41b68061008e 0x117c2628441045a 0xcc06683d50d1a 0x101412640338d96) (w 0x15b402880330966 0x14b428f86cb0dce 0x15cc37e85310a46 0xe2c01080590ae2))))) (q (q (q (q (w 0x33a019c02708f2 0x26e43ff84411672 0x215c0c68a3112ea 0x147c2988033107a) (w 0xce010802700b2 0x33744268d4104c1 0x379a023c0d509be 0x79469182e316ce)) (q (w 0x6ec0468203049e 0x26e4146826f04da 0x11c2ba83f912fe 0x8401380590066) (w 0x263c01f88f08067 0x20fc0c6880104b2 0x84013803311e6 0xc40f140218022))) (q (q (w 0x26e412d81c302a2 0xbc013c00d0996 0xce14c80210ba6 0x7aa01fc9750e4d) (w 0xa040cd897f0196 0x38466e84670566 0x96c2e9832709be 0xb40a84047807e)) (q (w 0xfc12d80470386 0x8401985d3004e 0x4e402b40278532 0xce4ba88e8805b) (w 0x8401388cf0bbe 0x211c07c88268043 0xfe4e9881e804f 0x1d12023c48311e5)))) (q (q (q (w 0x25e414686b91176 0x15e3a0881e80a3 0x16624f875f00f1 0x18637e807b0451) (w 0xee146803b05c9 0x1ca02fc1ad00bd 0x3a4039406381da 0x53a033c131025a)) (q (w 0x1c1228afb01ae 0x70c2f985970396 0x6c06240078df6 0x6e39b8aaf04de) (w 0x19456b82b10c19 0x1963688701110e 0x19cc095863d1425 0x129c282406b8cea))) (q (q (w 0x1ee039812880f3 0x320203ec76105cd 0xa34171825f005a 0x76076801c805b) (w 0x1fe07c8a8300f5 0x6e2031c0630261 0x26e40464081879a 0x232044ca83010f)) (q (w 0x27203bc08300ee 0x2092047c5210a4e 0xd72048c81d002e 0x60a04ac37f0b46) (w 0xa3428f81b70546 0x25e31d897f1a82 0x208204cc2990449 0x1b9c04c8797012e)))))) (q (q (q (q (q (w 0x3441688231062 0x249204ec35f0532 0x134c2c040a58902 0x9cc50a8216814f) (w 0x1ac17b87b51826 0xdb401187c70f86 0x17040258df08047 0x1a640d7863f181e)) (q (w 0x3c058866f0cea 0x177401184e10c2e 0x29c04c80550666 0x208420586eb0492) (w 0x3441688291046 0x4422c8299000a 0xd7c365809d00da 0x12e75e88f0801f))) (q (q (w 0x13e2de804f0b7d 0x20c2035cebd1201 0x20b44108011012e 0xa6400680990dd2) (w 0x3426a409d86be 0xa6404c882d06be 0x154c727400d813a 0x1d5c4bc80510d72)) (q (w 0x1bdc04c85b7001e 0x3614c800d1062 0x3e472802111c5 0x2d0a037c06f1205) (w 0x78c01881c50d7a 0x70c2f8825b13e6 0x249c00888f88063 0x24e400889008133)))) (q (q (q (w 0x209c0188820813b 0x622018c00d0532 0x3414c882708f2 0xea018c03106be) (w 0xa6412d882f0eb6 0x8a4408403b801a 0x96c0088831131e 0x31a2054c299001a)) (q (w 0x183c0eb80150cca 0xe424b821f099e 0xacc40f83771606 0x1d7c408809f05ca) (w 0x16dc054882312ae 0x96c00888310062 0x26e437e8717001a 0xa64410803b0532))) (q (q (w 0x34243c38822802b 0xc42ef8015001a 0x18e45a240398532 0xa3435c81b70e8a) (w 0x20c43aa86f712f2 0x54374800d0072 0x3614c80310bbe 0x13841b483b70d15)) (q (w 0x1ac47a40158806 0xe602588e48063 0x1b2c3098c8f0cdd 0x4475e89108077) (w 0x23da035c09d0062 0x23204ec91d0022 0x88204fc29b01ce 0xac02540a980da))))) (q (q (q (q (w 0x12e0cb80310016 0xe5403b81bb03d1 0x67402940779506 0x234400888e080a7) (w 0x2b603688f28157 0xa64365805712b1 0x1d7c43b818480af 0x444188057015f)) (q (w 0x20b4216849d004a 0x960068299103a 0x9415980af1021 0x3440e849d085a) (w 0x2042012c299105a 0xa640088831131e 0xa64012882300c2 0x50a012c2991042))) (q (q (w 0xa64012882f001a 0x209c0a98096804b 0x4441886e712ea 0x9433382991042) (w 0x422182848023 0x168c04f817e804b 0x1b7c50681df09fe 0x128c2cb831d0992)) (q (w 0x4423c816d0056 0x3414c881d0be6 0x15d431c8a6280af 0x1384203803b0142) (w 0x169418a819f04aa 0x1b2c2c9861102be 0x1bdc14c8829001a 0x20c081805e8077)))) (q (q (q (w 0x1fcc26088130112 0x30c124405f80ea 0x54c02b89ca80c3 0xa6400681ef0cce) (w 0x1d1c2a9805080af 0x199c37b88b10dfe 0x1844ba81ef0eae 0x20c400682990022)) (q (w 0x9e42d2405197da 0x209c2c980570d96 0x340f7861112ea 0x14414c801100c2) (w 0x44030800d03de 0x2832028c2991046 0x77c04a8399159a 0x17e418e84c90dbe))) (q (q (w 0x199c4ba8051104a 0x208c0b684a303de 0x1c5c23c800d103a 0x14614c801100c2) (w 0x15e14c89751431 0xfc41887011481 0x1b2c02b801700da 0x3440e80510e2e)) (q (w 0xa64008806104b6 0x6c15b8830802f 0x207400880510bf6 0x204a01fc00d0532) (w 0x2044269806500ee 0x1c044c78b030766 0x20742fd80050a52 0x207c048806104b6))))))) (q (q (q (q (q (q (w 0x1b2c00b800d0002 0x209c00880510dd6 0x24a02bc299007e 0x9d415686a10892) (w 0x14a438080570766 0x164c0b087931062 0x207c048803f104e 0x3436580170002)) (q (w 0x1843758829000a 0x5e00880510532 0x54c4e5801b000d 0x5c14c800d103a) (w 0x183c566897a800f 0x207418e881101ca 0xec41286df001a 0x209c02a801f1062))) (q (q (w 0x20b4028806112ea 0x1c000881f002e 0x17a00dc2990022 0x209418e85f90e2e) (w 0x15400f88310076 0x1440308975104e 0x440f8017105a 0xa6440e8011000e)) (q (w 0x84c003c01b001a 0x32dc0938130801b 0x460068007093e 0x211c00c82b31649) (w 0x3af402c875f124a 0x1c00880991246 0x19c0034017801a 0x2bcc340810c8033)))) (q (q (q (w 0x94409681550262 0x1c24f80190dfa 0x3400b86670022 0x18c096400d807a) (w 0x9440e34011800e 0x3423c800312ea 0x9640f54003800e 0x2844104400d810a)) (q (w 0x2ec422888030602 0x1c02e8073010a 0x13459540178bce 0x46c002816b04c6) (w 0x4ba00cc529000e 0x360c407401b803a 0x1fc4358daf1ba2 0x1c128817301f2))) (q (q (w 0x2cb4047891c803f 0x3400a8a610bee 0x214403884e50566 0x199c003811b000a) (w 0x25d449388e10666 0x1e4c4a688e1003e 0x1c128817308b2 0x17f419281b0801b)) (q (w 0x1aac12781a503d6 0x2344bc8a29159a 0x26e42a4801d00e6 0x1f200fc00712ea) (w 0x296c01180150556 0xccc053840b00aa 0x7c49388e1126e 0x46c002800d023e))))) (q (q (q (q (w 0xac22c89750276 0x36003825102e6 0x152403981e70119 0x1c9c1d2825b1372) (w 0x25d400685d311aa 0x7403d400d800e 0x3449c89b90a92 0x42006c0070056)) (q (w 0x1c0068011894e 0x1043538080801b 0x7ca00ac1ad064a 0x184460982a702c2) (w 0x5404e859318f2 0x61c20e83a9099e 0x1fc42d8d2f1006 0x7447d811b000a))) (q (q (w 0x152403989b90fde 0x2ac20586671206 0x176c09d80070426 0x25d4006809900de) (w 0x9ac2b440158e2e 0x34ac05b81ad064a 0x1394401809d0c1e 0x21046cf804901ca)) (q (w 0x26e43f780bb002a 0x199c481854900e6 0x1c10980ab0816 0x25d4006809900de) (w 0x545b78900802b 0x1c008800d1206 0x746c18806801b 0xa3442381c112a6)))) (q (q (q (w 0x56003897500fe 0x25d40428dd1100d 0x9c0948529000e 0x235c00a886119da) (w 0x14a400389750236 0x263c114883c802b 0x14a419e801304b6 0x6a00ac0151d42)) (q (w 0x4400a401b8482 0x1c006825102e6 0x129c045801a8023 0xcf449a8d0911be) (w 0x14c12881730a52 0x1c0158011014a 0x8a2008c00d12ea 0x36bc6e8880304b2))) (q (q (w 0x263c420807f10b6 0x84c006873711a2 0x210200ac011000e 0x540458079131e) (w 0x4400680070426 0x7400b8128802b 0x337442081c111fe 0x240436d807f051a)) (q (w 0x234400a8031000e 0x346c42040178022 0x33740428e5911fe 0x216c6d78dd11006) (w 0x1cdc4688031002e 0x540088901001a 0x360038d6d000e 0xa02008c13f11e5)))))) (q (q (q (q (q (w 0x66c3e088510566 0x96c0dd81eb072a 0x174c49b804713e6 0x30c11f81730116) (w 0x63c49380110002 0x3400488f30152 0x28b2008c00712ea 0x247c00188e90032)) (q (w 0xe008800d12ea 0x344c78229107d 0x14a419e801304b6 0x9400180111d42) (w 0x5600180110a52 0x177c673878711dd 0xc00889750276 0x1c00a81730016))) (q (q (w 0x35dc4674003801a 0x2c006800312de 0xe003801502e6 0x14a419e8ea10285) (w 0x36405280c30072 0x25d400680110006 0x1f3c01687608007 0x2c0c42d88410556)) (q (w 0x46c002821503a6 0x1c0b987171206 0x238c00480dd03f2 0x464ba8003001a) (w 0x964339841102ed 0x2d9c31d82e3047a 0xa3466e81bb11fe 0xc447c80091206)))) (q (q (q (w 0xc4ba801101b2 0x176c0a14009801a 0x4406c80090bbe 0x25d4006800311f2) (w 0x2609880068007 0x874039806902f5 0x1c4ba8d770012 0xbc00140098006)) (q (w 0x93c171400d800e 0xa340dd864916ce 0x210c0e9890f0dfa 0x127c23c800f001a) (w 0x2424d84a10042 0x7c4001c0070006 0x26001805a800f 0xc10880f30511))) (q (q (w 0x3e2758a04801b 0x782008c003006d 0x208200acb65048a 0xa2200bc003006e) (w 0xc14140198006 0x7600181048037 0x41a00fc00301e5 0xc1a040218006)) (q (w 0x9600183428047 0xd1a013c00304cd 0xc1ad402d8006 0xde001809a805f) (w 0xe4201cc00306f5 0xc1cf403b8006 0xfe0018328807b 0xf8a020c0030785))))) (q (q (q (q (w 0xc21c40478006 0x13600184608093 0xd82028c00302dd 0xc24340538006) (w 0x15e001832e80ab 0x32201ac0030069 0xc0ba40598006 0x17600180b280b7)) (q (w 0x3ba02fc003045d 0xc08040618006 0xa6001802880c7 0x108a032c0030351) (w 0xc0ae40678006 0x1c600181ec80d3 0x232001c0030145 0x1b4481406380c6))) (q (q (w 0x1b4005891080e7 0x1b6036818e80eb 0x19c03bc9d1006d 0x14401f808c80cf) (w 0x840464079804a 0x19400c401f803e 0x23200cc0250042 0xbe4dc804d005e)) (q (w 0x1e2026c0650035 0x9c37e806900e2 0x234010804c80f7 0x1940a0808c8043) (w 0x144010404d80d2 0x14603080628043 0x8ac272804511fd 0x19c47d88f71156)))) (q (q (q (w 0x279c4dc8020808b 0x17c42080451202 0x2104333836280c3 0x364023804500ba) (w 0x18447188f70e6e 0x116033800711ea 0x81467c8d471005 0xd408584df1b5e)) (q (w 0x337447f802f1082 0x8c4f38039007e 0x9c03088e3008a 0x1cdc003801711ea) (w 0x25d405240178022 0x11e401580588047 0xd7c02e402b802e 0x9c00c8086805f))) (q (q (w 0x11e401784b1007a 0xbe03380170022 0x11e406c8cdd0231 0x244a01ac02f002e) (w 0xe6033802703a2 0x3a8401c80470065 0x5c017803500ba 0x11e419e80228067)) (q (w 0x8d434f8dd28047 0x30d41d989ad063e 0x8c43008bed062a 0x17847108b0913ee) (w 0x1c5c29486ef15f2 0x19c30886cd0e02 0x2402f8810806b 0x1600880051052)))))))) (q (q (q (q (q (w 0x245402f80091089 0x1401a80671166 0x160158033002e 0xcc00b85290045) (w 0xc123881e8013 0x2001c0670022 0xd403388e700b6 0x1400480030cce)) (q (w 0x5a001c0170066 0x1e2002c00304f6 0x2657d8b43006e 0x8ac421801d0091) (w 0xbc0128909115e 0x19c0018905000a 0x40e88994800b 0x9c00b800511ca))) (q (q (w 0x2001c0670006 0x1e1c48c40058bc2 0x213200bc0670006 0x1e1c001401d80a2) (w 0x15c00e801a8047 0x1a449a88ef00e2 0x3af403d804d0dfa 0x23fc00180170026)) (q (w 0x12c02c401d8046 0x3a015c4790ada 0x8d4049400f8c36 0x7c347402f8b26) (w 0xb5c10784cf0086 0xabc4328bf70402 0xdac1b6802f072e 0x6cc2998c4d0c66)))) (q (q (q (w 0x11642c9833309b2 0x3c2f286cd004a 0x248a007c017003a 0x17c426800f0012) (w 0x4c008882d004e 0xc08c800b11de 0x8c49488c3003a 0x17c11588408013)) (q (w 0x2447d88ab01ba 0x15b4003803111ee 0xa007c0670006 0x82008c00f0056) (w 0x13a009c9b900ee 0x18ec2c9840f01f6 0x1c0413b8bed11d6 0x1bbc00888e70c22))) (q (q (w 0x243338013171a 0x19c00780030016 0x244ba81c68013 0x3c23c80030026) (w 0xdc0e080148007 0x64016800d011a 0x9c056894d004a 0x1c03940098006)) (q (w 0x2422c891d000a 0x24e2002c0670006 0x1bc026803b008e 0x1402e85e50002) (w 0x19c0018009123a 0x21cc31f80288003 0x6dc0e182b50132 0x3342f08055151a))))) (q (w 0x1bf4038804d0036 0x7ba002c00309d2 0x214427480050082 0x134038801b00a2) (w 0x1b403586fd00d2 0x1164000891100ea 0xc498891d0012 0x5300ce)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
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
  intro h28 h44 h60 h64 h75 h80 h81 h84 h91 h95 h96 h188
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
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
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u154 := (R Z3564 u207 207)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2719864 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3907,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1073 85),Z2020,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z182,Z4006,Z182,Z182⟩,(R Z1313 u154 154),(R (R Z2193 u44 44) u171 171),Z2907⟩,⟨⟨Z502,Z4131,Z502,Z502⟩,Z1712,Z2367,(R u57 Z3106 57)⟩,⟨Z781,Z1866,Z2473,Z3449⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3930,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1111 85),Z2047,Z2778⟩,⟨⟨Z331,Z4049,Z331,Z331⟩,(R u21 Z1456 21),Z2258,(R (R u57 Z2929 57) u185 185)⟩,⟨⟨Z576,Z4149,Z576,Z576⟩,Z1754,Z2383,(R (R Z3181 u64 64) u190 190)⟩,⟨(R Z904 u20 20),(R u101 Z1894 101),Z2560,Z3551⟩⟩,⟨⟨⟨Z87,Z3951,Z87,Z87⟩,Z1198,Z2064,Z2814⟩,⟨⟨Z406,Z4094,Z406,Z406⟩,Z1533,(R u101 Z2307 101),(R u121 Z2945 121)⟩,⟨Z656,Z1788,Z2404,(R (R Z3236 u64 64) u191 191)⟩,⟨(R u91 (R u84 Z970 84) 91),(R u101 Z1935 101),(R Z2618 u179 179),Z3651⟩⟩,⟨⟨⟨Z148,Z3974,Z148,Z148⟩,Z1235,(R (R Z2141 u44 44) u170 170),Z2855⟩,⟨⟨Z478,Z4113,Z478,Z478⟩,(R u96 Z1647 96),Z2343,(R u121 Z2981 121)⟩,⟨(R Z719 u80 80),Z1819,Z2426,(R Z3311 u124 124)⟩,⟨(R (R u84 Z1036 84) u92 92),(R u37 Z1974 37),(R u60 Z2658 60),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3913,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u21 Z1078 21),Z2026,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u84 Z186 84),Z4036,(R u84 Z186 84),(R u84 Z186 84)⟩,(R Z1338 u92 92),Z2202,Z2911⟩,⟨⟨Z506,Z4135,Z506,Z506⟩,Z1727,Z2371,(R u57 Z3118 57)⟩,⟨Z788,Z1870,(R Z2484 u80 80),Z3493⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3934,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1131 21),Z2051,Z2793⟩,⟨⟨Z336,Z4082,Z336,Z336⟩,(R Z1496 u95 95),Z2267,(R u121 Z2933 121)⟩,⟨⟨(R (R (R Z612 u75 75) u80 80) u92 92),Z4154,(R (R (R Z612 u75 75) u80 80) u92 92),(R (R (R Z612 u75 75) u80 80) u92 92)⟩,Z1761,Z2388,Z3204⟩,⟨(R u84 Z923 84),(R u101 Z1901 101),(R Z2567 u178 178),Z3603⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3955,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u84 Z1215 84),(R u57 Z2076 57),Z2829⟩,⟨⟨(R u65 Z440 65),Z4100,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u96 Z1539 96),(R u101 Z2316 101),(R u60 (R u57 Z2949 57) 60)⟩,⟨(R Z669 u69 69),Z1798,Z2411,(R Z3261 u95 95)⟩,⟨(R u91 Z980 91),(R u101 Z1939 101),Z2641,Z3666⟩⟩,⟨⟨⟨Z156,Z3979,Z156,Z156⟩,(R u121 Z1268 121),Z2161,Z2862⟩,⟨⟨Z486,Z4117,Z486,Z486⟩,(R u96 (R (R Z1656 u80 80) u95 95) 96),Z2348,(R u60 (R u57 Z3001 57) 60)⟩,⟨Z724,(R (R Z1839 u44 44) u164 164),Z2430,Z3321⟩,⟨(R (R u84 Z1040 84) u92 92),(R u101 Z1987 101),Z2674,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3918,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1085 21),Z2031,Z2764⟩,⟨⟨Z284,Z4040,Z284,Z284⟩,(R (R (R u91 (R Z1390 u75 75) 91) u92 92) u95 95),(R Z2220 u75 75),(R u57 Z2919 57)⟩,⟨⟨Z519,Z4140,Z519,Z519⟩,Z1734,Z2375,(R u121 Z3143 121)⟩,⟨(R Z798 u32 32),(R u37 Z1878 37),Z2488,Z3503⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3939,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1144 21),Z2056,Z2797⟩,⟨⟨Z353,Z4086,Z353,Z353⟩,Z1518,(R Z2274 u124 124),(R u121 Z2937 121)⟩,⟨⟨(R (R (R Z616 u75 75) u80 80) u92 92),Z4160,(R (R (R Z616 u75 75) u80 80) u92 92),(R (R (R Z616 u75 75) u80 80) u92 92)⟩,Z1771,Z2392,Z3208⟩,⟨Z928,(R u37 Z1907 37),Z2591,Z3613⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3960,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u84 Z1220 84),(R u121 Z2100 121),Z2839⟩,⟨⟨Z463,Z4104,Z463,Z463⟩,Z1543,Z2330,(R u57 Z2953 57)⟩,⟨Z683,Z1808,Z2415,Z3293⟩,⟨(R u84 Z1019 84),Z1958,Z2646,Z3696⟩⟩,⟨⟨⟨Z174,Z3990,Z174,Z174⟩,(R u121 Z1280 121),Z2166,(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z492,Z4122,Z492,Z492⟩,(R u37 (R u1 Z1666 1) 37),Z2354,(R u57 Z3013 57)⟩,⟨Z736,Z1846,Z2439,Z3327⟩,⟨(R u21 Z1052 21),(R u101 Z1997 101),(R u84 Z2680 84),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3926,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1106 85),Z2043,Z2768⟩,⟨⟨Z291,Z4044,Z291,Z291⟩,(R u60 (R u28 Z1410 28) 60),Z2251,(R u57 Z2923 57)⟩,⟨⟨(R Z533 u27 27),Z4144,(R Z533 u27 27),(R Z533 u27 27)⟩,Z1750,Z2379,Z3166⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1889 101),(R Z2537 u81 81),Z3519⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3947,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1168 85),Z2060,Z2806⟩,⟨⟨(R Z401 u80 80),Z4090,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u96 Z1527 96),(R u37 Z2287 37),(R u121 Z2941 121)⟩,⟨⟨Z647,Z4167,Z647,Z647⟩,Z1782,Z2399,(R (R Z3232 u64 64) u191 191)⟩,⟨(R (R Z957 u20 20) u27 27),(R u37 Z1913 37),Z2600,Z3641⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3970,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u96 (R u84 Z1225 84) 96),Z2117,Z2849⟩,⟨⟨Z474,Z4108,Z474,Z474⟩,Z1551,Z2339,(R u121 Z2977 121)⟩,⟨(R Z697 u142 142),Z1814,Z2420,Z3304⟩,⟨(R u84 Z1027 84),(R u37 Z1969 37),Z2650,Z3756⟩⟩,⟨⟨⟨Z178,Z3999,Z178,Z178⟩,(R u28 Z1299 28),Z2170,Z2889⟩,⟨⟨Z498,Z4126,Z498,Z498⟩,(R u101 (R u65 Z1692 65) 101),Z2361,(R u121 Z3039 121)⟩,⟨(R (R Z772 u75 75) u80 80),Z1859,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3415⟩,⟨(R u85 Z1062 85),Z2011,(R u84 Z2689 84),Z3898⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3908,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2022,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u84 Z183 84),Z4009,(R u84 Z183 84),(R u84 Z183 84)⟩,(R Z1335 u92 92),(R (R Z2194 u44 44) u171 171),Z2908⟩,⟨⟨Z503,Z4132,Z503,Z503⟩,Z1723,Z2368,(R u57 Z3111 57)⟩,⟨Z782,Z1867,Z2475,Z3475⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3931,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1112 85),Z2048,Z2790⟩,⟨⟨Z333,Z4079,Z333,Z333⟩,(R u21 Z1458 21),Z2260,(R u121 Z2930 121)⟩,⟨⟨(R u28 Z579 28),Z4150,(R u28 Z579 28),(R u28 Z579 28)⟩,Z1755,Z2385,(R (R Z3182 u64 64) u190 190)⟩,⟨(R u84 Z920 84),(R u101 Z1895 101),(R Z2562 u178 178),Z3559⟩⟩,⟨⟨⟨Z88,Z3952,Z88,Z88⟩,(R (R Z1203 u20 20) u32 32),(R u57 Z2067 57),Z2815⟩,⟨⟨(R u1 Z408 1),Z4095,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1536,(R u101 Z2310 101),Z2946⟩,⟨Z657,Z1791,Z2406,Z3258⟩,⟨(R u91 (R u84 Z971 84) 91),(R u101 Z1936 101),(R Z2619 u179 179),Z3661⟩⟩,⟨⟨⟨Z150,Z3975,Z150,Z150⟩,(R u57 Z1245 57),(R (R Z2143 u44 44) u170 170),Z2856⟩,⟨⟨Z479,Z4114,Z479,Z479⟩,(R u96 (R (R (R Z1653 u80 80) u92 92) u95 95) 96),Z2344,(R u121 Z2982 121)⟩,⟨(R Z720 u80 80),Z1821,Z2427,Z3317⟩,⟨(R (R u84 Z1037 84) u92 92),(R Z1983 u167 167),Z2659,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3914,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u21 Z1080 21),Z2028,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u84 Z187 84),Z4037,(R u84 Z187 84),(R u84 Z187 84)⟩,(R Z1340 u92 92),Z2217,(R u57 Z2915 57)⟩,⟨⟨Z507,Z4136,Z507,Z507⟩,Z1728,Z2372,(R u121 Z3132 121)⟩,⟨Z790,(R u37 Z1873 37),(R Z2485 u80 80),Z3495⟩⟩,⟨⟨⟨(R Z61 u130 130),Z3935,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u21 Z1133 21),Z2052,Z2794⟩,⟨⟨Z344,Z4083,Z344,Z344⟩,Z1500,(R Z2270 u124 124),(R u121 Z2934 121)⟩,⟨⟨(R (R Z613 u75 75) u80 80),Z4155,(R (R Z613 u75 75) u80 80),(R (R Z613 u75 75) u80 80)⟩,Z1763,Z2389,Z3205⟩,⟨(R u84 Z924 84),(R u101 (R Z1904 u69 69) 101),Z2588,Z3608⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3956,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u96 Z1216 96),(R u57 Z2080 57),Z2830⟩,⟨⟨(R Z455 u75 75),Z4101,(R Z455 u75 75),(R Z455 u75 75)⟩,(R u96 Z1540 96),(R u101 Z2317 101),(R u60 (R u57 Z2950 57) 60)⟩,⟨(R Z670 u69 69),Z1799,Z2412,(R Z3262 u95 95)⟩,⟨(R u91 Z982 91),(R u101 Z1940 101),Z2642,Z3668⟩⟩,⟨⟨⟨Z159,Z3980,Z159,Z159⟩,(R u121 Z1271 121),Z2162,Z2872⟩,⟨⟨Z488,Z4118,Z488,Z488⟩,(R u96 (R (R (R Z1657 u80 80) u92 92) u95 95) 96),Z2349,(R u60 (R u57 Z3002 57) 60)⟩,⟨Z727,(R (R Z1842 u44 44) u164 164),Z2432,Z3322⟩,⟨(R (R u84 Z1041 84) u92 92),(R u101 Z1988 101),Z2676,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3919,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1103 85),Z2034,Z2765⟩,⟨⟨Z285,Z4041,Z285,Z285⟩,(R (R u91 (R Z1391 u75 75) 91) u92 92),(R Z2221 u75 75),(R u57 Z2920 57)⟩,⟨⟨Z521,Z4141,Z521,Z521⟩,Z1735,Z2376,(R u121 Z3144 121)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1879 37),(R u57 Z2490 57),Z3505⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3940,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1156 85),Z2057,Z2802⟩,⟨⟨Z383,Z4087,Z383,Z383⟩,Z1519,(R Z2275 u124 124),(R u121 Z2938 121)⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z4161,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,Z1773,Z2394,Z3209⟩,⟨Z929,(R u37 Z1908 37),Z2592,Z3632⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3964,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u84 Z1221 84),(R u121 Z2102 121),Z2840⟩,⟨⟨Z469,Z4105,Z469,Z469⟩,Z1544,Z2332,(R u57 Z2954 57)⟩,⟨Z684,Z1809,Z2416,(R u96 Z3294 96)⟩,⟨(R u84 Z1021 84),(R u37 Z1959 37),Z2647,Z3742⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3993,(R u84 Z175 84),(R u84 Z175 84)⟩,Z1288,Z2167,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z495,Z4123,Z495,Z495⟩,(R u37 (R u1 Z1672 1) 37),Z2356,(R u121 Z3036 121)⟩,⟨Z743,Z1848,Z2444,Z3328⟩,⟨(R u21 Z1057 21),(R u101 Z1998 101),(R u84 Z2683 84),Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3927,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1107 85),Z2044,Z2770⟩,⟨⟨(R Z294 u69 69),Z4045,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1447,Z2253,(R u57 Z2924 57)⟩,⟨⟨Z565,Z4146,Z565,Z565⟩,Z1751,Z2380,Z3167⟩,⟨Z883,(R u101 Z1890 101),Z2541,Z3521⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3948,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1171 85),Z2061,Z2811⟩,⟨⟨(R Z403 u80 80),Z4091,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u96 Z1529 96),(R u37 Z2290 37),(R u121 Z2942 121)⟩,⟨Z648,Z1784,Z2400,(R (R Z3233 u64 64) u191 191)⟩,⟨(R u91 (R u84 Z967 84) 91),(R u101 Z1932 101),Z2606,Z3642⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3971,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u96 (R u84 Z1226 84) 96),Z2135,Z2850⟩,⟨⟨Z475,Z4109,Z475,Z475⟩,Z1569,Z2340,(R u121 Z2978 121)⟩,⟨Z706,Z1815,Z2421,(R u96 Z3305 96)⟩,⟨(R u84 Z1028 84),(R u37 Z1970 37),(R u60 Z2652 60),Z3773⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4001,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u28 Z1300 28),Z2188,Z2895⟩,⟨⟨Z499,Z4127,Z499,Z499⟩,(R u101 (R u65 Z1698 65) 101),Z2362,(R u121 (R u91 Z3040 91) 121)⟩,⟨(R (R (R Z773 u75 75) u80 80) u95 95),Z1861,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3424⟩,⟨(R u85 Z1064 85),Z2016,(R u84 Z2692 84),Z3901⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3910,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1076,Z2023,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u84 Z184 84),Z4013,(R u84 Z184 84),(R u84 Z184 84)⟩,(R Z1336 u92 92),(R (R Z2195 u44 44) u171 171),Z2909⟩,⟨⟨Z504,Z4133,Z504,Z504⟩,Z1724,Z2369,(R u57 Z3112 57)⟩,⟨Z784,Z1868,Z2482,Z3488⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3932,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1129,Z2049,Z2791⟩,⟨⟨Z334,Z4080,Z334,Z334⟩,(R u21 Z1462 21),Z2262,(R u121 Z2931 121)⟩,⟨⟨(R u28 Z582 28),Z4152,(R u28 Z582 28),(R u28 Z582 28)⟩,Z1758,Z2386,(R (R Z3184 u64 64) u190 190)⟩,⟨(R u84 Z921 84),(R u101 Z1896 101),(R Z2563 u178 178),Z3560⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3953,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u96 (R u84 Z1213 84) 96),(R u57 Z2070 57),Z2823⟩,⟨⟨(R u1 Z414 1),Z4096,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u96 Z1537 96),(R u101 Z2311 101),(R u60 (R u57 Z2947 57) 60)⟩,⟨Z660,Z1796,Z2408,(R Z3259 u95 95)⟩,⟨(R u84 Z972 84),(R u101 Z1937 101),(R Z2620 u179 179),Z3663⟩⟩,⟨⟨⟨Z152,Z3976,Z152,Z152⟩,(R Z1256 u27 27),Z2154,Z2858⟩,⟨⟨Z480,Z4115,Z480,Z480⟩,(R u96 (R (R Z1654 u92 92) u95 95) 96),Z2345,Z2999⟩,⟨(R Z721 u80 80),Z1822,Z2428,Z3318⟩,⟨(R u84 Z1038 84),(R u101 Z1985 101),(R u60 Z2661 60),Z3822⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3916,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u21 Z1081 21),Z2029,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z189,Z4038,Z189,Z189⟩,(R (R (R u91 (R Z1388 u75 75) 91) u92 92) u95 95),(R Z2218 u75 75),(R u57 Z2916 57)⟩,⟨⟨Z510,Z4137,Z510,Z510⟩,Z1729,Z2373,(R u121 Z3137 121)⟩,⟨Z792,(R u37 Z1874 37),(R Z2486 u80 80),Z3500⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3936,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1140 21),Z2054,Z2795⟩,⟨⟨(R Z349 u69 69),Z4084,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1507,(R Z2272 u124 124),(R u121 Z2935 121)⟩,⟨⟨(R (R (R Z614 u75 75) u80 80) u92 92),Z4158,(R (R (R Z614 u75 75) u80 80) u92 92),(R (R (R Z614 u75 75) u80 80) u92 92)⟩,Z1765,Z2390,Z3206⟩,⟨(R u84 Z925 84),Z1905,Z2589,Z3609⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3957,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u96 Z1217 96),(R u121 Z2093 121),Z2837⟩,⟨⟨Z459,Z4102,Z459,Z459⟩,(R u96 Z1541 96),Z2325,(R u57 Z2951 57)⟩,⟨Z671,Z1800,Z2413,(R Z3263 u95 95)⟩,⟨(R u84 Z1016 84),(R u101 Z1941 101),Z2644,Z3670⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3983,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u121 (R u91 Z1274 91) 121),Z2164,Z2875⟩,⟨⟨Z489,Z4119,Z489,Z489⟩,(R u96 (R (R Z1658 u80 80) u92 92) 96),Z2351,(R u57 Z3010 57)⟩,⟨Z730,(R (R Z1843 u44 44) u164 164),Z2435,Z3323⟩,⟨(R u21 Z1048 21),(R u101 Z1995 101),(R u84 Z2677 84),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3920,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1104 85),Z2035,Z2766⟩,⟨⟨Z287,Z4042,Z287,Z287⟩,(R (R (R u91 (R Z1392 u75 75) 91) u92 92) u95 95),(R Z2222 u75 75),(R u57 Z2921 57)⟩,⟨⟨Z525,Z4142,Z525,Z525⟩,Z1737,Z2377,(R u121 Z3150 121)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1882 37),Z2511,Z3506⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3941,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1159 85),Z2058,Z2803⟩,⟨⟨Z389,Z4088,Z389,Z389⟩,Z1520,Z2276,(R u121 Z2939 121)⟩,⟨⟨(R Z644 u5 5),Z4163,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1774,Z2395,Z3210⟩,⟨(R Z934 u81 81),(R u37 Z1910 37),Z2593,Z3635⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3968,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u96 Z1222 96),(R u121 Z2106 121),Z2841⟩,⟨⟨Z470,Z4106,Z470,Z470⟩,Z1545,Z2333,(R u57 Z2955 57)⟩,⟨Z687,Z1811,Z2417,(R u96 Z3299 96)⟩,⟨(R u84 Z1022 84),(R u37 Z1960 37),Z2648,Z3746⟩⟩,⟨⟨⟨Z176,Z3995,Z176,Z176⟩,(R u28 Z1289 28),Z2168,(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z496,Z4124,Z496,Z496⟩,(R u37 (R u1 Z1677 1) 37),Z2358,(R u121 Z3037 121)⟩,⟨Z765,Z1853,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3355⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1999 101),Z2685,Z3896⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3928,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u85 Z1109 85),Z2045,Z2771⟩,⟨⟨(R Z296 u69 69),Z4046,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1449 21),Z2254,(R u57 Z2925 57)⟩,⟨⟨Z566,Z4147,Z566,Z566⟩,Z1752,Z2381,(R (R Z3179 u64 64) u190 190)⟩,⟨Z901,(R u101 Z1891 101),Z2547,Z3524⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3949,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1182,Z2062,Z2812⟩,⟨⟨(R Z404 u80 80),Z4092,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u96 Z1530 96),(R Z2299 u173 173),(R u121 Z2943 121)⟩,⟨Z650,Z1785,Z2401,(R (R Z3234 u64 64) u191 191)⟩,⟨(R u84 Z968 84),(R u101 Z1933 101),(R Z2615 u179 179),Z3644⟩⟩,⟨⟨⟨Z141,Z3972,Z141,Z141⟩,(R u84 Z1227 84),(R (R Z2138 u44 44) u170 170),Z2851⟩,⟨⟨Z476,Z4110,Z476,Z476⟩,Z1573,Z2341,(R u121 Z2979 121)⟩,⟨Z715,Z1817,Z2424,(R u96 Z3306 96)⟩,⟨(R u84 Z1031 84),(R u37 Z1971 37),Z2653,Z3774⟩⟩,⟨⟨⟨Z180,Z4003,Z180,Z180⟩,(R u28 Z1302 28),(R (R Z2191 u44 44) u171 171),Z2899⟩,⟨⟨Z500,Z4128,Z500,Z500⟩,(R u101 (R u65 Z1703 65) 101),Z2365,(R u121 (R u91 Z3041 91) 121)⟩,⟨(R (R Z774 u80 80) u95 95),Z1862,Z2462,Z3427⟩,⟨(R u85 Z1066 85),Z2017,(R Z2694 u124 124),Z3905⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3911,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1077 21),Z2025,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z185,Z4015,Z185,Z185⟩,(R Z1337 u92 92),Z2201,Z2910⟩,⟨⟨Z505,Z4134,Z505,Z505⟩,Z1726,Z2370,(R u57 Z3117 57)⟩,⟨Z786,Z1869,(R Z2483 u80 80),Z3491⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3933,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1130 21),Z2050,Z2792⟩,⟨⟨Z335,Z4081,Z335,Z335⟩,(R u85 Z1481 85),Z2264,(R u121 Z2932 121)⟩,⟨⟨(R (R Z587 u44 44) u140 140),Z4153,(R (R Z587 u44 44) u140 140),(R (R Z587 u44 44) u140 140)⟩,Z1760,Z2387,Z3199⟩,⟨(R u84 Z922 84),(R u101 Z1898 101),(R Z2565 u178 178),Z3598⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3954,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u84 Z1214 84),(R u57 Z2074 57),Z2824⟩,⟨⟨(R u65 Z437 65),Z4099,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u96 Z1538 96),(R u101 Z2313 101),(R u60 (R u57 Z2948 57) 60)⟩,⟨(R Z668 u69 69),Z1797,Z2409,(R Z3260 u95 95)⟩,⟨(R u91 Z979 91),(R u101 Z1938 101),Z2626,Z3665⟩⟩,⟨⟨⟨Z154,Z3977,Z154,Z154⟩,(R u121 (R u91 Z1265 91) 121),Z2158,Z2859⟩,⟨⟨Z484,Z4116,Z484,Z484⟩,(R u96 (R (R (R Z1655 u80 80) u92 92) u95 95) 96),Z2346,(R u60 (R u57 Z3000 57) 60)⟩,⟨(R Z723 u80 80),Z1825,Z2429,Z3319⟩,⟨(R (R u84 Z1039 84) u92 92),(R u101 Z1986 101),(R u60 Z2664 60),Z3823⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3917,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1083 21),Z2030,Z2753⟩,⟨⟨Z247,Z4039,Z247,Z247⟩,(R (R (R u91 Z1389 91) u92 92) u95 95),(R Z2219 u75 75),(R u57 Z2917 57)⟩,⟨⟨Z516,Z4139,Z516,Z516⟩,Z1732,Z2374,(R u121 Z3138 121)⟩,⟨Z795,(R u37 Z1875 37),(R Z2487 u80 80),Z3501⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3938,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1142 21),Z2055,Z2796⟩,⟨⟨(R Z352 u69 69),Z4085,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1510,(R Z2273 u124 124),(R u121 Z2936 121)⟩,⟨⟨(R (R Z615 u75 75) u92 92),Z4159,(R (R Z615 u75 75) u92 92),(R (R Z615 u75 75) u92 92)⟩,Z1770,Z2391,Z3207⟩,⟨Z927,(R u37 Z1906 37),Z2590,Z3611⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3959,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u96 (R u84 Z1219 84) 96),(R u121 Z2096 121),Z2838⟩,⟨⟨Z460,Z4103,Z460,Z460⟩,(R u96 Z1542 96),Z2329,(R u57 Z2952 57)⟩,⟨Z674,Z1801,Z2414,Z3292⟩,⟨(R u84 Z1018 84),Z1957,Z2645,Z3689⟩⟩,⟨⟨⟨Z172,Z3989,Z172,Z172⟩,(R u121 (R u91 Z1277 91) 121),Z2165,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z491,Z4120,Z491,Z491⟩,Z1659,Z2353,(R u57 Z3011 57)⟩,⟨Z734,(R (R Z1844 u44 44) u164 164),Z2437,Z3325⟩,⟨(R u21 Z1050 21),(R u101 Z1996 101),Z2679,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3923,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1105 85),Z2042,Z2767⟩,⟨⟨Z288,Z4043,Z288,Z288⟩,(R (R u91 (R Z1393 u75 75) 91) u95 95),Z2250,(R u57 Z2922 57)⟩,⟨⟨Z530,Z4143,Z530,Z530⟩,Z1749,Z2378,Z3158⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 (R Z1888 u5 5) 37),(R u121 Z2516 121),Z3517⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3944,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1167 85),Z2059,Z2804⟩,⟨⟨(R Z400 u80 80),Z4089,(R Z400 u80 80),(R Z400 u80 80)⟩,(R Z1521 u32 32),(R u37 Z2278 37),(R u121 Z2940 121)⟩,⟨⟨Z645,Z4164,Z645,Z645⟩,Z1775,Z2398,Z3211⟩,⟨Z936,(R u37 Z1911 37),Z2594,Z3639⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3969,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u96 Z1223 96),(R u121 Z2109 121),Z2842⟩,⟨⟨Z472,Z4107,Z472,Z472⟩,Z1546,Z2335,(R u57 Z2956 57)⟩,⟨(R Z693 u142 142),Z1813,Z2418,(R u96 Z3300 96)⟩,⟨(R u84 Z1025 84),(R u37 Z1961 37),(R u60 Z2649 60),Z3752⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3997,(R u84 Z177 84),(R u84 Z177 84)⟩,Z1294,Z2169,Z2887⟩,⟨⟨Z497,Z4125,Z497,Z497⟩,(R u37 (R u1 Z1678 1) 37),Z2359,(R u121 (R u91 Z3038 91) 121)⟩,⟨(R (R (R Z771 u75 75) u80 80) u95 95),Z1855,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3412⟩,⟨(R u85 Z1060 85),(R u101 Z2000 101),(R u84 Z2686 84),Z3897⟩⟩⟩,⟨⟨⟨⟨Z35,Z3929,Z35,Z35⟩,(R u85 Z1110 85),Z2046,Z2776⟩,⟨⟨(R Z298 u69 69),Z4048,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1455 21),Z2256,(R u57 Z2926 57)⟩,⟨⟨Z570,Z4148,Z570,Z570⟩,Z1753,Z2382,(R (R Z3180 u64 64) u190 190)⟩,⟨Z903,(R u101 Z1892 101),Z2553,Z3525⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3950,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1192,Z2063,Z2813⟩,⟨⟨(R Z405 u80 80),Z4093,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1532,(R u101 Z2304 101),(R u121 Z2944 121)⟩,⟨Z651,Z1787,Z2402,(R (R Z3235 u64 64) u191 191)⟩,⟨(R u84 Z969 84),(R u101 Z1934 101),(R Z2616 u179 179),Z3645⟩⟩,⟨⟨⟨Z146,Z3973,Z146,Z146⟩,(R u96 Z1228 96),(R (R Z2140 u44 44) u170 170),Z2852⟩,⟨⟨Z477,Z4112,Z477,Z477⟩,(R (R Z1574 u27 27) u32 32),Z2342,(R u121 Z2980 121)⟩,⟨(R Z718 u80 80),Z1818,Z2425,(R u96 Z3310 96)⟩,⟨(R u84 Z1034 84),(R u37 Z1972 37),(R u60 Z2655 60),Z3810⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4005,(R u84 Z181 84),(R u84 Z181 84)⟩,Z1305,(R (R Z2192 u44 44) u171 171),Z2901⟩,⟨⟨Z501,Z4129,Z501,Z501⟩,(R u101 (R u65 Z1704 65) 101),Z2366,Z3105⟩,⟨(R (R (R Z775 u75 75) u80 80) u95 95),Z1865,Z2472,Z3430⟩,⟨(R u85 Z1068 85),Z2019,(R u37 (R u21 Z2710 21) 37),Z3906⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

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
private def s2740289 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 126458870415456) (lf 57349) (lf 57349)) (lf 33538661834773) (lf 14967070931) (lf 974935)) (node (lf 92919001391241) (lf 7822338331541218279556) (lf 1843297) (lf 3326247)) (node (lf 10256524826167014998022) (lf 1925339) (lf 7047258185) (lf 10201423896)) (node (lf 15503515783) (lf 8265082710607389065360) (lf 1974385) (lf 138549740404776))) (node (node (node (lf 1409359877) (lf 16107044971) (lf 1409359877) (lf 1409359877)) (lf 68723570860085) (lf 68725718556749) (lf 2072701)) (node (lf 936845489248239752) (lf 127008023060679) (lf 1153045214564909264) (lf 3244363)) (node (lf 1286173) (lf 15906611405) (lf 132506789159081) (lf 126454307012636)) (node (lf 1044928033423917192) (lf 1744981) (lf 958563) (lf 13423370312))) (node (node (lf 1105927) (lf 1548465) (lf 123709890863261) (lf 9335178535360133824700)) (node (lf 29139004465157) (lf 468418346611163144) (lf 8707908163813707907236) (lf 3252619)) (node (lf 53328528793617) (lf 14966972615) (lf 62129722662989) (lf 15435874334)) (node (lf 12684992677) (lf 1761367) (lf 2056439) (lf 16912449603))) (node (node (lf 40133852209157) (lf 55531042054213) (lf 69825498701911) (lf 3252619)) (node (lf 117110136316053) (lf 8560262142083443769480) (lf 9076843046387410583718) (lf 131951059927056)) (node (lf 125905692598437) (lf 101553901350691461298487312) (lf 9298240007368015970476) (lf 1925155)) (node (lf 97318390276241) (lf 119311441764505) (lf 8389566565) (lf 125358553464916)))) (node (node (node (node (lf 286727) (lf 138553498501216) (lf 286727) (lf 286727)) (lf 846776247694688404) (lf 53332555817045) (lf 16577781975)) (node (lf 7379454313395251101828) (lf 47834058006599) (lf 53332622934096) (lf 3326251)) (node (lf 119307280490633) (lf 6241787981) (lf 7584161833) (lf 10201579544)) (node (lf 2751782949) (lf 5839167571) (lf 508967238281003088) (lf 109963242962996))) (node (node (node (lf 4630814725) (lf 1032299) (lf 4630814725) (lf 4630814725)) (lf 68723570745373) (lf 105181121531399715726917660) (lf 563017031415988284)) (node (lf 1812127763) (lf 118211393151111) (lf 106993846205060452603936802) (lf 3178833)) (node (lf 3394471143134332092428) (lf 6376005711) (lf 1080992018976014504) (lf 138548935098396)) (node (lf 1925293) (lf 522468140014780436) (lf 974931) (lf 14362894422))) (node (node (lf 4764917767) (lf 1597507) (lf 139103053717661) (lf 69827176611934)) (node (lf 83417800140907063963435012) (lf 119311039013063) (lf 1892455) (lf 85771570872336)) (node (lf 53328528744465) (lf 16040714383) (lf 68726792429645) (lf 1032222)) (node (lf 15906218125) (lf 531472590289027094) (lf 2056419) (lf 116561655005256))) (node (node (lf 40134926082057) (lf 55531042021381) (lf 69825498701855) (lf 3350935)) (node (lf 117110136283269) (lf 647235) (lf 62129454243941) (lf 10200793112)) (node (lf 99517413499013) (lf 132506252353743) (lf 62129856897103) (lf 98967321215016)) (node (lf 11879653521) (lf 123709622493385) (lf 7852564533) (lf 131955623329876)))) (node (node (node (node (lf 1106053) (lf 131956697071716) (lf 1106053) (lf 1106053)) (lf 1098981675319459988) (lf 51133398294557) (lf 2056315)) (node (lf 112710479126669) (lf 56629748359175) (lf 123709890961617) (lf 3178821)) (node (lf 118757524668552) (lf 7315628109) (lf 128108608659657) (lf 98966515908636)) (node (lf 97318121824421) (lf 5839151123) (lf 141303419314385) (lf 125356405981236))) (node (node (node (lf 11074084997) (lf 16912466044) (lf 11074084997) (lf 11074084997)) (lf 12684992669) (lf 123709890977949) (lf 141304224653533)) (node (lf 1220629) (lf 8486466154191170060422) (lf 59930162520133) (lf 3318163)) (node (lf 990895282651873428) (lf 5302181903) (lf 876643) (lf 12080021534)) (node (lf 4094042157) (lf 121510599237781) (lf 1007667) (lf 15302418532))) (node (node (lf 11208351879) (lf 811075) (lf 9298167940976811344028) (lf 17249050865)) (node (lf 99516339626131) (lf 119311039013061) (lf 4353927054535982596134) (lf 98965710602256)) (node (lf 811043) (lf 62128917192783) (lf 110016824868412175078228012) (lf 1597475)) (node (lf 7449468967) (lf 9076798002144061571270) (lf 1859763) (lf 126457259802696))) (node (node (lf 92919001325703) (lf 117111747322053) (lf 69825364418639) (lf 3211543)) (node (lf 7822230218758660702340) (lf 1695949) (lf 7584161895) (lf 10201096216)) (node (lf 1026915284316102788) (lf 114912724066449) (lf 69826438291535) (lf 116559507521576)) (node (lf 1080961228892078224) (lf 1008925627905638600) (lf 16980549813) (lf 125358687682646)))) (node (node (node (node (lf 1597575) (lf 15772467302) (lf 1597575) (lf 1597575)) (lf 434201) (lf 53332555767837) (lf 8523833435)) (node (lf 13825597574) (lf 98531217785703672605851654) (lf 9445746397716005191888) (lf 3227975)) (node (lf 10404369013426501148690) (lf 14027432077) (lf 128108608430249) (lf 116558702215196)) (node (lf 128104984289445) (lf 14698602707) (lf 9445818464107209818288) (lf 131953475846196))) (node (node (lf 13221601413) (lf 139100905971885) (lf 123709890928845) (lf 9445872513900345131228)) (node (lf 15944596496389) (lf 44535120453641) (lf 4280131071041755185188) (lf 3211631)) (node (lf 423355959239426062) (lf 14027448519) (lf 1925347) (lf 14227767326)) (node (lf 7315365933) (lf 9003002018649834406036) (lf 2056437) (lf 1597547))) (node (node (lf 40133315338247) (lf 1859779) (lf 53332690034775) (lf 3162371)) (node (lf 99516339658901) (lf 8560262142083443769540) (lf 128108608413863) (lf 117657408552976)) (node (lf 55528894275589) (lf 53331750363153) (lf 139104396091565) (lf 15033172003)) (node (lf 62125695672337) (lf 1108007568621101254) (lf 1024117) (lf 138551887888456))) (node (node (lf 110510650499205) (lf 117111478853765) (lf 123710025195735) (lf 3227941)) (node (lf 47830836387863) (lf 1695939) (lf 7047274537) (lf 117657945423896)) (node (lf 10846892702916925472774) (lf 123709085524113) (lf 110621361578709332567638062) (lf 126455112319016)) (node (lf 1482931) (lf 6376104027) (lf 1135041811574325428) (lf 131955757547606))))) (node (node (node (node (node (lf 286725) (lf 15033262176) (lf 286725) (lf 286725)) (lf 3557072917) (lf 16846151899) (lf 8523800679)) (node (lf 110511187435657) (lf 8412634141899923931268) (lf 53332690051153) (lf 3162411)) (node (lf 1253401) (lf 1053962173398220994) (lf 7047258153) (lf 15771828248)) (node (lf 126455112851590) (lf 8855378520966094717072) (lf 62129856946257) (lf 11275321384))) (node (node (node (lf 4630585349) (lf 16108052592) (lf 4630585349) (lf 4630585349)) (lf 68723570860061) (lf 51132995575837) (lf 68727732019293)) (node (lf 1204243) (lf 118210990497927) (lf 1153045214430691536) (lf 3260747)) (node (lf 51129505521685) (lf 15906480269) (lf 1080992019110461640) (lf 10469859356)) (node (lf 1044931881915957384) (lf 51132995625029) (lf 958547) (lf 14227767363))) (node (node (lf 1543577607) (lf 2105533) (lf 139103322218653) (lf 9445872510601273245884)) (node (lf 46731190509573) (lf 468418346611146760) (lf 9003056068993060733092) (lf 3187075)) (node (lf 18143888220177) (lf 16040714439) (lf 62129722662957) (lf 1925150)) (node (lf 11611185293) (lf 531476438915366982) (lf 2023651) (lf 16913031292))) (node (node (lf 40134925950981) (lf 46734143692805) (lf 53332690001951) (lf 3260675)) (node (lf 99516339626117) (lf 8560262142083443753096) (lf 9076870068535266164902) (lf 138548129792016)) (node (lf 99517145063557) (lf 123709085573321) (lf 9298226494919463764140) (lf 16107044899)) (node (lf 132503030833321) (lf 123709622509769) (lf 8389566549) (lf 126458065109076)))) (node (node (node (node (lf 548871) (lf 15033417824) (lf 548871) (lf 548871)) (lf 1098981675319574692) (lf 68725987057755) (lf 2023655)) (node (lf 1155085) (lf 56630151028807) (lf 53332622934048) (lf 3326257)) (node (lf 10268868744) (lf 7315529805) (lf 62129453998121) (lf 10469228572)) (node (lf 3288670245) (lf 6107603027) (lf 508967238281003056) (lf 116560312827956))) (node (node (node (lf 2508919334607006007301) (lf 1925246) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 12685058221) (lf 105181121517887267174711324) (lf 563017030879117372)) (node (lf 12013707411) (lf 127008023044231) (lf 15504023779) (lf 3342673)) (node (lf 121506572230797) (lf 7449747535) (lf 1925227) (lf 10470015004)) (node (lf 1917100) (lf 522464291522641940) (lf 974899) (lf 15033172035))) (node (node (lf 4765048839) (lf 565315) (lf 139103053652125) (lf 69827176546398)) (node (lf 86321931657363) (lf 128107668906183) (lf 61029942616135) (lf 9663922192)) (node (lf 303139) (lf 1712209) (lf 68726792429613) (lf 11274616867)) (node (lf 8707709976289488437388) (lf 531476438915268630) (lf 2056403) (lf 117661166649416))) (node (node (lf 79790579942186610048679940) (lf 97926090784102505085681668) (lf 69825364451415) (lf 3260681)) (node (lf 6641530511650192507012) (lf 745551) (lf 7047274597) (lf 10200834072)) (node (lf 125906229502117) (lf 123709085573265) (lf 62129856897071) (lf 11274838056)) (node (lf 16174686377) (lf 123709622493337) (lf 7852433461) (lf 138552693194836)))) (node (node (node (node (lf 1204357) (lf 138553766936676) (lf 1204357) (lf 1204357)) (lf 2023591) (lf 68725718605853) (lf 8523849851)) (node (lf 112711552868493) (lf 56630687948871) (lf 141302345474265) (lf 3227973)) (node (lf 14496768136) (lf 14027432133) (lf 128108608659625) (lf 10469531676)) (node (lf 92919941079177) (lf 14430150867) (lf 9445818464107210014928) (lf 126455917625396))) (node (node (lf 13221568645) (lf 16980091053) (lf 139103053766869) (lf 141304224653501)) (node (lf 15944596496403) (lf 8486466157489704943750) (lf 4280131071041755430980) (lf 3309923)) (node (lf 990895282651873420) (lf 7449862223) (lf 1007723) (lf 548894)) (node (lf 7315267629) (lf 134705007206549) (lf 811091) (lf 15435874371))) (node (node (lf 13355835527) (lf 1614019) (lf 9298167940976811278492) (lf 17249050849)) (node (lf 117108525670547) (lf 128107668906181) (lf 4353900032388126785574) (lf 13087408144)) (node (lf 1351717) (lf 53331750395977) (lf 139104396091621) (lf 13422362659)) (node (lf 1450033) (lf 999917878962176198) (lf 1728691) (lf 13422649416))) (node (node (lf 110511187370119) (lf 125907840344261) (lf 52232641437727) (lf 3277079)) (node (lf 7822230220957683957892) (lf 1679555) (lf 62129454243913) (lf 13087473688)) (node (lf 1026919682362613892) (lf 132506252353741) (lf 69826438291503) (lf 117659019165736)) (node (lf 1466419) (lf 1008925627905638552) (lf 16443547861) (lf 126458199326806)))) (node (node (node (node (lf 1597587) (lf 131956831289446) (lf 1597587) (lf 1597587)) (lf 335897) (lf 68725987057741) (lf 8523833403)) (node (lf 792713258540826760) (lf 98531217821735768159698950) (lf 1013431976714764496) (lf 3342663)) (node (lf 120407060603027) (lf 14832738501) (lf 132506789388489) (lf 117658213859356)) (node (lf 128104447385737) (lf 14430134419) (lf 9445818464106941382832) (lf 138550545711156))) (node (node (lf 11074183301) (lf 139100905971869) (lf 139103322218709) (lf 9445872513900345131196)) (node (lf 46731190542357) (lf 44535120437257) (lf 128108474179749) (lf 3260783)) (node (lf 53328528793629) (lf 14966989007) (lf 2056427) (lf 14362001438)) (node (lf 11879686309) (lf 9002984002601856041108) (lf 2007267) (lf 1925315))) (node (node (lf 40133852209159) (lf 1613893) (lf 69825498701915) (lf 3187075)) (node (lf 117108525703317) (lf 7969930299079227113608) (lf 131407143297191) (lf 123154966773776)) (node (lf 88253503491431971867082756) (lf 62127843385361) (lf 139104127590605) (lf 15301640227)) (node (lf 62125695639569) (lf 1108007568553951430) (lf 958565) (lf 13422805064))) (node (node (lf 92919001325701) (lf 125907571875973) (lf 123710025162959) (lf 3309861)) (node (lf 47830433718279) (lf 1794255) (lf 7584161893) (lf 123155503644696)) (node (lf 11342766215) (lf 132505178546321) (lf 132507192058063) (lf 11275165736)) (node (lf 12148170899) (lf 14967087323) (lf 2023543) (lf 138552827412566))))) (node (node (node (node (node (lf 548869) (lf 15772418144) (lf 548869) (lf 548869)) (lf 33538661720085) (lf 16846119067) (lf 8523800663)) (node (lf 110512261177481) (lf 8412670172895966150788) (lf 53332690051105) (lf 3244331)) (node (lf 18143619768341) (lf 1679437) (lf 57731139051561) (lf 131951596797976)) (node (lf 1384489) (lf 8855446076609906966672) (lf 62129722695729) (lf 12080144436))) (node (node (node (lf 2483200005) (lf 16912449643) (lf 2483200005) (lf 2483200005)) (lf 68723570810925) (lf 68725718556701) (lf 563017031416119388)) (node (lf 1543675923) (lf 127007083520135) (lf 1859683) (lf 3293515)) (node (lf 51131384602653) (lf 1695823) (lf 1080992019110461608) (lf 15771861020)) (node (lf 1044931881915941000) (lf 51132995510293) (lf 1007735) (lf 14228676692))) (node (node (lf 4764803079) (lf 2105521) (lf 139103053717709) (lf 572024230805094494)) (node (lf 46732801187861) (lf 119310502125765) (lf 9003074083391570215076) (lf 3219847)) (node (lf 53328528777241) (lf 13893165199) (lf 68727060930637) (lf 16107044894)) (node (lf 15906218149) (lf 423386199232135190) (lf 2023635) (lf 1032259))) (node (node (lf 40133852274697) (lf 55530236715013) (lf 69825498701903) (lf 3293443)) (node (lf 117108525670533) (lf 647245) (lf 9076870067985174806694) (lf 9664708624)) (node (lf 125906229469349) (lf 132505178595529) (lf 1957999) (lf 16912449571)) (node (lf 11879686289) (lf 123709622509721) (lf 8389566517) (lf 14227955796)))) (node (node (node (node (lf 548883) (lf 126459138850916) (lf 548883) (lf 548883)) (lf 1098981675319574676) (lf 53332555816989) (lf 2023639)) (node (lf 86321394720901) (lf 56630687899719) (lf 53332622835744) (lf 3326259)) (node (lf 118757524668552) (lf 6241755205) (lf 7047028777) (lf 10469269532)) (node (lf 3288670217) (lf 5704933395) (lf 508967238012370992) (lf 117659824472116))) (node (node (node (lf 9463472261) (lf 138554572243056) (lf 9463472261) (lf 9463472261)) (lf 12685058205) (lf 123709890978005) (lf 563013732344234044)) (node (lf 14161191059) (lf 7896134315035445444742) (lf 1053968771944571074) (lf 3178845)) (node (lf 121506572181645) (lf 6375989319) (lf 893035) (lf 286750)) (node (lf 1417261) (lf 522468140014665748) (lf 1007715) (lf 15033983072))) (node (node (lf 11208302727) (lf 581699) (lf 9298167940976811344076) (lf 69826908110942)) (node (lf 99516071190675) (lf 119310502125705) (lf 61029808136231) (lf 9663963152)) (node (lf 319523) (lf 53331750412361) (lf 110016382146554406048989228) (lf 12080021539)) (node (lf 3288719399) (lf 119311441748167) (lf 2056371) (lf 123158724870216))) (node (node (lf 84122371432583) (lf 97926681079912863791333380) (lf 52232909938719) (lf 3178773)) (node (lf 7822122132367603810436) (lf 745539) (lf 57731273498697) (lf 92369177608216)) (node (lf 125906229436549) (lf 123709085556937) (lf 69826572574799) (lf 13087604776)) (node (lf 132503030800529) (lf 119311307448473) (lf 16980549861) (lf 14228111444)))) (node (node (node (node (lf 1597573) (lf 15301853284) (lf 1597573) (lf 1597573)) (lf 16510238886) (lf 53332555767885) (lf 8389615707)) (node (lf 918828891648401540) (lf 56630687883271) (lf 141302345474257) (lf 3162439)) (node (lf 118757524668552) (lf 14832771277) (lf 132506789404873) (lf 13087506460)) (node (lf 128104447402121) (lf 14698586323) (lf 9445818464107210014896) (lf 12080472116))) (node (node (lf 10000375941) (lf 16980091037) (lf 121510733455517) (lf 141304224522429)) (node (lf 46731190509587) (lf 1646665) (lf 4280131071041755430948) (lf 3178861)) (node (lf 990895282651824268) (lf 7449731087) (lf 1941739) (lf 1597470)) (node (lf 4094009381) (lf 9003002018649834406084) (lf 4501537042519412064306) (lf 15436636262))) (node (node (lf 13356032135) (lf 1630403) (lf 9298167940976408625308) (lf 17248952545)) (node (lf 117110136283283) (lf 119310502109321) (lf 4353927054535982366758) (lf 109960827043856)) (node (lf 55528894308389) (lf 62128917192781) (lf 132507057823949) (lf 14227767331)) (node (lf 62125695688721) (lf 1108007568621101266) (lf 9224480056518695862450) (lf 15772221512))) (node (node (lf 110512261111943) (lf 112713432342661) (lf 69825364418591) (lf 3326231)) (node (lf 7822230220957885309060) (lf 1794253) (lf 62129454243881) (lf 109961363914776)) (node (lf 1026919682631049348) (lf 123709085556881) (lf 69826438094895) (lf 123156577386536)) (node (lf 3959857203) (lf 977398781112287384) (lf 16443547829) (lf 14362173526)))) (node (node (node (node (lf 106662426886276) (lf 138553901154406) (lf 106662426886276) (lf 106662426886276)) (lf 4094124059) (lf 53332555702301) (lf 16980599003)) (node (lf 936845489248256140) (lf 118211393167559) (lf 1153045214564942040) (lf 3162443)) (node (lf 14631010459) (lf 15906480325) (lf 132506789388457) (lf 123155772080156)) (node (lf 792726454291169416) (lf 14698569875) (lf 9445818463007429755056) (lf 12080627764))) (node (node (lf 13221666949) (lf 139100905906333) (lf 123709890928797) (lf 9445872513900345000124)) (node (lf 46730922074117) (lf 468418346611163204) (lf 9003074085041039229124) (lf 3285391)) (node (lf 18144022437905) (lf 16040730831) (lf 1941613) (lf 15033171998)) (node (lf 12685025453) (lf 9003002017000365523092) (lf 2007251) (lf 16107044931))) (node (node (lf 40134925950983) (lf 46734412161093) (lf 53332690034719) (lf 3195139)) (node (lf 99516071190661) (lf 8560226109437932765320) (lf 9076870068535266394310) (lf 126453501706256)) (node (lf 99517413531813) (lf 62128917192721) (lf 139104127590573) (lf 15435874339)) (node (lf 11215841098488869093392) (lf 123709622509781) (lf 958549) (lf 117661971955796))) (node (node (lf 110511187370117) (lf 125908377247941) (lf 123160269373646) (lf 3227943)) (node (lf 47830836371475) (lf 1925327) (lf 62129454227529) (lf 125354526933016)) (node (lf 15503532199) (lf 132506252353681) (lf 131957436268750) (lf 15771959336)) (node (lf 1466515) (lf 14832853203) (lf 1040503) (lf 14362329174))))) (node (node (node (node (node (lf 155655) (lf 131956428636256) (lf 155655) (lf 155655)) (lf 4279914870218672078868) (lf 1810525) (lf 7986798679)) (node (lf 110512261243017) (lf 1630279) (lf 53332689952801) (lf 3309867)) (node (lf 144128933447761928) (lf 5436448837) (lf 7584161865) (lf 138548666662936)) (node (lf 26940786663461) (lf 1728595) (lf 62129722499121) (lf 13087703092))) (node (node (node (lf 4630683653) (lf 16913358972) (lf 4630683653) (lf 4630683653)) (lf 68723570810909) (lf 68725718491165) (lf 563017031416119356)) (node (lf 3422724115) (lf 127008023109831) (lf 6913040483) (lf 3342667)) (node (lf 3394345040695296950284) (lf 5436465223) (lf 1080992019110232232) (lf 131951865233436)) (node (lf 10994736881380318609442) (lf 522468140014780484) (lf 974947) (lf 14362001475))) (node (node (lf 2617434119) (lf 17181409456) (lf 121510330736797) (lf 69827176611950)) (node (lf 46732801122309) (lf 110514274869385) (lf 9003074085041038983332) (lf 83572547584016)) (node (lf 53328528777233) (lf 16040845519) (lf 68727060930605) (lf 16912449566)) (node (lf 15906349229) (lf 531476438915366934) (lf 2023603) (lf 1597566))) (node (node (lf 40134926016521) (lf 55531042086981) (lf 53332689936415) (lf 3326211)) (node (lf 117110136348821) (lf 630851) (lf 1908841) (lf 85772107743256)) (node (lf 125905424130181) (lf 114912858284177) (lf 69826572574823) (lf 1032227)) (node (lf 16174686381) (lf 119311441666201) (lf 7852564565) (lf 15772319828)))) (node (node (node (node (lf 9518817198302440767492) (lf 15772450916) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1098977826827436180) (lf 68725718605909) (lf 974953)) (node (lf 95118293082253) (lf 47833655336967) (lf 53332488618016) (lf 3350935)) (node (lf 14496768148) (lf 7315497029) (lf 132506789404901) (lf 92369446043676)) (node (lf 3837138962656239321096) (lf 6107619411) (lf 508966138500743216) (lf 123157382692916))) (node (node (node (lf 10000343173) (lf 16107159664) (lf 10000343173) (lf 10000343173)) (lf 16980091061) (lf 139103322218715) (lf 141304224768221)) (node (lf 945853788618653843) (lf 8486430125394151096454) (lf 1876069) (lf 3277149)) (node (lf 846763051944411276) (lf 7449731143) (lf 909419) (lf 11274616862)) (node (lf 3288703013) (lf 119311307530389) (lf 1007699) (lf 15301640259))) (node (node (lf 13355786375) (lf 680003) (lf 8265136760400524181660) (lf 141304224686305)) (node (lf 117108257235091) (lf 128106595147913) (lf 4353927054535982596166) (lf 92368640737296)) (node (lf 417827) (lf 62127843434569) (lf 110016824881924623630434348) (lf 548899)) (node (lf 7449485359) (lf 122610110881991) (lf 1859795) (lf 125357748158536))) (node (node (lf 92918464454791) (lf 97926681115943859833552900) (lf 69825364451359) (lf 3326229)) (node (lf 7822230220957885309074) (lf 12175328519692063703106) (lf 57731273498665) (lf 98966247473176)) (node (lf 810742502202318980) (lf 132505178579145) (lf 69826572574767) (lf 109962437656616)) (node (lf 16174686353) (lf 123709622395033) (lf 16980549845) (lf 123159664394326)))) (node (node (node (node (lf 1204359) (lf 15435915366) (lf 1204359) (lf 1204359)) (lf 434217) (lf 68725987057749) (lf 8389615675)) (node (lf 1171471) (lf 98530627489893313900199942) (lf 141302345441489) (lf 3211591)) (node (lf 10404369013426366930962) (lf 15906513101) (lf 132506789404841) (lf 109961632350236)) (node (lf 97318121808009) (lf 14295916691) (lf 8892402629997261095088) (lf 15772057652))) (node (node (lf 11074117765) (lf 103915996946589) (lf 139103053766813) (lf 139104127525053)) (node (lf 46732801122323) (lf 57729259987013) (lf 4280113054993776934948) (lf 3309933)) (node (lf 423355959239458830) (lf 4058707078566841466894) (lf 1958123) (lf 13422362654)) (node (lf 7315234853) (lf 8117540287063797563540) (lf 2023669) (lf 1925187))) (node (node (lf 1122313) (lf 1728707) (lf 1826911) (lf 141304157569248)) (node (lf 86321931657349) (lf 128106595131529) (lf 131407277777063) (lf 116557896908816)) (node (lf 55528894341157) (lf 62128917192777) (lf 132507057823917) (lf 14362001443)) (node (lf 26941055115281) (lf 1108004270019068102) (lf 2007157) (lf 131954818023496))) (node (node (lf 84122371432581) (lf 125908377215173) (lf 69825364353055) (lf 3326235)) (node (lf 47830433718291) (lf 1925325) (lf 7047274569) (lf 116558433779736)) (node (lf 1368103) (lf 132506252353737) (lf 110620845065368920025317422) (lf 125355600674856)) (node (lf 11289668610479358230546) (lf 1794139) (lf 16443416757) (lf 15772336214)))) (node (node (node (node (lf 1089541) (lf 15436071014) (lf 1089541) (lf 1089541)) (lf 1548349) (lf 68725987057693) (lf 138555311341786)) (node (lf 936845489248256136) (lf 127007486189767) (lf 1153045214564942032) (lf 3195211)) (node (lf 14631002258) (lf 13758931085) (lf 128108474212521) (lf 125354795368476)) (node (lf 1044931881915957412) (lf 8043744303020015894674) (lf 1007733) (lf 13422362691))) (node (node (lf 13221798021) (lf 1135011022027194524) (lf 139103322218701) (lf 9445872513899808129212)) (node (lf 46732801155093) (lf 468414498119122952) (lf 9003074085041039229092) (lf 3342703)) (node (lf 53328528793625) (lf 14027448463) (lf 68727060930661) (lf 15301640222)) (node (lf 15906250925) (lf 9003002018649834291348) (lf 2007219) (lf 16107724912))) (node (node (lf 40133315338245) (lf 55530505183301) (lf 53332690001999) (lf 3227907)) (node (lf 117108257235077) (lf 8560262138234951729288) (lf 9076870068535266394278) (lf 15771762704)) (node (lf 95119098552453) (lf 101553901283135817486237712) (lf 8855504637150434525356) (lf 876579)) (node (lf 11879686313) (lf 119311441764553) (lf 958517) (lf 123159530176596))) (node (node (lf 110512261111941) (lf 125908377182341) (lf 122610177982670) (lf 3309863)) (node (lf 47830836371463) (lf 1794243) (lf 62129454227497) (lf 126454038577176)) (node (lf 127004935774343) (lf 8855446076609906966728) (lf 131407344877774) (lf 131952670539816)) (node (lf 1482805) (lf 14832853147) (lf 974951) (lf 125359358771296))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf0a419c28d0785 0x7241ac29308be 0x84241bc06d00ee 0x58c104c2090b7e) (w 0x184c324483981c6 0x20f61c483c69077 0x20fe31285af074d 0x14fc13084fd0971)) (q (w 0x16a42d786489083 0x1cc03e801c9087 0xf2c2d483c4908b 0x190c2dc863e878b) (w 0x18fe116820c8797 0x130626085bb098d 0x131e2e385d109bd 0xa0a321c5670c8d))) (q (q (w 0xed41dc8553007a 0xe542f7861d0c72 0xefc2de83b6908f 0x18e42e583b8876f) (w 0xe241d443bf8bde 0x33406e801c9093 0x213630986289097 0xf4e1e985c507b1)) (q (w 0x832427c47b053a 0x129c26748518b6e 0x1e241f6878a90a7 0x215e1c483c290ab) (w 0x1dd242cc6c50d3d 0x1f7a42dc77107d6 0x1f2242ec7cd07da 0x217642e83ef07d6)))) (q (q (q (w 0x217e3e683e70fdd 0x217c1f283ef0f95 0x21862d984b690bf 0x1382431c51f0979) (w 0x2196150860902fa 0x1912433c2a107ad 0x16bc32248698c26 0x1232436c3c310d7)) (q (w 0x17741d6486f88c2 0x21c613883b4875b 0x21ce3ed83ef1015 0x6aa43ac6130c8d) (w 0x21de0ae8165101e 0x1ffa43cc2a307a5 0x17f4323487b89d6 0x19c6338810090fb))) (q (q (w 0x1c6243fc15d0355 0x6aa440c71101c2 0x7ac123488383be 0x221e1bb84a2910b) (w 0x2226203853d0c81 0x222e3e480e10f11 0x1e6a446c5530795 0x1fb2447c7eb01c2)) (q (w 0x1922448c79d01c2 0x3843f448938bfa 0x184432448958f32 0x1a1c35886a4912f) (w 0x85244cc1a705de 0x7ec106489b82f6 0xcd4436489d81aa 0xa8c00e43318662))))) (q (q (q (q (w 0x227e117863c866b 0x19a434448a18be2 0xe241d54689834e 0x36406d878a9147) (w 0x7e410648819102 0xb7c18982e0914b 0x22a622b848c914f 0x6aa33ac6690ce9)) (q (w 0x13ec37e48ab8376 0x7f400e48ad8e0a 0x138e30584e2915f 0x8ec10648b182fa) (w 0x22a645483d49167 0x69219ac2550669 0x129c25b48b583d6 0x22e629e83ca916f))) (q (q (w 0x91a451c5dd1145 0x192245dc1eb0ca2 0x174c10a48bd8c32 0x1a1c0d345c58b8a) (w 0x22fe2b3864c8d0f 0x230628c817f0345 0x182c15288af0429 0x20ec38348af82fa)) (q (w 0xfec18d83029187 0x231625084a30682 0x231e2538567099d 0x23260ef815d0349) (w 0x85239ac7350039 0x17c445948cb8c1a 0x7ac0d148b383f2 0x8d412348cd8a42)))) (q (q (q (w 0x107c1138628919f 0x234e041811291a3 0x130a46ac0d70229 0x216435c48d784ee) (w 0x197a2bbc57705de 0x7142b048598d82 0x17522b0c4bd0986 0x8e40d548d98c3e)) (q (w 0x3c42c86a091b7 0x21fc107485985de 0x237e36086a091bb 0xf0a470c5ad0969) (w 0x12f2471c60508c2 0x8f40d548e58ab6 0x199e3348666847b 0xe9c334c5b30965))) (q (q (w 0x23a606888b291cf 0xf0a475c0e31165 0x1892476c3890c0a 0x3141d448ef8c26) (w 0x123a478c5eb0832 0xd7424648f386ae 0x23de13083a691eb 0x123a47cc0bb0e21)) (q (w 0x197c00748fb8696 0x178c314465f8cc2 0x23f61c085928cc3 0x23fe3c482610f21) (w 0x82a480c30f0c49 0x7a4050490383f2 0x9a413187ce920b 0x24260b58902920f)))))) (q (q (q (q (q (w 0x69a485c3570579 0x169431246858d0a 0x16b4259490d8bc6 0x1a8635082ee921f) (w 0x2372488c2370355 0x18a246ec53b0b9a 0x24561d389138b5e 0x245e13084fd0579)) (q (w 0x83248cc0bb0e2d 0x2fc47c491b8382 0xd5c1ae86d491f3 0x247e2ae84be923b) (w 0xe9a490c5b10c91 0x19640074923882a 0x10641d446598cb6 0x122a492c7290cb7))) (q (q (w 0x51424549278832 0x23b623088ec9253 0x130a495c4570915 0x14fc312492d84fe) (w 0x272498c5e1125f 0x11843c1493383ca 0x106442449358ee6 0xdfa49bc0c50bd6)) (q (w 0xc6604f809b0632 0x122a49cc4490771 0xe4c1ea493b8276 0x24fe2038624927b) (w 0x25062a382250c4d 0x6aa4a1c0870229 0x109433049458456 0x10944244661844e)))) (q (q (q (w 0x5c24a3c5e5018a 0x91c07189498376 0x252e116820d0416 0x253614684750789) (w 0x82a4a7c5b3099d 0x6fc31d85cd0376 0x240c01d885092a3 0x19124a9c5b703f2)) (q (w 0x10941d449558ace 0x256623d83d092af 0xf424adc5670b19 0xf5a4aec39908f2) (w 0xeaa4afc60d0736 0x25862f3826110c2 0x135e2cc84d70b39 0x258e11788271289))) (q (q (w 0xeaa4b2c2310355 0x129c26849678bce 0x184c212862892d3 0x8524b6c5e312d7) (w 0x54c104496f80aa 0x25ce1a1857c92e3 0x22624bac1c30269 0x17124bbc5710ae6)) (q (w 0x25bc0c149798306 0x25f61eb821512f7 0x8540c1804d0225 0x26062b3896892ff) (w 0x91a4c1c56709a1 0x79c0d5498592ca 0x128a4c4c985130f 0x12d24c5c43f06da))))) (q (q (q (q (w 0x26042f0853f0312 0x11ec2504189894e 0x10c424e498d86d2 0x1f446a498f88f2) (w 0x2646301818891ab 0x189a4c9c22712d5 0xa1c27249958a7e 0x12e24ccc565132f)) (q (w 0xaec25c499b8a7e 0x20c423a87468577 0x136410a499d8ff6 0xbc044499f87ae) (w 0x44c0878215009a 0x44c017810e9343 0x269606c82089347 0x44c08780cd106d))) (q (q (w 0x269e1ad82c2906f 0x261c12349a980ce 0x26b614684d29357 0x176442649af894e) (w 0x26c632a8594909b 0x25124d9c4071099 0x26d610b86ef0e06 0x7e44a5816b0355)) (q (w 0x17f441d494b9206 0x17f42f888c2936f 0x26e623a89b69187 0x18ea4ddc60b0429) (w 0x11d44db87070ca6 0x183448186f9038a 0x6ac10a85b70b82 0x7e438187090dd2)))) (q (q (q (w 0x27a4dec2170dde 0x15c03386c703ca 0x26415e82bf0696 0x1bd40c18261054e) (w 0xf8c143896f0a06 0xf541ed86fd0dee 0x6142de85f50bee 0x1c0c0d5821303f2)) (q (w 0x1c2423a86f908ae 0x26c438249bf8dd2 0x136426d86f51082 0xe6c1ea83db07c6) (w 0x13663798183003a 0x252c4c886550e09 0x5c0c080ed0dfe 0x115c109818509b2))) (q (q (w 0x1ba438484750df2 0x6ec0a981f9041a 0x176c2818169038a 0x26fc481816b0dfa) (w 0x1bbc38181ab137a 0x91a076c3a1042e 0xf7449e44d98ca6 0x1c1c07686f709b7)) (q (w 0x26fc48181bb09b2 0x1bbc22b84750df2 0x1ba44de8213042e 0x3b638181ab0e12) (w 0xf64056896f0039 0x26dc38443d987aa 0x252c26c87069297 0x1c0c0d589030376))))))) (q (q (q (q (q (q (w 0x1bbc38480ed1186 0x822076c9b5042e 0x25c2461c02f0062 0x86c076494b8162) (w 0xe242ec83a881db 0x1ea24d8c42512e3 0xbfc46c497192e2 0x1f4246cc25704b2)) (q (w 0x20524dac50d09f2 0x20bc3f687db1082 0x26fe2a9863a937b 0x14ec29a863b104d) (w 0x240c12381bb0356 0xf9408949c192c6 0x1754425839f009a 0x14ec18085390f76))) (q (q (w 0x3840dd81ab073f 0x22944818247019a 0x25ac3f349c383f2 0x134425496b87d6) (w 0x20ac4b5810f0226 0x8b44a287bb0e4a 0x27042ec89c3043e 0x384066839e92d7)) (q (w 0x1fa42b387e2873f 0x184c32389571387 0x20ba4e2c5d90bfa 0x26f24e3c8151082) (w 0x1c2a4dec5d9138a 0x26f4395871b1372 0x27262fe88be938b 0x20c4416881d133a)))) (q (q (q (w 0x1f8c1c487f29397 0x1fe414687d6939b 0x1fb41c487fc939f 0x273c268856713a3) (w 0x16a42d989cd09a6 0xfbc4da89cb138a 0x1340c0811307ca 0x23640d5884b02d6)) (q (w 0x3640708153073e 0x90c45289030162 0x84c4b586530caa 0x8521cfc17703f2) (w 0x6243fc48d983f2 0x1fc432986550ff6 0x240c0dd816b048e 0x6263fb81ab128a))) (q (q (w 0x143446c860b139a 0x27442d4848110be 0x223a4b5c3eb07ca 0x8344db89c10ca6) (w 0x7e439c894508ea 0x27444b583890fce 0x223e1f283eb03fe 0x25ae0d581c30141)) (q (w 0x270432986551395 0x1c2a4e6c3e5138b 0x2c406c89cf92ae 0x1ce43a18945041a) (w 0x27342ec89b708ea 0x26f24e9c1f907d6 0x364123872b0caa 0x54c0dd816b0162))))) (q (q (q (q (w 0x6ac4a28903041a 0xfac4e9882b139a 0xf224dec1f907de 0x25b43f149cd851a) (w 0xe7c44789bc93a7 0x223e1cf81f91376 0x8424ddc04f09c1 0x1fca108c2471156)) (q (w 0x17ec30587fd0312 0x223c42f850d11b2 0x223e1cf848107ca 0x1fca0c4c4f90311) (w 0x18343fe81890c16 0x6260fc82150bf6 0x26f631086531381 0xe244db8475139d))) (q (q (w 0x26e439c49c18bba 0xf044e289c1139f 0x43c07080d90162 0x27562ee8956938b) (w 0x1fb44e888310e56 0x2c406c80e1138a 0xf0410a810f0c16 0x6264de81f90312)) (q (w 0xeea4dec6011079 0x115c4db49c581c2 0x275e23a89bc93a3 0x27662dd85d10415) (w 0x276e2dd85d1041d 0x27762fb83931389 0xb0a333c667001d 0xd6c2c749df80ce)))) (q (q (q (w 0x6261cf818893c3 0x1b641cfc2611351 0x26a63e587f10ff2 0x20421cfc39f0dc9) (w 0x25c24f1c5090a06 0x1e9438a83d7084a 0x854026884b04aa 0x7e405880d90226)) (q (w 0x16dc2de85f7021e 0x27044d449718312 0xe7c41749a993c6 0x278c4d48873102a) (w 0x1f744e787ec873f 0x79405880d9073e 0x26ac45581ab0412 0x1d0a4d4c945048e))) (q (q (w 0x27964db89cf88ea 0x26a44f3c7f71056 0xd1426e49a98bea 0x70c04e80990692) (w 0x8240448183068b 0x914461804d0356 0x61410a810b0486 0xbe4425434983f2)) (q (w 0xe7c04f80510132 0x3640848215048a 0xd260fc83490162 0x8240a982bb031d) (w 0x137c4b781771096 0x163c10f856509ba 0x26443f186270b16 0x1f843f486130a7e)))))) (q (q (q (q (q (w 0x7e43d2885d0fda 0xab215dc9e30bb2 0x206410a84dd0302 0x203c411882b1322) (w 0xd2429b82fd0f76 0x125c4f185290576 0x16ec2fa89a90caa 0xf941f7888f0b6e)) (q (w 0x614240897107d6 0x13410a42bb83f2 0x1f0c087884b0226 0x7e40c485b70be2) (w 0x60410a41898576 0x82442589cb0693 0x258c12389ab1156 0x16dc2f887c3104e))) (q (q (w 0x7e40c483e5111e 0x137440e439f8576 0xf0c2b28567050e 0xe24294899d0c9a) (w 0x1fec2db85bb0bea 0xf941f7888f0fd6 0x20c42fe818907d6 0xe7c3298655105a)) (q (w 0x91a0c4c1850576 0x25b43f342bb928a 0x209c08780e1073f 0x8bc116882b0e4a) (w 0x223e12382bb043e 0x264641781db0dc9 0x20b40ed88370dc5 0x194c32a89710f86)))) (q (q (q (w 0x20de0c481d3111e 0x20ac392839f104d 0xaec10f822f045a 0xd140b8439f848e) (w 0x60c10488c30112 0x8542948243009a 0x7e42db85bb0bea 0xd14121820c868b)) (q (w 0x1fc21a2c1f90216 0x270442f87f91082 0x11d439c48418bb2 0x26dc42087dd111f) (w 0x21cc4e388909083 0x17640ff85f51082 0x1fda4b8c0d90162 0x5ac0d587e71382))) (q (q (w 0x25ac4c848419082 0x90c10588411056 0x2c406c810912e2 0x62c0c28481068a) (w 0x125c32a83ef03f2 0x74c1f583e5073e 0x6aa420c8370312 0x258c2db820b0386)) (q (w 0x28404f8051042a 0x1b8c1a281091096 0x209c3e1882d03b6 0x194c32a84971082) (w 0x20dc1f583ef073e 0x6240e9818503f2 0xd1601881708313 0xe7e2fa816d041d))))) (q (q (q (q (w 0x25b241bc35b12b5 0x101c4244841843e 0x246e48d820e9097 0x162a42bc47510ad) (w 0x129c269496b8ace 0x26460b5820a92e3 0x267629e86110c81 0x20ea4d4c607135d)) (q (w 0x62407649af88ea 0x62613b817081db 0x271e02680510135 0x1e5c4e5c2330355) (w 0x1c424f4c0ed042e 0x87c3cb896d12ca 0x3b44f4879b0f3a 0x115c24e49eb842e))) (q (q (w 0xfac4268407136e 0x13400e49ed8f16 0x87c4f6879c93df 0x27a43cd89eb0486) (w 0x724f4c21701da 0x174c0fe83d7009e 0xfbc47f49eb8c1a 0x2c431d810f0bda)) (q (w 0x19241d383a90c22 0x26dc3cd83cb080e 0x27b630085dd0712 0x18ec4f8c9b70f35) (w 0x21144d085cd0b7e 0xfac0878113019e 0x7940df89ed0f16 0x1e7439881ab08ea)))) (q (q (q (w 0x1e5c3c38185048e 0x21164f480ed042e 0x26dc4d0c4750e61 0x44c4d189ee93db) (w 0x27ce4f6879c93df 0x211432989f58f36 0x18ea422c0ed042e 0x27b40d5879b037e)) (q (w 0x1e6a4fbc797048e 0x16dc4fb865313da 0x85c422879d0b82 0x24ca422c9e901da) (w 0xa84044809306ea 0x257c0c183030132 0x13423c847b0356 0x27ac10a83d913de))) (q (q (w 0xf9408781131346 0x1e5c422878d0c1a 0x3b40c282170f0e 0x17ac06289568127) (w 0x211625584dc87b3 0xeea499c5e51325 0x86c37749938066 0x24c4f5c21713d3)) (q (w 0x237c349409381da 0x14243eb40ed85de 0x25144d548df8a1a 0x173429a863a93db) (w 0x846117820d0422 0x255e39389571059 0x27be3ec82611025 0x27de01b81c302e1)))))))) (q (q (q (q (q (q (q (w 0x187a028c0510131 0x14dc2bf461f8a76 0xace12a82b28aff 0x12b2157c255055d) (w 0x95415644ad84b2 0xa161298284855b 0xa0a140c2530501 0xf8c427428384a6)) (q (w 0xac612a82b0909f 0x157a2bec5370af9 0x14d42b1455f8a6a 0x27761f089dc8ac7) (w 0x18fa4b9c53712e5 0x14b42a8463f81b2 0x153e296854e8aa3 0x21422a6c52d0a99))) (q (q (w 0x5340bc48518b8e 0x7de0a781f682f3 0x9b2137c24b04dd 0x93414b426d8496) (w 0xa6e126829a852f 0x56a14cc24d0531 0x14bc2bc415b8296 0x9ae125826a8af3)) (q (w 0x2302254c5310951 0x17cc46b48c180ea 0x247e2f6891e91af 0x2712496c5f31259) (w 0x13b44d449c58bee 0x27e630388329353 0x253241ac6071069 0x8e44a8494d81f2)))) (q (q (q (w 0x231612988c492a3 0x26022dcc5b911b9 0xbfc42348dd89d2 0x22be12a88ae908f) (w 0x24ea198c4710661 0x18244cf4981883e 0x25de2978976933f 0x2732279c4f3106d)) (q (w 0x199400748378c0e 0x197632e800e8ccb 0x69a007c663001d 0x1a340fb41a78d06) (w 0x198e34e82ee83ef 0xbba341c69f05dd 0x1a94177468d8d46 0xbbe35382ee8d3b))) (q (q (w 0x1a52254c6b30951 0x1b0c0d346958d86 0x198e3618662834f 0x1a0a32ec6c50cb9) (w 0x1b0433c46838d8a 0x19f6360867c8cf3 0x1a62349c6c10d25 0x1af435d46998d82)) (q (w 0x19ae35e866a8d3f 0x1a32007c6bd001d 0x1ac4332468d8d7a 0x1a76358869c8ccb) (w 0x1a0233bc68f0ced 0x1a3c33746818d1e 0x1a2e347868a8cdf 0x720fbc68f03ed))))) (q (q (q (q (w 0xbe400e468f8f76 0x95e12b801c85f3 0x72129c2530039 0x1ee400e46a38ea2) (w 0x926124801c8d4b 0x7212ac2550039 0xbcc00e425984b2 0xbfe17f801c85e7)) (q (w 0x72353c76d0039 0x1e8400e46b18f62 0x1aee3d2801c8d67 0x7235ec7c30039) (w 0x1efc00e46c18f8e 0x1b163d4801c8d87 0x723a8c7b50039 0x1eb400e46f38de6))) (q (q (w 0x1e1e3c3801c8edb 0x72369c6d30039 0x6c181401d8e2a 0x5600a83028037) (w 0x12a200cc0190605 0x17c44a8430382a2 0x1c5630188dc8953 0xcc23d0c2f5108d)) (q (w 0x18344be43318c0a 0x18b429e84c48f4b 0x143428187ce8f53 0x83c48d83448f5b) (w 0x1ec62f08994868b 0x5f43dac60b09c1 0x157c0e3863c8f73 0xedc18e85cb0f77)))) (q (q (q (w 0x10ec1df85ef0772 0x6840dd8174877f 0x5940fd820e8f7f 0x33c06f86a68f87) (w 0xddc29082e08f8f 0x1e241468792908f 0xe44147865e91bb 0x1a724a8c3c7078a)) (q (w 0x1e4a4bec47308da 0x1f6a4cac7990ace 0x83a4e6c81504c2 0x13ec3c849fb82c6) (w 0x13ec41749fd8f32 0x140440a49ff902a 0x140439b4a018fb6 0x141c3e74a038e7e))) (q (q (w 0x14043e44a0589f6 0x13ec4164a078fc2 0x13ec3f44a099026 0x13ec40d4a0b8fc2) (w 0x5ec12b4a0d89d6 0x1eec31c4a0f8b8a 0x176c2ef87908f77 0x1e2428087909423)) (q (w 0x204c28087d89427 0x278628389e0942b 0x6aa50bc17d09bd 0x286612381e583ca) (w 0x96c1de4a1b9396 0x18344e38214943b 0x287e2b28646938f 0x6aa510c03b0415)))))) (q (q (q (q (q (w 0x4d2511c2470952 0x1892512c20913ee 0x289e2f084b50b5a 0x21661c6838b10b1) (w 0xb0a514c0bb0759 0xd542474a2b86ae 0x8240a984b6945b 0xeb41d380b10b66)) (q (w 0x115c1ed4a2f8bce 0xf2c0df81aa9463 0x288e1178a229467 0x83401d81c502e1) (w 0xf2c31e85cd0416 0x28de22d88bc946b 0x28e61a8835505dd 0x122a51dc0d10d75))) (q (q (w 0xe6c0574a3d88ba 0x1adc2a84a3f83f6 0x12c42da45518d3a 0x290e05883aa9483) (w 0x122a522c409074d 0x28f2523c40908b6 0x10545164a3d8812 0x29262228870945b)) (q (w 0x16244cec99d0c89 0x186c20a88989497 0x193432484890ada 0x1e40504a4d946e) (w 0x101c1d44079811a 0x54425a875a811b 0x1a2451c4a4f8296 0x294e32b824694a3)))) (q (q (q (w 0x295618f80390505 0x18a252bc5330c49 0x191a52cc2230c2e 0x92c1d34a5b839e) (w 0x73c3264a5d849e 0x198c35a854e94bf 0x198c3544a618a5a 0x182415083d08d53)) (q (w 0xe4c1ef83d494c7 0x14c629884b494cb 0x239a52bc52d14ad 0x134a533c54904ce) (w 0x7344b44a698092 0x129c25a4a6b839e 0xcb419984ce94db 0x8bc116872894df))) (q (q (w 0x17c411788a494e3 0x29a60238a6894e7 0x240a53ac4a70965 0x12e253bc5f1045e) (w 0x191253cc30d0622 0x20ba53dc5330a5e 0x82253ec8310ca2 0xc442594a7f94e2)) (q (w 0x2a0e15084dc9503 0x14c24b8c5ff12e1 0x6c431345318a5a 0x243c31341b18a96) (w 0x2a1e01f8252950b 0x6c2544c3590585 0x1ac20d8c54b11c2 0x238600a801b0032))))) (q (q (q (q (w 0x2a2e1c983df10cd 0x26da546c5ff12d1 0x3a435e4a8f88d2 0x2a4e22b83d29523) (w 0x239e183830b11cd 0x2a5637281ef105d 0x114a54bc61b0c8d 0x95254cc3bb0636)) (q (w 0xc2c41f4a9b8036 0x1adc2a64a9d860e 0x105c2454a9f8d3a 0x5400c86c49543) (w 0xf5a551c7f70036 0x192a552c60d0546 0xafa325c64d0b4a 0x39c452464d84ca))) (q (q (w 0x1892553c5f7045a 0x298a554c5e10a92 0xf4a531c3df0726 0xc6c1414aab850e) (w 0x354556c3b90776 0x11a44184aaf8026 0x645434ab18e8e 0x119422d869c9567)) (q (w 0x119422d86a0956b 0x29161c58a44956f 0xdfa55cc4070915 0xd642464abb8672) (w 0x2afe15583d6957b 0x2b06517821f1229 0x2b0e07380e90039 0x2932562c22d0411)))) (q (q (q (w 0xa8c54d4a4d8ade 0x643614a9b853a 0xb8a563c8230036 0x18543124ac984ea) (w 0x229c14282de9597 0x2b0e06a8ac2914f 0xb62256c5390959 0x832566c2e10066)) (q (w 0x7143204a219442 0x2b462b38740959f 0x2a22569c39b04ad 0x2ec4ea4a8980ca) (w 0x97c2a484b295ab 0x29743d14ad78bc2 0x2b6e33c815a95b3 0xa5a537ca6f0919))) (q (q (w 0x99c41f4add8096 0x133a56fc5e10a92 0x29bc570c32b064e 0x1ae635c857894df) (w 0x1e7a571c29102f1 0x2b96126824b057a 0x1232560c5e11581 0xbd42284ae788ce)) (q (w 0x52455e445188aa 0x213c00d80f288ab 0x21243b989a3021e 0x10bc3878771018a) (w 0xf2c20384430876 0x272c0d58247037e 0x176c3be8a230ed2 0x213e1f7898b0eee))))))) (q (q (q (q (q (q (w 0x3344c5c0730d4d 0x25fa55ec10f0226 0x17242e684bf0a22 0x15740dd863b0b82) (w 0x17b44e581ab048e 0xfbc3be8653109e 0x44c065898a909f 0x1dc246ac8d5021e)) (q (w 0x44c03987c71266 0x1e0c46a870f021e 0x1f406e811492ff 0x25fc3b48abd1317) (w 0x213e1f7884f0f02 0x7c2108c5f10421 0x27b415d8a190952 0x12a63be8653045e))) (q (q (w 0x2224bfc5530c71 0x43c08980f3002e 0x6fc0f84abd9346 0x110c4d581bf8796) (w 0x194c50d88cf046a 0xe8455e4ae98efa 0xf5c02787c6957b 0x18341c9810f0226)) (q (w 0xbd43d0838295d7 0x127419d8aeb08fe 0x2af43b8843b0946 0x272c0df8246957b) (w 0x26aa0dfc77d1436 0x212c0df4aed9396 0x216c3b980c515da 0x2ba43878abd07ca)))) (q (q (q (w 0x1da42ef86531436 0x213c240877d0952 0x12a61308ac0837f 0xd22425c0d9021d) (w 0x17845424abd8c16 0x2b06130853f150b 0x1cba321c6130c85 0x1dcc3c18ae99372)) (q (w 0x6fc3c0811307ca 0x251c4b2870e95df 0x19543be89ed0ed2 0x1df44d581bf0f02) (w 0x98415f49478caa 0x6fc574878095e3 0x2bd602782ae95e7 0x2bde1ea83d708f6))) (q (q (w 0x1cbc35a846f0cc5 0x6e412e82610a9a 0xd2c42686250586 0x195424e84a1080e) (w 0x184c3bd876b0efe 0xb0257cc4570bc6 0xf9457780571556 0x126a555c84f0ede)) (q (w 0x2aac1a58583127e 0x115c323833315f2 0x1dcc1f285fd136e 0x15c427876f15e6) (w 0x1e0430985e315de 0x268c044449b837e 0x24fe25584dd009e 0x24fc555c613143d))))) (q (q (q (q (w 0xf9432a84a106fa 0x54044493f8c12 0x2bce1be83730032 0x13024ddc04d1375) (w 0xc401980150aaa 0x6c2aa859c95f3 0x2be404486a703de 0x24fc23c8af31376)) (q (w 0x1df41f28609131a 0x1dca49fc4ab0caa 0x1de43bb893f128e 0x183c27b85010efe) (w 0x1dbc24d84e70a0e 0x6fc3c08aef109e 0x96c4e2449b8f06 0x1e0457487728c1f))) (q (q (w 0x1dc45758783037e 0x6fe240849b10b6 0x51c1ac886f0f05 0x1cc036876f0d9e) (w 0x1dd457587730226 0x36c38787c7037e 0x134088449b821e 0x14f425947c7842a)) (q (w 0x1ddc27d877e909f 0x21be234898090b7 0x2bb249fc0b1021d 0x2ba63bf89478ca2) (w 0x1a9a575c3570919 0x2bbe367806d0196 0x504089810f1346 0x11a44378aa10e1e)))) (q (q (q (w 0x1dd424d87710e5e 0x1c3a579c783037e 0x2bbe09d814115de 0x23543b78aeb15d1) (w 0x2bbc24584190e1e 0x1df4089810f1346 0x1cbc579878108d2 0x1dc40df87750f06)) (q (w 0x17141eb449b8936 0x2ba61ae858e91ab 0xaba577c07304ad 0x11a44e44af38682) (w 0x1dbc27b877895f3 0x2bf6066810e95f7 0x229257fc469124d 0x5c2580c5f701c2))) (q (q (w 0x622581c03f0976 0x1a44136418984f2 0x246c0b8426d8cb2 0x2c44244b05841e) (w 0xf9c49a8774960f 0x2c2e04780a09613 0x1dc4583c5dd160d 0x2c361f3877307da)) (q (w 0x1cbc587c1410915 0x2c3408580830d9e 0x1902584c7751612 0x13c44b54b0d8aba) (w 0x15bc30d889892d7 0xf0c3258649065e 0x6b44a3877f1623 0x1e040d58783126a)))))) (q (q (q (q (q (w 0x2c2420b84150812 0x1dc43b983890c02 0x1d2c3be83ed07ce 0x6fc3ba877b0ed6) (w 0x2934325449b8936 0x5045754a4d8bfa 0x36c09a808f0d9e 0x1dac3a58a4d0ee2)) (q (w 0x6b411a83570ef6 0x1cbc234877d0356 0x1b3e3b787750f06 0x11a40d683571499) (w 0x1dc439781ab0f06 0x1d2c3be86cf0892 0x126c3b7877b0ed6 0x1232367c1bf0eea))) (q (q (w 0x1cbc3c184690276 0x1c3c3ba876f06ae 0x126e0df849b0d9e 0x4ec367c46915d5) (w 0x1cbc5478782949b 0x126c3c081bf0eea 0x2c263be89468937 0x1e02589c5f70419)) (q (w 0x1e0c3bf89b71612 0x87c426449b8936 0x1e0c234872e9613 0x6fc3ba849b162b) (w 0x155c0b584be837f 0x2c5e1ab84888937 0x179c1d58203096d 0x23de2f388f68407)))) (q (q (q (w 0x12a258cc4ab097d 0x1dc08544a98a02 0x181441d4b1b81ae 0x2c7e1c983d6963b) (w 0x2c8607480d50d4d 0x28a2591c2190ed1 0x2a9c3b44a2984c2 0x1c3c0df86ed0432)) (q (w 0x2c9620b841f0ee2 0xf2a593c13f0915 0x4fc0e28b299572 0x29dc3be872f0356) (w 0x6fc37682190ed2 0x15bc30d8a509657 0x192c51b8649091a 0x1cbc0d5813f035a))) (q (q (w 0x1df459586510efe 0x17f43bd876b0e96 0x1dee0df86ed0f06 0x17f43bd883b0f01) (w 0x2c94494477b8f06 0x8bc11687810e1e 0x1bb410c87690ef6 0x2fc1d4477b837e)) (q (w 0x3dc07d866694a3 0x2c9635082ef12a2 0xa24198c331066d 0x180c4aa43378ada) (w 0x2cae1c983b492ab 0x1dea596c261096d 0x23bc3c1477b962a 0x17c43c0853f0bae))))) (q (q (q (q (w 0x1dca597c5f50eee 0x26dc23a845707b6 0x1a9c4b787830e5e 0x1c3c51280e301a2) (w 0x16dc5978407084a 0x1e042fa85bf0b7a 0x2cbe2fb87710be2 0x2cbc3bf86551355)) (q (w 0x25143bd87750efa 0x9dc1da4b2f8efa 0x1df44a24b3187d2 0x1df445582ba9667) (w 0xaee5978b331206 0x12e41f182610edd 0x14fc4db84750ee6 0x1cbc0b5877709f6))) (q (q (w 0x54c2ee877d0356 0x240c3c1877b0eea 0x275a59acb2f1666 0x2cd43bf49d781f2) (w 0xaec32986550f02 0x2cd63b8877b0eea 0x1dbc06888790d4d 0x12e421282610e1e)) (q (w 0x115c23a8a270ee6 0x1ddc27d853f136e 0x54c0d5872f02d6 0x7e448188a51442) (w 0x19543c0877f0bc6 0x1dec3ba877d0ca6 0x1dc43c18b33165e 0x22ac1234771966a)))) (q (q (q (w 0x240c3b8877d166b 0xf2a3b8cb33165e 0xddc2ce4b378876 0xe4c4b783d09673) (w 0x11d43b9860d07ba 0x20ec3bd877508ae 0x7e44528b210e5e 0xaec32987810bfa)) (q (w 0x2cbc59987830ee2 0x1bb4591877b0eea 0x8dc48441bf837e 0x1dc613083ac8577) (w 0x1dce25384e90969 0xeaa3bdc61310f9 0x92c12785dd017e 0xed401e83b890fb))) (q (q (w 0x2c8e0a2848e9643 0x2cbe20b85e314b9 0x29762f1842514b9 0x1e9a599c8e30f89) (w 0x50447a4b3b91c6 0xf542db83b8967b 0x934283890a967f 0x13ec2594b418496)) (q (w 0x14fc128824b0bb6 0x2d1614f84dc9687 0x8225a3c503096d 0x9344714b4982ca) (w 0x18245414b4b849e 0x19ac1ad806a969b 0x10a432786af0f7a 0xb9c00580050f82))))))))) (q (q (q (q (q (q (q (q (w 0x137a002c48105da 0x54124406b8322 0x17d43e142e78036 0x93428682be85db) (w 0x5545a3466b8496 0x2d1e2ef82510496 0xf2a5a7c1c502dd 0x18244334b51846a)) (q (w 0x2d4e11a863c90cf 0xeea59acb350411 0x25c43d94b5584ee 0x2d661d587a296af) (w 0x2d6e3d988670f3d 0x2d762f784490c81 0x35c09a802d0219 0xf541a083d696bf))) (q (q (w 0x2d8e040810a96c3 0x2d961dc831b0775 0x68a54cca990771 0x18d41064b6780e2) (w 0x3844e283b70ba6 0x17cc5aa463587da 0x2da62f78a4896ab 0x224a5b5c39307be)) (q (w 0x36c49c48938c22 0x2cbc3e049398bde 0x2dbe039879e96db 0x12724bfc5ed12fd) (w 0x159c3bd4b718ca6 0x2dd60f5859c96e7 0x2dde0708277076d 0xb9a51fc0cd147d)))) (q (q (q (w 0x2d52173c7b70032 0x12ac2614b79872e 0x227e329889e96f7 0x2df6125824d057d) (w 0x18e24dfc5ed137d 0xc4c18b83b50b96 0xe641ea4b7f8bde 0x2e0e06782489703)) (q (w 0x219a5c2c1bb123d 0x37c5c14b878736 0x146c13b82d89707 0x9225c4c29d06ca) (w 0x2dda5c5c07100f6 0x105c1d34b7787da 0x2e3e59787aa971b 0x2d62595c2771655))) (q (q (w 0x154c5b64b5981c2 0x68a5c8cb410f7a 0x5f45c9c1a11156 0x13dc28687b30ed6) (w 0x173c25e4b958f6e 0x17d406687c2972f 0x2e660fe82148f87 0x1ecc3b5817d1716)) (q (w 0x12f25cdc4f70a1a 0x16f42e784c3169e 0x2e761bb82e2969f 0x2d62335c66b0f3d) (w 0x2d66125824f0162 0x9243b580730cd5 0xeac3d180cf1716 0x93c08789a30162))))) (q (q (q (q (w 0x19ae08980570496 0x2de25cfc60b0f65 0x1cc0894b79819e 0xedc31b8b969743) (w 0x7e4070820d138a 0x177c3e087a30f0a 0x19ac2eb85d90bba 0x44403989788c6f)) (q (w 0x85c3c280e1138a 0x18dc288851f0ed6 0x177449f83aa8cd7 0x92c127866b0f46) (w 0x33c5c581128cd7 0x2df402b8112927f 0x18dc5d2c4e71747 0x1e7a31bc66b0f3e))) (q (q (w 0x17f43e2466b87de 0x2ea604987aa974f 0x1e7a5d5c34b093d 0xf841f387a31722) (w 0x1f1431b8b4b0f4e 0x2eb6058810a9723 0x2df402b8baf8756 0x2ece125824f1763)) (q (w 0x2e6c5ca4bb58bba 0x17745cdcbb1172b 0xfac1f787a30f3e 0x92c1278b910f56) (w 0x12ac25e860b0c6e 0x18dc1f28b8e9723 0x17b43e085f30f46 0x2e6c3cf4b8f9722)))) (q (q (q (w 0x1e9c47687ab07de 0x175c2f987a3171e 0x92c127824d1722 0x175e3e2860b0c6e) (w 0xfac1f08b3b0f55 0x1e8a59dc24f049a 0x1e7c59d8b8f976a 0x1f142eb84e70a22)) (q (w 0x13dc5d945d78c6e 0x7442bc4b3b8bba 0x1a7c26984cf0af3 0x118c08086731682) (w 0xba412683c90786 0x944006800b049e 0x1e9c47184f70206 0x1e8c1f583e10f56))) (q (q (w 0x2e127824d1676 0x36127824d1665 0x1a7e3d582e98f4e 0x2c3cf83ef07ce) (w 0x175c3d98ba70c6e 0x18de0be8b568baf 0x43a599cb470ed5 0x343d38b3b87c2)) (q (w 0x2d5e02781129683 0xe4c1eb8b411706 0x343d3860d07c2 0x14042758b5a9683) (w 0x2cce0438b3296b7 0x15c3c28b7d0f3e 0x1f0438981111166 0xeac59784190162)))))) (q (q (q (q (q (w 0x92c1278b5b15b2 0x1c4a5adc7a30bb6 0x1f0429e8641047a 0x2cbc25984070832) (w 0x94412587b715b2 0x1daa11ec5db0f46 0x13ac28187b302fa 0x172c2de85c5047a)) (q (w 0x22cc389423d96b6 0x106405887c10f0a 0x2b641d58b2f168e 0x1e8c2ed824b049e) (w 0x2cbc31b876a965f 0x18de0bb8501049a 0x8540fc82030f09 0x944125824f0c6e))) (q (q (w 0xf9c3cf85010f46 0x1e9c3068b41047a 0x80e2eb87af001a 0x1dac1bb808705c5) (w 0x140428187bd0f3e 0x1eac2eb87af09f6 0x2ccc3d746378406 0x1eac5ce8b2f8bae)) (q (w 0x2e8c3cf4b338406 0x2d0c3de8b331683 0x2cce31b85d70f5e 0x15c5978b7d0f3d) (w 0x1e7c2808bb09687 0x93c1f583ef0f46 0x176c10187ab0496 0x2cca5adc5d70f5e)))) (q (q (q (w 0x44a599cb5b174a 0x1e7a597cb5b165e 0x18da597cb2f1666 0x17bc1da463789ce) (w 0x2d0c0894b338876 0x1424f4b438c6e 0x101c06284570696 0x2d1c1e182bf15ca)) (q (w 0x93c1268ad90756 0x2e9c2ed81030496 0x1e8c1f287a7165e 0xfbc3cf850107d6) (w 0x1ebc10187ab1686 0x5f410a40058bae 0x3842fb820e95b3 0x1404335863695cb))) (q (q (w 0x80c3d585d70f5e 0x297448887128407 0x83c3d185f10f82 0x12dc0a98ae50412) (w 0x94412587b716b2 0x7e42eb87af0bb6 0x1610180050f0a 0x44454382c712bd)) (q (w 0x442101c60d0f8e 0x2352163c033007a 0x175e306804d009e 0x43a31bc2f508f9) (w 0x1cca335c3eb127e 0x43c06d87131302 0xf841c983d508ae 0x1eac00687a70c1a))))) (q (q (q (q (w 0x183449e400d8cd6 0x2e8c5b78b828cd7 0x1dac281810f0226 0xf8434f400d801a) (w 0x36006869f87d6 0x1ebc00282771681 0x2e7c5ca4713801a 0x1c4a3e3c4e709ee)) (q (w 0x9dc3cf87c70d3e 0x36002800d0f5e 0x29ca34fc6010785 0x10cc173471381c2) (w 0xf5c1dc8b650682 0x18341f0839307aa 0x3600687c10bde 0x9341e184750e65))) (q (q (w 0x175c08942e7849e 0xf840068b831223 0x1f142fe82e70f4e 0x1edc0b081aa801b) (w 0x1f1c0068b8e85cf 0x101c32047c78f3e 0x219c2e98202927b 0x238c05887a707ce)) (q (w 0x92c127824d0756 0x343d185dd000a 0x80e5d487c70f8a 0x12ac3db891f0355) (w 0x80c00687a316da 0x682101c0930f56 0x85417381fd1716 0x182c101876b02fa)))) (q (q (q (w 0x7e42fa820e8407 0x2c16a879e85cf 0x17fc002810f0216 0x92c12783ab0162) (w 0x1600687a30bba 0x44a005c2030f66 0x24fe1f78203810e 0x143d985110f8d)) (q (w 0xf9c11e40058016 0xba400287af001a 0x1eac1f7810e800b 0x92c1278a43000a) (w 0x1f1c00687a30bba 0xe7408d80ae800b 0x360b282e68017 0xb64566831d0509))) (q (q (w 0x33406e86ba8237 0xf541558ad2847b 0x1aea173c60907a6 0xaca174c0cb01ae) (w 0xb641718343009e 0xc441fc82ee873b 0x1f1e3048a8a8f5f 0x5e24c0c03f02dd)) (q (w 0x297626784d303a2 0xf2a545c4ab0f71 0x199a569c2350ca2 0x2452597c0b7018e) (w 0x6c3794915882e 0x2d0638180150032 0x2d0e1b1836d0031 0x2d1e27b85071035))))))) (q (q (q (q (q (q (w 0x18f431c81c70355 0x208c00a8ac696b3 0xec017819c958f 0x2cae2f98b2a96b7) (w 0x18a2468c61311a1 0xfb408a4225844a 0x12325b7c08716db 0xf1a5bec3590282)) (q (w 0x2e0e1c4860101f2 0x42c087808307e1 0x2a2e2898a8a9717 0xa62438c43910e1) (w 0x32c3514b8f864e 0x1d6a5c8c10f1346 0x13e4275874b001a 0x2e6e2b3875c972b))) (q (q (w 0x5440a686071359 0x1d6c29f8a4e935b 0x25144c881aa973f 0x17640fc8761173e) (w 0x26442fa8b9e9323 0x183c25b4b9f8bb2 0x183e1c4875b0eaa 0x1d5c5d1c461136d)) (q (w 0xf5c3ab4ba58c1a 0x53426982871746 0x139c2da8387174a 0x17642fe81510c26) (w 0x183c3ab4ba5829e 0x2e943ae899f0a1e 0x52c0a785b5070e 0x17f42ec81f902a2)))) (q (q (q (w 0x139c5cf87630c26 0x2e7e4c1875c8c1f 0x146c2888ba58ec6 0x2e9e2738151029a) (w 0x1d543d283890ead 0x1d8c4e285210a2a 0x293c25b853f04b6 0x7e40a58ba70eb6)) (q (w 0x184c27385b5070e 0x53c2ec85fd02a2 0x9844e28754974f 0x5440a584b704b6) (w 0x2b9425d89c49753 0x5ec23d82ae9763 0x1e941ea83d7042a 0xe243ab860d133e))) (q (q (w 0x2ea43ad8bb10eaa 0x16d41c38ba70ea6 0x5440a7860f0eb2 0x17f42ec84e703f2) (w 0x14744bd460f8c26 0x115c3b183db0a1e 0x183410a89b71322 0xe1c0fc83890eae)) (q (w 0x54430984e70b6a 0x17d40a785d90bfa 0x87c4d983bc92f7 0x2b9410684bb1323) (w 0x17d44bd875501c2 0x184c2da838703f2 0x53c2ec85fd02a2 0x3844c8820c8977))))) (q (q (q (q (w 0xf9c3a9497b8bee 0x1d541c482610eae 0x1d6c25b825b12f6 0x183c2da83870976) (w 0x7e40a8814b029e 0x184c2fe85d909ce 0x183e4c187628977 0x1d2c289851d1749)) (q (w 0x139c0a8814d0436 0x86c3a5497b8bfa 0x14fc3a987630a42 0x1d6c52784b704c2) (w 0x139c0a8814b12f6 0xe3c14b49918bb2 0x134426985710cc6 0x1a4428a86950eba))) (q (q (w 0x152429f826b0ec6 0x16d43ad8a4f096e 0xc0a7814d12f6 0x1d3c0a8814b0012) (w 0x17f42ec84e70ebe 0x1bac4c882b50c26 0x183458f40038976 0x17dc07489fa8013)) (q (w 0xa5e06a85b884d7 0x9ac14b889b0d45 0x26b43ab860d0baa 0x1d8c28b875d095a) (w 0x293c1c3853f0e96 0x25ec2da875b0436 0x1d542fb80030ea6 0x184c25d86eb1322)))) (q (q (q (w 0x7e40a8814f0bfa 0x2cb2001c5d909ce 0x1d9a14bc1510296 0x14645cf40038006) (w 0x5440a682970ea6 0x12ee2fe85db09ce 0x1d943b0887f14ed 0x182c56c44d38006)) (q (w 0x1cb423488428b73 0x2c438684190752 0x7e42ee8a730c7e 0x1bac00187650be2) (w 0x1a5438987548d2b 0x1d9c37580030eca 0xe269874b0436 0x1d2a34ac76110fd))) (q (q (w 0xc3ac84d30126 0x5440a68b9e8007 0x1d3e0388b9289a7 0x33406e86a302f6) (w 0x42a3afc0030ec2 0x26b44bdc753010e 0x1d745ca860d0eae 0x8223afc75f0c16)) (q (w 0x1d8443f8761128a 0x33406e86a290ff 0x1d7c10a817b10fe 0x28a43a9475f83f2) (w 0x1d5c1ea875907c6 0x26dc4e0845708d2 0x1d94212872d0ece 0x1c342fa85f10eb6)))))) (q (q (q (q (q (w 0x267e4a2820a9323 0x3443aa86951322 0x1bac3b080d5015a 0x1a560fc80b10ebe) (w 0x6f451085bd1321 0xbc3aa81a50356 0x1a8c135816301c6 0x1d8410a817b0d2a)) (q (w 0x1d7c375800303f2 0x524246402f8162 0xddc366875908c2 0x7ac2cb834b06f6) (w 0x1d4c2b285670ec6 0x293c4d684d10a7a 0x13ac2ed8151029a 0x1bac00181650eb6))) (q (q (w 0x1d5c3b385fb0ebe 0xbc305875d0c1a 0x16dc0fc8761133e 0x2ec4d84003805e) (w 0xe001887e805f 0x17ee2da86130ecd 0x24ea34ac5dd1091 0x1d5438686cd8832)) (q (w 0x1d942f887130c7e 0x1d9c3968469136e 0x86c04986eb0eb2 0xe001874b03f2) (w 0x10643afc4691275 0x21ae43583c690ff 0xa1c15089710eb9 0x6c351493b829a)))) (q (q (q (w 0x247a4c8c0150032 0x12ac541499f82d6 0x534328860e9367 0xc3c15e460f82a2) (w 0x190420384889383 0x2a0e0ae819e93f7 0x28c258fc31d0501 0x5344c14a31850e)) (q (w 0x1184322414d82a2 0x1c435149838c26 0x3845b74b9380f6 0x81c113870c972b) (w 0x52c0a780b101b6 0x2e7e001874d0bca 0x1d2a5d2c3ed1286 0x1d4c5d28ba7842e))) (q (q (w 0x2e963aa80030e9a 0x2ea626f83430559 0x1a8a5d8c0710215 0x2ece10a807b03fa) (w 0x182c0be8bb10216 0xad41e082b1176b 0x13dc4d642b19762 0x26b45da875c935b)) (q (w 0xc3a682170e96 0x2e965d28755173e 0xef25dac1490915 0x1ee25dbc5f304ee) (w 0x8643a64ba99752 0x2e943758bb98006 0x2eee10c86ea974b 0x17ea5dec15f0349))))) (q (q (q (q (w 0xe242f28151029e 0x17ee001874d174a 0x53c11380c5040d 0xc3a685e50296) (w 0x5f40f481a2974b 0x1d8444188ce977f 0x221e1f788869783 0x1d342f58501052d)) (q (w 0x1d6c3a982978006 0x2f0e327897f110e 0x110c1d480c50e19 0xc3a685eb080e) (w 0x1d6c2f68b58978b 0x2d6630887650ec2 0x81c527821f1171 0x53c5ac84af09f6))) (q (q (w 0x1bac5e187630bd6 0x3142fd87650c22 0x194c001874d0296 0x17ac0a8814f0b6a) (w 0x2f145dc80030e9a 0x52e2fd87650712 0x1d3410b8bc10e95 0x7242af414f8006)) (q (w 0xfbc4a141518646 0x1c34329814e8647 0x52e2fd87650296 0xac43ae8a8b0eb5) (w 0xac64bd89ad052e 0x43c085808707e1 0x1d341588ba69173 0xac65dc86eb0006)))) (q (q (q (w 0xfc432588c11735 0x1d9c0898461048a 0x85c0a7874b00e2 0x32c35189470ec6) (w 0x23c438682b101ae 0x2ee4375814b0eb2 0x17ec3b283c10ec2 0xc3a683890742)) (q (w 0xac619d84a28297 0xe5430e8b310f75 0x2dfc19d838308fe 0x286c5b884a315da) (w 0x10ec1f585ef0ec2 0x2d66230848a92f7 0x177c3ad84fb149d 0xed2527c0030e9a))) (q (q (w 0x4400c8a0f0866 0xb7c17183390566 0x21c13b8b790a3e 0x13244d6875307da) (w 0x1d542f783c10ec2 0x1d2c2fd87650296 0x1d3410c86eb042e 0x59c3514b9b8006)) (q (w 0xfb45bc82a511ae 0xab25e0c5130956 0x137c1a18bc10e9e 0x2a2c255817d0a26) (w 0x29223a7c7610c16 0x1d4c1f6851f172e 0x2e6c4d6827d0ab6 0x17bc1e0874f0eba)))))))) (q (q (q (q (q (q (q (w 0x17ec3b2814b0eaa 0x86437582170e96 0x25ea3a7c0030e9a 0x5343b3497b8ca6) (w 0x18442c189fa829b 0x1184324864b1396 0x1d3c527853d0ece 0x25ec3ac85ef0ec2)) (q (w 0xc3a682190dd6 0x17ec3b2814b0eaa 0x2d9c5d9414b8782 0x145c305817d0346) (w 0x251c3b1474f83d6 0x1d842fd87650296 0x1ec08a414b8c02 0x25ee3b089908bf7))) (q (q (w 0x23524b8c4eb12e1 0x53449d875d02fa 0x24ee0a587570c1a 0x1d72432c4ab10c9) (w 0x24ec3ad8865029a 0x52c3ab87670bfa 0xc3a682170e96 0x1d6c432875c9277)) (q (w 0x1d2c49d84fb09e2 0x1d5c001874d042e 0x15f426348658296 0x5f446a8215054e) (w 0x17f4269893b8c1a 0x141c10b874b0ece 0x1d5c3b188650ea6 0x134e001874d0296)))) (q (q (q (w 0x16542ce833d0afd 0x1d3c3b081ab0ab2 0x1d3410b874b03d6 0x134e269874f8006) (w 0x16a4478814f0e19 0xf943ac80030e9a 0x1d5c26983e10eaa 0xfc140414f8296)) (q (w 0x2a2c4b984de90cb 0x5343ae84ab02fa 0x141c10b874b0c1a 0x1d6c001874d0ec6) (w 0xf843aa814f052e 0x52c3ab83e70ea6 0x1d345dd874f09a6 0x2e4c0ce414f8006))) (q (q (w 0x6ac441863b038a 0x17342df81fd1396 0x85c3a5817d042a 0x1d343b08bb90dd6) (w 0x52c3ab86090006 0x1d3e1f3886689a7 0x5324c8c39b141d 0x1d8c269875d0bfe)) (q (w 0x2bb20a6c14f09ce 0x5363b2814d0ec2 0x5320a7c3730945 0x1bac1f0810f173e) (w 0x1d5c001874d0432 0x220c4c244d38296 0x134c3aa8ba50e1a 0x1d343b082170e96))))) (q (q (q (q (w 0xb0a0a6c14d0006 0x15f426f44d380ae 0x5f42898761854e 0x1d6c3ae84ab1516) (w 0x17f428382970c1e 0x53432887670ec6 0x1d5430682170e96 0x1bac1f3875307c2)) (q (w 0x1d5c001874d0432 0x11a439642978296 0xf943ac85fd1076 0x52c3ab82970eca) (w 0xc3a682190dd6 0x2e943aa42978ece 0x2e44351870d019e 0x43c4d181130bae))) (q (q (w 0x1c360a58757052e 0x24ec3ae84f10c1d 0x1c343b286510ec6 0xa5c0a6814b0eae) (w 0xc3a68bbb0bfa 0x10cc5b0897a8e5b 0x183414b83b916ca 0x17bc0a587570726)) (q (w 0xf5c5ab86a28e97 0x2ee437580df019e 0x183414b83930e96 0x1d720a5c14b0eae) (w 0x12ec307875b0a26 0x19443b1814b0eaa 0x52e27385fd029a 0xc3a6870d1775)))) (q (q (q (w 0x1d9c396814b0eca 0xe001874d174e 0xc0a002c0050de1 0x21f4002414b84a2) (w 0x8f6070823c829b 0x2de2128c3df1655 0xf9c5c3429787da 0x12ee2758a8c8607)) (q (w 0x2cc215dc5f50575 0xc545bf460f8be6 0x1bae2f8889e8d47 0x2e22378c60d1135) (w 0x14b43d7470d87be 0x1d2e21987a08e5b 0x2aba274c4e9118d 0x108456f474d8bee))) (q (q (w 0x1d5630688d48ea7 0x15423abc5e511a1 0x178c53345518a5a 0x1d6e2f388e68eb3) (w 0x244a3aec3091551 0x17c451a45a38b46 0x18d62fb86348ec7 0x2a723b2c6531435)) (q (w 0x6bc0d847678bc6 0xcde23883368363 0x3d23d0c60510d5 0x13a2077c0ef0026) (w 0xe5c3a640f58c06 0x1d36302898289d3 0x1d6a3acc4210eb1 0x10843b3475b8612)))))) (q (q (q (q (q (w 0x6c62f081b08ecf 0x203219bc34f066d 0xf5a1a7c4f90a06 0x1ebe4af860d141e) (w 0xbba435c15d14ed 0x2aca43ec409082a 0x26d457d489b8036 0x5460a88134913f)) (q (w 0xc13648c78796 0x234618e83ca84db 0x21f2432c31b10c9 0x17ac47b83ab165e) (w 0x3dc1e448d58006 0xe46303828d0722 0x127424f837707e9 0xd14038825691cf))) (q (q (w 0x133a1a2c5d30062 0x2872489c4a7051a 0x24ee1e182bd070e 0x1352470c80f11c1) (w 0xa3c2b383c9008e 0xbbc34e86670296 0xc2d985a7066e 0x16cc2d083a8808f)) (q (w 0x1c40bd81a089ab 0x169e28187828b43 0x25ee00b801101e5 0xe9a4c1c407091d) (w 0x322480c4211202 0x26b600186590cda 0x9aa4fdc3eb0229 0x51c2474a0f83f2)))) (q (q (q (w 0x287620f83591437 0xbfc12984530779 0x118c3fe4a3585e6 0x11843a44a4988d2) (w 0x2926524873b149f 0x281440885010fad 0x299e5d88a34940b 0x1f0c0b2820f0ba6)) (q (w 0x8bc50780e10bee 0x7ec5334a8d845a 0x3842fb820f0ba6 0x299e116822f141e) (w 0xef41cb83450215 0xbdc180828308a6 0x8bc1f680e10bee 0xd1451a4a9d845a))) (q (q (w 0x25121a2c0e10bee 0x283c5468a67153a 0x28d42fb88a4946b 0x14fc4f04a3581c2) (w 0x299e524848a93c3 0x283c0d18b670689 0xd160b2822d045e 0x13a2546c1970229)) (q (w 0x5940d18345010e 0xd160708a35151a 0x174c54c83010355 0x83c115822f045a) (w 0x28d407085f70412 0x83c0c98110841f 0x4420c9ca3501c2 0x64c58083450336))))) (q (q (q (q (w 0x64e0708a35041e 0x83e36581470e15 0x83c09d81410d91 0xd741ac87d6841f) (w 0x16fc2db8ad8868b 0x5400d86d289d3 0x127251ac6df0032 0x105c24442b18562)) (q (w 0x7340e8858c951b 0x2a761ee8b329533 0x16242c681b30aa1 0x2abe02783d29553) (w 0x12d418785431131 0x2572559c003096e 0x1e8256cc6090542 0xf1a3d0c0f908ea))) (q (q (w 0x6fa56fc0f908da 0xfbc0498aed8406 0x11ac238889895f7 0xc242454b018006) (w 0xc4bb4b2b891a 0x1966001865892ef 0x1972007c003001d 0xc42c465d8006)) (q (w 0x199e001866690b3 0x199232fc0030cbd 0xc34346658006 0x1a2600186888d0f) (w 0x69a342c0030d09 0xc4a841a78006 0x2266001889892a3 0x2c92588c0031621)))) (q (q (q (w 0xc5974b258006 0x16ae2d589208007 0x1c4490c17b0345 0x226412f84b2965f) (w 0x2d9e34686ae9663 0x8524d9c5111365 0x144c26f4b79898e 0x1b8a5bfc4ab02fa)) (q (w 0xbba5c3c7d906b2 0x15fc2cb4b898006 0x1a1433e81789723 0x2e4e1ab858c82f3) (w 0x1db25cbc4610c95 0x201400d80150032 0x2e7e33382ee9737 0x82c46181fb0de5))) (q (q (w 0x2e9e30683d4974b 0xc6c4684bb18736 0x68c018819e8637 0x27ae4f581be91a3) (w 0x2ece2fe85ff103d 0x137a5dcc3e50945 0x2eee2e885c70a32 0x7260e481c70269)) (q (w 0x15b432283290b11 0xeac10284b89783 0x2f0e2ef82610a02 0x17f423882890785) (w 0x19c632e8670978b 0x18240bf82ab09c1 0x2f1e05289ac82ff 0x2e7a5e4c605146d))))))) (q (q (q (q (q (q (w 0xb1c1404bcb84ba 0x2f361f683b6858f 0xeb25e7c27901be 0x2f462218725018a) (w 0x209a5e9c17d09c9 0x128c20389e117a2 0x7ac51a83831046 0x98410b877d03d2)) (q (w 0xbf417b81d3056a 0x1fda5eac2450602 0x14dc28c8b4d1092 0x1df2424c5df0a72) (w 0x21264248bd7842e 0x2f6641181eb0ef9 0x1c0a5edc4fb0a06 0x2f7605880bf021e))) (q (q (w 0x115c5efc9b71055 0xf2c24e882717c3 0x91429a8849080e 0x9045ea87d517ba) (w 0xde404684a297ab 0x2365ee85df048a 0x14d429b83770b25 0x6442db84de97c7)) (q (w 0xeac12d84c1097a 0xe240468be303e2 0x14445ee8b4d0fee 0x14e429a85370352) (w 0x2f5440785df048a 0x14ec2f6863a811b 0x2f8425041f18a6a 0x128617e82f70706)))) (q (q (q (w 0x12845f0c1eb17ad 0x203c0f88827011a 0x236122824117aa 0x23604681e917ad) (w 0x213422d82211131 0xccc3db852b0ade 0x15142a384891056 0x216446a4333882e)) (q (w 0x16402f832f0a82 0xb0c48b8b930b1e 0x9841ac87b70a56 0x7c4199882680b3) (w 0x1644078b930b1e 0x7ac51a882306b2 0x9140e98bd703d2 0xbdc17e8b9b0482))) (q (q (w 0x2f6202cc7d50602 0x164199c50d0a0e 0x182c5bf40598faa 0x151e20b83a88943) (w 0x101c20b83cb104d 0x2f7442488d58a6a 0xbdc0468b9b00b2 0x904122830105fa)) (q (w 0x20ac5248b1c811b 0x17bc31d48498782 0x2d0258ec5350a76 0x115c41d4bd58432) (w 0x20ac5eec5fd0cd6 0x2f9602782ac97c7 0x2c744138be313cd 0x914120808d0fce))))) (q (q (q (q (w 0x64416284c0811b 0x14d429b84df09ba 0xb1427149e78a72 0x16dc25f84bd0322) (w 0x14e429a853713ce 0x12f42db84dc8323 0x208c2c982d10592 0x1f540c8877d0a12)) (q (w 0x139c5ed880f0666 0xb1629c85350a6e 0x14ec31d85b7142d 0x14dc29c85190a6a) (w 0x101c23f849e8593 0x163c05f834b0d2a 0xfa41f787e71682 0x209c29f8849100a))) (q (q (w 0x2d3447087f70592 0x7ac28c81911046 0xbdc29b81d317ae 0x90429c830105fa) (w 0x236122808d058a 0x14e429b860b142d 0x144c4f088e08323 0x7a451a81d30322)) (q (w 0x1f5417b830105fa 0x6460f58823011a 0x238402c826117a1 0x17bc0f884070fce) (w 0x64441383cb0c76 0xc0417e82f70a76 0x1f5412282410a6a 0x21245cd4059811a)))) (q (q (q (w 0x1645eb408d8fee 0x182c1d785d480b3 0x14e429d81f9114a 0x90402c87970bee) (w 0x14dc0cc806a8323 0x15426e406b8a72 0x2a1c0358b0309be 0x171c2e981fb0776)) (q (w 0x14dc0d48209041a 0x1392035c5f70a72 0x182c0ccc18112de 0x3a406a868f03f2) (w 0x14e429b819100d6 0x1ae02c87970482 0x64629c85370331 0x105c4028bab0579))) (q (q (w 0x209c13084a9080e 0x17542fa85f111c2 0x1f5415683cf079a 0xbf417b853b0596) (w 0xa1c27385390602 0xab6056868e8333 0x14ec510820d0baa 0x66427242c58a72)) (q (w 0x66629c853709be 0x11a43be80931009 0x6660cc89b702fa 0x115c23a83d51545) (w 0x26dc18082fd05ee 0x209c41587430332 0x64416285bd0be2 0x1643cb8241048a)))))) (q (q (q (q (w 0xa62035c06b0fce 0x1c920c8c6a10d32 0x1aa0ccc0d91362 0x2c40cc406b8c16) (w 0x1e5c0fc806a8333 0x374085405980b2 0x5dc46c406b9186 0x7bc51a8067031e)) (q (w 0x12f40a9877d0a4e 0x203c2fa84c502ca 0xbf417b81d30952 0x235429c85350602) (w 0x1f5427b82450482 0x18ea164c0591032 0xb2e29a853b0be2 0x191c0dc825d12ed))) (q (q (w 0x28dc52c83ad0c4a 0x1c940588613109a 0x171c31f820d1056 0x177446a82c90b6e) (w 0x2e6c3ea82810bfe 0xf841f283e70fce 0x1edc18082fd05ee 0x209c02c881900d6)) (q (w 0xb2612282410596 0x66607081990fcd 0x209c16487f7114a 0xb4612282410596) (w 0x8240b881970215 0x1fdc16885f50332 0x209c03581a90592 0x65e12282410596)))) (q (q (q (w 0xb2c4138199021d 0x6661208197048a 0x2a8c57e89110d1d 0xbdc03581970332) (w 0x1ae120830105fa 0x44c04384f30fa9 0x7ac51a88231056 0xbf417b81d303d2)) (q (w 0x2f5c02c88190602 0x1e5a0cbc06b0f2e 0x256c415419997ae 0x23441341a986b6) (w 0xbdc58e83e107d6 0x2e22046c30105fa 0x20ac4768bc9052a 0xe9c41a88e104ce))) (q (w 0x212434a882703e2 0xe242ef87b70a56 0xbdc17e8b9b11aa 0x273c1e141f18602) (w 0xfbc3ea828d1056 0x1f9c2ff838903e2 0x2c9811a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,15089819494550180372486),(2,548888),(4,118761685950662),(5,986386185466314899),(6,125906229469332),(7,1805979735667294212),(10,1053962173398220933),(12,1053962173398220935),(13,1053962173398220947),(14,702641815212294172),(23,562997787881611289),(35,11601929382714764460358457239573048944642750562308),(40,13825794191),(44,15772475569),(53,129204764418201),(60,7674750854955835465861),(70,9445791430963029835929),(73,1843241),(118,11990861078954968186946),(119,954862087519273109),(122,572019281996062790),(141,586853704731496090487578239174),(165,222108194734179),(166,5704802357),(167,9445818456959310561485),(168,72544293960510362747117716),(173,10773132750418941878276),(188,32038674249289998237229062),(191,8560329705974398263431),(196,7859218307238809895077),(200,2150187984958800258232302042628102),(201,1008923426667438233),(203,129207113228441),(204,15772057768),(211,1751958533056086060),(212,71028561334951113367355409),(216,563007134804353069),(223,1376296),(228,1067474069576982676),(242,15704924305),(248,633896332771005138594878365749),(251,1842004136921817106),(257,118760746066073),(260,103366241058964),(263,85771571437601),(264,140754468380820),(274,4612235521359775965229),(286,815235655193903188),(292,80273342496835),(296,1031445275377049801),(297,108311694327940),(298,109411205955716),(299,116008275722372),(300,124804368744580),(309,959366238378991749),(310,247610980104290664207699984388),(311,11953940565911115702276),(320,954875284611965060),(321,1026932878649892996),(322,1026937276964839556),(331,1031441426146336915),(332,12027736546106405347334),(333,12027736550504854511622),(342,1058461920909115524),(343,1035941177416278150),(344,1153045214430691535),(345,1035945575865442438),(349,125906229502109),(354,74357940975856943178858630),(355,7969948315127138263193),(356,633896332512750749051809095733),(357,1153060608599883957),(371,1040453574210543748),(372,7822126636516986896468),(374,1031423831812767891),(375,15053020595190753755202),(377,112709740839044),(380,113809252466820),(383,120406322233476),(385,1040449724912705683),(396,594278926303840326245927731336),(397,1153060606586691772),(401,1013420428419604628),(408,38387453479846891496267846),(410,968384434159108228),(411,572019280922140745),(418,1080973868241920017),(420,135255433822343),(423,126459138875433),(456,463918595274121235),(462,591805464962424588981524570308),(463,1031423832416747653),(470,50583239688212),(475,990910679573102740),(479,633901773527669425848832401556),(482,51682885550102),(485,1153060608667254972),(489,122060287959238),(492,562996688168853533),(552,1135030266232471708),(554,436900845800595473),(589,73753367372096930460377261),(592,130857387729065),(596,6678284360167790911561),(598,15436906723),(605,60480052568102),(608,1062977070777794724),(611,1071984270166614182),(617,617050328923709508),(618,54432000286740),(619,77380144848956314797605031),(620,139103321948336),(621,1108009218291196117),(625,1071984270166769830),(628,16443564201),(664,522476387627212836),(675,4612208489316181753876),(678,13429734148748914294828),(679,13429788193594314162220),(680,307042076661112988414421516332),(687,1080994217999302828),(688,5111771407403575510474127448834244),(689,1135037413527748780),(699,2271904730338006202848682145497134),(700,13503584177088541343783),(702,16108085454),(703,16040902862),(720,1044928033289609351),(721,68725651431484),(723,92367433310309),(725,8523595827),(732,15503605929),(738,1728678),(747,118761685328007),(765,972870438513442949),(775,8449622216635707965641),(783,16913490138),(794,77682818922118456211316889),(795,123160269275341),(799,1098977826827378841),(801,572025880072560743),(805,8523726942),(806,3837377671030823256069),(812,1751936540138848260),(813,4280081520999218257940),(814,1769950938648330244),(815,1787965337157812228),(816,563017029335293981),(817,14352044320389790793794),(818,1823994134176776196),(819,1842008532686258180),(820,4280131071041755308100),(821,122060287959253),(823,3350805),(824,19948382936384840604368900),(826,3350807),(827,3350811),(828,3252517),(830,3252519),(832,3350823),(833,14499618272979467206722),(834,1783483730447679532),(835,1819512527466643500),(836,1842030525603495980),(837,3350833),(838,14794766178158820032578),(839,129202415255684),(841,3252549),(842,50583374045204),(844,3252551),(846,14942340130748496445506),(847,51682885648454),(848,14610298737421724516418),(849,9445872495206566863053),(850,80273342496875),(851,756685010740740136),(852,12433582936723997425730),(856,1026900988382969956),(857,900800198816596040),(860,14462814868921438027822),(861,954843394345042004),(862,1134987379439861884),(864,80273342496894),(865,1080944183911415920),(866,963850593599782998),(870,436900846605951005),(871,4685981954811332132895),(873,657604719426961424),(885,1139548159779504309),(888,118209446748295),(889,684627416702812184),(902,8892362086054467592393),(905,139102516584601),(906,572019281996062758),(918,15053034108739421585474),(922,80273342496798),(933,77380587593325485431103688),(934,572025879535558743),(935,1040449725517078681),(936,1035908187637710950),(937,68726255427661),(938,118761685827750),(939,572025878662783005),(940,563007134804648013),(941,468429892288651341),(942,563017030409265229),(943,572010485164269597),(944,609139043437913678975249997990),(945,77380587534779238151790760),(946,139103926231185),(947,68725181653069),(950,1008886589873487968),(952,454914145604149268),(953,4280153591239049781284),(957,8523849838),(963,810728206269186100),(976,572017631654305817),(978,8486475169637500076200),(980,4949474988140540958171541778694204),(982,125357748199465),(983,972895730300952708),(984,563017031214735420),(986,1044962122311188646),(988,1044962122311188649),(989,633901773896676373164203933900),(991,574473093641759578005508784260),(993,1031423831812808851),(995,127008023158985),(1049,4353895523839958990921),(1050,463924093772251215),(1051,463918595878494230),(1052,846776247090651269),(1053,69827377938526),(1054,531476438915391510),(1055,4612208495363965493316),(1056,851250156950691869),(1057,8523595859),(1058,9076870068535266418886),(1059,72846082639502610793832584),(1060,129201005666391),(1061,118759403790489),(1062,69827377725500),(1063,8744279165676485886020),(1064,135802303979668),(1065,4353927054535982620742),(1066,8006697660041149349940),(1067,4686004467312716464159),(1068,262468981064678267941168398340),(1069,1080989266169634856),(1070,977365238222061640),(1071,977365238222078024),(1072,4280113054992770301988),(1073,73753182891143743537709225),(1074,995412079304810661),(1075,1040450275608510665),(1076,572025880072536158),(1077,139100369035433),(1078,4686004479957704302662),(1079,572025878662602781),(1080,73752777004220180550230217),(1081,977365240235425864),(1082,69827377938542),(1083,99517145063524),(1084,999917878962102407),(1085,1026943867390058592),(1086,123314344747336099095494722),(1087,572010484694507549),(1088,689132662241525788),(1089,15704924329),(1090,140753663131817),(1091,9445818456959310438553),(1092,9335178535356911689821),(1093,7379386762146062336052),(1094,9445872508951536042172),(1095,954832946366963796),(1096,689132665060360244),(1097,16845365342),(1098,8855126288044705611828),(1099,137997233078366),(1100,262470492037476332793191841836),(1101,8634058124478226407589),(1102,1098995419684708499),(1103,126457260343401),(1104,1153060609606779061),(1105,47834460618772),(1106,134153036538004),(1107,574473094970082794893887996036),(1108,74356907868128911886516256),(1109,15704924325),(1110,1080989265095893016),(1111,1040442028197224580),(1112,1071984270166769833),(1113,139100368904340),(1114,1085495064887853192),(1115,4280113056093489889316),(1116,8265105231901711605908),(1117,139104395690153),(1118,69826907979867),(1119,572022031446237278),(1120,1040442026653720711),(1121,103366240837765),(1122,77379886544991440625787077),(1123,633901773527669423098173825172),(1124,1044934630963486856),(1125,14429864102),(1126,1085478022457639048),(1127,140754468339869),(1128,1044931881915957381),(1129,118760745934993),(1131,8560320698775009566884),(1133,139103925936309),(1134,8486403092793753395252),(1135,131954817966121),(1136,1026940575633997924),(1137,572010484829143110),(1138,76473561146694288360972484),(1139,633898146196781235403344216216),(1140,139100368904339),(1141,139100368904325),(1142,572010484829167686),(1143,572025879938302044),(1144,436895898602479645),(1145,508960090381426720),(1146,508960090515308561),(1147,454914145604223049),(1148,810733700538114069),(1149,114905475416096),(1150,42540184515162581868990440970974199952),(1151,8412616116498780954676),(1152,4612235521359306440781),(1153,134153036538020),(1154,936841640957542536),(1155,1026930671908069381),(1156,1099004215777730733),(1157,4169432588350818664516),(1158,563015381611675733),(1159,4538421519069932724292),(1160,118761685459079),(1161,35667370430758769629257801),(1162,4612208489316181639228),(1163,4169419070955336572998),(1164,7379400237759766667285),(1165,1098977826827509908),(1166,900799097895395409),(1167,9335097462319832473764),(1168,1044931881915711623),(1169,4280081520999218651204),(1170,623968932482111630255734800404),(1171,436900846605959197),(1172,436900847075696665),(1173,122602056810528),(1174,8560320698775009263749),(1175,4612235521361185644636),(1176,563017031214735452),(1177,572025877857476637),(1178,963862685744357416),(1179,436896998315434013),(1180,9335025395928627650713),(1181,332152148205239737023341769194789487059014),(1182,9335178535360133562461),(1183,123708548391065),(1184,4612235521361185251373),(1185,972888031773270164),(1186,15705022645),(1187,16980517098),(1188,1026918033095172228),(1189,103366240018453),(1190,4685936913317500280857),(1191,4353927054535982473286),(1192,982960057972650308992139182084),(1193,135802303979653),(1194,572024230469492830),(1195,623994321104915166432152141844),(1196,74357239914028594649227462),(1198,9076811514592278274246),(1199,118761685827731),(1200,3837377677628094578708),(1201,12685058172),(1202,15705022621),(1203,454910297112084500),(1204,4353927054535982620710),(1205,572019282331623472),(1206,572025877857533981),(1207,135253286338695),(1208,56631627399206),(1209,16108085447),(1210,8117414164280978415764),(1211,314470321470415540720478142508),(1212,126457998540934),(1213,954862087519248519),(1214,122407650373614628820762655),(1215,9445872513900143747292),(1216,887308094182588581),(1217,121502545084448),(1218,140753193271453),(1219,16175153329),(1220,140753663508637),(1221,972888032578576517),(1222,9445818456959042117839),(1223,9445746396066469306525),(1224,118211661340804),(1225,73752444949314401467441285),(1226,8855473082259450224692),(1227,9076870067985174544455),(1228,9076838540034976899143),(1229,37783212016546201601605668),(1230,5132053810960900509431155993190494),(1231,9335097462319832539309),(1232,810717758291107892),(1233,14496768133),(1234,846776246755106969),(1235,4169432575156343152648),(1236,463926292795432998),(1237,140753663508668),(1238,163423802254450952530827460612),(1239,572025880072347679),(1240,562997787881611284),(1241,9076870067985376272585),(1242,126457259827241),(1243,8523849822),(1244,69827377684511),(1245,9076843046387410083975),(1246,51682885672982),(1247,9445872513900143747260),(1248,4021858626415561875526),(1249,8855473099851636269140),(1250,7969952822025031950489),(1251,7932901689195534319751),(1252,69826572509278),(1253,16980459709),(1254,1026930674659663941),(1256,14966317181),(1257,69521056619354309393874973),(1258,562996688168656916),(1259,572004987136368665),(1260,124807187701924),(1261,124806717800596),(1262,968391031027835033),(1263,3837283095438514528273),(1265,131956697014313),(1266,129201140113495),(1268,98966247473193),(1269,12080971928),(1270,140753663508661),(1271,9298185943824139460677),(1272,1135006070667460660),(1273,98964435820596),(1274,138550545408052),(1275,125355601207437),(1276,463922444504809545),(1277,1013427024415588488),(1278,1080989266974941236),(1279,131956697186409),(1280,125357748371561),(1281,125357748199454),(1282,131956697792617),(1283,1026937276695650388),(1284,1135039062794535017),(1285,1080989269122424916),(1286,131956831232101),(1287,117110136447109),(1288,15302295669),(1289,1026930678283706420),(1290,1135032463845720169),(1292,140753193369745),(1293,436899746758762513),(1294,563003284634443793),(1295,131400163344502),(1296,1098981675319574661),(1297,140754468815029),(1298,68916889132202542184505492),(1299,4612172464368527310884),(1300,3726656680789190877209),(1301,4169432588350818648072),(1302,508960089911697440),(1303,56826191711672146827321412),(1304,1108003719926767687),(1305,9445872505102641103025),(1306,981897982155816976),(1307,69826908004443),(1308,123314603042287727034376258),(1309,64079746868077093224218708),(1310,436899197338517535),(1311,968373436022988947),(1312,302093037177446991626880196658),(1313,671100121857540164),(1314,522470889196527684),(1315,572010485097603104),(1316,14362091615),(1317,344406301240456781604946178421155097722960),(1318,4685981954811332124701),(1319,53332690001950),(1320,4280059003001081602073),(1321,1135039062526623920),(1322,125357748953229),(1323,68727262240860),(1324,563013731270221853),(1325,572024230804594735),(1326,727944410248868925175312482310),(1327,572022030170726447),(1328,307042983687519092713074475052),(1329,1040453574143418569),(1330,1108007568553976009),(1331,117654254485536),(1332,4353900032388126400519),(1333,4353900032388327940143),(1334,4280131071041889673252),(1335,35667149065323536439697440),(1336,103915996545052),(1337,16980025492),(1338,4280131071041889673284),(1339,16980025508),(1340,4280113054993441464356),(1341,69826908086366),(1342,141295700902000),(1343,815241702440665116),(1344,35062686146509022329151556),(1345,8560104498502420471974),(1346,4612172464368527114300),(1348,3837359656632179695633),(1349,127008962560169),(1350,563003286044188752),(1351,69827377766431),(1352,76170185763930494244798588),(1353,118761685827679),(1354,97315235692560),(1355,69826908110907),(1356,508963937866604583),(1357,70730204196258027646017668),(1358,9335065929424987373764),(1359,2271899778577775274351287710793772),(1360,563003286044188704),(1361,981902380337037398),(1362,972895731106521223),(1363,14295670941),(1364,20605326119329653072614739004164243522),(1365,131400163369078),(1366,604183655912936430039030988932),(1367,999917878961578119),(1368,138546787393631),(1369,1293597046759004971236982133828322460260745252),(1370,122408425186410819356295234),(1371,119688342092277903713206338),(1372,121502545199136),(1373,8855446076609772716231),(1374,15503605895),(1375,9076838534540707905671),(1376,37783101295547712356819004),(1377,959366236432547868),(1378,99516809453716),(1379,1080983771162443888),(1380,70125667467949770584162437),(1381,563013732344234075),(1382,8560262142083443769477),(1383,76473782561661418051313829),(1384,1035897740867788830),(1385,1139543212715376797),(1386,562996688168656921),(1387,4612154448320548937801),(1388,8523409192380991725769),(1389,14646949005897947717636),(1390,12027664488512367419431),(1391,4353841476795803885593),(1392,4353900032388126875727),(1393,88859848099756237056704551),(1394,959366238378950809),(1395,436893149621911583),(1396,4169450606599229276177),(1397,508960090515644448),(1398,118760745934888),(1399,7785431306752970793092),(1400,3837377677628094857224),(1401,1035950523265114246),(1402,1035941177416278153),(1403,609136020865042665328319463561),(1404,572019281996029983),(1405,15101141145),(1406,118759403757715),(1407,4685909890617472966685),(1408,2576128491667288936085707345477676),(1410,73752887527039391577047172),(1411,81919790997589),(1412,103912372674652),(1413,7674638263315883761800),(1414,76473782561666368001245357),(1415,436900847075713041),(1416,172883050800949323862564456989101379829804),(1417,959370086871089300),(1418,92365487071272),(1419,508960090515800137),(1420,9003074085041173471396),(1421,86321931624581),(1422,1153060608600088764),(1423,1067469673342738564),(1424,9003002018649834406021),(1425,436899746758762521),(1426,160630891364396463137371789459258297491460),(1427,436900847075713049),(1428,77380587570790436877090848),(1429,53332622811168),(1430,35062686146509021792247844),(1431,1044931881915850887),(1432,10597091255186772397815503801025967503148503646252),(1433,9335065929974743187652),(1434,1153050160085246100),(1435,9445872506202488479932),(1436,77380144848956865694474416),(1437,118211795427476),(1438,508960090515300369),(1439,67103500528900082706825364),(1440,981897982155882520),(1441,8634089656273023344775),(1442,74357719601440902302261449),(1443,131956831232073),(1444,1031427680908943508),(1445,69825498636355),(1446,8781695141208057897161),(1447,70126147096801536703266948),(1448,1153060608667254941),(1449,9445872513900345000093),(1450,8449581680390569533588),(1451,118760611717255),(1452,572010485164728352),(1453,792726454291046533),(1454,9335178530960543547549),(1455,8117540273316345094277),(1456,1108004270019068111),(1457,92919001415825),(1458,9002984002601856114836),(1459,12876304794493026664514),(1460,9335025395928628043977),(1461,1139528917520589001),(1462,959377231817375880),(1463,959377232891158676),(1464,1139534415682830552),(1465,69827377897575),(1466,9445818463007429755049),(1467,8449599694788474871961),(1468,1108016365787996326),(1469,9003056070092773687460),(1470,436900845800644625),(1471,1108016365720871081),(1472,1108007568822436055),(1473,423386199433142297),(1474,9335097462319832506541),(1475,9298059812248247607377),(1477,8265105231900637823121),(1478,4612208489316181753924),(1479,12027736547755672788998),(1480,72846488539945770031890608),(1481,4169459613798484222000),(1482,959377233696596121),(1483,69826371133527),(1484,16510140563),(1485,1008926177124515936),(1486,72846340934460285912645768),(1487,262470492037476332790507159556),(1488,118760745934983),(1489,69827377766487),(1490,604171565363247490315808981016),(1491,122060287959250),(1492,4990047236500344315685011329433734),(1494,10268770325),(1495,5645316239881824518212),(1496,122060287959187),(1497,1884279),(1498,436900847075663889),(1499,8449599694789079015572),(1500,9445746396616157954201),(1501,8781690621112601616550),(1502,8560081978854747472005),(1503,1044962118485549192),(1504,38387896309805347112812623),(1505,32644723754748930249170997),(1506,572004986935435337),(1507,163423802254450953630540414980),(1508,69825498669143),(1509,17614096571487847391846150224063021060),(1510,8117526769666905809044),(1511,990909029500002437),(1513,9076870067985174806697),(1514,981897982155882549),(1515,15771959349),(1516,129204495450152),(1518,972895731307241597),(1519,15771607134),(1520,132506923180085),(1522,963883583378350217)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2740289,get4 s2740289 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2740289 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23f2168c9770c8d 0xbf417b853703de 0x159c41543338a6a 0x1f5419988231726) (w 0x2a8c1f283e71736 0xbf417b81d30592 0x206412082450602 0x65c035879700b2)) (q (w 0x13c427c8bd88593 0xb2602c88190592 0xfbc1f381f10fed 0x208a046c08d0fce) (w 0x7c6035879717c2 0x1f540f481a91469 0x139c0f8808d17ae 0x1ac3cb81970592))) (q (q (w 0xc0417e82f703a6 0x16440c8241048a 0xbf41808bd500d7 0x86c3be408d85ee) (w 0xc040358b41032f 0x20aa035c2f705fa 0x1ac0f588230c86 0x2343cb82cb104e)) (q (w 0x20642ff8241048a 0x8643cb405980b2 0x51c20c848e80d7 0x6a606f89fa811b) (w 0x21c0e9c3e70225 0x90606d810a83e3 0x1752164c0df0229 0x14e429d83930c1a)))) (q (q (q (w 0x1a3a199c5f703f2 0x258c16543af83fa 0x260425e42cb904e 0x35c08543cd897e) (w 0x13ce04981be879f 0x194c2f8844f0c81 0xbdc29d88270596 0x18e217bc5350602)) (q (w 0x14ae29a853b0bde 0x14d44078877097d 0xe4c54e45938a72 0x14dc3058bd28f6f) (w 0x17d42c945398a72 0x6e425a4593901e 0x20c17048d5836a 0x19e434242e187ce))) (q (q (w 0x103c312467982b6 0xfac08746858c2a 0x16dc2e3820a91b3 0x23f602a82ae8b8f) (w 0xfbc3fb828d0fa9 0x15ac44c495b87ca 0x278606c88b8939f 0x1fda4f3c6130c4d)) (q (w 0x118457549fb88c2 0x2974332867e942f 0x91c11687248ccb 0x2a1e02c8145146b) (w 0xd5c54ec4610911 0x2e2606d810e9607 0x15062a185411131 0x44c4d185d70d1d))))) (q (q (q (q (w 0x123c20f8a349757 0xd2c02c8805150e 0x145c0cb4a358596 0x208c29b85950e06) (w 0x65a543c0590a6a 0x28d40354bd18a42 0x16429a85370b32 0x14742794a359046)) (q (w 0xccc3f38261101e 0xb04161828d0fee 0x1941a5859509ce 0xddc3ea837d0dbe) (w 0x16429a85370b32 0x206451a806b1046 0x29922ccc703150e 0x11843f387f70c1a))) (q (q (w 0x123c246841708ae 0xd2c1bd86df0292 0x14d429b80590b2e 0x299620b84a8946b) (w 0x1ac2c983330fce 0x1f540cb8ba30fee 0x1944413882b146a 0x1ae4118655100a)) (q (w 0x1f9c5d183330fed 0x203c10c879714ca 0x20ac32888270a3a 0x1ac0cb8655100a) (w 0x15c432245939046 0x2f443ea4a3588ca 0x1c0c2cc806b0b26 0x69c35a406b9046)))) (q (q (q (w 0xd863548360834f 0x514392823516b9 0x1a522c9c5350a76 0x199a2ccc9bd020a) (w 0x189a354c0f701f6 0x1c0a35ac6170442 0x10ec2954197832e 0x1e5c10c87028a57)) (q (w 0x209c40286530596 0x164c3f34a8797be 0x16340d985888b27 0x122c1d485928367) (w 0x2c420385db1086 0x258c415864110ee 0x1e5c2f88a7714e6 0x14d429d88270432))) (q (q (w 0x164e3818a87032e 0x21de20b85991541 0x2a9c392841f1251 0x2a8243bc8770fce) (w 0xccc3a187e7027e 0x8643cb88770fee 0xcce3818a870b26 0x17c40fc86f10589)) (q (w 0x105424742c58c1a 0xb144fd88048b27 0xb2c4b186531056 0x65c38182190f2e) (w 0x2062162c8270666 0x16e440c43338a72 0x17f403581f90c86 0x8643cb8197058a)))))) (q (q (q (q (q (w 0xb2a035c7031056 0x24020cbc8270ca6 0x2bf45d542c58712 0x1ac4f287f707ca) (w 0x175c1568af68597 0xf9408989a3021e 0xeda156c06b0c1a 0x110c5a847038066)) (q (w 0xb2c0cb48778ca6 0xa1c4ad8332832f 0x215c3a142cb80d6 0x1ac1f587e70bfa) (w 0x101c34a42cb8596 0x1f9c23f80c516e2 0x194c43b852b0e4a 0xf0429a830105fa))) (q (q (w 0x13cc0cb87970596 0x1c9449987e68667 0x1c434780cb019e 0x209c08789a30226) (w 0x1e5c27982cb0666 0x16e20cbc06b032e 0x44c15685d7075e 0x1fdc1f28afb1346)) (q (w 0x201403584f3032e 0x26dc41341979056 0x1c4c31f82f6855b 0x1ac31085f1045e) (w 0x16b426842cb83f2 0x1484328859485ef 0x27244fc88230faa 0x238c14385391032)))) (q (q (q (w 0xab2199c843104e 0x20ac0cb84610596 0x1df44248332875f 0x14dc1d78797042e) (w 0x20ac23080590a6a 0x1ec1e74333832e 0xf3e0198280875f 0x1b7a23fc3e71285)) (q (w 0xab4415452b96c6 0x6660cc82ad8596 0x20aa165c5ed101d 0x2df429545378b56) (w 0x14ae23f87d50e86 0x14e603581970162 0x2642347c1f100d5 0x23f404d83db006a))) (q (q (w 0x2040ce817d00a2 0x1a3c3ea8b7d0dbe 0xc0417e847d0e86 0x1ac0cb848100b2) (w 0x81c0a9852b0c1a 0x1ac2ef81970a72 0x1e5c19987f70a6e 0x2c5a01ac199055a)) (q (w 0x17bc3208823080e 0x14d429d8b1d0ca2 0xb2c3204059832e 0xeac3ea840704c2) (w 0x210c34788270752 0x14ec29c882b136e 0x87c19987f70a6a 0xab43cb85df006a))))) (q (q (q (q (w 0x16441342cb8332 0x1f545c48725044e 0xb2c3f383e10d1e 0xd410f83330fee) (w 0x1ac0cc82ad0f2e 0x166234882a806b 0x1d0a035c26110c1 0xd601a819700b2)) (q (w 0x197a02cc3e10cd5 0x1245e34197818e 0xab60c883c88333 0x1aa433382950791) (w 0x99c54083a6852b 0x1a3435784288597 0xbae175842885fb 0x1d8a180c22d0e55))) (q (q (w 0x231a199c22f0ca6 0x10a6329844311ce 0x1912295c21b037d 0x1cf229ac6410c22) (w 0x14de11782470ca6 0x208229cc61112a9 0x8d4214453b8b12 0x184c16282ee8853)) (q (w 0x1232335c46b08e2 0xddc16c468d864e 0x3343b6468f8a2a 0x8dc51246af8302) (w 0x85451086ae846f 0x1abe0fc88a50c16 0x1b7e06c822d1449 0x2e7a392c0d91165)))) (q (q (q (w 0x1362144c2630512 0x17d445244d9845e 0x205406c822d0e87 0x1caa3bec79d0e56) (w 0xcbc0c847978e4a 0x7143828535117e 0x23ac3b181710ca2 0x17c4257800514ee)) (q (w 0x1bbc38386e714e2 0x105c2048049080e 0x1b7c39447d58832 0x1caa3f3ca710ec6) (w 0x7e431f47f78dbe 0x201c0d68b10900b 0x2884405865102e2 0x17c41178a770ec6))) (q (q (w 0x104421184251012 0x180420386df0e3a 0x1bec40180050712 0x12bc34a81f90a56) (w 0x228429c88068847 0x14e6405822f111a 0x14e432889c9100d 0x8bc40586af1002)) (q (w 0x1c7420384251012 0x1a540fc85f50c7e 0x1e3c37d84230ffe 0xcbc29a44238a56) (w 0x22fc0b88191038a 0x29dc0fc87271442 0x1f9c39486510be2 0x1453887d50dbe))))))) (q (q (q (q (q (q (w 0x10542048407095e 0x12453d8419082e 0x3f4333887c8a6b 0x1243258731065e) (w 0x29ec13482610a6a 0x17744de83ab0786 0x14ac00283890c02 0x1c2229ac0930846)) (q (w 0x14d429cc79d0fee 0x108c29584070832 0x14d634a84af0126 0x13820d5c0350355) (w 0xaec0d546af8302 0x1f5620c86fd0dce 0x6aa3f3c6df0e3d 0x1ca23fbca7702d6))) (q (q (w 0x1f9c3fb85f5100a 0x1064203852b0faa 0x24c2118535082e 0x203e44b863c8fab) (w 0x190440cc55d0355 0x8d42f6879d112e 0x1f543cd87910e22 0x180420384170832)) (q (w 0x1a5429a80930846 0x14d63cb87088847 0x29c439487430dbd 0x29cc4db88088e87) (w 0x7fc21180b10126 0x1f5630d86488f2f 0x1924197861905dd 0x146c16c48238c96)))) (q (q (q (w 0x2042413c3ef06ee 0xf2c40c80351356 0x251c40848198ca6 0x209c393482b806a) (w 0x110c40c48278e2e 0x20664158827046a 0x1e5c04982170f1d 0x30c09d86708f2f)) (q (w 0x30e0528005124e 0x208a413ca730ddd 0x208a415ca7b082a 0x212620a8a7b000a) (w 0x209c5c58a730da1 0x1e6c3a1870690af 0x297c0e8818e8e87 0xa64266818e90c3))) (q (q (w 0x1a1c42b8b7d03ae 0x29ec240864b10c2 0x1434e86830d2e 0x1a320ebc04914f6) (w 0x1d0c42b81d70282 0x1f5442486750202 0x29142038415082e 0x840138025074e)) (q (w 0x30c05880a5135a 0xf0c02482170846 0xe843cb8481137a 0xe2430083c10bba) (w 0x1a82012c52b000a 0xbaa0ebc421081e 0x24c40542e585ca 0x1c2a266c02505d7))))) (q (q (q (q (w 0x1e72221c7470886 0x10643a186758a6a 0x942958407082e 0x85c21180b1099a) (w 0xf0c0138198804b 0x18042ee89bd074e 0x1e72013c0050712 0x124061419994e6)) (q (w 0xe2430089bd0786 0x108c0128027804e 0x96266852b042e 0x20c2061c4190a71) (w 0xa3c14441998332 0x3fc001428984ba 0x97414482ef0792 0x11cc23680b70712))) (q (q (w 0x11b6329880a8847 0xcb423981010791 0xc00782ef0ce6 0x2dc06380050712) (w 0x202453b878e801f 0x106433a88308203 0x85c012852b08c2 0x133623a873c865b)) (q (w 0x24c012832d1016 0x172425e432d8d2a 0x2024539878e8a73 0x2c410b80930ce7) (w 0x11840cc4675865a 0x9419680b10cea 0x143c25e432d842e 0x1a3623682108ceb)))) (q (q (q (w 0x1e723a1c55d02dd 0x12ac33a468d8d1a 0x1e5e01a88c48ceb 0x25122b0c0350ac1) (w 0xd44b24849806a 0x218601a898490af 0x22aa43bc03513d9 0xd44d548ab806a)) (q (w 0x22fe01a89ca9167 0x52462c03511b5 0xd45114015806a 0x236e01a8a18918f) (w 0x792473c0351465 0xd400c41e5806a 0x6e01a801a8033 0x251a475c035130d))) (q (q (w 0xd44c44901806a 0x250e01a8a9a9267 0x1d924a2c0351669 0xd44414765806a) (w 0x251e01a8b429107 0x209201ac0351135 0x42c384489b94ae 0x2596231874892b7)) (q (w 0x614012898588c2 0x26262ee8b8c930f 0x17d44c8c91b0355 0x24c3ff878f03f2) (w 0x1405286709357 0x26b64248208814b 0x261c05882171355 0x1c744b6880a9357)))))) (q (q (q (q (q (w 0x1cac11688a49397 0x21de32a887693cb 0x105c34a49ed8e4e 0x26c43be870893f7) (w 0x26ac0c282170a56 0x286600a87868efb 0x1df60c2877d0659 0x1f9c2fa88050e15)) (q (w 0x13cc37d47e7880e 0x1f9e39881850fce 0x1f9a31fc5f50c7d 0x85c29586951362) (w 0x1df423a84611356 0x6141968185004a 0x944b282ea865b 0x7dc52042eb830a))) (q (q (w 0xbac309866b11de 0x17741c483a714b2 0x1410b80250c02 0x2d419681850a56) (w 0x32405385b4816b 0x19ac477866f0962 0xe9c13482eb0c26 0x9430085dd0712)) (q (w 0x6142958005042e 0x29e34a80b5065a 0x1bec3c786df0e39 0x7de3118a40816b) (w 0x105c21284f30169 0x14ac10b80a7080e 0x29e19684af030a 0x8b410481530a61)))) (q (q (q (w 0x109452b44b181b2 0x1c043ca84b10e46 0x85c29585dd014e 0x19ca053c32d030a) (w 0x85c0498987160e 0x118406144b1814e 0xec4a440c3880e 0x29cc19981010a6e)) (q (w 0xbac23a87310e8e 0x9410b852b0186 0x29c19684af030a 0x42a012c4b1080e) (w 0x940df40a789a6 0x1cac0a98ac48187 0x1a5405880bb144e 0x202c43b882f0a7e))) (q (q (w 0xbae4c287091062 0x1c22196c22d1109 0xcce2ee879d14a2 0x256a175c38905d6) (w 0x27ec4e680b1010e 0x40c25783891312 0x1f6a258c0250f06 0x2c419184d391ee)) (q (w 0x1a5401287830712 0xbac41884b11016 0x21c2908b9c85d7 0x2ec1808b488963) (w 0xc060588709102a 0x14de34a80c305d6 0x188e00d80191431 0x14de1c485370665))))) (q (q (q (q (w 0x19be0b08557097d 0x155c26046738a3a 0x1ea23bec51d02c2 0x17d45a489db043e) (w 0x108c3a447a982ca 0xc8c3ed87a90f3a 0xe9c12d89851016 0xe240588831102a)) (q (w 0x1417586010bba 0x1a5429b80c30206 0xa0403d81a485d7 0x2ec214872a8847) (w 0x1a5438483a10162 0xf0425789851016 0xea2214c2eb08ae 0x30c21483330602))) (q (q (w 0x22e2199c5dd0712 0x10a61e083a1160e 0x14de24080250f06 0x1cac3d4c883119d) (w 0x11b4058868d018a 0x136644184d88d1b 0x22fc3f3c883048d 0x14dc34683a8900b)) (q (w 0x17741c483330f06 0x1cc2175c2eb004a 0x2972199c6e9017e 0x144c5bd453794d2) (w 0x1bec05f878e8d1b 0xfbc04388469293 0x256e14783c8908f 0x1e62258c3ef0961)))) (q (q (q (w 0x1bba4b2c705017e 0x23e647c86e7018a 0x190404780910abd 0x148459c4987826a) (w 0x26ae0a9899a9313 0x276e2fa81650d19 0x1db211bc2bb046d 0x6aa15dc0cb01ae)) (q (w 0x3fc4ad4a1983c6 0xc044d5820892b7 0x1cac11680b1074a 0x6b40d54301884a) (w 0x7dc134877302b6 0x1e7443b882f0712 0x240a0fbc4171016 0x189a4d5c5f502ca))) (q (q (w 0x7dc0ad85b1036a 0x21dc417853f0ee6 0x205413484171016 0x1094395822d1356) (w 0x207a0adc7830f3a 0xc041d5815b0b72 0x19ec41781f90712 0x18042ee874912fa)) (q (w 0x108420b880b10ee 0x1e0c3ce82eb0f8a 0x5740d5415b804a 0x364180c20903ef) (w 0x943c1822d02b6 0x1e7417584250e56 0x16c60fc85b882b7 0x1f6a33dc21902b5)))))))) (q (q (q (q (q (q (q (w 0x207a439c8730406 0xf2441b82871516 0x98c4e6865f01fa 0x18044ad82b50f8a) (w 0x3c1d548378712 0x75c439883712b6 0x19ec384874908e6 0xfe430085dd0712)) (q (w 0x10843e280250f06 0x56e0ad82eb082e 0x2614175c46d1009 0x56c41880250f06) (w 0x2a842cc802682b7 0x1774528447393f6 0x29606380a48b33 0x22e2013c0270d29))) (q (q (w 0x1204214467b8162 0x6c00c801c906f 0x38c379495b802a 0x1cfa4bec6e701a2) (w 0x166a511c73711ee 0x1ffa519c3770a42 0x2072520c8011516 0x16e2528c9ef1516)) (q (w 0x24fc3ec4a5783fa 0x26f407c874894bb 0x20da52fc15b0e12 0x10640134a69882e) (w 0x1caa013c79d0a6a 0x9c41845358832 0x40c0ad880b14d2 0x9e012878314be)))) (q (q (q (w 0x7e42dc8833103d 0x9c24088730c02 0x297c0ad83890f3a 0x2e7a013c0250f06) (w 0x205441a8a8184d2 0x2cbc460851f103e 0x44c12280fd07e2 0x1b0402480710e92)) (q (w 0x32c1d583c30fce 0x1054395823501ae 0xe2434a84090832 0x20c43e286010bba) (w 0x26f445c80b114d2 0x943c1815b1016 0x20d61d083c114be 0x20bc29f8bc31509))) (q (q (w 0x27342e887b90a2e 0x207c54585b9102a 0x1e0c1c48287051a 0xe241e182b5004a) (w 0x56c01388730c02 0x1e0c52f88350902 0xbac4184027804a 0x1e0c41a8481004e)) (q (w 0x17443dc4025804a 0x56e28c80278b72 0xbae230841708e5 0xbba239c8270e0d) (w 0x291c59586a9064e 0x118408280bd091a 0xbac2394105849a 0x11844de80b1020a))))) (q (q (q (q (w 0xbae1c4802511c6 0x1c1c239c86b0355 0x46c0cd82da904f 0x1904328855f062e) (w 0x17c453b886b1142 0x225c41380f90e8e 0x941d08a711356 0x46e12d8601137a)) (q (w 0x46c37a80f90e6d 0xe841e0848107e6 0x11844de88e3050e 0x106420383ab13f6) (w 0x941c482eb0752 0x209a08dc0c30bba 0x46c5e28263164a 0x27ec471824d08c2))) (q (q (w 0xea420483ab061a 0x1774012838905d6 0x1cc208dc0c30c02 0x46c377819b81f2) (w 0x46e0128461137a 0xbae3a885190f71 0x20d6385822d0601 0x30c374802f0162)) (q (w 0x19aa435c02508ea 0x30a335c5dd0d52 0x944d88475106a 0x190c33582ac8d53) (w 0x98413480410e8a 0x1cf439f873510ee 0x8b406880e31356 0x11c412580c30712)))) (q (q (q (w 0x17743098601058a 0x1c2c012847508d6 0xe241d586e90d52 0x26c423a811b0bba) (w 0x11d4398802510d6 0x29cc4044269804a 0x19ae4b18300855b 0x7ac290839d1465)) (q (w 0x20d626c87468d53 0x9a439e802508ea 0x30c08d802508ea 0x9a601284750e62) (w 0x1ca2435c9b70049 0x20d439e487394e6 0x21ac061811b106b 0x2e0c413411b84d2))) (q (q (w 0x9a443580c30236 0x9a654086fc8237 0x1cc23d4c6530f51 0x9408d86ef13ae) (w 0x1c7c29f89ec8237 0x8b44b686270e3a 0x11840068301043e 0xcb2006c5dd0c26)) (q (w 0x34012432d8caa 0x189e058866b001b 0x26c400680d90e15 0x36313802508ea) (w 0x59428f88830349 0x30c00688348c4f 0x9423a84610236 0x3601284750e62)))))) (q (q (q (q (q (w 0x1ca2413c17b1199 0x29a420c89e108e6 0xf041d08481106e 0x2306006886a906b) (w 0x2022335c0c30cd6 0x294241ac83508e6 0x44c1f787d9051a 0xf0c14386bd00e2)) (q (w 0x18042ee83890756 0x374435883509b2 0x30c33580b1019a 0x20da335c00d0236) (w 0xe8445c48358832 0x194c40248378782 0x20dc460879b12c7 0x20de33580c30236))) (q (q (w 0x56c3cc89c90f25 0xa1c08983f11202 0x32c3c388e300e2 0x1e3c41a871101ae) (w 0x46c1c483c10742 0x21ac3cd80250186 0x258c335800d106e 0x34335886b0f36)) (q (w 0x98c5e5400d8186 0x96417586b28237 0x1bfc54586fc85d7 0x20d62b786468cd7) (w 0xa3c1e48043057d 0x2a2c4b98b7e8087 0xc2405343c98c16 0x10c1d580b1001e)))) (q (q (q (w 0x3430085dd0712 0x29e081802508d6 0x20de4048901100d 0x108424e86530e0d) (w 0xeac05f8949001e 0x18042ee83890086 0x118422b800d03fe 0xfd4203802508d6)) (q (w 0x29c1d082b50782 0x3e2ee8389074e 0xeac05883230e6d 0x3c23a85dd0712) (w 0x21c5d74043804a 0x17741c480430f9a 0x3e007802508c2 0x17741c483330755))) (q (q (w 0x9423a800d03fe 0x25241d5400f801e 0x30a021c1ff0bba 0x1954499400f801e) (w 0xcce5458740814f 0x1d042da81f30b71 0x29c3a286430296 0x184c23a838904c2)) (q (w 0x7ce30085dd004a 0x1c2c0f9893f0e6d 0xc3434e8475084a 0x92c012847108d6) (w 0x7cc4b1874683e7 0x7ce007802508ea 0x1cdc3a284af008d 0xb1419180a71446))))) (q (q (q (q (w 0x2c405b80c70b6a 0x89c34a82010e16 0x17741c48613109a 0x11e00680250c02) (w 0xd6c24f864f0e89 0x20416086cb0696 0x2eb4144844300ae 0x3434a80b7018a)) (q (w 0xc8c39b87470496 0x7cc02386950162 0x94235847508ae 0x11d439e800f0496) (w 0x1bca007c02508c2 0x15bc2c540478432 0x11d410c86e883e7 0x30c0068025001e))) (q (q (w 0x2062100c86b001f 0xb0c14c8a5d0ace 0xc1418482cb0502 0x192c32488230b5a) (w 0xb94085805700f6 0x196433386970d5a 0xa1c02483230cba 0x2c405b80c5018e)) (q (w 0xe844de83ab0786 0x9430085dd0712 0x14100800f001a 0x9a14cc4810206) (w 0x201452e40278a2e 0xe8433d83aa858b 0xa642ee83890782 0x23e43d487068533)))) (q (q (q (w 0xe241d582e5817e 0x80400681ff0bba 0x7fc17243058532 0x124333882a85cb) (w 0xeac1e180b7018e 0x17741c4814d137a 0x3c00680250c02 0x31c1828042818f)) (q (w 0x10e00683890532 0xad4146896314a1 0x194c16240c7850e 0xf0c063829994ba) (w 0x80400786010712 0x1ea439342c58086 0x17b429c43059202 0xc8e4bf851d0aa6))) (q (q (w 0xe2430080c70785 0x1ca4053882c818f 0x6b43444305860a 0x208c0d5856f0c36) (w 0x94182864b0c92 0x18041e1830d0496 0xa4c13443058712 0x2ce437f80fd0aa6)) (q (w 0x7ac01385210dd2 0x1c1c38286f50ca6 0x86402482870496 0x9a61c486010786) (w 0xfd60c8832f0c95 0x104413484439392 0xf0c02480c7060a 0x943008389137a))))))) (q (q (q (q (q (q (w 0x92c100800f001a 0x31e1628043061a 0x5dc0be84bb0dfd 0xb16457815a84d3) (w 0x1c43588a8b0ea1 0x19c405189a30226 0x102414480fd0206 0x98414683f11482)) (q (w 0xf041d082b504c6 0xa1c06380430496 0xe2430083c30092 0x1f42051c00f137a) (w 0x206a144c7d7004e 0xa240ad881d1202 0x6ac0d689768513 0x20da182c7d50c96))) (q (q (w 0x180414483050812 0xa26143830d0496 0x44c0fe80710d65 0x1f4411a85b916be) (w 0xc161f887d90e2e 0x56c400840907e9 0xa1c20383a1060a 0x1f340ad8800860b)) (q (w 0xa244e4830511e2 0xf0c14380490146 0x18041c483c1137a 0x804007800d004a) (w 0x31c021830d0496 0x1024592866a8147 0x2f14143828d1482 0x98430083890786)))) (q (q (q (w 0x98e186824b04c6 0xa2637d80f90e79 0x1c1c182c9010e09 0x3405182010432) (w 0x92c14484090886 0xe241e18049061a 0x28c3008263137a 0x940078043018e)) (q (w 0xe9c12e88228087 0x18041e180490006 0x28e1c485dd0752 0x3c01289bd0532) (w 0xe242cc80050402 0x10c214800d0086 0x2e3c4e4835e818f 0x12240a08327060e))) (q (q (w 0x28c17286fb0916 0xc052869b0d56 0x1a541d383c30092 0x3c01285dd137a) (w 0x10c2cc80050402 0x31c1c48601001a 0xc2415e40038186 0x14cc3008646801b)) (q (w 0xc41480030a5e 0x3e42b87e68007 0x2eea012ca491015 0x5f40ad85b912e6) (w 0x20f408283c28087 0xb6a051c6050712 0x2642061c36d04ea 0xc3417e40c783f2))))) (q (q (q (q (w 0x56e5f281a2820b 0x1652100c1ad1131 0xacc16e4263943e 0xa660b0891e8513) (w 0x12fa16ec64f12fd 0x2692172c5530a3a 0x247c0d542fd8476 0x59428f88c513b2)) (q (w 0xd7e487892e8613 0x1af21fac0710d81 0x12fa208c07b00e2 0x128a214c4c3163e) (w 0x110e3dd8639062e 0x2c7a0f9ca5b03e5 0x127e26184bf007a 0x1c422c5c5ad1565))) (q (q (w 0x276424f4599846a 0x10fc31146599692 0x28640ad443f885e 0x16e401384c70686) (w 0xa3407a415b82fa 0xa3e1478b9e8cbb 0x170e2db85c30985 0x12c2335c96f04a9)) (q (w 0x12c61bb88470f2e 0x81a338c1571131 0x16b4324420782a6 0x1a261228b2e8cf7) (w 0x4161d581050751 0x239a34ac8830345 0x18e234dc8cf046a 0x17b42ad82730a72)))) (q (q (q (w 0x18e62ac81aa8a73 0x277a355c6051065 0x92c08d46ad86b2 0x92e1fd86228237) (w 0x12f401b86310269 0x8cc18d46318986 0x12fc01f89810502 0x17b42a9850f097a)) (q (w 0x2e140d547978956 0x206606c82108f53 0x12ac45f87a9048d 0x15bc2b6858a8f53) (w 0x162e3ea864b0c92 0x17b413d80d70c61 0x12f43a184c28c63 0x208e0be86948e87))) (q (q (w 0x42a3a1c5ed0e85 0x232216ac10f05aa 0x5b4261482b810e 0xc6c140427b84f6) (w 0x1672419c16d0637 0x23ac139803506ca 0xd625f84bd0c3a 0x20de3b787970f59)) (q (w 0x20f63ba85030ffd 0x216a423c217037d 0x237c3b7485b93c6 0x68c043815a90d7) (w 0x7ac1e0815b82fa 0x22fc3f38846915f 0x26fc2e480349183 0x205201ac5530bda)))))) (q (q (q (q (q (w 0x243e01a85a78b4e 0x20ba41bc4e7106e 0x20dc497c7830a12 0x140c3b44837917e) (w 0x2526463893f8f22 0x12fc25e88330f11 0x17b42558553006a 0xc27383a11292)) (q (w 0x142438249499182 0x14243b446ed8dda 0x139c3d4496f8f32 0x22fc001894910b6) (w 0xa6614c81aa8f53 0x1f9c3d449498956 0x25ce04386948f53 0x206a3d4c8bf0f51))) (q (q (w 0x139c1a78509006a 0x106409d8b58869f 0x1de426c88010e82 0x20641178721069e) (w 0x1ea437f87d10f26 0x1f6a1a7c8c10006 0x8bc49784e7121e 0x27fa26cc81f106e)) (q (w 0x207c27388af1292 0xe841a7870909b2 0x8bc419434f8006 0x154c3cb84bf097a) (w 0x1dfc3bb85ed0956 0x12f226cc4e7113e 0xb942a981670636 0x1bf2172c5ed0956)))) (q (q (q (w 0xe840f582e502b6 0x28120adc4e70782 0x2d1a0adc15b0792 0x140426c815b110a) (w 0xe8415a850d0a0e 0x56e001834f117e 0x1d0c12d8a4305a9 0x23c439382d58c62)) (q (w 0x194c3288389100e 0x1c3a18dc5dd03fe 0x14243ba88f105aa 0x139c1c481ff0636) (w 0x216c43586530bba 0x267c0d542d58ca2 0x194442d831b8956 0x12ac16a896f09ce))) (q (q (w 0x206a16ac65110b6 0xf321a7c7790a12 0xb54119822f0c66 0x1bb42f6834f0956) (w 0x194400184e710b6 0x194402142d582b6 0x18c616a86f502b6 0x208a319c3af0d85)) (q (w 0x1bb62738a05010e 0x25223bcc0cb1171 0x18c432886ed09ce 0x18c600182d502b6) (w 0x1a243bc83af0ea1 0x189c3c989370e42 0x28344008087101a 0xf041d086ff0fa2))))) (q (q (q (q (w 0xc16a863109ce 0xb560ad86530ca2 0x2d1c50289490efd 0xb5415a850d0a0e) (w 0xc273815b0ca2 0x1dfc01a877682b7 0xc27388050ede 0x1c9c3bc863285ab)) (q (w 0xc243cc868911e2 0x1dfc3828811100e 0xb5432886530fae 0x139c27c84f109d6) (w 0xe241e083a10006 0xa16ac8bf02b6 0x56e0ad82d509ee 0x255201ac51b0069))) (q (q (w 0x22143cc42d58b5a 0x1aca184c2190ed2 0x18c600d80150032 0x14aa184c21b0611) (w 0x9b2184c30908e6 0xc3407d80f7003e 0x96c1d489bd0e86 0xd3c05f84ab1146)) (q (w 0xe243b587690eee 0x7e00184e70bba 0x8643c480430f25 0x13ec2788581003e) (w 0xc6c1a740438006 0x11cc07bc4e70eee 0x13ec27885810086 0x10e10d83090006)))) (q (q (q (w 0x1e7207dc4eb103d 0xd43ed426d8432 0x252440f4309902a 0x1cba18dc4e713fe) (w 0x10c23a821b100a 0x18ce10d87828a57 0x92344c15b0a56 0x7ac31c87db1672)) (q (w 0x139c1e084fb105e 0x56c29580430006 0xc2441740258d12 0x207c1e488148087) (w 0x94021858109e2 0x1a240ad852b0006 0x20bc278831a804b 0x9645f80248087))) (q (q (w 0x12bc2788461003d 0xc42d877f0eea 0xf243c9401f8436 0x8644fe879909e2) (w 0x19440ad801f0006 0x216a00fc0250ca6 0x194400184af08e6 0x3da184c01f004a)) (q (w 0x203207bc77f09e2 0x3da18dc81109e2 0x7c10d830908e6 0x94328800302b6) (w 0xc021892e803f 0x7e00f80250ca2 0x1e643c988bf05c9 0x136410c84e71426))))))))) (q (q (q (q (q (q (q (q (w 0x1434283850109ee 0xad40ad83a10006 0xf243bf4025803e 0x14342838b47140a) (w 0xad401286510006 0x59432c4025803e 0xe8423984d88087 0x1404283850d056a)) (q (w 0x10c3bf40f78006 0x139c07b8651140a 0x8bc001850d0a0e 0xad41d080250be2) (w 0x9cc472401f803e 0x3de31c83ca804b 0x2d120adc60b16f1 0x13bc53642e58af6))) (q (q (w 0x187421b86408613 0x13be2878b1889b3 0xba2295c569139d 0xf8c56c42e981b6) (w 0x196630489b28c73 0x23ba344c5fd10d1 0x17d413d46ed8bb2 0xb9628a82e484f7)) (q (w 0x892127c24f10b1 0xe3c56f42258bca 0x1dbe30389128ed7 0x28d23bbc5e51281) (w 0x17844cd47798c06 0x29605f80a48f2f 0x2cf205fc3ef0961 0x178c48a44b188d2)))) (q (q (q (w 0x64612681908f53 0x2522126c52d0a81 0x17d402145418a26 0x14ae297852a8087) (w 0xa52165c5e70595 0x181458842958c0e 0x19040e281aa9033 0x17c4224820d0b9a)) (q (w 0x39e11d80e70412 0x259a11dc4ed0edd 0x10bc221476f84c2 0xb5c08948338c3a) (w 0x18ec2e4891f098a 0x91c0d588ab0aba 0x16ac10342d78bda 0x16ae48c86f4840f))) (q (q (w 0x20de38b80c50f11 0x21663ba84f91001 0x21ae27884f90efd 0x1e4a07dc0fb1029) (w 0x2002457c79109d6 0x1594325487b90f6 0x1184471828709c6 0x132e26583c289c7)) (q (w 0x230628084eb0fa1 0x23043e784f71019 0xc6e506831a9183 0x238e3cc84f10f25) (w 0x1f5a462c8c51355 0x1f42472c705010e 0x1cc2477c7d709e2 0x1184384490f88c6))))) (q (q (q (q (w 0x1b1c11a88da9227 0x1ba409d81410dce 0x239e4738246922b 0x67c46881c502e9) (w 0x5f43058ba89233 0x12ac0b3892c923f 0x118442184e2925b 0x96412a87b889c7)) (q (w 0x24be09f87308f73 0x258c3c7890f15d6 0x146410c87990f12 0x138c3ce490f8a2e) (w 0x243c4b182190f1e 0xf1a487c9eb02fa 0x265c34f49379086 0x11d432588430aca))) (q (q (w 0x1c2410a86e90ba2 0x27ac487817d0c16 0x243e28b87988d3f 0x172c1cb8b5301d5) (w 0xfa421d860f076e 0x1e1a4a0c2770ca6 0xa1c15f40d381a6 0x259e283858892c7)) (q (w 0x1284143856510d9 0x94a436c6051516 0x9fc13e80190036 0x138e0be84e284fb) (w 0xb0c160825f051d 0x1a46348826e851f 0x2542271c51909c5 0xf0a07fc65f01fe)))) (q (q (q (w 0x197e421864b1332 0x8542e8873d08ea 0x194c22149818c16 0x17bc2dc85cd0792) (w 0x265e27983eb0876 0x260440549998d3e 0x18044cc884702fa 0x26044cb878e9303)) (q (w 0x194c47349818d3e 0x95c1298b32932f 0xdcc00c80150036 0x221c25182b10e96) (w 0x193e32783eb0876 0xed2277c5ed09dd 0x221e2f78433072a 0x23324ccc0cf0d85))) (q (q (w 0x57410548cd810e 0xc8c30e827c9337 0x172c1da432392fe 0x29dc5108170933f) (w 0x3da0b8c22f03f2 0x8643c740f7917e 0x14742e48298934b 0x26c61f68b688533)) (q (w 0x1a8c00c82530769 0x20cc2e580df019e 0xfac22183bf0946 0xac21dfc43b0bde) (w 0x2d1c47742b187d6 0x20ce239879c8887 0x22840b285cd0415 0xd8c24c48a1845e)))))) (q (q (q (q (q (w 0x10ec15883be8933 0x266c2af8b36877f 0x10ec3dd85cd045e 0x193c37f47bb8bde) (w 0x4341cb8aee91df 0x4361f68bcf0772 0x1e3a4d9c1450e15 0x86c42386fb0e26)) (q (w 0x61c25d49bf8eea 0xf320c3c5db0612 0x22342e48233045e 0x61a1e6c55312fe) (w 0x203a0c3c96b0ace 0x24d43c186010bde 0x4ec397497f8782 0x101c224848b0e1e))) (q (q (w 0x1cbe1e0893512fe 0x24d6395813b0e91 0x231c4bfc8470f39 0x1184300880e939b) (w 0x203e45f89cd0bde 0x55418388190f31 0x55642184b50966 0x55440883551031)) (q (w 0x18ec29e855f035a 0x28dc42186110b5a 0x118453d8b4b0c92 0x11843008a110912) (w 0x203c2038445118e 0x2734397885b0bde 0x16620aac901117e 0x22440cc4307845e)))) (q (q (q (w 0x86c2afc7090333 0x6fc00f8621108e 0x1cbe04182e28b33 0xa5c5e78ba10e69) (w 0x203e39b86e907da 0x1aae4aa85af0d55 0x231e13b83ed0769 0x27363cc87130e09)) (q (w 0x285c3c4885505ad 0x1c4c10d89cd003e 0x1fde3fb89ea85af 0x240442381bf05ae) (w 0x55645f859902aa 0x239c46d8449041d 0x17bc4cf863c85af 0x22fc16b81548b33))) (q (q (w 0xb5e1f68b5482ab 0x26fa473c0e1018d 0xfb452a415582aa 0x2d742e58939077a) (w 0x17bc06d8151026a 0x3fa0a8c2350892 0x10aa07ec95101fa 0x1c4c39840ff96ce)) (q (w 0x994515442b8276 0x54438f406380c6 0x25460a8872a9273 0x267e1aa841d0911) (w 0x1bfc2b3899d030d 0x112411a80e70d3e 0x267630085ef0dce 0x27e24dfca7b1051))))) (q (q (q (q (w 0x6424e7c4611086 0x6461e183c70092 0x4321e3c0db076d 0x14dc1e2410d81b6) (w 0x275e4fc828d0b66 0x5524efc2771799 0x1e4a4f0c4810ca2 0x10ac57549ed8e26)) (q (w 0x27340a887110857 0x6fc10d89e1108e 0x384215887293ff 0x211c4e6862113fe) (w 0x27840a881bf0436 0x21ce46986d08857 0x4ec39849ff91ea 0x1c4442a89ff141b))) (q (q (w 0x86c42389cd0f12 0x278400f8151037e 0x2062215c7130856 0x6b44cf8bc91086) (w 0x1c043828171133a 0x10ac4f586fd0e12 0x6fc10d80050bde 0x11842af417193c2)) (q (w 0x2bac215c01f0c42 0x278442387990436 0x17341a4455f837e 0x15740478b5d0112) (w 0x4d4085802d0356 0xc1c38888810892 0x27b4305855f141a 0x86c21582b50d56)))) (q (q (q (w 0x211c0cc89e10f32 0xb6310801f037e 0x1e1c0ccc07d0591 0x1e2442a82971742) (w 0x10ac0b8801f005a 0x1c4c42381bf0436 0x86c21581710fee 0x91a016c847037e)) (q (w 0xb260f48171917e 0x1d121a4c0df1331 0x1d02215c7270276 0x4ec39b84e31392) (w 0x19f43bc86a089c7 0x27e44eb85af071e 0x434385455f94f6 0xfb4101410d8e6e))) (q (q (w 0x1c4e5b186d48cfb 0x1a6a3fbc65116e9 0x18843938a7d0892 0x206632888048d37) (w 0x12044ccc1930e61 0xd4c49d499d805a 0x21b440d828d0abe 0x1a6e34d844901b6)) (q (w 0x1cac355886d0e41 0x273604781aa933f 0x275e0a08a8b0dba 0x278628e85530fed) (w 0xfb4043851f05c5 0x17bc08649ed84ee 0x1c5c1a589ec821b 0x27fe20384490912))))))) (q (q (q (q (q (q (w 0xdc4443836712b5 0x1b2413b83ed13da 0x5840d54a178e2e 0x1acc0bd819d1433) (w 0x7a408580df019e 0x27841a286d50102 0x203a4f0c34b13da 0x27b439b480f8206)) (q (w 0x203c20384890696 0x277c389480f8276 0x4340a08a1701b6 0x2842086c80f13fe) (w 0xae41e147138326 0x30404588430056 0x28453e826502b2 0x2040f482c901fa))) (q (q (w 0x1e6441086e10d42 0x18840c989011022 0xd2c08180050902 0xb42068359069a) (w 0x544393402b8c02 0x24043a240c19202 0x122c59580c10056 0xb2015caeb091a)) (q (w 0x2f242c540c19032 0x1c840be819d02a6 0x2040f489510d56 0x54439187270d92) (w 0x50409d8103000a 0xac09d80c11272 0x1804240802d0e26 0x5f4103819c81fb)))) (q (q (q (w 0x2040f486ab0e82 0x26740acc6cb0e92 0x120401687130856 0x51c09080c101fa) (w 0x2c5c01581250246 0x30401581210856 0xac0a8870a8057 0xc8a015c0fd0182)) (q (w 0x16541a5833d1306 0x147432881eb0fee 0x3f6015802d0aa6 0x20bc436855f1035) (w 0x140c286011656 0xac0168aeb0206 0x2d8c36840fd81fa 0x50444083071692))) (q (q (w 0x120400f89990276 0x17bc34d842a840f 0x4ec0818005030a 0x1804016802b01fa) (w 0x275c09a40c18182 0x24ec143828d046a 0xd5c4cf844901b6 0x18042f7813b0182)) (q (w 0x30601580fd005a 0x562132c8190e89 0x12240a381250246 0xa34199412386ae) (w 0x267c06d893b050e 0xd5c24484070246 0x18042f785df04ca 0x30401580fd005a))))) (q (q (q (q (w 0xac07e802d040e 0x30632880f68057 0x4440678ba10d85 0x1f5c47283ed179e) (w 0x210c0c840fd8206 0x1c5c20687db1392 0xd4433e86010fa6 0xb4060815101fa)) (q (w 0x101c2468b2b0056 0xb424689e10916 0x138c38b40fd8056 0x20640a8842b0fb6) (w 0xac07e867d021a 0x8ec40b402b805a 0x14bc29d40fd8a5e 0x74435c410d8a5a))) (q (q (w 0x3f411d89a90d06 0xaf4011826e81fb 0x261401541238582 0x4962e780248057) (w 0x1bba0a8c9c90e09 0x566015802d08e6 0x1a7c37f890102a1 0x244c384815903fe)) (q (w 0x56610c81518056 0x64624584070181 0x1e740c889c90f31 0x5643c941d182b2) (w 0x5660e8802b0d3e 0x74603a807f0d85 0x564230826d02a1 0x235a0acc02d08e6)))) (q (q (q (w 0x240439342078a3e 0x8d445d87448477 0x4fc0a2802d0476 0x1d2211dc15102b2) (w 0x56409f823b1392 0x1a7c527874102a2 0x5440ac813f0056 0xac073870a8057)) (q (w 0x5440ac8145027e 0x39e28387da8057 0x1c120a8c21911c5 0x26c20acc6ff09e2) (w 0xce41598019024a 0x21c4f6888705be 0x49613b85ef07da 0x562073c0e7105d))) (q (q (w 0x139c18d8443024a 0x6412c84bc8477 0xcf400d827d002a 0x1fdc2ca874b0d46) (w 0x154c2f781eb0ca2 0x9be00a825684cb 0xace40f84f70fb5 0xae63c984f70f11)) (q (w 0xc6c11d88c502a1 0x2404015802d0782 0x139c4b988ac82a3 0x1a7a164ca0502fa) (w 0xb24191c10308e6 0x24040158151005a 0xb448081510792 0xb61f683c68057)))))) (q (q (q (q (q (w 0x2b9431a891b0311 0x5460fc85ef01c2 0x1f340c4c4cd0d55 0x201c015815508da) (w 0xb26480802b1002 0x27e412d83871665 0x12741a58457057a 0xa3421d83eb0946)) (q (w 0x1a8c3b283828667 0x10ec15883eb0946 0xf1e06f8b4e8563 0x1e3a164c4f30591) (w 0xb2437d884702a2 0x6fc10d802b02aa 0x26543d0873082a3 0x224438442c98f3a))) (q (q (w 0x5462798150881b 0x1ffc3e6865d1015 0x2722215c02b100e 0x19f4215446d88ea) (w 0x54401586fb1032 0x3de21d80f68857 0xefa251c42b0ca2 0x128c21583bf8ca6)) (q (w 0x1ba423687048857 0x166229dc70909c7 0x157e3dd822f04e2 0x10ae251842b0a75) (w 0x10ac0a884731349 0x194407b84a38056 0x1e2432e879881ef 0x14ee10c883308e6)))) (q (q (q (w 0x205435584750e7d 0x14ee29d88110f9e 0xfa4329843b0abd 0x157c10c82c88abf) (w 0x10ac0a8853b0946 0x3a437940f781ee 0x44c06783f481d3 0x18432642c99346)) (q (w 0xa341c8866487eb 0x10ec14c82dc8857 0x10ec45f89968533 0x49216ec02b1016) (w 0x62440344a38a3e 0x128c01587cd1202 0x54401583c10df6 0xcca0c4c2dd01ee))) (q (q (w 0x11b439b43338ca6 0xf0425183330fae 0x138c0a880f70532 0x3dc0c4829905ba) (w 0x49437d418982a2 0x8ec27b82990f9a 0x54407b818909ce 0x2282092c3c10056)) (q (w 0x173c10341898ca6 0x59408042078c1e 0xac31082190f1e 0x25040b382068203) (w 0x17bc0c4879c840f 0x49410c81010876 0x1aaa11dc15101ee 0x17bc0c487991342))))) (q (q (q (q (w 0x86408082990876 0x62410387888533 0x17bc10c823b0532 0x494080843b0206) (w 0xac207bc15101ee 0x23bc1df86530946 0xac40081510782 0x6aa080c0f70dfe)) (q (w 0x1bac2e681259336 0x17bc10c8793045e 0xac400843b02a2 0x260207bc10101ee) (w 0x55432880f703fe 0x38415641018056 0x188437d81010f1e 0xac3ba821b0056))) (q (q (w 0x20640c989808203 0x40401580f70df6 0xae07b81010646 0x193c1df410189e6) (w 0xae01580f70d3e 0x40401585b101ed 0xac2a081008057 0x22f42c5402b81ee)) (q (w 0x20841ab810c81ef 0xe4c1ee83d08203 0x14bc2998646821b 0xe6c57b41518bfa) (w 0x6262bd884482ab 0xf6a0a8c1511051 0xf1c1da4207870e 0x142c5c9423b876e)))) (q (q (q (w 0xab6187854c8533 0x2b8419485b30785 0xb762db83d48563 0x1bda191c42f0939) (w 0x86437c43338432 0x156411983ca877f 0x1e2c00f878c878f 0x7c0158333085f)) (q (w 0xac00f86ba8667 0x194c40284f28877 0xcce1e0833288db 0x1262251c29d07a1) (w 0x98453a449988f6 0x142e2fe87fc89c7 0x128e23d83e30945 0x21e45d88acd04ad))) (q (q (w 0xf8c1b1829d0946 0x1392297c47b0c1a 0x14ce30483d10b9e 0x1e2a191c4790645) (w 0x13ca29dc5dd0bbe 0x167c31645418a3e 0x100423e454d8c56 0x192a200c3d307ae)) (q (w 0x1e222afc4650ada 0xed22c5c6d10106 0xf422ccc27d0872 0x1aaa2cfc25504ae) (w 0x2b5c44c45b188c2 0xe3c23589f88c57 0xd6e1ad86da88d7 0x18d617883131721)))))))) (q (q (q (q (q (q (q (w 0x6842d0807b0f71 0x1f7a0d0ca5702fa 0x4922d0c01f0056 0x19360fc81259092) (w 0x10ba180c8490601 0x13ba217c78d0056 0xc3400644ef8aa6 0x14fc2c38122801b)) (q (w 0x16457983d6861b 0x161e1f083930c1a 0x65a327c5dd0cb5 0xe341d44197816e) (w 0x197627b82c08cb7 0xea2332c2270039 0x119c244467d8b46 0x9742a2883e88cf))) (q (q (w 0x1a8e10c87868d37 0x1ae62688add099d 0xeda36dc40b1595 0x10f407546eb887a) (w 0x1c8e10d86f28e27 0x127623c842d0939 0x19f23a5c53d0dd9 0x15945e9467d8bba)) (q (w 0x9644e4864b0ea2 0x108434d476584aa 0x95c12a83da8d37 0x1eee30683d68f43) (w 0xf6a3fbc25704aa 0x184c498480f8c1a 0x1a8434c86b8902f 0x20fe45582469067)))) (q (q (q (w 0x139c27d856111c1 0x17d447048458b02 0x1e82422c4fb108a 0x115c5b987510c12) (w 0x11b4436c6bd136e 0x18240fc85d4910f 0x19244e486110ea2 0x21b42f8825704b2)) (q (w 0x11a439a486d8bfa 0xbe44438b9b10da 0x2baa436c2ff05e6 0x1d92443c469027e) (w 0x211c30683db08ae 0x95c12a886d0f0e 0x21b642489aa8ecb 0x86c10c86a70f0e))) (q (q (w 0x1d963b286c09123 0x17cc28f843b0ac1 0xfb402348a184b2 0xbe417f86311157) (w 0x109c29548bb85e6 0x15342c481570c2a 0x17a43b986b50f62 0x1d440abc2270a7e)) (q (w 0xb7c00e834b0a32 0x2d04043802d05b6 0x17bc35e84fb0432 0x228435888bb076a) (w 0x95412982490b02 0x18c43b28aa304ae 0x1a9c17982f905fe 0x2dbc5a0402d842e))))) (q (q (q (q (w 0xbfc31883b30432 0x85c35382f305f2 0x2141c243b3805a 0x11a1c2c2d905be) (w 0x2a8c21d845301b6 0xbcc17c82ff0eca 0x55c35845e9805a 0xb7c1a584e70a3e)) (q (w 0x74075808705b6 0x17a4599843d0d7a 0x95412982490776 0x1a9c0ff863104ae) (w 0xbe41d9802d042e 0x15820abc2ff05e6 0x22ec0ab45e98a3e 0xeec043871282af))) (q (q (w 0xecc45582df070a 0xb40ab87510a32 0x95c12a82530b02 0xbcc17c82ff0c62) (w 0xb610b86a703fe 0x95400184f105d5 0x2a8c35d82170d4e 0xbcc17f8765005a)) (q (w 0x2b0c1de402d85f2 0x55e2fb8407083e 0x15340a9821f1205 0x1ac4175c53f144e) (w 0x17dc2c08561070b 0xfa45cd825702ae 0x1e1c42280030d76 0x1af412c8253005a)))) (q (q (q (w 0x18c43b28aa30876 0xece17982f905fe 0x55c1d9851f0709 0x18c412b83e91736) (w 0xc35d85f70d7a 0x964129843b108a 0xbcc17c87651546 0xe16016878705fe)) (q (w 0x101c17585e911c1 0x1aec2fb8385076a 0x10ec42286bd0006 0x95c12982590b02) (w 0xbfc31887651546 0xb43c382f305f2 0x94c4e2872285d7 0xc35d86a704ae))) (q (q (w 0x18c41f68722870b 0x1a9c17982f905fe 0xb43c3838505d6 0x2a8c00186bb05d6) (w 0xbfc17982f90eca 0xb617586a70a12 0x72426281c112e9 0x1af430086428393)) (q (w 0xbe43b28aa30876 0x2262175c2ff05e6 0x104c111822903e6 0xef45618385884e) (w 0x24c429f87b1080e 0xbac3a889db0d62 0x9243528613066e 0xc35d825704a6)))))) (q (q (q (q (q (w 0x180421d86bd0a0e 0xbcc17c87651546 0x1e1c360802d05fe 0x1bcc10d86a7008e) (w 0x13740be852885d7 0x17dc351433789ca 0xc35d86f305d6 0xbe43b28aa30a0e)) (q (w 0xbae01682ff05e6 0x256c1f582e9076d 0x101c20584131736 0x10f433287868767) (w 0x104e1f583b5138a 0x109e1ab84590911 0x23842f984131736 0x18541d989310c52))) (q (q (w 0x1aec2ec825704a6 0x10ec35e85070006 0xbcc17c87651546 0xece175802d05fe) (w 0x1d945518b030d81 0xb417f82f305f2 0x14ac19b87508827 0x14fc2c486b50aca)) (q (w 0xef42db85f30d62 0x1e1c4ad877705d2 0x101c20d8157083e 0x9642c083570826) (w 0x95c12a82530492 0xc35d85d9056a 0x2a8c21d86bd0a0e 0xbfc17982f90eca)))) (q (q (q (w 0x55e1d982eb005a 0x1ac400e82270f61 0xed41db85f301b6 0x27143c3843b0d7a) (w 0x95c0ab8b9b07d6 0x141c00186bb05d6 0xbe43b28aa3005a 0xba612982ff05e6)) (q (w 0x101c21e86650c51 0xfac4e2878705d2 0x95c12981571736 0x141c00186bb0bb2) (w 0x1d94551843b0d7a 0xb417f82f305f2 0xfac375402d85d6 0xb430986c082af))) (q (q (w 0x1d94551843b0d7a 0xb617f82f905e6 0x1ec2174c0df0775 0x184c3768bc1070a) (w 0x38458942eb8a7e 0xece21284a8870b 0x104e038807b0d89 0xe9a21dc4171061)) (q (w 0x10aa035c5e700d6 0x16e030805b0c0e 0x1861a9841b091d 0x26a0c4c2a70311) (w 0x1e0a19fc0a1067e 0x86410d879d02ca 0x2d5c00443a78e12 0xe9c06786c107c2))))) (q (q (q (q (w 0x1fb459d87ed0076 0xfec1a0827c8857 0x18241c982e707ae 0xd0c1a383d285cf) (w 0xe9e21583a68687 0x10ae30482a712b1 0x96c43388b7103d 0x1c241f089dd155a)) (q (w 0x7fc2fb821b081a 0x176c1c9815302e6 0xe9c2d38783102a 0x277438441738fda) (w 0x5cc01f897f0436 0x2afa01fc7ed0f06 0x10e40a741738c12 0xb26164810e829f))) (q (q (w 0x17dc32643a787c2 0x1c2410c879d0a53 0xfe3f6803f074e 0x47a1d3c4ab0f69) (w 0x70c0d543ff87fe 0x7dc3194561826a 0x20405041f784da 0x12245be834b0dca)) (q (w 0x1f6c0ba81bb0386 0x1b922f4c4631432 0x2df454a834b0142 0x2804513853f0912) (w 0xc401b8167102a 0x1f6c23181530bd2 0x36c42b8560806f 0xdc203841f0e56)))) (q (q (q (w 0xac418819307da 0xde3a482c91016 0x1fb401b83eb0591 0x7dc384803f0ffa) (w 0x107c09d8a66806f 0x211c3ce85f713ca 0x1d243fe802b1062 0x202c01f87ed006e)) (q (w 0x7dc10b840c807f 0x13cc01f80370f06 0x11e45c04037806e 0x7de0f5819e807f) (w 0xba2164c2a10d1d 0x36c0ab42e984f2 0x118e55a868682af 0x15862aa851d0b39))) (q (q (w 0x522f4c84d0f39 0x238a14ec943053a 0x139c4fe896f1292 0x238c53187888c67) (w 0x188a326c5810a0e 0x19961fd833b062a 0x188a347c42d0c45 0x25521bac37506d6)) (q (w 0x1a643418ab70c32 0x5dc38a46198d2e 0x28b453788328d07 0x1a8e234864a8d2f) (w 0x188a353c4690e61 0x1dea1b4c36906e6 0x1e6c2cd86eb8aca 0x13cc0f583c1085e))))))) (q (q (q (q (w 0x1bbc1f581128b37 0xc02b80650f16 0xae446e86d10cba 0xd2c1bb837d0f12) (w 0x6aa2cdc7930b36 0x1e4a32ec59d038e 0xf04217879b16e6 0x166e2cd87138f32)) (q (w 0x166e2cd86550e25 0x188a389c60d09b5 0x6bc3b944998932 0x6be2ed854312d6) (w 0x1e4a004c2ab0011 0x150e14382a101ea 0x1e4230cc6190d71 0x159443447239262))) (q (q (w 0x1dce42b88da8ecb 0x10162ea84050c3d 0xf545b085550495 0x37c0b785c30982) (w 0x17cc1f083bb0476 0x9c4311416f8726 0xe4c21582c90c72 0x1c34438868e8477)) (q (w 0x8ec45785f304a2 0x188a11dc3dd0726 0xfc125c5f30b32 0xae450986090856) (w 0x8ee1c983dd0476 0x2ac1ea84030ba9 0xee417383ba84e3 0x18242f9839304e2)))) (w 0x2718956 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,6980034645),(2,548888),(4,1040450275608535175),(5,986386185466314899),(6,468425493705203782),(7,17181253789),(10,119860593524869),(12,119860593524871),(13,119860593524883),(14,702641815212294172),(15,16979255381),(18,76473561146694288360972489),(19,132506654916777),(21,16980287575),(22,80273342496881),(23,562997787881611289),(26,9445872508951535886524),(27,11073994836),(31,1108009218089877719),(33,70126147101307335890870441),(35,684627416702812213),(40,13825794191),(44,122060220833945),(45,2109625644049759155253442961940489),(48,563003284903239712),(49,34155991781797499349835781),(53,31435797966661147733557284),(60,7674750854955835465861),(70,436895898468065297),(73,1843241),(81,314468810091798113996593373205),(82,3136185199805092503558),(83,16175079581),(90,564568365877355874537433169944),(95,9445818456958035107993),(96,16980517084),(97,68010047270111171421732997),(99,16376045716),(105,64381941429492603098791988),(115,131954818138217),(116,64381978300462753186365464),(118,11990861078954968186946),(119,954862087519273109),(122,572019281996062790),(123,21103888044655015559248473427701940260),(125,126459139047529),(126,313080715180081920597080500675855549800514),(127,2515281262251981731506388558430236),(128,1080922741421121609),(130,168799329948897488836578025599462247989268),(134,9076811516241478590662),(141,262470492295739760873408970758),(145,802216581217963559589350285382),(146,134152566751401),(165,222108194734179),(166,5704802357),(167,9445818456959042101453),(168,107),(170,609136020865042665327647940745),(171,1013427027301343385),(172,1080990364607520792),(173,130857454854310),(183,328070753968866619174664401469499753308212),(184,17181941936),(185,1040450275608510599),(188,32038674249289998237229062),(191,8560329705974398263431),(195,4685981960860659916841),(196,74357830281905344760963279),(200,1139543203386212384),(201,1008923426667438233),(203,14647097636781151133702),(204,972894630990520453),(205,810695765172363287),(208,1044962118485704857),(211,1643872141999194156),(212,1013427024415490181),(213,172),(215,572019281996062765),(216,563007134804353069),(217,508967238012370989),(223,1376296),(228,604183958513357732669514031252),(232,8855342471824217809008),(233,118210990121096),(235,119688268305299409180672066),(242,1450129),(248,118210990252185),(249,38387896309805347112812591),(251,1085495064887869604),(256,428359293447726618612752400430),(257,118760746066073),(259,1108007568553853011),(260,103366241058964),(263,85771571437601),(264,140754468380820),(274,563017029805056045),(283,8117382639083788148884),(285,72846082635005607027744820),(286,815235655193903188),(288,117108525703304),(292,80273342496835),(293,4645228938148338070026940874915892),(294,279807395833728110513388732462),(295,32039670540121858879045636),(296,1031445275377049801),(297,108311694327940),(298,109411205955716),(299,116008275722372),(300,124804368744580),(305,633898146602654616826133037174),(306,626470506219354893784184324265),(308,6235751681621865832472),(309,959366238378991749),(310,12080627737),(311,8043730788922128744582),(312,571997517233665424539738333316),(317,8560320698774204096645),(318,1031444175731146949),(320,954875284611965060),(321,1026932878649892996),(322,1026937276964839556),(324,4706088545150464936051577227116678),(327,1182081069770091215976833608105109136569597956),(330,1012666085185398941849200246788),(331,1031441426146336915),(332,4169459609948582707241),(333,12027736550504854511622),(334,981902929958609095),(342,13429734148748914237484),(343,1035941177416278150),(344,35667149065317488052002886),(345,126457259999337),(348,1035937877538447412),(349,8264848494286016135264),(354,127007083274372),(355,7969948315127138263193),(357,3837377684775725842509),(360,2576168112700459889904873455960108),(362,572019281996046430),(363,8449568167941815607444),(366,1103503968993730770),(368,70125630574459423940616337),(370,9076883578784056991945),(372,73752444949314405024342149),(373,2576175540341064609140986591330333),(374,1031423831812767891),(375,15053020595190753755202),(377,112709740839044),(379,4538430527368699109414),(380,113809252466820),(382,1139510222534189209),(383,120406322233476),(384,12148088980),(385,1040449724912705683),(386,139098422378520),(387,139100904914972),(388,4280131070491999150116),(390,53836269410296945255788731606604759089),(396,594278926303840326245927731336),(397,131956832239721),(401,9445872500154771898583),(406,1085491217402503325),(408,38387453479846891496267846),(409,139100301754455),(410,968384434159108228),(411,609139043659274608960014450886),(415,932341889620869256),(417,131406136795343),(418,1080973868241920017),(420,8855396506223854534768),(423,1080990365681262694),(429,8264789925497070559305),(431,309520072839564499570345607236),(432,2271892347914856037619194541916176),(436,8892344073304956895284),(442,8302016732799110881332),(450,959370086871089305),(456,463918595274121235),(462,591805464962424588981524570308),(463,1031423832416747653),(467,1044962122512515238),(470,50583239688212),(471,92919269892229),(473,6678284360167321051165),(475,990910679573102740),(479,117657945423925),(482,51682885550102),(483,1153060609002799277),(484,131956899356841),(485,1153060608667254972),(486,633901773675301929082827800744),(487,954875284611965065),(489,122060287959238),(492,562996688168853533),(506,3837377671030823395333),(511,14832328850),(512,9076807009343316279494),(514,76171403532808471092543643),(518,671105619348324376),(520,9297920205609078169724),(521,7895967656007152246870),(529,4706043976286440924873786215661721),(531,4169401060405856100425),(532,604184865318429938479321612420),(533,8523409190731657134287),(535,139102583685172),(541,1134976381840236629),(543,9335065932723052249140),(545,131956832010345),(552,1135030266232471708),(554,436900845800595473),(561,2576128492272046993798201285656620),(563,436899746759172127),(565,572013783632502857),(566,2072801),(569,16980025513),(575,968384432145899668),(588,42539859952037641271465358232233869364),(589,73753367372096930460377261),(590,9445746396066469306581),(591,604184865318429938479321612437),(592,130857387729065),(593,9076811512392852299977),(596,6678284360167790911561),(598,15436906723),(600,572019281592836113),(605,60480052568102),(608,1062977070777794724),(611,1071984270166614182),(613,35667407328750516205969490),(614,1008876141962584151),(617,7379265138568381243474),(618,54432000286740),(619,77380144848956314797605031),(620,9335151509363181977757),(621,1108009218291196117),(625,35062833733975160203681865),(628,16443564201),(631,1139543212379906212),(633,1843368),(645,14362271830),(660,14295670953),(661,279808000370424893023302664236),(663,1044958823038181577),(664,522476387627212836),(665,71939609662750368669941926),(666,702630817612669013),(667,727944410248868925175312482327),(668,77380587552798586611278025),(669,14228553845),(672,128108474409161),(673,532374972757764012418553126964),(675,4612208489316181753876),(678,68726725247036),(679,13429788193594314162220),(680,307042076661112988414421516332),(687,69826572460111),(688,77380144817418472820965545),(689,1135037413527748780),(699,2271904730338006202848682145497134),(700,13503584177088541343783),(702,16108085454),(703,16040902862),(707,8486470664937689784454),(709,6641516992599805034512),(713,436895898468458528),(717,70126184053331279255101492),(719,74357129233564148096352388),(720,139103254085719),(721,68725651431484),(723,125355600887913),(725,7379400274594278998037),(728,4685981958111478079561),(732,15503605929),(738,1728678),(739,135802303979684),(747,118761685328007),(756,810716658577932340),(765,972870438513442949),(775,8449622216635707965641),(780,95043462300521792335104144953062281013411583787335746),(783,16913490138),(785,981897982156111924),(787,1031434827734524040),(789,1393940871913751135491817438233121715793543212),(792,981897982156275784),(793,1139542659200524340),(794,72846488539945769830490288),(795,123160269275341),(796,1040455223679312073),(799,1031423832416821401),(801,572025880072560743),(805,8523726942),(806,67103316047929298563964980),(807,436895898602283028),(812,1071983720276877513),(813,522468140014272531),(814,9445818460806795731120),(815,609136323133165828766977212503),(816,563017029335293981),(817,14352044320389790793794),(818,1004424226965717044),(819,1842008532686258180),(820,4280131071041755308100),(821,1107994921686679684),(823,73753367372096930460311721),(824,17614319690372888063741565640496234533),(825,9003096601389706879145),(826,9003096605238333579460),(827,3350811),(828,262460819671553603842240454660),(829,69826908020830),(830,563000536660934676),(832,3350823),(833,752170964343382117),(834,563013732344225877),(835,1819512527466643500),(836,69827377872990),(837,3350833),(838,9003051565391419875492),(840,14315123807345938309124),(841,3252549),(842,127554691580040),(843,88308406002982763132865663129140931158206651082227744),(844,3252551),(845,4612208498112274735177),(846,14942340130748496445506),(847,1139537711398584407),(848,14610298737421724516418),(849,69826371133471),(850,80273342496875),(851,810717758425391156),(852,42540184495352216104079571086688682153),(853,4685981958111276752969),(854,3837359656632179826705),(855,9076843046387410583687),(856,1026900988382969956),(857,900800198816596040),(858,563013732343963701),(860,6612357717889013334045957464637512),(861,954843394345042004),(862,1134987379439861884),(864,80273342496894),(865,1080944183911415920),(866,963850593599782998),(870,436900846605951005),(871,4685981954811332132895),(873,657604719426961424),(877,563013732344275035),(879,8412706189046654935193),(885,16040059005),(886,69827377856604),(888,118209446748295),(889,684627416702812184),(897,8117540287059636330629),(902,8892362086054467592393),(905,123709958054101),(906,572019281996062758),(913,68915413108917429611495476),(914,139100368904345),(918,15053034108739421585474),(919,70125667467947571225501841),(922,80273342496798),(929,626467786025566774630070681732),(933,130300651741276),(934,572025879535558743),(935,1040449725517078681),(936,1035908187637710950),(937,68726255427661),(938,118761685827750),(939,572025878662783005),(940,563007134804648013),(941,468429892288651341),(942,563017030409265229),(943,572010485164269597),(944,609139043437913678975249997990),(945,77380587534779238151790760),(946,1076430138319487070),(947,68725181653069),(949,531474789647507481),(950,1008886589873487968),(951,454910297112125460),(952,454914145604149268),(953,17181155473),(955,563017031214342189),(956,572024229798355023),(957,8523849838),(958,1085493417432424617),(963,810728206269186100),(971,4612194982366663966756),(976,9076798001589674623108),(978,8486475169637500076200),(980,563003285440069692),(982,125357748199465),(983,972895730300952708),(984,563017031214735420),(987,1139534415213011140),(988,8560329674633686073476),(989,118761685926086),(991,574473093641759578005508784260),(993,1031423831812808851),(995,127008023158985),(1002,69826907979835),(1011,17181409449),(1019,972895726811005060),(1026,17181941929),(1031,122060220809414),(1035,572025879736918108),(1036,16980517033),(1041,127558852354184),(1043,1085478022457393287),(1045,8560194573243746951321),(1050,572024230805119023),(1051,7379508363184359145493),(1052,846776247090651269),(1053,69827377938526),(1054,1026943871617933408),(1055,17181409445),(1056,851250156950691869),(1057,8523595859),(1059,1376309),(1060,1548469),(1061,118759403790489),(1062,69827377725500),(1063,8744279165676485886020),(1064,135802303979668),(1065,4353927054535982620742),(1066,8006697660041149349940),(1067,1548445),(1068,1035951070872674400),(1069,131956697530473),(1070,977365238222061640),(1071,977365238222078024),(1072,17181311133),(1073,73753182891143743537709225),(1074,995412079304810661),(1075,1040450275608510665),(1076,572025880072536158),(1077,131952670482535),(1078,15369412777),(1079,572025878662602781),(1080,73752777004220180550230217),(1081,7969898762333942349840),(1082,69827377938542),(1083,16175079605),(1084,999917878962102407),(1085,1035953273654026336),(1086,123314344747336099095494722),(1087,572010484694507549),(1088,689132662241525788),(1089,1450153),(1090,140753663131817),(1091,4685981954811332124697),(1092,9335178535356911689821),(1093,7379386762146062336052),(1094,9445872508951536042172),(1095,954832946366963796),(1096,1031404588010340377),(1097,16845365342),(1098,8855126288044705611828),(1099,137997233078366),(1100,262470492037476332793191841836),(1101,138546250604636),(1102,1098995419684708499),(1103,126457260343401),(1105,47834460618772),(1106,134153036538004),(1107,574473094970082794893887996036),(1108,74356907868128911886516256),(1110,1080989265095893016),(1111,1035953270701236276),(1112,1071984270166769833),(1113,17181843644),(1114,1085495064887853192),(1115,4280113056093489889316),(1116,8265105231901711605908),(1119,2072765),(1120,126459139653737),(1121,103366240837765),(1123,73752924596187168736092313),(1124,1044934630963486856),(1125,14429864102),(1126,1085478022457639065),(1127,140754468339869),(1128,1044931881915957381),(1129,118760745934993),(1130,4280113054993776877613),(1132,123709353566356),(1133,17181409425),(1135,131954817966121),(1137,1080990366486569012),(1139,134154714259609),(1140,139100368904339),(1141,1974449),(1142,572010484829167686),(1144,436895898602479645),(1145,508960090381426720),(1146,508960090515308561),(1147,454914145604223049),(1148,810733705034899477),(1149,114905475416096),(1150,1035941177416278183),(1151,8412616116498780954676),(1152,2072817),(1153,134153036538020),(1154,936841640957542536),(1155,1026930671908069381),(1156,1099004215777730733),(1157,4169432588350818664516),(1158,563015381611675733),(1159,8597223168829962453044),(1160,118761685459079),(1162,9445872460014408704024),(1163,4169419070955336572998),(1164,71637415128336662732808358),(1166,900799097895395409),(1167,70126220951341722898866310),(1168,1044931881915711623),(1169,4280081520999218651204),(1170,623968932482111630255734800404),(1171,436900846605959197),(1172,436900847075696665),(1173,122602056810528),(1174,8560329707623531487365),(1175,810701262730567705),(1176,563017031214735452),(1177,17181843613),(1178,85770363478049),(1179,572022030171037718),(1182,9335178535360133562461),(1183,1026919682362122292),(1186,140750106304660),(1187,1013429776953188487),(1189,103366240018453),(1190,4685936913317500280857),(1191,4353927054535982473286),(1193,135802303979653),(1194,572024230469492830),(1195,623994321104915166432152141844),(1198,9076811514592278274246),(1199,118761685827731),(1200,3837377677628094578708),(1201,896273505350877192),(1202,8855247886883912065045),(1203,508967238280806473),(1204,4353927054535982620710),(1206,572025877857533981),(1207,1080962877890568244),(1208,56631627399206),(1209,1044945625811304601),(1211,314470321470415540720478142508),(1212,126457998540934),(1213,954862087519248519),(1214,6678405983748827086872),(1219,42041906573286160531337529889649754257),(1220,77380144848953015792959657),(1221,972888032578576517),(1222,9445818456959042117839),(1223,9445746396066469306525),(1224,134152566751380),(1225,73752444949314401467441285),(1226,8855473082259450224692),(1229,9002857884217955950761),(1233,14496768133),(1235,4169432575156343152648),(1236,463926292795432998),(1237,125906699329705),(1238,12148048020),(1239,572025880072347679),(1241,702614870398582809),(1242,126457259827241),(1243,8523849822),(1244,69827377684511),(1245,9076843046387410083975),(1246,51682885672982),(1247,7919722590),(1248,4021858626415561875526),(1249,8855473099851636269140),(1250,7969952822025031950489),(1251,7932901689195534319751),(1252,69826572509278),(1253,8264843975289668804668),(1254,10537279629),(1255,572013784035156041),(1256,14966317181),(1257,69521056619354309393874973),(1258,562996688168656916),(1260,124807187701924),(1265,131956697014313),(1267,572025879938302012),(1268,98966247473193),(1269,12080971928),(1270,8449568166842304110745),(1271,9298185943824139460677),(1272,1135006070667460660),(1273,98964435820596),(1274,138550545408052),(1275,125355601207437),(1276,463922444504809545),(1277,563003285574426644),(1278,1080989266974941236),(1280,125357748371561),(1281,125357748199454),(1282,131956697792617),(1283,1026937276695650388),(1284,1135039062794535017),(1285,1080989269122424916),(1286,810701262730567709),(1287,117110136447109),(1288,15302295669),(1289,1026930678283706420),(1290,1135032463845720169),(1293,436899746758762513),(1294,563003284634443793),(1296,1098981675319574661),(1298,68916889132202542184505492),(1299,4612172464368527310884),(1300,3726656680789190877209),(1301,4169432588350818648072),(1302,508960089911697440),(1303,56826191711672146827321412),(1304,1108003719926767687),(1305,77380144857960215047700649),(1307,69826908004443),(1308,123314603042287727034376258),(1309,64079746868077093224218708),(1310,436899197338517535),(1311,968373436022988947),(1314,522470889196527684),(1315,572010485097603104),(1316,14362091615),(1317,344406301240456781604946178421155097722960),(1318,4685981954811332124701),(1321,1135039062526623920),(1323,15503532179),(1324,563013731270221853),(1325,572024230804594735),(1328,307042983687519092713074475052),(1329,1040453574143418569),(1330,6678284360168126455881),(1331,117654254485536),(1333,4353900032388327940143),(1336,103915996545052),(1337,16980025492),(1339,16980025508),(1340,4280113054993441464356),(1342,141295700902000),(1343,815241702440665116),(1345,8560104498502420471974),(1348,3837359656632179695633),(1350,563003286044188752),(1351,69827377766431),(1352,76170185763930494244798588),(1353,118761685827679),(1355,69826908110907),(1356,508963937866604583),(1358,572010485164728400),(1359,2271899778577775274351287710793772),(1360,563003286044188704),(1362,972895731106521223),(1363,14295670941),(1364,20605326119329653072614739004164243522),(1365,131400163369078),(1367,999917878961578119),(1368,138546787393631),(1371,119688342092277903713206338),(1372,121502545199136),(1373,8855446076609772716231),(1374,15503605895),(1375,9076838534540707905671),(1376,37783101295547712356819004),(1377,959366236432547868),(1379,1080983771162443888),(1380,70125667467949770584162437),(1383,76473782561661418051313829),(1384,1035897740867788830),(1385,1139543212715376797),(1386,562996688168656921),(1387,4612154448320548937801),(1389,14646949005897947717636),(1392,4353900032388126875727),(1393,88859848099756237056704551),(1395,436893149621911583),(1396,4169450606599229276177),(1397,508960090515644448),(1398,118760745934888),(1399,7785431306752970793092),(1400,3837377677628094857224),(1402,1035941177416278153),(1403,609136020865042665328319463561),(1404,572019281996029983),(1405,15101141145),(1406,118759403757715),(1407,4685909890617472966685),(1408,2576128491667288936085707345477676),(1410,73752887527039391577047172),(1412,103912372674652),(1413,7674638263315883761800),(1414,76473782561666368001245357),(1415,436900847075713041),(1418,92365487071272),(1421,86321931624581),(1424,9003002018649834406021),(1425,436899746758762521),(1427,436900847075713049),(1428,77380587570790436877090848),(1430,35062686146509021792247844),(1432,10597091255186772397815503801025967503148503646252),(1436,77380144848956865694474416),(1437,118211795427476),(1439,67103500528900082706825364),(1440,981897982155882520),(1446,8781695141208057897161),(1453,792726454291046533),(1456,1108004270019068111),(1458,9002984002601856114836),(1461,1139528917520589001),(1462,959377231817375880),(1465,69827377897575),(1467,8449599694788474871961),(1470,436900845800644625),(1472,1108007568822436055),(1475,9298059812248247607377),(1476,118761551274137),(1481,4169459613798484222000),(1482,959377233696596121),(1483,69826371133527),(1484,16510140563),(1488,118760745934983),(1489,69827377766487),(1490,604171565363247490315808981016),(1491,122060287959250),(1496,122060287959187),(1497,1884279),(1498,436900847075663889),(1499,8449599694789079015572),(1500,9445746396616157954201),(1502,8560081978854747472005),(1503,1044962118485549192),(1504,38387896309805347112812623),(1518,972895731307241597),(1522,963883583378350217)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2740289 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19d20c4c6090311 0x624311827d0aaa 0x5fc496878704e2 0x141c25587690f32) (w 0x139c3c482b90a1a 0x199416c417f8be6 0xf4a164ca630542 0x1c42173c2d90cca)) (q (w 0x1b4431184351436 0x101c1a5837b06de 0x1e1a1b7c2510e1a 0xb8c03f84039762) (w 0x94417382a306de 0x2ed436842e784ee 0xb8c4f680850dde 0x1da417384570cca))) (q (q (w 0xb243c988e309f2 0x5fc13b8251080e 0xe4c433417f89ce 0x5fe0bf8a13115e) (w 0x17cc164c66f0355 0x1da427384ab0f32 0xae43c485070a1a 0x5fe0bf83df1426)) (q (w 0x193421584790495 0x8ec3cc88e313fa 0xe4c0bf878f07ba 0x8ee009827082ff) (w 0x1a34173c21b0ed1 0xeec06f803b0dde 0x8ec004878704fe 0x1e1a004c5f30726)))) (q (q (q (w 0x27a211dc609157e 0xec3b4823b019e 0xc8425e84c50a26 0x188c13e8b65076a) (w 0x12ac2f983930012 0xee09f848c8013 0x18241c98b610011 0x8ee1a3857c8013)) (q (w 0x4fc3cc86cf0f39 0x1bbc1ee878f0e62 0x241ef878907c2 0x17cc28782c88013) (w 0xeea164c4ab0012 0xf84067827104fa 0xb9a138c5f30726 0x2afc17f42e78592))) (q (q (w 0xe4c13f827d04e2 0x155c0b742718c12 0x5be28785f30cea 0x1bbc0b783e104e1) (w 0x143c0c482c905ce 0xddc47140098012 0x141c3cc416f8572 0xde41be81898f12)) (q (w 0x1e34001878a84e3 0x9fe1f283eb04fb 0xf42164c4690911 0xf4a173c39307c2) (w 0xc860a486ef07ce 0xce4332849107a5 0xd2c164436f885e 0x1e741b7878f080e))))) (q (q (q (q (w 0x283424742c98e62 0x1c44203834b06df 0x1e3c18a8623086e 0x23ea164c2c9087e) (w 0x1bba1bcc78f080e 0x1e3c1bc842b925e 0x10d61f38ba686f3 0x1da41d78a570f71)) (q (w 0x1e2415c82ab0a1a 0x1e34306843507b6 0x101c1a5879d153a 0xde43c784e70cca) (w 0x114418a844d07fa 0x1df411f42b98592 0x1da40f58247058e 0x1940cd8106858f))) (q (q (w 0xb1c37788f90286 0x1e641b484310e22 0x1e24509850d0a0e 0x124424a82c9062a) (w 0x1e3415c82710da2 0xbc37741438f16 0x10c4101802f8e22 0xd8c1bb862312de)) (q (w 0x1e6c18a878d0286 0xae4248878b0592 0xd8c31c86228287 0x1e645c083688337) (w 0x18240cd87890a0e 0xae4248816f0286 0x6220a1c3150cca 0x10b4311836906c6)))) (q (q (q (w 0x1e720b7c143062a 0x101c1a58203953a 0x1e340b782718f1e 0x1e3a0a1c14302fe) (w 0x188c1b1816f8406 0x1e3418a84070696 0x5ba101c66514c6 0x298c3c68203085a)) (q (w 0x5be33284070696 0xf9c377892f091d 0x1e3c22683fd07a2 0x1e34304819b0542) (w 0xd2c0b7878b0006 0xb2418a8665080e 0x5f44f5416f8286 0xa3c3c8419b8a66))) (q (q (w 0x1dac25080b90166 0x10f42798711020e 0xc30080f90f16 0x19409e819b0f1a) (w 0xcf419c836b0da2 0xd2c3ca8785064a 0x1e2437781430cca 0xde4248873102de)) (q (w 0x91c10f85e88167 0xe0c10d876903d2 0x1bbc1bc84950166 0xb243cd8315080e) (w 0x2e9c3c640b382de 0x10b41fe878b0006 0x50c18a86650c46 0x76431540b98922)))))) (q (q (q (q (q (w 0x16b430a861703aa 0x41e29f89310b1e 0x1e1408384a10f21 0xcf4192834b0f2a) (w 0x2e4279836b0da2 0x1e6c3cc8143080e 0x2e60b787890592 0x1824173410784e2)) (q (w 0xbec22681070f1a 0x199405c837f1576 0x2cc0b782c9062a 0x23fc16386ee8167) (w 0xb0415e806500ce 0x1e3430483d1050e 0x10c41fe878b0006 0xda43c486d1085a))) (q (q (w 0x1254248837706fa 0xb2418a86650696 0x1222033c0b30286 0xd2c203878f0d4e) (w 0xeb2033c79d00ce 0x1e72059c0b104ba 0x41e39880b988d2 0x4f6203834b0912)) (q (w 0x12441b483fd174d 0x4f609e878f0cca 0x1e640b7cb730f39 0x1e6c0338793027a) (w 0x10b41b4413d8592 0x16340ea8b008337 0x296436889550a8a 0x1c441ba8799132a)))) (q (q (q (w 0x1e3c21e842d0336 0x213437681b9153a 0xc3c5879d0c26 0x19c3c9813d0f1a) (w 0xb243cd85d90286 0x101c1a587950f0a 0x153c2ba81a680cf 0x15bc126413d94c2)) (q (w 0x12dc0db813d0abe 0x22fc01a413d8966 0x206449f40358ca2 0x50e31980350c66) (w 0x19c30e88bf0c81 0x69e4ca879c8337 0x123c20a84091552 0x1964368878f0642))) (q (q (w 0xcec19e836706c6 0x1e14311829d064a 0xd43cc84af0286 0x19c128878b0696) (w 0xc1a0eac621085e 0x1e3c3688641011a 0x941b683710b92 0xd2c2f6819b03aa)) (q (w 0x10bc03382510f16 0x159432c8994811b 0x17f42348a4b0337 0x50c183879d0e62) (w 0xd43cc842f0bda 0x76420c836e83b3 0x76621782510f16 0x1e3c1f186530645))))) (q (q (q (q (w 0x23418b81d503b2 0x236217834b00ce 0x194c19185390931 0x1cc20eac42f07c6) (w 0x76601a87990962 0x66c101c6a30e61 0x7543c780350f3a 0x1d7c39841d5885e)) (q (w 0x101c21b87110f3a 0x18643c9424d83aa 0x113c01284a50956 0xf043ca87850742) (w 0x12042f68143056a 0xd54217819b0bfa 0x9601a879906a2 0x2dac13b829d05b1))) (q (q (w 0xf9c397427187be 0x2c8c0a386ef0da2 0x113c0128273091e 0x1e2c24084070242) (w 0x2c9a012c42f04e2 0x1bbc398827188d2 0xa740ec86d105c2 0x101c01287110896)) (q (w 0x234126879d085e 0x11b43c7402583aa 0x962a08025011b 0x66c01282030f1d) (w 0x9621780350f3a 0x1cc401ac4690075 0x1c4447c864e8077 0x75603e8aee8337)))) (q (q (q (w 0x10ac217839b0226 0x7641f3842a83b3 0x2c432741d9885e 0xe6c0ea81d28407) (w 0xe1c0cd41d3885e 0x66e21783930f16 0x9360ec81070915 0x261c078824500f1)) (q (w 0x23d424686d10696 0x934203863d020e 0x7640e9819b046a 0x16f42e58581004a) (w 0x23421783930736 0x236523869680f3 0x1e4421785430f75 0x1e63ce8079004a))) (q (q (w 0x4fc51e81a70d2d 0x1e4c2ff84a70e62 0xad41e087950f0a 0x160401287910286) (w 0xf7c3c5846d0f1e 0x10bc03c83e70dde 0x3c61788636804b 0x27ac28c8085177d)) (q (w 0x1e3c3ce84b10da2 0x10bc03c83e708da 0x1e62012c731004a 0x13ca012c0251202) (w 0x97449140798a42 0x10645698710810b 0x11941a68489080e 0x1e242c0878514c2))))))) (q (q (q (q (q (q (w 0x50e29e8621004a 0xaf422b8287101d 0x10543ad83870912 0x12cc0db81430596) (w 0x1404522842f165a 0x19220a1c0250f12 0x1c14d82bd0906 0x1a8433686990192)) (q (w 0xcbc15e40078cc6 0x326232834d0c8a 0x4010829b057d 0x32435080070d32) (w 0x21447b876f0832 0x50c2d685b3094e 0x1e543c288ff148a 0x14042fe842f0782))) (q (q (w 0x943c48a110f22 0xb0c022829a8003 0xd342444007857a 0x1efc0d1408588ca) (w 0x50e4db879c8193 0x41c0c8419b820e 0x2baa0c8c19b0f36 0x943c487990d4e)) (q (w 0x1e6428e82648337 0x12341a5809e834f 0x11543688731027e 0x13c02981eb0d4e) (w 0x1e641ab803a809f 0xee08189eb009e 0xd5c3cc813f0321 0x18345cc404f806a)))) (q (q (q (w 0x64648089f080a7 0x182c25589bb0d29 0xe4c1ef8aa4836f 0x264a0ecc78903a7) (w 0x37c381424d81be 0x9ce067810e84cb 0x188c21c82650f0e 0xf8402c847b08f2)) (q (w 0x99403884f284cb 0x1e1c0fe87a484cb 0x764043807d0e9e 0xa3e1f083930f12) (w 0x257c15383fb08f9 0x12041f0858700b2 0xf5a02cc28f056a 0xedc2db825b12c6))) (q (q (w 0x1e1c06780590772 0x5fc02b83e10726 0x115c5be4059851e 0xf840368aaf0da2) (w 0x504454429b851e 0x93436885b706b2 0xa3c14d805900ee 0x1e3a02cc3e10726)) (q (w 0x166398805904ca 0x44a126c1ef0141 0x34a02cc3e100b2 0x2c9c39840d381ca) (w 0x101c22b80590dde 0x11ec21c862284cb 0x9961fd82650f1e 0xee42f789d10f35))))) (q (q (q (q (w 0x69a132c39304ca 0x11243888b2306ae 0x101c02c86ef0f36 0xaba0d3c2770f12) (w 0x165c1a183d30076 0x1e243c781ed0a3a 0xec5b987988077 0x1b440d386ed0a7a)) (q (w 0x1e2410d8a890ed2 0x5fc00482770f26 0x101c12d80590dde 0x932004c78f00ce) (w 0xa0c36880330072 0xce12d82b51512 0x1e240ec82790805 0xcc3cc403b84ca))) (q (q (w 0xce3c886131262 0x1c440a286a70915 0xec019879b0892 0x5fc20380670012) (w 0x99402c86ef0f1e 0x261328393167e 0xe4c00482dd0775 0x994389400984ca)) (q (w 0xb745b240098012 0x261c982650012 0x5142458457174d 0x10e4223878f0e22) (w 0x1643778393080e 0xee4e883d48067 0x164377804f0e61 0x19e0c88798809f)))) (q (q (q (w 0x1e6c012804f0f11 0x257a027c78f17ba 0x1b420c8c2bf050e 0x1a43b48065120a) (w 0xc7c075819100ae 0x48412d803d0626 0x16dc01d40658dde 0x1edc1da803b8f36)) (q (w 0x240bf805900ca 0xce1c9804f0066 0x13c012803b10e1 0xcc3c4403b8726) (w 0x19540a740338076 0x148c57b80c88077 0x27ac01d860d02f6 0x34c072817303a6))) (q (q (w 0x13c12580330e22 0xbc400480590726 0x25dc429400985ea 0x240409f819a8067) (w 0x1a9c0a187310f36 0x188a01dc0590dde 0x1e3c389847908f6 0x19a004c0090076)) (q (w 0xf7c3c4803506ae 0x241ee878f08d2 0x2639880590dde 0x1e7201ac5d913cd) (w 0xd34573403b8012 0xe418f8280809f 0x14fc334876e8073 0xc9c158406584c2)))))) (q (q (q (q (q (w 0x3260de81aa80cf 0x2d841eb82cf15e9 0x396300850a81a7 0x1b6a075c4c901f9) (w 0x16cc29b40fd8bc2 0x1aba0b9c3c50786 0x240a0bfc60b054a 0x12ac0b584bf038e)) (q (w 0x5ac21485110bea 0xe7a0c8c5f50956 0x17d40b6827b093e 0x66c0c881aa8337) (w 0x126a0c8c4ab03f2 0xb4361419b8bea 0x182c15586ae834f 0x6ac4248908837b))) (q (q (w 0x38c0d341d38bea 0x7c37c41d981a2 0xbc3c5424b8dee 0x14644b9402f8f36) (w 0x35606a80e884cb 0x662074c5f711cd 0x5f4132419987da 0x19d443284ee84cb)) (q (w 0x15e442942798aa6 0x270213dc5ff12e2 0x3600686ed0616 0x2272140c86b069d) (w 0x38406a42838bee 0xa3e115899a81ab 0x231a05fc655017d 0x179435a429b8be6)))) (q (q (q (w 0xac62f18684854b 0x138a15cc50115e1 0x32432e42bf8bce 0xb1e32883cc8193) (w 0x18d2031c50500c5 0x181c03342c9863a 0x1ae130806a80cf 0x1e82167c60b066d)) (q (w 0x13ec17542dd88ae 0x16e034805a85c3 0xc32034c605126d 0x14c407b42e78b0a) (w 0x1f6427b881c81ef 0x1d04275873e85d7 0x2074275881285eb 0x10943a589888617))) (q (q (w 0x7ac28086e70dea 0x22b437e832d0caa 0xc3600f87070006 0x694424804d1749) (w 0x17d40b28883033e 0x13cc00184e7061a 0x230c0558890861b 0x21242fa82090416)) (q (w 0x220c0cf81a5009a 0xc279816509ce 0x6ac0ae81f68157 0x139c504830b02fa) (w 0x6ac4418a8283ef 0x26e417a430b82fa 0x139c00f81f70616 0xc34055800309e6))))) (q (q (q (q (w 0xc2c0e980fa8157 0xc05582f589ce 0x9b438440ab89e6 0xf64373426d8156) (w 0x1c1c0ac80a7061b 0xe2400f859b0432 0x9b400184e70156 0x864186870682b3)) (q (w 0xe84007802f04db 0x13cc0558389003e 0xbc32a83c8805f 0x1672017c4f302b2) (w 0xddc32a81eb1232 0x13cc2738a1313fa 0x9b405388ac861b 0xbc0be830d0432))) (q (q (w 0x13cc1c4801f02b2 0x682017c0ab0006 0x7ac12381ab0382 0x2bec4608a050caa) (w 0x1df2055c4f309ce 0x6ac0acc1610846 0x7ac12380c906e6 0x2ac27984e70caa)) (q (w 0x5f40db891e8193 0x139c06484430956 0xbc57d80ab09e6 0xbe00183a10782) (w 0x2ae3c085091059 0x32641684f11039 0x66e255819b0355 0x21a2005c1fd0015)))) (q (q (q (w 0x140c3c041a18996 0x13dc39041b79026 0x141c41641c18e2e 0x141c3a2426d8fb2) (w 0x540d3430d8e6e 0xc8e1a98592863b 0x25dc2ca85170fa1 0x13cc0f586470aca)) (q (w 0x1f5c37686550a7a 0x2134111822905c2 0xe2c3cf87d30c26 0x16ac1d6826713aa) (w 0x99e09085fd0952 0x1f8a193c0dd0411 0xcbe3f9801f0056 0xca619583290d11))) (q (q (w 0xcae2e886730355 0xcde04180e116d9 0xb0a19dc4611541 0x10b4307433d93de) (w 0x1fc5de4343872a 0x118441280a2869f 0x7da051c02f1012 0x1ca43cd822d1356)) (q (w 0x106410d8219037e 0xbc40484610916 0xb620fbc8310006 0xa1c15b87d906f6) (w 0x139c451825b11da 0xe8408183f30006 0x7dc0a486e30782 0x20c4051802f1012)))))))) (q (q (q (q (q (q (q (w 0x195c00780aa8147 0x7dc0a287290146 0x28e001802f1012 0x282406483c90155) (w 0x1b343a340ab8006 0x1ca2064c00f0e52 0x6443cd88f11266 0x1e040db84f9103a)) (q (w 0xe241d080ab0192 0x20c4230800309ce 0x2e5a055c02f1012 0x23b414384dd0aca) (w 0x202441884e70c16 0x13e440e84ab005e 0x32600181b70f02 0xe841e082031171))) (q (q (w 0x28c38380c90712 0x52601788090e52 0x32c20889210d79 0x7ac0a483af1172) (w 0xf0405586570192 0xc273802f0742 0x1af2051c0a30e0e 0x692055c0dd019a)) (q (w 0x36449240c982ce 0x1b435e41498162 0x86c383406d80ee 0x211c3cd40778f02) (w 0x19aa0c8c1b703a6 0x6de0fc80dd019a 0x9b450a819b05d5 0xa8c3d7419b89ce)))) (q (q (q (w 0x1fec1f380cd0d7a 0x37407487eb0146 0x28c23f87fa83ef 0x7de0fb80e90fd6) (w 0x45608a8afd0821 0x10445c387c30679 0x1f640cd80570102 0x42c07487eb03ee)) (q (w 0x1fec08a83e51012 0x45607487eb0146 0x46e1c5838d0235 0x20c40a483ad010a) (w 0xf9440484190bba 0x104435e80410226 0x36406e80cd0e52 0x7dc3ec81150162))) (q (q (w 0x1fac05187fb104a 0x46c1d4411581d2 0x2ac4244411b875a 0x2c4085806d170e) (w 0x177441280850236 0x1f6402080171062 0x2442036c0e90fd6 0x1b4404814987ca)) (q (w 0x3a43f580a30ff6 0x66e1f38ba080db 0xf9439484191011 0x1fec085811301b2) (w 0x7de07487eb0146 0x134101c1f91195 0x1fec0cd806d03ee 0x1b607487eb0146))))) (q (q (q (q (w 0x192c2d6861b0279 0xd4c1ed84570c92 0x291415c82c3050e 0x20243ec881313de) (w 0xf9c02b85bd0bea 0x43c08580c707ca 0x17f403680ab0c1a 0x1fec3e088251062)) (q (w 0x3a43f585dd0146 0x93a036c1150322 0x9841d6876f0622 0x103c21083608157) (w 0x152c46a803481d3 0x4f60a1879a822b 0xb3a0c8c3c1085e 0xb042528793050e))) (q (q (w 0x62c0c684b50612 0xd5c2c4858f0aca 0x13fc2c084af0f12 0x614279878f0bb6) (w 0x76c439418b8a7e 0x27ac0c582b510aa 0x162c08941db830a 0x13fc42a81db15d2)) (q (w 0x614279878f13d6 0x76e0c582b50a7e 0x21e421a82a112f1 0x122424784570642) (w 0xf9c46986d106ba 0x76c1d0841704fa 0x1e3c4f584ff0316 0x2aa0c5c18509e6)))) (q (q (q (w 0x163c14c80b10ada 0x15c02e818d0216 0x9843ce80631456 0xec3c4878b06ae) (w 0x62c3cd842f004a 0x1e54279878f13d6 0x1c8a01dc4ff030a 0x1fc564405d8c26)) (q (w 0xee01d879880c7 0x62e081869f13e9 0x14643cd8aab1161 0x1e342fe80250542) (w 0x75c0da8ada831b 0x1ec43cb80bd1782 0x184c032853f102e 0x9842fe87850f2a))) (q (q (w 0x2f4236879a817b 0x1e4205ec8870f1e 0x61429d80bd0792 0x6340c487890f32) (w 0x62c3c680090f16 0x9a05ec7310f3a 0x14c46887870556 0x2f428b817d03d6)) (q (w 0x40c4f5818b0f1a 0x2f6049878e804f 0xee3c880010075 0x17f430986a70c91) (w 0x2f43c5803b0f36 0x4f201dc79d004e 0xa84200413d804a 0x1bbc05e848107ce)))))) (q (q (q (q (q (w 0xec25582e5004e 0x50419d418b8c16 0x1e343ce86d10e62 0x20c04c809e831b) (w 0x62c0c6837b03de 0x1e2c05e860b05ca 0x12ac0bf80270dde 0x943cd803b0a22)) (q (w 0xf9c1508a928107 0x20c4b7827d027a 0x20e0c280270dde 0xc1c09ec5ed1619) (w 0x101c20b84190f36 0x5fe2fe88970912 0x24042cb87650f35 0x1e64287855703ce))) (q (q (w 0x41c0bf834b06ae 0xec04187890356 0x1e7405e85fd0f16 0x2f45d1878c8077) (w 0x164217879b0f3a 0xee01d80270dde 0x12840ad805d121d 0x1e2c20b86470aca)) (q (w 0x184c5d1878d00b2 0x5f401386ef0bfa 0x1763ce803b0ed2 0x1e2c3ce832b0001) (w 0x10bc2dc84e900b2 0xec3b480270dde 0xb3c11d83da8003 0xd5c3c88917050e)))) (q (q (q (w 0x174400087990792 0x1643c585b90b8a 0x1e6c012842f0f12 0x9c377860b00ba) (w 0x601d876902fa 0x1e1c03d8b5b0221 0x295c3aa88830556 0x9fc01d876902fa)) (q (w 0x9c37780010f1e 0x1e6c4f9878c8003 0x284a000c001085e 0x13a42dc81890656) (w 0xec3b4800104ca 0x2e22000c0270dde 0x2e40a1402587da 0x1e644e4879c804f))) (q (q (w 0x2e400087931202 0x9e39880270f36 0x64201dc07f0191 0x18343c6879d08ea) (w 0x26e43ce40598e62 0x1e3c398846d0f36 0x2b4069405d804e 0x43c08989a30f0e)) (q (w 0x1e3c00083e51222 0x189429e82628107 0x7ac0078711084a 0x43c985ff09e6) (w 0x1e6c30986550bb2 0x1e2c013878f08da 0x3e02e878d0012 0x14743778a290f21))))) (q (q (q (q (w 0x13cc02c800f0106 0x1e6c0538711084a 0x1e2c013878f08da 0x2602e878d0012) (w 0x243c48521001d 0x1e74013878f09e6 0x1e6c0b787928013 0x1e64013878f08da)) (q (w 0x149a000c0010012 0x2625e84c502ce 0xc4c0e582430ac1 0x5843be81590072) (w 0x81a007c1eb0aae 0x9e48b876f050e 0x16639380bb0e09 0x17639d8a490d99))) (q (q (w 0x22ca041c88d0ec5 0x26da056c22f0ca2 0x2ee3fe80b99492 0x1aa205ec8490001) (w 0x8bc00040c986ee 0xc041418a9081a7 0x1b403b41079092 0x50e1ee849c80ef)) (q (w 0x2a320acc4190fd5 0x3340d3415b86ae 0x28c3f54167960a 0x7c3f4416f8ff6) (w 0xe1c2a3417f8056 0x66c0d3418587b6 0x6261f3898b15fa 0x189a0c5c0cd08fd)))) (q (q (q (w 0xe6c3d2418d810e 0x268c0d381fd0606 0x6461f3819b03e2 0x50419d80250fd1) (w 0x21bc39387730dc2 0x5fc41688070cae 0x69a012c1910ff2 0x9441741b59742)) (q (w 0x963eb82190e0a 0x1dfc0e989e30005 0x21241c287e70fd2 0x6243fc817f0cae) (w 0x220c52941d783f2 0x86c3bf884908e6 0xc6a0ebc1d70e0a 0x76e273885b0616))) (q (q (w 0x1f5c01281d70001 0x2e841a4810e804b 0xa0400141d787da 0x5fe0bf882c83df) (w 0xa0f8c2190001 0x9ac31387e903b6 0x1d120e8c1f903a2 0x13416d4025804a)) (q (w 0x25941d541f780aa 0x96c01e87e90602 0x128c16d810d070e 0x30c563836308f6) (w 0x11b441685d912ba 0x18341f1807f0206 0x43628c88228187 0x1fe401781d70fd1))))))) (q (q (q (q (q (q (w 0x17dc09241d78322 0x4960fc802f0fd2 0x20bc0d389d11761 0x4943fc83e30de2) (w 0x4960fc846d105a 0x29641c582870065 0x1d4c21289570186 0x20e43938059022a)) (q (w 0x17fc253882f1092 0x1fa440d88110636 0x283c08686270ff2 0x494009807f03a2) (w 0x1c1427982190002 0x11b441685d903ae 0x4e3eb87bd004a 0xec031834f0ac5))) (q (q (w 0x13cc0f585211672 0xd2012c3770caa 0xf8c0124033844e 0x17fc3f9402588da) (w 0x43414440598c02 0xbc4008852100fe 0xbc37c406384ea 0x18c279407f8dee)) (q (w 0x1fb2012c02506ee 0x158a031c7fd005e 0x14844c4834f0076 0x13cc32a846d03d6) (w 0x1c62012c013004a 0x2c1201dc71b005e 0x322061c1f90bee 0xa3c185856304ee)))) (q (q (q (w 0x148423681f90bee 0xfa432a81eb1312 0xe7414f8b408193 0xfa413b834305b2) (w 0x246413486fc821b 0x3240008219021a 0x159429080bf06ee 0x13cc0f589891466)) (q (w 0x21d403140c98caa 0xc2c02c846d02de 0x32403f82190002 0x148405f8a330aca) (w 0x4c32a84f303d6 0x6c12982d88193 0x14bc01f829d0032 0xddc03c860d07c6))) (q (q (w 0x1e601280130192 0x3263f9802f0fc5 0x7ac162857f1465 0x1e427982f10caa) (w 0x1f6a012c013004a 0x11b43ec8737135e 0x1e601287cb0c02 0x26340a781430c61)) (q (w 0x4c32a807907ba 0x10941334079804a 0x4560538012821b 0x21b43e7810d0fb5) (w 0x13cc0f8846d0fb2 0x1f2437a81150e2e 0x2bda086c02500f2 0xe6c029837309ae))))) (q (q (q (q (w 0x1fdc31881e7038e 0x268c089803f0356 0xf94488898d1166 0xbc3e5860d021a) (w 0x195401280790f92 0x2bfc3ed40258026 0x1e65478736807f 0x89c33e410d8fb6)) (q (w 0x496234883a822b 0x1f6c48080790fb1 0x1e600980250f9a 0x20e3c2a51131) (w 0x8cc59441d1954e 0x20ebc6510ab2 0x8bc04141e788e6 0xb42041c65108e6))) (q (q (w 0x21343ae82290446 0x1ccc3a0873f091e 0x17f4290830b10da 0x116c23481450c26) (w 0x81e10d8b1483e3 0x1e4009892903e2 0xb341ed41f18002 0x2ec41cd88c9045f)) (q (w 0x8b441c87350356 0x2924385860d0de2 0x81c290845703f2 0x26dc03c801308d2) (w 0x1ce20f8c00103e2 0x2642103caa7151e 0x107c2fb81f91586 0x8ee03a88268467)))) (q (q (q (w 0x1c64119821b0e1e 0x7c420b841f040e 0x7c600080790026 0x81e0b7852900ed) (w 0x1bc408389270fd5 0x51403b820703f2 0x6ac0ae8a7e80ef 0x1bc441c86bd01a2)) (q (w 0x1ca4538821b0f02 0x7c41038ab100ee 0x1c1a03bc00103f2 0x11a4374410780da) (w 0x60a0f8c9b7028b 0x1fdc23f82338606 0xa12121c3e7047a 0x90c43c81f701e2))) (q (q (w 0x7e4306821507ce 0x5a60b4832684b7 0x96c15183650801 0x183410a83e70486) (w 0x212c107424383f2 0x2ec443c859e84b7 0x105c12d848b08ae 0x74c1c281690486)) (q (w 0xf9c46981ab1092 0x7c405c81f90c1a 0x4c01280790002 0x105c20f871883e3) (w 0x1dc0f8810684c7 0x66406140778002 0x20f400187df01c2 0x21ec00140c383a6)))))) (q (q (q (q (q (w 0x2e54185818d0fbe 0x20aa061c0c30a42 0x8cc3fb41998a42 0xd9414281f683e3) (w 0xa8c43c840101e2 0x5a41c2819903e2 0x80c0d581d31092 0x30c3f7885f0c1a)) (q (w 0xc2c43d40c383f2 0x1f7c00184e7107a 0x1dd2078c5f50bee 0x1db411d81f78436) (w 0x21b443d42338506 0x8cc3ef800310b2 0x8ce306860b0fde 0x26dc22b822f07a9))) (q (q (w 0x23242de80f10fde 0x7e40d58521051e 0x212411981f7045f 0x14543758b4c83ef) (w 0x85411787ef0306 0x28844a985bb01e2 0x1bec42481f70022 0x4c03b88090186)) (q (w 0x40fc8079004a 0x74c17a85a68023 0x1ff4001803680ef 0x7e410a82030b8e) (w 0x24ac43c40c380ee 0x234c0f8841704b6 0x1c241c283e70486 0x74c0fc87830436)))) (q (q (q (w 0x4fc5188aa081e3 0x17dc38489710fda 0xa3c0cc881f0b7a 0x6660fc85210616) (w 0x3c410d81690e11 0x6ac0bb81990f06 0x74c40a87490426 0xdc2fb890281e3)) (q (w 0x3c43fe41698fda 0x30c0b480770006 0x1e4424880b1062 0x40088013004a) (w 0x460098001015a 0x4c3288805108e 0x1e62d087ee80ef 0xb2061c01f0fdd))) (q (q (w 0x7e406e80cd157a 0x1c640718a3a81e3 0x12602480a482d3 0x29600f89fb0145) (w 0xd7a0ccc41f0c59 0x71a0fbc53f0bc2 0x30c3ef41c78eee 0x7c01587388187)) (q (w 0x8be46a8b308427 0x9ba119ca2f0001 0x8ee1b68363128e 0x90e00d80190639) (w 0x1943cb821f1295 0x13f413085e71582 0x96e1a286e080cb 0x90a132c01904dd))))) (q (q (q (q (w 0x90a133c4370896 0x1a42121c433088a 0x180c0d042698cc6 0x8b611680008343) (w 0x48e29f85450245 0xb1a135ca210001 0x364000426d84f2 0x7ee0fd800081b3)) (q (w 0x9be2b78a5b0b19 0x10a13ac651078d 0x57400042798a26 0x82e105800082bb) (w 0x2106c20d0001 0x384000422b8456 0x826104800081c3 0x3ca071c0e30001))) (q (q (w 0x34400040f383fe 0x336066800081a3 0x206ec0dd0001 0x7fc2fc427d8be2) (w 0xa062fb800084ff 0x2142c5f50001 0x7e4000416382c6 0x8fe0ff823e83f3)) (q (w 0x20b2c1650001 0x5b4000416b82d6 0x5d60ff817482db 0x211cc2390001) (w 0x240c00042899192 0xa664618000851f 0x214fc9c50001 0x84400042a193b2)))) (q (q (q (w 0xa8e17680008423 0x215bca730001 0x229400042c594ee 0xb365618000858f) (w 0x2168ca250001 0x251400042db96ee 0xbb651f800085cb 0x211ec23d0001)) (q (w 0x2bf400041938326 0xbd6254800085e3 0x3ba180c1ff12f5 0x171c00040ef83fe) (w 0xc1e0ff89ea8607 0x2184ca650001 0x1b7c00043138e4a 0x31e06380008637))) (q (q (w 0x218ec63f0001 0x25f400043218c4e 0xcae4d68000864f 0x219dc9ab0001) (w 0x8dc000433d90ee 0xcb61968000846f 0x21a1c8510001 0x7fc3a142fd85fa)) (q (w 0x10e0218000868b 0x20da1a4c8e90001 0xe14000434f83fe 0x7fe0ff833286a3) (w 0x2141c2830001 0xc2c00041d383a6 0x35606a80008617 0x20ecc1d90001))))))))) (q (q (q (q (q (q (q (q (w 0x80c0004333866e 0x1b603680008407 0x20dbc1b70001 0x3c400043378766) (w 0x6260c4800081e3 0x2083c1070001 0x81c00040ad815a 0x76e0ed8000840f)) (q (w 0x20b3c1670001 0x20c000416982d2 0x62e0c580008107 0x20c6c18d0001) (w 0x9e4000406580ca 0x3dc16586708003 0x16b442185dd09f6 0x192c2b7856d0c92))) (q (q (w 0xb2e584833a84f3 0xc2e3f985190615 0x1fe416588170fe1 0x129c2b386b88597) (w 0x1a843e586990616 0x76c29f8bc100ca 0xec116833b0fe2 0xb2c212840f0842)) (q (w 0x39403187f90c26 0x1f743d387f5067a 0x196279846d02de 0x2f0415881f3038d) (w 0x19f20edc6130a7e 0xec10f8425018a 0x1fe432a80a71166 0x1e9c3fa875303b6)))) (q (q (q (w 0x394236816f0fba 0x13ec012403b80c6 0x6aa01dc03b0a02 0x3e27980bf001e) (w 0x5bc1e48b730fe5 0x1fc403184f308da 0x2fe2c080650076 0x3a08ac4250229)) (q (w 0x1fc405f87f90a3a 0x1941df84f30076 0xee42687fc801f 0x13ca032c5b309a1) (w 0x43c08980cf0826 0x2fe3f7800f07d6 0x2032158c5a505ed 0xa433c42cb96e6))) (q (q (w 0x14fc51381f714b2 0x7e00f80a28053 0x28e06b80cb05e5 0xe8420b800f0fdd) (w 0x3842f982c683ef 0x107c46c87ee85ef 0x1c6c10f80e10076 0xbdc06987fb045a)) (q (w 0x66611381988077 0x44216bc0db05ad 0xa5c0ea83ed01c2 0x114a17bc9ed108e) (w 0xce4132430b862a 0x147c43182df062e 0x173c1f682770be6 0xbdc14b81d5072a))))) (q (q (q (q (w 0xc7418541d5908e 0x75416d803b0056 0xe541c982f70476 0x286a01dc2970ba6) (w 0xa5c0da41d586ba 0xec2f983ed05d2 0xb640398254836b 0x154466423b85c6)) (q (w 0x1cc0da851b05be 0xa7c423827707da 0x15613b83ed0076 0xb7c22980870689) (w 0x15412a82ff04b2 0x146c11d831506ee 0xb5c14d82e9036a 0xa5c1f6803b053e))) (q (q (w 0x189201dc2770be6 0x160400840558bb2 0x253c1e141b5856a 0x8ee22f85690526) (w 0x1f52022c0450ccd 0x12c0bc426588d2 0x5e61ab89668097 0x180c1378a990561)) (q (w 0x734158426f8ace 0x46a0e6c60314b6 0xe6c1ed42778082 0x65c08d42978c1a) (w 0x159c04641978bd6 0x213c320408d8c06 0x281a14dc6110b5a 0x14340df84e70086)))) (q (q (q (w 0x34c10640438f92 0xb5e0fd829f84fa 0x4ca16cc1630411 0x11c41984133823e) (w 0x1bd216dc3290ae2 0x1c142e58bb7149a 0x17b445f80c10c82 0x1bec234813b1572)) (q (w 0x47c09842e388da 0xb8c373844909b2 0x17b445f86e90e12 0xf5a098c1ab0aba) (w 0xc7c14e84bf05a6 0x72409a80390386 0x136432085c90b96 0x60a01cc55d0bda))) (q (q (w 0x72c2ea81610956 0x5c0fe839b00a6 0x4ae306811f0256 0x4bc0478b0f0d8d) (w 0x11a431782450256 0x1ba4384846d0df6 0x101c2ae85ed09b2 0x22fc125860d0072)) (q (w 0x224c31d40398356 0x11a445f80390257 0x1ba4384846d0df6 0xe60d5855d0bda) (w 0x1bdc01c86cd0dcd 0x1c2423686fb08d2 0x50436340398dd2 0x1c1409a808f15d6)))))) (q (q (q (q (q (w 0x11245db80c10dea 0xb8c09886e7072e 0x1bec23488bf0072 0x1574374870908da) (w 0x58418340398356 0x224c320812d0396 0x1bec23488bf048a 0x74c374870908da)) (q (w 0xe40d5855d0bda 0x1bec23488bf0256 0x17b4374870908da 0x1be2060c1ab0aba) (w 0xec45a081ff16c2 0x17042e5861d088a 0x15742f6863b0796 0x2d84121412b81de))) (q (q (w 0x18341c983df04a2 0xac52686f90dea 0x3bc09586510e0a 0x74c01c80c10dce) (w 0x22fc37487090356 0x2d8201cc46d0df6 0x1b9c52686f507be 0x183438284490486)) (q (w 0x30601586f90726 0x1f1c02986830dfd 0x2a941da8b2104a6 0xa6a077c39307be) (w 0x192424480ff04be 0xd5c5268a370abe 0x1be406080ef0dea 0x141d085ef0056)))) (q (q (q (w 0x1c1423486210e02 0xb12060c5db0bfa 0x28dc07b827902a6 0x30437b80ef84ca) (w 0x1c1445685fd0bb6 0x22fc38080050ca2 0x1c2423686fb08d2 0x3de01c86fd0dd2)) (q (w 0x1438288ad01dd 0x1bf42f384690e02 0x3be23686fb0bfa 0x9d420389150915) (w 0x11b437d846901de 0x302077c6f70e12 0x1bec234850103ae 0x302095c6fd08da))) (q (q (w 0x1c2403b858109f6 0x2454095846d0df6 0x1bf423686fb0e12 0x22fc01c80f701de) (w 0x136a01cc6e90356 0x1c1c384860d13a2 0x26e437c40c18072 0x1c1c38486e90182)) (q (w 0x49437d40c18072 0x1ba438485fd0182 0x1c1a060c0390e0e 0x1c243748039151e) (w 0x159c32c86fe81df 0x184c38286470aca 0x9207bc5fd0e0e 0xad403f80f70b02))))) (q (q (q (q (w 0x165428e884680ff 0x23ac2ab877b0aca 0xe40e987070caa 0x3bc37d81ab0e12) (w 0x16d41d1862881ef 0x1a640fa8221000e 0x1a8444c85830296 0x20d432381c70d3a)) (q (w 0x11dc237869b16e6 0x3dc3828507136e 0x1c0400285fd005e 0x178c30981ad0dd2) (w 0x1bd425787070dee 0x74c07786fb00fe 0x6ac38480390182 0x1b9c330833680ff))) (q (q (w 0x1bdc2c08025014e 0x1bb421081da814f 0x1c04002853f0bfa 0xc9c212893081df) (w 0x184c0ae86f10656 0x2af40ec40f783f2 0x101c37386ff046e 0x6fc37682e1030e)) (q (w 0x14fc07781f901ee 0x1be40538705115a 0x1c0400285fd005e 0x29e37e86f70c26) (w 0x1fc0538a8f0df5 0x1ba401c87070182 0xafa01cc1ab0e12 0x84022407f89da)))) (q (q (q (w 0x1ca2010c2c3057a 0x1a1a022c26302b2 0xf942fd40a7854a 0x3be0a086d88183) (w 0xc240fb88170021 0xb1a07bc1d30fe2 0x384140884d043e 0x4963fe80f70fba)) (q (w 0x101c20f831b0e35 0x3dc3ee819303a6 0x3de09284810ffa 0x1743e583330fb9) (w 0x1cec25886d9149a 0x3dc3fd80ad0ff2 0xc4c38d405d8ffa 0x2fc07b87fb00ba))) (q (q (w 0x3de0708b3a80bb 0x6940df412580ba 0x4b606e810e8257 0x98411988890971) (w 0x54c0b687ff107a 0x83410482d90b9a 0x177406e827d01a6 0xcdc20380b48263)) (q (w 0xb640b687ff05ea 0x2d606e81030412 0x87c116896d0e39 0x202c098806d016a) (w 0x4943ef812d10be 0x2d406084f2816b 0x7205ac05d01ba 0x2214196821f12da))))))) (q (q (q (q (q (q (w 0x1b427981a70caa 0xf9417886bb08da 0x3061f282f10d82 0x14040df82a30ffd) (w 0x1944108412d8a1a 0xa1425584048263 0xf6c14382b90ffe 0x210438e41358c12)) (q (w 0x52e142831d041a 0x54c0acc22d0411 0x98419b88b70e3a 0x4d4400814b0ffe) (w 0x4c403689b708ae 0x1774176839b03f6 0x334096810b00ae 0x3340fd829f0cae))) (q (q (w 0x217c3ef82e51016 0x3043b680cd05e2 0x4b602e8125016a 0x4b410f822d1395) (w 0x3340fd829f00da 0x2d406087df0eda 0x1ffa05ac12500ba 0x140440081bf0002)) (q (w 0x1ffa000c4f70a1a 0x9f4142806d066e 0x4b60a989608183 0xa3a098c165037d) (w 0x36438e812d0182 0x1343ff810b0162 0x1f34000820303a6 0x49405a87df0336)))) (q (q (q (w 0x272c036400180ba 0x410f80d3045a 0x2d40a481250fbe 0x2874395400180ba) (w 0x83205ac7db0dca 0xc2440a8285017a 0x1b043f687db03f6 0x49606c81588183)) (q (w 0x4b6284850d0021 0x17f43f688f71029 0x15242bb41358b52 0x191c3768a5b0e7e) (w 0x26dc22d8465151e 0x54c0c780c10c26 0x4d408180050656 0x4243fb40c1825a))) (q (q (w 0x8dc022412d819a 0x4409680c1080e 0x22446d86570b02 0x8ac264829906a2) (w 0x6ac0bb818303a6 0x6fc24081f90406 0x80a060c0570c42 0x80a060c0c1009a)) (q (w 0x1f41f3807303e2 0x402e81510182 0x3c429288a680e7 0x160406e80e1036e) (w 0x1834008811103a6 0x1cc02e83e7056a 0x1041a6811a80fb 0x3063a887e30fa2))))) (q (q (q (q (w 0xeb40ad87710559 0x3c44db87da81e3 0x2b8434e81b90d6e 0x16bc2d9838b00aa) (w 0x1433e83a90ece 0x226c22b84890162 0x1fb202ac5d90c42 0x30402a80f1936e)) (q (w 0x227c2448bb31136 0x2c42ec86210206 0x98c03e80cd01ba 0x115c00080d901c2) (w 0x38422b80f080ab 0x1acc0c082028183 0x1ac2078c0cd01ba 0x1dc408d804103a6))) (q (q (w 0x12240a880f1069a 0x17422b80550182 0x33406e80b10bb2 0x364070826300fa) (w 0x6dc0c240558002 0x1f605885d90c1a 0x172060ca8f0e69 0x103203ec00100fa)) (q (w 0x1f444087390ebe 0x364070826300aa 0x1fb202ac0010206 0x96a03ec739151e) (w 0x15408540f1923a 0x1064364405580e6 0x1ce13082330d5a 0x205438f887f0e7d)))) (q (q (q (w 0x1cdc01f8716825b 0x83c0968073007f 0x15403680d3037e 0xffc09740738002) (w 0xd2417e831b13ee 0x1b4069807301b2 0x5ac0d5407380aa 0x12242ae893c826b)) (q (w 0xaac1ed84570356 0x127c2e685d30a4e 0x4d415083030416 0x9f406e80cd034e) (w 0x1b403983a101a6 0x4078805d00aa 0x2b402a806d056e 0x1c5a039c05500da))) (q (q (w 0xb5a09ac7370ebe 0x271c0b34149819a 0x7e4147826b13ee 0x9f402e81d303ca) (w 0x1b403980ad01a6 0x2be43f1407380aa 0x1fa40fc8abd0e72 0x403980f70fda)) (q (w 0xa64085414b80ba 0x34c0a5823d034e 0x1cc02a806d0292 0x34c07b8043015a) (w 0x10e02e805500da 0x10c069c0ad0311 0x10e02a806d00ba 0x1eb446f826d1369)))))) (q (q (q (q (q (w 0x10c069807309ce 0x1b407b827d037e 0x229a021c05d00aa 0x22d41908163066a) (w 0x62c1f380870a42 0x205426987ec80ab 0x98c039c84d0b46 0x22d4092821f0a3a)) (q (w 0x64c06e816305b2 0x8a44bb40d38902 0xe2c12e84d114b2 0x135438f8815101a) (w 0x176417a83a9075a 0x15cc23189b681ef 0x296411484bb0a92 0x1c643f087e30dda))) (q (q (w 0x40c00280f70fda 0x176431082631136 0x104483824e81ef 0xeb430987590ef2) (w 0x1f3c3e886b30752 0x33407b888b0fb6 0x1cc10f82090162 0x14740bb8bb31136)) (q (w 0x7ac45a819d0a2e 0x15406985d90c42 0x10c0c9826300ba 0x1f6a039c0010902) (w 0xbd409640d3826a 0x1f613180d300fa 0x64c02a807302ca 0x4021805d0902)))) (q (q (q (w 0x139c14481aa80e7 0x42a039c04300e6 0x1b2039c07301b2 0x1ce03980d3815a) (w 0x12040c9805500f9 0x1b0202ac0cd0546 0x5740d5407d8182 0x1f402a81250183)) (q (w 0x10c039807b00e2 0x2b4036800100ba 0x1f2420c871680ab 0x1fa44e18b9280bb) (w 0x2f412340738fda 0x79c24086571106 0x6000804300aa 0x10e15b865705c9))) (q (q (w 0xc7202ac0c10411 0xb9424982d103f2 0x1560218055021e 0x27408e82fb0131) (w 0x20fc04480af092e 0xc40dd804d034e 0x27dc08581ab042a 0x7e416385bd050a)) (q (w 0x8241a1810f07de 0x82406080550086 0xfc414080c68087 0x6d408780010782) (w 0x2f4021833d0086 0x13615a80108087 0x1b43f486430fd9 0x181c070846d067a))))) (q (q (q (q (w 0x1560218001005e 0x272203ec1ef0fd9 0x1f400187df08c2 0x10c070858109ea) (w 0x6fc02a80010992 0xa03ec2b50022 0x134000808989e2 0x1b417087ec8133)) (q (w 0x22043f281e70fc2 0x1f40c6804d0132 0x40c02180e1000a 0x34a026c0010c0e) (w 0x16c42308895136e 0x1f7c026888b0fda 0x402a804301c2 0x1b6159800280ab))) (q (q (w 0x227c03881651169 0xc27384431182 0x33406e80010d66 0x15402684c90086) (w 0x402a800309ee 0x2944ea871c809b 0x7c02180d90162 0x6000802f0712)) (q (w 0x2af202ac071037d 0x411e87e303f2 0x6026804301c2 0x10e22083731771) (w 0x136113841f0a99 0x167a038c0ab00fd 0x183415b80830762 0xbe40d3821908fa)))) (q (q (q (w 0xac362846d05fe 0xf843fb407d8d7a 0x1f45a0802b0d8a 0x1af417982ff05f2) (w 0x1fe29081be80fb 0x1cd4467887f0039 0x1aec0d3865103d6 0x1b0442386bd00fa)) (q (w 0x1f4236876c80fb 0xb340b4407d8d7a 0x2662968a9e8107 0x73204ec6070475) (w 0x17f417040ab839e 0x306275827a815f 0xb6a063c41701d1 0x151417340cd8526))) (q (q (w 0x366303817281a7 0x6fa06ec1df037d 0x78c0df40e183c2 0x3de0af81be81d3) (w 0x6fa08ec15d037d 0x7ac0df412583d2 0x4d628e81be825b 0x6fa0a4c513037d)) (q (w 0x145c0df414b8a3e 0x56e28c81be82b3 0x6fa0aec1ed037d 0x21c0df40818102) (w 0x1ee03d81be810f 0x6fa037c06f037d 0x58c0df407580ea 0x58e0ca81be82bf)))))))) (q (q (q (q (q (q (w 0x6fa0b2c17d037d 0x5ec0df416182c2 0x5a60cf81be82cf 0x6fa0b5c19d037d) (w 0x5c099416d8346 0xa62f08028802f 0x1f435e80ad034d 0xa1409884c280fb)) (q (w 0x4c6096816c815b 0x1b02099c16509c1 0x18341ed8457136e 0x5ce12b825500fa) (w 0x420bdc2170001 0x191a0bec02d0432 0xb7a0c0c5fd0ae6 0x130a0c1c08700fe))) (q (q (w 0x6aa0c2c1350be6 0x1acc043812b02c2 0x139c27584f70d62 0x1db45d18036830f) (w 0x1f41f083eb0d8a 0x26a436241898742 0x6240c187f70d66 0x9543588253034e)) (q (w 0x5943a8418982ee 0x6260d581610312 0x55c32a823f048d 0x62e2a6807c82af) (w 0x62c10f811f025d 0x7406d83bd080e 0x2540ab876d0332 0xbfc096816d0102)))) (q (q (q (w 0x58429e855504ae 0x4d40c284bd0312 0x96412981a70be6 0x25603e85d90c42) (w 0xef436284071539 0x47e12985b70c12 0x1d3432282dd0d89 0x96408f84dd0aca)) (q (w 0x1f4309825504ae 0x4be17c857e823f 0x3f4152822f0069 0x4bc09685970a7a) (w 0x1d4425387790302 0x287400e80db023e 0x92436085fd0c26 0x1f42ec81a70d4a))) (q (q (w 0xe0404a86b10a02 0xad417c848105e6 0x1b1201ac6d306b2 0x1f43608ba30b0e) (w 0x5d409540fd856a 0x47c1a580a1011e 0x17f43ab801d01b6 0xd4360815d0102)) (q (w 0x2540d380fd02b2 0xfb40c1401d80fa 0x1f44dc86c0806b 0x1fdc36240958e6a) (w 0x743b683eb012a 0x69c12a80350d66 0x76000821704a6 0x1dc201ac1350159))))) (q (q (q (q (w 0x105c03587a9040a 0x182c099406b84c2 0x4b40c38751012b 0x5cc362800309ce) (w 0x95400e86bb04b2 0x11c00ec1a702f6 0x96412a8094808f 0x1afa056c1a702b2)) (q (w 0x3ac060838f052a 0x1cd2060c391051a 0xfd403380c1129a 0x92402d8ad70582) (w 0x129c280807d005a 0x2b43a8828d0d62 0x74379817d0436 0xd2016c1730d8a))) (q (q (w 0x964023802d0436 0x7437981a704a6 0xd62ee865a805b 0x5ca02dc28d01b1) (w 0xc6018806780a6 0x1c2033c07b00cd 0x2e6401640718516 0x1f603d805502c6)) (q (w 0x6a2056c1250141 0x273405040c180f6 0x2b443a240d9824a 0xe207ec9b910ea) (w 0x174432f411f8432 0x4be3058165042a 0x11d410b81338bfa 0x58e02a802c82af)))) (q (q (q (w 0x44a0bac4750265 0x3041f5827302c6 0x4cc524873d0183 0x55c18680030e72) (w 0x47c1e08581042e 0xcbc4dc881c82af 0x55e0ab87410782 0x1aac3ec802b0f91)) (q (w 0x58e04485670d12 0x11d410980fd0e8d 0x13242c085fd02c6 0x15408940fd82ae) (w 0xce29f803282af 0x5b40b1c0dd0355 0x56e0ad816502fb 0x6063a781650b89))) (q (q (w 0x19a0c1c34111f9 0x133402d418582ca 0x11ac00682ef0d02 0x33440187ab051a) (w 0x61e1e080791012 0x61c3e6885d15d9 0x61e00082170006 0x1e440484cd0341)) (q (w 0xec3ef83890782 0x132443d84f70f9a 0x5d439e403b830e 0xee0bd803b1002) (w 0x5b20bac0810215 0x202a0bdc16502b2 0x5241d3403b8076 0x4b4467418782ca)))))) (q (q (q (q (q (w 0x1fc0b381308313 0x60c5d8407580ea 0x54016407f92be 0x53c00ac01b0032) (w 0x661ee898d0286 0x2f4147811d0355 0x263c02180148037 0x3840e54043931a)) (q (w 0x11a0a1c161011e 0x26a023c05500f6 0x5b40e1833f00a2 0x14604080e10256) (w 0xa3a03dc1fd008d 0x1bc0b5409b823a 0x4043e9406f82ce 0x53e0b3820281c3))) (q (q (w 0x26e13e82390135 0x1fba0b6c0811615 0xe9401041838076 0xd342334021816e) (w 0x20e04182088317 0x269a08ac0c50229 0x13dc3e6405f80be 0x50e2ae8142831b)) (q (w 0x63e37381150e0d 0xcfc0e5831706fd 0x1bea0c9c08f0142 0x6140be41958306) (w 0x52425581bd02ca 0x59426388ca8333 0xd605b80348337 0x85c10d80010ded)))) (q (q (q (w 0x676157880e816f 0x6aa00ec0df0039 0x840138815027a 0x1d24027860d10fa) (w 0xd5c24784070fda 0x9c55440df8c3a 0x28b42b3860d0042 0x119439c874110fa)) (q (w 0xfdc11a80df08d2 0x2ac422b8357091e 0x20406c40df95d6 0x11a45be86e101b3) (w 0x40406f882f0e8a 0x67e234873881bf 0x2bac24784170fda 0x89404c41a186ae))) (q (q (w 0x184c04280998dda 0x1fa4417806b082e 0xfdc06f80610342 0x11c567816a80c3) (w 0x14c06e806b8b7e 0x8d40b281ab1196 0xbec418861d04ce 0x9840cc873e81bf)) (q (w 0x105455b8699000e 0xd5c26483c10e72 0x404003c46908ca 0x37c0d1caeb091e) (w 0x2a408b40df86ae 0x25e04b8139026e 0x19dc04081250632 0xc8c24682ef01e2))))) (q (q (q (w 0x1d142348265009e 0x1fa4410882f0bfa 0xfdc17d848101be 0x1d12030c0610242) (w 0x1840d0882f151e 0x2a629a87ec80c3 0x3d402f829100e1 0x6cc55481dd04c2)) (q (w 0x842b3826f1726 0x106443e87210d16 0x25a202fc3570646 0x154434080f515c6) (w 0x5e40d9841d0e5a 0x1f8c4e187190156 0x2a4232805f00e6 0x4041ab8aeb091e))) (q (w 0x1040ce405f9766 0x249c042811b08ae 0x20bc3938419018a 0x4041cc82fb0fd2) (w 0x718bbe 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1253428),(1,6980034645),(2,548888),(3,172874362942739448906337849737861672526982797041614888),(4,4949502225844974456960681499984005),(5,120407060545683),(6,4686036001855420047430),(7,123709421158486),(8,7516782644),(9,16107044936),(10,14631420108),(11,8117549280515599728775),(12,1153054010859249877),(13,16374988840),(14,959350843269857414),(15,8322211925),(16,8295763047532366175352370523185173),(18,15100411976),(19,4990022472859685856490352504545300),(20,170159960956102633712411874417619782402077),(21,16980287575),(22,9798992004),(23,15100207189),(24,968365190423847046),(25,4686036006804832821277),(26,50583239565331),(27,11073994836),(28,1245208),(29,123155570753623),(31,7379400244357709234208),(33,77380144799408473028927641),(34,1135023664799686749),(35,689131016530862120),(36,3136266277243238670357),(37,32039153918680209994088487),(38,563009333559205917),(39,436892599463444511),(40,1044930231574601768),(41,14429765779),(42,84121834545192),(44,15436791927),(45,88859885128365020432375848),(46,7822320292946741272648),(47,179610332645349330164848793289891048673892026112344096),(48,1471359614128136357279640861084810712752529953940843069472),(49,123709421158526),(50,4353927054535982473254),(51,7932847633355085234216),(52,69825297309718),(53,2821384586538628186194137938542159001328984104),(54,1035937873914421333),(55,792723704102576168),(56,21925089443784455520211421848453831838904298676256),(58,132504641134632),(59,16979460168),(60,139103255052384),(61,806228455133192232),(62,1108013611706556456),(63,8486475169636828897427),(64,84122371432488),(65,6936714435726596800540),(66,572010485164662857),(67,110511187370024),(68,62129319895125),(70,1416251145350923403467188999759865823392972832),(73,1843241),(74,1044962122311188520),(75,698241404723398939747945799708),(76,172884214058002179190752236105941635317813),(77,139099831173160),(78,4169432591650964299855),(81,923324245542609030),(82,53332153114644),(83,122106119953543011462660140),(84,954848891366023261),(86,936828446482432040),(87,38388006967747942472499229),(89,671086927717965897),(90,7379400270198984384609),(91,14227767337),(92,117656268021857),(93,117656133574742),(94,1548340),(95,117658012614742),(96,123709353566248),(97,1139533865390080096),(99,2535578531065224425210870703341584),(100,1035951623716372582),(102,572025879065714767),(104,86321663205428),(105,802222928558244474498472001585),(106,959348643239198744),(108,936835044424687656),(110,11879686184),(112,1080973868913197153),(113,86321663090740),(114,1753207),(115,131954818138217),(116,132503030833192),(117,20937612818534210775861838628795260994),(118,11990861078954968186946),(119,7895855035226115022879),(120,1080973871396167761),(121,7822122130718134927413),(123,95118829854760),(125,126459139047529),(126,900789752046477365),(127,2515281262251981731506388558430236),(128,1080922741421121609),(130,168799329948897488836578025599462247989268),(131,138546787024920),(134,109959552180296),(138,68725181423645),(141,287234129043011769866463117318),(142,95118829191208),(143,1245237),(145,6571810230749138825169523169632326),(146,11879456808),(149,1044931881580167208),(150,16174686248),(151,8522967784083983884328),(152,1085495064686297128),(153,1040401339219894312),(154,132506789388328),(158,9335178527112722612397),(161,76473007546182902513541160),(162,684616968859017240),(164,128108608659496),(165,128108474212392),(166,5704802357),(167,118206560108584),(168,107),(170,609136020865042665327647940745),(171,118757524561960),(172,132506789404712),(173,127007083003944),(174,132503030603816),(175,90718635196456),(176,125905692565544),(177,1450024),(178,15503515688),(179,11208286248),(180,1044931881714614312),(181,792724804889280552),(182,62870636653083720313610280),(183,138552828133500),(184,17181941936),(185,118207298977924),(186,84122572824616),(188,508967238280945737),(189,1085494515601571880),(190,127554490007592),(191,131949717749847),(192,1040449724912705576),(193,123159664861280),(194,8523364120095532040232),(195,127008962560040),(196,1153060609002283048),(197,436899746692014111),(198,1008916274741043296),(199,9297861658260072210456),(200,131955825385625),(201,39881383628531535882996300375347306632),(202,123159664394264),(203,8052379083746471807875246555832326),(204,1040457422433624104),(205,1071984270166908968),(207,954832946501247060),(208,7821982499335188324384),(209,179610424022729009213002866688120215031970495709118496),(213,172),(215,572019281996062765),(216,563007134804353069),(222,1044962122311327879),(224,1035937875927834652),(232,14295474228),(233,1876020),(234,508960090381066257),(236,1080950232232017972),(249,38387896309805347112812591),(252,1466420),(256,428359293447726618612752400430),(257,14429765684),(259,138552827412532),(260,103365100077108),(263,85771571437601),(278,12684861492),(288,117108525703304),(294,1085481869137510536),(305,954848891298914397),(306,572022030372134943),(308,2150183033198864486649485104529412),(309,1098981675117879348),(312,572010485164269593),(315,334278873366945619995452317716),(316,172883050800949325978332228779739590377525),(319,1135041811574325301),(320,16443416628),(321,117110606028852),(327,134153036398644),(331,122060220711059),(344,554003234286264358),(345,126457259999337),(349,8264848494286016135264),(354,16979886132),(356,8892375605099149959344),(357,8486529164448812114020),(359,72544330867513709645332678),(362,572019281996046430),(368,314474553264290113420328976413),(373,1135033563357347945),(378,4612140932572992053300),(384,954848892909838389),(386,139098422378520),(388,4612140935321771122740),(401,436895898267099168),(407,139103657705574),(411,4612140928723895877661),(414,16175079476),(423,7379400237759766896661),(429,8264789925497070559305),(470,50583239688212),(487,954875284611965065),(531,4169401060405856100425),(541,1134976381840236629),(545,131956832010345),(565,572013783632502857),(566,2072801),(598,15436906723),(605,60480052568102),(608,1062977070777794724),(620,9335151509363181977757),(661,279808000370424893023302664236),(678,68726725247036),(687,69826572460111),(702,16108085454),(707,8486470664937689784454),(721,68725651431484),(738,1728678),(747,118761685328007),(783,16913490138),(805,8523726942),(827,3350811),(829,69826908020830),(830,563000536660934676),(841,3252549),(846,14942340130748496445506),(848,14610298737421724516418),(864,80273342496894),(870,436900846605951005),(906,572019281996062758),(939,572025878662783005),(943,572010485164269597),(944,609139043437913678975249997990),(952,454914145604149268),(953,17181155473),(1035,572025879736918108),(1053,69827377938526),(1057,8523595859),(1067,1548445),(1070,977365238222061640),(1072,17181311133),(1079,572025878662602781),(1082,69827377938542),(1086,123314344747336099095494722),(1094,9445872508951536042172),(1095,954832946366963796),(1099,137997233078366),(1119,2072765),(1125,14429864102),(1142,572010484829167686),(1145,508960090381426720),(1152,2072817),(1157,4169432588350818664516),(1158,563015381611675733),(1160,118761685459079),(1171,436900846605959197),(1177,17181843613),(1178,85770363478049),(1200,3837377677628094578708),(1211,314470321470415540720478142508),(1233,14496768133),(1241,702614870398582809),(1243,8523849822),(1244,69827377684511),(1246,51682885672982),(1247,7919722590),(1249,8855473099851636269140),(1252,69826572509278),(1254,10537279629),(1255,572013784035156041),(1257,69521056619354309393874973),(1276,463922444504809545),(1280,125357748371561),(1281,125357748199454),(1282,131956697792617),(1285,1080989269122424916),(1302,508960089911697440),(1307,69826908004443),(1308,123314603042287727034376258),(1310,436899197338517535),(1315,572010485097603104),(1316,14362091615),(1318,4685981954811332124701),(1321,1135039062526623920),(1331,117654254485536),(1333,4353900032388327940143),(1340,4280113054993441464356),(1342,141295700902000),(1351,69827377766431),(1355,69826908110907),(1364,20605326119329653072614739004164243522),(1368,138546787393631),(1374,15503605895),(1384,1035897740867788830),(1385,1139543212715376797),(1386,562996688168656921),(1397,508960090515644448),(1398,118760745934888),(1404,572019281996029983),(1421,86321931624581),(1470,436900845800644625),(1489,69827377766487),(1497,1884279),(1522,963883583378350217)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2740289 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xd5c02f8263091d 0x123a038c3f700e2 0x1c41ab81a30152 0x1dc40cc881080e7) (w 0x1fa43938419018a 0x186030807100e6 0x1c14038c14515d5 0xbec1bf80610e12)) (q (w 0xf6a030c0050902 0x183415481670b8a 0x32c06b86c080e7 0xb0414382968157) (w 0x2aa02bc057008e 0xd5c02b810b00e6 0x1834013407388ae 0x115c3a085671552))) (q (q (w 0x105420b846907f2 0x123c43e802115d6 0x1cc19280df86ae 0x3fa07acaeb0202) (w 0x270c0bc83110342 0xfe4080807301ea 0xc940028aeb091e 0x1392039c3570242)) (q (w 0x17142e883db068e 0xa9c30481651196 0x1c22039c07301eb 0x1d12038c07300e2) (w 0x3c2039c82f08d2 0x1cc246834b01b2 0x23ca038c0710e0a 0x17a054c82f0152)))) (q (q (q (w 0x123c1fc826301ea 0x17e002835715d6 0x1c9c20c875f0e89 0x2a402f80d98fd2) (w 0x56030801500e2 0x123402fc4690e6d 0x17c3ed40618fb6 0x49404b809e80bf)) (q (w 0x19dc02f873704ca 0x1840788a390102 0x1f5c3e9848106fe 0x4843ed85fd148e) (w 0x1c616a808c80c3 0x17c03880f50fa1 0x1f5c3e983c100c2 0x87408c40618fb6))) (q (q (w 0x28404581270252 0x28e40408677024a 0xd43af86d50696 0x1741a781d5091e) (w 0x1bd452380610e2e 0x1f243e987db0fae 0x5610c8005002a 0x59c32085cd1195)) (q (w 0x205405185ed0ab6 0x183402b80270216 0x13c43e8021046a 0x105c41884071052) (w 0x115c3a48357091e 0x543f6870915d6 0x1c06f4021800a 0xd5c2478aeb08ca))))) (q (q (q (q (w 0x38423486e9000a 0x11a439c802115d6 0x2b2003c02115d6 0xd2c07880810122) (w 0x1c140398021891a 0x1e10c8015000e 0x86437a805f0041 0x1c2a003c015000e)) (q (w 0xd5c234848f0832 0x2bac234873915d6 0x5600380a901b2 0x1c00a803f0f91) (w 0x5653e8188800f 0x160424784171062 0x9e02980468043 0xd60ac81650262))) (q (q (w 0x65c02080ab0215 0xfe414845d0d42 0x120c37280810e92 0xc8c0108359069a) (w 0x20c42c080148043 0xd641a680c7002b 0x1c24010848d0916 0x1c2c088290fda)) (q (w 0x35c0b94021800a 0x1763288188809f 0x123c20b80619562 0x16bc04c806080e3) (w 0x142c087710752 0x1b2a030c4650bbe 0x184058810b0102 0xd642418323148e)))) (q (q (q (w 0x11a4374846900e2 0x932030c021000e 0x1743718081139a 0x1ce246834b00e3) (w 0x1bf4130867b0965 0x8d4569888d0a7a 0x31c03987070ca2 0x122c1ac834d080e)) (q (w 0x160403089bf091a 0x842fe8005000e 0x20ec3f540618bbe 0x17f4030819f00ba) (w 0x8610c80070042 0x122c20b805d0fb1 0x1c01087c900be 0x45448088308043))) (q (q (w 0x1d5c385405f8e56 0x11a448080618e8e 0x1ce003802100be 0x1ca40ae865102e1) (w 0xd641a680c70d92 0x26fc24689270916 0x1402f85fd00e6 0x86401080070b02)) (q (w 0x1d5c48087ea80bf 0x1c02f87190fda 0x1dc3ec405f8042 0x17c3e48717022a) (w 0x1e00385810042 0x15c08580b3007d 0x9dc055402188ae 0x843a4403f8162)))))) (q (q (q (q (q (w 0xfa010c709000a 0x62c3a4403f9052 0x8624284870042 0x232c00b85bf09b1) (w 0x59c037808f038a 0x2ac11a81250356 0x50437280810216 0x1d2420b8831080e)) (q (w 0x5e41783570912 0xd34372803f02e9 0x5420b848906b2 0x177c3848021002e) (w 0x42c0658172802b 0x59c36e80811636 0x1040b9401782ca 0x2c406580d70236))) (q (q (w 0x14c03540218bbe 0x25dc52980171196 0x6ac0d680dd0462 0x102420384810282) (w 0x186c3258897082a 0x5e2fe84850c92 0x157c2b782010355 0x192c30d80170e8a)) (q (w 0x26fc20a84090c92 0x5e2fe8007090a 0x5a01fc0cb009d 0x5e0038015000a) (w 0x1b8c0d5859100a1 0x1d1c0a0893300e2 0x5c003841700ba 0x121c02b810a802f)))) (q (q (q (w 0x5d4078404188ae 0x13c4db8070809f 0x104244834b06b2 0x5404281510042) (w 0x5601c8007002e 0x1b5413c81430f9d 0x11a4132814100ee 0x43439b82310fb2)) (q (w 0x1f4c00281ab146e 0x5400387db0bfa 0x54c0c940158432 0x3fc03e86d714f2) (w 0x157c0cd81410fc2 0x270c39c80dd027a 0x24040d582350fd2 0x225c32587eb0aca))) (q (q (w 0x120420384851076 0x18343d187e50242 0xd2c0b64017946e 0x11a40a084890dae) (w 0x5c0d5873901ba 0x860b0812a802f 0x17f400380170ded 0x8642ef80150fda)) (q (w 0x2aa40cc8ad0802b 0x1dc43a2825d0e7e 0x31408a8901075a 0x53438586e900c2) (w 0x121c234845b08ca 0x540038935090a 0x5449a84690e6e 0x99413c4017800e))))) (q (q (q (q (w 0x1c840cc870b0e3e 0x1b9c48087271392 0x53402284090832 0x210c1d440418bfa) (w 0x13e040810b0162 0x83c0278305031d 0x10424483570bbe 0x5449a801702a2)) (q (w 0x13c36a4051800e 0x14438b86f5028e 0x24d40a880170082 0x5e00380150bbe) (w 0x1c00b813f1365 0x4ec39c4017802a 0x1c00a80170e32 0x1c240cc8a00800f))) (q (q (w 0x6643a040158566 0x59c01f40179406 0x5a01fc17d0216 0xbaa00bc73709ee) (w 0x11a4221883b00ba 0xfc02a8017030a 0xe42fe800709ce 0xfe10c8007002a)) (q (w 0x10622181991409 0x2404175886f002d 0x5ea00bc0410382 0x4b400b8165004e) (w 0xfc00a80390082 0x85c003c219000e 0x5e21d87ec802b 0x12ac0b287610129)))) (q (q (q (w 0x2182013c1490c1a 0x1954021403f82c6 0x33c023404187ca 0x860a580208087) (w 0x44c08780cb008d 0x130416483ce809f 0x3a42ab81610256 0x5940a484de80a3)) (q (w 0x15a407640558956 0x1762c7858d0246 0x5f201fc657007d 0x5640b2821500f6) (w 0x33c00e405f8c16 0x10e0218112803b 0x3aa030c46d0185 0x152035c45908be))) (q (q (w 0xcbc40e40558c16 0x1ca4015871a80df 0x1ce205842680e3 0x29ac06981b1014d) (w 0x1a7402e82690d26 0x8e16080230d42 0x134202ec46d0fd5 0x1fea025c4cf0096)) (q (w 0x16bc082407b88da 0x200400387f2810b 0x1f7c00387dc8117 0x202c00a87fc811b) (w 0x6f42e88abc802b 0x4b409881690062 0xc63fe816502b2 0x106c15e830f0a99))))))) (q (q (q (q (q (q (w 0x11b4409408f86a6 0x1ee03d87ee8123 0x202a04ac05d0fbd 0x17204bc83108da) (w 0x1e403d802f0056 0x1e605f811e80bb 0xf9448881850225 0x27e03c8099823e)) (q (w 0x1c8400c822713a5 0x11b40208655103a 0x47c04f881f1036 0xd4403401980f2) (w 0x47c03c80191002 0x106027811e806b 0xf94019804f0e41 0x203408f846d103a))) (q (q (w 0xce03c8035013e 0x1e40198099103d 0xaac07b802c8067 0x11c06e82cf02d6) (w 0x14c0d585d10afa 0x5940c080f51196 0xcc400804f823e 0xce01a858100f2)) (q (w 0x44c4d1815501e5 0x1834060810f0322 0x27c08f83e50082 0x6603c80190b02) (w 0x640c181991001 0x47a00cc11f0066 0x30401d403380be 0x17c3f44035823e)))) (q (q (q (w 0x47c01d802f006a 0x30408f40358032 0x1e6043815a80bf 0x6401a811f01fa) (w 0xbc02f87ec806b 0x47c00c803b006a 0x47c021810e806b 0xd406080c88087)) (q (w 0x47c00c83c10076 0x740c281108033 0x204092812a806b 0x1204019803e8077) (w 0x17e01584c90032 0x1cac20f893514cd 0x132400c83c100be 0x13a02fc02b1062))) (q (q (w 0x17c01887fd004e 0x9c2308132804f 0x3ba018c4c90032 0x1fe432b8aeb0ee6) (w 0x2924437871b0066 0x6424087cb0e76 0x188401880270992 0xf840ab8034809f)) (q (w 0x13e08f804f006b 0x50406d81750db1 0x1fe45268aeb00e2 0x1f2c39d8a490066) (w 0xc401384c90032 0x47c01a804f023e 0x4ba013c11f00f2 0x15ec5f2403181ca))))) (q (q (q (q (w 0x39c0c380550262 0x1e427381651402 0x9c3f687fd0006 0x11840184033823e) (w 0xc626480190066 0x26f2019c079023d 0x118454780a50092 0x104366871a806b)) (q (w 0xcc39d8a4907e2 0x6424080310fba 0x1a018c0270992 0x6401380310302) (w 0x442013c11f0992 0x5d4372401d803a 0x36c3a48a4916fa 0xc608f80c10306))) (q (q (w 0x4d44fc806b1029 0x89c01d808f0b46 0x1439580b5083e 0xa342c0811f0206) (w 0xc4013881f0fb6 0x60c1d080370fb6 0x1caa018c11f0182 0x8c2a2804d007e)) (q (w 0x1cc1ab809d1216 0x207c3ed882f051a 0x40c002803101c2 0xac1d0802700b2) (w 0xacc08f80c10306 0x8e0158831004e 0x47c01183ed0085 0x1d400e40238ffa)))) (q (q (q (w 0x3045d18182803b 0x72018c11f0046 0x273c3ec83ed010e 0x60c23089c9105a) (w 0xac018806f0182 0x760118027023e 0x2fc0118a8f0e75 0x1c6a018c01d023e)) (q (w 0x20412087f9149a 0x29245be86d91202 0x8c3e5807b0e76 0x47c018801d0ff6) (w 0x741f68aec803b 0x1b43f6401d823e 0x4b401081aa8047 0x22404380fb105e))) (q (q (w 0x1fb440f80230006 0x8608f8027003a 0x643f1803511d9 0x66010801d004e) (w 0x16a011cba30041 0x11ac34e867f111e 0x13dc146800d019a 0x640108103000a)) (q (w 0x8c0c1802f0fca 0x1f22006c01d023e 0x74006885d15da 0x47c0118183005e) (w 0x27244e78076801b 0x1bc00f809508c2 0x74010800d02de 0x2ec0c1400d804e)))))) (q (q (q (q (q (w 0x3400e800f023e 0x2be448087f88033 0x9c3f987fd0e76 0x74006807b02de) (w 0xf9c576400d8032 0x11a00cc00d023e 0x47c306802702aa 0x55c2c3401d801a)) (q (w 0x8e089811e8043 0x175c023807f00cd 0x47c0138aed0046 0x21c00e4023801a) (w 0x1ffa00ec11f0226 0x5ac09a815312c2 0x2c415d816702fa 0x1752018c12d0216))) (q (q (w 0x14430f84ad04fe 0x1f40fe839b0016 0xc40d580470212 0x240440481150e3a) (w 0x23400387cd0c1a 0x47c1f083e507ce 0x9c00680230782 0x21d404286468017)) (q (w 0x14090810b0162 0x159c04681510206 0x1cf44e4846f08ee 0x22c00a800b100e) (w 0x9c5d985df0782 0xf941f083e7000e 0x1608f800d0046 0xb42ae803d0011)))) (q (q (q (w 0x16fc2e881ab0a46 0x9c465817d00a6 0x1c7408a88090016 0x1c1f283c1011a) (w 0x8c1f0830107ce 0x16002811f001a 0x140bb82b10c8d 0x201c2b38bb30216)) (q (w 0x9c04580150016 0xf9c00383e50782 0x47c006802307c2 0x2041ad8056800b) (w 0x201c4e48457000a 0x1c3e680150016 0xf941f083e70116 0x47c01383c10046))) (q (q (w 0xf840104005801a 0x22c003818c8013 0x9c08f80190012 0x16002800d0782) (w 0x3400283e50039 0x74c002c217023e 0x260028000800f 0x600280010df1)) (q (w 0x98c20f822d0105 0x14104400b800a 0x560028280801b 0xa3a00cc00503f1) (w 0x1405e401d800a 0x8e00282c48043 0xbd2013c00504d5 0x141844031800a))))) (q (q (q (q (w 0xd6002833c8067 0x35201dc0050505 0x14101403d800a 0x1060028336807f) (w 0x81a021c005020d 0x140084047800a 0x12600281d08023 0x762026c00501a1)) (q (w 0x14071404f800a 0xa6002802880a3 0x472029c00502bd 0x1404d4055800a) (w 0x6e002801a80af 0xb2002c005029d 0x19456a405180a2 0x16e547804280b3))) (q (q (w 0x5401d80270059 0xb4029800c804f 0x22fc002803b007a 0x84013402d8086) (w 0x1ba200cc019000a 0x1b9c016841f0ebe 0x9e00486f70092 0x1fac016c0570355)) (q (w 0x1540d5403b8032 0xf40058270807b 0xec00c8739000a 0x643ef400b804e) (w 0x86c01c400b8016 0x2e00580278012 0xf4374802300b5 0x160402740398012)))) (q (q (q (w 0x1401e8011001a 0x205c3a3403b90ae 0x4400382710e7e 0xe41d0803b008a) (w 0x10e02680508077 0x215c002803d001a 0x1cfc0198746809b 0x1340228271000e)) (q (w 0xb401c83a10076 0xb8400840398016 0x2024021871d0082 0x8401e8023001a) (w 0x1ffc3d58803000a 0x1c00585fd0072 0xb43fd400b804e 0x1fbc000821b0172))) (q (q (w 0x4bc03740018016 0xf0401580468017 0x2e8c000402b8002 0x24040bf402b8056) (w 0xac00083c102de 0x2a016c0011746 0x2dc30283c11392 0xb4000801f08c2)) (q (w 0x2e0008ba30056 0x1cf423a80f900d1 0x2c00083c1032a 0xe27d80028003) (w 0x1c00080351021 0x7e02187268017 0x32015c0350001 0x1fa40108041003e)))))))) (q (q (q (q (w 0x6401e8005105a 0x24c005801308da 0x2e01587f90002 0xf04240805d008d) (w 0x664dc800a8027 0x5400080930035 0xbc00c87388037 0x1840b7800b0002)) (q (w 0x2c1e084810036 0x1c048400b8002 0x7e38a800a8033 0xfc0bb8165103a) (w 0x400c809308da 0x1c165800a8033 0x1ecc17087208057 0x5dc0b2802b003e))) (q (q (w 0x5440068043007e 0x17f4002803d0042 0x2c00c80010126 0x124057871a8033) (w 0x2c3fa87a7001e 0x120400c807b0fe2 0x2007c0070002 0x4ba009c00f0026)) (q (w 0x2a5c0254019911e 0x24c2b384a7035e 0x14fc30981f30fca 0x282c30280130fc2) (w 0xbc00585810036 0x2e003800f0002 0x6c00580190191 0xf04000802f0126)))) (q (q (q (w 0x72000c00f0c0a 0x1fb401b80150042 0x14ac02c400b8002 0x28f41148223103e) (w 0x24340bb81650e56 0x10c516853f0cfa 0x20c400b80b1007e 0x1d24011800d027e)) (q (w 0x1ff4002803d0042 0x20543e284fb0006 0x24384800b0742 0x20c2001c0070002) (w 0x4401e80230066 0x400588150006 0x15ac0144003800e 0x594114881f0976))) (q (q (w 0x13ec01f867d02ee 0x8401e800d0162 0x92004c001084a 0x1cac21280090062) (w 0xf4010800d0086 0x202c0318097000a 0x205400583a10006 0x9c00380011052)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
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
  intro h28 h44 h60 h64 h75 h80 h81 h91 h95 h96 h188
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u31 := (R u95 Z1553 95)
  have u93 := (R u96 (R u95 (R u91 Z1580 91) 95) 96)
  have u87 := (R u96 (R u95 (R u91 Z1584 91) 95) 96)
  have u79 := (R u96 (R u95 (R u91 Z1585 91) 95) 96)
  have u127 := (R u96 (R u95 (R u91 Z1586 91) 95) 96)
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
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2740289 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4134,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1294,(R u101 Z2313 101),(R u60 (R u57 Z3002 57) 60)⟩,⟨Z184,Z1760,Z2435,Z3506⟩,⟨(R Z533 u27 27),(R u101 Z1901 101),(R u60 Z2661 60),Z3934⟩,⟨(R u91 Z982 91),Z2059,Z2859,Z4032⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4154,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1507,Z2346,Z3158⟩,⟨(R Z405 u80 80),Z1799,(R Z2486 u80 80),Z3665⟩,⟨Z671,(R u101 Z1939 101),Z2692,Z3954⟩,⟨(R Z1039 u92 92),Z2117,(R u57 Z2916 57),Z4080⟩⟩,⟨⟨Z88,(R u96 (R u95 Z1634 95) 96),Z2370,Z3209⟩,⟨Z476,(R (R Z1843 u44 44) u164 164),Z2590,Z3854⟩,⟨Z786,(R u101 Z1995 101),Z2765,(R Z3974 u79 79)⟩,⟨(R u85 Z1107 85),Z2170,(R u121 Z2935 121),Z4099⟩⟩,⟨⟨Z156,Z1726,Z2388,Z3322⟩,⟨Z501,Z1869,Z2644,Z3914⟩,⟨Z922,Z2035,Z2803,Z4006⟩,⟨Z1220,Z2253,(R u57 Z2951 57),Z4116⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4139,(R u1 Z10 1),(R u1 Z10 1)⟩,(R Z1335 u92 92),Z2330,(R u121 Z3039 121)⟩,⟨Z190,Z1770,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3525⟩,⟨Z606,(R u37 Z1907 37),(R u60 Z2665 60),(R Z3939 u127 127)⟩,⟨(R u28 Z991 28),(R u57 Z2067 57),(R (R Z2880 u64 64) u184 184),Z4038⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4160 u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1520,Z2353,(R (R Z3181 u64 64) u190 190)⟩,⟨(R u1 Z417 1),Z1809,Z2511,Z3689⟩,⟨(R Z697 u142 142),(R u37 Z1960 37),(R Z2699 u124 124),Z3959⟩,⟨(R u85 Z1064 85),(R (R Z2140 u44 44) u170 170),(R u57 Z2921 57),Z4084⟩⟩,⟨⟨(R u1 Z103 1),Z1659,Z2374,(R (R (R Z3234 u31 31) u64 64) u191 191)⟩,⟨Z480,Z1849,Z2594,Z3896⟩,⟨Z795,(R u101 Z2000 101),Z2770,(R (R Z3980 u79 79) u127 127)⟩,⟨(R u85 Z1112 85),(R (R Z2194 u44 44) u171 171),(R u121 Z2939 121),Z4103⟩⟩,⟨⟨Z161,Z1732,Z2392,Z3328⟩,⟨Z505,(R u37 Z1878 37),Z2648,(R Z3919 u79 79)⟩,⟨Z926,Z2045,Z2812,Z4017⟩,⟨(R u96 Z1225 96),Z2260,(R u57 Z2955 57),Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4144,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1340 u92 92),Z2336,Z3105⟩,⟨Z288,Z1775,Z2472,Z3632⟩,⟨(R (R Z615 u75 75) u92 92),(R u37 Z1913 37),Z2676,Z3944⟩,⟨Z1016,(R u57 Z2080 57),Z2902,Z4042⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4167 u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u96 Z1540 96),Z2359,Z3198⟩,⟨Z459,Z1815,Z2547,Z3756⟩,⟨(R Z720 u80 80),(R u37 Z1971 37),(R u37 (R u21 Z2719 21) 37),(R Z3964 u79 79)⟩,⟨(R u21 Z1078 21),Z2156,(R u57 Z2925 57),Z4088⟩⟩,⟨⟨(R u65 Z126 65),(R u37 (R u1 Z1678 1) 37),Z2378,(R u96 Z3305 96)⟩,⟨Z491,Z1855,(R Z2616 u179 179),Z3901⟩,⟨(R u21 (R u1 Z849 1) 21),Z2019,Z2778,Z3990⟩,⟨(R u21 Z1142 21),Z2217,(R u121 Z2943 121),Z4107⟩⟩,⟨⟨Z175,Z1749,Z2399,Z3424⟩,⟨Z509,(R u101 Z1889 101),(R u60 Z2652 60),Z3926⟩,⟨(R Z932 u81 81),Z2050,Z2823,Z4023⟩,⟨(R Z1231 u87 87),(R Z2270 u124 124),(R u121 Z2979 121),Z4125⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4149,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u60 (R u28 Z1410 28) 60),Z2342,(R u57 Z3117 57)⟩,⟨(R (R (R Z352 u69 69) u79 79) u87 87),Z1788,Z2482,Z3645⟩,⟨(R Z644 u5 5),(R u101 Z1935 101),Z2683,Z3950⟩,⟨Z1028,(R u121 Z2102 121),Z2909,Z4046⟩⟩,⟨⟨(R u65 Z68 65),Z1544,Z2366,Z3205⟩,⟨Z470,Z1825,(R Z2567 u178 178),Z3820⟩,⟨(R (R Z749 u31 31) u143 143),(R u101 Z1985 101),(R u101 (R u85 Z2745 85) 101),(R Z3970 u79 79)⟩,⟨(R u21 Z1085 21),Z2166,(R u121 Z2931 121),Z4093⟩⟩,⟨⟨Z148,(R u101 (R u65 Z1704 65) 101),Z2383,Z3317⟩,⟨Z497,Z1865,Z2630,Z3908⟩,⟨Z903,Z2029,Z2794,Z3999⟩,⟨Z1198,(R Z2221 u75 75),(R u60 (R u57 Z2947 57) 60),Z4112⟩⟩,⟨⟨Z180,Z1753,Z2409,Z3491⟩,⟨Z519,(R u101 Z1894 101),(R u60 Z2656 60),Z3930⟩,⟨(R Z957 u27 27),Z2055,Z2830,Z4027⟩,⟨(R u121 (R u91 Z1265 91) 121),(R u37 Z2278 37),(R Z2998 u124 124),Z4129⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4135,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u28 Z1302 28),(R u101 Z2316 101),(R u57 Z3010 57)⟩,⟨Z185,Z1761,Z2437,Z3517⟩,⟨Z565,(R u101 (R Z1904 u69 69) 101),(R u60 Z2662 60),Z3935⟩,⟨(R (R Z985 u81 81) u87 87),Z2060,Z2862,(R Z4033 u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4155,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1510,Z2347,Z3166⟩,⟨Z406,Z1800,(R Z2487 u80 80),Z3666⟩,⟨Z684,(R u101 Z1941 101),(R Z2694 u124 124),Z3955⟩,⟨(R Z1040 u92 92),Z2122,(R u57 Z2917 57),Z4081⟩⟩,⟨⟨(R u1 Z90 1),(R u96 (R u95 Z1636 95) 96),Z2371,Z3210⟩,⟨Z477,(R (R Z1844 u44 44) u164 164),Z2591,Z3866⟩,⟨Z788,(R u101 Z1996 101),Z2766,(R Z3976 u79 79)⟩,⟨(R u85 Z1108 85),(R (R Z2191 u44 44) u171 171),(R u121 Z2936 121),Z4100⟩⟩,⟨⟨Z157,Z1727,Z2389,Z3323⟩,⟨Z502,Z1870,Z2645,Z3916⟩,⟨Z923,Z2042,Z2804,Z4009⟩,⟨Z1221,Z2254,(R u57 Z2952 57),Z4117⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4140 u127 127),(R u1 Z11 1),(R u1 Z11 1)⟩,(R Z1336 u92 92),Z2332,(R u121 (R u91 Z3040 91) 121)⟩,⟨Z247,Z1771,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3551⟩,⟨(R (R (R Z612 u75 75) u80 80) u92 92),(R u37 Z1908 37),Z2666,(R Z3940 u79 79)⟩,⟨(R u28 Z1000 28),(R u57 Z2070 57),(R (R Z2881 u64 64) u184 184),Z4039⟩⟩,⟨⟨⟨(R Z61 u130 130),(R Z4161 u127 127),(R Z61 u130 130),(R Z61 u130 130)⟩,(R u96 Z1537 96),Z2354,(R (R Z3182 u64 64) u190 190)⟩,⟨(R u65 Z440 65),Z1811,(R u121 Z2516 121),Z3696⟩,⟨Z706,(R u37 Z1961 37),Z2700,(R Z3960 u127 127)⟩,⟨(R (R (R u85 (R (R Z1075 u69 69) u81 81) 85) u87 87) u93 93),(R (R Z2141 u44 44) u170 170),(R u57 Z2922 57),Z4085⟩⟩,⟨⟨(R u1 Z104 1),(R u37 (R u1 Z1666 1) 37),Z2375,(R (R (R Z3235 u31 31) u64 64) u191 191)⟩,⟨Z486,Z1852,Z2600,(R Z3897 u79 79)⟩,⟨(R u21 (R u1 Z836 1) 21),Z2011,Z2771,Z3981⟩,⟨Z1128,(R (R Z2195 u44 44) u171 171),(R u121 Z2940 121),Z4104⟩⟩,⟨⟨Z162,Z1734,Z2394,Z3355⟩,⟨Z506,(R u37 Z1879 37),(R u60 Z2649 60),Z3920⟩,⟨Z927,Z2046,Z2813,Z4020⟩,⟨(R u96 Z1226 96),Z2262,(R u57 Z2956 57),Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4146,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u95 (R u91 Z1385 91) 95),Z2339,(R u57 Z3106 57)⟩,⟨Z289,Z1782,Z2473,Z3635⟩,⟨(R (R (R Z616 u75 75) u80 80) u92 92),(R u101 Z1932 101),Z2677,Z3947⟩,⟨Z1018,(R u121 Z2093 121),Z2906,Z4043⟩⟩,⟨⟨(R u65 Z65 65),(R u96 Z1541 96),Z2361,Z3199⟩,⟨Z460,Z1817,(R Z2562 u178 178),Z3773⟩,⟨(R Z721 u80 80),(R u37 Z1972 37),(R u37 (R u21 Z2720 21) 37),(R Z3967 u79 79)⟩,⟨(R u21 Z1080 21),Z2162,(R u57 Z2926 57),Z4089⟩⟩,⟨⟨(R u65 Z127 65),(R u101 (R u65 Z1692 65) 101),Z2379,(R u96 Z3306 96)⟩,⟨Z492,Z1858,(R Z2618 u179 179),Z3905⟩,⟨Z883,Z2022,Z2790,Z3993⟩,⟨Z1182,(R Z2218 u75 75),(R u121 Z2944 121),Z4108⟩⟩,⟨⟨Z176,Z1750,Z2400,Z3427⟩,⟨Z510,(R u101 Z1890 101),Z2653,Z3927⟩,⟨(R Z933 u81 81),Z2051,Z2824,Z4024⟩,⟨Z1235,(R Z2272 u124 124),(R u121 Z2980 121),Z4126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4150,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u60 (R u28 Z1414 28) 60),Z2343,(R u57 Z3118 57)⟩,⟨(R Z400 u80 80),Z1791,(R Z2483 u80 80),Z3651⟩,⟨Z651,(R u101 Z1936 101),Z2685,Z3951⟩,⟨Z1031,(R u121 Z2106 121),Z2910,Z4048⟩⟩,⟨⟨(R u65 Z69 65),Z1545,Z2367,Z3206⟩,⟨Z472,Z1831,Z2583,Z3822⟩,⟨Z781,(R u101 Z1986 101),(R u101 (R u85 Z2746 85) 101),(R Z3971 u79 79)⟩,⟨(R u85 Z1103 85),Z2167,(R u121 Z2932 121),Z4094⟩⟩,⟨⟨Z150,Z1712,Z2385,Z3318⟩,⟨Z498,Z1866,Z2639,Z3909⟩,⟨Z904,Z2030,Z2796,Z4001⟩,⟨Z1201,(R Z2222 u75 75),(R u60 (R u57 Z2948 57) 60),(R Z4113 u127 127)⟩⟩,⟨⟨Z181,Z1754,Z2413,Z3495⟩,⟨Z521,(R u101 Z1895 101),(R u60 Z2658 60),Z3931⟩,⟨(R u91 Z970 91),Z2056,Z2838,Z4028⟩,⟨(R u121 Z1271 121),(R u101 Z2304 101),Z2999,Z4131⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4136,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1305,(R u101 Z2322 101),(R u57 Z3011 57)⟩,⟨Z186,Z1763,Z2439,Z3521⟩,⟨Z566,Z1905,Z2663,Z3936⟩,⟨Z989,Z2061,Z2872,Z4036⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4158,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1518,Z2348,(R (R Z3179 u64 64) u190 190)⟩,⟨(R u1 Z408 1),Z1801,Z2488,Z3668⟩,⟨Z687,Z1958,(R Z2695 u124 124),Z3956⟩,⟨(R Z1041 u92 92),Z2135,(R u57 Z2919 57),Z4082⟩⟩,⟨⟨(R u1 Z92 1),(R u96 (R u95 Z1641 95) 96),Z2372,(R (R Z3232 u64 64) u191 191)⟩,⟨Z478,Z1846,Z2592,Z3868⟩,⟨Z790,(R u101 Z1997 101),Z2767,(R Z3977 u79 79)⟩,⟨(R u85 Z1109 85),(R (R Z2192 u44 44) u171 171),(R u121 Z2937 121),(R Z4101 u127 127)⟩⟩,⟨⟨Z159,Z1728,Z2390,Z3325⟩,⟨Z503,(R u37 Z1873 37),Z2646,(R Z3917 u127 127)⟩,⟨Z924,Z2043,Z2806,Z4013⟩,⟨(R u96 Z1222 96),Z2256,(R u57 Z2953 57),Z4118⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4141,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z1337 u92 92),Z2333,(R u121 (R u91 Z3041 91) 121)⟩,⟨Z284,Z1773,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3561⟩,⟨(R (R Z613 u75 75) u80 80),(R u37 Z1910 37),(R u60 Z2667 60),Z3941⟩,⟨(R u28 Z1006 28),(R u57 Z2074 57),(R (R Z2884 u64 64) u184 184),Z4040⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4163,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u96 Z1538 96),Z2356,(R (R Z3184 u64 64) u190 190)⟩,⟨(R u65 Z441 65),Z1813,(R Z2537 u81 81),Z3742⟩,⟨Z715,(R u37 Z1969 37),(R u37 (R u21 Z2710 21) 37),(R Z3961 u79 79)⟩,⟨Z1076,(R (R Z2143 u44 44) u170 170),(R u57 Z2923 57),Z4086⟩⟩,⟨⟨(R u65 Z117 65),(R u37 (R u1 Z1672 1) 37),Z2376,(R (R (R Z3236 u31 31) u64 64) u191 191)⟩,⟨Z488,Z1853,Z2613,Z3898⟩,⟨(R u21 (R u1 Z842 1) 21),Z2016,Z2776,Z3983⟩,⟨(R u21 Z1130 21),Z2198,(R u121 Z2941 121),Z4105⟩⟩,⟨⟨Z172,Z1735,Z2395,Z3412⟩,⟨Z507,(R u37 Z1882 37),Z2650,Z3922⟩,⟨Z929,Z2048,Z2814,Z4021⟩,⟨Z1227,Z2264,(R u121 Z2977 121),(R Z4123 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4147 u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R u91 (R Z1391 u75 75) 91) u92 92),Z2340,(R u57 Z3111 57)⟩,⟨(R Z296 u69 69),Z1785,Z2475,Z3642⟩,⟨(R (R Z617 u80 80) u92 92),(R u101 Z1933 101),Z2679,Z3948⟩,⟨Z1025,(R u121 Z2096 121),Z2907,Z4044⟩⟩,⟨⟨(R u65 Z66 65),(R u96 Z1542 96),Z2362,Z3200⟩,⟨Z466,Z1818,(R Z2563 u178 178),Z3810⟩,⟨(R Z723 u80 80),(R u37 Z1974 37),(R u101 (R u85 Z2736 85) 101),(R Z3968 u79 79)⟩,⟨(R u21 Z1081 21),Z2164,(R (R u57 Z2929 57) u185 185),Z4090⟩⟩,⟨⟨(R u65 Z130 65),(R u101 (R u65 Z1698 65) 101),Z2381,(R u96 Z3310 96)⟩,⟨Z495,Z1859,(R Z2619 u179 179),Z3906⟩,⟨Z898,Z2025,Z2791,Z3995⟩,⟨Z1192,(R Z2219 u75 75),(R u121 Z2945 121),Z4109⟩⟩,⟨⟨Z177,Z1751,Z2401,Z3430⟩,⟨Z511,(R u101 Z1891 101),Z2654,Z3928⟩,⟨(R Z934 u81 81),Z2052,Z2826,Z4025⟩,⟨(R u57 Z1242 57),(R Z2273 u124 124),(R u121 Z2981 121),Z4127⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4152,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u21 Z1455 21),Z2344,(R u121 Z3137 121)⟩,⟨(R Z403 u80 80),Z1796,(R Z2484 u80 80),Z3661⟩,⟨(R (R (R Z668 u69 69) u79 79) u93 93),(R u101 Z1937 101),Z2686,Z3952⟩,⟨(R Z1036 u92 92),(R u121 Z2109 121),Z2911,(R Z4049 u127 127)⟩⟩,⟨⟨(R u65 Z70 65),Z1546,Z2368,Z3207⟩,⟨Z474,(R (R Z1839 u44 44) u164 164),Z2588,Z3823⟩,⟨Z782,(R u101 Z1987 101),Z2753,(R Z3972 u79 79)⟩,⟨(R u85 Z1104 85),Z2168,(R u121 Z2933 121),Z4095⟩⟩,⟨⟨Z151,Z1723,Z2386,Z3319⟩,⟨Z499,Z1867,Z2641,Z3911⟩,⟨Z920,Z2031,Z2797,Z4003⟩,⟨(R Z1203 u32 32),Z2250,(R u60 (R u57 Z2949 57) 60),Z4114⟩⟩,⟨⟨Z182,Z1755,(R (R Z2432 u79 79) u127 127),Z3501⟩,⟨Z525,(R u101 Z1896 101),Z2659,Z3932⟩,⟨(R u91 Z971 91),Z2057,(R (R Z2856 u87 87) u127 127),Z4029⟩,⟨(R u121 (R u91 Z1277 91) 121),(R u101 Z2307 101),(R u60 (R u57 Z3000 57) 60),(R Z4132 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4137,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1313 u154 154),Z2329,(R u57 Z3013 57)⟩,⟨Z187,Z1765,Z2444,Z3524⟩,⟨(R (R Z587 u44 44) u140 140),(R u37 Z1906 37),(R u60 Z2664 60),Z3938⟩,⟨Z990,Z2064,Z2875,Z4037⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4159,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1519,Z2349,(R (R Z3180 u64 64) u190 190)⟩,⟨(R u1 Z414 1),Z1808,(R u57 Z2490 57),Z3670⟩,⟨(R Z693 u142 142),(R u37 Z1959 37),(R Z2698 u124 124),Z3957⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R Z2138 u44 44) u170 170),(R u57 Z2920 57),Z4083⟩⟩,⟨⟨(R u1 Z102 1),(R u96 (R (R Z1658 u80 80) u92 92) 96),Z2373,(R (R (R Z3233 u31 31) u64 64) u191 191)⟩,⟨Z479,Z1848,Z2593,Z3895⟩,⟨Z792,(R u101 Z1998 101),Z2768,(R Z3979 u79 79)⟩,⟨(R u85 Z1111 85),(R (R Z2193 u44 44) u171 171),(R u121 Z2938 121),(R Z4102 u127 127)⟩⟩,⟨⟨Z160,Z1729,Z2391,Z3327⟩,⟨Z504,(R u37 Z1874 37),Z2647,Z3918⟩,⟨Z925,Z2044,Z2811,(R Z4015 u127 127)⟩,⟨(R u96 Z1223 96),Z2258,(R u57 Z2954 57),Z4119⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4143,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1338 u92 92),Z2335,(R u60 (R u28 Z3061 28) 60)⟩,⟨Z287,Z1774,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3613⟩,⟨(R (R (R Z614 u75 75) u80 80) u92 92),(R u37 Z1911 37),Z2674,Z3943⟩,⟨(R Z1012 u148 148),(R u57 Z2076 57),(R (R Z2885 u64 64) u184 184),Z4041⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4164 u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u96 Z1539 96),Z2358,Z3187⟩,⟨(R Z455 u75 75),Z1814,Z2541,Z3746⟩,⟨(R Z718 u80 80),(R u37 Z1970 37),(R u37 (R u21 Z2716 21) 37),(R Z3963 u79 79)⟩,⟨(R u21 Z1077 21),Z2147,(R u57 Z2924 57),Z4087⟩⟩,⟨⟨(R u65 Z118 65),(R u37 (R u1 Z1677 1) 37),Z2377,Z3304⟩,⟨Z489,Z1854,(R Z2615 u179 179),Z3900⟩,⟨(R u21 (R u1 Z847 1) 21),Z2017,Z2777,Z3989⟩,⟨(R u21 Z1133 21),Z2201,(R u121 Z2942 121),Z4106⟩⟩,⟨⟨Z173,Z1737,Z2398,Z3420⟩,⟨Z508,(R u37 (R Z1888 u5 5) 37),Z2651,Z3923⟩,⟨(R Z930 u81 81),Z2049,Z2815,Z4022⟩,⟨(R u96 Z1228 96),Z2267,(R u121 Z2978 121),Z4124⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4148,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u60 (R u28 Z1409 28) 60),Z2341,(R u57 Z3112 57)⟩,⟨Z300,Z1787,Z2478,Z3644⟩,⟨(R Z643 u5 5),(R u101 Z1934 101),Z2680,Z3949⟩,⟨Z1027,(R u121 Z2100 121),Z2908,Z4045⟩⟩,⟨⟨(R u65 Z67 65),Z1543,Z2365,Z3204⟩,⟨Z469,Z1821,(R Z2565 u178 178),Z3816⟩,⟨(R (R Z748 u31 31) u143 143),(R Z1983 u167 167),(R u101 (R u85 Z2742 85) 101),(R Z3969 u79 79)⟩,⟨(R u21 Z1083 21),Z2165,(R u121 Z2930 121),Z4092⟩⟩,⟨⟨Z141,(R u101 (R u65 Z1703 65) 101),Z2382,(R (R Z3311 u124 124) u127 127)⟩,⟨Z496,Z1860,Z2627,Z3907⟩,⟨Z901,Z2028,Z2792,Z3997⟩,⟨Z1194,(R Z2220 u75 75),Z2946,Z4110⟩⟩,⟨⟨Z178,Z1752,Z2402,Z3449⟩,⟨Z516,(R u101 Z1892 101),(R u60 Z2655 60),Z3929⟩,⟨Z936,Z2054,Z2829,Z4026⟩,⟨(R Z1256 u27 27),Z2276,(R u121 Z2982 121),Z4128⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4153 u127 127),Z35,Z35⟩,Z1500,Z2345,(R (R Z3155 u93 93) u127 127)⟩,⟨(R Z404 u80 80),Z1797,(R Z2485 u80 80),Z3663⟩,⟨(R (R (R Z670 u69 69) u79 79) u93 93),(R u101 Z1938 101),Z2689,Z3953⟩,⟨(R Z1037 u92 92),Z2112,(R u57 Z2915 57),Z4079⟩⟩,⟨⟨(R u65 Z71 65),(R Z1551 u93 93),Z2369,Z3208⟩,⟨Z475,(R (R Z1842 u44 44) u164 164),Z2589,Z3825⟩,⟨Z784,(R u101 Z1988 101),Z2764,(R Z3973 u79 79)⟩,⟨(R u85 Z1106 85),Z2169,(R u121 Z2934 121),Z4096⟩⟩,⟨⟨Z154,Z1724,Z2387,Z3321⟩,⟨Z500,Z1868,Z2642,Z3913⟩,⟨Z921,Z2034,Z2802,Z4005⟩,⟨(R u96 Z1219 96),Z2251,(R u60 (R u57 Z2950 57) 60),Z4115⟩⟩,⟨⟨Z183,Z1758,(R (R Z2434 u79 79) u127 127),Z3505⟩,⟨Z530,(R u101 Z1898 101),Z2660,Z3933⟩,⟨Z972,Z2058,(R (R Z2858 u87 87) u127 127),Z4030⟩,⟨Z1288,(R u101 Z2311 101),(R u60 (R u57 Z3001 57) 60),Z4133⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

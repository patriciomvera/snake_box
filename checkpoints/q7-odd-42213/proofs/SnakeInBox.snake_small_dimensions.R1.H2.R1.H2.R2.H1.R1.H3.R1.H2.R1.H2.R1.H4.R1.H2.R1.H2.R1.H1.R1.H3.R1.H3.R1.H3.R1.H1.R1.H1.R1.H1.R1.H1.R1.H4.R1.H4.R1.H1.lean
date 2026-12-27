import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s2720090 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 9076626847213796245654) (lf 9445746397716005126304) (lf 141838207991812)) (node (lf 10403094675) (lf 17114325179) (lf 8523833435) (lf 10403094675)) (node (lf 12550627475) (lf 14027448519) (lf 3277079) (lf 12550627475)) (node (lf 3288719399) (lf 15101272217) (lf 117657408552976) (lf 3288719399))) (node (node (lf 1105927) (lf 4228341811) (lf 892973) (lf 1105927)) (node (lf 117110136283283) (lf 7121298999747529801888) (lf 68726725247036) (lf 117110136283283)) (node (lf 12953329809) (lf 15101206733) (lf 3309867) (lf 12953329809)) (node (lf 16040452239) (lf 12839492374438441861196) (lf 1736788) (lf 16040452239))) (node (node (lf 84122371432583) (lf 11658900734477227950124) (lf 7449976913) (lf 84122371432583)) (node (lf 10256632912558071889926) (lf 1468220762757849094) (lf 9445881521099733975230) (lf 10256632912558071889926)) (node (lf 12282355879) (lf 50583239802900) (lf 3211591) (lf 12282355879)) (node (lf 3959873587) (lf 69825498701911) (lf 139650191573046) (lf 3959873587))) (node (node (lf 9731956871) (lf 69823216705591) (lf 2023635) (lf 9731956871)) (node (lf 14429905047) (lf 7315529805) (lf 3252619) (lf 14429905047)) (node (lf 4094009381) (lf 51682885550102) (lf 3244383) (lf 4094009381)) (node (lf 9002857885867424759972) (lf 14967070935) (lf 9002857885867424759972) (lf 9002857885867424759972)))) (node (node (node (lf 1089541) (lf 12416639157) (lf 884804) (lf 1089541)) (node (lf 29138736029715) (lf 17114325167) (lf 17114833147) (lf 29138736029715)) (node (lf 999887088542466190) (lf 13893165199) (lf 3244321) (lf 999887088542466190)) (node (lf 3154436111) (lf 8255168603) (lf 1245208) (lf 3154436111))) (node (node (lf 2617434119) (lf 12819325083) (lf 8389500973) (lf 2617434119)) (node (lf 117110136283269) (lf 9445602264933327044768) (lf 9445872513899808129212) (lf 117110136283269)) (node (lf 123705863905425) (lf 5839167571) (lf 3309875) (lf 123705863905425)) (node (lf 4362477613) (lf 139103053766869) (lf 2080894) (lf 4362477613))) (node (node (lf 1122439) (lf 106115557138605) (lf 7382859824) (lf 1122439)) (node (lf 118207768879251) (lf 972891882010476680) (lf 141304359002337) (lf 118207768879251)) (node (lf 1515687) (lf 9003002018649834406084) (lf 3195211) (lf 1515687)) (node (lf 12550840499) (lf 12913153249393756520526) (lf 138551351017536) (lf 12550840499))) (node (node (lf 26940249612297) (lf 11732696719070832541742) (lf 1728691) (lf 26940249612297)) (node (lf 17593863946260) (lf 14832771277) (lf 3350935) (lf 17593863946260)) (node (lf 7315365933) (lf 9076770979996205891734) (lf 3285391) (lf 7315365933)) (node (lf 1499191) (lf 1843297) (lf 1499191) (lf 1499191)))) (node (node (node (lf 2483200005) (lf 12416639129) (lf 7449665575) (lf 2483200005)) (node (lf 46730922074117) (lf 35738221944865) (lf 17114816699) (lf 46730922074117)) (node (lf 35736342700049) (lf 6510223439) (lf 3211559) (lf 35736342700049)) (node (lf 4058562945784431820814) (lf 53332555817045) (lf 116558433779736) (lf 4058562945784431820814))) (node (node (lf 11208302727) (lf 68723839311931) (lf 1040495) (lf 11208302727)) (node (lf 1237015) (lf 46734412128261) (lf 69827243663423) (lf 1237015)) (node (lf 3557072901) (lf 5839151123) (lf 3309885) (lf 3557072901)) (node (lf 11879702673) (lf 139103053717709) (lf 123157382692916) (lf 11879702673))) (node (node (lf 10268778629) (lf 864795044787683500) (lf 1007667) (lf 10268778629)) (node (lf 100615582834823) (lf 181425459019852) (lf 141304291885280) (lf 100615582834823)) (node (lf 483375) (lf 9003002018649834291348) (lf 3342667) (lf 483375)) (node (lf 1482805) (lf 15101321435) (lf 138552693194836) (lf 1482805))) (node (node (lf 7674638256168252850316) (lf 106115691372719) (lf 16443416757) (lf 7674638256168252850316)) (node (lf 6789122479188201341064) (lf 5436465223) (lf 3326217) (lf 6789122479188201341064)) (node (lf 11879686285) (lf 14564384981) (lf 3277179) (lf 11879686285)) (node (lf 34088551858214) (lf 53332555735073) (lf 34088551858214) (lf 34088551858214)))) (node (node (node (lf 11074084997) (lf 12953526425) (lf 7382548518) (lf 11074084997)) (node (lf 10182981044251920580612) (lf 35738289045536) (lf 68726792364093) (lf 10182981044251920580612)) (node (lf 1297071879269580816) (lf 6510223377) (lf 3162411) (lf 1297071879269580816)) (node (lf 12819226791) (lf 68725987057749) (lf 139648178307096) (lf 12819226791))) (node (node (lf 13355901063) (lf 68723839311917) (lf 8523735087) (lf 13355901063)) (node (lf 47830433718279) (lf 14295801989) (lf 69827176415294) (lf 47830433718279)) (node (lf 1368103) (lf 14430134419) (lf 3309887) (lf 1368103)) (node (lf 1466419) (lf 1826911) (lf 116560447045686) (lf 1466419))) (node (node (lf 1207006482650996740) (lf 69823350956091) (lf 2056437) (lf 1207006482650996740)) (node (lf 14429642899) (lf 14631420108) (lf 3162371) (lf 14429642899)) (node (lf 12483674284) (lf 52232641372183) (lf 3244381) (lf 12483674284)) (node (lf 32988906012692) (lf 140202833862863) (lf 139652339056726) (lf 32988906012692))) (node (node (lf 3422724115) (lf 140200686117039) (lf 2056315) (lf 3422724115)) (node (lf 7969822190145161576584) (lf 7449731143) (lf 3277077) (lf 7969822190145161576584)) (node (lf 15906218149) (lf 14564384921) (lf 1179664) (lf 15906218149)) (node (lf 105015642742935) (lf 53332488618016) (lf 105015642742935) (lf 105015642742935))))) (node (node (node (node (lf 1106053) (lf 9076653869361651826838) (lf 9445746397715736690848) (lf 1106053)) (node (lf 10403111059) (lf 12819292335) (lf 8523833403) (lf 10403111059)) (node (lf 119859250946194) (lf 14966989007) (lf 3326231) (lf 119859250946194)) (node (lf 4228259887) (lf 6376104027) (lf 123154966773776) (lf 4228259887))) (node (node (lf 1543577607) (lf 4228341787) (lf 8389501005) (lf 1543577607)) (node (lf 99516071190661) (lf 9445602264933595545776) (lf 9445872513900345131228) (lf 99516071190661)) (node (lf 15100813457) (lf 14027432081) (lf 3326251) (lf 15100813457)) (node (lf 1450033) (lf 12839492372788973043788) (lf 1753174) (lf 1450033))) (node (node (lf 9731907719) (lf 106115557187765) (lf 7449747505) (lf 9731907719)) (node (lf 10256777027746147745798) (lf 14430101703) (lf 9445881521099197104318) (lf 10256777027746147745798)) (node (lf 11745419399) (lf 46734747664404) (lf 3227975) (lf 11745419399)) (node (lf 3691405331) (lf 69825498701903) (lf 116561118134336) (lf 3691405331))) (node (node (lf 11745239183) (lf 69823216672815) (lf 2023603) (lf 11745239183)) (node (lf 118209782145159) (lf 6241755205) (lf 3260675) (lf 118209782145159)) (node (lf 3020201997) (lf 9076798002144061571270) (lf 3293535) (lf 3020201997)) (node (lf 9002857885867424759956) (lf 140202699579599) (lf 9002857885867424759956) (lf 9002857885867424759956)))) (node (node (node (lf 1409359877) (lf 101717107974297) (lf 884772) (lf 1409359877)) (node (lf 46730922074131) (lf 1581121) (lf 16980599003) (lf 46730922074131)) (node (lf 999903581619568790) (lf 16040845519) (lf 3178789) (lf 999903581619568790)) (node (lf 7449468967) (lf 4501428942933745877018) (lf 98966247473176) (lf 7449468967))) (node (node (lf 4764917767) (lf 9224227824150620029082) (lf 16913375404) (lf 4764917767)) (node (lf 810731505810817156) (lf 9445602263833815416992) (lf 9335178535360133824700) (lf 810731505810817156)) (node (lf 123708011454617) (lf 6107603027) (lf 3326259) (lf 123708011454617)) (node (lf 4362477585) (lf 123709890928845) (lf 100067638165556) (lf 4362477585))) (node (node (lf 84122371432581) (lf 139101174472885) (lf 7382630448) (lf 84122371432581)) (node (lf 10268893319) (lf 647245) (lf 141304359002305) (lf 10268893319)) (node (lf 1351817) (lf 8117540287063797563540) (lf 3244363) (lf 1351817)) (node (lf 12148170899) (lf 12913288357932669026382) (lf 139650862661696) (lf 12148170899))) (node (node (lf 2951695233922430500872) (lf 106115691405495) (lf 1126035163149123762) (lf 2951695233922430500872)) (node (lf 13745371906056) (lf 15906480325) (lf 3178761) (lf 13745371906056)) (node (lf 3984766962290204639244) (lf 9076798002144061472918) (lf 3252619) (lf 3984766962290204639244)) (node (lf 34638307680295) (lf 53332690051153) (lf 34638307680295) (lf 34638307680295)))) (node (node (node (lf 4630683653) (lf 12953526453) (lf 901190) (lf 4630683653)) (node (lf 46732801155093) (lf 35738289143856) (lf 2072701) (lf 46732801155093)) (node (lf 53328528744465) (lf 53331750412305) (lf 3227943) (lf 53328528744465)) (node (lf 11879702695) (lf 68725987057755) (lf 117657945423896) (lf 11879702695))) (node (node (lf 13355786375) (lf 68723570860085) (lf 909391) (lf 13355786375)) (node (lf 30238247673875) (lf 5704818693) (lf 69827243532351) (lf 30238247673875)) (node (lf 1315079681447600132) (lf 14430150867) (lf 3211583) (lf 1315079681447600132)) (node (lf 12953460909) (lf 1008927827197329612) (lf 138550545711156) (lf 12953460909))) (node (node (lf 10268844169) (lf 1135012671898730668) (lf 679987) (lf 10268844169)) (node (lf 118207768879239) (lf 1695949) (lf 141304291885248) (lf 118207768879239)) (node (lf 163831125229612) (lf 1761367) (lf 3211601) (lf 163831125229612)) (node (lf 33538661834789) (lf 123710025162959) (lf 139652204838996) (lf 33538661834789))) (node (node (lf 7674638256168252850312) (lf 12953575607) (lf 17114783959) (lf 7674638256168252850312)) (node (lf 7969714099905612644488) (lf 6376005711) (lf 3244301) (lf 7969714099905612644488)) (node (lf 15906250925) (lf 119311441764505) (lf 3309947) (lf 15906250925)) (node (lf 34088551858198) (lf 53332622934096) (lf 34088551858198) (lf 34088551858198)))) (node (node (node (lf 10000375941) (lf 864792845495992472) (lf 1941613) (lf 10000375941)) (node (lf 10182981059645083369476) (lf 35738154827808) (lf 68727664902236) (lf 10182981059645083369476)) (node (lf 10805780625) (lf 12396644407632502292496) (lf 3195179) (lf 10805780625)) (node (lf 16040452263) (lf 68725987057741) (lf 1474612) (lf 16040452263))) (node (node (lf 7305658333200028598407) (lf 68723570810925) (lf 8523735119) (lf 7305658333200028598407)) (node (lf 47832447000599) (lf 1630279) (lf 69826371108926) (lf 47832447000599)) (node (lf 3691372583) (lf 1744981) (lf 3326271) (lf 3691372583)) (node (lf 3691421747) (lf 53332690034775) (lf 117659958689846) (lf 3691421747))) (node (node (lf 95117487743109) (lf 35738356211759) (lf 2007251) (lf 95117487743109)) (node (lf 118209782145171) (lf 1679437) (lf 3187075) (lf 118209782145171)) (node (lf 3288703013) (lf 51682885648454) (lf 3277149) (lf 3288703013)) (node (lf 29140413874196) (lf 15101321423) (lf 138553498501216) (lf 29140413874196))) (node (node (lf 3422740499) (lf 17114341567) (lf 8523849851) (lf 3422740499)) (node (lf 7969822190145161560200) (lf 5302181903) (lf 3326229) (lf 7969822190145161560200)) (node (lf 12684992653) (lf 15101272277) (lf 100065222246416) (lf 12684992653)) (node (lf 7010591510958326464662) (lf 9445746397716005191888) (lf 7010591510958326464662) (lf 7010591510958326464662))))) (node (node (node (node (lf 1204359) (lf 9076653868811560468630) (lf 9445746396616225063072) (lf 1204359)) (node (lf 7748434236364146507923) (lf 140200551833775) (lf 8255135803) (lf 7748434236364146507923)) (node (lf 10805797015) (lf 16040730831) (lf 3293467) (lf 10805797015)) (node (lf 7449485359) (lf 8255152219) (lf 138548129792016) (lf 7449485359))) (node (node (lf 2617319431) (lf 8254906427) (lf 8389500973) (lf 2617319431)) (node (lf 117108257235077) (lf 9445602264933595545760) (lf 9445872513900345131196) (lf 117108257235077)) (node (lf 15101075617) (lf 15101206673) (lf 3178801) (lf 15101075617)) (node (lf 4362477615) (lf 123709890978005) (lf 1835104) (lf 4362477615))) (node (node (lf 10268778631) (lf 139101174472891) (lf 7315529777) (lf 10268778631)) (node (lf 10268893331) (lf 14430036103) (lf 9445881518900173848766) (lf 10268893331)) (node (lf 12282290311) (lf 50583239688212) (lf 3293511) (lf 12282290311)) (node (lf 11289668611578937106450) (lf 69825364451415) (lf 117660629778496) (lf 11289668611578937106450))) (node (node (lf 11745222791) (lf 11732417495893935570990) (lf 2056403) (lf 11745222791)) (node (lf 1253401) (lf 7315497029) (lf 3293443) (lf 1253401)) (node (lf 7315234853) (lf 8191327264458147414166) (lf 3318163) (lf 7315234853)) (node (lf 9002839869819446395028) (lf 14967038159) (lf 9002839869819446395028) (lf 9002839869819446395028)))) (node (node (node (lf 2483101701) (lf 12953526455) (lf 557092) (lf 2483101701)) (node (lf 46732801122323) (lf 35738356260897) (lf 16980598971) (lf 46732801122323)) (node (lf 999903581619536014) (lf 16040714383) (lf 3227941) (lf 999903581619536014)) (node (lf 4228243471) (lf 9224371956933029675162) (lf 100065759117336) (lf 4228243471))) (node (node (lf 4765048839) (lf 1548349) (lf 15906472108) (lf 4765048839)) (node (lf 954846693886673028) (lf 1613893) (lf 9445872510601273245884) (lf 954846693886673028)) (node (lf 1351717) (lf 5704933395) (lf 3178813) (lf 1351717)) (node (lf 11215908654132681342992) (lf 139103322218709) (lf 105565196386356) (lf 11215908654132681342992))) (node (node (lf 9731907717) (lf 139101174472877) (lf 7248412720) (lf 9731907717)) (node (lf 12282175639) (lf 745549) (lf 141304358772929) (lf 12282175639)) (node (lf 828759099600830600) (lf 9003002018649834406036) (lf 3260747) (lf 828759099600830600)) (node (lf 12550856883) (lf 123710025195735) (lf 117661971955796) (lf 12550856883))) (node (node (lf 6493974569610265067656) (lf 12953575611) (lf 16980549845) (lf 6493974569610265067656)) (node (lf 17593863946248) (lf 15906611405) (lf 3227913) (lf 17593863946248)) (node (lf 11879686309) (lf 9076798001593970114710) (lf 3187075) (lf 11879686309)) (node (lf 34638307680279) (lf 53332690051105) (lf 34638307680279) (lf 34638307680279)))) (node (node (node (lf 4630814725) (lf 106115288703129) (lf 901158) (lf 4630814725)) (node (lf 46732801122309) (lf 35738289143840) (lf 68727732019293) (lf 46732801122309)) (node (lf 53330676293657) (lf 6510223437) (lf 3309863) (lf 53330676293657)) (node (lf 12819243183) (lf 68725718605909) (lf 123155503644696) (lf 12819243183))) (node (node (lf 11208351879) (lf 35738221977645) (lf 909359) (lf 11208351879)) (node (lf 47830433718291) (lf 1459212463857246212) (lf 69827176546398) (lf 47830433718291)) (node (lf 12148121765) (lf 14295916691) (lf 3244351) (lf 12148121765)) (node (lf 11879686289) (lf 1135030266232520908) (lf 139650057355316) (lf 11879686289))) (node (node (lf 1187977) (lf 1564735) (lf 8187953202) (lf 1187977)) (node (lf 118209782161559) (lf 1794253) (lf 141304291655872) (lf 118209782161559)) (node (lf 1433773) (lf 52232641470535) (lf 3342673) (lf 1433773)) (node (lf 33538661720085) (lf 140202833862871) (lf 123159664394326) (lf 33538661720085))) (node (node (lf 7674638256168252833928) (lf 140200686117047) (lf 17114783927) (lf 7674638256168252833928)) (node (lf 7969822190145161576596) (lf 7449747535) (lf 3178773) (lf 7969822190145161576596)) (node (lf 12684992677) (lf 15101272279) (lf 3342715) (lf 12684992677)) (node (lf 30239925518358) (lf 53332622934048) (lf 30239925518358) (lf 30239925518358)))) (node (node (node (lf 11074183301) (lf 4228358203) (lf 1024109) (lf 11074183301)) (node (lf 99516071190675) (lf 106115691421873) (lf 68727664902204) (lf 99516071190675)) (node (lf 12953329817) (lf 15101206735) (lf 3244331) (lf 12953329817)) (node (lf 12819226767) (lf 68725718556749) (lf 1490998) (lf 12819226767))) (node (node (lf 1188959098322862084) (lf 11658630518499585720364) (lf 8523735087) (lf 1188959098322862084)) (node (lf 47832446984211) (lf 5839118407) (lf 9445881521099734106334) (lf 47832446984211)) (node (lf 3691307015) (lf 51132995510293) (lf 3350935) (lf 3691307015)) (node (lf 3959857203) (lf 69825498701915) (lf 123157516910646) (lf 3959857203))) (node (node (lf 112711552868493) (lf 69823350956087) (lf 2007219) (lf 112711552868493)) (node (lf 12282159239) (lf 5436448837) (lf 3195139) (lf 12282159239)) (node (lf 4094042157) (lf 51682885648406) (lf 3342685) (lf 4094042157)) (node (lf 32988905898004) (lf 17114603743) (lf 139653010145376) (lf 32988905898004))) (node (node (lf 3025491222364862709779) (lf 12819325111) (lf 8389615707) (lf 3025491222364862709779)) (node (lf 155035032051730) (lf 7449862223) (lf 3211543) (lf 155035032051730)) (node (lf 15906349229) (lf 123709622493337) (lf 105562780467216) (lf 15906349229)) (node (lf 9076653869361651925158) (lf 8302034753247350751392) (lf 9076653869361651925158) (lf 9076653869361651925158))))) (node (node (node (node (lf 9798992004) (lf 106115288719541) (lf 7315431461) (lf 9798992004)) (node (lf 1220629) (lf 17114325175) (lf 13946306041455445753914) (lf 1220629)) (node (lf 12819112087) (lf 16040714439) (lf 3326235) (lf 12819112087)) (node (lf 4228243495) (lf 6376087635) (lf 139647641436176) (lf 4228243495))) (node (node (lf 4764803079) (lf 12819341499) (lf 8389501005) (lf 4764803079)) (node (lf 117110136316053) (lf 9445602264933595480224) (lf 9445872513900345000124) (lf 117110136316053)) (node (lf 106113677861009) (lf 1728595) (lf 3211569) (lf 106113677861009)) (node (lf 35737416605713) (lf 139103322218715) (lf 2064508) (lf 35737416605713))) (node (node (lf 10268778631) (lf 139100906021045) (lf 7382859856) (lf 10268778631)) (node (lf 100615582834835) (lf 1712327) (lf 9408965512754617893054) (lf 100615582834835)) (node (lf 100067236438150) (lf 121510330671253) (lf 3162443) (lf 100067236438150)) (node (lf 12282405043) (lf 69825364418639) (lf 123158187999296) (lf 12282405043))) (node (node (lf 927837190414786694) (lf 11732696719620923932718) (lf 2056371) (lf 927837190414786694)) (node (lf 18143619768341) (lf 7315628109) (lf 3326211) (lf 18143619768341)) (node (lf 4094009357) (lf 9076798002144061571222) (lf 3342687) (lf 4094009357)) (node (lf 9002857885867424645268) (lf 17114587351) (lf 9002857885867424645268) (lf 9002857885867424645268)))) (node (node (node (lf 4630585349) (lf 106115288719513) (lf 7248314404) (lf 4630585349)) (node (lf 29138736029701) (lf 35738356162593) (lf 17114816731) (lf 29138736029701)) (node (lf 1318945) (lf 1712209) (lf 3309861) (lf 1318945)) (node (lf 7449600047) (lf 1810525) (lf 105563317338136) (lf 7449600047))) (node (node (lf 10134560903) (lf 35738222026805) (lf 1957999) (lf 10134560903)) (node (lf 954862087049461892) (lf 5704884293) (lf 2089087) (lf 954862087049461892)) (node (lf 3557138469) (lf 6107619411) (lf 3277117) (lf 3557138469)) (node (lf 12953460911) (lf 139103322218701) (lf 117659824472116) (lf 12953460911))) (node (node (lf 10268778629) (lf 139100905971885) (lf 1007699) (lf 10268778629)) (node (lf 14429659287) (lf 745551) (lf 141304224555201) (lf 14429659287)) (node (lf 385069) (lf 9002984002601856041108) (lf 3293515) (lf 385069)) (node (lf 12282388627) (lf 140202833862875) (lf 123159530176596) (lf 12282388627))) (node (node (lf 7674566190327676371080) (lf 140200686117051) (lf 16980549813) (lf 7674566190327676371080)) (node (lf 17593863929864) (lf 8707854109071898083468) (lf 3293449) (lf 17593863929864)) (node (lf 12685025453) (lf 123709622509781) (lf 3219847) (lf 12685025453)) (node (lf 34638307581975) (lf 53332689952801) (lf 34638307581975) (lf 34638307581975)))) (node (node (node (lf 10000343173) (lf 12416622745) (lf 573478) (lf 10000343173)) (node (lf 10182836929063844724740) (lf 292768064666468384) (lf 68727731888189) (lf 10182836929063844724740)) (node (lf 53330676293649) (lf 53331750395921) (lf 3326247) (lf 53330676293649)) (node (lf 16040468655) (lf 53332555767885) (lf 138548666662936) (lf 16040468655))) (node (node (lf 11208417415) (lf 68723839311925) (lf 8523735119) (lf 11208417415)) (node (lf 30238247673863) (lf 14295867589) (lf 69827176546366) (lf 30238247673863)) (node (lf 12148056197) (lf 14698602707) (lf 3277119) (lf 12148056197)) (node (lf 12953460881) (lf 1135028616763703500) (lf 105565330604086) (lf 12953460881))) (node (node (lf 1253513) (lf 35738356244535) (lf 2023669) (lf 1253513)) (node (lf 12282159251) (lf 1794255) (lf 141304157438144) (lf 12282159251)) (node (lf 1532079) (lf 47834326425623) (lf 3178845) (lf 1532079)) (node (lf 32988906012708) (lf 15101321431) (lf 138552827412566) (lf 32988906012708))) (node (node (lf 1543675923) (lf 12953575599) (lf 16577650871) (lf 1543675923)) (node (lf 7969822186296669536392) (lf 6375989319) (lf 3227925) (lf 7969822186296669536392)) (node (lf 11611185293) (lf 123709622509721) (lf 83572547584016) (lf 11611185293)) (node (lf 34088551759894) (lf 53332622835744) (lf 34088551759894) (lf 34088551759894)))) (node (node (node (lf 13221666949) (lf 8254890043) (lf 893005) (lf 13221666949)) (node (lf 117108257235091) (lf 141300197728433) (lf 68727664771132) (lf 117108257235091)) (node (lf 15100813465) (lf 14027448465) (lf 3260715) (lf 15100813465)) (node (lf 16040583343) (lf 12839366271999406669900) (lf 1572928) (lf 16040583343))) (node (node (lf 1188963496369373188) (lf 11658900736126696767532) (lf 16040706222) (lf 1188963496369373188)) (node (lf 47832446984199) (lf 5839052807) (lf 9445881521099734106302) (lf 47832446984199)) (node (lf 1324087980348203014) (lf 50583239802948) (lf 3178821) (lf 1324087980348203014)) (node (lf 3557187603) (lf 53332690001999) (lf 138550679928886) (lf 3557187603))) (node (node (lf 112161729912964) (lf 69823350956079) (lf 2056439) (lf 112161729912964)) (node (lf 14429642887) (lf 6241787981) (lf 3227907) (lf 14429642887)) (node (lf 7315267629) (lf 47834259308566) (lf 3211615) (lf 7315267629)) (node (lf 6936804533563976614036) (lf 140202699612375) (lf 139654889193596) (lf 6936804533563976614036))) (node (node (lf 10134659219) (lf 140200551866551) (lf 8389615675) (lf 10134659219)) (node (lf 155037179789339) (lf 7449731087) (lf 3227927) (lf 155037179789339)) (node (lf 15906218125) (lf 14564368537) (lf 116557896908816) (lf 15906218125)) (node (lf 9076653869361651925142) (lf 9445746397716005191840) (lf 9076653869361651925142) (lf 9076653869361651925142))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x178615e83bf06b5 0x7ee0fd84630405 0x77e0ef845d03cd 0x12e2101c1c703fd) (w 0xca41ae445d88f6 0x9bc13c81588bc7 0x179622784b884df 0x12a625684590951)) (q (w 0x6ec256c09303b1 0x11cc1f183628bcf 0x17ae0d080668bd3 0x12da2f6c0bb01d1) (w 0x119425e45ef8862 0x11440f945f188c2 0xd4422d834a8be7 0xd460dd81f28697))) (q (q (w 0x17d623684890945 0xd9a2fbc3290681 0x17ee06785f988e6 0x3142fec0cb000d) (w 0xd94230836a8bff 0x18061e982c306cb 0x180e05482b9069d 0x18162ed81250b91)) (q (w 0x562303c11f01f1 0x3e2136c26d04ee 0x182610c8277823a 0x182e24484cb094d) (w 0x1522306c32906b5 0x1224253460f8ade 0x92c237860a8c23 0x47c30485c68c27)))) (q (q (q (w 0x9cc2e0460981f2 0xa1c0fd461584f6 0x11d414381fe8c2f 0x186e1bf85c28c33) (w 0x187610c82110b6d 0x18742c6820d0b1d 0x172c30c85b68c3f 0x188e23d84b48c43)) (q (w 0x12d2312c1bb03b5 0x18a61ad8627889e 0x18ae10b82130b1d 0x171a316c2b70691) (w 0x11ec25b462f8702 0x18ce24484a48c63 0xdaa31ac1c70c31 0xdae23983e7058a))) (q (q (w 0x12e231bc2c506c9 0x18ee23d863984ba 0x8aa308c4c90c21 0x29c2d0463d891a) (w 0x118c0f1463f8b36 0x190e0d981588c83 0x6260c6818903e1 0x16920c6c2b70695)) (q (w 0x8642d646458702 0x10c42254647842e 0x14842b2854e8c93 0x802325c15305a2) (w 0x72c0f1464d828a 0xbfc314464f8142 0xb1400342fb85f6 0x47413d82a885ff))))) (q (q (q (q (w 0x54c27485228c53 0x194623a81fe8a47 0x9cc329c14503f5 0x195e13d810c8cab) (w 0x92c09a826f0545 0x196e24681588cb3 0x16ba2fdc3e70bf5 0x15ac27f45af842e)) (q (w 0x197621884ba89ff 0x197e10b82110b55 0x140a330c2110b39 0x562281c0c109d2) (w 0x34312466382da 0x199e12e82988ccb 0x562334c14103f5 0x9cc0ff427f84fe))) (q (q (w 0x19b61eb83648cd7 0x802337c4810971 0xe32338c46108d2 0x114c1a146738916) (w 0x148629081528ceb 0x195a33bc4310825 0x130232bc12507ba 0x11dc100467988b2)) (q (w 0x19f61c7849e8cf7 0x12f233fc47b093d 0x15ac26f46818912 0x1a16000851d0d07) (w 0x91e123824f02b1 0xb4400086830a95 0x1a1e0dd81d68d07 0x7c2344c3c106b5)))) (q (q (q (w 0x13a4273468b8376 0x9f40ba815889cf 0x71c10181e503c6 0x1a360e6815889d3) (w 0x562347c47b0935 0x109424e46918922 0x1a5618c83f68d27 0x137e27084df0001)) (q (w 0x3a2270c237093d 0xb9424d46978162 0x1a6e0d182988d33 0x189234ec1c703c1) (w 0x1a140a9469f8126 0x1a8622881d88d0b 0x1a8e27082370126 0x126a28ec51d02a5))) (q (q (w 0xb42352c341089e 0x90c0ac454b8a96 0xcfc227849e8d4f 0x1aae0ba81e28d53) (w 0x166a356c09303b5 0x114431c46af8126 0x1ac608a859e8c73 0x2359c4510971)) (q (w 0x183226cc4db09b2 0x21c07444db8782 0x1ade24484be8d6b 0x126a35cc1bb03e9) (w 0xa1c26346bb883a 0x1afe04780ee8d7b 0x1b060ec8451093d 0x1b0e19a81cf08d5)))))) (q (q (q (q (q (w 0x1272362c33306cd 0x157a363c4250476 0x3ea307c2d10c1e 0x92435346c980ae) (w 0x5d60ba82528d4f 0x782365c3d707f9 0x5cc252846702da 0x18e03180728d9b)) (q (w 0x1882367c4310969 0x4b40ef46218162 0xede1db83fa8da3 0x1b4e21d843d0c95) (w 0x101236ac4310829 0x1b661d786d78642 0x127236dc3d70805 0x5c07a46dd883a))) (q (q (w 0x89c0ba46df81f2 0xaa20bac1e503c6 0x9d40fe41938326 0xdbc36246e188ea) (w 0x5c00c81de8d8b 0x198e0ca86628033 0xaac0f181e70392 0x139e273800083cf)) (q (w 0x7f2371c3cd06c9 0x9fa0c9c2710326 0x66c0fe427f850a 0x122414284bf0dcb) (w 0x664100428588ea 0x5640ccc1c70406 0x792373c45f091a 0xf542fc46ab8d56)))) (q (q (q (w 0x4e412a81fa8bf3 0x10c422446e98976 0x1b4611686d08dd7 0x12aa376c27f0405) (w 0x13a2377c41b08f2 0x11d437644e98332 0x9d423a82028ddb 0x71c14282468de3)) (q (w 0xc401a806c850b 0x1b60cb8690806b 0x1bce126824502b1 0x65e37981970d6d) (w 0x186237ac27303f5 0xa9237bc1c7019a 0x13120f3c24b03ce 0x17aa261c4c308be))) (q (q (w 0xdd430044c5861a 0x180610386f08bd7 0x1952105c20b0ded 0x37c1b5465581ba) (w 0x1b3612786cc86d7 0xbea310c0bb0c41 0xa7c0cb42fb878e 0xa7e2728000832f)) (q (w 0x226ec4dd0001 0x14640a9400189c6 0x139628d815289c7 0x7120a9c51f02a5) (w 0x14ac0e245198a52 0x146e2a382d0838b 0xb4228fc54905a1 0x153c16845298a9a))))) (q (q (q (q (w 0xb462a882d08a57 0x121a2a3c571090d 0x15cc24345498aea 0x138e2b684e2890f) (w 0x137228dc56d0a35 0x15bc27244dd8ade 0x147e2b7851e89cb 0x13da276c56b09d9)) (q (w 0x15ac28644f78ad6 0x144e2b585128a1b 0x22a1c56b0a85 0x15a40a940018ad2) (w 0x14a62b4852882a7 0x1412277c56509dd 0x15942a245058aca 0x15362b285628a8b))) (q (q (w 0x14aa14fc565053d 0x14f429d452b8aca 0x141e29e85068a77 0x13c228bc53d0a2d) (w 0x14f427d44f18a7a 0x71629e81c489f7 0x1b3229ec20d0ca9 0xa740cb454f88de)) (q (w 0xa761098658832f 0x154606880c7000d 0x169a2b1c2b9000d 0x6f43424565846e) (w 0x1ba420a4569837e 0x5f4253456b8862 0x78a2b7c42d0adb 0x119c24886ab04a6)))) (q (q (q (w 0x15ce0dd81d88ae3 0xa622bac27f0ca1 0x4dc0f246558356 0x1b3623781c70cb3) (w 0x166a2b8c4590ae1 0x51400346e9846e 0x128a37bc6710de3 0xd24175856f8ade)) (q (w 0xeb423685f50912 0x130c0b7806c8df3 0x9ec15482a50982 0xaa2036c47307ce) (w 0x65e379819704f2 0xa9213cc2710551 0x740f04197832e 0x1bf629f82b48df7))) (q (q (w 0x1bfe196832b0d05 0x78417681790859 0x117c23184a5094e 0x19d633a81d882f3) (w 0x12a425381730cb5 0x196e24484c08953 0x19ba380c0b309bd 0xc54168466f877a)) (q (w 0x70434247038622 0x1c1e00085008e0b 0x2cc384c1c303e5 0x81c070866a8e17) (w 0xfd2335c477038e 0x196a386c391077a 0x114c0f9470f88e6 0x14be0a9852e8e23))))))) (q (q (q (q (q (q (w 0x9ec38742418482 0x13e2389c4cb07ce 0xdc41a644f98002 0x1c5e16185e88e2b) (w 0x12d238cc3b10c59 0x11440f846ef8dde 0x13602680748e37 0x99203ac4cb0cb5)) (q (w 0xa8238ec53b0906 0xfe238fc273040e 0xbf42234721862a 0x1c0605b87008e47) (w 0x102206fc0df0c6d 0xe641fc4637883a 0x1c9e23d86dc8e4b 0x1342296c52d0479))) (q (q (w 0x134615582a104ea 0x14da394c41d0815 0x1152395c26702a6 0x11fc24f472d8382) (w 0x180e23886028e5f 0x1cc60c18185096d 0x1cc2319c4cb0c65 0x1c6e0c181810e36)) (q (w 0x1cce0e3820703c5 0x1cd6199837106cd 0x7da39bc2870cb5 0x128239cc1830302) (w 0xabc204473b82ba 0x8c4397473d884e 0x109c16e84088e7f 0x26e27c809a8e83)))) (q (q (q (w 0x105227cc02b082d 0x1bfa3a1c1850302 0x1d161a08345055e 0x1d1e17b82fd0825) (w 0x1cca3a4c24b0b4d 0x13e2399c46f0496 0x92c34e44f98052 0x103a3a5c20708de)) (q (w 0xe8a207c2e305ce 0x14a426f855b0116 0xccc38a474d8a96 0x96424184b88e2b) (w 0x1d4617384088e9f 0xf0c1fb82f50969 0x1d5612c82948ea7 0xb4224ac49508a9))) (q (q (w 0x57c39d475785ca 0x1d6605480068e77 0xd923adc0e10409 0x12da3aec2bb0772) (w 0x8e4342475f8906 0x1d5611887548ec3 0x7ca134c53704d1 0x9ec26145378c72)) (q (w 0x1d8e15d83648c73 0x1d961e183bd0a55 0xef61e183bd0a95 0xfd23b3c0e10c31) (w 0xc5c1fc47698732 0x1dae1cc85be862f 0x180a3b6c2c305b1 0x11f424d476f8666))))) (q (q (q (q (w 0x1d6605087588ee3 0xd3a29bc25d0a6d 0x1bec0f147738142 0x1dd60cf843e8df7) (w 0xb22387c70f0d02 0x11ec2f74777805e 0x1d9e0e387668ef3 0xfda3bdc7430531)) (q (w 0xb4160477d8e8e 0x96c09d81f08eff 0x1e0e09e81f48f03 0x148428e829f0e02) (w 0xbd417884128f0b 0x11523bec77d05eb 0x69c14d47878372 0x1e260a081fc834f))) (q (q (w 0x1e2e15980910689 0x131c3c6c42f0829 0x12723c7c49f08f2 0x14040604791846e) (w 0xc7420147938002 0x674033479587b6 0x3ea033c10b0212 0x79a085c0510146)) (q (w 0x79e267819d88de 0x65e13a8475032d 0xd9a33ec22d0cf9 0x132c0cb479781aa) (w 0x1e660238006832f 0x46c3cdc0cb01f1 0x131426340418082 0x11c40f144c588ce)))) (q (q (q (w 0x67e0cf86e48f3b 0xd02372c33306d1 0x10dc25a479f8126 0x13040cf86908f43) (w 0xfd2348c27f0986 0xa6a3d1c3930776 0x1c1239dc2390e76 0x7dc0f9870b0276)) (q (w 0xe0c1c383408e0b 0x1e9605d835e870f 0x1e9e1a4801f0699 0x151a3d4c11501d1) (w 0xc941fe454782a6 0x1cb610f872c8f57 0x1eb619983730bf5 0x11523d7c30f07f9))) (q (q (w 0x47407d47b188f6 0x1ed602b80f68f67 0x14e08d805301e1 0xd9a3dbc2370529) (w 0x130201cc3630072 0x18ea3bac4bd0eea 0x11b438c463b8782 0x37a38cc33306e2)) (q (w 0xdd406f47b987ca 0x32c07847bb87ae 0x3cc10a80ae8f7b 0xf3433947bf81f2) (w 0x1f0612e82928ce7 0x7ca349c2390d25 0x1f160dd87c384ba 0xd9a3e3c399067d)))))) (q (q (q (q (q (w 0x11c07c47c9866e 0x1af23e6c0d10f97 0x13242fa46bd88ea 0x47c07a47cf875a) (w 0x1f4e0dc81d88fa3 0xe043eac05701f1 0x11d414382048faf 0x1f6e10481e28fb3)) (q (w 0x1f7604e80a3000d 0x190a26dc2bd09b5 0xca41af4643835e 0x984131864a8fbf) (w 0x105c0c5813e8fc3 0x49403647e38826 0x254273406d899a 0xe6435447e5811a))) (q (q (w 0xe9c19b86728d53 0x40e11481028ce7 0x8a618e832105b1 0x5323f3c0cd03f5) (w 0x7623f4c01d002e 0x8ec24f45698ad2 0x15c1bf80fa8fd7 0x6fc00a87928fdb)) (q (w 0xcf40ec81dd0376 0x18b61d5862c8fdf 0x178c3f283890a91 0x1fc6194845503b2) (w 0xe743f9c1650941 0x1f9414f82d10a42 0x7640eb8095011a 0x11541c482f70fe2)))) (q (q (q (w 0x1fc62f183290fbe 0x1fc411a82370a8d 0x178c19484550712 0x684186843e8a8f) (w 0x8ec3f981d68343 0x7d4016835e861b 0x14ac24347f1817e 0x1fd613887888fe7)) (q (w 0x19623fbc0870bed 0x19323fcc4710152 0xdc43b7464d81c6 0x1fee1bf86028edf) (w 0x1292313c62706b9 0x12aa216c3af085a 0xe3c252c41b045a 0x45c1fc844d0536))) (q (q (w 0x12d23fec1ab0632 0x17da3ffc47b0782 0x11407848018732 0xe04364480381a2) (w 0x201e02b80f0900b 0x1c0a404c3970e41 0x212405c03d09e2 0x6c403140858202)) (q (w 0x40602b80f280c7 0x11520d8c3030809 0xb7c1d143038902 0xbc42278688880b) (w 0xb7c226480d8ea6 0x11e4260480f85ce 0x1b3610486cc9023 0x200a326c4770c99))))) (q (q (q (q (w 0x12242b848038422 0xa76265829c8ae3 0x5e237cc4c90df1 0x11cc387417988ae) (w 0x1a4623a86908e1f 0xb42409c1350e95 0x16da40ac391072e 0x4c40ed481781c2)) (q (w 0x1a0626486809033 0x105239bc4750e6d 0x2ec0754185830a 0x207605a835c9037) (w 0x2d440fc2bd0d05 0xf2a410c5e306b6 0x7d2411c51f0abe 0xcfa412c0bd0386))) (q (q (w 0x1d82413c39d0d32 0xd0419f849f0026 0x136427a80968ec3 0x20ae10b88069053) (w 0x20b6064809d01e9 0x20be1be812b01f5 0x8543fc84690ff5 0x20c60a1814c8ff7)) (q (w 0x1eca419c0c5000d 0x20c40ac414b8296 0x72c00380450c86 0x77c0f282490486) (w 0x1fec10a80a708e2 0x854053837f0296 0x6c60d883fe8297 0x2ec05e80bf1051)))) (q (q (q (w 0x9cc10681fa8493 0x6040c5844a8f67 0xc741ec84008ff7 0x10060e387da863b) (w 0x30a3edc111034d 0x30e0f981f10052 0xce017803306c9 0x102c17284210c95)) (q (w 0xf1425a4831881a 0x17cc25b48358902 0xac61588342906f 0x1cda256c1bd0959) (w 0xb7c1fa48398992 0x2c41ae483b87ee 0x165c10885be907b 0x2106294855a907f))) (q (q (w 0x1f941684405880a 0x21160a081589087 0x117c233848d0402 0xf426c84ea908f) (w 0x212e14f850e9093 0x213628e8513027d 0x11543a283850fe5 0x213e04985a08fe7)) (q (w 0xe7e28d8557073d 0x192c318818b0d15 0x8cc1ce83950fc2 0xbcc223418b8476) (w 0x942428c437096a 0x1a720abc15502ae 0x1dc41448538412 0xefc1dd854a9053)))))))) (q (q (q (q (q (q (q (w 0x15d40a0868c90ab 0x9fc263468d83f6 0x2941bf834a90af 0x8243fc48598572) (w 0x6ec05d81f290b7 0x217e06a820090bb 0x218607c807f01f5 0x1062431c09301d5)) (q (w 0x109432547638ec6 0x144052882e884b 0x219618c844a905f 0x2012433c0a501f5) (w 0x2ec1b04869814e 0x7d422987a490d7 0x21be05e835c90db 0x7e00f8081000d))) (q (q (w 0x14de1e080bb0a6d 0x1e92438c6b303e1 0xd9a388c0bb0e22 0x33430346718ce2) (w 0x21d602b838110e7 0x4ca3f3c2110fcd 0x5a420548778022 0x8d4291487982c2)) (q (w 0x1a8a43dc815045e 0xafc20b46a38732 0x21fe08a829890fb 0x2206099850d0a39) (w 0x782441c0cf06c9 0x12720f0c45708c6 0xacc410446388f6 0x221e12e8778910b)))) (q (q (q (w 0x192a444c3930da5 0xd02445c421083e 0x2243c2488d864e 0xf04435488f811e) (w 0x2246044868290d7 0xff23d0c3c30f41 0xa7a449c3d706de 0x11b438a489589f2)) (q (w 0x225e04986748e2b 0x1b2a44cc2590ebd 0x2ec2f146cb86ea 0x11f41c1849a9137) (w 0x178c07385f6913b 0xfdc1c98702913f 0x2e427348a187ea 0x8cc24e48a3816a))) (q (q (w 0x101c0eb48a588fe 0x22a60ae864a914f 0x22ae11c81a90525 0xe823dbc1150f6d) (w 0xb8c456c5290ab6 0x22c612e8294915f 0x2ec013802510d9 0x3fe11180fe9167)) (q (w 0x139c38581c300fa 0x111a111c2d10a0e 0xb7e211849b05be 0x22d623b80e10d89) (w 0x22de3818423088d 0x22e612f82590a41 0x209a45dc4f90fbd 0x120c2f748278652))))) (q (q (q (q (w 0x22fe17c82d0917b 0x2012460c1390831 0x133431448c3842e 0x231e1c9864a918b) (w 0xc5a464c3bb0c95 0x4f443e43178736 0x61c0c7841490fb 0x233605280f69197)) (q (w 0x1ed2383c7070185 0x4b40a648cf86f2 0x23461bc87d4825b 0x112a469c3790201) (w 0x195246ac2fd05e6 0xac41448d78222 0x20e61ee88389053 0xd7a46cc4c90cb5))) (q (q (w 0x236e45184e7057e 0x23761578751067d 0x22ea46fc38508a9 0x44401e48bb857e) (w 0xe1c2ae83a091c3 0xb8c1af835b1146 0x238e19483410686 0x152a167c2cf0741)) (q (w 0x20ec1fa82f10722 0x239619483f706b6 0xefc42a88150e41 0x2e445184df11ca) (w 0x96c3824721822a 0x239e125859e8e0b 0x171c2db88390b95 0x23ae110851891d3)))) (q (q (q (w 0x1ccc3a5801d0159 0x155c17b851a803b 0xb8c1c383a111c6 0x2b619483410686) (w 0xefc07488a31029 0x155e194834107da 0xb8c15988b30445 0xd041a1881b070e)) (q (w 0x178c19487a505ee 0x11fc24e42238176 0x238e125871e9037 0x1bd62df82070de9) (w 0xfb4476c00f01dd 0xca41a183410aae 0x20dc20881f68aaf 0x23c630c85b491df))) (q (q (w 0x992297c52f047d 0x188c22e821d031e 0xa7c28c48f38cfe 0x11ec41382d091eb) (w 0xfe247bc3c5078e 0x4bc0ee48f9822a 0xe1445f48fb846a 0xa7c45c84b90976)) (q (w 0x24c15988fb1146 0x22fe05c80b505c6 0x3ac074802711c1 0x238627888a306be) (w 0x139c0df87b10159 0x228c1af80eb004e 0xd0417183c705a2 0x24c1a182b3070e)))))) (q (q (q (q (q (w 0x14ec13247b18652 0x115247ec18f05a2 0xbe416884e700f6 0x23fe015862308f6) (w 0x16f2480c8390b19 0x8c440d49038416 0x92c26782aa920b 0x241c46285de920f)) (q (w 0x562462c2150256 0x7fc484c26b04e2 0xbc417c84469217 0xbe424082d0921b) (w 0x14aa487c4bb0972 0x1acc25a88eb05f2 0x87425c46b388a2 0xbc41fb48eb8906))) (q (q (w 0x244e23a82049223 0x152a48ac20f01e9 0xb3a48bc39d072a 0x104422342cf8596) (w 0xe1410f85489233 0xd6c0098828843f 0x152619485e3067e 0xb62414c21503bd)) (q (w 0x203c456491b8916 0x1d2407c8d50706 0x1f203ac47504ea 0x9d4260407d817a) (w 0x3041af48d588ea 0x4168850105ee 0x23404a83290fca 0x171c3a585b08003)))) (q (q (q (w 0x1652280c5db0b7a 0x122446a474b9206 0x132c2da85ab0b5a 0x1152481c5b50b5a) (w 0x2f4384491d8966 0x7ae0f584548e13 0x165248fc0770f25 0x1772490c11d024a)) (q (w 0x7ea3a5c5b10e96 0x82c2d4492381ba 0x96c29049258b3a 0x102c36884a0924f) (w 0x7160e284548da3 0x14b211ec8790479 0x67c42b452d89c6 0x240e48185b29253))) (q (q (w 0x91a480c9010b31 0xb420cfc857033e 0xcfc04582af11b6 0x215e194878b0682) (w 0x24ae2cf81210af1 0x1ca425081610265 0x24be286892d883a 0x1f1c15982af0a96)) (q (w 0xeec42b81d10b2e 0xa92498c329077e 0x71c23a81930d4e 0x163449084cd04f6) (w 0x187c2c785990e96 0x1d1c411419383a2 0x1d2e194833f055e 0x23d428a8151027d))))) (q (q (q (q (w 0x104c20a82bf053e 0x1aec2ed451588aa 0x24ce30a84c3099a 0x10bc49986bb0b91) (w 0x1e2c1a080790a2a 0x1a9a28ac32908aa 0x1452499c2a5035e 0xee43a5838903a2)) (q (w 0x64e49881930b52 0x9ec26689330551 0x163c2cc85951242 0x1aec2d345158c56) (w 0xabc17b88230712 0x64c28a833f0f4a 0x12820c9c3291262 0x24bc42a41d583aa))) (q (q (w 0x2442d987c7055e 0xca42c485570126 0x1fc442145158326 0x1f1c40081bb055e) (w 0x210e19485970b16 0x235415484910c85 0x187c2c68921099a 0x1abc2fb44918b2a)) (q (w 0x1aea248c6150922 0xbdc2d988230712 0xcfc3d28093055e 0xca424885890682) (w 0x124628a81930772 0x14562d6879f0b1d 0x12442da879f0b31 0x64e19481930a2a)))) (q (q (q (w 0x1c09b874903bd 0x47441580c50196 0xabc42a850d125a 0xca4043833f0566) (w 0x17dc0c9821703a2 0x1b4620e86d08923 0x231413d84cd1265 0x39449086d10bb6)) (q (w 0x64c10b84910fee 0x1fde0dd87f08923 0x107439481d51259 0x3343fb85be83ab) (w 0x1f9408e805701e2 0xb4428681d50b66 0xcfc15982af10aa 0xefc24881930652))) (q (q (w 0x64c10c80870776 0xbcc39144918bee 0x1c8e20e889d1046 0xabc39188050bb5) (w 0x12444908329067e 0x17dc043819301ca 0x752248c1930432 0xacc15788550a1a)) (q (w 0x75619487c71002 0x1cf4391450d8b92 0x124624885c90a1a 0x2012286c7f70fc9) (w 0x17742fb8219010e 0x177c2e5811d03aa 0x16920c9c1930922 0x6cc13741d5824a))))))) (q (q (q (q (q (q (w 0x2012248c2a50556 0xa1c346473d8256 0x186423384c08f8f 0x231623a80cd050e) (w 0x186402984c50219 0x11d440180cd050e 0xb2c16683ca898b 0xeec42b85888597)) (q (w 0x67435742cd877e 0x84c04384cb03aa 0x16220cec5890d5e 0x6742fb48038126) (w 0x6762d48193059a 0x78c14e81c90c85 0xa76237824b03be 0x18a424882450c85))) (q (q (w 0xb3610c84cb023a 0xaa20c9c193033a 0x934122826f0c86 0x10b20cec4cb0922) (w 0x153c32184a9091a 0x11bc1258907035e 0xa94135864284df 0x190c13c426b8556)) (q (w 0x91613582450de6 0x64e2cf81930b51 0xb42135c28902b1 0x115c3204279855e) (w 0x16ac049858c854b 0x734082822a8557 0x236a0e6c68d02b2 0xca42c5842d8116)))) (q (q (q (w 0x1246194850c891b 0x1c0407688b309bd 0xaac248858b0116 0x137c05f87388953) (w 0x143612d87090532 0xb422a7c73b0a41 0xb741f788550952 0x12a600983bb077e)) (q (w 0xaac25488f91085 0xcfc2fb83bb077e 0x1cfc2a744a98652 0x1f8a314c50d0a9f) (w 0x10a4250464189f2 0xa342908455090e 0x70c384825b04ae 0x215429584f7012e))) (q (q (w 0x210e00983bb077e 0x153c14d81830529 0x16ac2df8907846e 0x14342a785b2925b) (w 0xcfc009892d0922 0x1e3a286c5f70652 0xa1c30b86e90272 0x153e23a85b3019a)) (q (w 0x14342a789070b4d 0xfbc42a82d10a56 0xeec1df83b905ba 0x210a2a7c329067e) (w 0x8dc25046e98922 0x24b62d585bf0f1f 0x209c250828d0be5 0x4c2d98249051b))))) (q (q (q (q (w 0x17ce194833f05ca 0x64c1f4828b09ad 0x139c013835e925f 0x45404588a301da) (w 0x210c31449318652 0x24c42cb858d1267 0xefc42a82d10a56 0xca419f80130776)) (q (w 0xa1c33c86aa926b 0x24d40e384750d22 0xcfc04383b9055e 0x24bc0c985f70652) (w 0x21c368467983a2 0x169a49bc5bf0bee 0xca419f80130c52 0x14ac49b88430bee))) (q (q (w 0xcfc1dd83bf10aa 0x7440c985f70652 0xa32314c67901ca 0xa36194833f05ca) (w 0xca419f82af0c51 0x75a105c6790416 0x1074496462988a2 0xb4433cc6e90b7e)) (q (w 0xca419f83bb077e 0x95c2a346e981ca 0x14c058835104b6 0x1fdc0dd878f0b0a) (w 0x1ba4172892d0be6 0x12a42a783f9022e 0xcfc2fb820b010e 0x165a2a3c1930652)))) (q (q (q (w 0x1236498848d09c2 0xb7441388f90b2d 0x130423c848d05a2 0xca419f8013050e) (w 0x151c46284750bee 0xeec1df83b90416 0xa32105c92f0326 0xfe42cb858d0492)) (q (w 0x85c49a82dd11f2 0xca419f801303a2 0x1432124c1930bee 0x2154168852b0cf2) (w 0xca419f83bb077e 0x92425480e50bee 0xca419f82af0326 0x13842c542498416))) (q (q (w 0xb74168428d8b2e 0xcfc00988f91262 0x24ca246c5f70652 0xeec1df88550a56) (w 0xcfc0e882af0026 0x1e3a254c5df0652 0x12a42da84910eae 0x17dc12485df0b82)) (q (w 0xeec2468329067e 0x16a2124c193077e 0x12a612482090416 0x241c02981170b0d) (w 0x16642ef85b5019a 0xeec24680870416 0x17dc2548249077e 0x11d440844e18326)))))) (q (q (q (q (q (w 0x16641468287125e 0xefc1dd848d0772 0xa3625482490326 0x16d429582e50f1d) (w 0x84410584e10bbe 0xcfc12484a9051a 0x64c19483bf0776 0x107444e420b8e96)) (q (w 0x1c1428e420b8416 0xa3608f88048493 0xb9624f8451114d 0x6ec3c78237114d) (w 0x40224fc329067e 0x8d429044a98702 0x24c2d844e1845e 0x82c2d3450d8b2a))) (q (q (w 0xefc1dd848c8417 0x1f6c18d844c891b 0x92443c84210352 0x155422a84df0382) (w 0x2ec19488db1176 0x1e9417b88230712 0xd04045878b0b3a 0x1234194833f055e)) (q (w 0x15e2124c1930b12 0x1aac0cf45478222 0x11d42fb80870802 0x71c23785990912) (w 0x1324348419f8412 0x21c35585a50b52 0x8240cf848d0682 0xee41948249038e)))) (q (q (q (w 0x67e105846f0326 0x1c2412b848708a9 0x124c04bc09700f2 0x17dc009820b03a2) (w 0x13dc1dd83bf0a56 0x64c19f82af10aa 0x16740cf80e50652 0x85c14685a48493)) (q (w 0x67c1248487810e 0x11d449442498bee 0xa0c3f3448d8912 0x153e0f182470282) (w 0x71c23785f7010e 0x82c0cf82490412 0x9263578588833f 0xca40cf85558682))) (q (q (w 0xabc45d80008be7 0xd042d583bb01ca 0x25a000c329067e 0x14ac16884f70922) (w 0xeec1df832910aa 0xcfc0098493055e 0x407283290682 0x64c105819f0be6)) (q (w 0x208c1c484548003 0xabe0dd87470327 0xffc36c83a705b1 0x13241c0811f0f2a) (w 0xaba1c4c3b90b62 0x12442b382af8596 0x67c1a0820b0712 0x167400085f30652))))) (q (q (q (q (w 0xb2e21784c28417 0xaba1c4c11f0b49 0x16d424885670002 0xca41a0820b0b82) (w 0x9242fb4001833e 0xabe08d85788417 0x13de08783f90632 0x7a41dc86610989)) (q (w 0x17dc10584f7010e 0x8441c484c489ef 0x82c2fb80870772 0x16a4000819f09ee) (w 0x3b4459874c8003 0x165c0cfc0bb0122 0x67c2c7420b8b7e 0x244498419f8b6e))) (q (q (w 0x184c0cf858909ef 0xe641c1838f0416 0xefc40a839707da 0x184c2cf419f8002) (w 0x12243fe82ae8417 0x1a2f9c20b08de 0x25c06280cb0012 0x82c2f9859d1056)) (q (w 0x21c0cf80e50b4e 0x14ac1cc838f0652 0x205427d83970706 0x1622004c3bf0002) (w 0x95c3f940978aae 0x8b40dc82950fe2 0x1c09b81df03ca 0x20ac06280cb0566)))) (q (q (q (w 0x167423783970be6 0xd0c2d3820b042e 0xfb41df83990652 0x31604b8001071e) (w 0x4d40bf80350299 0x91c0ac81a30956 0x95414482810532 0xabc2bc8061021a)) (q (w 0x1c06580450ffa 0x85c062809d0146 0x169c244846f0416 0xe3c1dc8009012e) (w 0x2600083ed0732 0x1004355848d048d 0x25a01ac46f038e 0xee42d38035010e))) (q (q (w 0x249410480010732 0x1e92004c00903d2 0x1e942c440358652 0x208c17b80978b3a) (w 0x41ce83830652 0x5fe24c8448818b 0x10b2062c0c50b4d 0x159c1a1819f8122)) (q (w 0xbdc45683cb05c6 0xe0c1948589006a 0x3142ce84930002 0x230c2ed40c58012) (w 0xb8c24383428513 0x41c183291046 0x181a216c0c50012 0x28c00380450c8a))))))))) (q (q (q (q (q (q (q (q (w 0x169410b828d013a 0xbdc3ef84878162 0x3160628009085a 0x7f2216c2310529) (w 0xa1c17b82fd1182 0xe0c1ce84751046 0x31410481c70002 0x242d242fd8012)) (q (w 0x123613f87888013 0x11bc26482850c21 0x3da142c2090b4e 0xa1224cc0570702) (w 0x41c7800905fa 0x1abc1114009818a 0x242cd40c58b16 0xa1606886528013))) (q (q (w 0xbf600083990b49 0x74415585570b19 0x1c2407f807c8557 0x76c1a1801509be) (w 0xca43fb81bb0922 0x6f4418407d8a0e 0x112c20381a503b6 0x132c217858f088e)) (q (w 0x122439b8287098e 0xca41a185570b2e 0x92423a83bf0772 0x215440a807d0556) (w 0xe0c1df83eb072e 0x3fe00481d10002 0xca41a182b30159 0x74407f85950a1a)))) (q (q (q (w 0x1fca056c2fd0012 0x137c0df81d9045e 0x167207fc3430566 0x20541cb854b00fa) (w 0x41c18009077e 0x172429e8006837f 0x131c09c878c8557 0x334255c2870c2e)) (q (w 0x169c33084fb8912 0x152c03e81bf08ea 0xee41df8397102a 0xbf400480010706) (w 0x11d427d41bf815a 0x2b41dc85bd0422 0x2b617e81bf0bb6 0xb8c2b387e50685))) (q (q (w 0xf2e1c188230796 0xb3c2ae807d0ab1 0xca43fb83830796 0xbf40df80ad00fb) (w 0x1f62056c0090002 0x5260dc86190292 0x133430c846711a9 0x16742cf81bf841a)) (q (w 0xee4194835f0162 0xe0c1ce882305ee 0xb3e05683e90002 0xbf622884070939) (w 0x24c44b81d903ba 0xb3c11b85890797 0x24042cb42cf8012 0xb8c3a388ac89f7))))) (q (q (q (q (w 0xb3c27d80930686 0x2400083830652 0x130a167c0ad07d2 0x9ec26486570342) (w 0x1722283c5bf0b6e 0x1d447441bf837e 0x1d61f48507037e 0x16742cf84cd1189)) (q (w 0x4ac2cf41bf8c3a 0x155e31787d48a0f 0x2b416783b9037d 0x15661f48388837f) (w 0x1eaa2f9c0870951 0x21c3e946078702 0x8dc06684c50c32 0x19842ce85590772))) (q (q (w 0x131441c85a6898b 0x2b400481bf0b3a 0x6742df41bf859e 0xfa439142cf8b6e) (w 0x13160568001073a 0x1aa2acc4950811 0x12a20b1c16302b6 0x131403e462f8712)) (q (w 0x6fc05683e90002 0x9f40ac40018012 0x42d440098506 0x1f605885e28003) (w 0x2b610482130b6d 0x4c015889f0f25 0x1dc19f835b07ea 0x6fe19485e30bee)))) (q (q (q (w 0xe641c7820b0b4d 0x16b2262c1bf0b36 0x2b605685ab041a 0x13dc45188ed0685) (w 0xbc440a44f78652 0x454329c4f707ee 0x13142f1835b0b12 0x6fe0008329037e)) (q (w 0x13160e882491001 0xa8c0d781b30399 0x1f434641af84ea 0x122426581af049a) (w 0x6742c6859704ea 0x13143cf861f0b2e 0x6be0e883290a2a 0x43c077800f1041))) (q (q (w 0x169a0e6c3290172 0x54410424d833a 0x93431081b90d5a 0x178c05c8343039a) (w 0xe4419485890126 0x6fc0d783970732 0xca444241b98002 0x24c05c8343039b)) (q (w 0xe5c0dc861f0bc6 0x419481af0722 0x25448f41af837e 0xd6c01585f70373) (w 0x1e7a126c5e30652 0xd6c2c481150ca6 0xca40df81af0bc6 0x226c2c441af8002)))))) (q (q (q (q (q (w 0xca42a48340837f 0x40df81ae8547 0x12442f08814835f 0x43c40344c58652) (w 0x2c42fb808707ea 0x39430f85158bc6 0xfdc18c85788c43 0x169c0ce810f024e)) (q (w 0xe642cf80e50c3e 0x86428a41278c42 0x139c10f8454833b 0x15cc1a18015043f) (w 0xb342d346218c4a 0x40d7819d0732 0x142418c8118833b 0x2541fa83f309be))) (q (q (w 0x145405e80bf0c8e 0x49c07285e30bee 0x1882329c001035e 0x131605e84c50376) (w 0x16b419487f70bc6 0xe3c1cc85c90416 0x6bc3298001024e 0x206410f4127833a)) (q (w 0x6a40b5419d83b2 0x147411a8421025e 0x1e0402c8455090a 0x137c16881bb09e6) (w 0x1f9416e82f1049a 0xa8c08b80770026 0xfd42fb83f3067e 0x178c194835b0056)))) (q (q (q (w 0x93c09a885280b3 0x16742cd86ed08de 0x5ae058865f0b4e 0x2054105c2b309cd) (w 0x20ac04383430bc2 0x166c23787fd055e 0x5ac05e85a70912 0xca41ad802b0162)) (q (w 0x49c02c83990bc6 0x5ae00081af01ca 0x6e210fc1170d29 0xca4126c35b0056) (w 0xbe407f854a8547 0xfc43f782910896 0xe5c1cc83910056 0xbc407f44858686))) (q (q (w 0xa8c24283f711ca 0x178c01583970732 0x1640b5832906b6 0x6bc0728001024e) (w 0x1641cc816b098a 0x49c2f1835b0056 0x419481af01ca 0x2c431a859c80b3)) (q (w 0x12aa07fc0010bc6 0x2c4478846707ba 0x16c42d584750bc6 0x3fe02c800101fe) (w 0x3fc2cd82090b39 0x178a07fc001037e 0x17ca093c59b090e 0x49c07f416b823e))))) (q (q (q (q (w 0xf2a07fc0590002 0x125c22a4127846e 0x6e20d7c1d90682 0xbf41a142a381ca) (w 0xbf619481d903ba 0x6ec24f87ef0ab1 0xca411b82fd0546 0xd02151c02b01ca)) (q (w 0x1642d243cb833a 0x7360e68588890b 0xd04171802b072a 0xca400085e30686) (w 0x1d2243c0ff1006 0x178c24380b107ba 0xca41ad84850002 0x1d600081bf0002))) (q (q (w 0x8dc09381b905f9 0x24c0dc42fd8056 0xca40dcc35b0056 0x121e07f80010bc6) (w 0xd6c17e84fb0909 0x1d419480010bc6 0x5241e5449781fe 0xbf401580b10652)) (q (w 0x178c05a832906b6 0x1d424384970b3a 0x40df800101fe 0x178c05884a880eb) (w 0x1d428380870002 0x6cc1544149890a 0x1f1c2ab84cd04ea 0x141c2ce807d80fa)))) (q (q (q (w 0x121402c80010c3a 0x6ec0d7427580ea 0x52407f832904ea 0x47c03e82ce835f) (w 0x2f41e5407d8c3a 0x1f40dd87f70bc6 0x41948149035e 0x1d424280ff00b2)) (q (w 0x526043862e80fb 0x1d400085e30162 0x1f5a0d7c059090a 0xb6213ac0e5107e) (w 0xc741ff86d9079e 0x2c413a84c90702 0xe241948341071e 0x42f1835b0546))) (q (q (w 0x6bc02c848500ea 0x16607f807d0652 0x1640dd80bd0339 0xac15181af0682) (w 0x1d403e85e306b6 0x16a4000832901fe 0x1661cc85148003 0x4541fa84f71029)) (q (w 0x1f612d877a80eb 0xb4207fc3990a91 0x1c3441d88a305e2 0xf04073809107ee) (w 0x3fe1e080fe833b 0xa842bb810f0d29 0x1940a1803b0086 0x190c0ac800704da))))))) (q (q (q (q (q (q (w 0x7240e58135026e 0x11bc12581e303be 0x163c31580ff0b2e 0x2c4043819d0b16) (w 0x1a2415d83c10bc6 0x73201dc3290002 0xf042f186890056 0xd041c8834305c6)) (q (w 0xee00083290076 0x1b743bc821d0479 0xf1c295853108f6 0x41e2847b104e) (w 0x16940f385a68087 0x1962cf808703aa 0x3fe2f681250b79 0x43c49086050e66))) (q (q (w 0x6be267826e8287 0x176a0e6c5950b2e 0xaaa11ec5bd0e66 0x16fc0e3890b01ae) (w 0xa9409a813703ce 0x196415541e783be 0x1bd40fe80d708ae 0x16fc1388141038e)) (q (w 0x79e0f3824b0d4e 0x50c0e68223047a 0x1ecc11588448287 0x1fc040884704da) (w 0xcec0e38813003a 0x248430280ff0496 0x20431e401d821e 0x92c09b80070c86)))) (q (q (q (w 0x14f413981c711c6 0x2062de85db0a02 0x203a07fc1af0b7d 0x68e38f85f70346) (w 0x1bd43f4807f0555 0x90c35386430282 0x20407f81af0346 0x10c0328143003a)) (q (w 0x740e682230076 0xec02180650286 0x68e06b800680cb 0xa0c0fd81af81ba) (w 0x1b3420082470282 0x514491422b88de 0x196032859e8487 0x92411182450b55))) (q (q (w 0x162c2d984cf024a 0xec03285b10b5a 0x24740f940438086 0x314109859e80cb) (w 0x23ca021c043015a 0x24426f8535122e 0x178c01580770b12 0xd6c23d84b505f2)) (q (w 0x3160df83290002 0x8f410981d503cd 0x24840e641bf810e 0x3140df81cd9136) (w 0x31610980430076 0x23ac40d82210929 0x12d417c88fc837f 0x11520f3c32906b6))))) (q (q (q (q (w 0xe540df81e703da 0x11742fb85e3073a 0x79e000832908f6 0x1ecc0f6c1390da9) (w 0x20407f85e30162 0xec0008143003a 0x10c06281e70426 0x84c06281e7039a)) (q (w 0x19a200ec0430076 0x167a040c2470012 0x494122401d803a 0x9240f385b3099e) (w 0x162c44d80ad0b56 0x10c00e85b10b5a 0x8b436e401d8076 0x4dc2ff882a8077))) (q (q (w 0xec021c11d03be 0xa2201dc00108f6 0x1822021c0430496 0x1c02280cb0c8a) (w 0xf0401d809d0146 0x474021403b8002 0xee01d80010782 0x10e00083c10b49)) (q (w 0x11406583810c11 0x27400083c1000e 0x191c021803b0146 0x1143de403b803a) (w 0xf0414685c68087 0x32c2ab40ad8002 0x2b404e80a3000e 0x191c01d85c7023e)))) (q (q (q (w 0x166c00083c1003a 0x204c48482848077 0x31608e801c815b 0x152c17c86ef1219) (w 0x167405e82b309be 0x11bc1a18007015a 0x21c04e80a30056 0x1d2440386890b4e)) (q (w 0xe3c1cb83910162 0xca428a80590bc6 0x191407a40598002 0x31402c85e30162) (w 0x2b600e86470076 0x1efa02cc0590b49 0xcec00380450702 0x28c02c85e30162))) (q (q (w 0x191c06280ad013a 0x166c2cf803b003a 0xee1c087cc803b 0x97419488ef06bd) (w 0x104443840458002 0xca41ad825d0976 0xacc47040598002 0x202056c329067a)) (q (w 0x1b3420086ab035e 0x244273408188de 0x2b42fb40c58116 0x3fe00088f70197) (w 0x22c19e873f0389 0x7419488f701fe 0x14620a1c00108f6 0xcf439f845500f2)))))) (q (q (q (q (q (w 0x162203cc52b08f6 0x16220cfc329033e 0x23dc0cf83430286 0xb420a1c0010652) (w 0x17dc1a182e3015a 0x71c0408596815b 0x22c19488da8103 0x67c46e82d0833f)) (q (w 0xf1419480810122 0x67e1048001078e 0x41e383c50159 0x824040819f0652) (w 0x20600e81430b3a 0xd640f48329012d 0x20600e8081008a 0xd0c171820b05a1))) (q (q (w 0x3fc1a140978bee 0x22b404385890652 0xf142fb82e30782 0xca40438343078e) (w 0x20600e80810002 0x1e2056c439096d 0x1e623d88270652 0x20aa07fc8050b79)) (q (w 0xe2410b80ff019a 0x3fe04080010782 0x85c23781c70a9d 0x167401d80068287) (w 0x67e10b83890b4a 0x7162ed811f04e9 0x3fc04e80a3033d 0x3fe04080010782)))) (q (q (q (w 0x67e05883891055 0x3fc00e80450782 0x25a040c0010102 0x1c2405f8081010e) (w 0xf1c07f825d008a 0x400e8329078a 0x13fc48b87608103 0x11ec22e80c104be)) (q (w 0xca41ad802b0e9e 0x205204bc0010bc6 0x67c2f140ff8a06 0x13fc060419f8102) (w 0x67c403810f11ca 0xd6c01580b100ee 0x39404085e30652 0xe5447f419f842e))) (q (q (w 0x79e24c85bc839b 0x7340f381430389 0xca41ad80b10566 0x10520a1c2e3042e) (w 0x197412f84b1027e 0x144c060807b08aa 0x201c08788e509fe 0x67c2fb83430286)) (q (w 0xca41ad802b0162 0x400e80810bc6 0x1972060c21701ca 0x1674003828504aa) (w 0x85c060809d0146 0x228a060c0010102 0x25c1ca82d10122 0x1dc19f847b104e))))) (q (q (q (q (w 0x42f183290686 0xca41ad862305f2 0x2c42b540978002 0xe820cfc5e30287) (w 0x23d42ae88df11ba 0xca42c68091018a 0x714104819e838b 0x3041ad802b0e9e)) (q (w 0xca41a18077067e 0x20404b80010bc6 0x6742c44097803a 0xd6c2f18343012e) (w 0x30400083290102 0x1dc19e8760812f 0x115403d86b2833b 0x97c0ce85f7072a))) (q (q (w 0x1d3c23d845d104e 0x178c194835b0056 0x215a03dc001003a 0x247c19482bd0606) (w 0xd6c009833d0056 0x23d400085e30652 0xac3a780770026 0x742f1832906b6)) (q (w 0x67604080970002 0x23d42ae88df0741 0xd6c015874f09ce 0x120445641c58652) (w 0x7120e6c2bd0d9e 0x1ec2f181c58566 0x6742fb82e30102 0x67604b8001003a)))) (q (q (q (w 0x1634104856b0b19 0x178c058819d016a 0x67600080810182 0x2d415987210f25) (w 0x30404b819d0b12 0x178c194835b0056 0x20402c801d0102 0x33424c4081803a)) (q (w 0x21c124865f012f 0x16c42d583290686 0x30604080010782 0x16c42d5865f10e9) (w 0x67604080010782 0x162c47b80790195 0xf141e380c1033a 0x1e60408001003a))) (q (q (w 0x32e040819d0491 0x1e406588af0bed 0xf041e283c70182 0x136c07f40798002) (w 0x39432f84990b62 0x21c1ad802b0162 0xcfc2f1834300ee 0x20403c83290002)) (q (w 0xca404083430492 0x16ac32f819e8183 0x32e000808100f2 0x2d617180b50389) (w 0xd6c03a81151221 0x2d42aa40758652 0x1ec065858b00ea 0xca403c85e30182)))))))) (q (q (q (q (q (q (q (w 0x1e60408001003a 0x134c2ad84930741 0xe3c17183ff0a52 0x12a404385f70686) (w 0x2ec2c58381023e 0xf1c02285b10162 0x1641dc83c1078a 0x74145808100f2)) (q (w 0x7600084af0652 0x74419482490685 0x1e61088874808b 0x169203dc7310525) (w 0x1e600083c100f2 0xf041e383c5115d 0x1e42ce40818002 0x127420381dc80f3))) (q (q (w 0x10e422440b5846e 0xf043d885888183 0x1e6000801d00f2 0x23404a84df122d) (w 0x992065c343067e 0x147c29981bf016a 0x11ec413833d072a 0x188c17c80cb031e)) (q (w 0x2d6194835b0056 0x23ac04680950d09 0x2d433f83410fd6 0xd6c311802b031e) (w 0xca423d845d0bc6 0x2d603c801d0002 0xca42f181b90685 0xb6207fc079003a)))) (q (q (q (w 0x734000419d87b6 0xca41ad83e905c6 0xb440c3871c8373 0x197415e86d50d9e) (w 0xd6c07f82e30002 0x9920dfc0790652 0x6e20e2c4e50a66 0x2d607f80b500f2)) (q (w 0x6e645c86d30975 0x14ac0dc82350fdd 0x6e601582bd05c6 0x84403c819f0001) (w 0x73645f8594833f 0x7341c880750371 0x178c194835b0e9e 0x171c106856a80eb))) (q (q (w 0xe440df41b98162 0x742f180750372 0x1e407f80b5033e 0x144c2a540758002) (w 0x1d42ce40b5827e 0x1e412685e280eb 0x1d419483410f3e 0xd640324075803a)) (q (w 0x32c46e88ac80cb 0x2040c587ee80f3 0xd7c1e383c500f2 0x40dd87f700ca) (w 0x1e603a8329003a 0x76c17180150d05 0x2f40b580818686 0xf1c032835f0162))))) (q (q (q (q (w 0xca43fb81bb078a 0x32e03a801d0002 0x3fe1f481490685 0x137c28e8263121d) (w 0x23ac00a816109ce 0xb8c3f781db027f 0x2f407f8149867a 0x32c30685e30162)) (q (w 0xca43fb81bb01ca 0x32e03a801d0002 0xd7c05e82490101 0x41e283c700ca) (w 0xca43fb81bb03a2 0x112040c01d00ea 0x18342f180bd0292 0x6ec06580811136))) (q (q (w 0x7400083290fee 0xd403c404580ea 0xca40dd83c100ca 0xd603a801d0002) (w 0x76c0ec82e3027d 0x201a032c1bb0686 0x1e62e383890432 0x1ae0b3815d00d5)) (q (w 0x464035816303ad 0x98c13083f70a3a 0x205448782f105f6 0x142430681bb072e) (w 0x1ac03c850c80d7 0x137c26c84eb007e 0x19404380950922 0x1642f180b1017a)))) (q (q (q (w 0x11401a889b0c1a 0x419487f703a2 0x1e201ac075003a 0x9e201fc3890952) (w 0xcfc00083c5078e 0xca401a83410922 0x922022c01d00ea 0xb4201fc087007e)) (q (w 0xfcc17882dd0606 0x1642f180b1007e 0xd0424880450c1a 0x6ec0e88035067e) (w 0x1d400e80010652 0x7606687d08003 0xd60c781690a59 0xfe0e387f50d4d))) (q (q (w 0xb42022c1470fd1 0x4d40ac4059818a 0x1960f181df0392 0x10d4035c13b0829) (w 0x1e6211842480eb 0x1ea040c47b0d75 0x1a843c8407b84be 0x68426340bd846e)) (q (w 0x8dc2b940cb821a 0x436012841681ff 0x4661ce83950c95 0x44409fc1ab0535) (w 0x51e15f881e8223 0x19520a4c13d0d09 0xc441fb4163822e 0x5ae12b892682cf)))))) (q (q (q (q (q (w 0x21320c5c2bf0825 0x50c1ae419f8352 0x12fc185865a8287 0x246c2b741b98912) (w 0x5de0bb8070837f 0x1ada0e4c28104d5 0xa7c27041cd887e 0x82e0de864a83cf)) (q (w 0x9420dcc1b90399 0x69427041cd844e 0x8860e3885a834b 0x181a111c2110509) (w 0x84c14e423d8252 0x92610b8868848b 0xfa126c4770ce1 0x4ec0c2403f8426))) (q (q (w 0x946130875e830b 0x4ca115c2090455 0x119c102426b9096 0x5a4224420588be) (w 0x91c09a869c84db 0x9c608a858884df 0x196237824700c9 0x15a2139c0b10f89)) (q (w 0x9d647d81dd0262 0x11b4244856d0be9 0xa0640683f684f3 0x69614a81a50531) (w 0x56c22642859172 0x54c134428982ca 0x5660ca815882a7 0x6561d483b105b1)))) (q (q (q (w 0x9d2134c1a91171 0x9a414d427589c2 0x12041c54269852a 0x1382146c3c5065e) (w 0x53e1428269029e 0xa6a134c1bd03b1 0xa1611a81dd02b6 0x2fc0fa802d06c1)) (q (w 0xa8608a8294853b 0x16742d488390b49 0xaa645988488547 0x262155c32f06b9) (w 0x21ba04cc4d909ea 0xcc41ae42cf8662 0x160a17cc099123e 0x29400342fb8caa))) (q (q (w 0x197a181c09f05fb 0x864021431d83d2 0xca606686168087 0x17d42b782eb0695) (w 0x21b2175c48908da 0x29c175433f8176 0xb2a175c3ad06fa 0xb2e388841304aa)) (q (w 0x55c0e6843f0985 0x2ae03f80aa8713 0xe461bd832107f5 0x9e40e681570371) (w 0xe561d6846d0c22 0x2ec16583b906c1 0xe7613085208597 0xd3407983350f31))))) (q (q (q (q (w 0x166a1d0c37f10b2 0xb3c04c43b191ce 0x1b3c1128264878b 0x113c0a142258cba) (w 0xc9c41e41438d9e 0xa540d4816a878f 0x21041d141a98536 0xd341e383a08747)) (q (w 0xaf420943a186fe 0x11b41d043c78866 0xa061e082808743 0x1b5432e81870449) (w 0x21840208006844b 0x15e41bf805710b2 0xfd41c78695023a 0x10c441a43cb8432))) (q (q (w 0x3e405285fc8847 0x109602b87ed10c2 0x8641e5810f06fe 0x56c12b86848797) (w 0xa6c14a80110306 0x10ce0dd857303ae 0x844066837f0fa9 0xf2c2cf44678b3a)) (q (w 0x1cc0b5869a890b 0x15e40988061053e 0x21c04f8625000e 0xabc02b88590742) (w 0xa7421982350632 0xe3c1fb830f0376 0x4c624282cf07ea 0x18fc18c82af0741)))) (q (q (q (w 0xe3c1fb80010262 0x4b4206413187ea 0x172c13f82ad036a 0x50c0a282230692) (w 0x3dc04f80070dee 0x216418c85510afa 0x187430d85b700ae 0xe862a880f6825b)) (q (w 0xdfc02b866101ed 0xe8c197835d0162 0xab422284088867 0x1bdc12a83490532) (w 0x198411180d106fe 0x29404f80070b3a 0x20ec1fb83110866 0x14a219c3f5071e))) (q (q (w 0x10cc0964053819a 0xfdc1fa838f0262 0xf2c23680010926 0x14e0298578825b) (w 0xc9c1a782b90bfd 0x15c07980b106ba 0x9d2098c46d06fe 0x8440c829f0f02)) (q (w 0x27c31f80070376 0x167c0988087014a 0x43c1e58001059e 0x4b40878467025a) (w 0x2961bf87b48043 0x167a096c4cb0c71 0xb8c3a84131859a 0x124c1e5c3a3064f))))))) (q (q (q (q (q (q (w 0x841dd83bf0002 0x13840d4443387f2 0x10cc18a807d0a56 0x4c401083bb077e) (w 0x95c445844c8867 0xa7a12dc28f04b6 0x21c13a828f9032 0x1fec05880bf01e6)) (q (w 0x96c34581f30e12 0x43c0dd837f00ae 0xeec1df843307de 0x166a05fc1310042) (w 0xabc3f680f3842e 0x11b400087fd0c7e 0x16a405f81310912 0x3da05fc0210782))) (q (q (w 0x33411186c305fa 0x16dc02b828708ea 0x11b430e82cd0c36 0xabc23341318912) (w 0x4c4244846d0ffa 0xf042d48001017e 0x18c37940218042 0x18e305812100aa)) (q (w 0xc641c7858f0aee 0x2ec1fb83f5061e 0xc441d1832f06ba 0x124c1fb83f51076) (w 0xf2c1fc40bf8002 0xaa2090c0010926 0x3a4076808f0112 0x48418c85890176)))) (q (q (q (w 0x11b405f83bf0776 0x106c48c40bf8042 0xe8a090c4cb0bea 0xaf4098c44705ce) (w 0x424983f30822 0x99c10e85728447 0x1c0c0a3853b011e 0xd741978223062a)) (q (w 0x61c25782cf06c2 0x21740dd80bb03ea 0x652111c0210b12 0x1540398121063e) (w 0x15e40d082cb036e 0x139a02ac4cb025a 0x167a090c08f0112 0x88c1dc83ef00aa))) (q (q (w 0x162408980bb03ea 0x840dd80bf021e 0x167c122859a80ab 0x2fe05d80e9010e) (w 0x132c15381b70af1 0x44c1d8859f04f6 0x1542c480bf021e 0x842c440558042)) (q (w 0x22cc3fe8848817f 0x1ea4076808f0112 0x122423680bf0176 0x8402a827100aa) (w 0x2c167809a8343 0x4c609883f88447 0x20941af84111016 0xeec3fe809b0662))))) (q (q (q (q (w 0x22cc0058223077e 0x2fc05d87a901da 0x122423680010926 0x15413881a100aa) (w 0xf042d440218042 0x68636785a880ab 0x2ec010835d089e 0x860108055017e)) (q (w 0x88e09c87871225 0x110414d81d30815 0x123412341d38886 0x11d40e38209049e) (w 0x96e0508006848b 0x7ec334814500ca 0x68a032c2210412 0x88410480650486))) (q (q (w 0x68e1aa841280cb 0x15ea13ac24304b5 0x2122031c5b700c6 0x3a40768331011e) (w 0x9ee1b082bf06ba 0x65e2cf820d032d 0xe3c18c80631256 0x11b41fb83f5061e)) (q (w 0x20d428f40638042 0x16a411284310a66 0x841fb883b0622 0x8340a1406380c6) (w 0xcbc3be8404844b 0xd6c1978404854f 0xb2e010859c8553 0x88c20a81d308a9)))) (q (q (q (w 0xd5c1438405070a 0x2c418880010926 0xb2c188883b0552 0xfd423687fd04f6) (w 0x124c00080bf07ee 0x26a0e9c0630912 0xd8400580270662 0x26e07680e906ba)) (q (w 0x6820e9c1d30b35 0xa9c2f08405070a 0xfdc41d80010926 0x19020d0c1d307ea) (w 0xe8a0e9c0e906b2 0x16da111c3bb077e 0x4b624486bd025a 0x4c61dd83bf0261))) (q (q (w 0x236a0e9c51703a5 0x74e0e9808f0112 0x74c1dd87030261 0x4b421781318346) (w 0xee401080010926 0x124c4818055017e 0x6841e083b90042 0xfe4193822280ab)) (q (w 0x4b624980010342 0x110c29584e10535 0x4c421a812d062a 0xefc01080010926) (w 0x2fc02a81a10776 0x82c0ec40558b36 0x66413786ec825b 0x2c416584750412)))))) (q (q (q (q (w 0x1540e880010136 0x91a098c0bf08da 0x8b415082550cd2 0x135425341a18412) (w 0x68434e81350dce 0xa2c1f4846d0412 0x10c441a84048347 0x2c40d185c10502)) (q (w 0xfd441d809b071e 0x124c098806307ee 0x74405f80210002 0x5e432d406380aa) (w 0x132c12582130c2a 0x8ac14382748137 0x26c2db82090442 0x8ac29e825a8137))) (q (q (w 0x26c2e085cb0442 0x1a5c2ba409b8772 0x100434e8087026a 0xb2c10481c7048a) (w 0x4c605f805508da 0x4d400380090485 0x684200869d0142 0x17041048221035e)) (q (w 0x18c1e0809b0262 0x15405f802108da 0x15608781968043 0xb2c05f8021022a) (w 0x8340a185a880c7 0x8408a80630b3e 0x16a2031c2cb017e 0x45403183c100aa)))) (q (q (q (w 0x8616580bf0042 0x1be417584610729 0x235c18d40558992 0x14ac28f88b90aa6) (w 0x11242258421083e 0x26e01085a480c7 0x10541aa84b303d5 0x6fa05fc677106e)) (q (w 0x11b409286d90362 0x4c6267837b075a 0x107c05a41798136 0x167a05ac4470ff6) (w 0xd6441b417982f2 0x19dc1ac865c832f 0x68e12e87c50343 0x65c32e41b18b52))) (q (w 0x9220cbc4310cee 0x6fe12e85b5023e 0x43c09486550b0d 0x6fc0cb85b50492) (w 0x5e414580550362 0x94c09b06fa 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,712789),(4,12819292332),(12,846777897163235461),(14,8302007711856162185364),(15,108312298430598),(16,139102515896407),(25,999917878961578119),(26,33551713172779043142451252),(28,9076798002144061571207),(29,8301863596116787011719),(31,1107991623890297013),(32,972878684850626695),(33,869282699281596551),(34,55617303109844974242414725),(38,7674638256168252833925),(41,828762947018981392),(42,77078356066362584630558873),(44,27203967239144241109311494),(49,314470018980706221130695180313),(50,1139527816465277109),(51,67102983767830900373586054),(53,7382425647),(54,1148541614467588280),(58,450607),(60,4612176960270029504558),(61,572024227247915055),(62,35737819275296),(64,8523849820),(66,7748474781954932375699),(75,1013411083510292628),(76,3099161102320341663748),(77,139103255044183),(82,959367885968556180),(85,810731505945059460),(86,69827176153135),(90,33248780813666424791031814),(94,563009331411722260),(95,4685968442913878106134),(96,69826236514351),(97,84023517582450822507331602),(98,1842018978516606982),(101,77078245480477031539146902),(111,122060287959175),(121,12416393268),(127,562985691240636436),(128,972865490711134356),(129,119859586490514),(133,7969822201690503454853),(134,4697694215),(136,35738154639377),(140,37782363340203724858834988),(144,1842001386330562566),(147,562996687028002841),(148,1139527813981462583),(150,222852783929026279072388710420),(152,139103322153153),(159,35738154696721),(161,828762945273708631),(163,3320805788221507256324),(164,17531453733450005816164356),(165,117110941851801),(167,1819524072808554528),(169,4648863265240792809516),(171,105565801316527),(172,105015844151468),(177,53330676531217),(179,53332622827552),(181,1819489987813892140),(186,623995531359238163929329189012),(187,62870636653088118829883534),(188,139102515814464),(191,563010432802463792),(194,3691388975),(196,30239925592079),(197,7382687751),(198,990910679573176468),(201,38084705520610021049204786),(202,139103053717710),(203,69824827342903),(204,9076626847213997645974),(206,123710025187532),(207,19647184634271595397177350),(208,69824827342871),(209,572004985794388021),(210,1819489987746766880),(211,292766964148076561),(212,1819489987612565536),(215,12282159236),(220,9445881522749001154734),(226,2361467000100808409132),(228,17114325164),(230,864796144500637868),(234,12953329760),(239,846777897163456660),(240,1112492474403037348),(243,19647295310230786880356356),(246,1368191),(253,855785096552431766),(257,9076653869361651949718),(258,1130507972356915350),(271,53332622712849),(272,117110270763141),(274,869295341920043095),(276,15101280465),(286,1013431976714248337),(288,4575067281746565644332),(289,104465954168967),(290,1148557005885464757),(291,139100905971886),(294,67103352950426848959185046),(296,69826370822199),(308,32989308690452),(309,1918659562391570792452),(310,60477233561645),(312,83569393803297),(313,680113367083835445),(315,7969862735735947444360),(316,9445881522747256512685),(319,140200551833772),(320,572010484829118496),(322,292763115857379348),(324,5369077797),(326,572007736318550042),(327,14942101417974120464390),(334,423386197420032007),(335,222652312633348),(337,139096677417014),(338,1112492474403037332),(341,51683154124822),(343,10805780496),(344,382851053470777349),(359,51682885427219),(360,224306412503116),(367,68727664918605),(370,4612176961368937168949),(378,663631),(380,232759024621524321824216760324),(381,8264789916149141192736),(383,118210855846020),(385,117108257235078),(390,563000534513369133),(395,563003284902903825),(398,101717107744820),(404,1148519072331514009),(415,391851654179504153),(421,990910679573102740),(424,34088551882774),(434,999917878962077846),(437,140202229817479),(451,52232909922324),(452,633902377326397349174319677612),(456,9445746397716005167309),(462,14905541203348301398060),(463,3542193746401240399948),(464,65288783485251954930679940),(465,4575211414528975290444),(475,5192920848324896149784143857320140),(478,1783495277937418316),(482,232759024621528825423844130820),(483,712783),(519,6241755172),(529,8523571287),(530,972894629849727129),(534,562985691710447648),(558,69827377741886),(561,69827377856572),(594,9335178535359059173437),(598,382838957635182617),(609,1153061708313116862),(616,623989486767020068132126851232),(620,213856219611140),(622,216055242866692),(623,218254266122244),(624,1819489987679658030),(625,213858904293420),(626,216057927548972),(627,224851335888900),(628,74357940746170613403664532),(630,3252489),(631,3318025),(632,3350793),(636,188423),(642,3318043),(649,3252519),(651,3350823),(653,213861052039244),(654,217707194990636),(655,216060075294796),(656,222105241501740),(657,224854020571180),(661,222657145061452),(663,4575080794195117850668),(667,4685909891719199383577),(673,3252551),(674,3318087),(675,79169199546393),(677,217709342736460),(678,3318111),(680,100615582834820),(689,117111210000518),(690,138542827675701),(693,828762946817482846),(695,9445872513900345000140),(696,9408969986663807099028),(697,32989040254996),(698,9408668240540568223894),(727,963872035351216180),(754,69825297276990),(755,382838957366747161),(756,9408812373322977894598),(757,123709488226454),(758,391843406298685460),(759,8523825214),(760,1153061708313116883),(764,9408852906269715611798),(765,1148536666665402521),(767,10268893316),(768,1148524020133961878),(769,972894631594729605),(775,192970331111500),(776,9408979022453115945148),(777,1148557007965921461),(779,1148519072331514006),(780,1148519072331612310),(783,101709120978968),(785,69827377872990),(786,30240126828564),(787,572017632124526614),(788,67623992074276),(790,9003024536647971258573),(792,69827377872958),(793,9408979022453853921468),(795,1024068),(797,4686035998007800373303),(799,84122639433780),(803,101715093749812),(804,8523481136),(805,3320765255823988736044),(806,968375087236792455),(807,9002970478057333629075),(808,9408695262688423854230),(814,8523595838),(817,105015844151461),(818,247727117905764357),(819,571992890495336480),(821,118210453495989),(822,1013428677844189334),(823,69825498669118),(825,1139534415481462938),(826,382843355748802580),(827,1040454),(829,7932928714643804045462),(830,121508719468666),(831,69827377725500),(832,9408979023553500029150),(834,2140029502323630850052),(835,32989040255012),(837,34088551882790),(839,69827377856604),(841,68727664549933),(844,563017029805252677),(846,9002857885867559002276),(847,382836208453320729),(848,67623992074260),(849,4612122914324849532953),(850,563009333223923732),(852,563003285440069692),(853,9002839869819446468756),(854,382835108740366361),(856,105559626096665),(858,81915763957782),(860,30240126844950),(862,1148555359906676919),(863,238708374114467845),(864,563000534983155732),(865,9224480056517823226003),(866,9076811516241478590614),(867,68727664451629),(868,972878685320454292),(869,1013430876867526816),(871,8523825246),(872,828761847171620956),(875,9445746396616225038496),(877,9445746394417134698656),(878,8389607484),(879,7969822190145161576581),(880,9408708773487305965734),(881,8302021240249378193558),(882,9076770979996407218326),(885,8523710512),(888,100616522317956),(893,9002857885867424759941),(894,1747442840008957956),(895,3136320334185749331972),(896,1787959290313760772),(897,224306882363473),(899,212944427136656475319624056836),(900,47832917008403),(901,34088551653395),(902,572010485097603104),(903,9445881522747390746830),(904,391851654649405465),(905,140204712845505),(906,1139531666433941652),(907,1148536666665402575),(908,139102651064525),(909,69822679752751),(914,563003285440167968),(915,8523849788),(916,1024036),(917,4648867771589467684908),(918,45084070862903),(919,68725651243067),(920,69827176046639),(922,1108007568553975958),(924,30239858483222),(925,563000535318634528),(926,1013416031379726484),(927,68725651284027),(928,8389271629),(929,401455),(930,3394583758413179699204),(935,69825297129531),(937,572024229395554336),(938,572025876515348512),(940,117110136283270),(941,9076766462650871070886),(942,972895727079120967),(943,69826370846779),(945,8191327264454120161318),(946,1824027674583752780),(947,1148536114828992693),(948,563003286044188704),(949,9297978721614351212598),(950,119861197504711),(951,118211795656837),(952,68726725247067),(953,73752444949314404689027219),(954,9445881521099733975246),(955,7969930297429825085575),(956,8523849790),(957,35738289037344),(958,6510207008),(959,1468220762757849127),(960,35737819299887),(961,30239925387271),(962,143617669132005410184198504452),(965,50583239335941),(967,563009333223759925),(968,563017030878896181),(971,74357129233564152391721113),(972,84122438541444),(973,7969822190145161461895),(974,7859159753297432559764),(976,69827176439887),(977,563003285842878496),(979,9003002018649834406021),(980,436884899660742676),(982,140202162692249),(983,8302034753247350358097),(986,972878684850667668),(987,4612122903329531928601),(988,118761685901447),(989,15101255815),(992,571992890830938160),(993,571992890495352854),(994,571992890495377430),(995,1148519072331563158),(996,9076798003793396162710),(997,7969822190145161576583),(999,1148557009039925461),(1006,99516071190662),(1008,38386715538020300621275180),(1009,161632907345926),(1020,959367887847833733),(1021,5369094183),(1022,9335178535350804422673),(1023,572025879535558743),(1025,83568588398613),(1027,828750302635278484),(1028,53332018831392),(1034,1837521980522930254),(1035,968379483134885942),(1038,423386199231766547),(1044,7121289988698641997972),(1046,65289927187903518518485139),(1047,8301994206005149507717),(1048,405366851309518884),(1049,84122774061188),(1050,69826371084375),(1051,572017629976780822),(1053,53332622811168),(1059,9335183005970855198870),(1060,81073589989720068),(1062,2140065532221906542598),(1063,116551789518869),(1064,69827176529999),(1068,120960574496901),(1070,391847256133115929),(1071,74356870835014338048475289),(1072,7969822190145161552008),(1073,382835107062530056),(1074,60479649480721),(1075,65289853400915678338285701),(1077,4685909891719534927897),(1081,8302007711856162185352),(1083,1315079681447600149),(1084,499757),(1085,240188478282967622498522669102),(1086,5838921735),(1087,436884902143983641),(1088,2140056525022651785220),(1089,999917878962077849),(1091,69827377504311),(1092,314474553005963631645853958188),(1093,490941842641600558),(1094,116004651442196),(1095,143617669242703890125752049685),(1096,222852783928994738480156295172),(1097,8302025743299115614368),(1098,222652648275972),(1100,69826370871355),(1102,68726725271643),(1104,1837537373954228256),(1105,1842020078028251140),(1106,68726724976693),(1108,27203708975711765798461486),(1109,68723839320109),(1112,571992890830938144),(1114,1013431976379195575),(1115,15053106174580065255501),(1118,8523333691),(1123,309514329703916443748513726508),(1124,240189082819664412155060797484),(1125,516143),(1126,65289853400911829846261893),(1127,968375085223297172),(1128,968375085693083798),(1129,968361891083763860),(1132,9408979023552627589310),(1141,69825297096763),(1143,571996189500039190),(1149,35737685041172),(1154,68726725025851),(1156,106115691372716),(1162,65289115526649130328965268)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720090,get4 s2720090 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720090 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf742b782d30711 0x1224264861104f2 0x16620d8c3ad08da 0xa2c0e881b10346) (w 0xf741c8856e8347 0x9742cc84890992 0x9aa0d8c3ad08da 0x1024149815b002a)) (q (w 0x184420d822d0816 0x6fe1d6846d0f9e 0x1c240df81970b31 0x21f409481a30362) (w 0x1e62094c1790136 0x65e36f80f9013e 0xdf408f80cd003a 0x1542e0801d8422))) (q (q (w 0x26c0bc828b06fa 0x9140ab40558252 0x184413c827f0372 0x16342cc84c908ea) (w 0x5e4145846d00aa 0x156094809b075a 0x21340d1c15b0dd5 0x20d415f888b1062)) (q (w 0x10c433b83c7082a 0x2d20d8c25904be 0x20d415f83b90f5e 0x19741e3811f082a) (w 0xdf40d884310cee 0x4bc2c541bf875a 0x97c032884d1062 0x1962c6825504b2)))) (q (q (q (w 0x6ac14b84a50dd5 0xff408781230aee 0x17bc32e84790772 0xafc05a830f00ca) (w 0x19dc1e38415106a 0xdec21883ad08da 0x5e40948055037e 0x23bc38840558136)) (q (w 0xd82032c0bb04ba 0x207205ac0b9057e 0x70c0c940b98662 0x14fc26c8331059e) (w 0x102416d8015056a 0x132420d856f0816 0x8423680010f9e 0x16a41e3887d075a))) (q (q (w 0x4a424485a88253 0x84151409b8136 0x1940d8409b8136 0x18c3a1819e8253) (w 0x20d420a875f057e 0x4a421883c70cee 0x15404d80650042 0x1dc04c402182f2)) (q (w 0x18e08b857880ab 0x19624182610971 0xdb40cd8307087d 0x13042618465040a) (w 0x144466407788ea 0xccc1b783628133 0x9541dc84ba8137 0xd8a094c1fb049a))))) (q (q (q (q (w 0x1324387417988b6 0x66e16383648327 0x40cfc0210b41 0x171409f85808363) (w 0x43c0d8819b027f 0x41411683fb0246 0xe9c25383ff024a 0x19cc09f419b8916)) (q (w 0x122c253822d0336 0x48c08781250362 0x168a09fc3a707fe 0x116c1c6810506ce) (w 0x122c0d8813f08ae 0x171209fc3a707fe 0xd8a0cdc5c30042 0x6c61e983750586))) (q (q (w 0x4fa0dfc4730d01 0x115c0bc41c3879a 0x74e3dd800682f3 0x7ae1e184370975) (w 0x2e076800b01d1 0x81609e82bf067d 0x82e39d873f0a39 0x88e23983d511b1)) (q (w 0x3a407780230e89 0xf1417c422b8f16 0x9261c982d0848b 0xd04011800f0dfd) (w 0x93607480ef068a 0x3b40128027082d 0x1ce414c425989f2 0x704012868484b7)))) (q (q (q (w 0x7cc0fb800b01da 0x16e20e0c70b04b6 0x173a0fbc5bb0002 0xb6212dc0010042) (w 0xf22130c3e307be 0xf540df426b8c1e 0x9be12e8836837f 0x101c1a5838f0941)) (q (w 0x2543834275855a 0xd0213cc1bb011a 0x42213dc08d065a 0x19e1b280670612) (w 0x6b2149c3ab0dad 0x104a14bc4e50a4e 0x1dc2150c4150efe 0x49436d42a38726))) (q (q (w 0xaa61d283fe854f 0x1b2a156c33d0941 0x33c33642b5864a 0x151415042c386ee) (w 0x24414f42cb8a42 0x150c150429f8116 0x11c41a442cd8a96 0x8ec097862885b7)) (q (w 0xf4c01c412f8d8e 0xbae1e6803885cf 0x1b8209fc4c9027d 0x71c1038601006e) (w 0x3460688006806f 0x1dea17cc0a70f39 0xe6c1fc42fd9196 0xc6622886dc8613)))))) (q (q (q (q (q (w 0xc1e183830b06c9 0x1dca185c217119d 0x57c14d431b88e2 0xcd418d416982d2) (w 0xcd4050834c8637 0x56c0ee431f88e2 0xb8c1cf432782ba 0x46621b8118865b)) (q (w 0xcc606980c9000d 0x41e18381070805 0x147c1de84810d9d 0xb32183c5410a86) (w 0xda2166c8090efa 0x1c6439a83e10eda 0x102a19ac0e10666 0xcf621086eb02b6))) (q (q (w 0x17a219fc4770f2d 0xc0618283010be2 0xb621a0c4f90f05 0x21321aac3e107ca) (w 0xf540c9402d805a 0x14602887988327 0x2342166c70d0599 0xd5e08e80cf0c8e)) (q (w 0x188a1adc1150535 0x19fc10e849b006a 0x22c201ac47b08ba 0x21e4440435f822a) (w 0xfd408a803486cf 0x192c11c8264806b 0x12e4311818f11d6 0x996295853908f6)))) (q (q (q (w 0x7e1a4801f0719 0xa621a4c4590719 0x123c3ba436982ba 0x7060ae81c086db) (w 0xdbe10c811d100d 0x56213bc0cf04ed 0x19920acc22702de 0x262113c6bf011e)) (q (w 0xb84325409986fe 0xa6c14a84a10306 0xa521c2c73b0e7e 0x63c311438981ce) (w 0x11c4327439188ba 0xec61eb88b4872b 0x10a09fc3cf027d 0xdec3164043823a))) (q (q (w 0xbae19b82ea877b 0xc02091c1230569 0x11dc3ad42b587c6 0xa3607e828c8603) (w 0x8ec23181650d0d 0x81c48481fc866f 0xe1e1c3826a840f 0x10621e2c0210b4d)) (q (w 0xaa20c7c187031e 0x42e842a987a2 0x1fe423486028797 0x17441bf80a50bfe) (w 0x2921e8c2170002 0xf442eb40a5814e 0x85c05280a7019e 0x175c067830a814b))))) (q (q (q (q (w 0xc2e05285d10002 0x176c2e4821f0b09 0x234408f811d0082 0xb141b283b9042e) (w 0xcc41bc809d000e 0x174400085d70146 0x1f2a020c30b014a 0x19ea052c0d306f2)) (q (w 0xce42fc4217838e 0xc22064c3770192 0xefc1dd82d10e06 0x21e4231421f9142) (w 0xf041c843098852 0xcc628d86fc8617 0x1cd21c8c29f0a41 0xf4623a80e107ce))) (q (q (w 0x3da1c2c38507f1 0xb8424d404f809e 0xdb207bc39b07e6 0x57c14b42d785ae) (w 0x3a214bc4470896 0xff2034c0eb00d2 0xe64368436d858e 0xf8617b841287bb)) (q (w 0x1a62125c24b0b35 0xf6416c42e385c6 0x2cc3c243cf879e 0xbac17382d887b3) (w 0x91614e824485cf 0x1e6a14ec5710b35 0xf2c2eb4047808e 0xf2e1ef82d685d7)))) (q (q (q (w 0x10f409d81850321 0x15ca0c2c2630312 0x14e404782670466 0xaf407b852b028e) (w 0x2e41b0844f065e 0x7d409d885d06ba 0x1cba0c4c1bb0176 0x61c0a441918466)) (q (w 0x5260dd835103ea 0x61e23983df0f91 0x1a0c6c3ab0319 0x7d6085882d014a) (w 0x20ca133c0d90bd5 0x20a409b836f0086 0xaf61b883348087 0x38e07180db000d))) (q (q (w 0x176419ac0010ba5 0x168c00085a086bb 0x6361bd818c86df 0x7721efc66b0b35) (w 0xf8e11d846302ca 0xfbe2eb83c505d5 0x16821f9c0410b2d 0x5c00344018732)) (q (w 0xe8e41d83a2802f 0xaf212dc25b0ba9 0xe6c44442bd88ee 0x10460478890880b) (w 0x53a20cc22f0959 0x8e4291441b8eca 0x10ce00085a2883f 0x10b2155c3bb0555))))))) (q (q (q (q (q (q (w 0xa413c442d84ae 0x7c60dd81f303e2 0x107420482750e51 0x1bc0b8805e83e7) (w 0x10dc03c405f80e6 0x1ce380835080df 0x64c0df82b5020d 0xc141db410787aa)) (q (w 0xb5c3ba84bd05a6 0x102415681d882e3 0xb5a0dfc41d0632 0x7c1a6427588e6) (w 0x9e624583a908da 0xd3a156c6fb0b35 0xe4215ac45908ca 0x992169c13b027a))) (q (q (w 0x1b3a16bc45d0fc2 0x2fe05d8431017e 0x166a06cc0d906c9 0xa1409641cb8396) (w 0x4b614a829b0306 0xc1621c87310895 0x20dc31384b3017d 0x166a18cc0bb0862)) (q (w 0x5943754215842a 0x1e440ad862886cb 0x5a611a81690536 0x166a1c8c6b101d1) (w 0x7942cd4135826a 0x80e101859a83cb 0x166a0f1c1e30b35 0x77c2cd40a7814e)))) (q (q (q (w 0x2be0e880ae83bf 0x166a04ec09d0b35 0x28c2cd40a18142 0x2a6054859a8147) (w 0x166a1dbc46f0b35 0x84c2cd443f88e2 0x4de09b859a8427 0x166a104c2090b35)) (q (w 0x74410d41c7838e 0x93e127859a8437 0x166a220c69d0b35 0x642cd444389d2) (w 0x1116355859a8033 0x166a0bac1750b35 0x6642cd4247848e 0x111e309859a8333))) (q (q (w 0x166a22ac7590b35 0x1d9c2cd410b8216 0x11be3ee859a88cf 0x166a238c76f0b35) (w 0x20b42cd414b8296 0x886110859a88f3 0x55a0f0c1e10b35 0x1b442cd415783a2)) (q (w 0xfe01f859a8907 0x732152c2a50b35 0x74405541cd83a2 0x74617c859a8157) (w 0x166a17cc31f0b35 0xc6c2cd42db85b6 0xc7e1ca859a8637 0x166a01bc0370b35))))) (q (q (q (q (w 0x85c2cd4207840e 0x106020859a842f 0x166a021c0430b35 0x7d42cd439587e6) (w 0xf761ee859a83eb 0x341a184530d59 0x1cc4454400f801e 0x2144224889d043a)) (q (w 0xb7c311863108c6 0xdd408342df88f6 0x6fa083c2230992 0x9d411441bf846e) (w 0x107a111c3d50806 0xf9c44142758462 0xccc1b8871687e7 0x112620e82de883f))) (q (q (w 0x1b92229c3d70d89 0x112242c2c50eee 0x4940aa81730436 0x6c17788930856) (w 0xec403f800710b2 0x121416d818d0e32 0xadc19983bd08ae 0x115c22983750642)) (q (w 0xb6200dc333077a 0x2ac08287a70692 0xccc1ba81b10d8a 0x7c16c40458036) (w 0x117c3d380ab0bd6 0x6c199837508ae 0x116022836c803f 0xdd42f586e305b1)))) (q (q (q (w 0x7c3e440ab858a 0x1fc2f582d9079a 0x6c1ba800505f2 0x115c3d38006803f) (w 0x7c3dd833306ea 0x1143dd8454803f 0xdd41eb801f0136 0x1c06980aa803f)) (q (w 0x7c00d8859013e 0xb9c2b1834a803f 0xccc00f834d08ae 0xe32022c3750036) (w 0xb641e687c90106 0x115c22c81b1008a 0xdd400d801f069a 0x99c16c401b8666))) (q (q (w 0x7e00d83ab074a 0xd1c1648033002d 0xd3c15c81d2802f 0x1db41e98179002e) (w 0xccc1ba82d90452 0x7c00d83ab074a 0xe9c1d7876c802f 0x173423d80be8037)) (q (w 0xce3a9864a803f 0x96a022c2e90769 0x72c235407f875a 0x26e07b82648107) (w 0x2ae1e084310c4d 0xca05fc275034d 0xe6c1c9815f0eaa 0x1e4408a807b0536)))))) (q (q (q (q (q (w 0xce23d82370cfe 0x9a203dc22907f5 0x56c34340d3845e 0x5561bb833e820b) (w 0x10520afc09303e1 0x5e621881738ff6 0xb2a0c6c3690529 0xa41a841a78ebe)) (q (w 0xb7412640298d16 0xb9435441d3868a 0x7c61cc82370f1e 0x1ea10dc4310599) (w 0xdd41ea84c9027e 0x70c11482a680f7 0x174a0e1c4cf06ea 0x70c2ec80010042))) (q (q (w 0x4c40e1836e849b 0x213c40185908263 0x6e40ab84a68387 0x42c841578912) (w 0x99612a87788373 0x1662133c47d0659 0x1a92132c265050e 0xcdc1ce42758732)) (q (w 0x1dac2dc426384c6 0xb3620085a6854f 0xb7624484c90945 0x92c22382ed0c65) (w 0xa2c1ab42e5876e 0x28c02742e78b46 0x173c1668482809f 0xbb610a873c85d3)))) (q (q (q (w 0xba2177c00105cd 0x92c02082150002 0xbb4173814b0086 0x10e08e80468083) (w 0x10602082ef0c7d 0x1d7a0a5c37904ed 0x9e43b64215843a 0x87616283330e32)) (q (w 0x3bc05980b71091 0x4402a424b81d2 0x71c104861880ab 0x1c110836e84ef) (w 0x38406e80d781ae 0x9c42d2427784ee 0xc74087803a84e3 0xec23780968077))) (q (q (w 0x18c2d2403b863a 0x43c05180f10096 0x12e066803b063a 0x29201dc03b0b49) (w 0x1c31f8433063a 0x12e025810f013a 0xec025811700a5 0x71c326403b863a)) (q (w 0x1c433184408097 0xb641b7805d087e 0x40c08483db07ae 0x9f400480dd000a) (w 0x5b40bb400580c2 0x17c018820103c2 0xc0e3800505aa 0xe030800901ba))))) (q (q (q (q (w 0xc0b7817b00e1 0x43c2a38061064a 0x162401d800904e2 0x35a001c2430076) (w 0x214129400581c2 0x88422282a5000e 0x118423b836f08aa 0x71c002820308ae)) (q (w 0xe001828b0926 0x162d1802106dd 0x1423b80e10405 0x1102001c0030b4e) (w 0xedc1238005826a 0xc43bc85a68063 0xc004828304aa 0xe10482770b52))) (q (q (w 0xc62dd802103ed 0xf2a01dc4550b41 0xdec149405388e6 0x17e1ba822280bb) (w 0x7d2030c1c7040d 0x10f4035406386f2 0x1be21c806e80d7 0xa52007c091001d)) (q (w 0x16a2038c2990382 0x1bc42db408588ea 0x71c18e81d0812f 0x2961f181c48147) (w 0x96417e84df0415 0x7e00f85d081af 0x23c075800d03b5 0x844066809881bb)))) (q (q (q (w 0x13e4012886281e3 0x11dc108885e804b 0x16c0da804c8213 0xfac182864a809b) (w 0x16e23d839b0786 0x5b62eb84630bb1 0x3e204fc09f1229 0x27a068c86101a2)) (q (w 0x1e64068409f818e 0xac075416f905e 0x3543da4027804e 0x15cc04381f28057) (w 0xd3433e81e282ef 0x4e43b1417b887e 0x10c42b581290772 0x10c18180fa8253))) (q (q (w 0x19743ae86768087 0x34643380d081f7 0x10a09cc33905fd 0x4c31241b580ae) (w 0x22943954013802a 0x9a2097c41d025e 0xf0405a41c18466 0x86402b814a816b)) (q (w 0x71609885c28297 0x5ba04bc1cf012d 0xdf4095809f041e 0x4ae154819c813f) (w 0x100c1ff83a50451 0x1741e7816f86f6 0x12e104804a833b 0xedc104824f0009)))))))) (q (q (q (q (q (q (q (w 0xa1c0708076800b 0x824233407787ce 0x74614283d8839f 0x5220edc1cf0b7d) (w 0xa5412b816b112a 0xa520a4c23702d2 0x194408782550aca 0x84406a846901f2)) (q (w 0xddc1ea85bf02aa 0x1ff2064c0c900a2 0xc8c026415588b6 0x40c0e480af00ce) (w 0x61c065876d0672 0xf9c1f985fb0202 0x169c244836b019e 0x1361bc847303e2))) (q (q (w 0xabc2fd848902a9 0x167c02681f10b4e 0x54a026c5a506f2 0x6ac432406785fa) (w 0x163435185be815f 0x69203bc4d700ee 0x2bc01e84ef00ce 0x1af40078023085e)) (q (w 0x9c407782850832 0x200c2c4859d0722 0x12bc1f380770912 0x3e2d2804d0b3e) (w 0xd043be88150e89 0x8c05984e70376 0x24c11380ef01d2 0x16942cf8589022a)))) (q (q (q (w 0x322007c04d001e 0x15ca026c107037e 0x169a033c1070aca 0x33c4694077820e) (w 0x25403b8149021e 0x1340338087011a 0x200c446404d801e 0x64c03d81b1071e)) (q (w 0x6fc2cb406788e6 0x774203867480ef 0x169a03dc237017a 0x1340338077024e) (w 0x10cc2d0859f001e 0xb043f1400f8b42 0x504123404d84b2 0x9fc07181fd055a))) (q (q (w 0x71c10480050aea 0x3c2ce83b708e6 0xaa033c00f03b6 0x3cc2ce804b08de) (w 0x24406b402b86f2 0x1da417981d30116 0x16f415381150e4a 0xac0e784930b1a)) (q (w 0x16da015c00f00ce 0xae007802b039e 0xfcc2fd804f0271 0x3c0798379019e) (w 0x6a43968520809f 0x108412586ff053e 0x1f4206840b0566 0x34125406784b2))))) (q (q (q (q (w 0x21e443b407781de 0x1dc14f850f0352 0x1df42c4825900ce 0x1ff402782711012) (w 0xac00783b70912 0xd9a027c5a50b4e 0x19e31b801500ea 0x1cfc394841d0942)) (q (w 0x3c02785a50732 0x9d2015c59f0056 0x13e1ee841d010e 0x18a015c02b0865) (w 0xac2c480f3023e 0x73c2ce4077801e 0x15e41c781228117 0x241403381110942))) (q (q (w 0x22c2d3841d0816 0x3c015810700ee 0x532007c36f0b3e 0x1682015c1f902b2) (w 0x168c0a5800f801e 0x107435240678002 0x3c38982cd0b4e 0x10cc2d280671006)) (q (w 0x2c4074858880ef 0x200c0b884650bf2 0xf541ba805f021e 0x13341b78473020e) (w 0x17e007806700ee 0xb9422380530765 0x13c2d340678996 0x1694007805f0426)))) (q (q (q (w 0x1b4007805f00ce 0x10cc007805f0426 0x84430b400f8b42 0x17e3d6800e809f) (w 0x6ec3c081d10f51 0x8741b14067822a 0xccc239871904c2 0x3fc22a406d86e2)) (q (w 0xe43ba82b5010e 0x165c1f3833308e6 0xad201cc00f0b1a 0x1cd43ba80b10d6a) (w 0xb6415b837108e6 0x1de007841f00a6 0xbfc00380490591 0x11c416d831b008a))) (q (q (w 0xb6415b83710666 0x4541f38076808b 0xadc1b880390b4a 0x1b426b805305b2) (w 0x17c2cf800f083e 0x19a01cc00f07a2 0x4541138573045e 0xd440c7812e8093)) (q (w 0x1b425785a70b3a 0x3c00b80390516 0xccc1b883630576 0x3c23987350162) (w 0x20a01cc00f07a2 0x11c402282ff091e 0x1b41b18039087e 0x11cc00b8371083e)))))) (q (q (q (q (q (w 0xe61f3800f0666 0x1372022c2370b3d 0x57c27e83450026 0x9ec0dd80290186) (w 0x14e10a852e8027 0x17e12e827301f5 0xb2a033c4390231 0x8ec28e406d80ea)) (q (w 0x10643c240778466 0x16a2041c1bb0e16 0xcc2045c0cf0252 0x4940ce408d802a) (w 0x13340ce4091899a 0x1460638050812b 0x51a057c3a307e9 0x2ec43580dd0556))) (q (q (w 0x2ce1e080b90376 0x51a061c39b118d 0x31e1cd83ed0172 0x68a064c38903b1) (w 0x44044878502ca 0x32e0dd868703b2 0x168a06bc15d04d9 0x40e2d381018042)) (q (w 0xc3428e872b00e5 0x1712039c1bb0322 0xec42ce41078262 0xc9c1b281dc8223) (w 0x48e0e285d08233 0xb6209802d0829 0x49602981d9037a 0x462083c1070bad)))) (q (q (q (w 0x1a84363411981ae 0x10c408c41278476 0x177c01c85d68233 0x8ec21484628253) (w 0x172c01c85c4825f 0x5260dd888e8273 0x5563a1825f10fd 0x1f0c01481e70191)) (q (w 0x23c0dd818504ba 0x4440e140c98112 0x6ec3c083d88223 0x59601885be82b3) (w 0x18920b5c4810791 0x57a0b0c57302c2 0x4143e0417184ba 0x5c402a4105846a))) (q (q (w 0x1f1407f86870052 0x113202ac23704ba 0x8c07740ff8e06 0x41c2ea402381d2) (w 0x61e09185ce82e3 0x1144298823f03b1 0x7ac056866f0a56 0x9342ee40ad82a2)) (q (w 0x54609481710072 0x2024295841b02cd 0x2418041938e1a 0x32c06b8052833b) (w 0x6ec0c2843104a2 0x1672065c0390b52 0x68e06580d7857a 0x49621881190249))))) (q (q (q (q (w 0xc1c0c780270581 0x5e418a8311015a 0x2b60e18119024a 0x147c28b85410099) (w 0x1df41158397102a 0x68c05641198e1a 0x168c01c85a90196 0xc641128164815b)) (q (w 0x66c007835d0782 0x2b41a980010042 0xa541178158815b 0x32e12e87c5020a) (w 0xe408a82270b52 0x144c3be804c82b3 0xa14290851d0a8a 0x35a026c11501a6))) (q (q (w 0x168206bc0ad02b2 0x35c08a814f0326 0x35e01c85a9015a 0x32e08a82270195) (w 0x1362e680930099 0xf041408423015d 0x4540aa804d0002 0x35c05680cb0202)) (q (w 0x8d41178148809b 0x522056c1bb0f02 0xa54343815b04ae 0x45402480ad0536) (w 0xd72024c1bb0f02 0x13408180ad801e 0x5c2d2404d81ae 0x6142188052815f)))) (q (q (q (w 0x24c0dd85e702c2 0xe1a029c0af030e 0x30425d82f505c2 0x4943a188cb02f2) (w 0x105a060c3530862 0x960498027004a 0x61c04980530181 0x840914053815e)) (q (w 0x30612d81710002 0x54409c405380a6 0x14e060835300a6 0x9740d383e10975) (w 0xa414784e08197 0x3242b981850e16 0xa602981bb04ba 0xb43f1843b0581))) (q (q (w 0x139428885210a8a 0x9c08680ea8193 0x34c47d80c909f2 0x173a013c05306a6) (w 0xa40138111015e 0x150c2b04027809a 0x104c17b82a10792 0x97c25b84bb0902)) (q (w 0xf242f24029887a 0x10ec2a683430656 0x20c0658521002a 0xa412e81050d3e) (w 0x322041c4190126 0x20c01280af91f6 0xa401380930832 0x9e026805306a6))))))) (q (q (q (q (q (q (w 0x168a057c0d3015d 0x9405740c9833e 0x404980830052 0x13402980270192) (w 0x177400b85d2804b 0x7340ab40278072 0xfec1e783bd08c2 0x4fc264817d0452)) (q (w 0xdec2ec82dd0c22 0x96c010846d00fe 0x16a2013c027015a 0x9c19d8029801e) (w 0x13401280530516 0x17409540258b4e 0x9e269837b02de 0x19bc037805b0d1d))) (q (q (w 0x292026c63108ba 0xe42d140538382 0x3c2e9405b8b52 0x1be218844880bb) (w 0x19fa03fc05b004a 0x137c16880770726 0x2cc029808f0242 0xcc05c845d01ee)) (q (w 0x2d43d0830b0782 0x10442f6403388f6 0x1cc1df83ed0736 0x6ec06e82ab0312) (w 0x2ec35c813b027a 0x6040bf40538066 0x10d41ac841507ea 0x77411d85230fc6)))) (q (q (q (w 0x8c28b88a3001a 0x70410f80e901de 0x1ce1cd82488047 0x11f41c580b901f9) (w 0x3fa03bc3bb065e 0x6b4039807700f2 0x148427185050a4a 0xfc40b940778a46)) (q (w 0x6dc2684083886a 0x16742cf8579041a 0x20c360822d0926 0x7041e383e900ee) (w 0x14c0118113021e 0x94093802500fe 0x3b415f810c8047 0x23c10f88a30242))) (q (q (w 0xfb4063836080a7 0x22dc0a340838556 0x23c0c584130242 0x14c07382ab0112) (w 0x1e411d84a0814b 0x644052843500ee 0x44c07382ab0106 0x94011808f00a6)) (q (w 0x59a011c07f078e 0x4340764053877e 0x1cc0a381211146 0x224047839b0726) (w 0x7040c8811500a6 0x5a4024818302a6 0x8dc08a87b706b6 0x9403f80330046))))) (q (q (q (q (w 0xb8c21384088047 0x75404a85a88067 0x402e85a50b3e 0x8c012807f00de) (w 0x1b74133878e8093 0x431b83c7083a 0x940248023046e 0x168400b85a280a7)) (q (w 0x1694029809300ef 0x1ec03b40798046 0x94024807900a6 0x1a011c0230b4a) (w 0x1db41f287b901b2 0xd3c1d481950572 0x11b419983710e2a 0x8e0118588804b))) (q (q (w 0x2f2024c1050195 0x8dc20e81f3010e 0x15c108887280a7 0x1e60a5802280ef) (w 0x1ee1a9805302c9 0x1fe011819701e9 0x4401180e50489 0x460dd81d903ae)) (q (w 0x86408e837f0369 0xdfc08e80428107 0xdfc02281768087 0x11601085a70046) (w 0x114021c2190085 0x14a022c02300ae 0x11401185c506fe 0x8c02b80430206)))) (q (q (q (w 0x344028807e808b 0x742d240518046 0x186404c8096803b 0x39430f80cd0652) (w 0x8c02285cb0b6e 0xdfc022807a80a7 0xe82022c0530046 0xe6c42c812d010e)) (q (w 0x8c1bf8385071e 0xc4c157407b846e 0x1e8c03d83bf07ee 0xdfc028810f00ae) (w 0x74028c0230422 0xf14011804500a6 0x1162d180230106 0x101416b85050519))) (q (q (w 0x4403282630f42 0x12e43ff8337059e 0x19fa008c3c108f6 0x8dc3a7812f080a) (w 0x1ffc07b80110b6e 0x4623d833b0782 0x84257811f004d 0x11400885a50046)) (q (w 0xf1401180570086 0x74028859e8023 0x50a00ec0230022 0x7404f85a50782) (w 0x8c0088211008a 0xcd2008c5a3078a 0x441b7401d801e 0x441a9805a8023)))))) (q (q (q (q (q (w 0x39402a859c804f 0xdcc02f40438046 0x44013859f0046 0x21ec2b940278b3a) (w 0x10ec2d0815f0026 0x8c07281850092 0x4412e83530376 0xd4c02d859d004e)) (q (w 0x17a009c59f0022 0x9e011801106f2 0x15ec18781ab0c91 0xf5c00d823d07fa) (w 0x16f41bb82c3023e 0x9c2df80230022 0xb1c36540278026 0x8c161811f0036))) (q (q (w 0x4c01385c70b92 0x441a9805b0022 0x441a980428027 0xd4c02d80130b3e) (w 0x1e400840138022 0xe404540138026 0x8c00dc3790422 0x92008c0110026)) (q (w 0xabc36440138e32 0xd7c45e82408047 0x3ea012c01104ba 0x10c412e826f0162) (w 0x10e05d80aa804f 0xe64120843104a1 0x1c0a022c01102ba 0xfe41e181d3018a)))) (q (q (q (w 0x1c6c05b804507ea 0x199c3868071052a 0x792022c11504ba 0x440ef40498022) (w 0x14e008809c80a3 0x2a202ac0110141 0x440e540578022 0x1c6008813280bf)) (q (w 0x10fa03cc011076d 0x440e3407b8022 0x20e008863e80ff 0x1102044c0110b5d) (w 0x44221408b8022 0x660088018811f 0x5d2049c0110889 0x4412340958022))) (q (q (w 0x2660088198812f 0x42a04ec0110539 0x44156409f8022 0x29600884708143) (w 0xc7a054c01108f1 0x4401b40ab8022 0xd60088034806f 0x182057c01108a9)) (q (w 0x4410b40618022 0x2d600883948167 0xea031c01100c5 0x441ef403b8022) (w 0x29e00880a68173 0x3ca020c0110081 0x4410940bd8022 0x3260088136818f))))) (q (q (q (q (w 0x822001c0110005 0x4409a40cb8022 0x28e00880a2819b 0x5ea002c0110009) (w 0x4443b40d18022 0x12e008804a81a7 0x3d2008c011007d 0x27c2ff800700a6)) (q (w 0xdd4013403f808e 0x137406282b0808f 0x9ac1e4855f0ace 0x113c240841305ee) (w 0x12dc385865d016e 0x1762029c431106e 0x37c003400f801e 0x1541aa80a506e2))) (q (q (w 0x1a009c0130e32 0x15603d80ab0142 0x32c02580af011d 0x27e070847700f6) (w 0x1ec02b80c90091 0x51404b80548093 0x1400481fb0282 0x13205bc0cb00fe)) (q (w 0x13620e88ab120a 0x3162ce8371004d 0x18a012c8870049 0x58c2bf811b017a) (w 0x9206bc5b904ba 0x9608a818d00fa 0x16e412e80d70b22 0x22401f407d818a)))) (q (q (q (w 0x16042c9811b06fe 0x974012825d02c6 0x169403e85bb0b9a 0x7b410040258b3e) (w 0x1fc10880d500fb 0x38403e408988ee 0x9403f84770196 0x2d42a880b680fb)) (q (w 0x28c116872701e2 0x97c06140a38b26 0x20434987550f42 0x2dc2eb847b009a) (w 0xc0658049035e 0x1f42e285cd0baa 0x18a012c02500fe 0x9740b180bd055e))) (q (q (w 0xbea026c59d0b12 0x2f4031810f0236 0x1342de825d0b2a 0x4643be8058809b) (w 0x114404870d04b2 0x9740294045822a 0x9402680450b7a 0x6c2c440458b3e)) (q (w 0xfe41e181d2809b 0x144166808707ea 0xa540668005045a 0x3840ff82550012) (w 0x1fc19d804d0196 0x114001802508ee 0x262d1859f0b4a 0x31c0d980cd0299))))))))) (q (q (q (q (q (q (w 0x1160648050804b 0x11dc025801100a9 0x1622026c0c700fe 0x4c2d340518082) (w 0x1c02b804480ab 0x15602a85a0808b 0x1e8401a83090185 0x37c1dc806500d6)) (q (w 0x17c068403588f6 0xdc401a803b000e 0x1674199847b014a 0x1542d0804d018e) (w 0x11201ac00900a2 0xd42d2403b8156 0x1b417a8296806b 0x1360288008808b))) (q (q (w 0xcf412881130089 0xa2c218821b00ea 0xd601a804d0012 0x2401a80b90b39) (w 0xea004c5a30b4a 0x32c0a08145012e 0x11601085c8806b 0x13600480210169)) (q (w 0x11402685370011 0x241a9836f0012 0x1360658142808b 0xd4c02281650782) (w 0x18ec2cf40458012 0x26a02ac0450012 0xf0442887270546 0x15402bc41d08f6)))) (q (q (q (w 0x22022c0450012 0x10c0284055878a 0x2402b80450012 0x134018404380aa) (w 0xd4c17583c10632 0x2402080010b22 0x6e2018c043008a 0x400f40418082)) (q (w 0x104249805706a6 0x2402280430062 0x1b7c3cc40098b4a 0x47c06780a901f2) (w 0x11aa00fc377017a 0x1c19c80db108e 0x32c02580050142 0xc603c807f08ee))) (q (q (w 0x674020c141012d 0x10e03f80050062 0x5e1f48017030d 0xc404b88170131) (w 0x17242db84770196 0x47c1be8424808b 0xfa406083ee8097 0x2f4025404d86a6)) (q (w 0xdd41c085928097 0x47c05e803e80a3 0x164a01fc00900a2 0x24028803f004e) (w 0x16ec00f858c804f 0x1dc013c009004e 0x164a01fc00900a2 0xfe013803f0086))))) (q (q (q (q (w 0xb7c118823900cd 0x10742e6816d0d1e 0x2d401384af0146 0x2242c4403f807e) (w 0x22013c027007e 0xb201fc59d008e 0x10c417e833d1132 0x10e0f4802d8006)) (q (w 0x14c2e6403f807e 0x9c00483e90206 0x3ba023c25d007e 0x1c400680d30522) (w 0x1d04207850b089a 0x8c411c864b09c6 0x118c1c18439086e 0x9c22e86310d1e))) (q (q (w 0x36023841d04ba 0x16ea013c2f100d9 0x36021803f001a 0x24098801f0b1d) (w 0xbdc0b5401f816a 0x241f4865d096e 0xb4c034403f8862 0x139429381ad002e)) (q (w 0x5c013844a802f 0x19dc2188107003e 0x24006833d00ea 0x14842a6803f03de) (w 0x19dc19e807504a2 0x16fa00bc431082a 0x3400b85b70262 0x142c03840178012)))) (q (q (q (w 0x64012401f89c6 0x38c022801100c2 0x32c23b81e90166 0x24083801703da) (w 0x682006c06f001a 0x10c4006826f04ba 0x5e0068009009a 0xd4c00b802d02c9)) (q (w 0x34004804d001a 0x4401d400980de 0x164c01c8598801b 0x4c2d140118012) (w 0x4e1e280090252 0x400bc00900b5 0x2400980288033 0x1cc05f864a8027))) (q (q (w 0x1cec46440258726 0x1df418b802507ea 0xa22012c42d05fa 0x54198801f062a) (w 0x9608b8024804f 0x2f4041837f0046 0x1622011c0010b12 0x4c01185a50096)) (q (w 0x2400b800100ba 0x1cc10540238b3a 0x9401e84f109da 0x1df417e80ed0016) (w 0x2e10280bb022a 0x128423e8741073d 0x7c11c86930512 0x1d400a841d120a)))))) (q (q (q (q (w 0x107431b840b078e 0x8c2ce800b0002 0x13a000c0170026 0xd402485d90aa2) (w 0x24065807f013e 0xc402081088017 0x1fc008800b015a 0x2b2005c009016a)) (q (w 0x2d400583530042 0x15443e3400b8012 0x29c02480930bb2 0x32c03f807b013e) (w 0x6c00740138012 0x3e00480110026 0x2bc003809d0d85 0x11d40fe8145000f))) (q (q (w 0x12403d82650b32 0x46004807f0196 0x29c2a88085011d 0x1fc03d80490022) (w 0x3c00e80090196 0x24000828b0016 0x11d413f81fc8017 0x4a42ec8005006a)) (q (w 0x1600480cb00fe 0x8040478145015d 0x11d403d80cb00fe 0x840d780090bbe) (w 0x32c024809f000a 0x16a2002c00100fe 0x1ec003400f8012 0x1ad404a400788ea)))) (q (q (q (w 0x51410081fd0162 0x124c0078475000e 0xa2c03d8049000a 0x400180cb00fe) (w 0x600480290016 0x9fc066802b0115 0x51410081fd005e 0x1fc03d8049000e)) (q (w 0x102a001c4750196 0x107431b83c7011a 0xcc23f8026800b 0xf1c00284090816) (w 0x1620e82a300ea 0x1672000c0010b3d 0x5c01083ef000a 0x2402e800f0072))) (q (w 0x17400080910b4a 0x32000c009001e 0x32c23a8003006e 0x24007805d0002) (w 0x32 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h20 h28 h44 h58 h59 h64 h78 h79 h100 h116 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3941 u14 14) u78 78)
  have u81 := (R (R Z3942 u14 14) u78 78)
  have u84 := (R (R (R Z3943 u14 14) u20 20) u78 78)
  have u33 := (R (R Z3947 u14 14) u78 78)
  have u97 := (R (R Z3948 u14 14) u78 78)
  have u53 := (R (R Z3955 u14 14) u78 78)
  have u117 := (R (R Z3956 u14 14) u78 78)
  have u115 := (R u116 (R u100 (R u84 Z2683 84) 100) 116)
  have u114 := (R u116 (R u100 (R u84 Z2689 84) 100) 116)
  have u120 := (R u116 (R u100 (R u84 Z2692 84) 100) 116)
  have u124 := (R u116 (R u100 (R u84 Z2693 84) 100) 116)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u50 := (R (R (R Z3953 u14 14) u78 78) u114 114)
  have u51 := (R (R (R Z3954 u14 14) u78 78) u115 115)
  have u56 := (R (R (R Z3957 u14 14) u78 78) u120 120)
  have u49 := (R u57 (R u51 (R u50 Z2490 50) 51) 57)
  have u113 := (R (R (R (R (R Z2537 u81 81) u97 97) u114 114) u115 115) u117 117)
  have good : Claims4 f s2720090 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1391,Z2485,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u65 Z437 65),(R u79 Z1595 79),(R u57 Z3117 57),(R u65 Z437 65)⟩,⟨(R u79 Z656 79),(R u101 Z1985 101),Z3427,(R u79 Z656 79)⟩,⟨(R u21 Z1130 21),(R u100 Z2267 100),Z3908,(R u21 Z1130 21)⟩⟩,⟨⟨Z88,(R u21 Z1458 21),(R u56 (R u50 Z2766 50) 56),Z88⟩,⟨Z495,Z1653,(R (R (R Z3184 u58 58) u64 64) u190 190),Z495⟩,⟨(R u79 Z811 79),(R u100 Z2048 100),Z3524,(R u79 Z811 79)⟩,⟨(R u85 Z1171 85),(R Z2353 u14 14),(R (R Z3950 u14 14) u78 78),(R u85 Z1171 85)⟩⟩,⟨⟨Z172,(R Z1525 u14 14),(R u56 Z2862 56),Z172⟩,⟨(R Z533 u15 15),(R (R Z1787 u33 33) u36 36),Z3260,(R Z533 u15 15)⟩,⟨(R u84 Z967 84),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3644,(R u84 Z967 84)⟩,⟨(R u57 Z1248 57),Z2388,Z4064,(R u57 Z1248 57)⟩⟩,⟨⟨(R u79 Z331 79),Z1566,(R u121 Z2937 121),(R u79 Z331 79)⟩,⟨(R u79 Z557 79),(R u37 Z1908 37),Z3322,(R u79 Z557 79)⟩,⟨(R u21 Z1081 21),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3753,(R u21 Z1081 21)⟩,⟨Z1336,(R u79 Z2421 79),Z1336,Z1336⟩⟩⟩,⟨⟨⟨Z35,(R u84 Z1422 84),(R (R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58) u178 178),Z35⟩,⟨Z462,(R u79 Z1599 79),(R u121 Z3132 121),Z462⟩,⟨(R u79 Z772 79),(R u101 Z1997 101),Z3471,(R u79 Z772 79)⟩,⟨(R u21 Z1141 21),(R u37 Z2290 37),(R (R Z3918 u14 14) u78 78),(R u21 Z1141 21)⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1487 85),(R u50 Z2771 50),(R u1 Z102 1)⟩,⟨Z505,Z1657,Z3208,Z505⟩,⟨Z821,(R u57 Z2067 57),Z3560,Z821⟩,⟨(R u56 Z1197 56),Z2361,(R (R Z3960 u14 14) u78 78),(R u56 Z1197 56)⟩⟩,⟨⟨(R u100 (R u84 Z177 84) 100),Z1537,(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184),(R u100 (R u84 Z177 84) 100)⟩,⟨Z542,(R u100 Z1866 100),Z3293,Z542⟩,⟨(R u116 (R u84 Z1024 84) 116),Z2164,Z3663,(R u116 (R u84 Z1024 84) 116)⟩,⟨(R u121 Z1268 121),(R Z2404 u15 15),Z4077,(R u121 Z1268 121)⟩⟩,⟨⟨Z370,(R Z1579 u15 15),(R u121 Z2944 121),Z370⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u101 Z1933 101),Z3328,(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨(R u21 Z1085 21),Z2220,Z3823,(R u21 Z1085 21)⟩,⟨Z1341,Z2435,Z1341,Z1341⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u84 Z1428 84),(R u51 Z2613 51),(R u1 Z43 1)⟩,⟨Z474,Z1620,(R u121 Z3144 121),Z474⟩,⟨Z794,(R u56 Z2019 56),Z3500,Z794⟩,⟨(R Z1154 u151 151),Z2330,Z3929,(R Z1154 u151 151)⟩⟩,⟨⟨(R u65 Z117 65),Z1504,(R u56 (R u51 Z2811 51) 56),(R u65 Z117 65)⟩,⟨Z512,Z1730,Z3226,Z512⟩,⟨(R u50 Z903 50),(R u57 Z2080 57),Z3603,(R u50 Z903 50)⟩,⟨(R u84 Z1214 84),Z2372,Z4041,(R u84 Z1214 84)⟩⟩,⟨⟨(R u100 Z182 100),(R Z1547 u78 78),(R u57 Z2925 57),(R u100 Z182 100)⟩,⟨Z546,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R Z3311 u120 120) u124 124),Z546⟩,⟨(R u21 Z1050 21),Z2169,Z3670,(R u21 Z1050 21)⟩,⟨Z1288,(R u79 Z2412 79),Z4122,Z1288⟩⟩,⟨⟨Z403,Z1584,(R u121 Z2982 121),Z403⟩,⟨Z612,(R u37 Z1959 37),Z3359,Z612⟩,⟨(R u85 Z1105 85),(R u100 Z2251 100),Z3870,(R u85 Z1105 85)⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),Z2450,(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u84 Z1437 84),(R (R (R (R u51 Z2619 51) u52 52) u59 59) u179 179),(R u65 Z64 65)⟩,⟨(R Z481 u14 14),(R (R (R Z1631 u28 28) u64 64) u160 160),Z3178,(R Z481 u14 14)⟩,⟨(R (R Z798 u14 14) u15 15),(R u56 Z2031 56),Z3517,(R (R Z798 u14 14) u15 15)⟩,⟨(R u85 Z1166 85),Z2341,Z3939,(R u85 Z1166 85)⟩⟩,⟨⟨(R u65 Z129 65),Z1515,(R u56 Z2815 56),(R u65 Z129 65)⟩,⟨Z521,(R u100 Z1753 100),(R (R (R Z3234 u59 59) u64 64) u191 191),Z521⟩,⟨Z936,(R u121 Z2106 121),Z3611,Z936⟩,⟨Z1235,Z2382,Z4054,Z1235⟩⟩,⟨⟨(R (R Z269 u5 5) u14 14),Z1557,(R u121 Z2931 121),(R (R Z269 u5 5) u14 14)⟩,⟨(R u79 Z551 79),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3317,(R u79 Z551 79)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2188,Z3745,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2416,Z4132,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u1 Z414 1),Z1588,Z3105,(R u1 Z414 1)⟩,⟨Z616,(R u37 Z1970 37),Z3417,Z616⟩,⟨(R u85 Z1109 85),(R u100 Z2258 100),(R (R Z3896 u14 14) u78 78),(R u85 Z1109 85)⟩,⟨Z1384,(R (R (R Z2461 u44 44) u64 64) u176 176),Z1384,Z1384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1392,Z2486,(R u65 Z19 65)⟩,⟨(R u65 Z443 65),(R u79 Z1596 79),(R u57 Z3118 57),(R u65 Z443 65)⟩,⟨(R (R Z669 u69 69) u78 78),(R u101 Z1986 101),Z3430,(R (R Z669 u69 69) u78 78)⟩,⟨(R u21 Z1131 21),(R u37 Z2278 37),Z3909,(R u21 Z1131 21)⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1461 21),(R u56 Z2767 56),(R u1 Z90 1)⟩,⟨Z499,Z1654,Z3205,Z499⟩,⟨(R u79 Z812 79),(R u100 Z2050 100),Z3525,(R u79 Z812 79)⟩,⟨Z1182,(R Z2354 u14 14),(R (R Z3951 u14 14) u78 78),Z1182⟩⟩,⟨⟨(R u84 Z173 84),Z1527,(R u56 Z2869 56),(R u84 Z173 84)⟩,⟨(R Z534 u15 15),(R u100 Z1796 100),Z3261,(R Z534 u15 15)⟩,⟨(R u84 Z968 84),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3645,(R u84 Z968 84)⟩,⟨(R u57 Z1251 57),Z2390,Z4068,(R u57 Z1251 57)⟩⟩,⟨⟨(R u79 Z334 79),Z1571,(R u121 Z2938 121),(R u79 Z334 79)⟩,⟨Z558,(R u37 Z1910 37),Z3323,Z558⟩,⟨(R u21 Z1082 21),Z2217,Z3755,(R u21 Z1082 21)⟩,⟨Z1337,Z2425,Z1337,Z1337⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1423,(R (R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58) u178 178),(R u1 Z37 1)⟩,⟨Z463,Z1606,(R u121 Z3137 121),Z463⟩,⟨(R u79 Z773 79),(R u101 Z1998 101),Z3488,(R u79 Z773 79)⟩,⟨(R u21 Z1142 21),(R Z2299 u173 173),Z3923,(R u21 Z1142 21)⟩⟩,⟨⟨(R u1 Z103 1),Z1496,(R (R (R Z2801 u114 114) u117 117) u120 120),(R u1 Z103 1)⟩,⟨(R Z506 u78 78),Z1658,Z3209,(R Z506 u78 78)⟩,⟨Z822,(R u57 Z2070 57),Z3561,Z822⟩,⟨(R u56 Z1202 56),Z2366,Z4034,(R u56 Z1202 56)⟩⟩,⟨⟨Z178,Z1539,(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),Z178⟩,⟨(R u79 Z543 79),(R u37 Z1873 37),Z3294,(R u79 Z543 79)⟩,⟨(R u116 (R u84 Z1031 84) 116),Z2165,Z3665,(R u116 (R u84 Z1031 84) 116)⟩,⟨(R u121 Z1271 121),(R Z2406 u15 15),Z4078,(R u121 Z1271 121)⟩⟩,⟨⟨(R Z376 u136 136),Z1580,(R u121 (R Z2945 u113 113) 121),(R Z376 u136 136)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u101 Z1937 101),Z3351,(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨(R Z1102 u150 150),Z2221,Z3854,(R Z1102 u150 150)⟩,⟨Z1352,Z2437,Z1352,Z1352⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u84 Z1431 84),(R (R (R (R u51 (R Z2615 u49 49) 51) u52 52) u59 59) u179 179),(R u1 Z44 1)⟩,⟨Z475,(R (R (R Z1628 u28 28) u64 64) u160 160),Z3158,Z475⟩,⟨Z795,Z2020,Z3501,Z795⟩,⟨(R u85 Z1156 85),Z2332,Z3930,(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z118 65),Z1507,(R u56 (R u51 Z2812 51) 56),(R u65 Z118 65)⟩,⟨Z515,(R u50 Z1732 50),Z3227,Z515⟩,⟨(R (R Z904 u17 17) u20 20),(R u121 Z2093 121),Z3608,(R (R Z904 u17 17) u20 20)⟩,⟨(R u84 Z1219 84),(R Z2377 u78 78),Z4048,(R u84 Z1219 84)⟩⟩,⟨⟨(R u84 Z184 84),(R Z1550 u78 78),(R u57 Z2928 57),(R u84 Z184 84)⟩,⟨Z547,(R u101 Z1889 101),(R (R Z3312 u120 120) u124 124),Z547⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2170,Z3690,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1293,Z2413,Z4123,Z1293⟩⟩,⟨⟨Z404,(R u79 Z1585 79),(R u121 Z3037 121),Z404⟩,⟨Z613,(R u37 Z1960 37),Z3375,Z613⟩,⟨(R u85 Z1106 85),Z2253,Z3871,(R u85 Z1106 85)⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z2456 u44 44) u64 64) u176 176),(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z1443 u124 124),Z2753,(R u65 Z66 65)⟩,⟨(R Z484 u14 14),(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R Z3179 u58 58) u64 64) u190 190),(R Z484 u14 14)⟩,⟨(R u79 Z808 79),(R Z2033 u36 36),Z3519,(R u79 Z808 79)⟩,⟨(R u85 Z1168 85),Z2343,(R (R Z3944 u14 14) u78 78),(R u85 Z1168 85)⟩⟩,⟨⟨Z139,Z1518,(R u51 Z2823 51),Z139⟩,⟨Z522,Z1765,(R (R (R Z3236 u59 59) u64 64) u191 191),Z522⟩,⟨(R u51 Z954 51),Z2117,Z3612,(R u51 Z954 51)⟩,⟨(R u57 Z1239 57),Z2383,Z4055,(R u57 Z1239 57)⟩⟩,⟨⟨Z285,Z1558,(R u121 Z2933 121),Z285⟩,⟨Z554,Z1905,Z3318,Z554⟩,⟨(R u21 Z1077 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3746,(R u21 Z1077 21)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R u79 Z2417 79),Z4139,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u1 Z420 1),(R u79 Z1589 79),(R u57 Z3106 57),(R u1 Z420 1)⟩,⟨Z617,(R u37 Z1971 37),Z3420,Z617⟩,⟨(R u85 Z1110 85),(R u100 Z2260 100),Z3902,(R u85 Z1110 85)⟩,⟨Z1388,Z2482,Z1388,Z1388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1393,Z2487,(R u65 Z25 65)⟩,⟨Z455,Z1597,(R u57 Z3124 57),Z455⟩,⟨(R u79 Z751 79),(R u101 Z1987 101),Z3447,(R u79 Z751 79)⟩,⟨(R u21 Z1133 21),(R u37 Z2284 37),Z3916,(R u21 Z1133 21)⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1462 21),(R u56 Z2768 56),(R u1 Z91 1)⟩,⟨Z500,Z1655,Z3206,Z500⟩,⟨(R u79 Z813 79),(R u100 Z2055 100),Z3545,(R u79 Z813 79)⟩,⟨(R u56 Z1191 56),Z2356,(R (R Z3952 u14 14) u78 78),(R u56 Z1191 56)⟩⟩,⟨⟨(R u84 Z175 84),Z1530,(R u56 Z2875 56),(R u84 Z175 84)⟩,⟨(R u79 Z539 79),(R u100 Z1800 100),Z3262,(R u79 Z539 79)⟩,⟨(R u84 Z970 84),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3649,(R u84 Z970 84)⟩,⟨(R Z1256 u17 17),Z2394,Z4069,(R Z1256 u17 17)⟩⟩,⟨⟨(R u79 Z343 79),(R Z1574 u15 15),(R u121 Z2940 121),(R u79 Z343 79)⟩,⟨Z565,(R u37 Z1911 37),Z3325,Z565⟩,⟨(R u21 Z1083 21),Z2218,Z3756,(R u21 Z1083 21)⟩,⟨Z1338,(R u79 Z2426 79),Z1338,Z1338⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u84 Z1425 84),(R (R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58) u178 178),(R u1 Z38 1)⟩,⟨Z469,Z1609,(R u121 Z3138 121),Z469⟩,⟨(R u79 Z775 79),(R u101 Z2000 101),Z3491,(R u79 Z775 79)⟩,⟨(R u21 Z1143 21),Z2325,Z3924,(R u21 Z1143 21)⟩⟩,⟨⟨(R u1 Z104 1),Z1500,(R (R (R Z2802 u114 114) u117 117) u120 120),(R u1 Z104 1)⟩,⟨(R Z507 u78 78),Z1712,Z3210,(R Z507 u78 78)⟩,⟨Z883,(R u57 Z2074 57),Z3598,Z883⟩,⟨(R Z1203 u20 20),Z2367,Z4035,(R Z1203 u20 20)⟩⟩,⟨⟨(R u100 Z180 100),Z1541,(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184),(R u100 Z180 100)⟩,⟨(R u79 Z544 79),(R u37 Z1875 37),Z3300,(R u79 Z544 79)⟩,⟨(R u84 Z1036 84),Z2166,Z3666,(R u84 Z1036 84)⟩,⟨(R u121 Z1274 121),Z2409,Z4114,(R u121 Z1274 121)⟩⟩,⟨⟨Z400,(R u79 Z1582 79),(R u121 Z2978 121),Z400⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u101 Z1939 101),Z3353,(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨(R u85 Z1103 85),Z2222,Z3866,(R u85 Z1103 85)⟩,⟨Z1353,Z2439,Z1353,Z1353⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1432,(R (R (R (R u51 (R Z2616 u49 49) 51) u52 52) u59 59) u179 179),(R u1 Z45 1)⟩,⟨Z479,(R (R (R Z1629 u28 28) u64 64) u160 160),Z3166,Z479⟩,⟨Z796,(R u56 Z2025 56),Z3505,Z796⟩,⟨(R u85 Z1157 85),Z2335,Z3931,(R u85 Z1157 85)⟩⟩,⟨⟨(R u65 Z126 65),Z1511,(R u56 (R u51 Z2813 51) 56),(R u65 Z126 65)⟩,⟨Z516,(R (R Z1734 u33 33) u36 36),(R (R (R Z3232 u59 59) u64 64) u191 191),Z516⟩,⟨(R u84 Z920 84),(R u121 Z2100 121),Z3609,(R u84 Z920 84)⟩,⟨(R u84 Z1220 84),(R Z2379 u78 78),Z4049,(R u84 Z1220 84)⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),Z1553,(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u185 185),(R u100 (R u84 Z186 84) 100)⟩,⟨Z548,(R u101 Z1891 101),(R (R Z3315 u120 120) u124 124),Z548⟩,⟨(R u85 Z1060 85),Z2181,Z3696,(R u85 Z1060 85)⟩,⟨Z1305,Z2414,Z4124,Z1305⟩⟩,⟨⟨Z405,Z1586,(R u121 Z3038 121),Z405⟩,⟨Z614,(R u37 Z1961 37),Z3412,Z614⟩,⟨(R u85 Z1107 85),(R u100 Z2254 100),Z3872,(R u85 Z1107 85)⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z2458 u44 44) u64 64) u176 176),(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z1365 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u21 Z1449 21),(R u56 (R u50 Z2764 50) 56),(R u65 Z69 65)⟩,⟨Z488,Z1634,(R (R (R Z3180 u58 58) u64 64) u190 190),Z488⟩,⟨(R u79 Z809 79),(R u100 Z2042 100),Z3521,(R u79 Z809 79)⟩,⟨(R u85 Z1169 85),Z2346,(R (R Z3945 u14 14) u78 78),(R u85 Z1169 85)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),(R Z1521 u14 14),(R u51 Z2824 51),(R (R Z164 u20 20) u36 36)⟩,⟨Z528,(R u51 Z1782 51),Z3258,Z528⟩,⟨(R u51 Z956 51),Z2135,Z3613,(R u51 Z956 51)⟩,⟨(R u57 Z1242 57),Z2385,Z4056,(R u57 Z1242 57)⟩⟩,⟨⟨Z289,Z1560,(R u121 Z2934 121),Z289⟩,⟨(R u79 Z555 79),(R u37 Z1906 37),Z3319,(R u79 Z555 79)⟩,⟨(R u21 Z1078 21),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3749,(R u21 Z1078 21)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R u79 Z2418 79),Z4140,(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R Z429 u137 137),(R u79 Z1591 79),(R u57 Z3111 57),(R Z429 u137 137)⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u37 Z1972 37),Z3424,(R (R (R Z639 u5 5) u14 14) u15 15)⟩,⟨(R u85 Z1111 85),Z2262,Z3903,(R u85 Z1111 85)⟩,⟨Z1389,Z2483,Z1389,Z1389⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1421,(R u50 Z2560 50),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z459,(R u79 Z1598 79),(R Z3129 u53 53),Z459⟩,⟨(R u79 Z756 79),(R u101 Z1996 101),Z3449,(R u79 Z756 79)⟩,⟨(R u21 Z1140 21),(R u37 Z2287 37),Z3917,(R u21 Z1140 21)⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1475 85),(R u50 Z2770 50),(R u1 Z92 1)⟩,⟨Z501,Z1656,Z3207,Z501⟩,⟨Z820,Z2064,Z3546,Z820⟩,⟨Z1196,Z2358,(R (R Z3959 u14 14) u78 78),Z1196⟩⟩,⟨⟨(R u100 Z176 100),Z1533,(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184),(R u100 Z176 100)⟩,⟨Z541,(R u116 (R u100 Z1850 100) 116),Z3263,Z541⟩,⟨(R (R Z988 u81 81) u115 115),Z2161,Z3661,(R (R Z988 u81 81) u115 115)⟩,⟨(R u121 Z1265 121),Z2399,Z4070,(R u121 Z1265 121)⟩⟩,⟨⟨(R Z349 u69 69),(R Z1577 u15 15),(R u121 Z2941 121),(R Z349 u69 69)⟩,⟨Z566,(R u37 Z1913 37),Z3327,Z566⟩,⟨(R u21 Z1084 21),Z2219,Z3757,(R u21 Z1084 21)⟩,⟨Z1340,(R u79 Z2427 79),Z1340,Z1340⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1426,(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),(R u1 Z39 1)⟩,⟨Z473,Z1614,(R u121 Z3143 121),Z473⟩,⟨Z777,Z2011,Z3495,Z777⟩,⟨(R u21 Z1144 21),Z2329,Z3925,(R u21 Z1144 21)⟩⟩,⟨⟨(R u65 Z116 65),Z1501,Z2806,(R u65 Z116 65)⟩,⟨(R Z510 u78 78),(R u50 Z1729 50),Z3211,(R Z510 u78 78)⟩,⟨(R u50 Z901 50),(R u57 Z2076 57),Z3602,(R u50 Z901 50)⟩,⟨(R u84 Z1213 84),Z2369,Z4040,(R u84 Z1213 84)⟩⟩,⟨⟨(R u84 Z181 84),Z1544,(R u57 Z2924 57),(R u84 Z181 84)⟩,⟨(R u79 Z545 79),(R u37 Z1879 37),Z3306,(R u79 Z545 79)⟩,⟨(R u21 Z1044 21),Z2167,Z3668,(R u21 Z1044 21)⟩,⟨(R u121 Z1277 121),Z2411,Z4115,(R u121 Z1277 121)⟩⟩,⟨⟨Z401,Z1583,(R u121 Z2979 121),Z401⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1957,Z3357,(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨(R u85 Z1104 85),Z2250,Z3868,(R u85 Z1104 85)⟩,⟨Z1358,Z2444,Z1358,Z1358⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u84 Z1434 84),(R (R (R (R u51 (R Z2618 u49 49) 51) u52 52) u59 59) u179 179),(R u65 Z63 65)⟩,⟨(R Z480 u14 14),(R (R Z1630 u64 64) u160 160),Z3168,(R Z480 u14 14)⟩,⟨Z797,Z2026,Z3506,Z797⟩,⟨(R u85 Z1159 85),Z2340,Z3938,(R u85 Z1159 85)⟩⟩,⟨⟨(R u65 Z128 65),Z1513,(R u56 Z2814 56),(R u65 Z128 65)⟩,⟨Z520,(R u100 Z1749 100),(R (R (R Z3233 u59 59) u64 64) u191 191),Z520⟩,⟨(R u84 Z923 84),(R u121 Z2102 121),Z3610,(R u84 Z923 84)⟩,⟨(R u84 Z1225 84),(R Z2380 u78 78),Z4050,(R u84 Z1225 84)⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),Z1554,(R u121 Z2930 121),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u79 Z550 79),(R u101 Z1895 101),(R (R Z3316 u120 120) u124 124),(R u79 Z550 79)⟩,⟨(R u85 Z1066 85),Z2185,Z3742,(R u85 Z1066 85)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R u79 Z2415 79),Z4131,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u1 Z408 1),(R u79 Z1587 79),(R u121 Z3041 121),(R u1 Z408 1)⟩,⟨Z615,(R u37 Z1969 37),Z3415,Z615⟩,⟨(R u85 Z1108 85),Z2256,Z3895,(R u85 Z1108 85)⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z2460 u44 44) u64 64) u176 176),(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z1366 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u21 Z1456 21),(R u56 (R u50 Z2765 50) 56),(R u65 Z70 65)⟩,⟨Z489,Z1647,(R (R (R Z3181 u58 58) u64 64) u190 190),Z489⟩,⟨(R u79 Z810 79),(R u100 Z2044 100),Z3522,(R u79 Z810 79)⟩,⟨(R u85 Z1170 85),(R Z2351 u14 14),(R (R Z3946 u14 14) u78 78),(R u85 Z1170 85)⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),(R Z1524 u14 14),(R (R (R Z2855 u115 115) u117 117) u120 120),(R (R Z165 u20 20) u36 36)⟩,⟨Z532,(R u51 Z1785 51),Z3259,Z532⟩,⟨(R (R Z957 u17 17) u20 20),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3632,(R (R Z957 u17 17) u20 20)⟩,⟨(R u57 Z1245 57),Z2387,Z4063,(R u57 Z1245 57)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z1562,(R u121 Z2935 121),(R (R Z298 u69 69) u78 78)⟩,⟨(R u79 Z556 79),(R u37 Z1907 37),Z3321,(R u79 Z556 79)⟩,⟨(R u21 Z1080 21),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3752,(R u21 Z1080 21)⟩,⟨Z1335,Z2420,Z4167,Z1335⟩⟩,⟨⟨(R u65 Z434 65),Z1592,(R u57 Z3112 57),(R u65 Z434 65)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u37 Z1974 37),Z3425,(R (R (R Z642 u5 5) u14 14) u15 15)⟩,⟨(R u85 Z1112 85),(R u100 Z2264 100),Z3907,(R u85 Z1112 85)⟩,⟨Z1390,Z2484,Z1390,Z1390⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)

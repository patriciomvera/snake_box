import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2298062 : Store4 := (node (node (node (node (node (lf 155653) (lf 35736342749209) (lf 127007486189767) (lf 3350935)) (node (lf 92919001391241) (lf 26940786663461) (lf 44535388905489) (lf 3473729)) (node (lf 10182728842672787832836) (lf 11879653521) (lf 53332690001999) (lf 100066161770526)) (node (lf 50029859676187) (lf 69823350956087) (lf 598057) (lf 50029859676187))) (node (node (lf 11074084997) (lf 88521357631641) (lf 936859236700815496) (lf 3211543)) (node (lf 112711552868493) (lf 4094042157) (lf 123709085524113) (lf 3342673)) (node (lf 30238247673863) (lf 1396146124410372118) (lf 140202833862871) (lf 139652339056726)) (node (lf 981886983952621714) (lf 106115691372719) (lf 17248936145) (lf 981886983952621714))) (node (node (lf 10134610055) (lf 106113677861009) (lf 7315496973) (lf 3490079)) (node (lf 113810124955783) (lf 7449485359) (lf 122060220711062) (lf 3424615)) (node (lf 87421443301511) (lf 105565532782744) (lf 1843297) (lf 87421443301511)) (node (lf 8117288054694580748428) (lf 11806208975238779502624) (lf 8523833403) (lf 8117288054694580748428))) (node (node (lf 40133852274697) (lf 30239724216359) (lf 7449731087) (lf 3424565)) (node (lf 7674638256168252833928) (lf 35737416605713) (lf 53332555702301) (lf 3441021)) (node (lf 18143619768341) (lf 4362575917) (lf 892997) (lf 18143619768341)) (node (lf 88521357615255) (lf 1613893) (lf 140754602934462) (lf 88521357615255)))) (node (node (node (lf 1204357) (lf 53330676293663) (lf 127008023109831) (lf 3547567)) (node (lf 7379382255801213173892) (lf 792726454291169416) (lf 123709085573321) (lf 3227975)) (node (lf 86321931657349) (lf 417811) (lf 53332689936415) (lf 1294366)) (node (lf 87421711769747) (lf 34638576148511) (lf 15906480301) (lf 87421711769747))) (node (node (lf 13221601413) (lf 88521357598865) (lf 745549) (lf 3424537)) (node (lf 918828891648401540) (lf 7315234829) (lf 5839151123) (lf 3424599)) (node (lf 47830836371475) (lf 855785096552431766) (lf 140202833862815) (lf 47830836371475)) (node (lf 51129505521685) (lf 140200686117039) (lf 130857723101360) (lf 51129505521685))) (node (node (lf 13355901063) (lf 8264866511433774596240) (lf 15906513101) (lf 3227943)) (node (lf 927837191354310790) (lf 7449600047) (lf 122060220711062) (lf 3285391)) (node (lf 118207768879239) (lf 12819325083) (lf 12986944728738600452128) (lf 118207768879239)) (node (lf 8117414157133615890572) (lf 1441187619047604256) (lf 1711434935858593852) (lf 8117414157133615890572))) (node (node (lf 84122371432583) (lf 56628540137479) (lf 14027448463) (lf 3408183)) (node (lf 10134659219) (lf 11879702697) (lf 15101305051) (lf 3383707)) (node (lf 1261021641035644936) (lf 106115557187741) (lf 6912794663) (lf 1261021641035644936)) (node (lf 122606218043535) (lf 13490495621) (lf 17249067201) (lf 122606218043535)))) (node (node (node (lf 1409359877) (lf 35736342732817) (lf 1035941177416278150) (lf 3293453)) (node (lf 42333143965709) (lf 483375) (lf 123709085573265) (lf 3162443)) (node (lf 702645114753925252) (lf 169328817618964) (lf 69825364451359) (lf 105565330604086)) (node (lf 120407060603027) (lf 69823216672815) (lf 69826438291503) (lf 120407060603027))) (node (node (lf 1543626759) (lf 123705863954577) (lf 1794253) (lf 3195163)) (node (lf 43432789811215) (lf 11611185293) (lf 1761367) (lf 3178845)) (node (lf 47832447049751) (lf 104465886920854) (lf 140202699579599) (lf 47832447049751)) (node (lf 85837127663781805736280076) (lf 140200551866527) (lf 1007699) (lf 85837127663781805736280076))) (node (node (lf 13745036271623) (lf 2751766533) (lf 15906480269) (lf 3244331)) (node (lf 82209907356971112272592904) (lf 11745419407) (lf 14832853147) (lf 3391859)) (node (lf 118209782145171) (lf 35738222026781) (lf 1585320401323032608) (lf 118209782145171)) (node (lf 34636696838159) (lf 106115557171377) (lf 1720444884832075838) (lf 34636696838159))) (node (node (lf 110511187370119) (lf 100616656707719) (lf 16040845519) (lf 3391803)) (node (lf 1220629) (lf 106114751766697) (lf 15101304989) (lf 3539327)) (node (lf 6789122479188201341064) (lf 103916332482716) (lf 15973802150) (lf 6789122479188201341064)) (node (lf 8191210140627843104910) (lf 47834058006599) (lf 3162371) (lf 8191210140627843104910)))) (node (node (node (lf 2483200005) (lf 53328528744465) (lf 5436416009) (lf 3522833)) (node (lf 95117487743109) (lf 1532079) (lf 15101206733) (lf 3293515)) (node (lf 47830433718291) (lf 1499191) (lf 123710025195735) (lf 1572928)) (node (lf 120409073901723) (lf 96114251522628260181950494) (lf 16040911023) (lf 120409073901723))) (node (node (lf 9597689991) (lf 123705863938201) (lf 6241787981) (lf 3490077)) (node (lf 96216999387271) (lf 15906218125) (lf 1540282755446259734) (lf 3440993)) (node (lf 84023517546408279781031942) (lf 106115288604825) (lf 9371954918371161194702) (lf 84023517546408279781031942)) (node (lf 103914386186381) (lf 140200551768223) (lf 1040507) (lf 103914386186381))) (node (node (lf 22541666164741) (lf 95119098552453) (lf 7449747535) (lf 3178801)) (node (lf 7674566190327676371080) (lf 1450033) (lf 6510321755) (lf 3219847)) (node (lf 118209782145159) (lf 4362575917) (lf 9445746397716005126304) (lf 118209782145159)) (node (lf 86441664369572614550798358) (lf 9445602264933595545760) (lf 141304358756543) (lf 86441664369572614550798358))) (node (node (lf 110510650499205) (lf 127005875364007) (lf 1712209) (lf 3350935)) (node (lf 15944596496389) (lf 12953460909) (lf 1826911) (lf 1245208)) (node (lf 828750302635278472) (lf 35738356244511) (lf 130857387475110) (lf 828750302635278472)) (node (lf 18144022470673) (lf 56630687883271) (lf 3252619) (lf 18144022470673))))) (node (node (node (node (lf 155655) (lf 53328528793625) (lf 127008023060679) (lf 3416479)) (node (lf 110511187435657) (lf 3288670217) (lf 53331750395921) (lf 3506497)) (node (lf 86321931657363) (lf 12953460881) (lf 69825498701911) (lf 105563719991326)) (node (lf 10404368998033204142098) (lf 35738356146207) (lf 1941613) (lf 10404368998033204142098))) (node (node (lf 13221568645) (lf 88521357631633) (lf 110514207752328) (lf 3277079)) (node (lf 95118293049477) (lf 7315267629) (lf 14027399313) (lf 3277139)) (node (lf 47830433718279) (lf 1396149973036613654) (lf 123710025162911) (lf 1835104)) (node (lf 1286173) (lf 106115691372703) (lf 17248936113) (lf 1286173))) (node (node (lf 11208351879) (lf 123705863905425) (lf 100344827939109294114897932) (lf 3522847)) (node (lf 113811198828687) (lf 4228243495) (lf 14899929238) (lf 3457383)) (node (lf 100615985504407) (lf 94905178124558541550665754) (lf 53332690051105) (lf 100615985504407)) (node (lf 8117414157133615939732) (lf 1441187619047702576) (lf 208915397443676) (lf 8117414157133615939732))) (node (node (lf 40134926016521) (lf 30239321546759) (lf 14027448519) (lf 3506485)) (node (lf 1204243) (lf 35737416572945) (lf 6510321693) (lf 3506557)) (node (lf 10330320810210796666888) (lf 4362575901) (lf 892965) (lf 10330320810210796666888)) (node (lf 88521357582479) (lf 5167980613) (lf 1153061708313116862) (lf 88521357582479)))) (node (node (node (lf 1204359) (lf 18143888220177) (lf 118211393151111) (lf 3383707)) (node (lf 7379454313395251101828) (lf 828755251310133384) (lf 14027448521) (lf 3375433)) (node (lf 10537345173) (lf 3959873587) (lf 69825498701855) (lf 139648580960286)) (node (lf 102815008792731) (lf 69823216705591) (lf 15906472108) (lf 102815008792731))) (node (node (lf 1105927) (lf 106113677910169) (lf 745551) (lf 3473689)) (node (lf 918828892453707908) (lf 11879686285) (lf 1522266157846519826) (lf 3473751)) (node (lf 47832446984211) (lf 104465954168998) (lf 140202699612375) (lf 47832446984211)) (node (lf 33537050976269) (lf 140200686117023) (lf 1153052362329948336) (lf 33537050976269))) (node (node (lf 13356032135) (lf 8265006124671624773776) (lf 15906480325) (lf 3309863)) (node (lf 44532435656713) (lf 7449468943) (lf 1794139) (lf 3309935)) (node (lf 118209782161559) (lf 104466222637210) (lf 1585320401457348640) (lf 118209782161559)) (node (lf 1302559) (lf 1441187618913386528) (lf 208914457788476) (lf 1302559))) (node (node (lf 92918464454791) (lf 10847144907794660253702) (lf 14966972615) (lf 3424567)) (node (lf 10403094675) (lf 106114751783057) (lf 123709890977949) (lf 3408255)) (node (lf 1261025489527685128) (lf 106115557073053) (lf 61029808136231) (lf 1261025489527685128)) (node (lf 7010483411371519295630) (lf 13758931077) (lf 141304358772929) (lf 7010483411371519295630)))) (node (node (node (lf 2483101701) (lf 53328528777233) (lf 1035945575865442438) (lf 3326221)) (node (lf 9887797121270329483268) (lf 163831125229612) (lf 14027448465) (lf 3195211)) (node (lf 1237015) (lf 169328146415636) (lf 69825364418639) (lf 1490998)) (node (lf 120409073885339) (lf 69823216672799) (lf 1648378493358686254) (lf 120409073885339))) (node (node (lf 2617434119) (lf 123708011454623) (lf 1794255) (lf 3244315)) (node (lf 43432789794823) (lf 15906218149) (lf 1540282755446358086) (lf 3318163)) (node (lf 47832446984199) (lf 106115288719529) (lf 122609976598687) (lf 47832446984199)) (node (lf 85837127663781805736230924) (lf 105015642808479) (lf 1007667) (lf 85837127663781805736230924))) (node (node (lf 22541666164743) (lf 335909) (lf 1695823) (lf 3260715)) (node (lf 82209907429036952849072136) (lf 12819226767) (lf 14967070875) (lf 3252619)) (node (lf 100615985488007) (lf 4362575931) (lf 1153045214564942032) (lf 100615985488007)) (node (lf 52231030431767) (lf 141300197728441) (lf 1720444884831944766) (lf 52231030431767))) (node (node (lf 110512261111943) (lf 127005875314855) (lf 14966972559) (lf 3211583)) (node (lf 15944596496403) (lf 97318390276241) (lf 123709890863261) (lf 85771570872336)) (node (lf 720660063086346376) (lf 105565801250972) (lf 130857387475110) (lf 720660063086346376)) (node (lf 8191210140627843072142) (lf 56630687899719) (lf 3187075) (lf 8191210140627843072142)))) (node (node (node (lf 4630683653) (lf 53330676293657) (lf 12101424440460528091144) (lf 3178773)) (node (lf 112709673787525) (lf 12483674284) (lf 123709085556881) (lf 3342667)) (node (lf 17044108140551) (lf 34638307581975) (lf 140202833862875) (lf 139650862661696)) (node (lf 837756402579759250) (lf 106115691405495) (lf 17114718415) (lf 837756402579759250))) (node (node (lf 10134560903) (lf 106113677893777) (lf 7315529805) (lf 3522845)) (node (lf 96217938927759) (lf 8707709976289488437388) (lf 12617996332616565440534) (lf 3490145)) (node (lf 87421443301523) (lf 105565532897448) (lf 8265145767599913156766) (lf 87421443301523)) (node (lf 121506572230797) (lf 7084410014100092207262) (lf 1007707) (lf 121506572230797))) (node (node (lf 40133852209157) (lf 11275640964) (lf 5436465167) (lf 3211569)) (node (lf 7674638247921714299016) (lf 35737416622121) (lf 53332555816989) (lf 3375485)) (node (lf 6715326495144419672198) (lf 4362575901) (lf 1153045214564843680) (lf 6715326495144419672198)) (node (lf 86441664369572614550798350) (lf 9445602264933595480224) (lf 140203773386943) (lf 86441664369572614550798350))) (node (node (lf 92919001325701) (lf 1035923583082487942) (lf 53331750412361) (lf 3375425)) (node (lf 1946361877) (lf 11879686289) (lf 53332690034775) (lf 86871887822876)) (node (lf 828750302635262088) (lf 69823350956091) (lf 843849) (lf 828750302635262088)) (node (lf 35736342749213) (lf 12027664488512367419398) (lf 3260675) (lf 35736342749213))))) (node (node (node (node (lf 141838207991812) (lf 35736342749201) (lf 118210990497927) (lf 3449251)) (node (lf 110512261177481) (lf 6789194545579406164104) (lf 53331750363153) (lf 3522881)) (node (lf 10268876947) (lf 450611) (lf 53332690001951) (lf 117658348077086)) (node (lf 10404369013426366930962) (lf 69823350956079) (lf 893005) (lf 10404369013426366930962))) (node (node (lf 10000375941) (lf 106113677910173) (lf 114362699792520) (lf 3375385)) (node (lf 112710479093893) (lf 7315234853) (lf 15101206673) (lf 3359063)) (node (lf 47832447000599) (lf 11437260579116744491030) (lf 140202833862863) (lf 1884262)) (node (lf 51129237069845) (lf 140200686117047) (lf 140753462198480) (lf 51129237069845))) (node (node (lf 13355835527) (lf 123708011454617) (lf 14027432133) (lf 3293473)) (node (lf 927828394321764486) (lf 7449468967) (lf 14430027926) (lf 3211631)) (node (lf 118208171548823) (lf 12819341499) (lf 53332555735073) (lf 118208171548823)) (node (lf 8117414157133615939724) (lf 1441187619047702560) (lf 208915397443644) (lf 8117414157133615939724))) (node (node (lf 40134926082057) (lf 56628540153895) (lf 14966989007) (lf 3522869)) (node (lf 1543675923) (lf 11215908654132681343016) (lf 6241755165) (lf 3539325)) (node (lf 10330320810210796666888) (lf 499757) (lf 1892455) (lf 10330320810210796666888)) (node (lf 87421577519247) (lf 13758963909) (lf 140203706269886) (lf 87421577519247)))) (node (node (node (lf 9798992004) (lf 35736342732825) (lf 127008023044231) (lf 3178761)) (node (lf 1155085) (lf 828759099802173576) (lf 114912858284177) (lf 3424585)) (node (lf 10268876933) (lf 3691405331) (lf 69825364451415) (lf 123156577386536)) (node (lf 120407194837147) (lf 69823216705567) (lf 1957999) (lf 120407194837147))) (node (node (lf 1543577607) (lf 123705863954585) (lf 181425459019852) (lf 3490073)) (node (lf 1171471) (lf 15906250925) (lf 14832672917) (lf 3490135)) (node (lf 30238650327047) (lf 104465954168982) (lf 122610245099679) (lf 30238650327047)) (node (lf 85835946946058649289785356) (lf 105015911309471) (lf 140753461969072) (lf 85835946946058649289785356))) (node (node (lf 7305658333200028598407) (lf 1351717) (lf 13758931085) (lf 3162411)) (node (lf 44533509398537) (lf 11879702695) (lf 6376104027) (lf 3342703)) (node (lf 100615985488019) (lf 1548349) (lf 12986944728738600452128) (lf 100615985488019)) (node (lf 34636696870935) (lf 106115691421881) (lf 2089087) (lf 34636696870935))) (node (node (lf 110510650499207) (lf 100617059377319) (lf 16040714439) (lf 3506487)) (node (lf 10403111059) (lf 12953460911) (lf 14832853149) (lf 3441023)) (node (lf 1261025489527668744) (lf 105565801365676) (lf 13208364209366475784230) (lf 1261025489527668744)) (node (lf 8191075032088930599054) (lf 112163609419908) (lf 17248821441) (lf 8191075032088930599054)))) (node (node (node (lf 1409392645) (lf 53330676293661) (lf 1646665) (lf 3211535)) (node (lf 9887797121271134789636) (lf 1433773) (lf 123709085556937) (lf 3244363)) (node (lf 17044108140563) (lf 1387141673934684180) (lf 69825364418591) (lf 139650191573046)) (node (lf 102815008776339) (lf 69823216607263) (lf 17114718439) (lf 102815008776339))) (node (node (lf 4764917767) (lf 88521223381137) (lf 14631420108) (lf 3293467)) (node (lf 9961593105864873598982) (lf 12684992653) (lf 1540282755446358038) (lf 3375457)) (node (lf 84022336846697872777953286) (lf 106115288719513) (lf 140202699579551) (lf 84022336846697872777953286)) (node (lf 103914654638235) (lf 140200551833775) (lf 679987) (lf 103914654638235))) (node (node (lf 40133852209159) (lf 368677) (lf 5436465223) (lf 3309867)) (node (lf 82209907429036952849055752) (lf 16040452239) (lf 122060556427418) (lf 3449251)) (node (lf 118208171532423) (lf 499771) (lf 1013431976714698912) (lf 118208171532423)) (node (lf 52231030431759) (lf 7121298999747529801888) (lf 1720444884026638398) (lf 52231030431759))) (node (node (lf 84122371432581) (lf 127004935774343) (lf 16040714383) (lf 3277119)) (node (lf 1677893651) (lf 11879686313) (lf 14832738461) (lf 86871082516496)) (node (lf 828750302635278484) (lf 1564735) (lf 15503769766) (lf 828750302635278484)) (node (lf 1318945) (lf 47833655336967) (lf 3195139) (lf 1318945)))) (node (node (node (lf 9463472261) (lf 53330676293649) (lf 114912455598217) (lf 3227925)) (node (lf 95118293082253) (lf 1417261) (lf 14027432081) (lf 3391821)) (node (lf 30238650343447) (lf 1396149973036711974) (lf 123710025195679) (lf 1638472)) (node (lf 981886983952629915) (lf 106115691405471) (lf 17114718383) (lf 981886983952629915))) (node (node (lf 11208302727) (lf 123705863938193) (lf 5436448781) (lf 3359007)) (node (lf 113810124972175) (lf 1433647) (lf 122609976533143) (lf 3514795)) (node (lf 100615582834835) (lf 105565532897432) (lf 9371954918371161129118) (lf 100615582834835)) (node (lf 121508719730829) (lf 9371806279240076607646) (lf 1007675) (lf 121508719730829))) (node (node (lf 40134925950981) (lf 11544076420) (lf 7449731143) (lf 3375413)) (node (lf 7674638256168252850316) (lf 35737416622097) (lf 6241869853) (lf 3391869)) (node (lf 7896026205551422750854) (lf 532541) (lf 1153045214430625952) (lf 7896026205551422750854)) (node (lf 86441664369572614550765582) (lf 9445602264933327044768) (lf 140754603065566) (lf 86441664369572614550765582))) (node (node (lf 110511187370117) (lf 1035927981531652230) (lf 53331750412305) (lf 3408193)) (node (lf 1677893637) (lf 106114751733905) (lf 69825498701915) (lf 123155772080156)) (node (lf 1269787) (lf 35738356211759) (lf 843817) (lf 1269787)) (node (lf 53328528793629) (lf 12027736546106405347334) (lf 3293443) (lf 53328528793629))))) (node (node (node (node (lf 1106053) (lf 53328528793617) (lf 127007083520135) (lf 3514795)) (node (lf 110512261243017) (lf 828759099802173604) (lf 12396576851988690042896) (lf 3547567)) (node (lf 10537312403) (lf 483379) (lf 69825498701903) (lf 123155906297886)) (node (lf 10404369013426501148690) (lf 69823350956063) (lf 892973) (lf 10404369013426501148690))) (node (node (lf 11074117765) (lf 123705863954589) (lf 114362699776136) (lf 3408153)) (node (lf 112711552966797) (lf 7315365933) (lf 6107619411) (lf 3408215)) (node (lf 30238650327059) (lf 105015642742935) (lf 123710025097375) (lf 2080894)) (node (lf 51131384569883) (lf 106115691307167) (lf 140753462198448) (lf 51131384569883))) (node (node (lf 11208417415) (lf 123708011454609) (lf 14832771277) (lf 3211559)) (node (lf 927837190414786694) (lf 4228243471) (lf 122060220711062) (lf 3244399)) (node (lf 100615582834823) (lf 12685107355) (lf 1585320401457348688) (lf 100615582834823)) (node (lf 8117414155484147122316) (lf 11806208975238779502624) (lf 208915397312572) (lf 8117414155484147122316))) (node (node (lf 79791760605864921497911300) (lf 56628540203047) (lf 16040730831) (lf 3359031)) (node (lf 1812127763) (lf 11215841098488869093392) (lf 12839366271999406604316) (lf 3359103)) (node (lf 1261025489527685140) (lf 499741) (lf 7449927779) (lf 1261025489527685140)) (node (lf 105014032031895) (lf 112713432342661) (lf 17249067233) (lf 105014032031895)))) (node (node (node (lf 1089541) (lf 53328528777241) (lf 963883583378350214) (lf 3244301)) (node (lf 15944059559941) (lf 828759099802157192) (lf 15101206735) (lf 3457353)) (node (lf 10537312389) (lf 169328817618980) (lf 52232909938719) (lf 1376296)) (node (lf 102814874558611) (lf 34638307647519) (lf 69826438291535) (lf 102814874558611))) (node (node (lf 2617319431) (lf 106113677910161) (lf 1695949) (lf 3522841)) (node (lf 25840603766799) (lf 12684992677) (lf 14765555860) (lf 3539287)) (node (lf 47830836371463) (lf 101167352037526) (lf 140202699612319) (lf 47830836371463)) (node (lf 85837127663781805736280084) (lf 140200551866551) (lf 140753327751344) (lf 85837127663781805736280084))) (node (node (lf 1122313) (lf 3020234789) (lf 14832738445) (lf 3195179)) (node (lf 82208726765350394861289480) (lf 12819243183) (lf 14967087323) (lf 3482023)) (node (lf 118208171532435) (lf 4362575931) (lf 1585320401457250336) (lf 118208171532435)) (node (lf 52228882915351) (lf 106115691389089) (lf 1720444884832075870) (lf 52228882915351))) (node (node (lf 92919001325703) (lf 127005338443943) (lf 13893165199) (lf 3522871)) (node (lf 84672462880915) (lf 11879702673) (lf 15101305037) (lf 3506559)) (node (lf 101715631349909) (lf 105565801365660) (lf 15973802182) (lf 101715631349909)) (node (lf 8191210140627843104918) (lf 1630279) (lf 141304291655872) (lf 8191210140627843104918)))) (node (node (node (lf 2483134469) (lf 35736342700049) (lf 5436416071) (lf 3457297)) (node (lf 86321394720901) (lf 1532077) (lf 14027432137) (lf 3260747)) (node (lf 30238247673875) (lf 169328817504276) (lf 69825364353055) (lf 123158187999296)) (node (lf 120407194820755) (lf 96111964126363120197550110) (lf 16040911055) (lf 120407194820755))) (node (node (lf 4765048839) (lf 106113677893785) (lf 1679437) (lf 3391773)) (node (lf 87420906365063) (lf 15906349229) (lf 1540278906820018198) (lf 3408225)) (node (lf 84023517438318590189256710) (lf 101717107875993) (lf 140202699514015) (lf 84023517438318590189256710)) (node (lf 121506572230805) (lf 140200551833759) (lf 1666398938913718322) (lf 121506572230805))) (node (node (lf 13745036271621) (lf 303109) (lf 6376005711) (lf 3326251)) (node (lf 6493974569610265067656) (lf 8781505959783715618958) (lf 1810525) (lf 3187075)) (node (lf 118209782210711) (lf 4094124061) (lf 1153045214564941984) (lf 118209782210711)) (node (lf 86441664234464075638292494) (lf 9445602264933595545776) (lf 14093884496544365527102) (lf 86441664234464075638292494))) (node (node (lf 92918464454789) (lf 100617059360903) (lf 8781650092566125265038) (lf 3326271)) (node (lf 1946329107) (lf 106114751766673) (lf 1008927827197264028) (lf 1179664)) (node (lf 828746454143238280) (lf 35738356244535) (lf 130857387475110) (lf 828746454143238280)) (node (lf 18144022470681) (lf 56630687948871) (lf 3227907) (lf 18144022470681)))) (node (node (node (lf 10000343173) (lf 87045020344130017658339344) (lf 114362699792580) (lf 3326229)) (node (lf 112710479126669) (lf 3288703013) (lf 15101206729) (lf 3178833)) (node (lf 47830836387863) (lf 1396149973036711958) (lf 123710025162959) (lf 1753174)) (node (lf 981886983818403986) (lf 140200686117051) (lf 1144045712428351662) (lf 981886983818403986))) (node (node (lf 13355786375) (lf 123708011454621) (lf 7315628109) (lf 3408159)) (node (lf 96217938911367) (lf 4228259887) (lf 14899929286) (lf 3539297)) (node (lf 118207768879251) (lf 101717040758936) (lf 9371950412022486253726) (lf 118207768879251)) (node (lf 6936696433977169445004) (lf 1581121) (lf 8523833435) (lf 6936696433977169445004))) (node (node (lf 22541666230281) (lf 1368103) (lf 7449862223) (lf 3391797)) (node (lf 7674638256168252850312) (lf 35737416605737) (lf 6510321741) (lf 3416479)) (node (lf 1253401) (lf 35738221912093) (lf 843875) (lf 1253401)) (node (lf 86441664369572064459407374) (lf 9445602263833815416992) (lf 140754603065534) (lf 86441664369572064459407374))) (node (node (lf 110512261111941) (lf 1384489) (lf 53331750395977) (lf 3440961)) (node (lf 1946329093) (lf 12953460905) (lf 53332690034719) (lf 1277980)) (node (lf 32437673631771) (lf 35738356211743) (lf 6912811049) (lf 32437673631771)) (node (lf 18144022437905) (lf 118211393167559) (lf 3326211) (lf 18144022437905))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ca60fd837f0789 0x1ae2395c3f30965 0x174a35cc6290daa 0x1cbe1c9872d8b72) (w 0xe7e1cf83a90535 0x12e2398c5b10ba5 0x5ac312860b0d4a 0x12e239ac5050e67)) (q (w 0x14c425f47378a0a 0x1cee37486a48e73 0x189439ec6e90ccd 0xc140b3831f0e7f) (w 0x1d0e285872e8e83 0x1adc3a2c6df0db9 0x1d262a585c30e8f 0x18923a5c58509be))) (q (q (w 0xc7a3a6c4b50e76 0x1bb433685d30b66 0x1aa435686050c0e 0x1d3e2da84b48c0b) (w 0x1d460988305063d 0x1b9a3a9c1450985 0x174c36d87558dd2 0x1d5e2dc85150b8e)) (q (w 0xd6c3acc0fb0621 0x47c39b475b8b6a 0xe741d3829a8e6f 0xe9e1158178873b) (w 0x1adc3aec6df0c6d 0x1c2411987188ebf 0x1b7c33e47618e46 0x1a4a31bc6370ec7)))) (q (q (q (w 0xce438746938db2 0x1c1a3b3c7190ecb 0xce40bc82450456 0x1da624f85528673) (w 0x1ad23b5c3ab03d5 0x1dbe373876d8dd2 0x17ac2ab47718a9e 0x198636a86608ee7)) (q (w 0x1c5a3bac5350985 0x1c0a19cc70d0672 0x5e419c8245045a 0x1c361d585e08673) (w 0x1cf432e47178a6a 0x1de61db832c8eef 0x12cc352c76d0d49 0x1aee35e86ba8edb))) (q (q (w 0x1d8c32f477b8d06 0x1dfe35d854c8efb 0x1c4638d87790e21 0x1be238dc4030989) (w 0x148c26147818ece 0x1e162d885ce8f07 0x131a3b5c22b0ed5 0x1e1e29a84c7880a)) (q (w 0x19ea3c4c3810ba5 0x1b64318478b8dd2 0x4d631081348c63 0x7aa310c73d0cf5) (w 0x198418b478d8442 0x12ba3c7c3c10cfe 0x8840f6479187ca 0x1e5624f855c8f27))))) (q (q (q (q (w 0x1a62303c6070c71 0xa4c21686550d66 0x1e5e202800c8c73 0xf723ccc3750659) (w 0x195a3cdc22b0756 0x1d4a32bc2930c02 0x111421247538a6a 0x1b7c32f479d8846)) (q (w 0x1e8635e86628f3f 0x12ba3d1c4050989 0x1e961f284f5020e 0x1b9a3d3c3af0535) (w 0x1e2e1e486e78f16 0x1c1a3d4c77d0795 0x5ca383c2390442 0x148c26047ab8472))) (q (q (w 0x3ae07581ea8f5b 0x156a32ac6550525 0x13523d7c22d0a52 0x1cc425a47b18322) (w 0x1ed627181b28f67 0xa323dbc2b30b4d 0x18841e247b985fe 0x182c33383208f77)) (q (w 0x198633086e08c17 0x138c1b385c70622 0x19842e3466781f6 0x171a3dec3170dc3) (w 0x13d43c847bf89c6 0x1f0e04181728f83 0x1b6a3e2c08302f1 0xe042e3831d0e7a)))) (q (q (q (w 0xe0418e47c78b72 0xe043dd831c8f93 0x1d8e3b186dc8f97 0x4240bd47cd878a) (w 0x1f4626985388f9f 0x1f4e0f981eb08d6 0x1f562e386090dc9 0x1f5e1f28497084d)) (q (w 0xd9c27186e1061d 0x10b434986c48fb3 0x1b5435446938b26 0x1a323edc6ed0d53) (w 0x1b54335468d8daa 0x174c18e866b8dda 0x194436985f68fbb 0x1b742e347df800a))) (q (q (w 0x1d1c2e347e18c06 0xc3a3f2c5510fc7 0x140c25947e7860a 0x1fae182831c8fd3) (w 0x17fa3f6c76f0ba5 0x1af435645ff8c02 0x171a356c66d0c03 0xe4c3ee47ef8b72)) (q (w 0x15423f8c5b90a16 0xe6c1ec47478e8e 0x152c3bd83c48fe7 0x1db63b6854a8feb) (w 0x171a3fbc34d07b5 0x1df41e247f98f9a 0x10d23fec3110ff7 0x16b42d384630b12)))))) (q (q (q (q (q (w 0x20063f1854a8fff 0x200e2d682ad0b49 0x162a402c6ad0971 0x17122d2c5a51006) (w 0xd741e588078ec6 0x1ab635683209013 0x202e09283050972 0x71a39ac11f0e69)) (q (w 0x1824317480d81e2 0x203e2c185a68c5f 0xf74408c36b0739 0x12409c22507be) (w 0x162a2fbc5f90bee 0x17e62d385ad0892 0x5aa40ac18b03dd 0x195c366481780be))) (q (q (w 0x206e2c185a89033 0x712337c6090cdd 0x1824332481d8316 0x19963ef82928c13) (w 0x10b2328c6510525 0x1d8c2e546958d2a 0x207e0c684d48fbf 0x1b7c31348218a5e)) (q (w 0x1b3c34748238cbe 0x5b435c85508d1f 0x209e2d985d2904b 0x1239fc73f02d5) (w 0x7ba2f8c5f30be2 0x83c2a545f38312 0x20ae08984b89053 0x1cd2416c52f0bc9)))) (q (q (q (w 0x1b5431447358406 0x2062417c67f0c53 0x174c164859306f6 0x208c18948198b9e) (w 0x16c0b6483182da 0x20d618283209067 0x5aa41bc5b5096d 0x5aa41cc3cb105e)) (q (w 0x1f54342483b80ca 0x16e41c087f88fab 0x20fe1db85e4907b 0x1faa420c0fd02d9) (w 0x13e426148438f76 0x211e0c481c2908b 0x171a424c09d01b9 0x2136188884b8b66))) (q (q (w 0x180e301865f0dba 0xd74421465f8d6e 0x210e16c881a8dbb 0x1e8631687a10621) (w 0x153a427c0a30391 0x189a428c4b90d4a 0x372429c1af0eba 0xa0c1e5485585f6)) (q (w 0x215e0c480ee8507 0xec42f24859820e 0x1b8c331884c90b7 0x21763bd8550909b) (w 0x70a42fc07501b1 0xdfc3f54861831a 0x1fee3fd830e90c7 0x21961b381fd1001))))) (q (q (q (q (w 0x217a433c47f0a8d 0xd1c1b6485f812e 0x21a616880c686db 0xf2a435c18903d9) (w 0xa5c1b9486d85c6 0x1ddc188436f86de 0x1dde291855486e7 0x1552437c3e1095d)) (q (w 0x8341e5487188c6 0xe1c2e9487386c6 0x11242d348758a2a 0xb4406444498b5a) (w 0xf7c17b839e90ef 0x2ec06f487987b2 0x5fc0c0863890f7 0x60604e81c882ff))) (q (q (w 0x12fa43ec51f097d 0x544262487f8a32 0x220e0a8800c9103 0xda61b4836b0535) (w 0x1c0a442c5290bc1 0x1c0e089811f0e22 0x1c46024804b065d 0x221e2c785910c71)) (q (w 0xda2397c5150e5d 0x22261ee83df0742 0xbb414d83690fe5 0x15723f9c88905f2) (w 0xbe41ce4889892a 0x1b0a445c3d907be 0x123c2ad46c38d9e 0x223e291855a911b)))) (q (q (q (w 0x2246247851f0ab5 0x224e28c84eb0aad 0x5fa3e7c07d0f9d 0x7c0ba4895815e) (w 0x8c257489782f2 0x226e13c832a9133 0xcaa44ec39b0535 0x62c0e1489f874a)) (q (w 0x228e01f85749143 0x7ca2ffc5ff0009 0x2dc06f48a58176 0x22a61c38756914f) (w 0x130a1dac3b50f4d 0x1c0ae47a78a42 0x1a1c342415d8012 0xf1e37883c70d0b))) (q (q (w 0x722455c4a501c1 0x127c2124027804e 0x1b0636a86c0915b 0xa6614a829906e1) (w 0xe1c2dc83c710e9 0x190e3438642878f 0x21d236ac4071159 0xe1c3c548758b72)) (q (w 0xec42f0478b90ea 0x10c43b48ad8536 0x10e021886890ef 0x217a3c3c1550f0d) (w 0x494381485f846a 0x219627188648e07 0x122fec5fd0009 0x17ec00245f58bea))))))) (q (q (q (q (q (q (w 0x17ee3268292800b 0xa4a326c64f0525 0x19c41a142938ca6 0x193e348842c8687) (w 0x10b2329c6970859 0x1a6c21646718d32 0x110e34e8442885b 0x16da255c6a30955)) (q (w 0x1ba431e45b78da2 0xd0e36f83428c7b 0x16da221c6df0885 0x1b3c30b45b78dbe) (w 0x18b635e862c8c2f 0x18ea320c6bd0c81 0x1a1c30c463b8d0e 0x17ee36b85fa8c33))) (q (q (w 0x17d2327c6d70c9d 0x1b6432645f58db2 0x1876369861c8c9b 0x1a22324c6d30c91) (w 0x1b2400246878da6 0xa4e3648292800b 0x1842329c6c90ca5 0x1acc31a46118d66)) (q (w 0x191635986448c6b 0x19c22fec6b30bf9 0x19e433b46718d66 0x187e33c861e8cef) (w 0xf02309c6790c25 0xf061bf87510c42 0x199233cc0710da9 0x944344c309060e)))) (q (q (q (w 0x32348c3170622 0xc7a34bc147027a 0xc7a34cc37f0262 0x1cbc34dc6f10cde) (w 0x1a7609883050726 0x17da351c3b50659 0x12d425c84a907ea 0x24424084428d67)) (q (w 0xf8e2c284e507c6 0x154a221c3050d31 0x1a662928481891e 0x2c40ec889503b9) (w 0xd6c1e041dd83ba 0x1af61d483dc8783 0x2272364c7a9061d 0xf7c1ec82eb05ee))) (q (q (w 0xbdc175829a87b3 0x1b4608b85f68d9f 0x3ba369c4ff0a95 0x1b3c37b46d5829e) (w 0x1600286228daf 0x1dbc2a541398272 0x1b66186831e8c47 0x1c0236fc4fd0a95)) (q (w 0x1c2a374c7150756 0x1ba637483a3074a 0xc7a380c52b0869 0x136c36f47158b6a) (w 0x1cbe1ff87388dbf 0x1ea6299852d0869 0xc82434c0f30bf9 0x1e4070489584c6))))) (q (q (q (q (w 0x1b44534079812e 0x229e1d583da913b 0x174a457c09d01ad 0x484368438d871a) (w 0x22c608e831e8da3 0x1892263c155098d 0x190c0ec48b38eaa 0xa41f648b58de2)) (q (w 0x5543d1444d889a 0x22de29984c08f47 0xd5c45cc5bd0b8d 0x22ee1f4842686af) (w 0x227603c889d0019 0x22f60a781550019 0x1742441c1591105 0x229a45fc2bf0582))) (q (q (w 0x17a445348c1844a 0x121c327869e914f 0x231620184be9187 0x172a463c1570985) (w 0xd4c45c42a18542 0x232e2ca85ac9193 0x10a62158429090d 0x15ba215c5950bc5)) (q (w 0x173a466c5950806 0x233e283854f08b2 0xf12468c37b0789 0xa82469c35306f2) (w 0x16542f242a18546 0x23562ca85768bcb 0x164a46bc1570661 0x184c35048d98d8e)))) (q (q (q (w 0x121e21e8093090e 0x184e05e849301b9 0x124c2cb840908ed 0x1c3223bc533017a) (w 0x1b342c946a18bd2 0x236e2ca85708e1b 0x1952468c35311a1 0x174a46ec2db05be)) (q (w 0x227246fc67b0eaa 0x19d41cc489d8446 0x19d644184c28733 0x10140acc1590989) (w 0xec3ce843491c3 0x1cbc25f84c50a56 0x1a141e248e3880a 0x237e46f83c491cb))) (q (q (w 0x239e314867f0789 0x1752474c5810e39 0x1ea426048eb8eaa 0xe7c2f048ed917a) (w 0xe7c2ef48ef8bd2 0xc8a478c5e905f2 0x15f439243238e7e 0x23c42ca84488e7f)) (q (w 0x23d62f4859511e7 0x78e07081e301b5 0x23de24584970869 0x36247cc66b0e85) (w 0x2f424984f70446 0x1f343f744f78866 0x188e311872c8f9b 0x142c47dc5b91001)))))) (q (q (q (q (q (w 0x23fe1dc85e091fb 0x1fe627183630ff1 0x1a52403c8070789 0x1ad2480c50709fa) (w 0x1dec2a548eb91d6 0x241631481629207 0x152a483c4830aa1 0xbb414d490989c6)) (q (w 0x1ae42a7490b85f2 0xc0c1ef490d82da 0x24461ff8434921f 0x244e33d873d063d) (w 0xf2a48ac3e7084d 0x1d8c1e547df8fbe 0xffc29984be8ec7 0x1b42518424922f))) (q (q (w 0x1094011841e80db 0x246601d84208047 0x246e2a5876f0b9d 0x169248ec5b90b9d) (w 0x27c0e4491f8b36 0x248e05b80d69243 0x24961be82670639 0x1b44493c2690641)) (q (w 0x24a632a86510bfa 0x7606f801d01b9 0x153a495c2e10795 0x14ac25f492d8a12) (w 0x24c61ae85c4925f 0x24ce10c84850a9d 0x5ea49ac4830a99 0x12242ad4937821a)))) (q (q (q (w 0x4140ba49398a4e 0x11cc02080c89277 0x24fe26b8756927b 0x23c24a0c14b02e9) (w 0xfc20848f18b2a 0x1e0e0a287829287 0x12d2451c03d1145 0x130a4a2c54b0d4a)) (q (w 0x16e443249478296 0x1f8437548658a16 0x138c1b3872d0b72 0x25262d888008fc3) (w 0x13124a5c0bb03d5 0x11ac208494d8296 0x254626284c3129f 0x8a44a9c14102f1))) (q (q (w 0x16c44a2495580d2 0x17a43cd49579002 0x1d1e3a385ca8f37 0x256610485050a9d) (w 0x256e084807502e1 0x152a4aec3f30971 0x48c2ff47ed8fda 0x10b4359895f8232)) (q (w 0x127c2d749618d2a 0x13ec253894492c7 0xa841e5496589b2 0x127c2ad42a186c2) (w 0x25a609284b692cf 0x59a4b5c20f0aa1 0x86c0b3496d81f6 0x25c62ce85e292df))))) (q (q (q (q (w 0x251628281fd1289 0x25ce08783e9095d 0x7ca4bac4010add 0x16542ee49778186) (w 0x21c628f887092f3 0x25ee2cd85250bc5 0x25da4bec22b02e9 0x14dc2f149778a4e)) (q (w 0x12442ad497f8b36 0x130c23584c49303 0x1f0e11487c288d7 0x1ce2458c3051161) (w 0x244c1e247398812 0x261617183c89307 0x22c23c4c5b90f11 0x12426149878726))) (q (q (w 0x102c2604989897e 0x1904336440b82aa 0x26360aa84c89317 0x5aa4c7c0470989) (w 0x140c3c4499180c2 0x265618283109327 0xf524cbc3e5083d 0x10644284999873a)) (q (w 0x266e101854a8833 0x262e0ec898b063d 0xf124cec4f10ab1 0x26861bf899f8402) (w 0x16aa4d1c5210aa5 0x9142ad42cf859e 0x269e1c0831e934b 0x26ae09289a9860a)))) (q (q (q (w 0x17524d6c73b0965 0x44c18f49af8ee2 0x26ce04f80e09363 0x122c2d649b5893a) (w 0x26e610a83c4936f 0x12fa4ddc5050a95 0x4340bb49bd8822 0x270624f8426937f)) (q (w 0x14f24e1c03f1299 0x64407749c58862 0x271e1db83308323 0x247a4e4c35d0789) (w 0x247e2f3842f091e 0x104a4e5c74f0641 0x107c213846d007e 0x10fc266842c939b))) (q (q (w 0xe2c1c88638939f 0x4943a7831e93a3 0xa6a4e9c73b0e7a 0x7dc4b649d5868a) (w 0x1040a180c492db 0x10602183350652 0x1efa062c6890621 0x171a344c5b906ce)) (q (w 0x81c2a747bf86ca 0xa942e549d7890a 0x1d143cf8365061e 0x256220809493b3) (w 0x276e27183631001 0x1cd2473c8e702cd 0xf124eec06507e6 0x90c06f49df83f6)))))))) (q (q (q (q (q (q (q (w 0x1e1425a49e1894a 0x278e02f816c8f0b 0x17424f2c9c302f1 0x27a61c089e78cd6) (w 0x173a4f5c24507b9 0xc824f6c5b90a06 0x12142a849ef8cde 0x17a42ca85f893e3)) (q (w 0x2666115899893e7 0x15da4fac20b02d9 0x26da2bbc4010b2e 0x3c443749b78b36) (w 0x27de043817290df 0x233c22a85b10fd1 0x27e609f871a919f 0x27ee12184a50ab5))) (q (q (w 0x11360e4844d095d 0xcd41d2814b0659 0x24f60f4893c93fb 0xf0234cc5e70d31) (w 0x8543fc43c183f6 0x13de21784f68ff3 0x21638780850ded 0x27fe38780730019)) (q (w 0x21a2500c0e90989 0x95c18940f981f2 0x1cf439d89ca90d3 0x280e09281689397) (w 0x1572502c1190969 0x17b424f84f1047e 0x28261f984b6940f 0xc36095830d0641)))) (q (q (q (w 0x1c82505c24502f5 0x1c2a390c50b0a0a 0x1c1639087050a06 0x1bea352c6a50971) (w 0x1bca385c6f50426 0x1c2e38581fd040e 0x1c8624c84f30ab1 0xf0a495c2171255)) (q (w 0xe0418289139226 0xb4c15a89d4941b 0x7bc3c981c10386 0xc74019813685a7) (w 0x100c43f4137863e 0x47c28784b4863b 0x47c100816a8a1f 0x153c21c854a8f27))) (q (q (w 0x14ee267853a8873 0x267a43fc47b0c71 0x424006499f870e 0x10e421649d58206) (w 0x17f4325826a941f 0x76401881da8c97 0x766267853c8063 0x14f61c3850b0e59)) (q (w 0x284646182e10c71 0x14f4472c8e50de1 0x183229ec209070e 0x10b2033c0670be2) (w 0xddc46e460d8bfe 0x2422509c3c50796 0x8ec1ed4909842a 0xe444f387ea942b))))) (q (q (q (q (w 0x130a2c8c2670b22 0x9142ae49e782a2 0xae415b81c8942f 0x193c35884e69433) (w 0x1b3c04c80d689cf 0x17d409a464f80ea 0x140427d8694826b 0xc7c31087288d63)) (q (w 0x4342574a1b86fe 0x49418f4a1d87d2 0xfbc2b94a1f860a 0x1a5434383fc9443) (w 0x2636206898c87fb 0x5ea511c14b065d 0x5aa512c17901d2 0x43450541ff83fe))) (q (q (w 0x21be26b886e944f 0x272a514c2470ab9 0x49425c4a2b824a 0xcc41f7882a945b) (w 0x28be25485b69057 0x2502518c12b0969 0x4140bb4941866a 0x13c42aa4a33827e)) (q (w 0x28de0a58178946b 0xf2238ac71512d1 0x70a4b4c3870402 0xf0a012c1c5004a) (w 0x9441874a398efa 0xdd408983309477 0x28fe1db8884947b 0x250e262894302e5)))) (q (q (q (w 0x287a4c7c04b131d 0x1cec50447bb8f76 0x290e26c88869483 0x5d2522c5030a8d) (w 0x240c1e54a478216 0x1a6e3a7869a9207 0xe0409287890c0a 0x292e129830e9493)) (q (w 0x1b42526c0450821 0x140c5164a4f80b6 0x2946183830e945b 0x163e283858f0b9d) (w 0x21623bbc4f10eed 0x17d432d4859829a 0x294e173805b00aa 0x98e32882630bed))) (q (q (w 0x20a252ac21b1391 0xc1c1a1482989c6 0x9ac326864694af 0xe141bd865494b3) (w 0x16ae25285aa94b7 0x17da483c4df120d 0x186c0804a5d8266 0xa0418745f18be2)) (q (w 0x19bc30483c30fd6 0x1409b42818d0a 0x4de11b8a46800b 0x247230dc21d1309) (w 0x261628984b308ba 0x14a41db85e70bc5 0x161c2e245e38b2a 0x29862de85c494bf)))))) (q (q (q (q (q (w 0x298e129835b062d 0x29961ac8255062d 0x2982533c36114bd 0xe94196435386a6) (w 0xe8414d4a61866a 0x29ae1968a698736 0x10b21c6c5c10719 0x2dc02645bf8b7e)) (q (w 0x29b611c8794809b 0x2942537c33502e9 0xe0c3284a5186aa 0xb1c05a4a7186f2) (w 0xb1e11686fa816b 0x177a539c3090bfd 0xe942f04a758b2a 0x1b6609586d894ef))) (q (q (w 0xca209ac0e50269 0xdf432a4a7982a6 0x29f62ca856e94f7 0xc3a53fc3b90535) (w 0x12da540c5c70b66 0xb1c37e4a8387ea 0x8a437942c78e0e 0x8d437a46f38442)) (q (w 0x70a379c6f30df6 0x2ec06b46f581da 0x1bf6028816a8df7 0x2a0a383c11f12d9) (w 0xeb414d496d825e 0x11b42ee4a838766 0xb4e0c482d288db 0xc3a542c5e712f1)))) (q (q (q (w 0xcb2543c35904aa 0x47c08987030dd2 0x9ae161826a8dd3 0xb4a36cc30d0db2) (w 0xa9418742d38276 0x2a2624785588e07 0xa6a545c5ed0fe5 0xf0a546ca83102a)) (q (w 0x8b40ba48bf917e 0x5340064a8f8286 0x5040064a9182a6 0x16642b84a938276) (w 0x13ae2758434952b 0x1246248849b0869 0x149428d84f30869 0x27c610e89f08937))) (q (q (w 0x10d254bc5270869 0x1cec25d4a998a5e 0x2a7611d83d49537 0x22b2162c2c50ba1) (w 0x13cc27548ad91fe 0x146c292843489d7 0x2a6629b8a9891ff 0xda41b5859d0bf1)) (q (w 0x22fe1c288be953f 0x104a550c05502d1 0x2a8e211842708c6 0x1bda552c58d0ae5) (w 0x1dec1e54aa7842e 0x208c0b34aa98aa2 0x79e0f381c29557 0x2052556c46f0841))))) (q (q (q (q (w 0x123c21a48158762 0x2ac62fb8a70955f 0x16ba559c4990ab9 0x8040b34ab5892e) (w 0x2ae60c681c0956f 0x2aee11b836907bd 0x18361fc83f70c19 0x15e2552c3ef1549)) (q (w 0xddc53d440f881e 0x29ee54183308af3 0x77a3fbc3750fed 0x18940b34185830a) (w 0x2ade08f8ab683bf 0x205a356c6ad0969 0x8644f148178432 0x2af6129831293c7))) (q (q (w 0xa6a55fc82302d1 0x1c40064ac1817e 0x2b1641183169587 0x10d243dc2ef10f5) (w 0x70c0e4818d014e 0x2b0e03e8ac2814f 0x25d2563c19309a9 0x1b9c41349758b2e)) (q (w 0x2a9612f8aa49593 0x1cca1d8c3b114fd 0x2a0c1964a7f87de 0x2b3623e854e9597) (w 0x18e2567c05302d5 0x93c1874ad1860e 0x71615c81c495a7 0x32564cac90ff9)))) (q (q (q (w 0xb542074ad580d2 0x1dda05fc0c3017e 0x129c28740c3844e 0x1dde11f8a8a8a1f) (w 0x1ba205fc2d1017d 0xc36c42d18632 0x1ba62f48a9e8db3 0x193a0eec1f903b9)) (q (w 0x40c169464f8482 0x280e0328a0285a7 0x2a2e10b806102d9 0x2a4254fc66b0ea1) (w 0x147454b4ad7812e 0x2a0c4528a8c95b3 0x12542448434914b 0x2b6e10681668913))) (q (q (w 0x32305c60b0c49 0x6340f74add8056 0x2b2656483c495bf 0x2b861138ad90ab1) (w 0x1cec3f483ef0ae9 0x2b8e1da832a8fd3 0x59a418c2531061 0x1d3625481190e9a)) (q (w 0x299418b82570189 0x2b9652d83c4818b 0x722467c8cf0a9d 0x7ca573c097021e) (w 0x2bae2938ae9817a 0x2f40f9846501bd 0xa4e149839888cb 0xf121ccc3871591))))))) (q (q (q (q (q (q (w 0xd6c1068adb147a 0x16344158572947b 0x16c439885cf06ea 0x1d5439d85030fd2) (w 0xd441af86548fd3 0x20ae183831086a3 0x1e12576c4a90c95 0x28b44e58aa5954a)) (q (w 0x211e083884695df 0x2bb2578c1070019 0x274c4e584b50722 0xf2a576c1250e76) (w 0x2bce1ac8317053e 0x49439d875515dd 0x8043dd4aef8a06 0xc1455e47bb86fe))) (q (q (w 0x2bd601b84b8957b 0x1e14359845d11b1 0xfd439948d98972 0x48c5674af780aa) (w 0x2bde0918af6959f 0x1e1425a82c90e61 0x2bd4576473191b2 0x236639d81251396)) (q (w 0x1cc639d87550e61 0x1434576c4a70969 0x17dc09786b295eb 0x28c62548a3095f3) (w 0x17c409a84a90969 0xe4413087ea826b 0x2bf605b80d895f7 0x119e22284670869)))) (q (q (q (w 0x1c3244ac1331129 0xac348470d8cae 0x28e651c8a4a8d23 0x21a257fc3051495) (w 0x9944e54b0181fe 0x59c41189949607 0x272c2b484b8960b 0x1e840b345698e76)) (q (w 0x49410780fb160f 0x1d3c1884b09860a 0x189c312879f0e76 0x2c362bf871c9617) (w 0x2c0a585cb0b02cd 0x20143a84b038262 0x7ca402c3930262 0x2ec23281eb0fa2))) (q (q (w 0x1bdc030871c88cb 0xa5414b83bc8fa3 0x189c3cf8abc877b 0x2b16562816c957b) (w 0x25ba0efc9cb03bd 0xc141ad80fb0f42 0x25be55e8a028f43 0x25fa501c51b12f1)) (q (w 0x494582497f8756 0x201628a8804957b 0x442587c11f1615 0xdcc50f411181d2) (w 0x2c464e8831e86e7 0x1cf439d83ef0e29 0x5ac12f86250ae6 0x2372191c1250646))))) (q (q (q (q (w 0xd4450947158ce2 0x11fc270855086a3 0xdf416d83c89627 0x1a6c3d9435186a2) (w 0x8244dd43c98c0a 0x1a6e177829a8c0b 0x109a4ddca310be1 0xcd41ee4b158106)) (q (w 0x4a457c4b178482 0x1a40b84af98d66 0x2c6e02c895e9633 0x233e3aa873b119d) (w 0xd7e1af82df0795 0x173e2e782c90b25 0x12cc25a803507f9 0xbbe1778464806b))) (q (q (w 0x17c21fec3950ba9 0x4ac52e4b1d8032 0x3f407a85fe94bb 0x28f607d8a3c963f) (w 0x249a4efc35b13bd 0x15e432885fd14ba 0xfe425c492786ee 0x12a45024b218246)) (q (w 0x2c8e1cd834a940b 0x3e607c88330bf9 0x1c92072c0e50be1 0x15f438748338af6) (w 0xf2c3be8a4a964b 0x174a3bec21506b6 0x1c6a2e0c5c10716 0x17a453a4b278296)))) (q (q (q (w 0x8f42ac4b29874a 0x2cb61ae88069657 0x2cb24dfc07d137d 0x2002596c201070e) (w 0x83c597c4e306ce 0x98e13082629663 0x17dc34a84dd0be1 0xc143048a4a9667)) (q (w 0x24e2208092966b 0x27841a482fb0535 0x21ec57580bd03da 0x153a1a4c243091e) (w 0x203c2e44b37843a 0xd1c0da819a8b93 0x10420dac1e101da 0x12c198480f9312))) (q (q (w 0x2cee28d8a769673 0x2cf628f83ff097d 0x26020ffc05f03fd 0x13b441049818a3e) (w 0x2c261b38b089043 0x460b5801102cd 0xa8459fc8c90ca1 0x128c17d80e09683)) (q (w 0x244e2bc89129687 0x1dda5a2c3a30659 0xd945694b47866a 0x4d64dd813495a7) (w 0x3ba4ddc2dd1185 0xd6c29e4b4982a2 0x2d361ae853c9697 0x7ec28284e30fe9)))))) (q (q (q (q (q (w 0x2d4610b886c969f 0x13121b9c30506e5 0x253e0a58947129e 0x27de0ba89f70675) (w 0x1a225a9c47f0c71 0x118c2084b558cc2 0x118e27788888823 0x5b2284c5090a8d)) (q (w 0xfc425c4889949e 0x2d5e27884ae949f 0x155a5acc4470aad 0x2d7628c8b5b89d2) (w 0x271a5afc5191379 0x148c4634b6182ae 0x2d8e0ab88a4918f 0x260a3d6c1450f59))) (q (q (w 0x26225b2c30506ba 0x14644c44b678a3e 0x1dce122877296d3 0x12da3c5c2050f15) (w 0x1a7439344b78b62 0x17b42528a2896d7 0x2db60a3800c9453 0x292a2fac0f50be9)) (q (w 0x212e3cf87451096 0x2a02436c21d10d9 0x18e2540c79f0e8a 0x137c2a84b6f89ca) (w 0x99441a4b7188fe 0x38423480d6906b 0x2a0435b4b738476 0x1f9c411816a96eb)))) (q (q (q (w 0x14b42614b77824a 0x1fee1ae87fa96f3 0x2176242885d10d9 0x15e23bfc77f0cc5) (w 0x11ec4284b7b85c2 0x182c0b54b7d8a02 0x192a305c05504d2 0x2dcc21a464b871e)) (q (w 0x10d25bfc4f509da 0x21f25c0c4f509da 0x146426144098812 0x2ace2778ab290fb) (w 0x2e0e07480ed037d 0x2e1607d8367062d 0x98a0d0c4d10341 0x1bf41734b8786aa))) (q (q (w 0x19342fe865b0246 0xf2c1e282bf0caa 0xb4e11082d29713 0xdb60e0836d0391) (w 0x2e2e1b182110795 0x2d5a4f2c33513c9 0xb340264b578216 0xb3605b87d308ca)) (q (w 0xc1410680fb0ff9 0x1e2422f85d088cb 0x3dc01987551666 0x260c272867b0032) (w 0x20f41e287fb0ffa 0x11942dc83050f96 0x232a019c3630702 0x162455a47cb8bce))))) (q (q (q (q (w 0x23ee28188fa8fa7 0x3225c6c10902e5 0xe1c3e642d585aa 0x1e2e171878a971f) (w 0x1f42468aad10bd 0x2ab645e84c2891b 0x972487c23b121d 0x1f8c2a34b9185e2)) (q (w 0x2e4e1b483da8fc7 0x2aea350c5350d41 0x17e235ec2370d7a 0x2aee1b4836b0b32) (w 0xda20c6c18d03e1 0x204c112888b05da 0x140c09283c89027 0x2e5e407892e972b))) (q (q (w 0x17da16ac47505a9 0xfb25ccc05b00aa 0xfb62578445083a 0x153a20ec5e912f1) (w 0x13025cdc50b0406 0x10bc4e24b9d9222 0x28561818a14938b 0x2bf22e7c5cf0ba5)) (q (w 0x88c5b14b9f80d2 0xa345c8828a96c7 0x16bc2f4859e9723 0x1034262459f8b52) (w 0x2e8e0a8832e9743 0x16ae18185ed0b55 0x38244cc10d1131 0x1eaa5d2c2410606)))) (q (q (q (w 0x142c4cd47ab8216 0x2e9e2f68ab29337 0x2ae240fc4ed103d 0x8644c84ab989da) (w 0x2ea605b80dc9323 0xbac36783691039 0x10ae2f4842a85d7 0x109a367c47b1259)) (q (w 0xe0430d4427803e 0x20762dc8b2e8c37 0xe9a2fac0fd0be9 0x140c467492d828a) (w 0xcc402181ea919f 0x8544ed4b2f8316 0x45408d8ab093b7 0x45408d85f69757))) (q (q (w 0xe0c1bc85fa975b 0x2ebe11e899c86f3 0x325d8c2e31715 0x18e25d9c105021a) (w 0xf142e582bf0876 0x232615088c90796 0x27d24c0c2471301 0x50458c49f581f6)) (q (w 0x2c662528b2a8283 0x152c2a784d910fd 0x9ac190487f8872 0xa8c2e2426b863e) (w 0x2472595c3610786 0x10d25dac72d0592 0x25fa5dbc4e909de 0xaa4049497f8bd2))))))))) (q (q (q (q (q (q (q (q (w 0xaa614b864e8127 0x2d12327c23115d5 0x51c4f24aeb82ae 0x229611188a4828f) (w 0xbaa4f2c3f116f9 0x4940ef42eb8476 0xd26293834883bf 0x250a5a2c363169d)) (q (w 0x484305494388d6 0x217610e885c8c17 0x2c8a4ddc9bb1421 0x259a0c9c3690326) (w 0x1552508c5ed048a 0x280a163c541058e 0xed42f04a038bce 0x2d3e1b0892a9647))) (q (q (w 0x173a3e5c8f10f95 0x16fc366842d0a1a 0x1ebe2f387ae8b7f 0x2df62dd84cd0b8d) (w 0x2ee643a86e7133d 0x26223acc3670eb1 0x2d644474bbb8a42 0x147c240488f8a46)) (q (w 0x14bc1108ade8903 0x2d6628e8b5a95bf 0x1ff2407c80f097d 0x1f45c64b5b860a) (w 0x2ef62788972971b 0x7022b5c56b0f09 0x1afc4674bbf89ea 0x249a5e0c6250c5e)))) (q (q (q (w 0x14bc2f04927924a 0x232e2f488ca8a5f 0x152a0a0c2290281 0x2c6c0b647058e0a) (w 0x161c3ef4b1b82ce 0x17922c3c2df06c2 0x127c3d747df86ea 0x2f16085817a9787)) (q (w 0x114615c84510b15 0x1da25e3c5031769 0x9043e247698bce 0x2f262818a488f8b) (w 0x1cf439d8837063d 0xfae1f584ae863f 0x3ba34dc2fb0d35 0x1d8c533483782fa))) (q (q (w 0x233a1b0c36105be 0x1d8e33d86830d76 0x8541b184e31551 0x141435286049553) (w 0x17b411987948c0b 0x1e5604e88548d4b 0x25aa42ac5eb1675 0x11ec2a7496b89c6)) (q (w 0x2f2e1f786049677 0x2a8a5e6c0110c19 0x170a551c00707d2 0x10ee26f85470876) (w 0x1cdc08f8a051799 0x12e25e6c5050406 0x6240e04bcf823e 0x2a860908aa097a3))))) (q (q (q (q (w 0x28d25e9c445095d 0x29325eac529044e 0x1494446446f88de 0x14962928a88911b) (w 0x1f2a3b9c51b0ee5 0x2d9c21a47cb893e 0x4b42f84a4d96d2 0x17c64c18019024e)) (q (w 0xdfc18287fb0ffa 0x5d4040833a9513 0xbac37d4b6782e6 0x13b443046fb86d2) (w 0x6e44a5836890c3 0x5404a41b98446 0x1c0200ac2a70356 0x13bc1f540958a62))) (q (q (w 0xa9e0a48ba08357 0x1c0628189850069 0x2aea4a5c07112a5 0x1b4448043d187a2) (w 0x2b4c33087be92a7 0x23e647c8986930b 0xc1407d8aab0eb1 0x2aee443870c9557)) (q (w 0x1e5a5aacb551709 0x4d23d8c52b0f62 0x14ac26141358032 0x1e4627787909743) (w 0x2b3621686b11599 0x11ce0f7847303d5 0x1f4a184c309145d 0x1f44e047d385f2)))) (q (q (q (w 0x7c4e043e787ce 0x133c2ae401f895e 0xec19444cf8ab6 0x21f4488403d807a) (w 0x29aa440c1511102 0x17b419987d31106 0x4f40828a6e8fa7 0x9dc05c82d6945f)) (q (w 0x9de15283168173 0xbb448583691141 0x13fc21648a1844a 0xe561ca863897af) (w 0x25164a281fd1291 0xe5a4a4c4df1485 0x152a339c64d0ce6 0x16cc4984a4396ea))) (q (q (w 0xe8444d4b758622 0xb7c16d887e8743 0x141410488d30796 0x234e1d18a789137) (w 0x6fa53cc2131039 0x163442141a18342 0x2ee20dfc8731262 0x8041cc484386ba)) (q (w 0x1ede3db85f88733 0x1cb2164c2c90e19 0x162a373ca550dce 0x13ec5764bd9856e) (w 0x2f6e2bc898295db 0xfaa4b0ca4f12c1 0x26521f5c4351702 0xfd425c4a4f86ba)))))) (q (q (q (q (q (w 0x16ec3f14bdd8266 0x119c21247e389b2 0x4d2233c4230ae6 0x26a418783110266) (w 0x1bb433786090d52 0x264c29e87e10de2 0x4cc00c85fc826b 0xc3c1888a870af2)) (q (w 0x18243f58321061a 0x1322186c3050cde 0xc1414045738226 0x1a4c16d8a388503) (w 0x1744266843f08be 0x1bc43f785c50f12 0xc142dc82810dca 0xd945c3445f86ba))) (q (q (w 0x17460a288b6899b 0x142c1c981fd0fd9 0x1fb61148b9e8d53 0x117a45bc5a301c1) (w 0x1f445d445f8702 0x2ec1dc81f09177 0xee6244802283e3 0x119e01d804708cd)) (q (w 0x37c06c82ab0155 0x366475854a8157 0x21a2155c35b08c9 0x119602d88411046) (w 0x1226336862d02d1 0x26a2232c0fd08c9 0x2e62411c5b913d2 0x2d92434c16b01ea)))) (q (q (q (w 0x19844ca48eb86fe 0x2e640b546618b8a 0xc841618a589327 0x1d040b386250e7a) (w 0xe182800301ea 0xb0e07d8abf0eb1 0x198607d83670cc1 0x97c2c68453081d)) (q (w 0xd9438185c4881f 0x12fc236880e8e07 0xc4225fc52108db 0xc1401987ef0352) (w 0x16e440441a986c6 0x20260a784c286c7 0x1ff2407c38116c9 0x2aaa4f4c3050702))) (q (q (w 0x5144be4a3983ee 0x2a1e08587c092fb 0x26ce11d83031365 0x5a229bc53715d1) (w 0x1742555c05b01fa 0xdac05445d187fe 0x10c411288611572 0x35c01f84108153)) (q (w 0x1046237809d1092 0x2322218c58d1035 0x7ec019484996fa 0x167416785de957f) (w 0x22b629a88ac859f 0x2cea5c3cb991081 0x14ac5cb4b3b8a02 0x2b441884b978866))))) (q (q (q (q (w 0xf141e582bf15e6 0x16ec26c880095a3 0x16142418746973f 0x8542d987fc8907) (w 0x6aa5efc35b0ff2 0xedc29741ab821a 0x83407d8af297c3 0x2f9624e80e097c7)) (q (w 0x27d2475c13111d5 0x122419049f580c2 0x199e2dc86668913 0x6725c5c67d1715) (w 0x2adc38c44d189a2 0x2bc64b98af0956f 0x276a079c0f30e99 0xdfc1554be78b62))) (q (q (w 0x1e7c3a28b748557 0x148455b871e96eb 0x189c1df85e70bc2 0x2dd433e83c506ea) (w 0x16e4393820d01f6 0x1b942e584e30e46 0x16cc1ad87590c12 0xdd42f3888497d3)) (q (w 0x3ec5ba867d078a 0x1c9c5f48709041a 0x172c27187230b72 0x16cc3ac86090dca) (w 0x14843b4488586b6 0x1c943e98b2496eb 0x1e4450084030012 0x341f4801e8fa7)))) (q (q (q (w 0x1f4c440401f91c2 0xe6437c47d3803e 0x28061ae87270e12 0x1e4438c80f1020a) (w 0x279c44084f90a42 0x7e00f87d3118e 0x1f4e20289190989 0x2874440c1050019)) (q (w 0x109e21381109233 0x1e2438486a50e31 0x197439e8755130e 0x2bc437f83050eb2) (w 0x7c37c87270e26 0xf943e9891916ea 0x109a3c4c791092a 0x130c074815b0186))) (q (q (w 0x1f4c48c878909f2 0x7c24a83e50f22 0x78426a8434884f 0x7862138b3d0986) (w 0x131224ac49f0aa9 0x56c3c4c87d1222 0x7e213801f149a 0x3a621380e90f11)) (q (w 0x7c29181e10929 0x2934006401f81d2 0x7c0828a1d084e 0x12bc1f4800c803f) (w 0x7e213801f149a 0x146426180ed09a9 0x109c59e801f086a 0x13bc59e8434803f))))))) (q (q (q (q (q (q (w 0x1c8200fc01f09d2 0x2a9425c40e9844e 0x7863aa873b1396 0x22ba213c52b0bb9) (w 0x13be14b86f70dae 0xa5c1b581a10391 0x1c40a481728343 0xc141ad898280e3)) (q (w 0x17a417683d68daf 0x1ca431088628f13 0xd9c27186028c43 0x218e0e681628fa7) (w 0x2362024c0491671 0x4945158a2d0ad6 0x15ae3aa873b0a06 0x1c4a457c9bb0795))) (q (q (w 0x2b3c58f48d98ef2 0x143c5e649199636 0x6b400b83169307 0x1e1200bc75d0f3e) (w 0x6b63aa873b0a06 0x139a18bc49f1469 0x1552273c5110a2e 0x179c4bd45118462)) (q (w 0x12d409283968ebb 0x1a4c2df84a70cee 0x16fe2428b36872f 0x24821c6c50b0719) (w 0x4c436b467789ea 0xe1c472478586fe 0xd7442448e590ea 0x3341e5445788ae)))) (q (q (q (w 0x257438f40cb8196 0x146421a40cd8e3a 0x1e160fd87849093 0x1faa1c4c3890ea1) (w 0xe4439e8755058a 0x1dc035800c858b 0x62436a47eb8e1e 0x248610987468dab)) (q (w 0x88423980430f19 0x145c05881da8087 0x22d645a85d28163 0x13124aec22915d1) (w 0x23dc210403f807e 0xa3e147870e8843 0x52609f81490019 0x1aa24bdc0b70019))) (q (q (w 0x1c4c38486ff09c6 0x138c4a246a98b72 0x26ee115894a928b 0x322037c06f0e1d) (w 0xbdc15480e108d2 0x32603a8241052a 0xa562798499142d 0xaa61b384e30b95)) (q (w 0x1c942be8b910e1d 0x1c3a17bc2a7131e 0x1ee4387428b8516 0x39600c80e488d3) (w 0x80638482010df1 0xf456c809f15f9 0x2dc3ca8a83114a 0x83437c44f3894a))))) (q (q (q (q (w 0x2d641de420d8dfe 0x172e27482450ee6 0x2e7a3b9c5e71345 0x14cc20547b996fa) (w 0x256e11a895a8817 0xfaa292c5e70a49 0x12744d943eb821e 0xea61d487889347)) (q (w 0x2dfa064c0070191 0x20440dc4789812e 0x5e07f80168373 0x2cba4d9c5b91659) (w 0x16e445f43ad875a 0x1bee11786fa917f 0x244a1e8c3d307a1 0xbc43874913860a))) (q (q (w 0xbce179870e85e3 0x1c3a17ac2f50e1d 0xbf4387425984b2 0xbfe17f870e85fb) (w 0x1c3a199c3330e1d 0xba438743018602 0x206040870e85d3 0x1c3a043c0870e1d)) (q (w 0x1dc387407b80f6 0x1ae035870e80ef 0x1c3a039c0730e1d 0x9b43874337866e) (w 0x9be137870e84db 0x1c3a13ac2750e1d 0x1fc387427384e6 0x9c6138870e80ff)))) (q (q (q (w 0x1c3a143c2870e1d 0xa343874285850a 0xa26144870e851b 0x96a13dc27f04f5) (w 0x9fc045425b84fe 0xd0613f83408117 0xcea19fc27f067d 0x45c001427f84fe)) (q (w 0xcee26c86d28007 0x108a2bac2730ae9 0x1d9435e46d3810e 0xd9c27189208e1f) (w 0x20f61ae883c9243 0x279e13983330651 0xca41ea826d06d1 0x285e19981570746))) (q (q (w 0xbfc516c33307b9 0x85c5a78ae4949b 0xb9c26f8acc954b 0x17dc2ff865b1682) (w 0x31407e80f50bea 0xafc10d835d0f72 0x8f445547b994aa 0xc4a455c0970602)) (q (w 0x4e07e81690026 0x11a2566c2730511 0x96453444698666 0x2b96199828b0656) (w 0x382511c3371445 0x2ba604c82f300ee 0x2f9257ec2710019 0x3ec5824b1b8602)))))) (q (q (q (q (q (w 0xd7437c86ff041a 0x2cb638d873e964b 0xa6a597c1450981 0x1c7259bc2f505d2) (w 0x2ce6219842f173a 0x5dc4ea84051299 0x101619b80870296 0x10924a6c2730519)) (q (w 0xfcc5e74b3d810e 0x21225a0c71d0e3e 0xccc44f48498a3e 0xbac5d4489f84e6) (w 0x38401c80dc85d7 0x43e0878a908073 0x5e2513c07b144d 0x325a7ca2516da))) (q (q (w 0x3201ecb4f007a 0x325b6cb4f00de 0x225c0a38b758206 0x52c19a82371282) (w 0x250603782f6828f 0x2dd25bec08102f1 0x52c0bc81751386 0x7340e785d282f3)) (q (w 0x174e18881af0b66 0x25ca516c3a51459 0x13b43d84b759702 0x1ec63978b75125e) (w 0x682497c3350fe5 0x63c07740a38146 0x63c59b85a8831f 0x63e2ca82a7001a)))) (q (q (q (w 0x244a5adc37f16b5 0x36a489c67114ba 0x1d9419c4b7f893a 0x270c17b433980de) (w 0x250217bc335000e 0x9724a0c0070eca 0xa3414582f115ca 0x24dc5a7428b84e6)) (q (w 0x270e1268288926f 0xa2406d82b104b9 0x1b418080450096 0xfa003c0070946) (w 0x2b04006403b8076 0x7bc0f981890316 0x9040458176807f 0xcd40068a2f027a))) (q (q (w 0x22e040817080db 0x20aa064c0990191 0x4f4530482b86aa 0x248e03589229583) (w 0x229400682f3013a 0xcba572c22310b2 0x11c13d4b4f84e2 0xbfc17c8ae314d6)) (q (w 0x9ee1d283d70752 0x9c423442f98666 0xeac215407380e6 0x2b8e136832a8857) (w 0x2a5214cc2990751 0x2eec4de43a984de 0x9141ef49bd8a42 0x1d944f543df8eca))))) (q (q (q (q (w 0x1c8611f872093d7 0xdc42e5888d0869 0xf7c4f58ab3068a 0xbfc3b282450d7a) (w 0x223611f8b928b97 0xbfc4658449155d 0x2d7a54ac5951406 0x2acc21a4b5f96d2)) (q (w 0x123c274843496d3 0x9144d28ab30aae 0x2d64448843489d3 0x2db2119c233111e) (w 0x9145178335144e 0x22445ae8b68911f 0x2a5e5ac8a96934b 0x224444982950869))) (q (q (w 0x2fc16b4295848a 0xe8c446859904f2 0x118c47f8966817f 0x2a5c238853e85af) (w 0x2e9c2ad84cf0b4a 0x1bc03d800c88c7 0xab4159828e80df 0xcbc12c8afc855b)) (q (w 0x22e078808a8567 0x28da238c47b0a11 0x14bc21a44cf866e 0x10d2284c5e70eba) (w 0xc2c1a1453f817a 0x18c432681830b7a 0xa3a0c1c2e70cb6 0xda2159c6a30566)))) (q (q (q (w 0xb9e1d282f915c6 0x17440a28ba10869 0xc2e15f829285f3 0x8a456f85370869) (w 0xa2612f82888687 0xaca2adc2fd1539 0xccc0438ac10296 0x1bc59b894c8567)) (q (w 0xcbc195813d075e 0x10d21d7c273066e 0x14844bc45a58932 0x9cc2b845d18bce) (w 0x10d2326c5950c63 0x16542f484270e72 0x27417980e0884f 0x9bc14642f38446))) (q (q (w 0x1124213426f85d2 0xba617f85e90b2a 0x9d403581550099 0x25b4558404d881a) (w 0x165429485dc82ab 0x225c01e440d8bce 0x1d761d28b16807b 0x22e2446c30515a5)) (q (w 0x50c1a1489186aa 0xa061ae82808687 0x1e5a030c06114a5 0x21c4df84c51466) (w 0x32449c3370296 0x1ac03b81c10312 0xc044da84f5013e 0x25b604f8b1a9173)))))))) (q (q (q (q (q (q (q (w 0x1ec43cb87a51221 0x28b2519c72f16ea 0x166c2ee4a2d8bd2 0x17442f3801f137a) (w 0x112c16783688bbb 0x42c11b84af089a 0x13d40858bd30bd2 0x113604387d6859f)) (q (w 0x112c0c784bd0add 0xfac08584af088a 0x14c4295843509ea 0x9cc46a418f8b2a) (w 0xfb45788110897b 0x107c233807f088e 0xf94201871b0846 0x108e1398a228223))) (q (q (w 0x88c4da853f01bd 0x204233c301088f 0x111c24984348a57 0x10a29fc301136a) (w 0x1d941ea49bd8316 0xff431c4765846e 0xcdc37c43fd910e 0x2741d8803e946f)) (q (w 0x18245794a53812e 0x88c29f4a978d0a 0x2b42558c04f153b 0x189c316879f0d06) (w 0x5b455886f69583 0x14ac37b4a8b9516 0x1bda295c479090a 0x119e47b808508ce)))) (q (q (q (w 0x28f6342862f1479 0x1fea00bc0170cf9 0x17c65ad837f0be2 0x562544c35d1511) (w 0x1c4c51b894f0e22 0xfaa0acc6f91512 0x130c1dd8149158e 0x179439c83af0752)) (q (w 0x63e37c8753031e 0x56454484050e25 0x1d4c3848209031e 0x63e37f83bf0df2) (w 0x239a1ddc8330e39 0x2e1c5d6471190d2 0x1b3c34a8711022a 0x19fc34186290d76))) (q (q (w 0x18a610d835d14aa 0x1ec457887c10869 0x1c4a367c8e30e5e 0x1c74314837f0c62) (w 0x97c36e47118b2a 0xc143fd824d050e 0x1c4c19e87df0436 0x2d8219ec15f077e)) (q (w 0x216c59b833d04e6 0x165438887090a6a 0x1c9c0c786cf0776 0x1bfc26c84df09ae) (w 0x8844a1418f89c6 0xcf637c810b028a 0xfac388c6d50019 0x514153846b16f2))))) (q (q (q (q (w 0x254a153c6f90216 0x27a440786e701fa 0x1ce610d835d0702 0x11e44d783750661) (w 0x162422485af0b1a 0xcc60ab84f90f52 0x19fc34685610835 0x235c1ba8a55100e)) (q (w 0x13c03b86f7090a 0xfbc0068259159a 0xbd419884c9131a 0x9cc42c815714f6) (w 0xa9c10d87390e26 0x16e41ae871d0776 0x27da198cb4d0e12 0x15860858221080a))) (q (q (w 0x2384434c8590019 0x158437c87390e26 0x1c241988973117a 0x63c2e68b4d0bde) (w 0x137c2a083bf09ae 0x1c4a0c7c4e30dfe 0x1f0444180f116b6 0x28cc3d88435098a)) (q (w 0x14f410487270e5e 0x15862bf87248663 0x2cb2153c2a70679 0x25cc1988709117a) (w 0x138c1ae86ff11d2 0x139a0c7c18f09ae 0xe1c4d988df087e 0xd7437c87090402)))) (q (q (q (w 0x2d7c21a43318b72 0xcc40618499091e 0x1c8c00f81a30aca 0x207c1f540c3831e) (w 0x10241988523155a 0x1c8c0d180c30e4a 0x14842ee40c3831e 0x30c19ec7270663)) (q (w 0x10d2061c18f0e46 0x89c29285e701d2 0x21c443e85a4887f 0x148c3d681450aaa) (w 0x7c47444e78472 0x1bdc10288de8a4b 0x5243d580810b4b 0x13e428f851907d6))) (q (q (w 0x203a28cc3870b72 0x1c4c08986f7040a 0x15544a384c3094a 0xd7439385250a32) (w 0x1c2411c89a50bce 0x2044b6451989ce 0x1c9c2dc83870b4a 0x8e427c85211092)) (q (w 0x30a28fc35d0e12 0x135c0c787230a32 0x57c51b81788187 0x57c51b814b112e) (w 0x1c9c1cc870882f3 0xd6c27c85210a46 0xe6637f86f901f6 0x1c8c01988c70e25)))))) (q (q (q (q (q (w 0x148606186ff031e 0x130c33f81131209 0xd6c2908709133e 0xe6437c80fb041a) (w 0x30c37f818f0e46 0x1ff4539842c8b4b 0x1c2450083870a2e 0x1694290805b00aa)) (q (w 0x7c2ee871d0e4e 0x8341ad84dd09ca 0xe6437f86f901f6 0xe660c787230186) (w 0x2cca28bc24316f9 0x76c01885d508c2 0x69433d863d0eaa 0x2b244ef80f701fe))) (q (q (w 0x148c38481fb070e 0xd6c0c7872309f2 0x1bfc272839902be 0x129437b40318186) (w 0xcc0fa82110aaa 0x135c01889470e26 0x1bfc0c787230732 0x280c5cb40318186)) (q (w 0x1a6424f8499086a 0xc439380c38ee6 0xc626b818f0e46 0x20ac0c7c3650c71) (w 0x69c18841a5932a 0xe4c334898b0f3e 0x3ec1828987023a 0x2e8c03f89fe834f)))) (q (q (q (w 0x7ba145c2730516 0x53c0c488471022 0x213c1ce414f844a 0x89440983d107b6) (w 0x1d041b289d08733 0x1c0c5884461960a 0x18943cf87450e7a 0x3d45cc816b0c4e)) (q (w 0x16e423286d108c2 0x131c0064521860a 0x1c4c290871d12e6 0x1c241128a17029e) (w 0x150c283850b1202 0xc438c84d709f2 0x138c37f84d909be 0x11ec3b8858e898f))) (q (q (w 0x18b444484608a87 0x1a5458f81a50cc6 0x182c2c88543085a 0x13020d2c3050b72) (w 0x53e4b9814f0f2e 0x1ea43d289ff0fad 0x53e4b988bd029e 0x5aa230c5210d29)) (q (w 0xc3288b990da2 0x1d5416287030b82 0x1ad431786090e8a 0x11ec2a786bf0d6e) (w 0x16e423281a508c2 0x1dc37d4003860a 0x6961128ae7012e 0x62442381b90381))))) (q (q (q (q (w 0x6320dcc225020e 0x268c29f839d0f52 0x3405b806b09de 0x1bdc0d288bd0372) (w 0x53c38e80030432 0xe47c8709044a 0x11a2035c225142d 0x2b9c03b836904da)) (q (w 0x8414341c18476 0x15ec3928273129a 0x32230c33305fe 0x1c742308883169e) (w 0x118600187130666 0x11844b980730019 0x118639180030e26 0xc1c1fd88870ad9))) (q (q (w 0x12ac34385b70af6 0x2e6c22d86530d2a 0x190c36086bb03b6 0x1bac37686ef0236) (w 0x157c39688b50de2 0x5f414e83750e4a 0x29ac196825f04e6 0x41c0a88ba31692)) (q (w 0x1c24101846101c6 0xc389833300d6 0xbfc39185b90962 0x1c6426b82ff098e) (w 0x1bfc26c84df0062 0xbaa001c72309c6 0x38e112849d013e 0x46e2c089730e39)))) (q (q (q (w 0x46c006898d0e7d 0x54626b84e30dfe 0x76e296853307d5 0x342c087a30e39) (w 0x1bfc001815103b6 0x54639186f909c6 0x1bfc0a881070da9 0x46a0a8c72309c6)) (q (w 0x19d427186ff09ae 0x1c2447c87130006 0x76e39186f902a2 0x1e5c175c1911221) (w 0x1c7426288e115e2 0x271408d88830b02 0x1c2447c871303b6 0x138c37f84d702a2))) (q (q (w 0x1c8c37c80030b9a 0xd541c786388007 0x10b458f8b050e82 0xd94582411b823a) (w 0x474216811b163e 0x13c4d187d08237 0x1b3c2bd871c82a3 0x135c39184e30dfe)) (q (w 0xc39382e90e4a 0x109a0edc0310e32 0x15fc392859511e6 0x76c36785e90e3a) (w 0x138c37f80030e4e 0xc426b87230e32 0x76e1998aea8007 0x56c1cd833307ad))))))) (q (q (q (q (q (q (w 0x1354076819b036a 0x126421a84c31312 0x8cc4d285530902 0xbfc00185ed09ae) (w 0x1dda0adc0310e32 0x8fc4d241b58666 0xc2f6815b0467 0xcaa0adc0310e32)) (q (w 0x8fe199827314d2 0x162411f81a70e25 0x1bfc0fb88330b5e 0x1c6417f85ed0df2) (w 0x1c2427c87270062 0x56c42484990a46 0x1c642f682330006 0xc19880030062))) (q (q (w 0xc00f871d11d2 0x130c26984348007 0x4fc037415b88d6 0x1d9c0bd8175034f) (w 0x1c6a11fc0030062 0x1c944748a1d0292 0x42c11b823f0afa 0x135c39184e30dfe)) (q (w 0xcc601887190006 0x8fc4a08a271101 0xc19882450ece 0x2692001c0310e32) (w 0x149400140318bda 0x17b414a40038662 0x25c03b8b72847f 0x89405e81f3117a)))) (q (q (q (w 0xbc4565429585fa 0x1ae199806b02ae 0x23143d4852d0221 0x22f40dc800c8223) (w 0x8c47641a5834a 0x2ad43e8402391ee 0x10d40f78589045e 0x25fc456852f02fa)) (q (w 0x5b40d785350756 0x17a431686070e12 0x1c9c3318113023a 0xd9c3338759160e) (w 0x3ec10782ff0006 0x36a117c3050dfe 0x25449e849d0136 0x220c03b8a7701b7))) (q (q (w 0xe9414c8249065a 0x219439385e9145a 0xccc17f81db0e12 0x1bfc391822f0e26) (w 0x1b844ca41db8df2 0x1f442428824845f 0x692124c71d0dee 0x10d40c684ed016e)) (q (w 0x63611287a9052a 0x38e27a80e30349 0xe743a084110ae5 0x38c3d4818d06ea) (w 0x89417f80030492 0x10d427681a4852b 0x2743098923034b 0x1bdc071818d073a))))) (q (q (q (q (w 0x89417f82950432 0xa5637c872303b6 0x13d427689110045 0x76c14a8023829e) (w 0x636071818c829f 0x11dc02680e30349 0x1be40018249009b 0x6960a7872303b6)) (q (w 0x864026c04d0ded 0x1be439181db034a 0x4460a78111029e 0x53e1aa83650ca1) (w 0x20043f2847f1201 0x164430585f7029e 0x53a0d2c5b9060a 0x18bc16289910da2))) (q (q (w 0x1f942a886bf0d6a 0x1c9402685b9090a 0x1a843938003034a 0x10d2011c0230e3a) (w 0x218404e804d8c26 0x38c0c68811073a 0x3d401182190dee 0x1be408880f101fa)) (q (w 0x76c11282ff0e46 0x34c0ea85488047 0x80c38e87d1090a 0x13d421a40e38dee) (w 0x446367872f0f62 0x17ec32c82e501c6 0xe3c30b86bf142a 0xd94315862f06ea)))) (q (q (q (w 0x59c3a0834d06aa 0x80c1df8003160a 0x23e439385e9023a 0xa7c0a787e6831b) (w 0x22c4071838f05ca 0x1e7c39e86170d7e 0x189c312862b0c5e 0x1c7408e86f71322)) (q (w 0x1674224809481c7 0xbfc50a836912e2 0x2e0c264411d8bd2 0x104433b81a1012a) (w 0x4741cf836b013a 0x17dc32d80e30476 0x44438e860b0bea 0x63407880fd01ea))) (q (q (w 0xc1417f83bf0006 0x1c9c17487250406 0x1be4011870911f2 0xcb2011c1db0e46) (w 0xdd431140e38666 0x59408980e3023b 0x142c2a786bf0c5e 0x38e03587090406)) (q (w 0xccc2f482e905cd 0x1f4424280e2831b 0x1c740c687270dee 0xccc08e855a81c7) (w 0x1c9c03587090a16 0x23dc2d4411d831a 0x246c1fe858d0996 0xa2c3a587250b1e)))))) (q (q (q (q (q (w 0xd941aa833305fe 0x16e43a4858311fa 0x38c0d0c50b0006 0x4744cd86b50eaa) (w 0x63439388fd069a 0xc03587090406 0x5405780d081c7 0x26445d6860f029e)) (q (w 0x80c38e87d1090a 0x38c0d080fd0dee 0x18bc30c8755023a 0x1d241a686bf0d6a) (w 0x80c00188fd1336 0x16e403587090a16 0x19d200ac18d0e4e 0x1ae21789c516ea))) (q (q (w 0xfa421983ff0841 0x1c4a057cb7500fe 0x1be40ed8023002a 0xa8c2bc40158e46) (w 0x189c44280f910e6 0x8bc09081170cfa 0xc5928bdf0fa6 0x3ec38c835b0436)) (q (w 0x189a011c6f90dfe 0x181c42640e38fa6 0x12c409c80e7035e 0x11c45eb40e78006) (w 0x26e207cc54b1626 0x1afc3428a971756 0x39c08a85ff01f2 0x2b6c0b6802d00b6)))) (q (q (q (w 0xd6c10d800301c6 0x1bfc011871901f6 0x1c7439186f9002a 0x86c001883c8047) (w 0x1c244108a8a805b 0xd743018b5b0c4e 0x152c22b855081cf 0x18bc3a286830d7e)) (q (w 0x184a07cc6270c5a 0x1dc21a88bd14a6 0x208411184471172 0x13fc31441158602) (w 0x11e408a870906fe 0x15445b886f709f2 0x86c00189f10a96 0x14d42f28724822f))) (q (q (w 0xdd41be87091252 0x276452a89a11122 0x1adc342866f0e8a 0x3f407a81170d7e) (w 0x1c9c1ae80e701e2 0x1c6410d8003005a 0x39e38e83050e46 0x2a5c27e850716a5)) (q (w 0x20043f2838506f6 0x1fbc2dc87cd0dca 0x1c7410d800306ba 0x19445d6816a822f) (w 0x18bc4b482c100c2 0xd3c06c86bf0d0a 0xe1c285899b06b2 0x200206cc21b0a7a))))) (q (q (q (q (w 0x55c1ae85b9108a 0x3f407a80d90e12 0x1c6410d8003022e 0x39c389871d0e46) (w 0x1c241798b6281b3 0x15440e984f908f2 0x1adc0278a550a96 0x180c0b3816d0cfa)) (q (w 0x86c07c835d0492 0x11e408a41178006 0xc4f885510dee 0xa8418541158a6a) (w 0x1d1452a83cb1122 0x45435f86b70d0a 0xd7410d80030396 0x74c4c941158e4e))) (q (q (w 0x11c419d86290d2a 0x86c07c854b16e2 0x1845d5816a823b 0x29541e582a10706) (w 0x1afc35b86850e8a 0x3d408a8709023a 0x3e408b80f101fa 0x86c00180d906ba)) (q (w 0x1c4c38e87230e32 0x1be400a802301ce 0x44c3ba87268047 0x3ec1ad87a113d2) (w 0x1c6410d82ab0e12 0x130c27c881c80c3 0x3665a5870902ae 0x13c26187d70129)))) (q (q (q (w 0x38c56d816d0226 0x1c6410d80d90e4e 0x186030871301f6 0xbaa016c02d0e31) (w 0x3426281070f4a 0xb438988e11106 0x1bfc0888727015e 0x1c8c37c802300c2)) (q (w 0x38c0b64015802a 0x83c00a871d00ca 0x8e37c80fb0e46 0x73c34a847d0a99) (w 0x17c0478163175a 0xc0c2d7402d841e 0x1c2401686f70946 0xb638c85e90e2e))) (q (q (w 0x402c8863030d 0x237430886350126 0xb45ef8bb110e6 0x171c22085830b76) (w 0x6bc0d983570552 0x1c9c30486070dca 0x213433e86270d6e 0xd9c3e98b55170a)) (q (w 0x83c07d802304a6 0x1c8c37c80030dfe 0x2dd40064001802a 0x8e42c88e1122e) (w 0x1c6c48b8b751179 0x32016c57d0e4a 0x7645ba8af11692 0x1ac261846b02b6)))))))))) (q (q (q (q (q (q (w 0x2d34384406191c2 0xffc245841e80d7 0x1844418b7507d2 0xb438488f90e26) (w 0x1c8c47481110e4e 0x600a86f90002 0x2d745db84910ab9 0x269200ac2471302)) (q (w 0x17b42a089870ec2 0xc143ac865d0e7a 0xcf437c80010e32 0x8cc37f402d8002) (w 0x438c85ed005a 0x58c00a87d0805b 0x2bac38481f70ba6 0x18bc37c80fb0bda))) (q (q (w 0x1d54372863b0c12 0xc2dc85c70db6 0xccc000871906ce 0xb438981b50dfe) (w 0x16aa00ac0010e32 0xadc01c80dd05aa 0xf741d18a69056a 0x17b4252824707b2)) (q (w 0x400a833c805b 0x1c742c08001003e 0x1c2200ac001003e 0xcc5c78713118e) (w 0xd6c10680010006 0x419e80150dfe 0x26a40b0883c8073 0x1c244638713149e)))) (q (q (q (w 0x1a143378609133e 0x30c39387ef0dca 0x1be4000800309e2 0x601c801506ba) (w 0x25f400ac10500dd 0x1c2201cc145074e 0x23e27c850b165e 0xe2049c5311671)) (q (w 0x1c242be80398ece 0x1a2436d87550e86 0x1c8c38c86ff0002 0x1f9a057c7250e26) (w 0x1bdc12684850efe 0x13e403780db050a 0x9f4236813f0292 0xbfc4a0829912a2))) (q (q (w 0x1c4c38e80030ece 0x7f41b387190bd2 0x1c9c00087530e12 0x15f437f8723015e) (w 0xe438440af8e4a 0x1a2436d87550e86 0x1bfc00082e90e4e 0x2bc2c087230e32)) (q (w 0x253a01cc71d0e26 0x209a057c00105ee 0x76444c40c38f32 0x3c4036897d02ee) (w 0x18243aa80c3062a 0x1c9c34486e50db6 0x11ac17b83350e46 0x44a384f90296))))) (q (q (q (q (w 0x1bfc12989fd06ce 0xe400080af0846 0x91401840398e32 0xc600087190072) (w 0xc1407b80ff0009 0x16f44ec8664800b 0x49c133867d01fe 0x1ca45ad87f9025a)) (q (w 0x1c241bf8a1b0c42 0xc01987270ea6 0x854182835b0002 0x1b601880398dfe) (w 0x19bc3048005149d 0x1f1c0fd86e504d2 0xd6c1c080330fde 0x179c25f4005860a))) (q (q (w 0xc25880050e4e 0x1c8c01886ff02be 0x16000872500da 0x1c243f0837511ad) (w 0x263c01886ff1696 0x44a7894709f2 0x2dfa036c0050e26 0x1a8c12582f50142)) (q (w 0x2be0a58337099e 0x15341af847b02fd 0x1aec33e8383035e 0x21343e98bdf0c0e) (w 0x200a061c21506b6 0x12741da85d90bb6 0x3c44a1824b0092 0x1c2421b80af0186)))) (q (q (q (w 0x1b43938753012a 0x131401d804509f2 0x1bfc001894f128e 0x52c01883bf0e3a) (w 0x1c8c00080050e26 0x1c245c787268077 0x52c00188c70f4e 0x145c37b82110002)) (q (w 0x1bfc018835b066e 0xec00287130296 0x97c2b840458002 0x43a987090c42) (w 0xcc393859506b6 0xc437f8723042a 0x108c38940498076 0x23a401d80010092))) (q (q (w 0x1e0c55f87088077 0x108c38980310dfe 0x1142e887270002 0x7ec5c740458076) (w 0x231c3d387090e4e 0xec37f835b0006 0x1c4c000814b0062 0x122002c0050093)) (q (w 0x1594018804508be 0x17443934031800a 0x1601d80050062 0x1bfc38983930fc1) (w 0x1c24393850b0063 0x40028087125a 0xee00080051126 0xacc14c88e304f9)))))) (q (q (q (q (w 0xbfc043828d0076 0x4002815f0f02 0xee391873f0e32 0x1c4c37f821501b1) (w 0x11639287270072 0x202424b89150019 0x21c29a878705f2 0x21dc05784348093)) (q (w 0x52c51180931742 0x21c02480390e26 0x1c940008005082a 0x1c8c01d8045077e) (w 0x13e41298a42808b 0xd6c0008003128e 0xe438986ff042a 0x1c8c392803b008a))) (q (q (w 0xee0a2871a8073 0x23c01d80310e11 0xe439184030e4e 0xe45938001000a) (w 0x100c53e8001000a 0x1400f80050072 0x291c0d3817a800b 0x400282370216)) (q (w 0x1c64000815f0f02 0xe63a980008063 0x68c000815f02b1 0xe43848209000a) (w 0x1262f4870e808b 0x1fc4036c2a70e11 0x51c389826502be 0x51c38983050e4a)))) (q (q (q (w 0xc438c80050002 0x52405188ee811f 0xb3c4a18095027e 0x1c9c35082370216) (w 0x140008719011e 0x57c5a6806c811f 0x1b639380050002 0x256c0064093811e)) (q (w 0x11404940958282 0x1c74392857f011e 0x42c00240458e46 0x1c4388408f8002) (w 0x1c240a28b8d011e 0x8dc39187270fe2 0x51c3898265060a 0x11401880050e32))) (w 0x1408887250002 0x71808a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1761432),(1,1761373),(2,1761436),(3,905303248822394920),(8,1261025489527685125),(9,11364455384790216130565),(10,84122639867944),(11,11843079928893306781701),(14,7674638256168252850309),(15,15101255881),(17,968384433085472925),(18,8117414157133615939717),(19,66497856797758229383905413),(22,8301904129064732852369),(24,14428930088),(25,571992890495205405),(26,6936836652629963069301345479131208),(28,17114521759),(29,1040449724912754841),(30,57430765657760713921446034),(31,549702807765541161659186462852),(32,62266801009150399167463567),(33,470467693448185180483509993616),(34,126458871341256),(36,9408708769087514419240),(38,65893984233300869537472652),(48,628941247735876874718665744534),(51,21762140573662811898560516),(53,86869942214721),(54,1144032516274659393),(55,84122438541352),(56,126458871341120),(57,905329640255578152),(59,79723788017704),(60,62871559003799854209179781),(61,84121834528808),(63,110510113595432),(64,84122371432488),(66,110510112833552),(67,110511187370024),(69,55616491349509745183883285),(74,455609995051316395033664569489),(83,544755883902032456780040347796),(84,66195809783272061550067844),(85,515044717463179285298995593348),(88,708140088780875086135868735505),(90,9961593115210722435078),(92,71938096854073946101915783),(95,42539981658873454058127188938500333725),(98,11363487116369298882566),(100,7121222422059109458053),(101,11806281034482084618249),(102,12618536826695666352150),(114,1365185175439756402694),(116,9445746397714998091933),(117,57429880105953286979477646),(121,3468379716619109343251),(124,1265564827779604512),(135,824246153520537749),(136,140202162593949),(141,222852783929003749528372977670),(154,21103462059576117614963155579089338392),(155,869295893689606294),(160,6789117975588439728263),(164,118207768879236),(168,7564065896259798638601),(170,56826261592484902999335447853843759108),(174,963870386419851397),(188,7932924198398383562792),(192,66497856833787026402869393),(193,38091390040870588505739891096916336363321663045648),(194,389329884951174371177438964367626783047694),(199,3320765255824190160942),(200,986374640124461203),(201,8080543201829485658269),(212,14020912674527840231453),(213,123708816695429),(214,15237582622516415488022),(218,1013416031312650280),(220,66498041238175718977986705),(223,940931151596853214102281232409),(224,66498041346262109699219496),(226,71636972226331059244212378),(238,5801001902343641559859117187842065),(239,28412966742131483441569812),(240,124830113842981351662739478),(241,62870636590030026458628232),(243,544751350430150354575589302420),(248,77077212143019243320066193),(255,10330361345906179227665),(256,86871619674145),(262,85772108046369),(287,1013428126611644569),(300,95118829854760),(301,11074043945),(305,17531453724441157293981700),(309,767611684168060962188527058950),(310,100617059360808),(311,1040432680737505320),(312,100616522227752),(313,127005875298344),(314,127004801294376),(315,1387168612640727060),(317,77380661330747888837787831),(319,105565532897321),(320,1950094376940527657),(321,11806208974137992675337),(322,6789194543930004275240),(323,828759099600830504),(324,792723703497818151),(326,828759099600601128),(327,828759099466383400),(329,38083487868852574695555102),(332,1148524020201021596),(340,208914457829405),(342,1067454278367510568),(353,225195925965029384),(354,1860056473280110639),(355,68010268698597895616839708),(356,4095636594410694066220),(358,345764107516461581816024105375965100703879),(360,55617339778105305832038423),(361,8191345248066774179987),(363,1153061707440529568),(375,42207532655818064186526380050776989832),(377,62870525909568882736169000),(378,11879686184),(383,12953460776),(384,11879456808),(388,1878068121400172563),(390,15975272216738207817766),(395,1013431975439237277),(398,1040455223679312073),(399,15237402456538739040278),(401,589329277375936477927898816520),(409,106115288719400),(411,101717107744808),(412,477891102111388306520408391710),(415,101717040627753),(416,105565532651561),(417,631411082262931280449613537425),(420,68009715021525870290542728),(424,122113313990048935858929693),(425,208914457567291),(432,549474891687338016),(433,572016530666422304),(436,106115557081245),(438,66498004403236016451911820),(439,12886450332),(441,3210012724991398977556),(444,1751935993403244575),(452,1396163717200535583),(454,1720444883153936415),(458,314463973687462302689687601183),(459,2341909112827688442519529655796866966980281113160536277017),(460,5192868853331018788955512349294725),(462,106115691282591),(463,140200686117036),(464,1040437629144195247),(467,7121271962204766388360),(468,15503581224),(470,510087820219872651512143593616),(471,1148544910854660136),(472,140200551743647),(476,1013429776416292997),(477,1884360),(478,1144019320927789214),(480,3210026233041032306717),(483,38386604799000266108305439),(484,4685896380920115945494),(488,1040437629479755933),(495,77379554359467530467352616),(497,1878043380710350865),(499,1013422629590343813),(502,990906826919846020),(510,63473212919793457863615164668113682463),(514,7933005275836059951144),(516,127008694264015),(517,118211392823431),(518,140203236532383),(519,69823362190001982730264615),(524,240188780588186987199350358025),(526,140203236507841),(529,1040449723704746024),(532,1513259508011958288),(533,1148544913472233631),(534,224306412503116),(536,114361021358189),(540,1585320401457225760),(541,14021110830164813267021),(543,77077323035185857372086429),(545,1396163717603188767),(547,65894131807252909323853960),(550,112713431982120),(552,1941645),(561,77380624414753289496174752),(562,328790262736429061),(563,8043685727084176801808),(564,869295344537632808),(567,126457260597391),(569,7637807818416556556438),(577,3579082723800595562513),(579,24483625863555102978187268),(580,16624574865259053319356424),(582,62569327638966539927036037),(586,1013431976714641568),(589,1148541615004688541),(603,1540298698364862486),(606,1148544911861538856),(614,2250750497514676436996),(616,995397782834741403),(627,8302025743295491317913),(628,1153045214564720793),(629,123709890871453),(633,4563997778070342786960828698599559),(635,67708000291632357177393288),(644,1148541613729366175),(647,1540281106178498585),(648,8302034753246813479057),(652,8302025743295357067329),(655,557140423225676246039258472488),(661,539789917722722224585249988648),(663,1153061707037786271),(667,77076658808251026444042385),(669,8265145769249180598430),(670,572010483352567839),(688,15435636777),(692,15237474527328594223126),(693,1022576859423557065249462099972),(698,127006882062376),(699,127007486189734),(700,1819489987813892140),(707,414366902866223136),(711,14093884496543895789647),(719,71335109796399012845584558),(735,12986944728737325260817),(740,114857398668308987412971580),(741,77380661308229890298028072),(743,115465919361883271307444302),(750,140202833854679),(753,1148544913673478303),(754,140203236507838),(760,160950341023760700858192592920),(761,67102393472023290916814995),(762,216055712751622),(763,218254266122244),(764,140753461706924),(766,222652312633348),(768,3514711),(769,229254348898324),(770,29319845718415974894657558),(771,3514653),(772,3547445),(774,31133160660864922755940356),(777,7637744768021773295756),(779,3481873),(780,3547409),(781,96718751479049957876768785),(782,3252501),(783,3350805),(785,4685909895569302077472),(790,3514649),(791,3547417),(792,130857387352104),(794,3318043),(795,2629917),(796,3320765255823988736044),(797,3547421),(800,3514655),(801,3547423),(802,3318049),(804,3252519),(805,2068961776641626276041733942853636),(806,140203236188200),(807,8301967182756440096913),(808,217707194990636),(810,222105241501740),(811,224854020571180),(815,194069976809492),(816,549498531858325529),(821,3137847),(823,3547447),(824,222657145061452),(825,19345137664825822487609374),(828,1040455222470844551),(834,3547457),(836,208915732897821),(838,3449161),(839,3481929),(840,93092269001467617394106388),(841,4095636601008770613294),(842,217709342736460),(843,100615582834820),(845,12483698833),(846,69824827285535),(849,1148519072331563158),(850,1013430875927879839),(852,819742004070047841),(854,28412966863738020437475350),(856,1783478785128718412),(857,119998505593084561550655492),(860,2892057),(861,3514721),(862,77380661164109754017226905),(865,3481959),(868,2398346973050896154656),(873,905332389907210280),(875,2398355982997856165910),(876,93702598165064096694992915),(878,292768064330842144),(879,12987079838376621506589),(883,4685909895567490138137),(884,1148524020536574109),(889,725163654659670032),(890,66497856775238581576958099),(894,10330320810210796642311),(896,63477573697281782968402262057034547272),(897,1711537191379157037),(898,106394844035934000012558368),(899,1261055726500159513),(901,711654512695975969),(902,4095636594410358423596),(906,27203708975713964821717033),(912,9445746397714998370461),(917,12618036868861838114889),(918,210015244501054),(920,1022576859608056048778349821956),(921,28412966809682178847457288),(922,3579060201952221798408),(923,12618009843414641926169),(925,3383639),(926,3383607),(927,1884201),(928,2287643980713353723924),(929,1720444883153903647),(930,3416445),(931,3984933619668022165536),(933,549492487162011680),(934,3468379716618840866835),(935,1540282755446104086),(936,1396163717401862175),(938,3383679),(939,4685887373720861245471),(940,169328146358297),(941,1387154319324979225),(942,77380661164109204261380241),(943,2892061),(944,88517129011230),(945,11843381705806361255968),(946,58337681405927364815429672),(947,101715093749800),(948,1148541614937571529),(949,77076142159802075190575246),(950,29319919527919614859722784),(951,3137889),(956,1148519072331456662),(957,2892097),(958,3578961111766444351517),(962,391848905400377373),(964,66800272769640569601327237),(965,4685864843626686963729),(966,57429843203460139597349006),(967,19647332235245232410853396),(968,123708817088660),(969,10330568530181138620424),(970,7674624745370176069774),(971,968384434159108228),(972,101167351906367),(973,9408708773486836048025),(974,112713432350856),(975,3416373),(981,1013396238090027144),(982,1013428126947205273),(983,1148541613997547673),(985,115465033918152339079282710),(986,85837312131222542831747084),(987,140753461706917),(988,4237620758468810131989566690131132451291078662),(989,3210026235790281138201),(990,549489736100904980),(991,208915397312557),(993,7416307274094698725521),(994,7416460413524660895889),(996,11437553318590417354790),(997,1148544913673625793),(998,4685887361626233339936),(999,7416419867934143488133),(1000,109960826658825),(1001,229254684188692),(1002,176479804293180),(1003,13758963848),(1004,549492484208885789),(1005,3137879),(1006,38387896201690914952200230),(1007,140203236507711),(1009,436900847009005628),(1010,4501442453731889610784),(1011,169328817659940),(1012,124830114095222515898785879),(1013,80274080735272),(1014,7674561691126296838279),(1015,208915732856892),(1017,9445602261634724921501),(1018,29319919527907518889558048),(1019,9445602257235134111805),(1020,549492485215731741),(1021,292768063995281440),(1022,2398355985747843219476),(1023,9445804942310728138925),(1024,4501442454832206544928),(1026,572004986129932319),(1027,4501491978483175751712),(1029,3468379737511575207961),(1030,8117414155484147056661),(1031,571992890495205398),(1033,1153027619828261021),(1034,77077212197062438848536726),(1035,10330613552982870114321),(1036,945824577910268267328631742508),(1037,130855843790957),(1038,572010485298495517),(1039,122060488827037),(1040,140202430685341),(1041,572017630178107414),(1044,1585320401456832537),(1045,20670013460),(1046,1148548761561579679),(1047,2629913),(1048,1844859072549541281800),(1049,1884233),(1050,1396172513025007638),(1051,82473305399323),(1052,19647258394216945212899336),(1053,10330505466592283009046),(1054,572007734573457440),(1055,1148548761762848927),(1056,1261025489527570437),(1057,572004985794191385),(1059,8117414157133750182035),(1061,229254348898345),(1062,235301662851092),(1064,29319919505397767626555414),(1065,84930433299070833855250452),(1066,1148541614736023735),(1067,716158662482231443),(1068,100615985537171),(1069,1148548761762881695),(1070,29319845655362830996938769),(1071,7674552683927042113669),(1072,8080520668986331078804),(1074,69825498177565),(1075,12986944728738600427593),(1076,824246153520398468),(1077,67101286662874168734933134),(1078,11806353092076122742801),(1079,6241689621),(1082,1720444882482896927),(1084,77380661164111953577377937),(1085,7674633752569565028488),(1087,871539107576350048805588402208),(1091,38387490413869084560539692),(1093,9445602263833815285919),(1094,169328482033705),(1095,1013416031312617512),(1096,25502122043),(1098,11437373169107428777991),(1101,7140200491430191820527461793603615),(1102,62871559003799304453374097),(1103,1148544911525994536),(1104,8117436684477735870612),(1105,15503270023),(1106,67102135271649454511538321),(1107,9408708775685859311775),(1108,4685887373721062572063),(1109,8301741978034516303912),(1111,53170945448830826788433921581571850272),(1113,3137817),(1114,314473645684251962642765398038),(1115,77682302390743850795761800),(1116,61963351929511994608197672),(1117,114362699423877),(1119,14094753694018206924847),(1120,77380661164111953040498845),(1121,3320778767723590647824),(1124,7708107958821392034380084798783520),(1125,1148544912532709552),(1126,140203236450505),(1127,124834577955048838641868832),(1128,1441221704109482016),(1129,7121271975399778410631),(1130,140203236311206),(1132,1148519070720770102),(1133,17114652838),(1135,38387896201692564689485856),(1138,4685864843627962040351),(1140,1638441),(1141,391848905400385567),(1142,968386083359547524),(1144,140203236270257),(1146,140203236368577),(1147,14631444681),(1148,572010482681241625),(1149,4685909894469454888992),(1151,140202833862860),(1153,29319919527907518755242016),(1155,1585320400316006417),(1156,1585320401457127453),(1157,12953534641),(1158,29319919473846178935898120),(1159,9445602263833815261329),(1161,540383354250165637419221810291125193637892),(1164,15090697708021584494617),(1165,38387896273767753061204000),(1166,210015244632158),(1167,17114603727),(1168,486442091438907409),(1169,53198639737299335484858408),(1170,11437445232199360462895),(1171,51509674140275880401838574466934915076),(1172,51509674068472335329081600336944316420),(1173,11806208974138261053457),(1175,9445602261083425579161),(1176,208915397443649),(1177,12986944728737324933137),(1178,106389051217826614702506001),(1179,828762947488784520),(1180,9445746389468392456351),(1181,828750302635278483),(1183,8154032885565214916639),(1186,29319919505386769893007382),(1188,38387490413872933992087596),(1189,7416419867934277705863),(1190,8523224525002375233576),(1194,828749752879423623),(1195,29319919527919613383016470),(1196,12986944724889504325663),(1198,67103020796429785594249361),(1199,1842020078028251140),(1200,6936816844380297953593328400515076),(1201,1153051262080065712),(1202,436899197472735254),(1203,1153045214564786336),(1205,1585320400517308441),(1207,3210062261837581459476),(1210,15503843529),(1211,68009715161149554038136982),(1212,140754603008222),(1213,716152614832693380),(1215,140201625657503),(1217,846835615479039308255109308441),(1218,549489735429890089),(1219,1396185707164459033),(1224,10330613570575056158737),(1226,169328817659924),(1227,114362968252614),(1228,58337607600936672474423449),(1230,9445746397715199426717),(1233,923344037020311688),(1235,11437553318590417354774),(1237,11437553330685716389913),(1238,1860038328989663302),(1240,1396198901773951026),(1242,7563957791726800871560),(1243,1153061706232570032),(1244,11806353092076257116189),(1245,7416460413525063573639),(1246,470473738372440167657258533008),(1247,905324690440110213),(1248,123708548612232),(1249,792724803009445925),(1251,1148518521434792086),(1252,175926223028256),(1253,15237433991081509568534),(1254,8818579612809165349060),(1255,1837528577726980174),(1256,38386715538020300621275180),(1257,15237433991081979469849),(1258,86321931657350),(1259,12986944728737324982289),(1260,229254348816429),(1261,549492487161913373),(1262,31133418915280303409061913),(1264,8301827550826086908040),(1265,10330613552982870097937),(1266,3579060206902842753046),(1267,8523265061247782141992),(1268,4685765761687045275668),(1269,77379554359468629978980392),(1270,1720444884026662999),(1271,1950088878576943126),(1272,12986944727637813633041),(1273,1148544911525937324),(1274,1261048029784514577),(1275,60755606805102523877343380),(1276,1040449724912705683),(1277,1153045214564393105),(1279,905303798645293096),(1280,9371657641754769235988),(1281,140203236532443),(1282,1540282755445891091),(1283,123708548587677),(1284,12618036865013211799574),(1285,8301904129062719357064),(1286,4685765761687045406742),(1287,123323420545420914286247968),(1288,1013431975439507609),(1289,122113313990051685577596960),(1292,8744747577974843482260),(1294,120959769190533),(1295,1396163717401862169),(1296,130857387212871),(1298,828750302635253896),(1299,8301904129062719234088),(1300,123709823656081),(1301,15237433991081509568537),(1302,9408708772937080242216),(1303,869295344135118995),(1304,1540282755446136851),(1306,1013431975908999325),(1308,247715023881969686),(1309,1387141673934725125),(1310,15975704617828107919385),(1311,1153061707440382111),(1312,15237474523479968129046),(1313,3579091739246187544608),(1314,12987079838376689066064),(1316,4685896380920317272089),(1317,169328817618985),(1318,9445602264933259804712),(1319,169329153204244),(1320,20670013476),(1321,631416521322206814367288270989),(1322,1441205211435089945),(1323,15385134030717192724506),(1324,30829748429675369062522886),(1325,1819524072808636460),(1326,1787976884513071108),(1327,208915397050413),(1328,1148524020133732502),(1329,1387144422109716500),(1330,169329153122324),(1331,208915397091373),(1332,106115691372716),(1333,869295895434592406),(1334,9445746396615218012313),(1335,7121267459154894831764),(1336,1783461190794838047),(1338,140754603008190),(1340,572010485298470929),(1341,824253300950163606),(1342,17114652870),(1343,60147527905544420282515464),(1344,229254348898340),(1345,105015642783903),(1346,140203236532446),(1347,112713432015001),(1350,549700692219197856098387468438),(1351,8301863596116719902868),(1352,100615985488004),(1353,87421443301508),(1354,9445881510652963987496),(1355,1950094375799488532),(1356,140202699489439),(1357,15237433991083321770006),(1358,8043496574799511093288),(1359,1724926490199908383),(1360,10330505474288394600455),(1361,1035945575529382021),(1362,122113314269277611589050385),(1363,79169199546393),(1364,436893148682518557),(1365,1261048029516054533),(1367,123709689569484),(1369,140752589529248),(1371,10331041420236640428052),(1372,8080394567646874599564),(1373,314470320990746151607964385324),(1374,3210003715041821663252),(1376,695749505787359428458263609364),(1377,110511187443849),(1378,2213771436025595461640),(1380,38386863053418398358962196),(1381,828762948294140054),(1383,10330568516987066195975),(1385,169328146489385),(1386,689131017068421252),(1387,6752224489640245207181),(1388,123710025072799),(1389,10330469431197724491796),(1390,9798975495),(1392,77379554481075717401731229),(1394,549700691665727974394192494632),(1396,7674624745369370665000),(1398,1540284404982276118),(1399,124830113842983000930181145),(1402,1540300897656692758),(1403,3468379739159299039239),(1404,119998505593084561550729220),(1405,1396185707164590121),(1407,169328817659945),(1408,169328146358277),(1409,124825391327875843876003871),(1411,2213834486420378664980),(1412,436896996301971481),(1413,28412966764646182573752340),(1414,13422616617),(1415,28412966764646182976430100),(1418,936859236566245521),(1420,9445746397716004708497),(1421,7563885725885284810792),(1422,1365185175439622160390),(1423,224851805773830),(1424,12618036868861837647879),(1425,1153061707239055532),(1427,1040449724912951449),(1428,140203236270263),(1429,14020966714974589665325),(1432,549492487161618457),(1434,238048294395945),(1437,12986944724889437282336),(1438,936859236700463144),(1439,14611532724818262999084),(1440,103371053684290898756886553),(1441,7416370328337436999816),(1442,3579060199205523152925),(1443,1013416031312650393),(1447,828762946817548328),(1448,11806208974137992618001),(1451,123708212748441),(1452,1153045214363123871),(1458,292768064330792982),(1459,58035154677005093749031057),(1461,139643815649311),(1463,28110846071286055890681885),(1464,1585320400316342304),(1465,62569032400989367489888392),(1467,26296350433624802558418952),(1469,14905261980171404451857),(1472,14832746653),(1474,169327206834201),(1476,3568500362472524113080327141714204949563457540),(1477,1873533182335492113),(1478,7416311779893550694533),(1482,4685909891718998056985),(1484,1787969185918369801),(1487,436900847008841760),(1490,7674714813513627435144),(1491,123708817023136),(1495,9445746397715199402129),(1496,1441187617638162449),(1497,10268876934),(1498,210015244501039),(1499,15101305038),(1500,4685864843627962032153),(1502,123708548292741),(1503,7563885732483294199948),(1504,10367642179909597126688),(1505,1148541613527785625),(1506,828750302903738504),(1507,1720444883154165807),(1508,4685909891719199383577),(1509,60147638608557099930869782),(1512,66496823753066854013362316),(1514,1148541613997547677),(1516,15906472125),(1517,1000275199001013014157976666134),(1518,12617996332615961337863),(1520,1153061707037728927),(1521,11807303351596491186201),(1523,436900846472011805)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2298062,get4 s2298062 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2298062 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x40c3cb879d11d9 0x8840a289f7171a 0x17da047c001000a 0x2cfa049c12d024e) (w 0x19f4049874513b2 0x27243fe801904ce 0xd743fd86dd16ca 0x23c384820906fe)) (q (w 0x21c2028713060a 0x1c8c00280010006 0x1f3c3cb408f877e 0x128c11a8a25084a) (w 0x19ec30d86f70106 0x99413f87c90e7a 0x40028319060a 0x8c0024093877e))) (q (q (w 0x23c39380930e26 0x1c94391804500e2 0x24c389814b00c2 0x439180050e4e) (w 0x1c43928045011e 0x8e00280450222 0x13ac0b9840b13a9 0x1411c84e7028a)) (q (w 0x21ac03740458002 0x148c3d6804508de 0x8c0028239028a 0x1eac00240458002) (w 0x20445581490002 0xc41e82050dee 0x8e401881790e26 0x1c9a001c0050002)))) (q (q (q (w 0x1c2428f80030bba 0x140118031008a 0x1c74392857f0002 0x1162b0871c8007) (w 0xe011801f0005 0x17c200fc06d0061 0xe4384835d0412 0x140d1815f003e)) (q (w 0x1c4c3918031060a 0x160400180010846 0x1024275401f8e3a 0x7c11f87190a32) (w 0x1600180050002 0x1bc433789b10989 0xc141c984030e86 0x1c243938b270e26))) (q (q (w 0x400280030076 0xee4006401f8e46 0x233400f831d0cf2 0xc00289f90806) (w 0x1b943f740018002 0xe1c0835d0502 0xc5a002c18b0535 0x14543918709044e)) (q (w 0x2b64288401f8a06 0x1cb45da86728047 0x143439d87550a1e 0x180400989608063) (w 0x19a4336879f0c5a 0xee1b38b0a8073 0x27942168b1f1615 0x127c5ea406195ee))))) (q (q (q (q (w 0x18942da8a4080db 0xd741df8ab7160e 0x1c6000871f023e 0x3423980b90009) (w 0x2f43ca801d1522 0x1fdc4ca40058926 0x189c312879f063e 0x123c570408f82d2)) (q (w 0x2b6458c4093885e 0x24ca051c7d102a2 0xe2057c9910d72 0x296419086ad094e) (w 0x1ad421d8aa10e06 0x78436d86250cba 0x16e4182856512de 0x2e541c583910a06))) (q (q (w 0x173c207891c8073 0xac1fa86ef1016 0x1acc2fb86cd0c02 0x197438186510cae) (w 0x3f407a87310db6 0x2e541c8838b0072 0xc142b285b90a06 0x23c437488c08073)) (q (w 0x1bfc01c87270bd2 0x1be438e87131612 0xe5a01cc0010e3e 0x20ac21d87b3178e) (w 0x1cec3aa81ad0d7e 0x1894317879f0e8a 0x15d403281690c4e 0x16e42b283ef07e2)))) (q (q (q (w 0xccc4a640b98a06 0x18bc0b4804f00ca 0xc0c05c84b90d5e 0x1c7438c80af0dee) (w 0x1c7c39385030df2 0x1dc00640b98002 0xccc139894d11a6 0x1f6c57a40778606)) (q (w 0x2c7c362842d0b9e 0x30e1f883f50bea 0x11ec3df88910e19 0x12bc1f0841b0a8a) (w 0x24742c680051702 0x12e430086ef178e 0x1dc032883b0186 0x189434586b50876))) (q (q (w 0x3f418187310db6 0x2bc05c86f701e2 0x2cc437f822510b2 0x72c39385b90a06) (w 0x1c7c2b286f90e3a 0xeec01c83a30002 0x1c6401c8b290e32 0x12942d740058776)) (q (w 0xb0c33087d10b06 0x296201cc6f9060a 0x1d14162882b0e06 0xfd431386250f3e) (w 0x28c047848902d2 0x1c7c01c86ff09e2 0xc1400085ed0e3a 0xbfc2dc86f90e26)))))) (q (q (q (q (q (w 0x204c37f40398aca 0x1c74032833f0586 0x1de37c8713060a 0x10d2047c2ff0731) (w 0x24c3908b190152 0x722051c5ed09e2 0x12641e885af08a2 0x13c404780a315b2)) (q (w 0x3c407d86ff1026 0x23e17f85ed0df2 0x23c54a80390e4d 0x2e1201cc5ed00ee) (w 0x1e7c37c807784a6 0x43c1d6408f8c4e 0xc0c48588a10126 0x17b400080bf09e2))) (q (q (w 0x3ec04781688127 0x293403280930dfe 0x1d842f680390746 0x1c641dd80050e46) (w 0x1637c871d0396 0xe6112836907a9 0x138c10788fb05a1 0x9b401c86ff06ce)) (q (w 0x44c17f83330652 0x1409287130746 0x438f87190df2 0x28e0c9829a811f) (w 0x1c74392857f011d 0x2a61298ac4811f 0x242c0c584730759 0x2be11283a30606)))) (q (q (q (w 0x1c74047858113cd 0x49438983a30226 0x438f86f9000a 0x214c4fa408f8e32) (w 0x1bdc0be84d70416 0x149c32784730ab2 0x2e637c80fb091e 0x3ec37b820b0151)) (q (w 0x2edc51483670df2 0x24c37f83670172 0x17b45268065008a 0x72c04787230ec2) (w 0x1c4c1d181130e3a 0x1c7c37c8005024a 0x1c4a002c7190002 0x116000871f1612))) (q (q (w 0xc2400987031251 0x1b6c312865d0cde 0x27b40d686f10dd6 0x16342dc8b950716) (w 0x1ba415e85f90e4e 0xc141ed836906d6 0x1c7c37c8713024a 0x63a047c55f0002)) (q (w 0x86455e89650e96 0x494219845308ce 0x438f86f90e26 0xd945e086388127) (w 0x2af40b389650e96 0xe4428185b9024a 0x2272054cb950716 0x86437b84a30372))))) (q (q (q (q (w 0xbfc0498b810152 0xe2c1c885030b72 0x1c7c2f48727172a 0x2e638986f90002) (w 0x17f433686011641 0x197438186551252 0x3f407a856b0db6 0xe4428185b9060a)) (q (w 0x167a05fcb950716 0x128c0f1887b08a2 0x2e410c86f7010a 0xe2c05f80930152) (w 0x16e45ca85030722 0x438f85e90e4e 0xbfc39286f90e26 0x2e5439340b9844a))) (q (q (w 0x2e404783750756 0x1c7c02286ff044a 0x1c9437c87130002 0x15f438c82ff000a) (w 0xb5c23140458e4a 0x4047c5ed093e 0x1c6402287230ec2 0x2e52022c0050396)) (q (w 0x229c1ed872706ea 0x2e6112881307a2 0x211c05fc4a31139 0xd3410c8b810dee) (w 0x1bfc4ca80a90126 0xe4428185b91612 0x438f8b950716 0x1bf2049c7130df2)))) (q (q (q (w 0x21ec1b440a98432 0x119c04284a310c2 0x3d42fe80a90dee 0x1c0c32a809301e2) (w 0x1b6c312865d0026 0x2e541c8838b15de 0x2e42f487270b72 0x894092830505fe)) (q (w 0x1be43898b090dfe 0xf52009c0010e3e 0x292c37b834d0606 0xdd4312865d102e) (w 0x17a43938b9515de 0x894009833f1026 0x4941828b090dfe 0x438f86f90e26))) (q (q (w 0x1c8c3b0808e8027 0x1c6400080450026 0x11a2009c0050396 0x10d2022c26d00fe) (w 0x14bc20988f7132e 0x138c47d872712fe 0x438f83d7069a 0x1cc19982ff0746)) (q (w 0x2072047c6ff0e32 0x23c2f487270a06 0x1438c86ff041e 0x438f86f90026) (w 0xe4022800c811f 0xbfc1d1808f10b2 0x1438c80730666 0x2fc37b40458026))))))) (q (q (q (q (q (q (w 0x11639f8044811f 0x279c4a6807f1521 0x24e1d182ff0666 0x2a444ba8b810049) (w 0xf6c48580af0316 0x8941d1881307a2 0x1d540188700804b 0xd541b285b50e76)) (q (w 0x278c56288310c4a 0x8643a5805f04a6 0xa6a018c5030b72 0x16a42cb8599014e) (w 0x72447b818b08a2 0xda205cc8610386 0xb2205fc3d30742 0x246c229835506ca))) (q (q (w 0x135c5c088fb0c46 0x86401880f10172 0x24c11285650632 0x2cc437f8025017e) (w 0x2ca439385b90a06 0x1054000871f0df2 0x1c640098045000a 0x2cc437f8859011e)) (q (w 0x2ca439385b90a06 0x11438c8013000a 0xc6000871f0df2 0x44c10c805f14fd) (w 0x168c05786f70ade 0x1bfc01280310606 0x1c9c2dc85031662 0x438f86f91652)))) (q (q (q (w 0x1400980450126 0x24e45db40138e32 0x1c8c3b085ed0d4a 0x1c640e580050026) (w 0x5941f98418800b 0x1be4101811f01f6 0x1c7c00287090a0a 0x270c3f340138002)) (q (w 0x13c07a892906ca 0x59c555825f04ce 0xc141c4880b0e6a 0x141437c8203023e) (w 0x1c7c1f980050e12 0x9638c82ff0002 0x5942a4886f0835 0x1c7437b87d1090a))) (q (q (w 0xd9440d85c48063 0xe342c6894908f2 0x1c1448e88510b72 0x1c4c11d8a2d0e4e) (w 0xbfc00986ff004a 0x1be4101811f0e32 0xfcc00287090a0a 0xc44ee80010e3e)) (q (w 0x1d1434786b50dde 0x1804337862f0c12 0x1abc35386ab0e76 0x47c39283f31682) (w 0x1c2428286f90406 0x438e871f000a 0x77c3a6864a8027 0x1414101811f0e82))))) (q (q (q (q (w 0xfc426f811a804b 0x1aec39b850f0a92 0x191c135866d0c02 0x11e423280250bea) (w 0x23e457b87271196 0x80c08f8713060a 0x1438485050df2 0x438f85650e3a)) (q (w 0x96009871905fe 0x1b2c35987db0b9d 0x594338869501fa 0x1b6c31286b50876) (w 0x16e43f489e512ca 0x227c4a68727009e 0xbfc012833304e6 0x1be4101811f0e32))) (q (q (w 0x1c7400287090a0a 0x438f80130aca 0x1892009c71d0b02 0x96282811f0ad2) (w 0xc608f85050ad1 0x2c8426f893500cd 0x440b585051306 0x1f9a022c203023e)) (q (w 0xe3c494836504aa 0x1abc3378389143e 0xc432e86b5008a 0x940b3801101ea) (w 0x1be4101811f060a 0x4c20a80050e12 0x46000871f0e4a 0xd341eb83a50e4d)))) (q (q (q (w 0x95c2c6831513da 0x10e423c860d0b5a 0x96000871f0a9e 0xc541c6836507f9) (w 0xfdc01285e90e4e 0x141421c860d04ae 0x183407e80010e3e 0x1d3c2878a050872)) (q (w 0x1cec3aa86bf0e6e 0x189c312862f0f3e 0x141437c8203023e 0x1c7c39282ff0e12) (w 0x4438987190666 0x1bfa012c001000a 0x1c2428286f91662 0xc600080050e3e))) (q (q (w 0x97411d82b11685 0x13c02b828f0dee 0x183400780fd02ca 0x12d42d880310e96) (w 0x47c39b850f140a 0x1c2428286f90406 0xccc38f872505fe 0x1400887130e32)) (q (w 0x9600980250002 0x141437c88290dfd 0x4002871f0e12 0x221c1b28a5e8063) (w 0x1162dc89ed071a 0x1c9c2f486e904f5 0xc44b28439008a 0x18043a286b50dde)))))) (q (q (q (q (q (w 0x47c01286a70e76 0x1c2428286f90406 0xccc38f872505fe 0x1400887130e32) (w 0x20343a040118002 0x29d420e837509a6 0x10d42d38b810572 0x16544db89f30dd2)) (q (w 0x1c9c37f85e911ea 0x47c38988f91612 0x1438486f90406 0x4438c82ff0026) (w 0x71a012c0010e3e 0xda453480ed0562 0xcac19781071702 0x27fc43286ff0742))) (q (q (w 0x15dc143872700fe 0xccc1398b29129a 0x1c6417f8011004a 0x4600980050e12) (w 0x17c19140258e7e 0x243c1eb86f706ea 0x17a447885950dd2 0x23e458487270dfe)) (q (w 0x80c38c8713067e 0x4400287090df2 0xc6000871f004a 0x1d540d68bc70d25) (w 0x28a022c6251782 0x27422885a90b32 0x268c22980e1086a 0x10b425183030476)))) (q (q (q (w 0x7fc48c804f0dee 0x1bfc3a5804502d6 0x1c9c2dc886512ca 0x942b280311652) (w 0x80c28280130022 0x14384811f0e32 0x4637c80010e3e 0x164c14882cb0309)) (q (w 0x175c57c86330d8e 0x1bc4555850f140a 0x19bc31286410c02 0x261c1f889d30cda) (w 0x47c4028a390726 0x222009c5150b72 0xb414380211146 0x1c4c1998273129a))) (q (q (w 0x159454a87270026 0x438f82ff0776 0x17b400287090df2 0x1c7438c80110e46) (w 0x1bfa009c71d0b02 0x47c51c8021940e 0x438f80050e12 0x1c6400887230df2)) (q (w 0x22cc2eb40258026 0xf5c027837502ca 0xf942c58bd9055a 0x47c2dc8515139a) (w 0x258c19980010e3e 0x4c24f85ad0b1a 0x7dc07d82ff0bda 0x9438981b50dfe))))) (q (q (q (q (w 0x1c2400887230e32 0x107a018c6f9000a 0x26dc20984350896 0x258c018872710aa) (w 0x17b400082ff00e6 0x1c8c009849f0e32 0x9601287130022 0x1c1c313879f00ed)) (q (w 0x1c2437c80010e3e 0x1c8c0108025000a 0x9600987190022 0x47c07d81f70075) (w 0x1c9c28a86f90063 0x1c7c00287090f96 0x1c8c00980250002 0x1c6401087190022))) (q (q (w 0x1600980110e46 0x460278a9d0fa1 0x2322009c7eb1539 0x25ac51e84fb0dca) (w 0x1adc13988291676 0x138c3e987130cfa 0x86c38e80fb1612 0x438f835d0df2)) (q (w 0xa7443f4021800a 0x1fa408986b514f6 0x2e7c26f827300c2 0x1b9c1c2837b0e26) (w 0x1c745e4850311f6 0x1c7c1ae86f90436 0x3e2012c0050002 0x15e40b5867109be)))) (q (q (q (w 0x1c7c389812516ca 0x1437c821b0002 0xa6c14e86310077 0x13ec28083a910b6) (w 0x1654000871f09f2 0x255c26f806080ef 0x1c7438f8713024a 0x141ae821b173e)) (q (w 0x18c403fc6f90002 0x1654410801100ee 0x1bfc37c80250e4e 0x2f2c46a40118042) (w 0x1c9c030827309be 0x14144728b9f00fe 0xd740088709023e 0x438e871f0776))) (q (q (w 0x1be400287230436 0x138c07c816c8023 0x20e2010c21b01f6 0x1c4c01d812505be) (w 0x141ae86f90436 0x438f850109f6 0x1c742c08010804b 0x1cec3ad84b28023)) (q (w 0x5b431386250f3e 0x1c7c37f820d01f6 0xee37c80050002 0x1fbc45f8be316dd) (w 0x1d141ae850d0a26 0x18b434186250eaa 0x189c3cf80fb1056 0x1c9c206883280c3)))))))) (q (q (q (q (q (q (q (w 0x1bfc008871d00c2 0x1437c80010e3e 0x213430381b280ff 0x1434289869509ca) (w 0x284284408986ba 0x1c9c2f38b23076e 0x2e64070808d0112 0x13c11884a50602)) (q (w 0x59c0b686f70232 0x4438e807f13ea 0x3ec55e871309f2 0x4106871f0dfe) (w 0x1fe002835d0df2 0x1c43938a850e49 0x3ec03f870911ca 0x1c7438f86ff041a))) (q (q (w 0xd7400886f90002 0x10fa038c4f9000a 0x203c39384f11042 0x438f8713024a) (w 0x1fe00280110df2 0xf2c4e782a30cad 0x24e1d98976811f 0x296c3e689cf100d)) (q (w 0x10d40498a8d053a 0x17f42168437103e 0x3d4089812312be 0x1be40b6816b1082) (w 0x1fc008822706ba 0x143400285b909f2 0x24e000871f0a26 0x171446888bf011d)))) (q (q (q (w 0x1d143aa86830fde 0x24c31386250c5a 0x438f85b90a26 0x1422047c00506ba) (w 0x24e2f383b701d2 0xbcc43d8a911519 0x13c3e888ab094a 0x1fc0498727011e)) (q (w 0x1c411384f90df2 0x1c0c0c1408f8022 0xb043cf874501ea 0x2834411866906e6) (w 0xc1409289ab0702 0x4a051c5b906ba 0x2b92009c859103e 0x1c4a057c8a515d2))) (q (q (w 0x1c7c28680a30026 0x72c0d184f90002 0x23c10b86f700e2 0x2672051c0050df2) (w 0x30e25282270bce 0x1bdc06180a30e4d 0x1437c808f042e 0x23e03884f90022)) (q (w 0x165450187ff11a9 0xbd42bd872504e6 0x1cf422187131646 0x179c38e87930c4a) (w 0xd7437c88e50e4e 0x44000871f000a 0x1f442528bae8147 0x239439385e70146))))) (q (q (q (q (w 0x1c404787090402 0x4437c80010e3e 0x1c627c800506ba 0x24c0618aa700fd) (w 0x1c742c0807080ff 0x1c9c14e881880e3 0x9cc2f183f114f6 0x1cac2d987250076)) (q (w 0x1cec3aa875b0eb2 0x44c31386250f3e 0x2c2c0b687090e26 0x83407d8031157a) (w 0x438e871f0dfe 0x141ae80110df2 0x1e7c062403b80e2 0x23e1ae816d0c4e))) (q (q (w 0x33c06a84590169 0x1a043aa8617123a 0x195455282e10cf6 0x16e446f837b070a) (w 0x4c45c8ad88127 0xdb404680930dee 0x18542788655053a 0x3f407a85f50bfa)) (q (w 0xe141bd808f01e2 0x1c741df8af711be 0xec11381cb06ba 0x292438985b90022) (w 0x1c7c00286f900e2 0x1fac45540138002 0x2ba049c14d1522 0x21643f540a3844e)))) (q (q (q (w 0x24c0518ad9136a 0x85c37b84a50602 0x1c7c52487130026 0x1c400286f90002) (w 0x4e008803b044e 0x4c393852900fd 0xec00880050df2 0x110c25e87128027)) (q (w 0xfbc1f9873d0e4a 0x1e4c39987270c4a 0x1c24100811f11ca 0x438e871f0026) (w 0x1c4002835d0df2 0x1c2451f87128027 0x83407d8031157a 0x1be4000871f0dfe))) (q (q (w 0x179c002807106ba 0x1604009403b8e4e 0x10c448e40138e3a 0x2a5c37286f10b8a) (w 0x3cc46f85fd14b6 0xd7437f820d01f6 0x129402d805500e2 0x1943e883010022)) (q (w 0x1c7c37c871d0026 0x15600285b90002 0x24c02dc51d1149 0x1c4c02a8a9d05e6) (w 0x1c7c5dc8a490e12 0x1c4002835d0002 0x129438e8065009e 0x4437c80130fa2)))))) (q (q (q (q (q (w 0xee008803b00ab 0x8f44da88ff1339 0x15439385e70076 0x1f4403284a50602) (w 0x1c740088013009e 0x24404440118df2 0x15c4af85f7085a 0x1840b685130a1a)) (q (w 0x4e08c812301f6 0x8c05580bd176d 0xfa400986f70462 0x1c2456d89c10fae) (w 0x5b4027849f0a2a 0x44281872300c2 0x1410686ff01f6 0x4e000871f0df2))) (q (q (w 0x25ac065843d1185 0x181c35d867d0f6a 0x138c010884d0c06 0x3ec1ad84fb0a02) (w 0x1da448f8bb68043 0x1c8c02ac0110077 0x83400987270042 0x14000871f0dfe)) (q (w 0x13e400884150df2 0x861ae8ac08027 0x4c27c801f0e3d 0x8200fc0010022) (w 0x241a010c0f909be 0x17dc35884df0cbe 0x205434d406180ae 0x18437b8223113a)))) (q (q (q (w 0x59c08981230232 0x1c4c42c802102da 0x86c1ae84f9157a 0x208447b850109f6) (w 0x7c39386f9000a 0x1c7c28287090026 0x2942030c0110002 0xa4c49880658ac6)) (q (w 0xb742bc895f096e 0x24ac338842d0c1a 0x1a0c26f8a550796 0x3e43cf87450e76) (w 0xd7431386250c5a 0x137c24140718436 0x5ac4af807f885a 0x119c03b872500e2))) (q (q (w 0x140427d821b06ba 0x1c2400f87271042 0x4c002871f0a0a 0x3d407e80110002) (w 0xf2a03bc6f900c2 0x1a0c26f8a510e2a 0x189c31680f90f3e 0x44c3bc408986ba)) (q (w 0x94c012808902d6 0x86c1df80770682 0x7c393850109f6 0x1438f85050e12) (w 0x1fa012c6f90002 0x2a02028c051163e 0xf2c216867d09be 0x14c12982d9163e))))) (q (q (q (q (w 0x14437b8467088e 0x23dc0308025009e 0x140428287091042 0x1be438f821b09f6) (w 0x4008801306ba 0x9600f8727000a 0x1c8c029c4f10ed1 0x4c00f8727004a)) (q (w 0x22ba009c01109f2 0x153c21c88cf0dbe 0x198c3cf86bb0cfa 0xe141bd80c50cba) (w 0x242200fc35b1592 0xd6c00984e30cbe 0x1be437f80fb000a 0x1b940df891c804b))) (q (q (w 0x1e7c30487550cfa 0x2b241c280c50cba 0x1c8c24f87270b72 0x2c2c0918011004a) (w 0xd6c009820d01f6 0x438f80050dfe 0x14a402a40618df2 0x1c7c018870900c2)) (q (w 0x1bfc00986f90002 0x2272012c0250e46 0x2aea018c4a30602 0x1b9448e88cf14ce) (w 0x198c30487550d76 0xdec3a580c50cba 0x1c9c37385b9070a 0x86c5858123173e)))) (q (q (q (w 0x438f835d0026 0x8202ac6f9000a 0x2e7c486816d08fa 0xf2a010c35d0436) (w 0x1a0c35f8a650f72 0x18b4317879f0e8a 0x18610d835d0c4e 0x1d2c33d860d1359)) (q (w 0x20ac2d985b51712 0x18408c8b9f0622 0xd7410d8b0b0246 0x19f4065854e80c3) (w 0x1de331879f0d76 0x299402b80610e49 0x2084233802100ee 0x2c2c08f870900aa))) (q (q (w 0x438f821b004a 0x4437c801306ba 0x9cc4e34021800a 0x44c55e87130042) (w 0x2c2c08f870900aa 0x141ae80130436 0x8637c80010e3e 0x15401083410ef1)) (q (w 0x1c4c089811f0e12 0x1c7c10d8abd1616 0x4c37c83bf0002 0x9da010c00506ba) (w 0xb8433e83630f3e 0x17dc2fe8651154a 0x16a02ac35d00ae 0x1bdc24f846705e6))))))) (q (q (q (q (q (q (w 0x194414e8aca80af 0x15c1a080590bee 0x48c047804f00aa 0xefc585874d0226) (w 0x2804000871f0022 0x1c4c0108723004a 0x2b241bd838513d2 0x14009835d0df2)) (q (w 0x24c02b40558e4e 0x21a202bc6f7010a 0x89c2798059977a 0x1c4c02b83410dee) (w 0x438f87271492 0x280437c8055042e 0x9401087230026 0x15600283bf0022))) (q (q (w 0x1c4c02a815300b1 0x8439180251492 0x2804000871f0022 0x1437c87270026) (w 0x1c241008b0e80ab 0x1be4000871f00da 0xd7401280130022 0x1540108723000a)) (q (w 0x2c7c5768a0e8043 0x2f041fc873b0d7e 0x5ac39986250c5e 0x17f433d8aa480ab) (w 0x11413980a90fd2 0x2f24389821b0e4a 0x214423e8050808b 0x114306805500af)))) (q (q (q (w 0xd745cf80f501fa 0x1c7c39385b90e96 0x4c002821b0002 0x2a92022c6f90042) (w 0x257c2fe842d0ec6 0xc437b80450246 0x1d2c5cf80f501fa 0x44009821b0b72)) (q (w 0xd745dc870910b2 0x1c9c5e48713004a 0x84000871f000a 0x2f0456740318df2) (w 0xd8452d86390bfa 0x1d2c1c2837b0062 0xd742dc86e7173e 0x3f400980050436))) (q (q (w 0x1c9c37c802101ea 0x28d2018c0010e3e 0x1c22022c22715b2 0x127c3c880451086) (w 0x1c7c39380310e46 0x9400880050002 0xc637c802101e2 0xfbc1fb8a7d0e49)) (q (w 0x1c4a022c47d10a2 0x1c9446a8a2b04e6 0x189403883ef006e 0x10b40b58733163e) (w 0x255c26f804500a2 0x2e7c2e680f501fa 0x438f821b0026 0x119c0e5800506ba))))) (q (q (q (q (w 0x1be401088210022 0x20fa01bc0250062 0x11654c84350b36 0xafc328806506a5) (w 0x1d1452a83cb1256 0x1afc35b86850c12 0x10dc216847d0a9e 0x257c38985f7008a)) (q (w 0x119c01b81250246 0x4c5cf80f501fa 0x44000871f0436 0x84410800506ba) (w 0xde01880250df2 0x1165a8882f102d 0x1b2402782d9088d 0xdb2027c30516ee))) (q (q (w 0x227417d8acb15ae 0x88c027871310b2 0x9441088f701e2 0x135c1df83410062) (w 0x8401b82531486 0x438f80130022 0x1be4002821b06ba 0x2ddc08988d8809f)) (q (w 0x13c37b805f008a 0xefc01b834104a6 0x438f835d0062 0xde00286f90436) (w 0x1165cf80570e65 0x1c9430684df12ad 0x13e5cf83ef097a 0x1934392855f0ad9)))) (q (q (q (w 0x230c22c802f0d86 0x11403386ab09be 0x1ccc25c860510a2 0x3d407e8415009e) (w 0x86c0098b9f0062 0x1c4c08f80110042 0x1be401b87090f76 0x438f800506ba)) (q (w 0x1cec3a78a4a805f 0x11631386250f3e 0x1afc027c6850505 0x13e02786ae80a3) (w 0x153c02784550e6d 0x1e4c48c842d00a2 0x94c52184df008a 0xdc384811f005e))) (q (q (w 0x438f821b173e 0x141ae86f90026 0x1e4447f8052800b 0x3c401880050e46) (w 0x1600880250042 0x2a4a008c69702e1 0x8ac1d3817b021a 0x8ac11b86a88027)) (q (w 0x117443386928043 0x33425c8af5176a 0x1cec3aa81ad0d76 0x138c34486db0dc6) (w 0x1c7c39385030e3a 0x159c18440258002 0xa9430f83150202 0x24742c789d1085a)))))) (q (q (q (q (q (w 0x1d1437785c50e5a 0x1abc35386010c12 0x140c002815f019a 0xc142dc80010e3e) (w 0xa3c1b48026805f 0x137c017872504de 0x3c39384d709b2 0x5c40a187131526)) (q (w 0x1e6c01286ff0216 0x9e002822b05fe 0x1b6c39d80cd0e61 0x2a4c00780270b8e) (w 0x140c115871d02e2 0x1c9c2dc80010e3e 0x1e6c01286ff0216 0x215a013c00505fe))) (q (q (w 0x42c013806f0276 0xbfc3cd80250dfe 0x1edc1474027800a 0xbe2f482ff0b2a) (w 0x2e941ee82b5073d 0x121437b824110f2 0x1cec35a854908f2 0xbfc0178725019a)) (q (w 0x1722018c5e90e3a 0x12d439285b10b2a 0x1ad43a2873b019a 0x1bdc24285490d6e) (w 0x942f480310102 0xbfc00284e303fa 0x9c38485050e3a 0x1a5a018c0010e3e)))) (q (q (q (w 0x1d0c37b87130382 0x180435a86ef13ae 0x1bd400640378e76 0xa340ae836904ea) (w 0x334392894d04de 0x141438e82ff006e 0x8dc08581710e12 0x6f45b940378e3e)) (q (w 0x81c1ba86f70eca 0x135c5c088fb0eae 0x1c2438f82ff006e 0x11617f8048806f) (w 0x1d540d68bb50d25 0x214435a84df07e6 0x275c3f187e513ca 0x16e42828485040e))) (q (q (w 0x1bdc04080368093 0x1bfc02287270092 0x1c7401387090062 0x9e00280010e3e) (w 0xc639388650dfd 0x1c2401882371789 0x1401380870026 0x1b4c25684d48063)) (q (w 0x11c025819b02ee 0xe942ed827d0016 0xab415785a707ae 0xbc551825d052e) (w 0xa34000844d086a 0xbfc4db8087051e 0x1402282990bd2 0x9c04380130062))))) (q (q (q (q (w 0x2e38c80050ece 0x1bfa013c3cd0301 0x140c53c802f826e 0x14000871f0e4e) (w 0x140c21587268063 0xeac2ef403789f2 0x292a023c5e90b2a 0x137c4c2404b8cba)) (q (w 0x12e422e86930e1a 0x12c39d81ad15da 0x16e41e483910716 0x11c393404b860a) (w 0x1c9401b804f8096 0x1419a87130afe 0x146000871f0e3a 0x272c25c825f1441))) (q (q (w 0x1654525865d0e76 0x1c7c182857f0e4a 0x2dac029c71d0002 0x1c4c02887090a0a) (w 0x438f8005066a 0x1c7c01b856080a3 0x15fc02540558002 0x5c40a187130097)) (q (w 0x1c9c01286ff0216 0x438f871d000a 0x138c109895680af 0x204c18186ff0dee) (w 0x15c02cc5e90f36 0x14402a80050456 0x15e38e80010e3e 0x1e240e480bf0ac1)))) (q (q (q (w 0xc0c0b88697012e 0x1bdc11b810b125e 0x1a7402486ff0e26 0x1c740028727004a) (w 0x1c7c02b870900a2 0xc0c3ae405b8002 0x1af44a286fe80bf 0x17a4586872511e2)) (q (w 0x1414028800500b6 0x438f80570e12 0xe413c856080af 0x10c0c5890b00b7) (w 0xe8c42c8329012a 0x42c02587130286 0x1439380250dfe 0x438f805100aa))) (q (q (w 0x23c439240438e3a 0x14021879b161a 0x24fc0e4404380a2 0xcb41b5809d06ea) (w 0x42c03a869714d6 0x1bfc38986f7046e 0x1c9c012869d0092 0x438f871d000a)) (q (w 0x1c945948712804b 0x14140128b0d00a6 0x438f80430e12 0x2bfa012c05700a2) (w 0x20d4021c6690f3e 0x1c9400283350e26 0x1c2401b873e8093 0xde000871f0a0a))))))))) (q (q (q (q (q (q (q (w 0x1243898565009d 0x14000871f066a 0x2a4c018404b806e 0x4c041807d0dee) (w 0x1c7c0258059000a 0xdc01280050002 0x134c0e286fe8063 0xe7c1e683cf0a76)) (q (w 0x1bdc53a89791242 0x10d423c84a30b06 0x23d446589b70b4e 0x1c9c2f4859511e2) (w 0xcd402487130d3a 0x150400280010e3e 0x1260188709004a 0x8dc3e78697026d))) (q (q (w 0x1a7443287130dfe 0x14000871f0e4e 0x2c0c32e8afe8097 0x1bda027c0010e3e) (w 0x128c2c186ff1242 0x232c2d386bd08f2 0x17a4002859511e2 0x1bfc11b87f280a3)) (q (w 0x1bdc103895709c6 0x1c94027871300be 0x12402585e900a2 0x438f80310e12) (w 0x9601b8025000a 0x1f4549893b0019 0xc611580131376 0x2e38c80250015)))) (q (q (q (w 0x5c2012cbb302e1 0x215c037403780de 0x1bfc08581710093 0x12e002822b09c6) (w 0x1214188808b0ded 0x1b8c30486bb0a8e 0x140c2dc85c70dca 0xc1417f879b0e4e)) (q (w 0x8ac000871f0e3a 0x44c00287670096 0x92027c7190016 0x140c53c86f70102) (w 0x1e6c01c87270dfe 0xca4138826d05fe 0x8ac02787130746 0x1d9c00581130e32))) (q (q (w 0x96000871f000a 0x1c4c4198273065d 0x1c7401287090262 0x2c08980010e3e) (w 0x1c4a012c0050ece 0x414098800d00e6 0x4c4df81770e12 0x21c08980010e3e)) (q (w 0x143b38025000a 0xe72009c00b0e32 0x23a40094025804e 0x1c941e880b8804f) (w 0x1bfc08588a10afa 0x1411584d709c6 0x171c59a86e48073 0xcd438985b90072))))) (q (q (q (q (w 0x11c39f4039800a 0x4c438480390e4e 0x438f83350e26 0x2c38c8027000a) (w 0x16c19440138026 0xe608583a31142 0x23ea017c4e3005d 0x1f1409b80310e16)) (q (w 0x1c9c0028113005e 0x2c38c80010e3e 0x31a017c0270026 0xbb41a3876b1296) (w 0x25fc44583031216 0xc62f4822b0f36 0x1c240988a610e25 0x4c013802f0062))) (q (q (w 0x438f800b0226 0xfa005c719000a 0x10d405280139526 0x27442298539014e) (w 0x9e0e4872706ea 0xfc423d801b0835 0x18e402e82510626 0x98426686090d1a)) (q (w 0x1f7409586f10dda 0x137c01383c90e5a 0xc1428184d709b2 0x21841b283550b72) (w 0x141b386ff0216 0x1a74384871d069a 0x438f87270a82 0x29140f086b48037)))) (q (q (q (w 0x246a013c503090a 0x9c10f89e50e1a 0x1c941c886550c8a 0x140c38e857f0792) (w 0x173a013c7270b72 0x12142bf8a450ede 0xb3414d402f8a06 0x1bdc012809d00d2)) (q (w 0x17f4007800d005e 0x150432b86550d9a 0x1c7c38e810b0456 0x19ac57d40258e4e) (w 0xe7401f4031978e 0x942298539014e 0x211c0e481c30316 0x8ac08588610a82))) (q (q (w 0x3e32a85fd001e 0x2f40dd839d03d5 0x1bdc1818613013a 0x3c5c08453005e) (w 0x4cc01886570d9a 0x6c01381130256 0xd9c1aa83650dfe 0x1a74384822b0b72)) (q (w 0x57c3b383350e26 0x2c1a68719000a 0x438f87270e3a 0x135c0f3804a801f) (w 0x42c430852b148a 0x1bbc35d83670dfe 0x841ea83750e5a 0x1c6417f80050632)))))) (q (q (q (q (q (w 0x140c007800b069a 0x438f87270e3a 0x97c040828c804b 0x4c44eb83250dee) (w 0x19bc35d80250e12 0xdd439686f10dde 0xc1417f802107aa 0xd3438c80050632)) (q (w 0x1c9c281871d0016 0x8600780010e3e 0x1bdc04080c90021 0x1bbc35d89d70216) (w 0xe8c534872d0e12 0x1bfc11b876506ea 0x8438982ff06ce 0x2c1a68719000a))) (q (q (w 0x1c7c39385030e3a 0xba008c00f0002 0x266437b80a708a6 0x16e442388a1012a) (w 0x8638e810b0456 0xc0c309809d1331 0x2e04229802f0dee 0x195c08986cd0042)) (q (w 0x6c01886ff004e 0x16e41b3835506ca 0x57c34e87090456 0x2c1a68719000a) (w 0x438f87270e3a 0xe200dc011001e 0xf52010c71d0286 0x96181809d14d2)))) (q (q (q (w 0x140c4f283951169 0x3440e8872c804f 0x1ad401386190eaa 0x121410389d70d7e) (w 0x1c2401286f700c6 0x7240be808d0042 0x136426f810b0386 0x16e4281871d09ae)) (q (w 0xb2445a4027846e 0x342017c50313ca 0xbc311861903a2 0x275c2bf891b0d7e) (w 0x1bdc0318485040e 0x7240be808d004a 0x84384810b0386 0x8dc2dc85030e3a))) (q (q (w 0xd941b386ff004e 0x4400d871306aa 0x2c1a68727001e 0x438f80050e32) (w 0xc0c4de890a8043 0xe8c0a1832907aa 0xb24311402f846e 0x140c103857f1236)) (q (w 0x206c2e140398b72 0x11d439686eb0e8a 0x124c1ea80dd06ea 0xe437b8303004a) (w 0xbc3848b8108a6 0x1bfc11b80270042 0x16e41b3835506ca 0x3c008801b0e26))))) (q (q (q (q (w 0x1c6400287270a06 0x1c7c38e800b069a 0x1604022400f8002 0x1c7400783670dfe) (w 0x3e0058719000a 0x46082810d12f5 0x2f1200dc7c303e6 0x8dc0078767010e)) (q (w 0x1c6400583670dfe 0x97c4f74021800a 0x1c942e785770de2 0x9622983050afa) (w 0x44c0b988571585 0x2a1c4308435004a 0x1c9c00282370216 0x1bfc007834d0e32))) (q (q (w 0x1b342dc850306ce 0x1c9c01080310cae 0xd541b280010e3e 0x2a7c3a140218016) (w 0x1c7c01087090726 0x24da010c7270002 0x9619a8a2f1586 0x8dc00780210e26)) (q (w 0x1c6400583670dfe 0x2e0450c4021800a 0x23c44f985a7136e 0x42c2be87250b2a) (w 0x1411b85e9008a 0x3c1b386ff0042 0x4d2005c7190016 0x57c182838106ba)))) (q (q (q (w 0x1c9c281800b000a 0x2072007c0010e3e 0x1c9c281800b042a 0xda010c0010e3e) (w 0xcdc0a1822110b2 0x1c9c005806b0216 0x1bfc002800f0e26 0x1dec43640278042)) (q (w 0x1d456a402f8b7e 0xde27b8b808063 0xdb417d89b50099 0xe6002810b1572) (w 0xe201fc3b305dd 0x2c1df8541006e 0x2dc0c5878c806f 0x2740068a830536))) (q (q (w 0xc401f8037012e 0x1bdc379814310b2 0x1429e802f0e12 0x3c38987270a06) (w 0x1504000871f0e3a 0x8437f800b004e 0xd2010c00b06ba 0x138426d873b0afa)) (q (w 0x240c33d87630b6a 0x140c171886d0efa 0x7a01ac35b042a 0x3c4082810d15ba) (w 0x85401a86f70f86 0x438f87270a06 0x2c0138021082a 0x3c38980050286))))))) (q (q (q (q (q (q (w 0x42c5618172803f 0x9e110814310b2 0x1c4c002801f0dfe 0x2c0358021001e) (w 0xf8c31c400f8e4e 0xb8416e86b70b7a 0x138c55489f10fca 0x13ec005835b042a)) (q (w 0x1214000871f0a02 0x26c58d401f8e3a 0xaec2c187468043 0x2ba404c825908f2) (w 0x2ec0cc829a806b 0x25740f981ef086a 0x1d7c0d840398452 0x35c23c808d0aa2))) (q (q (w 0x760be81e5003a 0x740f8834b0535 0x8401a83b10072 0xc0427180810452) (w 0x6c431b83c4803b 0x7b4046837502fa 0x8605b892303e6 0xa6c21a80a11635)) (q (w 0x7bc05d8195032e 0x204114895d03e6 0x1b741268288806b 0x3401a83750ff6) (w 0xc0400e8a930042 0x8a4040836f09c6 0x1427c801f0dee 0x8540d1800f077e)))) (q (q (q (w 0x2c389830506b6 0x1afc18d830c803f 0x138c48489570fea 0x1c4c1ad8215003e) (w 0x7e000871f0016 0x15fc36b87df0e49 0x2c10a871d001e 0x297400b83508043)) (q (w 0x10d421b86b10ce2 0x2ecc0b88031032e 0x7cc0f780b702fa 0x2c1ad821512ba) (w 0x1c7c28084fb09f2 0x44c00282290002 0x16f41288262802f 0x1fe43fd86dd053a))) (q (q (w 0x4ac00b83750762 0x138c42e86f70042 0xd6c10a800f09f2 0x1c7c38e8713060a) (w 0xefc00f827f0002 0x2cd435f40178016 0x1c4c00f80171212 0x1de200bc00b06b6)) (q (w 0x20fa00fc143066e 0xe404d849d116e 0xedc0a182291646 0x1684416402180ea) (w 0x2640cf80e117c2 0x1d4010829705f6 0x50c11481ef0012 0x96c15d4009876e))))) (q (q (q (q (w 0x1a6c21a80a10b12 0x340ca81970536 0x7bc05d80b70012 0x1bdc114853703e6) (w 0xefc1b784e310ba 0x7c0a183b70346 0x14007835b002e 0xa4a004c71d0016)) (q (w 0x240c2de82bf05be 0x13e427189db0fea 0x5c18c801f0012 0x3c2e680050396) (w 0x26005835b042a 0x8542718be70ed9 0x141d7872507e6 0x1c4c282871d001e))) (q (q (w 0x2c00487090f0a 0x55200bc0010e3e 0x4a416f82510e76 0x255c4818a430d6a) (w 0x138c5f38909168a 0x5c282835b042a 0x1c7400580090e12 0xf2a004c0010e3e)) (q (w 0x5e1ae89c916f6 0x4042548a090db1 0x293c3f3801914ba 0x19f439e873b0f3e) (w 0x187432480170cf6 0x13ec1ae86b10ce2 0x16143a340198a02 0x2a7200fc35d09be)))) (q (q (q (w 0x2f7458e40218102 0x1cec52787e71462 0x153c35f86b50c12 0x7c01086f70032) (w 0x140af88210a56 0x2437f871d001e 0x1c7c475870906ba 0x1ac200cc00b0002)) (q (w 0x137c12782511226 0xc14171885d0d92 0x7e28084fb06ba 0x293c3f380e517b5) (w 0x1cf43cf8895111a 0xc14509867b0cfa 0xdd4009403586ba 0x2f4140885f0f2a))) (q (q (w 0x2dc421a86bf0926 0x7c37b8671086e 0x1c7427c84fb0a02 0x23ac38488210442) (w 0x3c37f8019006a 0x57c00580090e26 0x4e000871f000a 0x44c04f8bd10129)) (q (w 0x114c4f284351702 0x180a00fc10b0442 0x290c35b813301ca 0x19c426f8b7112ae) (w 0xbc5cf86f7003e 0x57c41080350026 0x1c241ae871d000a 0x1bfc00c827f11d6)))))) (q (q (q (q (q (w 0x4007871f0012 0x4e00583bf0e26 0x3c00288210041 0x87437b80090dfe) (w 0x2c00982090e12 0x1a6c3098b808033 0x294c04a881505a6 0x25c01b401f8216)) (q (w 0x1bdc0fa800500ea 0x2c1048709043a 0x2efa010c0090dfe 0x7c0c48a99013e) (w 0x5040108a93001a 0x1bfc00780050216 0x87437b81f50012 0x9fc00982090e12))) (q (q (w 0x4e00583bf0032 0x1c7400783af1065 0x34a00cc0050026 0x1a040f98617015a) (w 0xb8c017886d09f2 0xda00fc063090a 0x1bdc1a18031013e 0xedc0a18859003e)) (q (w 0xd7438e80050442 0x3c00486ff0026 0x2be200fc00b0032 0xc3c5698a7104a2) (w 0x1a14304873b078a 0xbe1ae86bf0d6a 0x1cec3cf8a3b15f1 0x2cec33d867d0d2a)))) (q (q (q (w 0x2e7c017889b16e2 0x12ca017c35d0a0a 0x256433d873b082e 0xc61ae85051136) (w 0xb6c16f83f10c71 0x1a1439d83cb0966 0x137c01886bf0d6a 0x16cc2da83071002)) (q (w 0x1c242828b9f005e 0x2c1ae8019003e 0x66000871f0e3a 0x27c3f6802110d1) (w 0x3c1db8343093a 0x1bfc00982090e12 0x6410e86f70012 0x1fe2004c0050016))) (q (q (w 0x19c431c85790b7a 0x15e452e86d68027 0x19f43cf89d91602 0x120c3588671002e) (w 0x13ec271835b060a 0x2ecc5b340178a02 0x7411480071526 0x1c7c1df80170dee)) (q (w 0x2c1ad80010e26 0x142268a99010e 0x61a003c00f0012 0x18ec18881b101ee) (w 0x18d415486e50c12 0x4c2bc85850122 0xdf4271835b060a 0x27641708b8a8027))))) (w 0x138c1828013002f 0x27 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,215),(1,572007734573457449),(2,152),(3,465520466762596965822499127325),(4,1638497),(5,794688),(7,2080865),(8,716156463391842447),(9,132044513762465604460018636975110220914705),(10,84122639867944),(11,3394493671029147410449),(13,549706132975627888542692327569),(17,8302025739450220535953),(18,905329640255783065),(19,905324141087006873),(22,8301904129064732852369),(25,571992890495205405),(29,140202833854665),(30,57430765657760713921446034),(32,62266801009150399167463567),(33,170978085101609),(36,48060594296453870786781224),(55,84122438541352),(60,62871559003799854209179781),(61,84121834528808),(64,84122371432488),(67,110511187370024),(88,708140088780875086135868735505),(117,57429880105953286979477646),(200,986374640124461203),(212,14020912674527840231453),(213,123708816695429),(238,5801001902343641559859117187842065),(241,62870636590030026458628232),(300,95118829854760),(319,105565532897321),(322,6789194543930004275240),(355,68010268698597895616839708),(363,1153061707440529568),(378,11879686184),(383,12953460776),(384,11879456808),(411,101717107744808),(412,477891102111388306520408391710),(420,68009715021525870290542728),(439,12886450332),(444,1751935993403244575),(471,1148544910854660136),(478,1144019320927789214),(480,3210026233041032306717),(483,38386604799000266108305439),(495,77379554359467530467352616),(499,1013422629590343813),(502,990906826919846020),(532,1513259508011958288),(545,1396163717603188767),(550,112713431982120),(579,24483625863555102978187268),(582,62569327638966539927036037),(586,1013431976714641568),(589,1148541615004688541),(616,995397782834741403),(628,1153045214564720793),(629,123709890871453),(707,414366902866223136),(741,77380661308229890298028072),(754,140203236507838),(761,67102393472023290916814995),(763,218254266122244),(766,222652312633348),(769,229254348898324),(771,3514653),(772,3547445),(796,3320765255823988736044),(797,3547421),(801,3547423),(808,217707194990636),(810,222105241501740),(823,3547447),(834,3547457),(840,93092269001467617394106388),(843,100615582834820),(846,69824827285535),(849,1148519072331563158),(875,2398355982997856165910),(878,292768064330842144),(926,3383607),(930,3416445),(936,1396163717401862175),(947,101715093749800),(958,3578961111766444351517),(962,391848905400377373),(965,4685864843626686963729),(967,19647332235245232410853396),(968,123708817088660),(972,101167351906367),(975,3416373),(981,1013396238090027144),(983,1148541613997547673),(990,549489736100904980),(1002,176479804293180),(1003,13758963848),(1004,549492484208885789),(1015,208915732856892),(1020,549492485215731741),(1021,292768063995281440),(1040,140202430685341),(1051,82473305399323),(1061,229254348898345),(1062,235301662851092),(1078,11806353092076122742801),(1082,1720444882482896927),(1095,1013416031312617512),(1108,4685887373721062572063),(1117,114362699423877),(1124,7708107958821392034380084798783520),(1133,17114652838),(1138,4685864843627962040351),(1141,391848905400385567),(1147,14631444681),(1151,140202833862860),(1170,11437445232199360462895),(1171,51509674140275880401838574466934915076),(1179,828762947488784520),(1194,828749752879423623),(1203,1153045214564786336),(1235,11437553318590417354774),(1244,11806353092076257116189),(1258,86321931657350),(1264,8301827550826086908040),(1269,77379554359468629978980392),(1275,60755606805102523877343380),(1277,1153045214564393105),(1283,123708548587677),(1285,8301904129062719357064),(1288,1013431975439507609),(1294,120959769190533),(1299,8301904129062719234088),(1300,123709823656081),(1323,15385134030717192724506),(1326,1787976884513071108),(1329,1387144422109716500),(1334,9445746396615218012313),(1335,7121267459154894831764),(1336,1783461190794838047),(1342,17114652870),(1344,229254348898340),(1347,112713432015001),(1351,8301863596116719902868),(1353,87421443301508),(1356,140202699489439),(1357,15237433991083321770006),(1361,1035945575529382021),(1367,123709689569484),(1369,140752589529248),(1372,8080394567646874599564),(1377,110511187443849),(1388,123710025072799),(1408,169328146358277),(1418,936859236566245521),(1425,1153061707239055532),(1429,14020966714974589665325),(1438,936859236700463144),(1443,1013416031312650393),(1447,828762946817548328),(1451,123708212748441),(1452,1153045214363123871),(1459,58035154677005093749031057),(1490,7674714813513627435144),(1491,123708817023136),(1496,1441187617638162449),(1497,10268876934),(1499,15101305038),(1505,1148541613527785625)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2298062 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x78c58a80291525 0x8a418084a30036 0x249439240198dee 0x17f439e88db0caa) (w 0x97c12a82570b7a 0x1fe409581330cf6 0x1b5c4dc86dd0ff6 0x1c4c18280010e3e)) (q (w 0x3c00586ff06b6 0xfbc52e8a9a8037 0x171c59e82570db6 0x16ec25388f70fb2) (w 0xc14000871f0996 0xd6c00480050e26 0x249a00ec4e30016 0x180c3928b0101ee))) (q (q (w 0x1adc2f2866f0c12 0x4c23e854d0d7e 0x1c7c0078651003a 0x138c1ad83050002) (w 0x1c4c1bb837d06ea 0x1c4c18280170016 0xdd400c84e30016 0x2a641b780070036)) (q (w 0x2c1df8087089a 0x72c0028009001e 0x2ecc0bd40078dfe 0x20c114801392aa) (w 0x9fc3be82e30dee 0x2c1df86ff000e 0x240028713060a 0x23dc45d8a92800f)))) (q (q (q (w 0x42c110882113ee 0x3c00583bf000e 0x1c22003c0050012 0x438f800711d6) (w 0x1232003c00b0e26 0x27dc21a8a9307d2 0x1c240858a871042 0x85410486f70dfe)) (q (w 0x1400381f5043a 0x24007800b077e 0x5dc5a78bb2800f 0xcdc5518697002f) (w 0x1c0008087075e 0x660028009001e 0x8a40b9801101bd 0x115425d401b8286))) (q (q (w 0x1b940d788c9039a 0x1ef430486070b62 0x1a9c33e8a63109a 0x761ad82531502) (w 0x7e25183e91629 0x121c372863b0361 0x860eb80b31192 0x340108697106d)) (q (w 0x17dc015812f003e 0x7407880f701fe 0xde42a6869f0852 0x6c384850514e2) (w 0x1bdc16c80830946 0x1adc5d889b90796 0x161c540867d0c7e 0x1bfc10a835b09c6))))) (q (q (q (q (w 0x1420a80010e3e 0x2400c82530016 0x644006401b800e 0x29f42008407086a) (w 0x15f450e87250d2e 0xd7400c884b09ae 0x42c005800f000e 0x24002801b150e)) (q (w 0x1e434b8172801b 0xb6411a80830946 0x19f443683cb0dee 0x9c3848209001a) (w 0x6400d835d0216 0x1c004800b000a 0xce45d98174800f 0x289c12281cb1526))) (q (q (w 0x2638c87670e46 0x1572005c5eb05ad 0x42c50583ed0bda 0x9143b384f1144e) (w 0xef2006c7230e32 0x27ac1a283710012 0x142f682ff07be 0x172c38c80070e46)) (q (w 0x1c39180050bda 0x1c002800d0e32 0x157422288fe8013 0x445b3400d8aae) (w 0x8b4180808113c2 0x2acc5ac8aae801f 0x4611685e70f5e 0x7a405e8bb70aa9)))) (q (q (q (w 0xc0404089e1001e 0xcc10886f7094a 0x1c4c11680110e4e 0x1c3918009077e) (w 0x1e14384400f800a 0x24000871f001e 0x2abc2aa400f8e26 0x6ac0148ad91572)) (q (w 0x42c5ab84f10472 0x2a4c02487aa8023 0x42c00387230022 0x179c0064011800a) (w 0x19bc37888750e4e 0x2d5c00887090886 0x3c37f823909e2 0x1c8c00280010e3e))) (q (q (w 0x260048713000e 0x8b45478015126d 0x223c002400d866e 0x3e00480070e46) (w 0x140048337002d 0xb8432181dc8023 0x22a41e386f109ca 0x561c388750a2a)) (q (w 0x96414283270bc1 0x179c47f8b2305ea 0x1a5c0d580150e4e 0x1bfc1ad80110226) (w 0x7d412182390dee 0xcdc000871f126e 0x34384800f0e32 0x1400387230012)))))) (q (q (q (q (q (w 0x2c452b86388023 0x139416e82e10c86 0xf1c37886eb09ba 0xe1c43a88a90b72) (w 0x154a00ac35d040a 0x674268851b07da 0x1c9c2f386a3052e 0x5f411c86ff002a)) (q (w 0x4f437b80ef02ea 0x1bc03d8081020a 0x1c7c00687090022 0xcdc00387230002) (w 0x3c38c80050012 0x6dc06081ec8013 0xe4c0218750801b 0x13a41b38ad90e12))) (q (q (w 0x1c7c12285ed174e 0x1c39180090002 0x6a2007c6ff000a 0x269c334879f0e8a) (w 0xc1437f800f0e32 0x1c742c080088023 0x3600689d4802b 0x5e19a83030059)) (q (w 0x27ea00cc1fb11c9 0x90c2f38ab311fe 0x3ac01e401b8dee 0xcd41d18a6f0082) (w 0x3c4531401d8286 0x8611c8494803f 0x360848a930019 0x1c8c00a84f10041)))) (q (q (q (w 0x52010c005000e 0x8456c8005150e 0x1c9c389869d0e12 0x1c39180010e3e) (w 0xa610880328043 0x1bdc014800f0e31 0x2ec2014c7270dfe 0x155438c84d70faa)) (q (w 0x1e42015c49f1422 0xf2c33e879f003e 0x7438c82e30422 0x1c4c0158ad90a4e) (w 0x8b41b385b90052 0x1c8c00280150012 0x1bfc37b8727000e 0x940078712803b))) (q (q (w 0x1c243c58719048a 0x1400a8009003a 0x1c7c39380070e46 0x17ca007c6f70002) (w 0x5cc1e18ac306ea 0x1c4c37281430d0a 0xd7400187ef001a 0x1c6426b84eb05c6)) (q (w 0x127c0048a11058e 0x1c39182390346 0xe0e58005002a 0x1c9c0018a8715b1) (w 0x1c391800f0dee 0x1c62001c005002a 0xc384878b140e 0x1c8c00486f7001e))))) (q (q (q (q (w 0x1c7c3938015000e 0x9c01040038002 0x2b62006c005002a 0x28445148ba5089e) (w 0x4a007c0830942 0x20c004800f04fe 0x1c8c0018243002a 0x42007c005000e)) (q (w 0x1c4c00787090262 0x3e000871f0e4e 0x1c240a18349176d 0xd9c00b87190032) (w 0x438f86ff0e4e 0xc00a8083001e 0x4600280070e46 0x1c2400887d70045))) (q (q (w 0x3c00b87190032 0x128438f86ff06ce 0x1c8c00180150106 0x1c9c0008005000e) (w 0x1c22006c00d001f 0x1c7c393800d0d3a 0x1a444ea40118002 0x1e434b817301e2)) (q (w 0xf0c59582d905b6 0x1bac34286090e8a 0xd7443a83870de2 0x443898b470e32) (w 0x16e4007800d0e12 0xc25080830486 0x24000871f0e4e 0x1c3918005002a)))) (q (q (q (w 0x1c64122800a8007 0x438f87130782 0x540038723000a 0xec00140018006) (w 0x2e0038723002a 0x3c40b787990f1d 0xd6c0fc82530f22 0x2c47f83e70d2e)) (q (w 0x91438c82e30002 0xc5e187090012 0x1bfc0038723002a 0xc2f382d7000a) (w 0x6c0038723002a 0x1c3918003000a 0x29b424d89668003 0xc2f380010472))) (w 0x140038723002a 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h44 h52 h58 h59 h60 h64 h106 h108 h120 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4011 u60 60) u124 124)
  have u81 := (R (R Z4012 u60 60) u124 124)
  have u26 := (R (R (R Z4047 u60 60) u90 90) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u50 := (R (R (R Z4145 u60 60) u114 114) u124 124)
  have u53 := (R (R Z4156 u60 60) u124 124)
  have u117 := (R (R Z4157 u60 60) u124 124)
  have u62 := (R (R (R Z4165 u60 60) u124 124) u126 126)
  have good : Claims4 f s2298062 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z783,Z1797,Z3328⟩,⟨Z184,Z990,Z2024,Z3617⟩,⟨(R Z481 u42 42),(R u120 Z1227 120),Z2387,Z3965⟩,⟨Z622,Z1560,(R u52 (R u50 Z2663 50) 52),Z622⟩⟩,⟨⟨(R u65 Z64 65),Z804,(R Z1866 u108 108),Z3424⟩,⟨Z289,(R u21 Z1078 21),Z2055,Z3696⟩,⟨Z520,(R (R Z1365 u28 28) u59 59),Z2414,Z4132⟩,⟨(R Z670 u69 69),Z1584,(R u120 Z2893 120),(R Z670 u69 69)⟩⟩,⟨⟨(R u65 Z125 65),Z820,(R u37 Z1915 37),Z3465⟩,⟨Z344,(R u21 Z1133 21),(R (R Z2218 u105 105) u108 108),Z3787⟩,⟨Z543,(R (R Z1446 u90 90) u124 124),Z2435,Z543⟩,⟨Z719,(R Z1627 u28 28),(R u57 Z3118 57),Z719⟩⟩,⟨⟨Z159,Z941,(R u37 Z1974 37),Z3566⟩,⟨Z405,Z1196,Z2344,Z3876⟩,⟨Z566,(R u62 Z1515 62),(R u52 (R u50 Z2553 50) 52),Z566⟩,⟨Z751,Z1712,(R (R Z3260 u123 123) u125 125),Z751⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z787,Z1808,Z3339⟩,⟨Z189,(R Z1038 u116 116),Z2042,Z3645⟩,⟨Z496,(R u57 (R u26 Z1245 26) 57),Z2391,(R (R Z3978 u60 60) u124 124)⟩,⟨Z645,Z1565,(R u120 Z2795 120),Z645⟩⟩,⟨⟨(R u65 Z68 65),Z808,(R u37 Z1875 37),Z3434⟩,⟨(R Z296 u69 69),(R u21 Z1086 21),(R u57 Z2080 57),Z3719⟩,⟨Z525,(R Z1388 u89 89),Z2418,Z525⟩,⟨Z684,Z1588,(R u120 (R Z2908 u116 116) 120),Z684⟩⟩,⟨⟨(R u65 Z129 65),Z825,(R u101 Z1934 101),Z3501⟩,⟨(R Z352 u69 69),(R u21 Z1144 21),(R (R Z2222 u105 105) u123 123),Z3823⟩,⟨Z547,(R u85 Z1487 85),(R Z2457 u44 44),Z547⟩,⟨Z723,(R (R Z1631 u28 28) u64 64),(R u62 (R Z3183 u58 58) 62),Z723⟩⟩,⟨⟨Z172,Z956,(R u101 Z1988 101),Z3574⟩,⟨(R u65 Z434 65),(R u120 Z1215 120),(R u106 Z2356 106),Z3881⟩,⟨(R (R Z589 u28 28) u44 44),Z1529,(R u52 Z2604 52),(R (R Z589 u28 28) u44 44)⟩,⟨Z768,(R u106 Z1753 106),(R u120 Z3299 120),Z768⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z791,(R Z1814 u97 97),Z3378⟩,⟨Z262,(R u21 Z1050 21),Z2046,Z3661⟩,⟨(R Z506 u90 90),(R (R (R u26 Z1311 26) u28 28) u58 58),Z2398,Z4050⟩,⟨Z651,Z1571,Z2824,Z651⟩⟩,⟨⟨(R u1 Z99 1),Z812,(R u101 Z1891 101),Z3443⟩,⟨Z309,(R u85 Z1108 85),Z2170,Z3742⟩,⟨Z531,(R (R Z1393 u89 89) u123 123),Z2425,Z531⟩,⟨Z695,Z1595,(R u57 Z2924 57),Z695⟩⟩,⟨⟨Z146,(R u26 Z897 26),(R u101 Z1941 101),Z3521⟩,⟨Z375,(R u85 Z1167 85),(R u101 Z2311 101),Z3835⟩,⟨Z554,Z1503,(R (R Z2461 u44 44) u64 64),Z554⟩,⟨Z741,Z1643,(R (R Z3233 u59 59) u64 64),Z741⟩⟩,⟨⟨Z176,Z970,(R u101 Z1998 101),Z3591⟩,⟨Z459,Z1219,(R u106 Z2368 106),Z3886⟩,⟨Z612,(R (R Z1551 u90 90) u126 126),(R (R (R Z2642 u113 113) u116 116) u123 123),Z612⟩,⟨Z774,Z1770,Z3317,Z774⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z795,(R u52 Z1837 52),Z3399⟩,⟨Z285,(R u85 Z1066 85),(R u120 Z2051 120),Z3668⟩,⟨Z516,Z1341,Z2409,(R (R Z4076 u60 60) u124 124)⟩,⟨Z660,Z1579,(R u120 Z2839 120),Z660⟩⟩,⟨⟨(R u65 Z115 65),Z816,(R u37 Z1907 37),Z3456⟩,⟨Z332,(R u85 Z1112 85),(R (R Z2195 u44 44) u59 59),Z3760⟩,⟨Z538,Z1437,Z2429,Z538⟩,⟨Z705,Z1599,(R u62 (R u57 Z3106 57) 62),Z705⟩⟩,⟨⟨Z155,Z921,(R u37 Z1961 37),Z3545⟩,⟨Z401,Z1182,(R u62 Z2332 62),Z3868⟩,⟨Z558,(R u26 Z1511 26),Z2485,Z558⟩,⟨Z747,Z1655,Z3247,Z747⟩⟩,⟨⟨Z180,Z980,Z2011,Z3613⟩,⟨Z470,(R u120 Z1223 120),Z2382,(R (R Z3937 u60 60) u124 124)⟩,⟨(R Z616 u108 108),Z1556,(R (R Z2646 u113 113) u123 123),(R Z616 u108 108)⟩,⟨Z779,Z1785,Z3322,Z779⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z784,Z1799,Z3331⟩,⟨Z185,(R u52 Z1008 52),Z2026,Z3618⟩,⟨Z486,(R u120 Z1228 120),Z2388,Z3966⟩,⟨(R Z640 u5 5),Z1561,Z2753,(R Z640 u5 5)⟩⟩,⟨⟨(R u65 Z65 65),Z805,(R (R Z1868 u108 108) u116 116),Z3427⟩,⟨Z290,(R u21 Z1080 21),(R u120 Z2056 120),Z3703⟩,⟨Z521,(R (R Z1366 u28 28) u59 59),Z2415,(R (R Z4138 u60 60) u124 124)⟩,⟨Z671,Z1585,(R u120 Z2894 120),Z671⟩⟩,⟨⟨(R u65 Z126 65),Z821,Z1931,Z3467⟩,⟨Z346,(R u21 Z1140 21),(R (R (R Z2219 u105 105) u108 108) u123 123),Z3789⟩,⟨Z544,Z1470,Z2439,Z544⟩,⟨Z720,(R (R Z1628 u28 28) u64 64),(R (R u62 (R Z3179 u58 58) 62) u64 64),Z720⟩⟩,⟨⟨Z160,Z944,(R u101 Z1985 101),Z3569⟩,⟨Z406,Z1199,(R u62 Z2345 62),Z3878⟩,⟨(R Z586 u28 28),(R u62 Z1516 62),(R u52 (R u50 Z2554 50) 52),(R Z586 u28 28)⟩,⟨Z755,(R u50 Z1724 50),(R Z3261 u125 125),Z755⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z788,Z1809,Z3341⟩,⟨Z190,(R Z1039 u116 116),(R u120 Z2043 120),Z3652⟩,⟨(R u106 Z498 106),(R u57 Z1248 57),Z2392,Z3980⟩,⟨Z647,Z1566,(R (R (R Z2804 u114 114) u117 117) u126 126),Z647⟩⟩,⟨⟨Z88,Z809,(R u37 Z1879 37),Z3436⟩,⟨(R Z298 u69 69),(R u85 Z1105 85),(R (R Z2086 u33 33) u42 42),Z3721⟩,⟨Z528,(R (R Z1389 u89 89) u123 123),Z2420,Z528⟩,⟨Z688,Z1589,(R u120 Z2909 120),Z688⟩⟩,⟨⟨(R u65 Z130 65),Z827,(R u101 Z1937 101),Z3505⟩,⟨Z371,(R u21 Z1145 21),Z2276,Z3824⟩,⟨Z548,(R (R Z1496 u89 89) u125 125),(R (R Z2458 u44 44) u64 64),Z548⟩,⟨Z724,(R (R Z1632 u28 28) u64 64),(R (R u62 (R Z3184 u58 58) 62) u64 64),Z724⟩⟩,⟨⟨Z173,(R Z959 u17 17),(R u101 Z1995 101),Z3575⟩,⟨(R u65 Z437 65),Z1216,Z2359,Z3882⟩,⟨(R (R Z590 u28 28) u44 44),Z1540,Z2613,(R (R Z590 u28 28) u44 44)⟩,⟨Z771,(R u106 Z1756 106),Z3300,Z771⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z792,(R Z1817 u97 97),Z3380⟩,⟨(R Z270 u5 5),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u120 Z2047 120),Z3663⟩,⟨Z512,(R (R (R u26 Z1312 26) u28 28) u58 58),Z2399,(R (R Z4062 u60 60) u124 124)⟩,⟨Z654,Z1572,(R (R Z2829 u53 53) u56 56),Z654⟩⟩,⟨⟨(R u1 Z102 1),Z813,(R u101 Z1895 101),Z3445⟩,⟨Z318,(R u85 Z1109 85),(R (R Z2191 u44 44) u59 59),Z3756⟩,⟨Z532,Z1425,Z2426,Z532⟩,⟨Z697,Z1596,(R u57 Z2925 57),Z697⟩⟩,⟨⟨Z149,(R u50 (R u26 Z898 26) 50),Z1958,Z3522⟩,⟨Z378,(R u85 Z1169 85),(R u101 Z2317 101),Z3854⟩,⟨Z555,(R u62 Z1504 62),(R Z2482 u108 108),Z555⟩,⟨Z743,Z1645,(R (R Z3234 u59 59) u64 64),Z743⟩⟩,⟨⟨Z177,Z971,(R u101 Z1999 101),Z3608⟩,⟨Z460,Z1220,Z2370,Z3896⟩,⟨(R Z613 u108 108),(R (R Z1552 u90 90) u126 126),(R (R Z2643 u113 113) u116 116),(R Z613 u108 108)⟩,⟨Z775,Z1773,Z3318,Z775⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z796,(R Z1840 u44 44),Z3412⟩,⟨Z286,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2052,Z3670⟩,⟨Z517,Z1358,Z2411,Z4078⟩,⟨(R Z665 u69 69),Z1580,(R u120 Z2840 120),(R Z665 u69 69)⟩⟩,⟨⟨(R u65 Z116 65),Z817,(R u37 Z1908 37),Z3458⟩,⟨Z334,Z1128,(R Z2196 u59 59),Z3762⟩,⟨Z539,(R (R Z1442 u90 90) u124 124),Z2430,Z539⟩,⟨Z706,Z1600,(R u62 (R u57 Z3111 57) 62),Z706⟩⟩,⟨⟨Z156,(R (R (R Z933 u81 81) u90 90) u114 114),(R u37 Z1962 37),Z3546⟩,⟨Z402,Z1187,Z2333,Z3873⟩,⟨Z559,(R u26 Z1512 26),(R Z2486 u108 108),Z559⟩,⟨Z748,Z1656,Z3257,Z748⟩⟩,⟨⟨Z181,(R Z985 u81 81),Z2016,Z3614⟩,⟨(R u26 Z471 26),(R u120 Z1224 120),Z2383,Z3940⟩,⟨(R Z617 u108 108),Z1557,(R u52 (R u50 Z2650 50) 52),(R Z617 u108 108)⟩,⟨Z780,(R Z1787 u33 33),Z3323,Z780⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z785,Z1800,Z3333⟩,⟨Z186,Z1036,Z2029,Z3619⟩,⟨(R u106 Z489 106),(R u57 (R u26 Z1239 26) 57),Z2389,Z3971⟩,⟨(R Z643 u5 5),Z1562,(R u62 (R u50 Z2770 50) 62),(R Z643 u5 5)⟩⟩,⟨⟨(R u65 Z66 65),Z806,(R (R Z1869 u108 108) u116 116),Z3432⟩,⟨Z291,(R u21 Z1083 21),(R u120 Z2057 120),Z3716⟩,⟨Z522,(R Z1367 u59 59),Z2416,(R (R Z4151 u60 60) u124 124)⟩,⟨Z678,Z1586,(R u120 (R Z2906 u116 116) 120),Z678⟩⟩,⟨⟨(R u65 Z127 65),Z822,(R u101 Z1932 101),Z3473⟩,⟨(R Z348 u69 69),(R u21 Z1142 21),(R (R (R Z2220 u105 105) u108 108) u123 123),Z3820⟩,⟨Z545,(R u85 Z1475 85),Z2450,Z545⟩,⟨Z721,(R (R Z1629 u28 28) u64 64),(R (R u62 (R Z3180 u58 58) 62) u64 64),Z721⟩⟩,⟨⟨Z161,Z945,(R u101 Z1986 101),Z3570⟩,⟨(R u1 Z408 1),(R Z1204 u56 56),(R u62 Z2349 62),Z3879⟩,⟨(R Z587 u44 44),(R u62 (R u26 Z1518 26) 62),Z2594,(R Z587 u44 44)⟩,⟨Z761,(R u106 Z1749 106),(R (R Z3263 u123 123) u125 125),Z761⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z789,Z1811,Z3351⟩,⟨Z247,(R Z1040 u116 116),Z2044,Z3654⟩,⟨(R u106 Z500 106),(R u57 Z1251 57),Z2394,Z4025⟩,⟨Z648,Z1569,Z2806,Z648⟩⟩,⟨⟨(R u1 Z90 1),Z810,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3437⟩,⟨Z300,(R u85 Z1106 85),(R u106 Z2161 106),Z3722⟩,⟨Z529,(R (R Z1390 u89 89) u123 123),Z2421,Z529⟩,⟨Z692,Z1591,(R u120 (R Z2910 u116 116) 120),Z692⟩⟩,⟨⟨Z139,Z883,(R u101 Z1938 101),Z3517⟩,⟨Z372,(R u85 Z1156 85),(R u37 Z2278 37),Z3825⟩,⟨Z550,Z1500,(R Z2459 u64 64),Z550⟩,⟨Z736,Z1633,Z3211,Z736⟩⟩,⟨⟨Z174,Z967,(R u101 Z1996 101),Z3578⟩,⟨(R u65 Z443 65),(R u120 Z1217 120),(R u106 Z2362 106),Z3883⟩,⟨(R (R Z591 u28 28) u44 44),(R (R Z1548 u90 90) u126 126),(R Z2620 u59 59),(R (R Z591 u28 28) u44 44)⟩,⟨Z772,(R (R Z1761 u97 97) u114 114),(R u120 Z3310 120),Z772⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z793,Z1818,Z3384⟩,⟨(R Z272 u5 5),(R u85 Z1060 85),Z2048,Z3665⟩,⟨Z513,(R (R u26 Z1313 26) u58 58),Z2401,Z4064⟩,⟨Z656,Z1573,(R u120 Z2837 120),Z656⟩⟩,⟨⟨(R u1 Z103 1),Z814,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3447⟩,⟨(R Z326 u5 5),(R u85 Z1110 85),(R (R Z2193 u44 44) u59 59),Z3758⟩,⟨Z533,Z1426,Z2427,Z533⟩,⟨Z700,Z1597,(R u57 Z2928 57),Z700⟩⟩,⟨⟨Z150,(R u50 (R u26 Z901 26) 50),(R u37 Z1959 37),Z3524⟩,⟨Z379,(R u85 Z1171 85),(R (R Z2325 u105 105) u125 125),Z3861⟩,⟨Z556,(R u62 (R u26 Z1507 26) 62),(R Z2483 u108 108),Z556⟩,⟨Z744,Z1653,(R (R Z3236 u59 59) u64 64),Z744⟩⟩,⟨⟨Z178,Z972,(R u101 Z2000 101),Z3610⟩,⟨(R u26 Z462 26),(R u120 Z1221 120),(R u106 Z2373 106),Z3897⟩,⟨(R Z614 u108 108),Z1553,(R (R (R Z2644 u113 113) u116 116) u123 123),(R Z614 u108 108)⟩,⟨Z777,Z1774,Z3319,Z777⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z797,Z1857,Z3415⟩,⟨Z287,Z1076,(R u120 Z2053 120),Z3672⟩,⟨Z518,(R (R Z1363 u28 28) u59 59),Z2412,(R (R Z4111 u60 60) u124 124)⟩,⟨(R Z668 u69 69),Z1582,(R u120 Z2841 120),(R Z668 u69 69)⟩⟩,⟨⟨(R u65 Z117 65),Z818,(R u37 Z1909 37),Z3460⟩,⟨Z335,Z1129,Z2214,Z3763⟩,⟨Z541,(R (R Z1443 u90 90) u124 124),Z2432,Z541⟩,⟨Z717,Z1605,(R u62 (R u57 Z3112 57) 62),Z717⟩⟩,⟨⟨Z157,(R (R (R Z934 u81 81) u90 90) u114 114),(R u37 Z1970 37),Z3563⟩,⟨Z403,Z1190,(R u62 Z2339 62),Z3874⟩,⟨Z564,(R u62 (R u26 Z1513 26) 62),(R Z2487 u108 108),Z564⟩,⟨Z749,Z1657,(R (R Z3258 u123 123) u125 125),Z749⟩⟩,⟨⟨Z182,(R Z988 u81 81),Z2020,Z3615⟩,⟨(R u26 Z473 26),Z1225,Z2385,Z3952⟩,⟨Z618,Z1558,(R u52 (R u50 Z2651 50) 52),Z618⟩,⟨Z781,(R Z1788 u33 33),Z3325,Z781⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z786,Z1801,Z3337⟩,⟨Z187,(R Z1037 u116 116),(R Z2034 u56 56),Z3620⟩,⟨(R u106 Z492 106),(R u57 (R u26 Z1242 26) 57),Z2390,Z3972⟩,⟨(R Z644 u5 5),Z1563,(R u62 (R u50 Z2771 50) 62),(R Z644 u5 5)⟩⟩,⟨⟨(R u65 Z67 65),Z807,(R (R Z1870 u108 108) u116 116),Z3433⟩,⟨Z293,(R u21 Z1085 21),(R u57 Z2076 57),Z3718⟩,⟨Z524,Z1384,Z2417,(R (R Z4166 u60 60) u124 124)⟩,⟨Z681,Z1587,(R u120 (R Z2907 u116 116) 120),Z681⟩⟩,⟨⟨(R u65 Z128 65),Z823,(R u101 Z1933 101),Z3500⟩,⟨(R Z349 u69 69),(R u21 Z1143 21),(R (R Z2221 u108 108) u123 123),Z3821⟩,⟨Z546,(R u85 Z1481 85),(R (R Z2456 u44 44) u64 64),Z546⟩,⟨Z722,(R Z1630 u64 64),(R (R u62 (R Z3181 u58 58) 62) u64 64),Z722⟩⟩,⟨⟨Z164,Z954,(R u101 Z1987 101),Z3572⟩,⟨(R u1 Z417 1),(R Z1205 u56 56),(R Z2351 u42 42),Z3880⟩,⟨(R (R Z588 u28 28) u44 44),(R u62 (R u26 Z1519 26) 62),(R u52 Z2595 52),(R (R Z588 u28 28) u44 44)⟩,⟨Z762,Z1751,(R u120 Z3298 120),Z762⟩⟩⟩,⟨⟨⟨Z35,Z790,(R Z1813 u97 97),Z3375⟩,⟨Z258,(R Z1041 u116 116),(R u120 Z2045 120),Z3656⟩,⟨(R u106 Z503 106),(R (R (R u26 Z1310 26) u28 28) u58 58),Z2395,(R (R Z4031 u60 60) u124 124)⟩,⟨Z650,Z1570,Z2823,Z650⟩⟩,⟨⟨(R u1 Z91 1),Z811,(R u101 Z1889 101),Z3439⟩,⟨Z308,(R u85 Z1107 85),(R (R u106 (R Z2165 u105 105) 106) u108 108),Z3724⟩,⟨Z530,(R (R Z1391 u89 89) u123 123),Z2424,Z530⟩,⟨Z694,Z1592,(R u120 (R Z2911 u116 116) 120),Z694⟩⟩,⟨⟨Z141,(R u26 Z894 26),(R u101 Z1940 101),Z3519⟩,⟨Z374,(R u85 Z1157 85),(R u101 Z2304 101),Z3830⟩,⟨Z551,(R u26 Z1501 26),(R (R Z2460 u44 44) u64 64),Z551⟩,⟨Z737,Z1638,(R (R Z3232 u59 59) u64 64),Z737⟩⟩,⟨⟨Z175,Z969,(R u101 Z1997 101),Z3579⟩,⟨(R (R Z455 u89 89) u105 105),(R u120 Z1218 120),(R u106 Z2366 106),Z3885⟩,⟨Z603,(R (R Z1549 u90 90) u126 126),(R (R (R Z2641 u113 113) u116 116) u123 123),Z603⟩,⟨Z773,Z1765,(R (R Z3313 u124 124) u126 126),Z773⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z794,(R u52 Z1824 52),Z3395⟩,⟨Z284,(R u85 Z1062 85),(R u120 Z2049 120),Z3666⟩,⟨Z515,(R (R (R u26 Z1314 26) u28 28) u58 58),Z2402,Z4070⟩,⟨Z657,Z1574,(R u120 Z2838 120),Z657⟩⟩,⟨⟨(R u1 Z104 1),Z815,Z1905,Z3452⟩,⟨Z331,(R u85 Z1111 85),(R (R Z2194 u44 44) u59 59),Z3759⟩,⟨Z534,Z1428,Z2428,Z534⟩,⟨Z704,Z1598,(R (R (R u57 Z2929 57) u58 58) u59 59),Z704⟩⟩,⟨⟨Z152,(R u50 (R u26 Z903 26) 50),(R u37 Z1960 37),Z3525⟩,⟨Z400,Z1180,Z2329,Z3866⟩,⟨Z557,(R u62 Z1510 62),(R Z2484 u108 108),Z557⟩,⟨Z746,Z1654,(R Z3237 u59 59),Z746⟩⟩,⟨⟨Z179,Z979,Z2009,Z3612⟩,⟨(R u26 Z465 26),Z1222,(R Z2379 u126 126),(R (R Z3915 u60 60) u124 124)⟩,⟨(R Z615 u108 108),Z1554,(R (R Z2645 u116 116) u123 123),(R Z615 u108 108)⟩,⟨Z778,Z1782,Z3321,Z778⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z798,(R (R Z1865 u108 108) u116 116),Z3420⟩,⟨Z288,(R u21 Z1077 21),(R u120 Z2054 120),Z3689⟩,⟨Z519,(R (R Z1364 u28 28) u59 59),Z2413,(R (R Z4130 u60 60) u124 124)⟩,⟨(R Z669 u69 69),Z1583,(R Z2858 u117 117),(R Z669 u69 69)⟩⟩,⟨⟨(R u65 Z118 65),Z819,(R u37 Z1913 37),Z3462⟩,⟨Z343,(R u21 Z1131 21),(R (R (R Z2217 u105 105) u108 108) u123 123),Z3764⟩,⟨Z542,(R (R Z1444 u90 90) u124 124),Z2434,Z542⟩,⟨Z718,Z1606,(R u57 Z3117 57),Z718⟩⟩,⟨⟨Z158,Z936,(R u37 Z1972 37),Z3564⟩,⟨Z404,Z1193,(R u62 Z2343 62),Z3875⟩,⟨Z565,Z1514,(R u57 (R u50 Z2490 50) 57),Z565⟩,⟨Z750,Z1658,(R (R Z3259 u123 123) u125 125),Z750⟩⟩,⟨⟨Z183,Z989,Z2022,Z3616⟩,⟨(R u26 Z476 26),(R u120 Z1226 120),Z2386,(R (R Z3958 u60 60) u124 124)⟩,⟨Z621,Z1559,(R u52 Z2657 52),Z621⟩,⟨Z782,Z1796,Z3327,Z782⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)

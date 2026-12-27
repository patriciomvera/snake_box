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
private def s2518463 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 92369580261406) (lf 57349) (lf 57349)) (lf 1318945) (lf 106115691405471) (lf 53332622934096)) (node (node (lf 79791760605864921497911300) (lf 14362001460) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1368103) (lf 7896134315035445444742) (lf 140203773255855)) (node (node (lf 84672462880915) (lf 15033204832) (lf 84672462880915) (lf 84672462880915)) (lf 4228259887) (lf 16040730831) (lf 3277079)) (node (lf 88520954929301) (lf 101167352037526) (lf 1810525) (lf 3244399))) (node (node (node (lf 1597587) (lf 11275624488) (lf 1597587) (lf 1597587)) (lf 35736342700049) (lf 1581121) (lf 7315693605)) (node (node (lf 6198790635083801870468) (lf 12214689846) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8486285992611741450374) (lf 114362699776136) (lf 8523833435)) (node (node (lf 10537345173) (lf 1925244) (lf 10537345173) (lf 10537345173)) (lf 12819226767) (lf 12396576851988690042896) (lf 3244331)) (node (lf 120407060603027) (lf 12685107355) (lf 1008927827197264028) (lf 9664225296))) (node (node (node (lf 13221798021) (lf 15033720928) (lf 13221798021) (lf 13221798021)) (lf 88521223381137) (lf 9445602264933595480224) (lf 843877)) (node (node (lf 87420906365063) (lf 13423370312) (lf 87420906365063) (lf 87420906365063)) (lf 828759099802173576) (lf 1925327) (lf 140754603065534)) (node (lf 47832446984199) (lf 11879702673) (lf 15101206673) (lf 3227973)) (node (lf 103914386186381) (lf 33538661785629) (lf 69825364418591) (lf 100065759117336))) (node (node (node (lf 11208417415) (lf 11274838056) (lf 11208417415) (lf 11208417415)) (lf 811043) (lf 1630279) (lf 68726792429645)) (node (node (lf 114908697059465) (lf 17047249022) (lf 114908697059465) (lf 114908697059465)) (lf 4094042157) (lf 15906611405) (lf 3326211)) (node (lf 100615985488007) (lf 29140480991253) (lf 122060220711062) (lf 3178845)) (node (lf 3468267126628559273998) (lf 69823350956087) (lf 140202699612319) (lf 92369446043676)))) (node (node (node (node (lf 548871) (lf 10603749406) (lf 548871) (lf 548871)) (lf 18144022437905) (lf 140200686117047) (lf 53332488618016)) (node (node (lf 110511187370119) (lf 876596) (lf 110511187370119) (lf 110511187370119)) (lf 56628540203047) (lf 44535120453641) (lf 130857723101360)) (node (node (lf 29139004465171) (lf 15033401440) (lf 29139004465171) (lf 29139004465171)) (lf 3154436111) (lf 13893165199) (lf 3326241)) (node (lf 828750302635278484) (lf 101717107875993) (lf 68725987057741) (lf 3162491))) (node (node (node (lf 1409359877) (lf 12215148598) (lf 1409359877) (lf 1409359877)) (lf 87045020344130017658339344) (lf 35738154827808) (lf 7449927719)) (node (node (lf 9887797121270329483268) (lf 12885450816) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 22542605918217) (lf 876621) (lf 68727731888189)) (node (lf 1237015) (lf 1450033) (lf 15101206735) (lf 3178801)) (node (lf 981871590655615122) (lf 35738222026805) (lf 53332690034719) (lf 123154966773776))) (node (node (node (lf 2617319431) (lf 15436374118) (lf 2617319431) (lf 2617319431)) (lf 123705863938193) (lf 565315) (lf 827465)) (node (node (lf 113810124955783) (lf 15033983072) (lf 113810124955783) (lf 113810124955783)) (lf 876591) (lf 1679437) (lf 17249067233)) (node (lf 87421443301523) (lf 106114751766673) (lf 1810629) (lf 3162443)) (node (lf 8117288054694580748428) (lf 106115557187741) (lf 105785658223678075989245982) (lf 109961363914776))) (node (node (node (lf 1122313) (lf 123156577386536) (lf 1122313) (lf 1122313)) (lf 29140078370853) (lf 56630687948871) (lf 130307833036972)) (node (node (lf 6493974569610265067656) (lf 126457259802696) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 7315365933) (lf 1695823) (lf 3293449)) (node (lf 6715326495144419672198) (lf 270245118056103956) (lf 122060220711062) (lf 3211615)) (node (lf 105014166282383) (lf 34638576148511) (lf 140202699514015) (lf 10469531676)))) (node (node (node (node (lf 1106053) (lf 123155906297886) (lf 1106053) (lf 1106053)) (lf 53328528793617) (lf 105015911309471) (lf 1153045214564941984)) (node (node (lf 110510650499205) (lf 105565330604086) (lf 110510650499205) (lf 110510650499205)) (lf 127005338443943) (lf 114912455614661) (lf 1007699)) (node (node (lf 29139004465157) (lf 1925220) (lf 29139004465157) (lf 29139004465157)) (lf 4058562945784431820814) (lf 8781650092566125265038) (lf 3309861)) (node (lf 1269787) (lf 101717040758936) (lf 12839366271999406604316) (lf 83572547584016))) (node (node (node (lf 4630814725) (lf 1597475) (lf 4630814725) (lf 4630814725)) (lf 106113677910173) (lf 141300197744801) (lf 61029808136231)) (node (node (lf 95118293082253) (lf 123158187999296) (lf 95118293082253) (lf 95118293082253)) (lf 97318121824393) (lf 745539) (lf 68726725247036)) (node (lf 30238650343447) (lf 35737416605713) (lf 14027432137) (lf 3178813)) (node (lf 1286173) (lf 68723570860085) (lf 69825498701903) (lf 9664692240))) (node (node (node (lf 4765048839) (lf 1925283) (lf 4765048839) (lf 4765048839)) (lf 123708011454617) (lf 1614019) (lf 1925227)) (node (node (lf 1187857) (lf 15436636262) (lf 1187857) (lf 1187857)) (lf 1417379) (lf 7315497029) (lf 141304291655872)) (node (lf 100615985504407) (lf 12953460905) (lf 1761367) (lf 3342667)) (node (lf 8117414157133615890572) (lf 103916332482716) (lf 123710025162959) (lf 126454038577176))) (node (node (node (lf 13745036271621) (lf 15771959336) (lf 13745036271621) (lf 13745036271621)) (lf 55528894275589) (lf 127007486189767) (lf 13503516619794991923246)) (node (node (lf 7674638256168252850312) (lf 139651399532616) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12684992677) (lf 6375989319) (lf 3211535)) (node (lf 7896026205551422750854) (lf 34638307581975) (lf 8255152219) (lf 3228003)) (node (lf 122606218043535) (lf 69823216672815) (lf 9371954918371161129118) (lf 123155772080156)))) (node (node (node (node (lf 1204359) (lf 15771877406) (lf 1204359) (lf 1204359)) (lf 53328528777241) (lf 140200551833775) (lf 6913040483)) (node (node (lf 92919001391241) (lf 117659958689846) (lf 92919001391241) (lf 92919001391241)) (lf 100617059360903) (lf 936859236700815496) (lf 67076786634802)) (node (node (lf 86321931657363) (lf 15772467302) (lf 86321931657363) (lf 86321931657363)) (lf 16040468655) (lf 53331750395977) (lf 3260711)) (node (lf 87421711769747) (lf 4094124059) (lf 15101305037) (lf 92368640737296))) (node (node (node (lf 10000375941) (lf 13423108168) (lf 10000375941) (lf 10000375941)) (lf 123705863954585) (lf 106115288670369) (lf 15973802150)) (node (node (lf 112711552966797) (lf 15772155968) (lf 112711552966797) (lf 112711552966797)) (lf 6789194545579406164104) (lf 1794253) (lf 69827176415294)) (node (lf 47832447000599) (lf 106114751783081) (lf 14027432081) (lf 3277119)) (node (lf 3394471143134332141580) (lf 68723839311925) (lf 52232909938719) (lf 10200834072))) (node (node (node (lf 13355786375) (lf 17046986878) (lf 13355786375) (lf 13355786375)) (lf 1335331) (lf 112713432342661) (lf 1007723)) (node (node (lf 26939175837705) (lf 1925315) (lf 26939175837705) (lf 26939175837705)) (lf 1925295) (lf 15906513101) (lf 3227907)) (node (lf 118209782161559) (lf 3959857203) (lf 51682885550102) (lf 3342673)) (node (lf 52231030431767) (lf 35738356244511) (lf 123710025097375) (lf 139648178307096))) (node (node (node (lf 22541666230281) (lf 12885426228) (lf 22541666230281) (lf 22541666230281)) (lf 94569275629730) (lf 127007083520135) (lf 16040911023)) (node (node (lf 5570207763) (lf 14362173526) (lf 5570207763) (lf 5570207763)) (lf 15906349229) (lf 7449731087) (lf 3293461)) (node (lf 17593863946260) (lf 34088551759894) (lf 14967087323) (lf 3244397)) (node (lf 8191210140627843104918) (lf 96114251527134608856891438) (lf 53332690051153) (lf 10469998620))))) (node (node (node (node (node (lf 155653) (lf 10603626526) (lf 155653) (lf 155653)) (lf 18144022470681) (lf 140200686117051) (lf 53332622934048)) (node (node (lf 92918464454791) (lf 15033172020) (lf 92918464454791) (lf 92918464454791)) (lf 30239724216359) (lf 8486430125394151096454) (lf 9372022478413690945710)) (node (node (lf 1220629) (lf 126458870415456) (lf 1220629) (lf 1220629)) (lf 3288719375) (lf 14027448463) (lf 3244315)) (node (lf 101715631349897) (lf 104465886920854) (lf 68725987057755) (lf 3285391))) (node (node (node (lf 873787397950718084) (lf 426019) (lf 873787397950718084) (lf 873787397950718084)) (lf 53328528744465) (lf 35738289143856) (lf 486444291670442020)) (node (node (lf 7379382255801213173892) (lf 15772074038) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8486322024707295297670) (lf 647245) (lf 8523833403)) (node (node (lf 10268876933) (lf 17046683755) (lf 10268876933) (lf 10268876933)) (lf 16040583343) (lf 123709085573321) (lf 3260715)) (node (lf 120409073885339) (lf 12819325083) (lf 1826911) (lf 13087408144))) (node (node (node (lf 1105927) (lf 819235) (lf 1105927) (lf 1105927)) (lf 106113677893785) (lf 9445602264933327044768) (lf 6913040425)) (node (node (lf 96217938927759) (lf 14362001475) (lf 96217938927759) (lf 96217938927759)) (lf 828759099802157192) (lf 1794243) (lf 140754602934462)) (node (lf 84022336846697872777953286) (lf 106114751766697) (lf 6107619411) (lf 3227975)) (node (lf 121506572230797) (lf 68723570810925) (lf 69825364353055) (lf 105563317338136))) (node (node (node (lf 13355901063) (lf 13087604776) (lf 13355901063) (lf 13355901063)) (lf 1351843) (lf 47834058006599) (lf 68726792429613)) (node (node (lf 97316510998665) (lf 117661166649416) (lf 97316510998665) (lf 97316510998665)) (lf 7315267629) (lf 14832738445) (lf 3350935)) (node (lf 118208171532423) (lf 32988906012708) (lf 14899929238) (lf 3277149)) (node (lf 105014166282395) (lf 35738356146207) (lf 140202699579599) (lf 10469408796)))) (node (node (node (node (lf 286739) (lf 13087522846) (lf 286739) (lf 286739)) (lf 35736342749209) (lf 106115691307167) (lf 123710025113761)) (node (node (lf 110512261111943) (lf 1925172) (lf 110512261111943) (lf 110512261111943)) (lf 56628540137479) (lf 4899528713) (lf 1153052362329948336)) (node (node (lf 15944596496389) (lf 139653010145376) (lf 15944596496389) (lf 15944596496389)) (lf 7449468967) (lf 16040845519) (lf 3178789)) (node (lf 828746454143238280) (lf 106115288604825) (lf 53332555702301) (lf 3187075))) (node (node (node (lf 2483101701) (lf 12885426211) (lf 2483101701) (lf 2483101701)) (lf 87046201075363972919820304) (lf 106115691421873) (lf 6912794663)) (node (node (lf 9887797121271134789636) (lf 13087801408) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 3288670247) (lf 647235) (lf 68727664902236)) (node (lf 30238247673875) (lf 35737416622121) (lf 123709085573265) (lf 3211569)) (node (lf 981886983952629915) (lf 35738222026781) (lf 53332690001999) (lf 9664495632))) (node (node (node (lf 4764803079) (lf 876579) (lf 4764803079) (lf 4764803079)) (lf 123708011454621) (lf 581699) (lf 827433)) (node (node (lf 113811198828687) (lf 819267) (lf 113811198828687) (lf 113811198828687)) (lf 876603) (lf 6241787981) (lf 17249067201)) (node (lf 100615582834835) (lf 12953460909) (lf 14832672917) (lf 3195211)) (node (lf 8117414157133615939732) (lf 106115557073053) (lf 123710025195735) (lf 117657945423896))) (node (node (node (lf 13745036271623) (lf 11275108392) (lf 13745036271623) (lf 13745036271623)) (lf 29139809902597) (lf 56630687883271) (lf 1957999)) (node (node (lf 7674566190327676371080) (lf 13422649416) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11879686309) (lf 5436465223) (lf 3326217)) (node (lf 7895918115861830975622) (lf 32988905898004) (lf 1794139) (lf 3293535)) (node (lf 105014032031895) (lf 69823216705591) (lf 9371954918371161194702) (lf 13087506460)))) (node (node (node (node (lf 1204357) (lf 10604019742) (lf 1204357) (lf 1204357)) (lf 53330676293663) (lf 140200551866551) (lf 9445746397716005126304)) (node (node (lf 92919001325701) (lf 12214362166) (lf 92919001325701) (lf 92919001325701)) (lf 100616656707719) (lf 110514274869385) (lf 1007667)) (node (node (lf 10182728842672787832836) (lf 1015908) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 11879702695) (lf 1712209) (lf 3326245)) (node (lf 10404224882845128286226) (lf 105565532782744) (lf 15101305051) (lf 85771570872336))) (node (node (node (lf 10000343173) (lf 1335363) (lf 10000343173) (lf 10000343173)) (lf 123705863954589) (lf 106115557171377) (lf 495452590436827174)) (node (node (lf 112710479126669) (lf 12885721152) (lf 112710479126669) (lf 112710479126669)) (lf 101716168335497) (lf 12175328519692063703106) (lf 2089087)) (node (lf 47830836387863) (lf 35737416572945) (lf 114912724066449) (lf 3244349)) (node (lf 51129505521685) (lf 68723570860061) (lf 53332689936415) (lf 139647641436176))) (node (node (node (lf 9597689991) (lf 1015843) (lf 9597689991) (lf 9597689991)) (lf 123708011454609) (lf 1630403) (lf 893035)) (node (node (lf 26939175854089) (lf 876611) (lf 26939175854089) (lf 26939175854089)) (lf 1532077) (lf 7315628109) (lf 3162371)) (node (lf 118208171548823) (lf 11879653521) (lf 51682885648454) (lf 3178833)) (node (lf 1302559) (lf 105565801250972) (lf 140202833862871) (lf 10201423896))) (node (node (node (lf 40133315338245) (lf 11275305000) (lf 40133315338245) (lf 40133315338245)) (lf 88253503491431971867082756) (lf 113812943986823) (lf 13503584176538449985582)) (node (node (lf 7674638256168252833928) (lf 123159664394326) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11611185293) (lf 7449731143) (lf 3178773)) (node (lf 1253401) (lf 34088551858214) (lf 6241869851) (lf 3342691)) (node (lf 122608365592727) (lf 69823216672799) (lf 9371954918370892693662) (lf 10469802012)))) (node (node (node (node (lf 1335431) (lf 10604216350) (lf 1335431) (lf 1335431)) (lf 35736342732817) (lf 140200551833759) (lf 106993846205060452603936802)) (node (node (lf 110511187435657) (lf 123157516910646) (lf 110511187435657) (lf 110511187435657)) (lf 127005875364007) (lf 936859236700815496) (lf 8523849851)) (node (node (lf 10268876947) (lf 15436054630) (lf 10268876947) (lf 10268876947)) (lf 12819226791) (lf 44535388905489) (lf 3309863)) (node (lf 102815008792731) (lf 8254890043) (lf 15101304989) (lf 9664102416))) (node (node (node (lf 11074117765) (lf 14362001443) (lf 11074117765) (lf 11074117765)) (lf 106113677910161) (lf 7121298999747529801888) (lf 130857387475110)) (node (node (lf 918828891648401540) (lf 12885917760) (lf 918828891648401540) (lf 918828891648401540)) (lf 828759099802173604) (lf 1925325) (lf 69826371108926)) (node (lf 47832446984211) (lf 11879702697) (lf 15101206729) (lf 3309887)) (node (lf 3394471143134332092428) (lf 35738221912093) (lf 69825364451359) (lf 10939990040))) (node (node (node (lf 10134610055) (lf 11274715176) (lf 10134610055) (lf 10134610055)) (lf 303139) (lf 13490495621) (lf 1941739)) (node (node (lf 44533509398541) (lf 1015875) (lf 44533509398541) (lf 44533509398541)) (lf 1053944579064430754) (lf 14832738501) (lf 3252619)) (node (lf 100615985488019) (lf 3557187603) (lf 423386199232135190) (lf 3162451)) (node (lf 2287540397372235497486) (lf 69823350956091) (lf 140202833862815) (lf 86871887822876))) (node (node (node (lf 40133852274697) (lf 548916) (lf 40133852274697) (lf 40133852274697)) (lf 774711505958748292) (lf 127008023109831) (lf 17114718415)) (node (node (lf 10134659219) (lf 15772336214) (lf 10134659219) (lf 10134659219)) (lf 8707709976289488437388) (lf 4058707078566841466894) (lf 3162391)) (node (lf 13745371906056) (lf 855785096552431766) (lf 14832853147) (lf 3309933)) (node (lf 8191210140627843104910) (lf 96114251527134608856825886) (lf 53332690051105) (lf 139648446742556))))) (node (node (node (node (node (lf 548869) (lf 100066161770526) (lf 548869) (lf 548869)) (lf 35736342749213) (lf 106115691372719) (lf 436900847076114464)) (node (node (lf 110510650499207) (lf 819252) (lf 110510650499207) (lf 110510650499207)) (lf 30239321546759) (lf 8486466157489704943750) (lf 140753462198480)) (node (node (lf 15944596496403) (lf 15033262176) (lf 15944596496403) (lf 15944596496403)) (lf 7449485359) (lf 14966972615) (lf 3293467)) (node (lf 6789122479188201341064) (lf 106115288719529) (lf 53332555816989) (lf 3342703))) (node (node (node (lf 1089541) (lf 1335348) (lf 1089541) (lf 1089541)) (lf 53330676293657) (lf 35738289143840) (lf 1892455)) (node (node (lf 15944059559941) (lf 12214829110) (lf 15944059559941) (lf 15944059559941)) (lf 1384489) (lf 630851) (lf 114248139091603012690067514)) (node (node (lf 10537312389) (lf 17047576702) (lf 10537312389) (lf 10537312389)) (lf 16040452239) (lf 14027448521) (lf 3309867)) (node (lf 102815008776339) (lf 104466222637210) (lf 53332690034775) (lf 109960827043856))) (node (node (node (lf 1006706695) (lf 1335396) (lf 1006706695) (lf 1006706695)) (lf 123705863938201) (lf 9445602263833815416992) (lf 843849)) (node (node (lf 113810124972175) (lf 14362894422) (lf 113810124972175) (lf 113810124972175)) (lf 385069) (lf 1925339) (lf 1153061708313116862)) (node (lf 84023517438318590189256710) (lf 97318390276241) (lf 5839151123) (lf 3293511)) (node (lf 103914386137229) (lf 68723570810909) (lf 105784551419033653416149022) (lf 10201096216))) (node (node (node (lf 13356032135) (lf 109962437656616) (lf 13356032135) (lf 13356032135)) (lf 1368227) (lf 56630687899719) (lf 13429720636300764741676)) (node (node (lf 114908697043081) (lf 123158724870216) (lf 114908697043081) (lf 114908697043081)) (lf 4094009381) (lf 15906480269) (lf 3178761)) (node (lf 118209782210711) (lf 32988906012692) (lf 14430027926) (lf 3293533)) (node (lf 122606352326811) (lf 69823350956079) (lf 122609976598687) (lf 100066027552796)))) (node (node (node (node (lf 548883) (lf 109961766567966) (lf 548883) (lf 548883)) (lf 53328528793625) (lf 140200686117039) (lf 1153045214564942032)) (node (node (lf 84122371432581) (lf 1015860) (lf 84122371432581) (lf 84122371432581)) (lf 88859811084653856798556166) (lf 5436416009) (lf 140753461969072)) (node (node (lf 29139004497941) (lf 15435874404) (lf 29139004497941) (lf 29139004497941)) (lf 4228243471) (lf 14966972559) (lf 3195173)) (node (lf 828750302635278472) (lf 105565532897448) (lf 68725987057693) (lf 3219847))) (node (node (node (lf 2483200005) (lf 12886237248) (lf 2483200005) (lf 2483200005)) (lf 88521357631641) (lf 141300197744829) (lf 61029808365607)) (node (node (lf 86321394720901) (lf 109964048269376) (lf 86321394720901) (lf 86321394720901)) (lf 92919941079177) (lf 745551) (lf 68727664902204)) (node (lf 47830433718291) (lf 35737416622097) (lf 14027448465) (lf 3244337)) (node (lf 981886983818403986) (lf 68723839311931) (lf 69825498701911) (lf 126453501706256))) (node (node (node (lf 2617368583) (lf 1925155) (lf 2617368583) (lf 2617368583)) (lf 106113677861009) (lf 680003) (lf 598057)) (node (node (lf 927837190414786694) (lf 1597540) (lf 927837190414786694) (lf 927837190414786694)) (lf 10994736881380318609442) (lf 7315529805) (lf 141304358772929)) (node (lf 118207768879251) (lf 11879686289) (lf 1613973) (lf 3244363)) (node (lf 8117414157133615939724) (lf 105565801365676) (lf 140202833862875) (lf 123155503644696))) (node (node (node (lf 22541666164743) (lf 126455112319016) (lf 22541666164743) (lf 22541666164743)) (lf 55528894308389) (lf 98531217785703672605851654) (lf 69826438291535)) (node (node (lf 7674638247921714299016) (lf 15772221512) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12685025453) (lf 6376005711) (lf 3178765)) (node (lf 7896026205551489900690) (lf 1499191) (lf 6376104027) (lf 3318163)) (node (lf 122606218076311) (lf 69823216705567) (lf 8265145767599913156766) (lf 109961632350236)))) (node (node (node (node (lf 1335429) (lf 126454441230366) (lf 1335429) (lf 1335429)) (lf 18143888220177) (lf 140200551866527) (lf 1153045214564843680)) (node (node (lf 110511187370117) (lf 13087719478) (lf 110511187370117) (lf 110511187370117)) (lf 127005875314855) (lf 114912455598217) (lf 811091)) (node (node (lf 10182836929063844724740) (lf 17046683748) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 12819243183) (lf 53331750412361) (lf 3211559)) (node (lf 10404368998033204142098) (lf 4228358203) (lf 123709890977949) (lf 86871082516496))) (node (node (node (lf 11074084997) (lf 1597603) (lf 11074084997) (lf 11074084997)) (lf 88521357598865) (lf 141300197728441) (lf 131407143297191)) (node (node (lf 95118293049477) (lf 126456722931776) (lf 95118293049477) (lf 95118293049477)) (lf 97318121808009) (lf 1695949) (lf 69827176546398)) (node (lf 30238247673863) (lf 11215908654132681343016) (lf 15101206733) (lf 3211583)) (node (lf 2213753419977885646860) (lf 35738221977645) (lf 69825498701855) (lf 85772107743256))) (node (node (node (lf 10134560903) (lf 1335420) (lf 10134560903) (lf 10134560903)) (lf 7084274890716363292816) (lf 11953940561512599404548) (lf 909419)) (node (node (lf 44531361898505) (lf 1925187) (lf 44531361898505) (lf 44531361898505)) (lf 1925293) (lf 14027432133) (lf 3187075)) (node (lf 100615582834823) (lf 12953460881) (lf 51682885648406) (lf 3211601)) (node (lf 34636831121431) (lf 1564735) (lf 123710025162911) (lf 15771828248))) (node (node (node (lf 22541666164741) (lf 139649252048936) (lf 22541666164741) (lf 22541666164741)) (lf 88255274378863047984037892) (lf 127008023060679) (lf 17114718439)) (node (node (lf 1204243) (lf 14362116182) (lf 1204243) (lf 1204243)) (lf 15906218149) (lf 5302181903) (lf 3227925)) (node (lf 18143619768341) (lf 34088551858198) (lf 6376087635) (lf 3228009)) (node (lf 7010483411371519295630) (lf 69823216607263) (lf 9371950412022486253726) (lf 126454307012636)))) (node (node (node (node (lf 1597575) (lf 139648580960286) (lf 1597575) (lf 1597575)) (lf 53328528777233) (lf 140200551768223) (lf 6778806309)) (node (node (lf 110512261177481) (lf 12214632502) (lf 110512261177481) (lf 110512261177481)) (lf 127005875298439) (lf 110514207752328) (lf 8389615707)) (node (node (lf 10537312403) (lf 139653412798566) (lf 10537312403) (lf 10537312403)) (lf 11745419407) (lf 53331750395921) (lf 3162411)) (node (lf 120407194837147) (lf 4501284810151336230938) (lf 123709890863261) (lf 100065222246416))) (node (node (node (lf 13221601413) (lf 14362632278) (lf 13221601413) (lf 13221601413)) (lf 123705863954577) (lf 9445602264933595545776) (lf 15503769766)) (node (node (lf 1171471) (lf 139650862661696) (lf 1171471) (lf 1171471)) (lf 792726454291169416) (lf 1695939) (lf 140203773386943)) (node (lf 30238650327047) (lf 106114751783057) (lf 123709085524113) (lf 3326271)) (node (lf 88521223397517) (lf 68723839311917) (lf 69825364418639) (lf 92369177608216))) (node (node (node (lf 11208351879) (lf 100066832859176) (lf 11208351879) (lf 11208351879)) (lf 319523) (lf 13758931077) (lf 1958123)) (node (node (lf 44533509398537) (lf 1597564) (lf 44533509398537) (lf 44533509398537)) (lf 1417261) (lf 15906480325) (lf 3260675)) (node (lf 118208171532435) (lf 3959873587) (lf 122609976533143) (lf 3227987)) (node (lf 3468132018089646800910) (lf 35738356211759) (lf 140202699612375) (lf 10469269532))) (node (node (node (lf 40134926016521) (lf 1597492) (lf 40134926016521) (lf 40134926016521)) (lf 92370051022980) (lf 118211393151111) (lf 17114718383)) (node (node (lf 10403094675) (lf 14362312790) (lf 10403094675) (lf 10403094675)) (lf 1433647) (lf 14027448519) (lf 3211543)) (node (lf 17593863946248) (lf 104465954168998) (lf 14967070875) (lf 3342701)) (node (lf 8191210140627843072142) (lf 96114251522628260181950494) (lf 53332689952801) (lf 10603487262))))) (node (node (node (node (node (lf 155655) (lf 105563719991326) (lf 155655) (lf 155655)) (lf 53328528793629) (lf 106115691372703) (lf 53332622835744)) (node (node (lf 92919001325703) (lf 15435874356) (lf 92919001325703) (lf 92919001325703)) (lf 56628540153895) (lf 1646665) (lf 140753462198448)) (node (node (lf 29138736029715) (lf 15772418144) (lf 29138736029715) (lf 29138736029715)) (lf 4228243495) (lf 16040714439) (lf 3293473)) (node (lf 720660063086346376) (lf 106115288719513) (lf 68725718605853) (lf 3252619))) (node (node (node (lf 872488965) (lf 12214255651) (lf 872488965) (lf 872488965)) (lf 53330676293649) (lf 35738289045536) (lf 7449927751)) (node (node (lf 24740957921293) (lf 139650191573046) (lf 24740957921293) (lf 24740957921293)) (lf 26940786663461) (lf 745549) (lf 68727732019293)) (node (node (lf 702645114753925252) (lf 17046683772) (lf 702645114753925252) (lf 702645114753925252)) (lf 8781505959783715618958) (lf 114912858284177) (lf 3326251)) (node (lf 120407194820755) (lf 1548349) (lf 69825498701915) (lf 117657408552976))) (node (node (node (lf 1543577607) (lf 15435874339) (lf 1543577607) (lf 1543577607)) (lf 106113677893777) (lf 1597507) (lf 843817)) (node (node (lf 96217938911367) (lf 15033172035) (lf 96217938911367) (lf 96217938911367)) (lf 483373) (lf 1053962173398220994) (lf 140203706269886)) (node (lf 84023517546408279781031942) (lf 11879686313) (lf 12470404365078690807826) (lf 3342663)) (node (lf 6936696433977169445004) (lf 95507501207548606221221916) (lf 105785658228184424664121374) (lf 13087473688))) (node (node (node (lf 7305658333200028598407) (lf 117659019165736) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1351717) (lf 47833655336967) (lf 15906480301)) (node (node (lf 114910844559501) (lf 13422592072) (lf 114910844559501) (lf 114910844559501)) (lf 7315234853) (lf 8707854109071898083468) (lf 3227913)) (node (lf 118209782145159) (lf 29140413874196) (lf 122060220711062) (lf 3342685)) (node (lf 122606352326807) (lf 69823350956063) (lf 140202699579551) (lf 105563585773596)))) (node (node (node (node (lf 9518817198302440767492) (lf 117658348077086) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 35736342749201) (lf 140200686117023) (lf 1013431976714698912)) (node (node (lf 92918464454789) (lf 17046683700) (lf 92918464454789) (lf 92918464454789)) (lf 100617059377319) (lf 360328107062231048) (lf 140753327751344)) (node (node (lf 29138736029701) (lf 876644) (lf 29138736029701) (lf 29138736029701)) (lf 7449600047) (lf 16040714383) (lf 3227941)) (node (lf 828750302635262088) (lf 105565532897432) (lf 68725718491165) (lf 3277179))) (node (node (node (lf 4630683653) (lf 548899) (lf 4630683653) (lf 4630683653)) (lf 88521357631633) (lf 106115691323553) (lf 56631493189671)) (node (node (lf 112709673787525) (lf 117660629778496) (lf 112709673787525) (lf 112709673787525)) (lf 101716705222823) (lf 876623) (lf 68727664771132)) (node (lf 17044108140551) (lf 35737416605737) (lf 123709085556937) (lf 3260721)) (node (lf 981886983952621714) (lf 33539064504349) (lf 53332690001951) (lf 15771762704))) (node (node (node (lf 2617434119) (lf 1335403) (lf 2617434119) (lf 2617434119)) (lf 123705863905425) (lf 811075) (lf 1621351947657871400)) (node (node (lf 927837191354310790) (lf 15435874371) (lf 927837191354310790) (lf 927837191354310790)) (lf 1433773) (lf 6241755205) (lf 17248821441)) (node (lf 87421443301511) (lf 106114751733905) (lf 14765555860) (lf 3293515)) (node (lf 8117414155484147122316) (lf 105565801365660) (lf 123710025195679) (lf 10201366552))) (node (node (node (lf 40133852209159) (lf 11275165736) (lf 40133852209159) (lf 40133852209159)) (lf 55528894341157) (lf 118211393167559) (lf 69826438291503)) (node (node (lf 7674638256168252850316) (lf 13422788680) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 15906250925) (lf 7449747535) (lf 3260685)) (node (lf 7896026205551489900678) (lf 34638307680279) (lf 6241869907) (lf 3162467)) (node (lf 105014031999119) (lf 34638307647519) (lf 9371954918371161194654) (lf 117658213859356)))) (node (node (node (node (lf 1597573) (lf 10604077086) (lf 1597573) (lf 1597573)) (lf 35736342732825) (lf 105015642808479) (lf 1153045214430625952)) (node (node (lf 110512261111941) (lf 109963377180726) (lf 110512261111941) (lf 110512261111941)) (lf 127004935774343) (lf 114362699792580) (lf 679987)) (node (node (lf 10182836931262867980292) (lf 15435915366) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 11879702671) (lf 53331750412305) (lf 3227943)) (node (lf 10404369013426501148690) (lf 4094124083) (lf 14832853149) (lf 10939924496))) (node (node (node (lf 13221568645) (lf 13422362659) (lf 13221568645) (lf 13221568645)) (lf 106113677910169) (lf 106115557105825) (lf 15973802182)) (node (node (lf 112710479093893) (lf 12885778496) (lf 112710479093893) (lf 112710479093893)) (lf 101716168319113) (lf 1679555) (lf 69827176546366)) (node (lf 47830433718279) (lf 11215841098488869093392) (lf 123709085556881) (lf 3244351)) (node (lf 3394471143134332141588) (lf 35738221977629) (lf 69825364451415) (lf 86871619387416))) (node (node (node (lf 11208302727) (lf 17046683683) (lf 11208302727) (lf 11208302727)) (lf 8265006124671624773776) (lf 13758963909) (lf 876643)) (node (node (lf 44533509398543) (lf 1597547) (lf 44533509398543) (lf 44533509398543)) (lf 1532079) (lf 14832771277) (lf 3195139)) (node (lf 118207768879239) (lf 3691421747) (lf 47834259308566) (lf 3293521)) (node (lf 52231030448159) (lf 35738356244535) (lf 140202833862863) (lf 10201563160))) (node (node (node (lf 40133852209157) (lf 12214255668) (lf 40133852209157) (lf 40133852209157)) (lf 95119098552453) (lf 118210990497927) (lf 16040911055)) (node (node (lf 1543675923) (lf 126458199326806) (lf 1543675923) (lf 1543675923)) (lf 12684992653) (lf 7449862223) (lf 3277077)) (node (lf 144128933447761928) (lf 30239925518358) (lf 4501428942933745877018) (lf 3178861)) (node (lf 8191075032088930599054) (lf 96111964126363120197550110) (lf 1843297) (lf 10469859356)))) (node (node (node (node (lf 1335443) (lf 11274616867) (lf 1335443) (lf 1335443)) (lf 53330676293661) (lf 9371806279240076607646) (lf 59930162520101)) (node (node (lf 110512261243017) (lf 126456051843126) (lf 110512261243017) (lf 110512261243017)) (lf 6715398561535624495238) (lf 114362699792520) (lf 8389615675)) (node (node (lf 86321931657349) (lf 1015915) (lf 86321931657349) (lf 86321931657349)) (lf 16040452263) (lf 53331750363153) (lf 3195179)) (node (lf 102814874558611) (lf 12819341499) (lf 14832738461) (lf 105562780467216))) (node (node (node (lf 11074183301) (lf 15033172003) (lf 11074183301) (lf 11074183301)) (lf 123708011454623) (lf 9445602264933595545760) (lf 130857387475110)) (node (node (lf 9961593105863934074886) (lf 13422362691) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 828755251310133384) (lf 1794255) (lf 140754603065566)) (node (lf 47832447049751) (lf 12953460911) (lf 14027399313) (lf 3350935)) (node (lf 86322065875085) (lf 68723839311901) (lf 52232641437727) (lf 10200973336))) (node (node (node (lf 13355835527) (lf 105564391079976) (lf 13355835527) (lf 13355835527)) (lf 417827) (lf 918844288368394372) (lf 1941613)) (node (node (lf 2951695233922430500872) (lf 17046683715) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 3288703013) (lf 13758931085) (lf 3293443)) (node (lf 118209782145171) (lf 3691405331) (lf 14899929286) (lf 3277139)) (node (lf 3468267126628559306766) (lf 35738356211743) (lf 122610245099679) (lf 10940022812))) (node (node (node (lf 40134926082057) (lf 13422362676) (lf 40134926082057) (lf 40134926082057)) (lf 94569074278532) (lf 127008023044231) (lf 140203773452495)) (node (node (lf 10403111059) (lf 139652339056726) (lf 10403111059) (lf 10403111059)) (lf 3288719399) (lf 14966989007) (lf 3227927)) (node (lf 17593863929864) (lf 104465954168982) (lf 122060556427418) (lf 3211631)) (node (lf 8191210140077751713934) (lf 106115691405495) (lf 53332555735073) (lf 10940039198))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1092352c6590d49 0x24ae102892987be 0x154a496c4650aa5 0x1ae2497c4690b56) (w 0x24ce1f989318d36 0x24d617882f3038d 0x100e201840d05b5 0x144249bc6910d71)) (q (w 0x6bc2ec81fd00c6 0xc6616b83150632 0x2ea49cc6cd0c2d 0x16bc2ac493b89be) (w 0x24fe2f1855e927b 0x131a4a0c5b51265 0x15524a1c5d90b9e 0xd5c1ba49458d2e))) (q (q (w 0x158a4a4c13f128f 0x53c011494b82a6 0x4fc2ab494d8292 0x25460868364929f) (w 0x1c6249ec1331279 0x8fc40d47198f06 0xb6a4a9c9091176 0x632200c4010816)) (q (w 0x1e343a54955846e 0x94411b881092af 0x256e1c5818d12b3 0x18424aec53b0c19) (w 0x1e3438f495f8d9a 0x21a44ad88b092c3 0x94411c880692b7 0x1b0a4adc18d12b6)))) (q (q (q (w 0x106c0fa4963881e 0x259e20d837e92cb 0x25a642f83891121 0x25a41c3838b10b9) (w 0x1ef41c287c292d3 0x18f24b4c9690f82 0x11d42b2496b88ea 0x25be2ea856292db)) (q (w 0x154c4b8c6910d69 0x159e23b856692e7 0x159a4bac3e10d71 0x190448049778ba6) (w 0x255411687e692f3 0x90c3ed497b831a 0x6344bd880712fb 0x50e37e814292f7))) (q (q (w 0xb6a37ec22d03e9 0xc241b9497f8686 0x115c2a74309861a 0x260611681f6861b) (w 0xd9a4c1c53b0c2d 0x1db43a7498586ae 0x261e16684b30e4a 0x13d627a84f912e5)) (q (w 0x110a27cc4770045 0x1c9a4b9c237081e 0x61a393c2cd0dc6 0x179c4a549898242) (w 0x262e11681869297 0x1f8a37fc7870dfd 0x8b4400498d8242 0x216c1c48876931f))))) (q (q (q (q (w 0x127426a849e9323 0x265623b85649327 0x115c2cf811d0a9d 0x266614a863e932f) (w 0xb6a4cdc28f06f5 0x94443c499d8826 0x114c27c499f9106 0x23cc12888ae89f3)) (q (w 0x91412188b09343 0x98c13282be9347 0x269e2e58566934b 0x1ae24d4c245030d) (w 0x1c9416649ab8d42 0x8e42ed86148e4b 0xe7c18d841e935b 0x26c62bd8610935f))) (q (q (w 0xe024d9c2970581 0x136c26349b5852a 0x185430b85050af2 0x26de0d0857e89b7) (w 0x15524dcc3510885 0x202c01149bb926e 0x55c0a6880b8ffe 0x253440749bd82a6)) (q (w 0x25364de883d118a 0x26fe13283811051 0x8a4e0c2f50d0d 0xb024e1c1550296) (w 0x270c45349c586a2 0x11c447149c391c2 0x163435749c788f6 0x272e2cf830c9393)))) (q (q (q (w 0x1aba4e6c09b030d 0xf841b949cf8d36 0x274e08f818e93a3 0x14144eac57d0bd5) (w 0x1c724ebc1fd03ea 0xb3437989d98f16 0x276437649db8226 0x1282054c0a9059a)) (q (w 0x1eda376c4570a62 0x255c3bf49d98426 0x1e424eec6710966 0x1e1c36c407d80fa) (w 0xd8a4efc00f0e42 0x16b42a949e186ae 0x27961ab837293c7 0x2792370c6e30dc1))) (q (q (w 0xffc21f46e387c2 0x27a61d3844093cf 0xbbe34682ef0d09 0x10024f5c6850cd2) (w 0x8c422284430796 0x1b6c36c800e93db 0x1a3426c86688db3 0x66c0fc46db8d0e)) (q (w 0x27c603c817c93df 0x1aaa4f9c7270f09 0x66c0e644d189a2 0x277e4ef82cc93eb) (w 0x12ca390c7210599 0x6742bf474d8e9a 0x25d24fcc5e113ef 0x1ec3cc49fb8d26)))))) (q (q (q (q (q (w 0x4c41bc49fd80fe 0x280634986b893ff 0x1b4e36a86d3001d 0x180a36ac3f313fd) (w 0x102436049ff8432 0x281609485589407 0x5e2503c5e10d8d 0xf7c1bc4a098206)) (q (w 0x19c41ed89f29417 0x27ce35a86b9061e 0x1282506c35706ed 0x1a5c1bb4a0f88ae) (w 0x43c0bf4a118aae 0xb344b087689427 0x28562d1856292c3 0x3ba50bc1990395))) (q (q (w 0x1a4c3574a198162 0x21d250ec3651437 0x40250fc8670b5a 0x1b1a510c11d0332) (w 0xa5442f4a23882a 0x2340754a259122 0x28a60948184944f 0x72a515c09901e1)) (q (w 0x8b40c44a2d833a 0x28c607e81f6945f 0x1da2519c2070c05 0x289a4abc4b312ae) (w 0xe841e64a27815a 0x28de18e80cc946b 0x155a51cc09f031d 0xccc2144a3b8252)))) (q (q (q (w 0x28fe3488552947b 0x28aa4b3c15112cd 0xb4c1e94a2b86a6 0x175430743cf879e) (w 0xefc10b842887a7 0x17041f386b89483 0x1a3426c86869487 0xc7618e80ce948b)) (q (w 0x291e00f801b02d5 0x3c2524c0cb03f5 0x440b54a4b8186 0x17442af4a4d8026) (w 0x29462e5855e949f 0x1e92529c15f0ac9 0xb6a52ac07f00f2 0xe0252bc3c90796))) (q (q (w 0x261a52cc06300ca 0xa8252dc66d0cde 0x15c0c64a5d8636 0xdfc52c8a5c94bf) (w 0x29660ac85650702 0x295a52ec5c11265 0x29862218445080a 0xcfc16d8a5713cd)) (q (w 0x185a4f3ca610696 0x250c4014a638a5e 0x10024a1c87d1116 0x299621f84450696) (w 0x1852533c5290c29 0x5644df4a698baa 0x185252cca5914d7 0x274a536c5290ba2))))) (q (q (q (q (w 0xcc0c44a6f812a 0x30c1934a71831a 0x29d6367868694e7 0xe9253bc3ff05b5) (w 0x10241be4a798336 0x29f6050849e94f7 0x297a53fc19b0395 0x191c4744a5f80c2)) (q (w 0x107c21d4a818c9a 0x2a1629d868c9507 0x10fa370c6e1001d 0xe02543c3a707aa) (w 0x3040784a89853a 0x106620c899c9517 0x127a4cec65f0d15 0x640b64a8d8a76))) (q (q (w 0x1004221416d82de 0xdb4535416f847e 0xb3c16b83d094d7 0x2a3e203837a85af) (w 0x2a32548c69b0d6d 0x1a6c5214a9388f2 0xdd41ea86c2952b 0x4fc4524a978d26)) (q (w 0x17044984a999036 0xec179827a9537 0x24ee01e893a953b 0x28da18ec05d0639) (w 0x98c54e405d80ba 0x1a0e32e8682946f 0x120a242c4530909 0x114c240448388a6)))) (q (q (q (w 0x117e228845e8903 0xa8a14fc265053d 0x99415042a384ca 0x19a632d86688543) (w 0x9f213dc26304f5 0x98c13f427d84c6 0x9e6131827884ff 0xa32332c6530cc9)) (q (w 0x11342a3428d84ba 0x115622484548a8f 0x9ca236c44b08d9 0x1954339427384b6) (w 0x19c632a86708ce7 0x9d230dc6570c35 0x22c4d9427584b6 0x270e42c89c29367))) (q (q (w 0x282a513c241144d 0x114426d4a0b827e 0x13d62de84f489b7 0x296a54ec58d1465) (w 0xc5c18c4a5b8caa 0xc661b68a58862f 0x3a36fc6df001d 0x1b7400746d78dae)) (q (w 0x1b7638e82cc801f 0xb3238ec71f0599 0x1d2425942cd8e46 0x1c8e3a584b28e3f) (w 0x12ca3a4c74f0965 0x1d742a344b38ea2 0x1d3e3af85468e97 0x186a2a3c75b0a8d))))))) (q (q (q (q (q (q (w 0x1dcc30d47518ee2 0x186e3b7861a8eb7 0x1a923aec78f0d49 0x1e2c37d46a58f12) (w 0x1b763c586dc8df7 0x151a38fc78b0e3d 0x1e2c30d45478f16 0x1a963c586a48c37)) (q (w 0x1b5a386c78d0e19 0x1e3438e46d78f1a 0x1c8e3c687228e3b 0x1bd2373c7870dcd) (w 0x1e1c38746f58f0e 0x1c5e3c387168e1f 0x1d0a3a0c7870e81 0x1e1c3ba47438f0e))) (q (q (w 0x1d2e3c3874a8ebf 0x1bba3a8c7870ea1 0x1e0c39746ef8f06 0x3e3c1800e8e5f) (w 0x1ba2166c7830599 0x1db437c46e98eda 0x1c163b687048df3 0x1d12383c76d0e0d)) (q (w 0x1db43ab47458eda 0x1d963b687648eaf 0x1b7a3b5c76d0ed5 0x1db43a446df8eda) (w 0x1cf639f873c8e93 0x1baa389c73f0e25 0x1cfc38446eb8e7e 0x1cfe46c80228e13)))) (q (q (q (w 0x8a25ec4bd0045 0x20c4011445188a2 0x1dbe46b80228edb 0x8a223c4470045) (w 0x12dc011445388a6 0x130e2618022896f 0x8a3b8c8630045 0x23040114773919a)) (q (w 0x1e0e45580228eeb 0x8a3c3c8dd0045 0x2314011478991c2 0x1e3644a80228f17) (w 0x8a3c7c8d10045 0x232401147c78f8e 0x218e43e80229063 0x8a3d1c7a30045))) (q (q (w 0x8426340238fd6 0x1fae41a84c68043 0x131a00bc017098d 0x21443f5401d803a) (w 0x1cfe428873e898f 0x1dba3b6c2590ed9 0x20cc223476f909e 0x1d6e130875a888f)) (q (w 0x1d4230dc2610c35 0x20843b8475184c2 0x1dce42287728ee3 0x1e0a3bac8390ee9) (w 0x21543c34783905a 0x1e2642c87888f0f 0x1e323c5c83d0f15 0x21243c7478d9052))))) (q (q (q (q (w 0x1f1e3dd87c68f1f 0x218a3f5c8411061 0x1e5c3d14831904a 0x8e3ef80228f2f) (w 0x2a4a18bc019062d 0xee43fc47a38112 0x192c47347df876e 0x277a427c64d106b)) (q (w 0x9ac428c35b06b2 0x1142431c36b06ca 0xdd243ec1550296 0x18f244ac3df027e) (w 0x175c00e48ab852a 0xbac13f48c18b9a 0xa5c4d982bf118b 0x233620c837e9193))) (q (q (w 0x1dc2468c3e70849 0x234246bc11b0246 0x19d434348d9876e 0x151423386d891bb) (w 0x1d22470c5550ab2 0x22522dfc5bf0b72 0x114c24e49df86ae 0x29660a5815510fa)) (q (w 0x2a7e47886491229 0x2a8640986491019 0x2a8e44e8649112d 0x2a961dc83bf0fc5) (w 0x2a9e2eb85290c19 0x2aa640683df112d 0x21fc555c6491109 0x244c32488ee955b)))) (q (q (q (w 0x5540a58770955f 0x2ace1df892a9563 0x2ad60aa814b1061 0x19d455bc2950c71) (w 0x2aee20684429573 0x10fc19e834914ed 0xcf416d4a77888a 0x4ac36c43498692)) (q (w 0x2afe1ea843a957b 0x180a4d5c5a71355 0x5740804ac18b52 0x51c00787009587) (w 0x2b161af83748e03 0x169c3014ac78256 0x229c20788049593 0x101c204881c9597))) (q (q (w 0x1a5c1ba4acb9596 0x3e00786f6959b 0x1aea2c2c5851591 0x24fa37bc3f30b6a) (w 0x843c14ac988de 0xdca567c017003a 0xa141bb4ad18d26 0x5c00e878895a7)) (q (w 0x2440794ad5924a 0x2145454091815a 0x2a2e2078440810b 0x2af256bc3ed0d71) (w 0x11d43fa4abd826a 0x8c43ca4ad98fda 0x59c3c44adb848e 0x2b7e098837495bb)))))) (q (q (q (q (q (w 0x247a2b3c1630acd 0x2b8632986590d5a 0x1ce2398c731078d 0x2b8e1ca83fb059a) (w 0x137c572c03d08bd 0x2b9e32c86aa89bf 0x1582574c35d0d31 0x1a7c3574aeb8bca)) (q (w 0x1ada1d9c3b315db 0x1aea577c301060a 0x2bba578c301060a 0x2b4618082ff15a2) (w 0x1ca2545c6cb1515 0x1c7c3a94af38dba 0x11d42af47538a42 0x29ce20b8a7295eb))) (q (q (w 0x1e1a57bc1650ac5 0xde257cc16702be 0x2b9a57dc30105fe 0xb843584ae78ca6) (w 0x2bfe1d68aec95fb 0x1a62580c23b1515 0x3c08b461f8c3e 0x2c0e1188a8a801f)) (q (w 0x2c1640385e71179 0x1a32396c6d90e59 0x129c2904b078cea 0x102421e4b09895a) (w 0x15bc07c85469617 0x196432a86b4961b 0xf6c35186b8961f 0x22ec36589269623)))) (q (q (q (w 0x2c5633a86c49627 0x18da58bc53f0d11 0x2c6e33a8b1988ea 0x1ad224dc53f0935) (w 0x2c762d8860709de 0x187a58fc3db0849 0xf64212461f8d4e 0x743b94b21875a)) (q (w 0x2bf2591c0170042 0x19d43634afd85c6 0x2c9e33a863e964b 0x2b3a594c1650705) (w 0x1e043384acf9172 0x2cb61f184269657 0x3ba597c13106ed 0x1442598c0c50a5a))) (q (q (w 0x314296867708f6 0x58c3b94b338bca 0x2cde0108452966b 0x19924b1c6cb12c5) (w 0x19c259cc7490ef6 0x19d431c4b3b8f0a 0xeb61d68b1e967b 0x2c7e195832f0e49)) (q (w 0x2cfe33c829b0c71 0x8400b801d0f15 0x192c47a4b4191f6 0xff639c83fc9687) (w 0x2d1623b81670ac9 0x2fa5a3cb11130d 0x27ec1ba4b498de2 0x1b2c20186c293f7))))) (q (q (q (q (w 0xd2c20186c09697 0x8ec2204b4d8d96 0x19d45224b4f86aa 0x2d463658675169a) (w 0x127a5a9c3d50879 0x8bc0754b5588ea 0x12fc062852d0b42 0x2d6620e86c296af)) (q (w 0x2d6e2d885a70e99 0x2d7633b89c70c7d 0x2b56492802115a9 0x2d7e47885e71019) (w 0x2d8646f85e71011 0x180a5b1c51d0c11 0xcfc16d4b658b1a 0x11dc59b4b678696))) (q (q (w 0x11642504b3788de 0x2da634e86aa88b3 0x2dae23785e50abd 0x125a4fdc3e113f5) (w 0x1ad25b6c49f006e 0x19ec4f54b6f8d36 0x2dce33e86c096e3 0x2dd61a080c301dd)) (q (w 0x203a5bbc0c101d1 0x19244324b798262 0x2cb61968b2c96f7 0x2df609883df06e9) (w 0xcda5bfc6411169 0xa241b94af395e6 0xa2c1bb4b8187ba 0x1c9439086df157a)))) (q (q (q (w 0x2dee5bd886a9707 0xb025c2c64110d9 0xcc42144b878652 0x16ce2d986069713) (w 0x1fca5c5c28f06f9 0x2c9a5c6c7ed0c92 0x157a5c7c475052a 0x19244564b918bba)) (q (w 0xee43564b939166 0x6be07f81ae972b 0x181a5cbc7770cc9 0x2e6e1118b998a3e) (w 0x18525cec123031d 0x2e862ec8b9f8a46 0x7e40fb83210199 0x143402d80ce9747))) (q (q (w 0x2e96282848480b7 0x1dc25d3c54b0931 0x154a5d4c149029e 0x19d45a64bab8b46) (w 0x25be0a9896e975b 0x2ebe3f0858d10e5 0x158a5d8c14d0ee1 0x16d454e4bb382b2)) (q (w 0xc7c31a82a0976b 0x2340c7463580ca 0x2ee606181f4976f 0x158c5ddc5050905) (w 0x53c0c64bbd8aca 0x2194322886c977f 0x62402a818e9783 0x84c2d786069787)))))))) (q (q (q (q (q (q (q (w 0x56c0b08770978b 0x4b409b86e0978f 0x2f263a684b311c2 0x125a27ac4f509f5) (w 0xc4c15044fb88ea 0x14ec3474bcb86f6 0x79c0f681c8979b 0x160c2d2860283cf)) (q (w 0xef457e8428979f 0x2f4e29d861497a3 0x2f5612e825f06e5 0x1e825ebc1390aad) (w 0x144c2a0848f00f6 0x2f5a224c4490896 0x236a5ecc44d0896 0x1b345edc8df0d36))) (q (q (w 0x274a5efc61117bb 0x6744044be18126 0x4340bc4be38fd2 0x2f9e112817897cb) (w 0x1b125f4c0fd088d 0x48c5f44beb8cfa 0x1b2c34d88de97d3 0xd5c227844d0d32)) (q (w 0x19044674bed90f6 0x1a6c46f86bf0cea 0x232c227844d0d32 0x2fb443d835717df) (w 0x22fa5f8c57d11b6 0x16bc5194bf38c92 0x2fc65f8889297eb 0x153a5fbcbd91185)))) (q (q (q (w 0x20225fcc12508b6 0x1b0c54b840f0262 0x1fa25fdc69b11be 0x2ff61ab8365076e) (w 0xf5c16f82cd0eb9 0xd8c21483dd07c2 0x20bc1db821f084a 0x2ffe1ab84b111a6)) (q (w 0x2f8a600c6491195 0x2f8a601c213043e 0x184a5f1c20f0436 0x14ec45f4c058a82) (w 0x237c34d8698980f 0x113c226860d0d92 0x15f45f74c0986ae 0x237c364889306ae))) (q (q (w 0x11341ab86990d36 0x21ec46d8893089e 0x1c740698b489817 0x2bec0be81db077a) (w 0x12ac21384251642 0xf7c00488d3105e 0x253a5a4c1310416 0x25824a7c44d0896)) (q (w 0x2f4421285c907ba 0xefc30189cf15fe 0x20240ce87e90b1a 0x20bc2558bd91692) (w 0x300c0c884b111a6 0x25861ef89468b93 0x158c09481531012 0x2a2606c57d10f6))))) (q (q (q (q (w 0x10a41ee80a981b6 0x6e457f8bd1084a 0x1fa42c683bf0c12 0x230c4a78809033a) (w 0x300c2e487c5181a 0x22a446d8c0b118e 0x14469882f17e2 0x36e0c88893094a)) (q (w 0x6e45e880a90851 0x163410f83bf0c12 0x129400288d3105e 0x18cc59288ce8153) (w 0x113c255844b0ce6 0x6e6393878511be 0xf54469882f17a2 0x12961eb83e107ba))) (q (q (w 0x1e842e4c08d030d 0x129611684a5044e 0xcc416d80c30f41 0x6e446a883305ba) (w 0x12942fd86a90852 0x8b40cc81fd088e 0x1a6405487e90336 0x4a41b783710b46)) (q (w 0x113422585570aa6 0x64422788d3105e 0xf5c1f083dd07aa 0xeec0da44a597d2) (w 0x1bcc1668115014e 0x1a645ff86a50eba 0x1134225855706de 0x3400288d3105e)))) (q (q (q (w 0xf841ee84b1089e 0xcc40dc40a787ae 0x18da08ac8d3105e 0xdbe33f81b988e2) (w 0x236a258c5c9088d 0x19d435f44a5894a 0x113422589e28b93 0x2bf417f89da8c67)) (q (w 0xd9434f821f0bf6 0x279434c84250846 0x20bc22683570772 0x113c006800511a6) (w 0x218432688be8ce7 0x1e840cc84b08d4b 0x80410f82270fd2 0x19cc43d44b197d2))) (q (q (w 0x112c25288db0aa6 0x22a44498173089a 0x1aa64a78808894b 0x1fa2252c893094a) (w 0x3c438e81bd0756 0x2fc04c86f101da 0x181c28980d70f42 0x24469882f0956)) (q (w 0x2f421282e10652 0x109c0c881df0606 0xdca06bc21307be 0x1bc438e835d0556) (w 0x35c4308333017e 0x109c0ef82e10606 0x234c41784ab084a 0x84c1ef81910012)))))) (q (q (q (q (q (w 0x236c1dc887a817f 0x202410983df084a 0x1c8206bc8a9118e 0x251c1d481450dfe) (w 0x3400488d3105e 0x11341cd8ae88013 0x2443d40ed889e 0xb840e9817315a2)) (q (w 0x237a004c425084e 0x230c00481459296 0x6f60a984b08013 0x6f400483e10289) (w 0x230c45488c701ae 0x11341ab86988013 0x129400440d7889e 0x82004c893118e))) (q (q (w 0x115c60484470ba2 0x2fcc46a853b08b6 0x153c43d88db1196 0x8e40d4414597d2) (w 0x148c30741bd848a 0x252443d41df8ba2 0x8e4155c80907be 0x155a181c1451186)) (q (w 0x61a1cdc44d0896 0xeae5f4854f006e 0x24c252c64d10c1 0xe6c09483aa8957) (w 0x22a40a288c30606 0xeae06d88930012 0x27c258cbf31195 0x3f40c38189071a)))) (q (q (q (w 0xe6c09483ab088e 0x2418181451186 0x3f644980db1152 0x51633d85d70d89) (w 0x6a40d580210746 0x8400b84468607 0x135c378c5290757 0x166c18146ff91aa)) (q (w 0x235436489ad0b32 0x1d7606b887a8607 0x2ba646d89db8d36 0x1bfc1818afd91be) (w 0x224c06d800901fa 0x3f632588608013 0x6ac181c2370311 0x1bfe50a86028357))) (q (q (w 0x230c5f8c5af0c05 0x80412888c70dfe 0x69440485810312 0x6220d5c0ff0356) (w 0x6ae07f81ab0486 0x63c04a84ab117d 0x90c11b81a88957 0x6ac22384ab0dff)) (q (w 0x36e06d800917d2 0x21840d5c64b1195 0x2406d838b0957 0x2ffe1a8897281b7) (w 0x62a601c38b0605 0x21841c58c09813e 0x232c223864b01fe 0x153c60088bf08b6))))) (q (q (q (q (w 0x174c5ef4be997d2 0x36c5f4800897bf 0x36e29a86f08013 0x1b12378c6411195) (w 0x5a25f4c67b0bd2 0x2bd44b680ff03da 0x192432088bf119e 0x1f145ec88c30012)) (q (w 0x2646588930012 0x1e841a8824701e1 0x354034851310c2 0x5f43038287017a) (w 0x4c41068b2f03ba 0x1b2c5fd85a316c2 0x301a05ec69b11be 0x14ac30a41698892))) (q (q (w 0x158c282856483bb 0x112611a89cc850f 0x3ca4e6c35715bd 0x11ec49f4c0786a6) (w 0x302e06a817c927f 0x264a606c2130c05 0x235406d4c0f88ea 0x30462cd861081b7)) (q (w 0x156a609c69b12e9 0x174c40488c3027e 0x168c226844b0bb6 0x305e60988de982b) (w 0x156a60ac5a3182a 0x156e226844b0272 0x202460cc3f31399 0x168c2ad88c30baa)))) (q (q (q (w 0x306e11e86148ab7 0x30762af80630ac5 0x2d8260fc47d0ac1 0xd5c5be8c219826) (w 0x53c0fe4c238b46 0x5f2612c019037a 0xd4c3464c2780f6 0x30ae1ab83649853)) (q (w 0x30b6043838b0581 0x16341e2821d036d 0x48443d87a10fd2 0x7f40c380c10206) (w 0x4a42d1840f046e 0x253c1cd85531012 0x1f14044844d0896 0x18cc46f88db17b2))) (q (q (w 0x6de25881911152 0x10a421383bf014d 0xecc05440a797b2 0x29c19688db0b1a) (w 0x80411687a10fd2 0x253c40481870892 0x2f643e2839b0252 0x4845fe887a814f)) (q (w 0x2f643e280a70206 0x240db84b10322 0x2f5c3e240a79126 0x112c25880a70112) (w 0x29e4498009089a 0x307443d8c2311b5 0x1f1405388c30012 0x1ca419b40a99126))))))) (q (q (q (q (q (q (w 0x1a641ab887a836f 0x236c36588df0d36 0x2ff6454844f089a 0x2ff2611c69306e9) (w 0x233a054c8930152 0x11dc23f88bf0c8a 0x230c05481570aca 0x264a053c009014e)) (q (w 0x26240d440a988ee 0x158c02c857d0dfe 0x55c00c894b0aca 0x168c05f46ff95fa) (w 0x237c4a585631012 0x1bfc454815715d2 0x1a9205fc8930012 0x236a352c089010e))) (q (q (w 0x1fa41ab8365078a 0x61c081812110f6 0x1bc446746ff829e 0x1bfc0f186c50cea) (w 0x168c4f188df0d4a 0x1a96226844b0aa6 0x1aa237fc3511859 0x2405f88c30d4a)) (q (w 0x180a05fc0a71126 0x19d446746a5841a 0x6a41ea80bd0d82 0x237c5b085e7139a) (w 0x2f642be869b1186 0x236c1ab8bef01ae 0x1f1400c819110f6 0x2f642b188c2817b)))) (q (q (q (w 0x26262d18c208d53 0x202446181630d52 0x22a446d8b4917b2 0x2fc3e28009017a) (w 0x29e4498191014e 0x11342258bab0c21 0x15f42ea81a8817b 0x1e845f18424817f)) (q (w 0x1fa430783bf0a82 0xf84404819d0472 0x15ec2be88db152a 0x15f436486108d53) (w 0x24ac3f44ae98af6 0x2ba411c82451012 0x1aa446f887b0772 0x15f460e88c311b6))) (q (q (w 0x2ba610b84248d53 0x1f145ec8c1d1185 0x159a354c57d0d52 0x175460e4afd8baa) (w 0x230c5a488091757 0x15825a4c19117b2 0x2f8e0ab8477182a 0x17c06489930039)) (q (w 0x6a40d683a3184a 0x305404488d50242 0xe8e5a487c50032 0xe8c0c3814f0555) (w 0x6f40448be31186 0x6446d8b490f8a 0x2405388c70d52 0xe6c46142ab9126))))) (q (q (q (q (w 0x2f8e09481570747 0x48443d8aa51855 0x12925fec1870206 0x2f8c5fe84a5810e) (w 0x2d243e28019037a 0x236c35482ab117e 0x29c46388930012 0xe2c5f1818c837b)) (q (w 0x944252864d10c2 0xd5c1e283648557 0x48443d87e9094b 0x15f44d846a98206) (w 0x184429788c09363 0x6a42cd8b499272 0x297446f86cd1362 0x55c0a788c31012))) (q (q (w 0x6446a86a9030e 0xaac45f808904a2 0x1aa63668b488557 0x6a44d8c6cf1361) (w 0x231c0de88a90032 0x2fda5a4c009014e 0x1f145a481ed0ace 0x231c0de88a90556)) (q (w 0x224c00488db014e 0x15ec367895c83db 0x8fc0b681a9017e 0x22a4155801903da) (w 0x29c46388db037a 0x2fda0f6c8930012 0x2fc2b349a7934e 0x269c0d48bd91186)))) (q (q (q (w 0xaac3e2801903da 0x231c46d81bd1152 0x2fe4498009014e 0x21ea0f6cafd17ed) (w 0x25dc2b088df0ab6 0x1f145ec88c308ee 0x14bc30749778556 0x21ec00e88df0ab6)) (q (w 0x23542cd81df0d52 0x1f140b689b10496 0x2fc4bb824b0556 0x231c46d81bd1152) (w 0x7b40048893014e 0x6f445482ab0f8a 0x2405388c711b6 0x2eac46140bf9126))) (q (q (w 0x5b615587c517b2 0x15ec2be81690c1d 0x94c61387a083bf 0x1fa40d4820303be) (w 0x237a0d4c809117e 0x183c49c85a31266 0x6a412581690b36 0x2fc0b688090262)) (q (w 0x22a415587c50032 0x29c46388db037a 0x184a004c8930012 0x82c21240a78b36) (w 0x236a0b6c3df017f 0x1b3c36488a9182e 0x6a630786170b46 0x202206dc01d01b5)))))) (q (q (q (q (q (w 0x2f5c4a787c50472 0x1fa20dec44d0896 0x77e45488091566 0x20220f6c2510f89) (w 0x94411c88a91566 0xeae00e83aa8557 0x36e29488d501b5 0x23541d5455b89ae)) (q (w 0x1aa60ab8c1e8757 0xe8a49cc5d90c1d 0x6a21d1c1530252 0x108a4bbc5350b3a) (w 0x2df440449a787c2 0x92c11987c51152 0x154c46149b1848a 0x15fc2d185cb15fb))) (q (q (w 0x36c004844d0896 0x26c44bb859b0352 0x36e449887b06ae 0x6a627f85010d89) (w 0x94405e8bdf1185 0xf141b2810d0f8a 0x2f65ed835711b6 0x18442ec85cf0755)) (q (w 0x153c3e284d50472 0xd944048103021a 0x2f445483b71256 0x7b205ec0d706ae) (w 0x23641f988a9139a 0x174c2ea88df1012 0x183410081bd1186 0x2bf205ec0bd0c2e)))) (q (q (q (w 0x113422585a30baa 0x140c0708ba2837b 0xe8c0fb818700a6 0x1f1411c81bd0c1e) (w 0xd944048103021a 0x2f7445483b71256 0x1fa41ab8009017a 0x224c43d80d701b6)) (q (w 0x156c3648614817b 0x4342eb87c50556 0xf1434d836511be 0x164c2cc88db0756) (w 0x36c3f480d7017a 0x2f643d889306ae 0x183a06dc2510c29 0xdd2070c59d0466))) (q (q (w 0x4e40dec35707c2 0xaae2ed8c1a83db 0x111a1d1c2330fd1 0xee41b1455b8236) (w 0x156e091855a91b3 0x14e44bbc0b301e5 0x237c2068b729363 0x2d261ab895095fb)) (q (w 0x2bf452b887b0fd2 0x22a446a8833074e 0x168c5fd4afd9126 0x163410c86af0c06) (w 0x2dce44980bd118e 0x2e416d84030749 0x5e42cf8103039e 0x178c10681310756))))) (q (q (q (q (w 0x23544198b610bba 0x2f446388930012 0x2a5c3ae4ba391be 0x2e8c4b188090262) (w 0x237c4548b730fd2 0x224c46d8bd91186 0x1bd4399475d95fa 0x2a5c06b8117078e)) (q (w 0x2024106813102f2 0x2e8c5a5896305ba 0x1446a88330fd2 0x230c46f88a9001a) (w 0x1d740768afd17b2 0x1644980bd118e 0x1d7400283c510f5 0x13940e7400591b6))) (q (q (w 0x5e43f4868b0206 0xeac2c0858d0a26 0x80430186070262 0x168c5b085dd0bc6) (w 0x103433e8b4b0882 0x2bf400282cf067e 0x2446a883311be 0x231c5ec88c31152)) (q (w 0x276c44988db017a 0x236c5f6889311b6 0x2bca002c8931152 0x452006c8d3105e) (w 0x9bc15d800d0502 0xf541ee832904ce 0x2624212842906c6 0xd5c1dc869b0d3e)))) (q (q (q (w 0x232c46d82a51126 0x5cc210838f044a 0x2df45ec88c301ae 0xd5c00280bd118e) (w 0x16255889310f6 0x1092076c471093d 0x103c45483ab843e 0x53422343c787aa)) (q (w 0x11dc22344e582ae 0x2427285650202 0x22a2399c0050f8a 0x1b2c1ea86738ce6) (w 0x231c2d18bef0d8e 0x19d41ab8005017a 0x1a6c46f8641119e 0x27aa3aec89301ae))) (q (q (w 0x22a43f486cb0b3e 0x252c4048c0d040e 0x180c30088c30a26 0x233c33a875d0aa6) (w 0x113446a844b0c82 0x143e280bd118e 0x35c34d88df0b02 0x19ca3aec8db1126)) (q (w 0x2f446383d5081e 0x232a339c0051126 0x9340ef475d8eba 0x1f144498241046a) (w 0xdc408a41df800a 0xf1c212842907ba 0x1fa445483b3077e 0x77c11682370f42))))))))) (q (q (q (q (q (q (q (q (w 0xe6c00287c50402 0x278c46f894f1012 0x113422580bd118e 0x1d7443d41159126) (w 0xf1e241855e83bf 0x77c2a7845b0e65 0x13944ca844683bf 0x1f140ef81230236)) (q (w 0x77e60088bf000a 0x454116858d0fd1 0x4a42d1867303f2 0x253c1cd85531012) (w 0x230c06b869b11be 0x112c46d887b03be 0x2f44638009089a 0x1600287c51126))) (q (q (w 0xe02004c1230315 0x128205ec2950712 0x2240c641158a76 0x259c40441df82aa) (w 0x142d685af11be 0x1396226844b0aa6 0x139407ec38901f9 0x12272c8cb000a)) (q (w 0x27c18c40fd81fa 0x2d144b6855b0316 0x232c07e800502b2 0x232c5f984e51186) (w 0xc66204837a81fb 0x192c467829510c1 0x1282272c0050c82 0x218429d855b813e)))) (q (q (q (w 0x232c324864b117e 0x154a07ec0fd118e 0x19ce226844b0b5e 0x1446584e50701) (w 0x13941c484aa89cb 0x116c25844ab800a 0x20cc00284ab10fa 0x174c35f40fd81fa)) (q (w 0x6860d081008957 0xafa258c41b0705 0xee421244e5812e 0x12d42948b708e67) (w 0x25141bb475d8d92 0x20ce19c897e8f43 0x128428380590909 0x15b42594893892e))) (q (q (w 0xfc44c3494f89a6 0x84c3ca497f87d6 0x8944ec4989844e 0x7401087c693b3) (w 0x28c24edc7d5002e 0x25141ba4a3181f6 0xe7c16d4a978272 0x2bf61018be495e7)) (q (w 0x1ab401686e1129d 0x2d2e1b186af06ca 0x262a428c85106c9 0xf144e44b61829e) (w 0x1aba5b8c69b1393 0x8443034b738786 0x1ac25d1c51f16fb 0x2eae1e1836305ce))))) (q (q (q (q (w 0x5041bb80510aad 0x96c12f88d897b7 0x1ff44a0882697bb 0x208a5efc15302b2) (w 0xf9c4dd4be397ba 0x1541604be58b82 0x2e2e2028b8a97db 0x2fbe0aa814b0ed9)) (q (w 0x2fce2d682230c0d 0x10925f2c13317c9 0x168c2aa4bf7840a 0x2ff629d868897f7) (w 0x3c2600c647108d 0x1552606c541049e 0x1e40bf497192e2 0x74010876c982b))) (q (q (w 0x168c57a4c17802e 0x307e326881e9837 0x1ad2610c2510885 0x1ab2612c69b0b5a) (w 0x147c3044c2d8cca 0x30c610a817e985f 0x4841b483c50fb9 0x208c12d825f0206)) (q (w 0x207c1c58a3886d3 0x20ac3ee82430c96 0xda441183b9078a 0x97c4218363106e) (w 0x26e2619c82304b6 0x21c0c249b98812 0x24c0c74c3582aa 0x97c12e8376986f)))) (q (q (q (w 0x30e409481889873 0x307a61cc82b0486 0x30e64158c390716 0x207a60fc9b5183d) (w 0x307c5f7864d186e 0xe1c1218645108e 0x1f7461c88271056 0x30cc5ee8363078a)) (q (w 0x97c411825b06d2 0x167c2cb8c1686d3 0x5d42ac4bdd909a 0x271424988aa97df) (w 0x192c423881f052a 0x124e2a788430c82 0x18fe23886770c7d 0x192c423881f052a))) (q (q (w 0x124c5ee88430c82 0x1f740818be31056 0x96c12f8367021a 0xda43dc88371046) (w 0x2f7632488428927 0x192c42144938926 0xe1460fc81f182f 0x124e5f1882b0926)) (q (w 0x124c413813906ed 0x97c12e83690f72 0x124e1068bf086d3 0x1f72619c2770585) (w 0x90c41f87fd176a 0xd9a61cc251046e 0x30ee411825b04be 0x185a61ec09f030d)))))) (q (q (q (q (q (w 0x8943014c3f89fe 0x1a444f14c418b5a 0x214a621cb1d09d6 0xe2c61b436986d2) (w 0x31160a6896c986f 0x2b92623cbe310a5 0x260c0e8854f0a6a 0x20ac125859b0c2e)) (q (w 0xf143ee83a7188e 0x214c12f825b06c6 0x137c2a74ae59046 0x2f5441344df83a2) (w 0x110422283d5070a 0x3126623882b06a2 0x209c498838516a5 0x8c43fe86d50b6a))) (q (q (w 0x305c40f83511892 0xe9c623882b04ba 0x96c1b183c50fba 0x214c4118ae5107e) (w 0x25b441b46d584be 0x207c323864d108e 0x1ee461c8bdf1892 0x40c572883f0daa)) (q (w 0x97c1b18c3b074e 0x208c1b4883b04b6 0x1b56623882b10a6 0x31245d68c01103d) (w 0xd8c1ea83a70882 0x213412c825f17aa 0x311c415882304b6 0xdfa12cc6d510ae)))) (q (q (q (w 0x207e1c3840902b2 0x311c4158259104e 0xda441d86d510ae 0x1f741e2836284b3) (w 0x96c12f82590486 0x311c41588531046 0x211c320884284b3 0x215c3608675109b)) (q (w 0x2cbc4134ae58daa 0x97420784090ffa 0x9643dc8ae504be 0x311c41586d510ae) (w 0x169c3a58b5a84b3 0xda4425882f0016 0x271404b876c8017 0x211c4b6829502be))) (q (q (w 0x20dc5a288430c82 0x2f741b4883b070a 0x208c0868c3a8dab 0x20be36782588edb) (w 0x1b54413825b1309 0x25b442648439046 0x2a1b4c3691076 0x160430186090a32)) (q (w 0xe9c1b4883709be 0x8c434d869906c6 0x1db40ba87dd10a6 0x4a43fe8c030f72) (w 0x9745ea837707e6 0x209c130825b04be 0x20bc41f88230daa 0x20aa005c8430206))))) (q (q (q (q (w 0x20aa005c00b188e 0x9644298be30d96 0x2e60f800b10ae 0x1d4207ec0fd0f89) (w 0x113c3ad4259889e 0x976227861a84b7 0x2a9a02dc1f100b5 0xd54580425f8d92)) (q (w 0xda65ec80fc84c3 0x30d2227c653129d 0x83c596461b8712 0x5a60b480fc8dab) (w 0xc5a3a8c4c10eb9 0x444644317897e 0x1d7625a8b568eb7 0x17be2f784bf0be5))) (q (q (w 0x2d422f9c08b0eb5 0x192c486475b8976 0x3ec2b2476d8c8e 0x1f165408bc08f73) (w 0x1f652a807d0f91 0x30123eec27106cd 0x1d5c3bd47fd8d92 0x208e29e86168eaf)) (q (w 0x209e2a2812d0aad 0x2c19b800d0e59 0x1cb609c817a801b 0x1552415c9111645) (w 0x92c30b482f825a 0x20de367853b0b36 0x20ee0438293057d 0x20fe0ab814d0f11)))) (q (q (q (w 0x171a421c64b10e9 0x248c3b4c7230ed2 0x11942ab484791be 0x4ec1af83769097) (w 0x214e128818e909b 0x215e2da85af11fd 0x215c40785ad1039 0x23262c686b090af)) (q (w 0x246a4a7c6451231 0x16343d84a558c8a 0x19244804aa78f26 0x1faa580c8e515cb) (w 0x1f6a591c14f0292 0x1e4a596c795043a 0x2cb659682070422 0x184a5a8cc3f0c21))) (q (q (w 0x18025a9c5350b3a 0x1d3a5abc56f0aea 0x8845c445758aea 0x292620e8a489713) (w 0x72c19082f715e5 0xc860fc89810392 0x260602a80590ac1 0x25c2528c47514a1)) (q (w 0x1552579c1330b82 0x1ada2dcc1330b72 0x1d1c2364bc19846 0x16dc2de898697ab) (w 0x82c0be4bd98016 0x180a5efc13317bb 0x27ca265c6070996 0x2c52d49f38016))))))) (q (q (q (q (q (q (w 0x218e005886294b7 0x1b5a369c00b0da5 0x2c37046d78016 0x1b6600586d88dc3) (w 0x1c9236fc00b0dbd 0x2c39347258016 0x1c8600587208e4f 0x1c7236ec00b0db9)) (q (w 0x2c166471d8016 0x238600588e0859b 0x2d1a380c00b0e01 0x2c4c34b478016) (w 0x2c7e0058b1e930f 0x2b8a007c00b001d 0x2c55e4ae38016 0x2e0e0058b82957b))) (q (q (w 0x25fa5e4c00b1791 0x2c428497f8016 0x2e0058b4a90a3 0x2fa5a5c515130d) (w 0x1c6c14640bf87ce 0x190444f4be38dbe 0x15e42f84c01913a 0xf9c10984248be3)) (q (w 0x301636f87249807 0x305e3a98331130d 0x307e47a826d10cd 0x1b9261ac2cf04fd) (w 0x1c42372c0810da6 0x1faa61cc2750dbe 0x241c0108017003a 0x30fe37084b29877)))) (q (q (q (w 0x1102623c21f16c9 0x25243db4c49848e 0xf54204840f0f82 0xa241f889e49897) (w 0x313e0af8562989b 0x7960e781e503a1 0x314616080350575 0x1642629c2510c2d)) (q (w 0x30e23b0c71f0ec2 0x30e61b18365005a 0x1a4c34d8365111d 0x118c2a94c558d5e) (w 0x1b5c0a14c578b7a 0x16ac2d2874c8287 0x316e20c86c698b3 0x317622d81230a9d))) (q (q (w 0x116c2a780330931 0xd5c09c837498bf 0x1704099855498c3 0x192c1a8887098c7) (w 0x197429d868498cb 0x118431d4c678cb6 0x18e4032863698d3 0x5641c04c6b8cba)) (q (w 0x63407d818e98db 0x31c632288ec98df 0x1cfa639c20902f9 0x48c429473f8236) (w 0x31de129861698eb 0x18da63cc1390f41 0x4e42ac4c7b8cba 0x2f563708bd498fb))))) (q (q (q (q (w 0x281263fc69b0d55 0x20aa502c38308c2 0x12ec26084c518ca 0xddc34b8bd68977) (w 0x11844518139098b 0x18e431b8281052a 0x319632e8b1911f6 0x1552640c5450d31)) (q (w 0x46c0c54c838276 0x166c3074c85829a 0x1b1c20d8818990f 0x322632e85a30b5e) (w 0x21c4645c64b1221 0x16b409c89fa991b 0x323e1d3842893f7 0x2ada648c213084d))) (q (q (w 0x28041b94ab78cba 0x324e4f2888a9403 0x2b3609c8acd17ad 0xca421183b91241) (w 0x249264ac4bb1172 0x19741ea83e10d8e 0x325c64a888a992f 0x228a64ac4bb1172)) (q (w 0x323464a8c97956e 0x19740328638992b 0x20641ef8c9080cb 0xca42e985e7120e) (w 0x324625d88b9192a 0x324449283e11401 0x32542d184bb1172 0x325c32e86390502)))) (q (q (q (w 0x323426080650902 0x12ee091873e80cb 0x1f543d081290316 0xac447d85a318ca) (w 0x11d423c8281055e 0x19455b88a3192a 0x197431c8c8d18f6 0x1cfe0a8837a80cb)) (q (w 0x1b1e49285e70d8d 0x244403286411231 0xf84363881880cb 0x1b1e32e83d507be) (w 0x12aa646c6411221 0xe40e544ab8cba 0x4a41c14039839a 0x8942134c9187aa))) (q (q (w 0x325e3878720992b 0xac602b82b10541 0x1a1a633c6c918cd 0x326632e865b00ca) (w 0x1b8a64dc69b0d59 0x2adc31c88a30502 0x160c52d4c9d8cba 0x32862d68600993f)) (q (w 0x1cfa651c1210311 0x9b41b1473f87aa 0x19743658686994b 0x2e0a653c0650cb6) (w 0x1c82654c10f020e 0x2fcc3d74cab957a 0x144c23a853f11f6 0x31f62d68c7c97e7)))))) (q (q (q (q (q (w 0x32b647686491221 0x1943448c7b17e6 0x329c492865b0cba 0x3e4095817897e7) (w 0x244430c86990e96 0x160c2c485ad16b6 0x1ebc11186090c0e 0x1a6c46a86510a7e)) (q (w 0x197403286890a26 0x222c1ab8c710cb6 0x2fcc48c8ca7124a 0x23ec57b88188c33) (w 0x181c2d185ad0b6a 0x144c29f87af0446 0x196c32e80650d12 0x206632688708ca3))) (q (q (w 0x1944476894f156e 0x329c49286191146 0x22e449086cf120e 0x19460838c3e8c33) (w 0x1ad246ac35906c5 0x3262488c5b10cda 0x324a30cc7d50c32 0x228c24082810d8e)) (q (w 0x2adc31b8c6b0c72 0x206424384c10cba 0x1b1e30c86451232 0x1dda40cc59b07a5) (w 0x319448c48a38dba 0x181a490c8ed191a 0x23ec14f85131912 0x2c6c63586390d12)))) (q (q (q (w 0x89436886471232 0x196c16c865d0bee 0x21c4476842100ca 0x56c510429f9242) (w 0xa7c5fe890685b3 0x196c32e86c711da 0x1a1c30c87d500ca 0xa7e032865b0cba)) (q (w 0x1b6230cc53d0c1d 0x1b82363c721050a 0x1ab23eac12d026e 0x1cca490c69f0762) (w 0x16344ff494f844a 0x2c6e1c2844293ff 0x4e402580490989 0xa3438e871497e7))) (q (q (w 0xf941ed872498cb 0x2c6e2038b1a98e3 0xde263dc663130d 0xf40e84c898502) (w 0x1a2e2a0868a9927 0x1934476cbfd11d9 0x241c032865b0cba 0x197432288ec97fb)) (q (w 0x23b648380650cb6 0x19432d865d14e9 0x327448c4a75920e 0x222c5fe887111da) (w 0x1202445ca751172 0x241c260855118ce 0x222c492863718d6 0x23b632e88ed1232))))) (q (q (q (q (w 0x23b447d86c90955 0x12ae483888b124a 0x44a445c4ef130d 0x1202476c7210dea) (w 0x2c5a47dc63718d6 0x241e032865b0cba 0x16bc09f89451129 0x29d62c48b62924b)) (q (w 0x1b6258bc5a50965 0xf5c3904b638282 0x319e379811297fb 0x197447d4c998da6) (w 0xa9c1b144c18982 0x261a153c42313ca 0x12ec14f48fb8a2e 0x32761218ca28977))) (q (q (w 0x160424884bb0a9d 0x89c304863718d6 0x1a2448385130f5e 0x2464032865b0cba) (w 0x246426084ab191a 0x8dc0b84491991a 0x12ec0098a390316 0x27c4d982c304fe)) (q (w 0x246455b806505aa 0x124445c838b191a 0x32b414f8c8b10e2 0x19458c8cac80cb) (w 0x19632e8c8d1232 0x5c6036813702f5 0x1f54370846b0aad 0xb562b88698853f)))) (q (q (q (w 0x154c248c4f316dd 0x1b2436244ab8b7a 0x198c35644bb8836 0x15c61ea8a908983) (w 0x1ab232dc73507f5 0x18b434c465d8d3e 0x8c412588108c5b 0x21c631883788f5f)) (q (w 0x22e61da826f06d5 0x125a260c3bd0981 0xe1c18c49078a76 0xe1c204837e8633) (w 0x26ce14e863c9233 0xffc202826505b5 0x2ade032837f0702 0x195e32c86570d31))) (q (q (w 0x2c663298c7f123d 0x12ca56bc6a315ad 0x3040334c6b8d42 0x1a8c1ca86b89917) (w 0x329e1c38188991b 0x1c8246ac3b111a9 0x1aaa656c3d907c6 0x2e40e84caf8d26)) (q (w 0x9a41e0836a9963 0x32d633a86c09967 0x2b1265bc4090d85 0x1942014ac58276) (w 0xb6e03282da8807 0x100226dc06509b5 0x1944f6440180ca 0x1b6e03286da93db)))))))) (q (q (q (q (q (q (q (w 0x27aa52bc06514ad 0x19453049eb80ca 0x29960328a6494c3 0x5ba20cc0650831) (w 0x194466416f80ca 0x5e0328016919b 0xd2253bc06514ed 0x19400e434980ca)) (q (w 0x860328020803b 0x2d32460c0651181 0x1945b34b4d80ca 0x2eb60328bac96cf) (w 0x2cda4f3c06513cd 0x1944194b3780ca 0xc8603283209067 0x50a032c06518b5))) (q (q (w 0x1eda0a1c0fd01ee 0x316e4ac87cd047e 0xdea65cc0171061 0xf743924cbb82c2) (w 0x1cc636e8730997b 0x25fc4c383e90ed1 0x32fe01087868ed3 0x2f6a58dc3511635)) (q (w 0x2ffc4014cc186ae 0x1fc411f87da97ff 0x19f452b47af8f5e 0x1b2c1a886c51606) (w 0x7465c4cc3881e 0xd0c2014cc58042 0xa8a663c43f088a 0x129c2e34cc9810e)))) (q (q (q (w 0x843b844a78946 0x8dc4be45c7802e 0x10fc1ff883292fb 0x107416d4ccb888a) (w 0x33361dc86b0883b 0x27aa667c69306c5 0x7465f4cd18cea 0xb7c2114cbf802e)) (q (w 0x1c92669c3631872 0x1f8266ac3a9076a 0x333c3574cd7877e 0x93c2a08c0699b3) (w 0x8b411a8792980f 0x1f6c120879499b7 0x263c3f04cdb99b6 0x337604a8770931f))) (q (q (w 0xe0266fc3530581 0x3a2523c265148e 0x1ac0be4ce18186 0xcec1a382da99c7) (w 0x4cc57e4ce5857a 0x25f4116880699cf 0x33ae0cd82da99d3 0x33b6119824b100d)) (q (w 0x2012677c70b04e9 0x104416d4cf1847e 0x6641904411882e 0x33ce36485c88643) (w 0x33d61da826f06c5 0xb6a2e3c01d0b8d 0xc1c1464cf787fe 0x33ee4268ac519f3))))) (q (q (q (q (w 0x226a67ec29506f9 0x224c5424cf199e2 0x5241904cff86a2 0x34061a184008643) (w 0xc8267bc40519ed 0xb9c1b14321803e 0x341629486129a07 0x108a4f3c6cf13cd)) (q (w 0x91461e4aef95de 0x298419c8a569a0f 0x8e40c44d099996 0xba43984d0b82a2) (w 0xdf41ea8a9a8e63 0x343e67b899a9a1b 0x337a688c22d0c35 0x19e431c4cdf813a))) (q (q (w 0x30be1138c2e9a27 0x1e3268ac13902f1 0x21c3c44d178292 0x1dcc0a488129a33) (w 0x34760cc81fa9a37 0x20c268fc2230f65 0xbc42224d218292 0x820b7c23f02de)) (q (w 0x1ada2cec5950b3a 0x1245f14d238616 0xf2c33e86da9a4b 0xf945774d2794ae) (w 0x34a6037817a95df 0x127425084fd0909 0x34b6335863a9a57 0x1e2268bc14f1a2d)))) (q (q (q (w 0xdda697c14f0292 0xc1c5714d318502 0x34d66308d3386ee 0x27ba451c8a30cc9) (w 0x105c1c149ef882a 0x34de29a8616882f 0x5e269cc5310d1d 0x6740e44d3b8416)) (q (w 0x34fe52b8cc69a7b 0x35061218a570889 0x316269fc2431a7d 0xce42214d438e2e) (w 0x34fe1218d3f081a 0x30fe2358469187d 0x34b26a2c28b1809 0x3140784d2d88c2))) (q (q (w 0x325e64b82749a8f 0x1f5265ec3d71979 0x10441c14d4980e2 0x3536015836a9a97) (w 0x10fa69dc1331a75 0x340611889ed1a02 0x27c2240c05f0901 0x88c60a4d4f8446)) (q (w 0x354611f8800982b 0x24026a9c6770d19 0x355e4348d558c96 0x20ce4d288330581) (w 0x2692421c8431229 0x1f3a4d2c839013e 0x192c42d4d598c96 0x18ea6aec8851ab7)))))) (q (q (q (q (q (w 0x1540514d5f88e2 0x743ba4d6198a2 0x354a6b1c021002e 0xd045254d538a4a) (w 0x68e0d1857e9497 0x33120dcc6770371 0xa046964d658a4a 0x105620a841c9acf)) (q (w 0x181a20ec41106fd 0x17a46b14d698a2e 0x17842e34d6b8bc2 0x1b6036817c9adb) (w 0x105a6b7c359130d 0x9a41b144178536 0xac618982b084d3 0x345a674c1b119d1))) (q (q (w 0xe2441d4d1782a2 0x29262f48a489077 0x301a40cc2331031 0x150c2dc4c078132) (w 0x2f562258bd48b73 0x279a665c3851995 0x1b2c4dc49e78496 0x34261c28d089373)) (q (w 0x5ba69fc38b1a7d 0x112c61f416f84c6 0x2ffe1c58bfe987f 0x349a67dc00719f5) (w 0x2c3c4f94d278d96 0x26e61c289b893e7 0x5fa190c1190641 0x5a6b8c22100f6)))) (q (q (q (w 0x5e26b9c52f0a46 0x6740fc4d75842e 0x35e613583669aef 0x32e25d3cba7031d) (w 0x32e62e688c10042 0x213c4324d7b8bae 0x200432588129afb 0x36065c2886a9aff)) (q (w 0x35643de4d838eda 0x2dee4278b7a9b0b 0x278c5008d670d75 0x148c49c4a018b5a) (w 0x2454320891c8a47 0x221432088869273 0x36264bc89029b0f 0x362e4f184610c79))) (q (q (w 0x1f426c6c1610f11 0x1fca6c7c7cf0c82 0x19044244d918c82 0x19044744d93908a) (w 0x19144864d958c92 0x21626cbcd9511ce 0xdf26ccc265167a 0x367614a8d9b8832)) (q (w 0x367e16383a91871 0x181a690c14f1a41 0x4b40bc4da18912 0xdac13888509b47) (w 0x4dc2aa48b99172 0x369e63884249b4b 0x1a32530c24714c1 0xfc2a74da98cf2))))) (q (q (q (q (w 0x36b613283809b57 0x1072621cc430c0d 0x4940e84dad9b5a 0x3140fe4daf815a) (w 0x7f427f80f09b63 0xb341fe4db3818a 0x36d618a82da87fb 0x85c6ba8c910849)) (q (w 0x281431d4c91876e 0x24dc35a83d50cd6 0x28162d68d8b0d22 0x15da6bac4531155) (w 0x15de2db85430d42 0xebe1d783c10e49 0xd921e0c2951409 0x34b44b846a186b2))) (q (q (w 0x31a45664d2d8ab2 0x322409c8bc10cd6 0x15145f14bc18272 0x151432b871c9913) (w 0xe541468be30e2a 0xc1c0158bf305ca 0x31841bb872d1856 0xdb40028357130a)) (q (w 0x359c4b842e58272 0x359e63e87a10caf 0x285a6c5c11d1061 0xfc46444a17823a) (w 0x1454b87a10aaa 0x10a2644c13906da 0x36de1da836b05be 0x359e2d681391acd)))) (q (q (q (w 0x13fc1938ceb03f5 0x2746a34ceb8a02 0x16b449b8a009a8f 0x36e602885589403) (w 0x1f9a6ddc14106ee 0x11342a94ced99da 0x13cc595444b8896 0x13ce2ac897111c2)) (q (w 0x24da036c13700d9 0x13cc4b88555061e 0x1e846dc8c8889e7 0x8846134b2b8272) (w 0x10941ed8b1e9913 0x2fcc5f14db98852 0x33041838be29b7b 0x34c61ab8d309983))) (q (q (w 0x17b625a84b90bd9 0x16dc6dfc5430aa9 0x326607e8c989b83 0x1552641c5451905) (w 0x50e64c81430a8a 0x370e1f8828313c9 0x37161c4814b1369 0x726e3c0c101d5)) (q (w 0x2b4a280c4d50a02 0x1c9c59d4ad38282 0x42408886de9677 0x11c424e43af875e) (w 0x372e1ab8ca49b93 0x31926e6c26f1705 0x18ac2ac4dcf87de 0x19044874dd18f42))))))) (q (q (q (q (q (q (w 0xe2c1a882ba9ba7 0x27126eac26504c6 0x23c26ebc38b013e 0x27540fe4dd98c8a) (w 0x27560618db303ea 0x22726d9c6491165 0x19044594ddb8c82 0xb3c169841e9bbb)) (q (w 0x4fc09c87b6883f 0x37862e685c89bbf 0x309a6f1c40f17d1 0x19243e44c27842a) (w 0x3ec0934de58f9e 0x37a6297860c9bcf 0x1852585c3851615 0x1c926f5c5290bb2))) (q (q (w 0x162c3044ded87d6 0xcac213458b8a32 0xfcc09f89ba9bdf 0x37c61098bf09377) (w 0x30ea6f7c3e51bdd 0x191c4434df388ae 0xd061a082da9beb 0x12826fbcc831931)) (q (w 0x5445474df98136 0x26ee2e089ba951f 0x42c0bf80270369 0x2440428770804f) (w 0x1d43ea410b845e 0x1d603a8a129bf7 0x10a26fecb0f1245 0x19c2197c3bb065e)))) (q (q (q (w 0x24dc1ddc6b5061e 0x4842a746b58d22 0x14cc29385c6926f 0x37fe14e80668a67) (w 0x1aea046c08d0ee9 0xb464c4e0187ea 0x381632288149c07 0x381e2a7887d0315)) (q (w 0x1c7209dc13b16c5 0x149c0764b6387ae 0x43c08386e081db 0x181c24485588a4f) (w 0x1c6e3a2871a8913 0x28023a2c15b1b19 0x36f40be4d8d87c2 0x37766ee88b49b7b))) (q (q (w 0x22d4704c6451159 0x32460868c909c17 0x21fa6eccdd91239 0x1f22706c8870c8a) (w 0x1b72707c7d10c8a 0x9d438586d311a6 0xc041ac835b026e 0xd940bc8db706d6)) (q (w 0xedc0868429084a 0x35366a6817e9c23 0x38461db810d1c22 0x20ce41983ff06f9) (w 0x125a6a8cd5110bd 0xe0a709c4a100b2 0xedc5fb4e1582c2 0x346608d8d1897ef))))) (q (q (q (q (w 0x5a70bca71031a 0x156270cc5250a62 0x20ba70dc13708d6 0x92430c482f8a8a) (w 0x384610b8e108c33 0x63c0c681231385 0x229c1c48099049e 0x367e1ac8d9e849f)) (q (w 0xe9270ec5d9014d 0xa7470a43ff87fe 0x211432488389c2b 0x326607b8c989c3f) (w 0x388635183eb0d71 0x9c438e83a906c5 0x33d41468be30e2a 0x279456283750282))) (q (q (w 0x2e3c47c428d86ae 0x2284491891711d6 0x1b2c65a4b8f90de 0x1af431d4e238812) (w 0x19245c745698ad2 0x2235ec90f0c96 0x25c6194009812a 0x1af66e986bc971f)) (q (w 0x30ce4448b95116d 0x4941258c930a9d 0xe9c44483c50fee 0x205c3b783e7116e) (w 0x158c2c0816502ce 0x194c3568b190d6e 0x313c48f86550cb2 0x75c0ec81789633)))) (q (q (q (w 0x23e458c86bc83b3 0x168c5874b199142 0x285258cc6bd1632 0x37f42da881702ca) (w 0x1af458c89050d66 0x1b1a35ec8a111f2 0x164c30746c78506 0xb464b4a158b9e)) (q (w 0x2c6e3678b1a9633 0xdda649c2270c0d 0x41c08786c7157a 0x30742414c9786ae) (w 0x266e1c2899a9ba7 0x37f6433864711ed 0x157a712c5cd196d 0x2d0c4334e2788de))) (q (q (w 0x314405182c09c53 0x389e2e88e268147 0x31ca5cfc5d1173d 0x2cdc4834e2b80f2) (w 0x74010801708a2 0x7762e881dc9c5b 0x11424fcc59713f1 0x2d22717c16702be)) (q (w 0xa40bc4e31878a 0x2bfc390402982fa 0x26c43f4e3397a2 0x5243cb4e358f36) (w 0x38de04d80950f2a 0x20343d281490119 0x63c0c48bc31c6e 0x38de203837e811b)))))) (q (q (q (q (q (w 0x2a02134c3c304d1 0x37dc0a14a818c76 0x38e62c184b28287 0x109a71dc32d0ea5) (w 0x1246024afb95f6 0xde4014817d06ba 0x30165638afb06ea 0x300a71ec4530abd)) (q (w 0x3ec0b54c038772 0x2c6e11f8b1a82d7 0xafc41d80931ae9 0x20ee6e28389052a) (w 0x20f423a82650c79 0x371655289ce9aeb 0x1d8271fc3b91049 0x255c2e2476189a6))) (q (q (w 0xca44d3878c92af 0x27c4d282bd0712 0x1dcc3258d991042 0x6c00a801f1c7e) (w 0x1e0c243826504c6 0x212400d8015003e 0x364a424c8551c3e 0x1eec42489a58c4a)) (q (w 0x2ecc5dd85649c83 0x30f41c64bbb82b2 0x8745cc4e438312 0x298e2cc8a629733) (w 0x24da535c38714d5 0x160c5b44e458b3e 0x391e2cd854e96d3 0x1842724c23f14d1)))) (q (q (q (w 0x164c3084e4b89ae 0x1e5a727c5cb1c9b 0x16dc6d24e519ae2 0x41c2c886df0a86) (w 0x1d963b2810f021a 0x36962cc8593098d 0x261a729c5d515ed 0x39562c485830b56)) (q (w 0x155a4afc25112bd 0x150463b4e578d22 0x5543c54c778d9e 0x41c36b4e598296) (w 0x2b14630800e8daf 0x329272dc36d000a 0x89c51e4e5d9436 0xccc10784289cbf))) (q (q (w 0x14ac29b8ad49cc3 0x1ac431089149cc7 0x39962c683c519b2 0x181c18083d71ca9) (w 0x395621484250c12 0x350e67d8d431905 0x399e28c85890c11 0x36aa5d0c23f1741)) (q (w 0x177c2b14dab8082 0x63468c81889cd3 0xd40c74d199a5e 0x346611c8d190246) (w 0x229c735c35711b1 0xb4c1788a829cdb 0x41c5f14a83859e 0x5740b187889cdf))))) (q (q (q (q (w 0x39ce08689849ce3 0x99c6d5858119b1 0x1bc027817c9ceb 0x2b760af8adc9cef) (w 0x39e62cf8597002d 0x158a23dc47b149d 0x25b449c4a4f8b96 0x39cc3fd4e7b953e)) (q (w 0x99c0d78e73839e 0x1f6442c8e2f114e 0x6be0208e71107e 0x3fc2be8c1d0f11) (w 0xbc417981af1ce6 0x1524447827f05a6 0x229c41f87d904ce 0x39ec02088591c5e))) (q (q (w 0x223c1338984835f 0x40c73d8e2f114e 0x6be42c8041035e 0x11d424e82ad12d5) (w 0x159241fca9f1272 0x2fb623f829717da 0x20fa69bc5991a6d 0x10a20d7c843035e)) (q (w 0x251a41fc2e905c6 0x223c2208e7187aa 0x385c6534e738402 0x1d14639881c9c2f) (w 0x337c62880690f66 0xe1414a8351138a 0x4a44218a9f1272 0x3ec07f81c68e8b)))) (q (q (q (w 0x4341e2836a98a3 0x336422786ac99bf 0x43c2ab829f09e2 0x1a4c34b835b128a) (w 0x78273dc36306d6 0x1ecc09986071816 0x80440e885707aa 0x3424680843d14c2)) (q (w 0x279c485835111fe 0x2472530c38510b2 0x132c14a8029187e 0x4cc2dc893d105e) (w 0x10c440e885706f6 0x23fc49182010462 0x3543a94431870a 0x181c26581e109d6))) (q (q (w 0x83449e817d0912 0x2b2c09985b90b5e 0x2984218843b07aa 0x21641a889e71216) (w 0xdb447f88df1246 0x223c66f87fb070a 0x295a218c267124e 0xe1421882f11a1e)) (q (w 0x223c66f87fb10b2 0x9e2218c267124e 0x4cc715427985e2 0x91c40e87b30913) (w 0x3ac68f4a618462 0x7f42d184ff0c06 0x20740cd82db0196 0x167c4858ad50926)))))))))) (q (q (q (q (q (q (w 0x7442bd85810b36 0x9ec01a803f038e 0x32e51b885919ee 0x1f54075cb170c05) (w 0x353c1118a751426 0x207459887b300f2 0x242c56a849309d2 0x15ec2c0859b0b3e)) (q (w 0x237c491893503a2 0x249c66f87fb14c2 0x110213dc2eb04ce 0x82456589358d9e) (w 0x1e460a817f1216 0x398c2f54b1790ea 0x7d4077857d09fe 0x207456580c103fa))) (q (q (w 0x3cc29e88f09663 0x215c034807f1216 0x74c099894502f6 0x1e2458b87b31662) (w 0x40c01f811d06ce 0x298406582eb04f6 0x10c443a8a3704f2 0x99c4478cdf0ff6)) (q (w 0x1d141b688ff124e 0x14449e407f835e 0xc1c5f183c315c6 0x41c630837713c2) (w 0x248c36789851216 0xd5c09c842111be 0x39cc1838dbc8197 0x26140838c6106ee)))) (q (q (q (w 0xd5c09c88df074e 0x249c15280cb06a2 0x43c1e183b11706 0x26144f08307020e) (w 0x237c4918c6106ee 0x99c1ab8139124e 0x75c2ac40cb911e 0x6bc06588fe84f3)) (q (w 0x1b1a065c07f114e 0x9a4083810f0762 0xd5c1bb898513c2 0x237c491888f04f7) (w 0x21d409c892704ce 0x23fc03f88a70196 0x1c9c227407f835e 0x10c6735888e8197))) (q (q (w 0x1cb410b8cfb022d 0x33e40008bf302fa 0x32f438e86f90e2a 0xdd41ee83d706ee) (w 0x338c19b41178272 0x1c7436f872b026e 0x10a421283010e4a 0x13c42b688468d8f)) (q (w 0x82c0ba89450aae 0x336408786c7044a 0xee41ad835906d6 0x99c46f8923111e) (w 0x1a5c45e88ff124e 0x249c33186610c96 0x1d1648a807f035e 0x1a4c3a28b95111d))))) (q (q (q (q (w 0x1d1603f88bd124e 0x22f43a288d9111d 0x1fe493826700fe 0x261c2df84690aa5) (w 0xb8c26985870e4a 0x33f435686af123a 0x237c49186930d2e 0x249c13384308b7f)) (q (w 0xd642df881c8e8b 0xdfc447815111b2 0xc043a288a70712 0x99c214842507aa) (w 0x249c1df807f0fb2 0x16fe42181af11fe 0x109445383d506f9 0xab444783b91cd6))) (q (q (w 0x249c1338843056e 0xc861168320855b 0x181c2c085a310ae 0x270a3a2c51f0c12) (w 0x9140c3888f1cd6 0x48449387451216 0x30241c48e6c8e8b 0xbc417981cf01fe)) (q (w 0x484133888f04fe 0x8b46978186908f 0x166c485860310ae 0x1d1447888470b02) (w 0xab4090892704ce 0x180c5b088568e8b 0x4842c0859b1216 0x229c4e180bc908f)))) (q (q (q (w 0x223a51bc939124a 0x341c43e8a619cda 0x2d8440e8a371216 0x4844938859126e) (w 0x91430d8a60946f 0x215c5d1461b8242 0x186e40e861b1216 0x23c430d8d1114c1)) (q (w 0x1d143c48847146e 0x48447f892704ce 0x23b41b5461b855a 0xd641ad8331065a) (w 0x223c1dc88d90852 0x99c491861b004a 0x6bc03f87d9124e 0x39d230dc5bf0ff6))) (q (q (w 0x1d16493888f0772 0x229c4e183890309 0x23b6492881c908f 0x211e4238431124d) (w 0x186c3d982410e8a 0x1fec156812104ce 0x186e03f87d90b7e 0x61c2a7887d0719)) (q (w 0x108442c859b031e 0x34bc47647458242 0x1d1448581871386 0x23ea3a2c12111fe) (w 0x132c36a83bd0b06 0x39845908df1178a 0x242c40e88570f66 0x248c122822d0482)))))) (q (w 0xf3236ac8ff11be 0x7240e883a105e2 0x23b62108df10b02 0xb6c1948ce10f65) (w 0xe9c17884291cbe 0x21640e481d10742 0x743 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1491011),(4,905324690440110213),(5,170161456337575601869779096912309474443270),(6,1176501089039917271056484411686916),(7,19949194611137382822494212),(11,119860593524869),(14,119860593524871),(16,119860593524883),(17,702641815212294172),(19,2213753419977885687813),(20,17593863946245),(28,8117414157133615939717),(45,122607224676495),(46,113260906021007),(50,9408911456361258516642),(54,391835709717291015),(58,238713322386694149),(62,900803498021822473),(63,139649050722329),(66,62871559003799854343397511),(70,55616491349508640773226512),(72,62871559003799854209179781),(81,495231632795869496454140788870),(83,9445746397715199426717),(84,968386633316499591),(94,1040432130579177622),(95,571992890830741529),(101,2211045118801780238390740591689772),(107,67074706038837),(109,9445746397715199697049),(112,8302034746649542385821),(117,8275485590898055752009130818682912),(118,1040445326866129032),(126,548888),(133,4219238902654275056262650025615400),(138,123708548612232),(139,17614339965350921695959654504300085273),(157,14647106643980540108804),(161,232759022629158868273273552900),(162,1153061707440578750),(180,15101206595),(181,7895918115861831000198),(182,292766964819157017),(183,77379554359465331444195487),(184,391835709247488007),(208,986374640124461203),(209,999920078253678749),(212,1153061706366836926),(213,548905),(215,139652406485118),(219,14314894102872073764880),(220,15503843529),(222,571992890495377430),(236,427876601297051668),(238,9445746393866841620625),(239,7416419880578728534151),(242,67405731857672160349945996),(243,67405731727066671241920652),(246,4685864843627626668057),(295,76775091341554581289025590),(300,218259904036963),(301,224307217989731),(302,213861857525859),(303,140202833838287),(304,1148524020469325969),(308,562979093835259945),(313,10773132750418941878276),(314,10773348923201055662084),(316,3210048755436209037334),(317,2535563663694092707814497113546774),(318,11275640964),(319,11544076420),(323,14430101654),(326,144296673280162957671179105701973771796520),(335,1012666085185398941849200246788),(336,1035923583082487942),(337,1035927981531652230),(339,19647332235249081842548777),(341,9445881507353287975057),(342,9371689158707971104800),(344,126455716831369),(358,1806001728584532012),(362,441403896880578610),(363,12685009052),(364,100615985537171),(365,102266259734690),(370,30830818381368988665061396),(375,140753461969069),(385,7121271962204766388372),(388,30239925592079),(390,120960038019220),(395,557135889458790364289495687303),(396,9408708772936409096342),(398,113260906135695),(400,8191345248066774179987),(407,292758717542432797),(416,837766849014022289),(420,869296994543485073),(436,5839020087),(439,140203236384969),(461,5839020054),(464,190085462419151848636875036590395676734674505822445600),(465,1013398437515255836),(469,436884902144081949),(470,572025876515348512),(471,262463237855265752723526688774),(473,68725651234845),(477,110621398517228527652814911),(480,8523220013702877814871),(483,8486502191234996043910),(487,12886450332),(489,8302025743298779676831),(510,311992928758686608703401328670),(511,869298094726373530),(512,869299742987010207),(513,1148524020670759074),(520,860288145685758111),(522,1148522919883980959),(523,1040432130981879958),(524,1148522920622260386),(526,6789226072425796722838),(527,1144019320927789214),(536,9371513511721340166180),(547,80273342496835),(548,7416307274094698725521),(549,6308945987),(551,15053034108739421585474),(552,887298196832829572),(553,896305396087570564),(554,1459221259950268420),(556,936861435924906117),(559,112163609419908),(566,12027736546106405347334),(573,127008694264015),(576,963883583378350223),(577,1035941177416278150),(578,1035945575865442438),(580,391835709650182161),(584,572025878461669447),(585,436899747228540953),(589,905332389907144840),(594,562980193548083220),(595,12913288357932668919838),(597,572025877991931983),(600,1148518521434792086),(601,15053020595190753755202),(603,923326993851793540),(605,9408911458013143294111),(606,932334193106534532),(608,563017030409134125),(609,986377388634980484),(610,3210048751038498021398),(611,119860593524899),(613,53332622811168),(616,563017029805252677),(621,9445746390018014355616),(623,8117468215722508525716),(626,7416419872882549883013),(633,314467601055266502029913276420),(634,38387453479846891496267846),(636,7933005284632488460420),(637,1040449725382860996),(640,1076480171736342663),(657,8302025738900263403679),(659,15089733919008555704326),(665,8043721778971679006760),(675,1751949738842415122),(685,936859236566376601),(691,999917328266420359),(692,77077544364577448055324822),(696,105011884302446),(698,1801492083522560018),(699,572007736318550042),(706,572010485097168925),(709,436891499951816733),(718,1013431426018943123),(729,436893149621911583),(732,50033617788953),(735,9371689152656563240989),(739,981897982156013608),(740,140754603008222),(758,1008928926440464542),(759,1144037465621446814),(760,9371954918371362455710),(761,1040442027190591623),(780,8302034753246343700625),(781,9371707188499643375648),(783,37782953708079925550268453),(790,4501505510174120886311),(793,69825498636355),(794,131404995559591),(799,127007486189734),(808,17614096554156082120614521895129235460),(811,69820151979125755559075862),(813,118479379190005248588890142),(814,68726724984891),(818,1639370194458083372),(820,15906472108),(824,1648378493358686254),(825,53332152967199),(833,1144045712428351662),(837,9445804952208077619345),(848,32989308690452),(850,436900847075713049),(852,999917328669024391),(858,13503588675189469765710),(862,7181353014),(867,1182057924753260983506807394971399410128404484),(873,1751936540138848260),(874,42207329700490409055750130420311990304),(875,118779396986059571631013892),(876,1787965337157812228),(877,140753461706924),(878,1751958533056086060),(879,1823994134176776196),(880,1842008532686258180),(881,571992890495377446),(882,178283314408939000453610389508),(883,3252489),(884,3318025),(885,3350793),(886,13758963848),(887,3285261),(888,843843),(890,3252501),(891,572017632325591071),(892,3318037),(893,3186967),(894,57429843203460139597349006),(895,869287647956377735),(896,212945636025492529259076435972),(898,3318043),(899,3318049),(900,3350817),(902,3219749),(903,3252517),(905,3350821),(907,3252519),(908,3285287),(909,2679079),(910,1769972931565568044),(911,14352044320389790793794),(912,1783483730447679532),(913,14499618272979467206722),(914,1819512527466643500),(915,1842030525603495980),(918,391843405828882440),(919,3285297),(920,269902967459890680502558244892),(921,562985691710398496),(926,3350847),(927,6789226069127060463679),(928,3252549),(929,3252551),(930,42207329717822476447805721072207118401),(932,14942340130748496445506),(933,1787978535861379090),(934,14610298737421724516418),(935,1801489334743490578),(936,17114603727),(937,262470492148165809933201719312),(939,2990417),(941,1148544912331382946),(942,67708000291632357177393288),(943,3252585),(944,269902968640626434001976442908),(946,67294743390343628106073905321132367893),(948,144295676237479092629783422816950273032236),(949,3318111),(950,1884201),(951,80273342496875),(952,756685010740740136),(953,80273342496868),(954,900800198816596040),(961,864771401797632064),(963,80273342496892),(964,1143994578694602878),(965,963850593599782998),(966,819735405523927094),(967,1035908187637710950),(971,657604719426961424),(976,423386197419933718),(977,1040455222470844551),(983,869283245211238428),(988,118210788761747),(994,15436677288),(995,684627416702812184),(1002,15089828501747556081668),(1006,454892702778163205),(1007,85766269542453),(1013,1008886589873487968),(1022,9408852909568585629841),(1029,711649014467035166),(1036,1013428127618293917),(1039,1148536115432972441),(1041,9445746396615218036881),(1043,47833453633555),(1045,119860593524836),(1047,51682885181459),(1048,80273342496820),(1049,7121271975399979794568),(1050,13422362665),(1051,123708548587677),(1053,8523220013705361375385),(1055,59927746158624),(1057,17047027838),(1059,42206416989581155541768276726593888292),(1060,105564056264806),(1061,463918595878494230),(1062,47832447107091),(1063,1638441),(1064,2150098844208105591415719610859524),(1065,8301904129062719357064),(1067,1144031963700273247),(1073,2150098844208105591415721020260358),(1080,4095641094161963606038),(1086,7268841412844082880644),(1093,2251609936497483573855380341899308),(1097,8818579612809165349060),(1098,391848905400533023),(1105,32947139744644019507281964),(1109,127006882062505),(1116,2150185501824687082370019671310342),(1120,1148541615004549255),(1122,11879620740),(1124,563009333559263261),(1126,9408668240540165488790),(1128,571992890830749727),(1130,68723436593188),(1131,756688860038086696),(1132,562985691106394148),(1134,1153061708178972848),(1136,119989355976491107170304004),(1142,3346993772870896228316557301260319),(1155,123708548628676),(1160,572024229798355023),(1164,1148524020133732502),(1168,68726724976693),(1170,436896996973273119),(1172,292766964819165215),(1173,292766964819157021),(1174,463922444504809545),(1175,463924093772251215),(1176,69827377741886),(1177,572025878461472799),(1178,8301904132363603280032),(1179,120959433679001),(1180,17047535742),(1181,108313439240333),(1182,436896997308620825),(1183,140203236450511),(1184,572025878662799391),(1185,1013432525395492894),(1186,51682885394454),(1187,34088551882774),(1188,391847256133115935),(1189,140202162249881),(1190,689133764974657566),(1191,4612122903329531928601),(1192,270245118056046617),(1193,725147716170547230),(1194,7121271962204766388360),(1195,2150173131189928875084353894891550),(1196,869283249036984350),(1197,455608181404255965171851526174),(1198,1153045214564942025),(1199,9408852909568585900185),(1200,292764215905869846),(1201,140202632290463),(1202,77075773229426949473091726),(1203,1148519072331456665),(1204,833201119059836952),(1205,127008023060646),(1206,127008023060630),(1207,123709487833241),(1208,572017632124526614),(1209,77380661164109754017243289),(1210,572024229194113079),(1211,62871706577752443885592712),(1212,15033229408),(1213,55616233081574212350754844),(1214,869283249036443676),(1215,2576128490155799620174094440783916),(1216,122060220211335),(1217,1153045214430568608),(1218,30240126828564),(1219,262470492037476332793191841836),(1220,711647912471830561),(1221,5866771764703841648776),(1222,84122639171612),(1223,6198831172421740118044),(1224,833250047327371304),(1225,112713432350856),(1226,118210990096519),(1227,112713432014995),(1228,1071983718196240553),(1229,7121298996998146695318),(1230,1153052360450637933),(1231,725163659089150004),(1232,7895931627206777421888),(1233,725165861937872960),(1234,1335399),(1235,571992890830938160),(1236,8301741982433502462088),(1237,69825498669118),(1238,9445881507353287975065),(1239,9371806280889343991966),(1240,7563957791726800871560),(1241,127006882062471),(1242,1040432681274646678),(1243,999920078253432979),(1244,1148524020133863584),(1245,69824827285535),(1246,968358042658701342),(1247,101166009729078),(1248,1153052358303129765),(1249,9371635123209427206198),(1250,869295894495019144),(1251,1040445326731427912),(1252,563017030140600349),(1253,112713432014996),(1254,279253417023758361),(1255,69827377725500),(1256,571992890495352870),(1257,6789122481387425824901),(1258,345764107516461582118808967110381446242440),(1259,5152286701149998147341654684778638),(1260,711652310518341665),(1261,981897982155882520),(1262,274854729019115366590001463342),(1263,391848905400557599),(1264,32989040255012),(1265,572010484829143110),(1266,34088551882790),(1267,8301904129064732737693),(1268,9445602264932790042685),(1269,140753461969100),(1270,77378373727307818400473245),(1271,77077212197062438848536726),(1272,184665178586136593),(1273,38387896237737305700835372),(1274,66497856896837421320347788),(1275,999920078253449373),(1276,140202430685341),(1277,4685909891719199383577),(1278,756683907134595081),(1279,563003286043729945),(1280,8522967772538641825847),(1281,1153061708312879287),(1282,8523220012053610373207),(1283,1148548761561579679),(1284,81915763957782),(1285,391848905400434719),(1286,30240126844950),(1287,114362968252552),(1288,391851654179504150),(1289,238708374114467845),(1290,1013430326641557663),(1291,8117414157133750182035),(1292,62870636653085369849487502),(1293,68725651243059),(1294,563000534983155732),(1295,9371909852130196578344),(1296,87421711728787),(1297,1148548761762881695),(1298,8523260544995784310824),(1299,7674552683927042113669),(1300,6789122479188067024919),(1301,7674606730971398152334),(1302,66499000599473590939918484),(1303,6789117977787798569108),(1304,8191075032088595030158),(1305,436900847075713053),(1306,105565801250971),(1308,7416419872882147139732),(1309,83018967040070),(1310,292766963879641105),(1311,67626274054214),(1312,562985690770677785),(1313,572024228724351007),(1314,140753461944496),(1315,7896035226495378243736),(1316,9408771818932743168154),(1317,7674633752569565028488),(1318,963857191877664901),(1319,123709756727446),(1320,1040455223679312073),(1321,118210789040275),(1322,15436054601),(1323,869298643609600157),(1324,60755274673633356132974724),(1325,314470321470415540720478142508),(1326,572025877991710751),(1327,828754151395762311),(1329,1153045213423935648),(1330,77378373745326614956474527),(1331,1153045214564835488),(1332,9445746393866908729503),(1333,968380035038994585),(1334,1153045214095073440),(1335,7416419867934143488133),(1336,828750302635278469),(1337,71937838568131166416920721),(1338,563003284902903825),(1339,633883637721715641268445642897),(1340,855787295844065437),(1341,1148524020201087142),(1342,515043812170821170972993831044),(1343,66497856896837421320347796),(1344,1071966675765870633),(1345,5152209939799991554313138449154206),(1346,1153052361591693488),(1347,9445602261633180622909),(1348,1040432681274491015),(1349,9408708775685859311775),(1350,123708548628616),(1351,7121271975399778410649),(1352,69827377872958),(1353,1040455222470705287),(1354,572025877991792671),(1355,423386197889835033),(1356,819742001922236439),(1357,572025877991768095),(1358,563003286043746333),(1359,17047289982),(1360,13423067166),(1361,13423263798),(1362,85770296107069),(1363,702640713217318928),(1364,7379517371482253041727),(1365,598068),(1366,1638452),(1367,1638524),(1368,6752265019837868179496),(1369,562985691240456221),(1370,824242854582845492),(1371,869295895434592406),(1372,140203236188329),(1373,77380661164109754017374368),(1374,14647012062339038109700),(1375,7121289990348714803263),(1376,436899747496984607),(1377,968361341395042451),(1378,47832917008403),(1379,34088551653395),(1380,140202162643145),(1381,869299739899117598),(1382,391851654649405465),(1383,981897982156210240),(1384,69822679752751),(1385,391843407506776071),(1386,1144034165945630846),(1387,69825297080351),(1388,7932996253789706584092),(1389,869283249304879120),(1390,9371914363979785339006),(1391,279253416822431769),(1392,876604),(1393,311992928795602618697247981598),(1394,15033172041),(1395,8389484636),(1396,292768064666312729),(1397,968387732626989206),(1398,68725651243067),(1399,572024227247915055),(1400,69825296998447),(1401,572017631654305817),(1402,127008492937417),(1403,122060220588191),(1404,968374535333118076),(1405,2398355982998862823446),(1406,238707824627228694),(1407,68725651284027),(1408,15034024032),(1409,9408708775685859303581),(1410,8228216236355917185054),(1411,1153061707843240112),(1412,1513259508011958288),(1413,77380661164111953510400169),(1414,1751951388109856789),(1415,8523702366),(1416,69825297129531),(1417,141295700901952),(1418,1153061707843354814),(1420,262473513614020486333089488917),(1421,1013416031312748703),(1422,572024229395554336),(1423,14905446628855839596585),(1424,562985691508899871),(1425,8264857501485405077600),(1426,140203236507838),(1427,140203236311206),(1428,968378385771577503),(1429,314467601055266492132563820548),(1430,711654512695975969),(1431,247725469846462489),(1433,1040449725315408017),(1434,7932816107058785976420),(1435,65894390187793823386845316),(1436,269902968788186869195566759980),(1437,33551602663459632861003820),(1438,17114652838),(1439,15503646895),(1440,981902380337037398),(1441,14362001449),(1442,118210990366855),(1443,21103644601263457654040081686669410348),(1444,270246217769000985),(1445,17614238560735380151456110419145769004),(1446,1148548759816642722),(1447,9445602264933595340945),(1448,1153045214430617760),(1449,9445746397714998100125),(1450,1040449725382860936),(1451,53332421533776),(1452,1153061707238989983),(1453,119688342092277903713206338),(1454,1040445324516835400),(1455,8228216240753963761694),(1457,118780872779649556926545964),(1458,563003286043754525),(1459,106115355779234),(1460,68726725288027),(1461,118211393167519),(1462,114362699792517),(1463,69827377872990),(1464,572025878662783005),(1465,563017029805056045),(1466,7674633752569565028492),(1467,53198639737299335484866695),(1468,7895918079571503816727),(1469,1638568),(1470,436900846270406673),(1471,126456722923584),(1472,463906499438460975),(1473,144296838723706290810476723457673614475268),(1474,126455112310824),(1475,828755251309903921),(1476,292766964148019217),(1477,869295895434617001),(1478,13423050780),(1479,7416419876731310383237),(1480,140202431144134),(1481,13423345728),(1482,563017030878896181),(1483,1747456585514975276),(1484,436900845800628241),(1485,436900845800595473),(1486,828750302635163781),(1487,9445746393866841956512),(1488,9445746389468392726687),(1489,436900845800644625),(1490,1035950524204638342),(1491,547232368923240973745765163144),(1492,6198822165229935296552),(1493,563000534513369133),(1494,1148544911525945506),(1495,756690505815531560),(1496,64985961599428849659052072),(1497,122060220588185),(1498,572025878662602781),(1499,6789122479188067098757),(1500,57430433512784046031290513),(1501,8486470657789723353222),(1502,1035946125218201734),(1503,6789122482486937452679),(1504,8522967767039405907993),(1505,828750302635262087),(1506,436896997979987999),(1507,6752265023136403062824),(1508,17614177713508382658974751463701684228),(1509,569509848836932696514374058118),(1510,1153051262080065712),(1511,563003285842878496),(1512,563000535318634528),(1513,1153045214564786336),(1514,30830486416546749686530052),(1515,391858252256043033),(1516,2576128491667288936085707345477676),(1517,391858251249369095),(1518,292751019887214600),(1519,391848903789715464),(1520,6789163015433608175749),(1521,252559716987521837668862312452),(1522,572004985794191385),(1523,436884899660742676),(1524,1153061706232479903),(1525,1153061707239112879),(1526,8523364137140579803271),(1527,3468379737510098706453),(1528,436899747228549151),(1529,391843405828792327),(1530,436899747228540957),(1531,292768064196567069),(1532,120959769223301),(1533,122601385639958),(1534,119687567144360528807575596),(1535,77380661164101506135654430),(1536,15436529718),(1537,4686035998006323879967),(1538,2150098845719594947859730302967830),(1539,1013402835159752844),(1542,8301827550826086908040),(1543,1040449725181534344),(1544,1153045214564450461),(1545,572025878461554743),(1546,436871705521192977),(1547,144294679032498808326202026140991415001134),(1548,571987392802840601),(1549,127008023060575),(1550,14899929223),(1551,963862685005815845),(1552,77379554359468630516039833),(1553,67624126308374),(1554,572025879535558743),(1555,328778717394550801),(1556,1153052360450580625),(1557,32989040254996),(1558,110016861820443817507520556),(1559,436899746289295377),(1560,130618134431408136),(1561,864759856120037483),(1562,11745403012),(1563,7121204408760111628421),(1564,2028404386586195586886435954900998),(1565,1008926177124515936),(1566,7416352313939464470676),(1567,262474421489161483201370275844),(1568,4685909894469454929945),(1569,4685909895568966672416),(1570,1040449724912705683),(1571,563003286044024861),(1572,77378373754336014173970577),(1573,77076142303916159324823576),(1574,572013781216305199),(1575,122060220588179),(1576,6936696433976968110220),(1577,9445746396615688069273),(1578,1143983031003349012),(1579,572004986935435337),(1580,119687567288493311217205314),(1581,869283245211238424),(1582,120959769190533),(1583,990906280721301637),(1584,391847256133115929),(1585,572004986935042073),(1586,262474118076930293647676858374),(1587,14314799515183727394820),(1588,130857387212871),(1589,123315119627687931564097602),(1590,968375087236694169),(1591,828750302635253896),(1592,14905541226988472623148),(1593,139625333820366856),(1594,8301904129062719258757),(1595,123709823656081),(1596,423386197419933721),(1597,20771398479259925572409339057071931438),(1598,4685909891719534927897),(1599,69827377856604),(1600,549493036447842323),(1601,51682885427219),(1602,968375085223272584),(1603,1013431975908999325),(1604,328798508603850769),(1605,59847953106111429574983815),(1606,69825297096763),(1607,103908211294240),(1608,6752255964253524303897),(1609,436900846270685201),(1610,436884902143983641),(1611,65965089389670053909351535265074847765),(1612,1033125767164584837124),(1613,69827377856572),(1614,869295893689606294),(1615,21104030009139818081447655068085469228),(1616,572010485164728400),(1617,828750302903738518),(1618,454896551270432809),(1619,7121267459154894831764),(1620,144296838723706290810587421937615168020501),(1621,2150098843603716468584700197396484),(1622,14610298723676822274079),(1623,68726725247027),(1624,66498484090646673965162644),(1625,238715522013962260),(1626,140754603008190),(1627,1153061707239137463),(1628,9408852910117402279988),(1629,7010591510957521100935),(1630,14905446628856175190060),(1631,119860593524860),(1632,138849662721518068680408353185193921757188),(1633,77077212224088984616427677),(1634,119860593524788),(1635,633902376256405123706484179104),(1636,69519950026403262925840521),(1637,77378373745326065670439072),(1638,563009333223759925),(1639,67623992074276),(1640,1153061707843240140),(1641,16616688747296235092697038377055305734),(1642,14905446628856040955950),(1643,6198808639032118452264),(1644,563000534983155748),(1645,725163654659670032),(1646,60754721230774898969853992),(1647,562979092895604761),(1648,53199193144132843315757192),(1649,144128933447737351),(1650,6862949995027451101320),(1651,391842306719981593),(1652,725165861937610782),(1653,284510456374389121731173684360022534103182),(1654,8301899612812734611484),(1655,14315123785353289572356),(1656,7121262956101197283358),(1657,140203236532446),(1658,454899300049502253),(1659,869299743725289634),(1660,10847144917140509089798),(1661,10847144930335655264275),(1662,1040435979876753577),(1663,5192866378962872400102625258250409),(1665,490925348289396781),(1666,9445746397716005118112),(1669,8301863596116719902868),(1670,55617339958271285253562399),(1673,15503581350),(1674,391843406298685460),(1675,716156463525953590),(1676,628941548823489520722353791102),(1677,5645383803774993989662),(1678,67102393472023290916790414),(1680,716156463525953588),(1681,572024227046481959),(1682,252559716987521837668862337028),(1683,9408708776235615142045),(1684,328776518169952263),(1685,8486466154740724072582),(1686,8523143429417253658646),(1687,9371662145907978174590),(1688,91812912341014),(1689,20937491027505779936238007667455672342),(1690,1405091241687656415246162025162602923925118998),(1691,140752589529248),(1692,1153051260737888432),(1693,391848903789715476),(1694,66499000473372251483439244),(1695,77380661164101506740494489),(1696,633883637574105654933947916441),(1697,2150187987074752483947930261454867),(1698,17614360195764928077432756408097587204),(1699,515045625670267095502954946705),(1700,123615875086315979421130761),(1701,6752283041383941660822),(1702,2213847997219260760069),(1704,8301791526421677801502),(1705,1153048512093036720),(1706,15033172009),(1707,15033761888),(1708,10200883224),(1709,11275116596),(1710,1376308),(1711,1071983718800367782),(1712,4056937535863762914952321812267145),(1713,981897982156275784),(1714,981899631423725620),(1715,8522967772538641768473),(1716,436900846203306001),(1717,9408843892472384053320),(1718,77077249176143169047486504),(1719,2150158270771006118239079124811820),(1720,328798508603834385),(1721,1013429776953188485),(1722,127007083225174),(1723,67103463518288104782012566),(1724,238718270792957957),(1725,1148541615004549172),(1726,13423149128),(1727,11275583518),(1728,15436415016),(1729,1884328),(1730,11275534360),(1731,1884212),(1732,15436873824),(1733,707147064107106356),(1734,8522967772538641850423),(1735,15436283928),(1736,10469826588),(1737,1884323),(1738,15436677221),(1739,1884360),(1740,15503483006),(1741,9408668240540165521570),(1742,77077544224957611994587298),(1743,247607957531442167461206704134),(1744,3579091728801565245449),(1745,391830761445163027),(1746,123709890871459),(1747,122106193731489567527501856),(1748,1153048512159940783),(1749,14765301893),(1750,828762948294140054),(1751,8117414157133615865989),(1752,67103020796430335752716433),(1753,12885499968),(1754,860289795288826018),(1755,292763115857379348),(1756,122106193731489567527477280),(1757,423386197420032007),(1759,51683154124822),(1760,69825095983126),(1761,571987392802971689),(1762,702631369247522881),(1763,62870046294216368882516103),(1764,1040445326866546824),(1765,454896551404675113),(1766,9683596973179999703731512337621482112832281657348),(1767,17614339905927684190041041413173665798),(1768,463922444504588310),(1769,8486502191234996043975),(1770,106114214813849),(1771,905329639316308121),(1772,139653413404798),(1773,12214657078),(1774,15436611648),(1775,711652309847171095),(1776,1153061707843379419),(1777,1153061706232504479),(1778,13423018008),(1779,702645114888167556),(1780,9445746397716005101769),(1781,1153045213557817503),(1782,122106193731488467680346156),(1783,571992889958408224),(1784,436899747228819487),(1785,8265123243003834048608),(1786,15435464745),(1787,232759023551496071958751133700),(1788,936859236566245521),(1789,123615875086324775648419849),(1790,126458199867478),(1791,69822771817639228533178503),(1792,572017632124198943),(1793,1365185175439622160390),(1794,126454440992798),(1795,544749234625507592137553805444),(1796,109964048523328),(1797,126457260539968),(1798,15436677172),(1799,126457260212248),(1800,30226355516597670351446041),(1801,114362699776135),(1802,1040435979809448071),(1803,5152209939800028416268940845695102),(1804,119860794826885),(1805,463922444504342535),(1806,77379554427031969164681373),(1807,1638563),(1808,69825297080375),(1809,140203236270263),(1810,9445881507354026451127),(1811,123709488226505),(1812,14362673238),(1813,184664628830322705),(1814,68010121102126211715899554),(1815,7932987261437885997188),(1816,562980193548083225),(1817,119688268305298858082418720),(1818,689126064366452752),(1819,869295895434485910),(1820,1010196854899879905402200621122),(1821,17614096561584327188257083269163917359),(1822,8191322731717166416004),(1823,89618586804285),(1824,12886237208),(1825,60755606805102523877343380),(1826,112713096470681),(1827,123708212748436),(1828,9445746393866908999839),(1829,9445746397715266904224),(1830,1153045214564933792),(1831,1153045214363574432),(1832,361522017745159093962343129108),(1833,123709488029855),(1834,170158797699022539169002621727426616852512),(1835,67625804152854),(1836,7896030706402270937174),(1837,215420307215128157227577294852),(1838,4612140932571314167849),(1839,436884902009708561),(1842,9371513511723487633437),(1843,563003284903239712),(1844,120410952949910),(1845,562985691240636452),(1847,16948995716527066676862577939511820292),(1848,105007051874326),(1851,328784215422476295),(1852,121509860581509),(1853,2535556242401123408411066957504534)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2518463,get4 s2518463 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2518463 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x223c48a83b91cb9 0x23b440e83a10b02 0x36aa1d0c03b124e 0x1d141d0890b0b36) (w 0xab430d88750daa 0x249c2df87fb0242 0x6bc47f807f0fb2 0x242c218824e855b)) (q (w 0x1fec10d821f0f66 0x211a127c92704ce 0x93c090820104ce 0x72451a81d08743) (w 0xe8401d82770863 0x93c09082010842 0x207401d875c8743 0x89c10988470f66))) (q (q (w 0x167c2cb890b15aa 0x80413383a10b36 0x207201dc24f0242 0x89c107890b1a32) (w 0xec15b80990f66 0x1fc3ec82ad1086 0x93e01f8c368077 0xe2c45389c31c2d)) (q (w 0xad4541827e855b 0xdb41c58d1910a6 0xab6128824f055a 0x46c3c48a5f0dfd) (w 0xe2c128824f055a 0x1fc3ec803b117a 0x215c5d187b2855b 0x63c6978099103a)))) (q (q (q (w 0x28e44788c9d17c2 0xad6121838b0242 0x1fea1d0cd3306e9 0x249c4478e65056a) (w 0x6bc15688bd1216 0x210c01d807f0fb2 0xefc10d84288077 0x6be23a890680ff)) (q (w 0x322a156c1211c8d 0x3044eb89d50626 0xc4e1f08424856b 0x1b2458345bf877e) (w 0x1b563338d388c37 0x168625a84bf0b41 0x5a3a2c5ad0c05 0x61a3aecb3708de))) (q (q (w 0xc94067411f823e 0x211e2cc8cc4864b 0x158c0b1815d1c79 0x2166008812690af) (w 0x23b629485351989 0x1efc3cd84891005 0x12261288253047e 0x1a16342833f0d05)) (q (w 0x350247dca570881 0x1a3a4e1c2431576 0x19e436d46858d0a 0x331233cca570796) (w 0xcfc52b49d58a72 0x27b41188a3594ca 0x28e64c68184946f 0x6bc52884571989))))) (q (q (q (q (w 0x29865568d8708f6 0x5f2541c22302fd 0x2743df879b0446 0x4a45aa8069013e) (w 0x2df44014abb92da 0x13fc3cd8cc50bbe 0x2aec289853f0a62 0x361c6ae8af50b46)) (q (w 0x29844414abb955a 0x143c1924a619576 0x1dc03786d8864b 0x135424a845e8a1f) (w 0x164c47644958a9e 0x1e6c10e86089577 0x220c2c085130a7e 0x165c3f18aad1576))) (q (q (w 0x2aee26b8aad1aca 0x21da56ac6cb0b91 0x4cc09c88030836 0x2cc61f086b6962f) (w 0xfcc0988c230d71 0x16d41f386ba966f 0x16d4106860696c3 0x2f860b2896c96fb)) (q (w 0x2cda155c53d0555 0x46c4184b378b6a 0x302e0628cc49813 0x3122611c53f1851) (w 0xeec35c4c2986aa 0x10844cf8a5e8777 0xe2c52f4c378716 0x1f8c1218a3894bf)))) (q (q (q (w 0x28e603080870716 0x2fc4624ca611101 0x8dc401888d0b1a 0x28e461b8a5f0402) (w 0x297e2c68bf49473 0x184237fca390dfd 0x159251cc6151576 0x57c1c04bf188fe)) (q (w 0xb1c6468c2c986f 0x1b3c3454c2d8d36 0x16a44c3468b86aa 0x26a609089a88b53) (w 0x262e3f1898d1315 0x2b0a645c1251b15 0x16d43524ac3834a 0x261c1de83f68d4b))) (q (q (w 0x1ae45b7830f191a 0x34063a4873b0d36 0x27da683c6cf1a6d 0x6442c49f78b2e) (w 0x34262cb8d3c90b3 0x295a687ca570875 0x2cc0f28d1196ea 0x322e11d88251916)) (q (w 0x3ba68cc58d1119 0x1f8c0598c8b0182 0x16041aa823b1a32 0xd2452b89f49917) (w 0x1b2c58a49f5867a 0x34661708c04962b 0x211a2d9c5150b65 0xcc25048478b26)))))) (q (q (q (q (q (w 0x116c717896c9a3f 0x22423c8dfe9a5f 0x1b5e08786d69a67 0x36d2621c5ad1885) (w 0x261269cc39f05da 0x34f6509810f0056 0x35063e5810d0fdd 0x2bc2734d4f9102)) (q (w 0xf6436e4d6588ba 0x166c4114d8b87c6 0x11e44d942498492 0x26ce10587da9047) (w 0x20426d5c1671511 0x27726dac7a9041e 0x1adc18284f70ada 0x134c57084230d72))) (q (q (w 0xee44e7869b172a 0x46c0d38100860b 0x116c22b84510b8e 0x46c09184bc9b7b) (w 0x164c2cc85c69bff 0x1abc34f83fc9c2f 0xcc470b88690e8a 0x86c03f8425065a)) (q (w 0x153c22485810f32 0xefc400886f06da 0x288466e474590e6 0x20044c787e1030e) (w 0x36f43a24cdd91ae 0x1d1666e88d71002 0x2c9c4348a0510e9 0x25b443384790f46)))) (q (q (q (w 0x25b4433863f0e8a 0x33762108e410f7a 0xdea199c33300fd 0xa7469981df03d2) (w 0x7dc4b285ea83bf 0x114406681ad120e 0x37fc04d84530986 0x634538811b0242)) (q (w 0xb3c0ef896d0312 0x1e5a0d6c41d05a6 0x78c1bf41df947a 0x77a0f1c11b0202) (w 0x331410082350772 0x12f426184b7035a 0x35fa0f4c0091016 0x78e08d818903c6))) (q (q (w 0xa940f18a8903d1 0xee44c5880283c7 0x8e450a41e9877e 0x112404a879686ff) (w 0x10760908a21030e 0x7a451080951061 0x241a2f5c3b9154a 0x25422987eb08a2)) (q (w 0x288420e8187044e 0x1fca4b2c2010242 0x1eaa51ec21b0c96 0x28f604d8a3d0c96) (w 0x130c10f8a8d1875 0x37fc0118453096e 0x28f40c3811b0246 0x12724b2c20112ca))))) (q (q (q (q (w 0x210a51ec45308a2 0x3340ff841b139e 0x38642bc857b167e 0x112422d82a50942) (w 0x31742c081510246 0x61c11c85a1019b 0x74c2f5812318ba 0x1bb401041ff82a2)) (q (w 0x46c08081a70372 0x39040a881ff147a 0x10a20ffc42102e6 0x5cc72085eb12ca) (w 0xca40e981510842 0x153c27184e105f6 0xa9413e808908ae 0x28841e78187012a))) (q (q (w 0x105c08081a505b6 0x10840b98e4102a2 0x6940dc8020834b 0x69c0f181ff0306) (w 0x6408d81011442 0x5cc720815103a6 0x372406641838842 0x60c0ef845b012a)) (q (w 0x74c41185eb12ca 0x10840b98e4102a2 0x8d420e81fe819b 0x208c06680d10136) (w 0x6e43a240cd82a2 0x2f466e8867053a 0x5440e9896d019a 0x33621081731c82)))) (q (q (q (w 0x34618084cd130d 0x2bfc21484250d62 0xe54398418397a2 0x1a4435586af034b) (w 0x2a5c63c8555060e 0x12450841a78272 0x1c6c67c41df8096 0x94c0ee41e388da)) (q (w 0x7fe0868c3083bb 0x364a13eccf31161 0xf3e35982fb9b32 0x14472d44038806) (w 0x2b3468a83790052 0x160c5a544178272 0x107626586030c0e 0x12861ba8cf906ed))) (q (q (w 0x21e2271c3851715 0xc3c5b7457b97ba 0x66c0fd45a19262 0x1c6e3658de28bd7) (w 0x266a398c1591cb1 0x16646f44405880a 0x208e0b28e368e8b 0x78a0d2c6530349)) (q (w 0x195459d41e380a2 0x25962638e2c9087 0x23824cdc24713e9 0xf7457d48e18896) (w 0x28461648e3a93eb 0x305a281c50319d5 0x2b9c7194a119422 0x29c65878d009443))))))) (q (q (q (q (q (q (w 0xc320c1cae70305 0x29544774a89823a 0x2964020811494ab 0x10604f80bd1076) (w 0x205441dc6411025 0x2cee320891295f7 0x14ec30d4b3f9236 0x2e2e322889e9697)) (q (w 0x326a218c93b0861 0xe1415d493b874e 0x9445e94bdd86a2 0x194c6194c178d9e) (w 0x30ce3648de09863 0x94460b85791305 0x33ae1de8c0499bb 0x2e2267cc3531a8d))) (q (q (w 0xf3c20c4b89877a 0x186e5d6861a879f 0x1fd2680c221084d 0x351e3f68d338c8a) (w 0xeea0c9c1930aed 0x31ac3c284b30b6e 0x326c17389e098d7 0x1b244d64d7f8786)) (q (w 0x1a742b686ae935b 0x2e433384e68adb 0x25461e289508ccf 0xe561cb839506e9) (w 0xe5e29585371ac5 0x358a29bc5d31839 0x183a6dec5930b32 0x392c5344dc98a52)))) (q (q (q (w 0x13c42484a698baa 0x13bc2768b6e8923 0x37861dc842889df 0xa40bc8c83001d) (w 0x16bc106817d03be 0x34e40fd4de38b1a 0x28c65188199038e 0xd5c1ba8a8706c9)) (q (w 0x37a62e78e4c950f 0x47a6e9cdd30abd 0x136c08a411f812a 0x37fe2cd8bf889b7) (w 0x15fe0ce85950afd 0x25c22cac2230f61 0xf5c60246318c62 0x110a4b8c2cb058e))) (q (q (w 0x1b0a602c3510716 0x11c0ef4e2d8bc2 0x27841d7898483bf 0x2c1e3658b06875f) (w 0x20ca719c5e90569 0x37ec0bf4833852a 0x18946c34dfb82f2 0x1e6c1178cf89c6f)) (q (w 0x38ee2648a75198a 0x221c71ec3d51649 0x38ec5088e37192a 0x144c0c18aa513f2) (w 0x200c2d184ed0b4a 0x124c57f86030c12 0x216c112887b1112 0x3256530888110fe))))) (q (q (q (q (w 0x27c62e8d2103d1 0x200c20b84250f7e 0x33120f4c87f111a 0x8bc0798cf90166) (w 0xcc43cd809d0a7e 0x32f41de84290652 0x21fc446888903d2 0x221a0f4c8030fc6)) (q (w 0x7a443b8e371572 0x1d244fc8cc310f2 0x17ec2d785ab1006 0x21ec44488250b46) (w 0x16242c1858110b6 0x2204446858d0fc6 0x264470341e994c2 0x262a1dec82510ee))) (q (q (w 0xef449288031a42 0x16042c68c5d131a 0xef642d809f111a 0x348422d8e190ab5) (w 0x27c3f1898b13f2 0x182427680d099f3 0x1ac42b6842517a2 0xefc10f8c470852)) (q (w 0x24944018aff19f2 0x216c446887b1112 0x259c40140d1877a 0x34443b89911be2) (w 0x3346fa40d1877a 0x38de43f888d10ee 0xc640d682b112e5 0x1b2c1c3823712aa)))) (q (q (q (w 0x14ec4d641ad82a2 0x21e471b80d08563 0x22044128877035a 0x21fc158888314c2) (w 0x46c5178aa4835b 0x22471a88311cbe 0xc6643f8009111a 0x63419982350f35)) (q (w 0x8d644683191316 0x2f3c55284ed0305 0x80411686030c12 0x25462e818f0b02) (w 0xe3411a8d210246 0x21ec21080d1054a 0x21fc1588883111a 0x6b41b68a611102))) (q (q (w 0x21fc04f8d5c81a3 0x8d6090818e835b 0x28e2158c5ad0b41 0xc663648d371af6) (w 0x2aac43f81ad141d 0x182c2e685d7198a 0x33cc6c341ad9106 0x182e364895c8667)) (q (w 0x304a4c5c5db1005 0x11742a749ad8b5a 0xd061a68340941f 0x180a1a6c09708b1) (w 0xeaa22cc2130b6a 0x9dc2724a2f87c2 0x35ee41f8c9a89cb 0x1a6c63f81a50d5d)))))) (q (q (q (q (q (w 0x223c1e08d5c834b 0x1b3c11f89829c6b 0x357414a83829c6f 0x12441ea85590252) (w 0x38ee2de888d1262 0x1aac13984cf0c45 0x20c43878661004a 0x38543908bd902b6)) (q (w 0xf541ed83e50706 0x1a6c260887b1112 0x1f8c5528ae884e7 0x1a5451d462390f2) (w 0x1adc1ea82730706 0x22ac31c84610cd6 0x189444284c113e6 0xa541528e3b0d36))) (q (q (w 0x21e45f28803111a 0xe14686880284e7 0x223414a82731636 0x22ae326887e84e7) (w 0x216c36784891306 0x193442d44899106 0x27ca51dc88304e6 0x183c44285a30982)) (q (w 0x2ba629d869b0466 0xf6c1f280cb13e5 0x85c1978c9b0d5e 0x2ba43f18aa50c46) (w 0x2f944018a3b10fe 0x9cc42d848910f2 0x1a6c312887b1112 0x32e4418e3b111a)))) (q (q (q (w 0x32c42381b91559 0x31244478e351106 0x6e61528d5c8197 0x10444183bd08b1) (w 0x200c4198aad10f2 0x2ad40a888810126 0xdb44c8888f02b2 0x216c41280cb0f7e)) (q (w 0x6e442d80bd0372 0x2e1a020c0cb0f7e 0x82c2bd842700d2 0x33f4401887907aa) (w 0x20c43df815b14f6 0x17cc6ce84e5156a 0x20944da8129155a 0x220a05ec2950082))) (q (q (w 0x73c2c08df10b36 0x2a9436340cb9102 0xaf417982f10196 0xb74152887b1112) (w 0xa4590857b00d2 0x220443c820b111a 0x32b403586d88373 0xca41a284270f36)) (q (w 0x82c2bd80290372 0x3ec0ad80ff1006 0x21ec444812902be 0xdb44c887bf052a) (w 0x2f41c28879054a 0x1b920dcc0f505ba 0x6440ed80d3008a 0xbcc17881030196))))) (q (q (q (q (w 0xaf4311802902f2 0x5f421380690652 0xa9443d8881162e 0x82c1ea888d090e) (w 0x11d42b4404590f2 0x12c41c18803008a 0xa5402080f50372 0x2f44c887bf070a)) (q (w 0x2c9a022c2a506da 0x2f614a804108f2 0x20c413b809719c9 0x20941698045017a) (w 0x15644404045852a 0x26642d1855d08c2 0xa541c1812900ca 0x10441280450832))) (q (q (w 0x356c55680410cea 0x14543034041910a 0x1060208d86808b 0x321c30785811b89) (w 0x8cc31187be80cb 0x24c42d180650472 0x223454a88030842 0x1822032ca611102)) (q (w 0x16341df80bd8306 0x34e0148c3e8197 0x3d6008845b1a55 0x162430084cd0d55) (w 0x4cc41780d28307 0x34e2d7820d127a 0x2120c8c6cb196d 0x1562042c3550a7e)))) (q (q (q (w 0xf7436e41b98266 0x21dc6b387be839f 0x93c69041db8082 0x27c11b89550586) (w 0x250440181db0716 0x21dc6c688791aba 0x2984440888d0082 0x363443c83511106)) (q (w 0x2984440804110ee 0x30d20edcd5d1106 0xb0c69582a308b6 0xd441c586ff1bae) (w 0x3742127c09f0082 0x221c12787bf0272 0x21e42d68d5d03b6 0x22345308881135a))) (q (q (w 0x76e02088771106 0x2772127c52d13a9 0x76c55642738b06 0xb4e3658c0483b7) (w 0x15642c684eb0c01 0x2ffc4e1813f0fc6 0x21dc41283510d96 0x22340ed888f0082)) (q (w 0x35741c588830b56 0xcbe0cc81c885e7 0xd4c04c824f12ed 0x331430382270f36) (w 0x220c06889f90a2a 0x13a40ed888f1aba 0x200c62387e3045a 0x21dc1798879124a)))))))) (q (q (q (q (q (q (q (w 0x220c2d5888d0082 0x11a4593888685e7 0x31e42ac828108c2 0x16ac17987bf0272) (w 0x76c447804110ee 0x122c41342f39106 0xa437586e10102 0xd1609c817d03be)) (q (w 0xef643c8cc30fc5 0x1b9420ccc95020a 0x20941a284b30a32 0x3574152887b1112) (w 0x200c17981db111e 0xa40bc8bcf0926 0x5f40ef86030b46 0x21dc44187bf0272))) (q (q (w 0x1b821a2c88d0082 0x147c28e84b30832 0xa42d181df068a 0x180c5e7817d02f2) (w 0xa9443d8889104a 0xbcc0ed888f1aba 0x1efc24988030272 0x223402088771106)) (q (w 0x89410c81a6868b 0x1efc44483450bfa 0x223402088771106 0x89410c83bc834f) (w 0x69c30086090b46 0x357441284931006 0x220c3df81db111e 0x93c6458cc4834f)))) (q (q (q (w 0x21e43cd871b1986 0x220c41282250446 0x223c4fc87bf1aba 0x11940f4421983b6) (w 0x3c6418d43104e 0x5f40bc802903be 0x378c3f188030432 0x4e40d385890b1a)) (q (w 0x21dc43d88890f7e 0x223c6ae82a50082 0x69e441888d03b6 0x1b842a2884b1a85) (w 0x2aac0f442198276 0x76c4478d5d054a 0x192422a41e99106 0x423381df091e))) (q (q (w 0x3c40598c0a868b 0x8b41a9809901e6 0x357467c887e877b 0x1e6a20cc1db111e) (w 0x220c289851f077a 0x7a420c86071aba 0x69c0ed888f13f2 0x2234441858d0fc6)) (q (w 0x10663658d3e83d3 0x106422ac92510f1 0x21dc41281e91006 0x76c4478d5d0082) (w 0x220c2c687e3034e 0x93c1de41e9911a 0x200c3cd824f93f2 0x106443c8213044e))))) (q (q (q (q (w 0x20942c687e303d2 0x76c4478d5d1106 0x35720f4c1a7111a 0x93e0ed888f049e) (w 0x87c62385a50195 0x30bc3cd824f0fc6 0x21dc43d89251006 0xbcc441888d0082)) (q (w 0x1f8a127c1e9034e 0x1b2c20c8bff17ea 0x76c4478d5d104a 0x7a60f481a71106) (w 0x93e0f4824f10f1 0x69c0ed80d1111d 0x1b2c5ff40d1849e 0x357440180d110f2))) (q (q (w 0x3460d381db111e 0x21dc06881e908a9 0x34662488830082 0x3420d3c351160d) (w 0x6b419941db8632 0x6b606885f703b6 0x200c4468aa511a1 0x3441008239048a)) (q (w 0x7a643c81ad111e 0x223c020831310ed 0x61a127caa5035a 0x33140f880af1812) (w 0x3444238a150c1e 0x26451580c50182 0x200c3cd8541180e 0x34412782050436)))) (q (q (q (w 0x168c60940af8fc6 0x10443b853b190e 0x2bc06881ad111e 0xbdc26f424f911a) (w 0x150447684311a12 0x200c49885a30c1e 0x166c156824f1376 0x3445308881131a)) (q (w 0x223c020887707c2 0x223405781b1035a 0x192057c87903d2 0x21dc1f080d10a76) (w 0x216c45580658082 0x21e40d6888f015e 0x1941408a80815f 0x2b34335846106f2))) (q (q (w 0x220409c888d1522 0xf8405787bf14c2 0x216c43c804110ee 0x174c54b888080cb) (w 0x34402088770b46 0x2bc3df80d119e6 0x1b120d6c065111e 0x21dc1ea83df1316)) (q (w 0x6b40f4c0d10082 0x223c36488790cea 0x216c6fa80d100ca 0x4c41058cea80cb) (w 0x115c65c416d82da 0x383429d889312ba 0x1b2433d8a61108e 0x34043cd41ad81a2)))))) (q (q (q (q (q (w 0x38345428c230652 0x7a403280af0f7e 0x21e40d680d10d92 0x2a444388acc80cb) (w 0x21dc4408139111a 0x223c1f08a610082 0x21e443b888700ca 0x19605787bf0082)) (q (w 0x21dc1f08bc11891 0x2bc3df804110f2 0x82c21341ad80ca 0x7a434688030652) (w 0x33cc33a88ed0bb6 0x6b444786c91866 0x21e405787bf00ca 0x2d34346406581a2))) (q (q (w 0x2aec42380af8cf6 0x34403286cf104a 0x209429480ae835b 0x2be06880650d9e) (w 0x1734662875b1b0d 0x6b40578aad0c16 0x19444780d1104a 0x26ec71b8802815f)) (q (w 0x10443b806501a2 0x22020d6cc49015e 0x2ab20f4c9431376 0x2e8442341ad835a) (w 0x19436789bb1006 0x6b4020887701a2 0x34a2127cc49015e 0x19ac2b842f3826a)))) (q (q (q (w 0xe441a9868e8627 0x31fc532879b0cbe 0xe9c401823f184e 0x4e434d86af1376) (w 0x166c440888d0fc6 0x2aec127887f14c2 0x5cc05781ad0b02 0x1b3c0208877104a)) (q (w 0x7a2057c0d100ca 0x10443b8a611a0e 0x76c44786cf1472 0x17dc0328421133e) (w 0x10605787bf01a2 0x1962ed8233190d 0x132c30382e11115 0x2d8457889ab15ae))) (q (q (w 0xf9c109842711a2 0x3462eb8a66815f 0xf542078adf101d 0x76e2eb8d04835b) (w 0x23da0f4c5cd12bd 0x93e320868d0cee 0xb8647a864911c5 0x33fa18cc53b0c35)) (q (w 0x133c26843338a76 0x1046a78c2a86f3 0xe9c0b9883d14ae 0x17342eb8b40877b) (w 0x164c2948b408833 0x115669b86110c2a 0x12ea095c12b1705 0x2641c644598cea))))) (q (q (q (q (w 0x1eac244c1870312 0x10942108201041e 0xdb409481310f9e 0xdd4615810307be) (w 0x20aa245c35707be 0x117468481e71b92 0x204c0a78d1b007a 0xf6156859b0242)) (q (w 0x117c3b980b9065d 0x26461e80870862 0x61c0c48037071a 0x484156859b007a) (w 0x122c409842106da 0x2b141ee8bfc806f 0x1c4438786f90226 0x50a01ec02d04ea))) (q (q (w 0x89c21240b99b76 0x122448a87ab07c2 0xdc48081211296 0x54c210836d045a) (w 0xde1dc848b1026 0x16344e7894b1229 0x1fcc1dc848b1026 0x25bc4804037806e)) (q (w 0xee42458813006e 0x295c4cd8ce0806f 0x74c0a78d1a83cf 0x20ac7198772855b) (w 0x66c0ce819905b6 0x8bc42286fd03fa 0xcbe05980b1055a 0x7d406081010ee5)))) (q (q (q (w 0x7c44fb882a8863 0x1dca0f8c0b3018a 0x31e20b0c2d902c2 0xf241a483270502) (w 0x21144fd88b314ae 0x122e11284288793 0x309441589f91229 0x20aa258c66b0a16)) (q (w 0x133e4fc84bb8bd2 0x168c48984b10791 0xab43e784cf122a 0x7c40fd8161113a) (w 0x8bc05681c50862 0x20aa1e4c0b30382 0x1dca258c5cf0bb2 0x23d4268c16302ba))) (q (q (w 0x7ec25889010792 0x2cc117843103e2 0x7160e081c5015a 0x7c62f285df1055) (w 0x10921e4c9ad1225 0x2c41e64431844a 0x21140e28401073e 0x39428841c58162)) (q (w 0xc6c191806701cb 0x58c00e81fd08fa 0x285c0e58773033a 0x30c0e280ad045e) (w 0x7da23ec0b303e2 0x7c423e81c309a2 0x30c05680b3045e 0x13464d6889c88fb))))))) (q (q (q (q (q (q (w 0x7dc5248161122a 0x70c489882b1202 0x3c20e1c5970b36 0x144218bc52b062e) (w 0x2454340832701ce 0x227418b890113f6 0x15403180610f9e 0x740f582ad02c2)) (q (w 0x30c0e18a170ee6 0x2cc05681c5045e 0x1640724063833a 0x19c27e80f080b3) (w 0xc6c191831500b2 0x67400e806303fa 0x70c50b81cb0ee6 0x71405680b3045e))) (q (q (w 0x16623e88f50186 0x5843e789fb1139 0x8bc18a82b5065e 0x245447a80c3015a) (w 0x165c51640639202 0x15c53984d080cf 0x18c07840e381c6 0x23d4061891301c6)) (q (w 0x2404267891508fa 0x20ac27f850b0962 0x2cc11781c500ce 0xf2444e406380b2) (w 0x18c3b982d901c7 0x133c25889151202 0x2cc23e88f500b2 0x17a40fd4059815a)))) (q (q (q (w 0x2b0c59a4063882a 0x104444e89ad11ea 0x66c42285eb03ee 0x211420880e281cb) (w 0x7d40b084d081c7 0x3940f888f501c6 0x244c4808063122a 0xb6c0cd81cb0b36)) (q (w 0x2b4058884500b2 0x714033882b018a 0x1f3a02cc0b3045e 0x22740fa82ad18f2) (w 0x15c3b982d90332 0xd2407883270502 0x13fc47a8a7905b6 0x2b42d181f10a16))) (q (q (w 0x714033882b018a 0x22cc20080b3045e 0x15e42280b100b2 0x154030850301e1) (w 0x7f41a481990ee6 0x100402b85eb03f6 0x20ac06280591166 0x2c4117884500ce)) (q (w 0x15e0e280ad0166 0x71421d82bd0721 0x18402a80b104fe 0x227409081bd1166) (w 0x104267891502c2 0x3040fd81f50252 0x8bc056811d0ee6 0xd540598057037e))))) (q (q (q (q (w 0x245444e81bd1166 0x7d4267812902c2 0x6fc059822f03f6 0x4743b980c10082) (w 0x251a02cc0ad00ae 0x6fc11781f70252 0x4743b980c10082 0x22741ea80ad00ae)) (q (w 0x2c442280590822 0x7c40f688f480c7 0x22cc44e891500c6 0x1642008411082a) (w 0x15c09087cf0082 0x15e05980b1108a 0x8bc0e08bb914ad 0x18e4fc882a80b3))) (q (q (w 0x244c4e789150b3e 0x71c0e483a70b02 0x15c11780c5023a 0x13fc41540e38332) (w 0x34e42bc80ef09ae 0x47442281c70392 0x15c11780e303ee 0x14ac2ce40e38332)) (q (w 0x39e2058a5681cb 0x39c459822502f9 0x3bc03480e51202 0x1f3c51881c901d2) (w 0x7bc0f980fb18a2 0x21140718129055a 0x38e0cc8057045e 0x18a072c5790975)))) (q (q (q (w 0x8bc07281fb018a 0x10c2031c9150b3e 0xf8403140e5874e 0x17640fd406381ca) (w 0x18c480859d018a 0x3ec3e7889d0392 0x15c11782ad02b6 0x20aa031c0e30332)) (q (w 0x3140fc85790b3e 0x396117819903ea 0x18c072811d0391 0x38c0cc8057045e) (w 0x15e426b882a80c7 0x3bc07d84ff0392 0x30c19e81fb03ea 0x211403188b314ae))) (q (q (w 0x38c0cc8057045e 0x18c08e81c680c7 0x15e02b822f0332 0x18e23a8d2f0939) (w 0x283a061c3ef1a49 0x55c5f840e38b32 0x3a651a89ec81cb 0x19e20b0c089177d)) (q (w 0x173c2bf41c18866 0xa2456883108387 0x7161f883090cde 0x71e2ee89b709f1) (w 0x43c1fd83b11855 0x1d2461f80d30e76 0x1a442a184690306 0x31842aa882f0ab2)))))) (q (q (q (q (q (w 0xd5c09c83770512 0x7be136827a83d7 0x50a0f8c24b1821 0xc1c6a24143805a) (w 0x7ce1ab894706ee 0xc320fbc5dd0ac5 0x163450d41fb8b32 0x1b9213dc951078a)) (q (w 0x34c5ea42ad8056 0x181c26584eb0096 0x5f42d78bcf127a 0x35a2069c20d0052) (w 0x7d215ac4b318b2 0x2e5a184c1f90a1a 0x326c13686d309a6 0x337c0b88c551966))) (q (q (w 0xc36020810d078a 0x38a188c35b1901 0xc5622d852f1a3e 0x2f341a68b8f0cd1) (w 0x14ec367838506a2 0xc6e23a8b6c862f 0xc8e18b853b1b06 0x1212197c34b0da9)) (q (w 0x38dc62f85f50eb6 0x12d425c87450b32 0x4400a853b0d9e 0xcc08a433d8646) (w 0x5c2c980338a9e 0x11c4483434988b6 0x10bc21c8bca8697 0x185411f8a4d0d1a)))) (q (q (q (w 0x1b3c5d28507182e 0xd2c18b80110a76 0x14ec5b6845b0692 0x18542bc8616862f) (w 0x25441ad830c8693 0xcf418b430d8082 0x9ac18643178646 0x191c3c7426b99be)) (q (w 0xc6422883330b8e 0x514263801d0042 0xc3636784091c4a 0x1144191c453092d) (w 0x14ec263801d0042 0x1e4c09989f08667 0xcf610087e10f5e 0xd2e4f586771b05))) (q (q (w 0x25721a6c53b0d9e 0x354c28588930a92 0x1b3c1a68351150a 0x1f3a199c3330a76) (w 0xa545ee434d8c82 0x19a416782f50d06 0x1b3c1a88a85179a 0xa7431a8a7c85eb)) (q (w 0x5e4086833c8793 0x153408081291b0a 0x130c0508041022a 0x19a4168863d08f2) (w 0xd2410088370bee 0x27ac1e4895d0afa 0x164c63b84bf05ea 0xcf629d86cf19ba))))) (q (q (q (q (w 0x10e41ff8a4716cd 0xc3419e8bcd086e 0x38dc29d834919ba 0x1b3c2c9895d0afa) (w 0x1a141678668867b 0x1b3c4f5833d0d06 0xccc25f830d0a76 0x389417a8e28859f)) (q (w 0x23d217ac6cf097e 0x14ec3678351049e 0x2d0429d86cf0696 0x93e18b82cf05ea) (w 0x59c0af8e2f0645 0x842288496859f 0xb3c527875d003a 0x293c3ae42f59c4e))) (q (q (w 0xbd2186c15f14a6 0x172c4ae42f58a76 0xbd471384c71b4a 0x93e18b86cf049e) (w 0x166422b81270a9d 0xbd600f8a6b106e 0xe1419782cf156d 0xbd46c1853b0d9e)) (q (w 0x57c25b432392da 0xbd617a832302ce 0x298c0fd82511bcd 0x1a0a191c6cf106e) (w 0x1014542832f119a 0x1b3c1c28351136a 0xc7c501432f896a 0xcbc3ad83830542)))) (q (q (q (w 0x10240938859003e 0x7ec71b82510bea 0x20dc3a2859914c6 0x12d425c82f50646) (w 0x93e3678317049e 0x184c2fa89b91af9 0x14d425c84b50d9e 0x1f40be42a18b32)) (q (w 0x358217ac7c910ca 0x26d418bc833052a 0x4cc17a838506a2 0x80412882530f92) (w 0x238c4068d970542 0xa8411f8d368543 0x26d2150c24f0d9e 0x94c10082f5070a))) (q (q (w 0x1f2411f880d0266 0xc5a18fc8e304a2 0xbd418f838506a2 0x1f2440681331b2e) (w 0x804128823f04a6 0xbc467b42f591c6 0x332c14a844317ba 0x20e46be838506a2)) (q (w 0x2a6c47843178d9e 0xf542038409101a 0x9ae13587ec863f 0xc5e12782f5062d) (w 0x1b3c71281451ac5 0x7fc4fb87ec8647 0x184c2a087a500fa 0x10458d85cf10ca))))))))) (q (q (q (q (q (q (q (q (w 0x156203ec7c90d9e 0x4cc2e08af30c4e 0x358c2948e1c865f 0x9ac367859b00fa) (w 0xcbc4068b1b10ca 0xc8c478831711d2 0x23bc45f87c9063e 0xa8417a804111c6)) (q (w 0xc7c477407d849e 0x9ac6028d7c84d7 0x1b3c47182f500fa 0x393c6b1407d849e) (w 0x28a135ca6d1a6e 0xd446cb8bed052a 0x9441298b7b070a 0x93c367807d04d6))) (q (q (w 0x52c08d8ca680fb 0x9ae173836a8147 0x29fa150c3c31936 0x8c419f8b6714ae) (w 0xc5e71187c485eb 0x199218fc64111e9 0xc8e26685210eae 0xfda197cd910fe9)) (q (w 0x162464f4333985a 0x1c7439a83f6867b 0xf2608786508697 0xffe6f78cd51b71) (w 0x10161b281071871 0x2e52208c5e11aed 0x10c45c442f8d26 0x10de21783648863)))) (q (q (q (w 0xb3a21cc4570b8d 0x101c65d447d96da 0x12ee10e8b64896b 0x1b6a266c53b09b5) (w 0xb3c4b644cf9382 0x32e2b680ca859f 0x2322268c5a51b7d 0x39e450744db878a)) (q (w 0xee461544e5802e 0x504233855889fb 0x140e67d811288cf 0x127431d8501093d) (w 0xa3617f828c8a03 0x32f40a0802d0dbd 0x21341b1836519ea 0xdb400289e506ee))) (q (q (w 0xd5c15342ff86ae 0x2baa283c3b9054f 0xf84283450d82a6 0xf7c10987328a23) (w 0x14666b98b6c8a2b 0x21ca28ec13916f1 0x184280452b99ae 0x14ac42f406180aa)) (q (w 0x14ae1db8b488a03 0x1cca2a6cabd128d 0x143c0be456987be 0xf0c68186ac8ae3) (w 0x15f664b87208af7 0xdb400282691856 0x175447a457f86ae 0xf84399459d9026))))) (q (q (q (q (w 0x73e1eb81ce8b9f 0x37a46838deb0b8d 0x17ae21088011aa2 0x168c2f38a331001) (w 0x17ce43a88730b1a 0x120a2fecaf51b05 0x157c60e85fd0b92 0x120e43a85f30d96)) (q (w 0x120c49f8ac90f89 0x19843a6448390ea 0x4445ed86d91872 0x1ac4348869d0212) (w 0xf145d586af1856 0x258c400410986ae 0x184e4398a5f0be7 0x42435784eb147d))) (q (q (w 0x1804020861b878a 0x120c43386130b46 0x21bc43088730b1a 0x54c181448390ea) (w 0x184e56a8d828607 0x484311c9cb16f5 0x4844e546358b8e 0x91c1aa89768cef)) (q (w 0x27f44e588648cf3 0x181c08185130cf2 0x4c40be806902f2 0x171c31a87bd041a) (w 0x179c2f185dd1002 0x120c3f086130b46 0x15ec4c3461390ea 0x2c9c436804108d2)))) (q (q (q (w 0xa041f483ef0306 0x1e841ba869108c2 0x25142aa84d10ab2 0x21bc43085af027e) (w 0x24dc1c8463590e6 0x1c6c07485c708ae 0x27e411888210d96 0xe5435786798b02)) (q (w 0x11a4250439586da 0x1cd439c87230e32 0x1a440c1839507f6 0x25142aa8051060e) (w 0x218426885590f42 0x18d4400842110de 0x1f84439861310ce 0xc221cac8750906))) (q (q (w 0x171c3b886818332 0x61c4e5811f0112 0x10443de811f8242 0xdd2208c1290272) (w 0x103c2088945072a 0x219c31a88010462 0x120c3f088750c26 0x1a0e4a38040872b)) (q (w 0x395c1bb862b03c5 0xe542d586830d26 0x78e3098867090e 0x18d4400836d0cf1) (w 0xddc1ab8040872b 0x1aac1748ae3060e 0x1a0c0f183950d5e 0x18d4439842110de)))))) (q (q (q (q (q (w 0x219c24187e110ea 0x8c420784110c26 0x184c43386351002 0x78e24187e110ea) (w 0x18d440085a312c5 0xe5643a861310ce 0x295c358867d1339 0x1b2c1308355074e)) (q (w 0x1804289851f0f32 0x20044398821072a 0x1f8430988670c6a 0x78c43288750906) (w 0xd8c0b98142872b 0x1041c883571856 0x1ef20a1c36d074e 0x1e6417a8b9b0242))) (q (q (w 0x3a40a182611516 0x200411888210d96 0x219c3f084670c6a 0x16040f188650c26) (w 0x3a643a8483072a 0xa40be81df0431 0x1d041a241438272 0xb6c65885c683bf)) (q (w 0x27bc06380c914ae 0x943b88ba903fa 0x48419081df0432 0x316425981430f7a) (w 0x168c2d585f90bf6 0x160c2c489f901d2 0x78c43283950b02 0x18d4400840f0462)))) (q (q (q (w 0x1f84439861310ce 0x208443788610906 0xc5c42e40c990ea 0x34e09980d281d3) (w 0x1d6c6c141df905e 0x208438d89f90b8e 0x78e439858d0fc2 0x31740908ab10311)) (q (w 0x10843de89690486 0x77c400421990ba 0x864243886f03c6 0x3a4439858d0fc2) (w 0x16bc2f941e38b02 0x1d720f1c1e30b46 0x57c529899703ee 0x57e5a28bf90ee2))) (q (q (w 0x16343f081e310ce 0x20842c080e910e6 0x20840af40e990ba 0x2b242e3415f90ba) (w 0xc5c0af859f0b2e 0x9ec020415f90ba 0x21cc40f87bd03c7 0x57e42e815f0fc2)) (q (w 0x20040fbc5e91ad9 0x9862d18603040e 0x9842f681511231 0x21742fb87bd0322) (w 0x21ca0c8c15f01d2 0x1e620c8c19103c6 0x16bc3018211176e 0x246455881511002))))) (q (q (q (q (w 0x1ef44b482430242 0x219c074885d0842 0x78e0af81910fc2 0x36c2108cb671605) (w 0x2cc68842618bd2 0x88c28987991852 0x168c2e386030c02 0x208436589630e36)) (q (w 0x124c40089f90462 0x219c0c887e103c6 0x217420480e902be 0x5ea064c8750192) (w 0x385a03bc077021e 0x3a630a86170bae 0x21a45bd83191b05 0x32641088750192))) (q (q (w 0x32443389bb0bd5 0x57e127885d0d9e 0x360c2e58439035d 0x57c3678e1712ba) (w 0x127c4c080a08323 0x1744237825116da 0x57c0c88a6d03ba 0xcca050c6cf0a76)) (q (w 0x189c39a877718fa 0x2774391871f0c82 0x309430184cb0b06 0x42a0afc9310562) (w 0x1e641aa80c51a3a 0x20043f082010446 0xf540ef89ff02be 0x219c50f88731262)))) (q (q (q (w 0x21bc43087bd0bfa 0x21a424386b30842 0x149427480c90142 0x15642308b6c8323) (w 0x1e620eec1291752 0x47c06287e1043a 0x80425f81dd03fa 0x134431389dc83c7)) (q (w 0x16343f041fd8ab2 0x25a43018c9d05eb 0x5cc21089bb03aa 0x1acc50f88671262) (w 0x180a0eac1290192 0x8dc0f1811f05ea 0x7f409481d51002 0xac4498818307aa))) (q (q (w 0x2184439869b184a 0x149427484bf10de 0x219c3598a1f0322 0x78e05088690192) (w 0x1aa42b08b6d1761 0x14940c881e308de 0x1dc46228d828323 0x14945b6849f0112)) (q (w 0xa1a0f1c1910a0a 0x1ef459b885d08fa 0x20842f2880103c6 0x149406480a110d2) (w 0x42a0f1c1910a0a 0x1e6418483550332 0x1f8410082230252 0x27fc0af81fd07aa))))))) (q (q (q (q (q (q (w 0x309415881831262 0x21bc43088730d36 0x168c29284e90842 0x64435985ef03a6) (w 0x21a406481e310ce 0x12ec3f0415f8142 0xf5404d811f0f32 0x21cc498849f03ba)) (q (w 0x57c3de82370192 0x14140f188670bde 0x21a435981910b46 0x149425f80c90142) (w 0x324498887282bf 0xfcc10c8bae8323 0x21a42da85810322 0x14320c8c0c90142))) (q (q (w 0xc6c16741dd88de 0x2df442e85131b06 0x21a44108191166e 0x1dc20f1c0c90142) (w 0x360c4b68c4502ae 0x21a435287bd18ba 0x78e0f180c90142 0x1acc0f185f10bf9)) (q (w 0x32405081d302be 0x75427781fc83c7 0x60c5b782b10c02 0x1a6c0ef87bd0322) (w 0x21840f1886710e6 0x21a42da848710de 0x261a0c8c0c90142 0x287c1588183191a)))) (q (q (q (w 0x1acc437886110ce 0x1a6c35586af05d2 0x25fc53841d58192 0x168c2fe41e39262) (w 0x324437886103c6 0x21aa0fec2e90322 0x1abc0ea81fd0cc2 0x1a6c05088690d56)) (q (w 0x39143f041d58192 0x2c24111821d0f7a 0xc3c22b871d0eaa 0x2dbc3018601191a) (w 0x15ac2d389ab0b8e 0xba40af848710de 0x28443486ab0d5e 0x18020fec0c90d36))) (q (q (w 0x7f40ea84ef0b62 0x75606480a110d2 0x88c3cc83550215 0x14c422b89370f7a) (w 0x64440080a110d2 0x88c042879883fb 0x48409287bd0ee2 0x285c0fe85c700ce)) (q (w 0x8c40af80a110d2 0x327210cc1911002 0x88c3de8c5d1752 0x1a2421a853f0f32) (w 0x1ab419f865f0d0e 0x19ac10c83a714ae 0x20842d88b1d16de 0x32434d81911002))))) (q (q (q (q (w 0x7542c687e10b02 0x1dc210cc0a110d2 0x171c044819d0202 0x4845d48457030e) (w 0x40210ecc5d126e 0xf2c05d4287823a 0x12e411880671a12 0x21745a288668177)) (q (w 0x5e40388abd0faa 0x88c05d810302fe 0xa1c3b880850f32 0x864259874d033a) (w 0x21bc2c488610b06 0x1f84118821d0f7a 0x160405088690b1a 0x57c0c8880103aa))) (q (q (w 0x17c23b89d6833b 0x10040bf80690932 0x199c0fe87710206 0x14c422b8a891396) (w 0x1acc410819d0b8e 0x8c410e87bd0192 0x284434858d0fc2 0x64440081d50b02)) (q (w 0x7f4504405f82be 0x8743de8a891396 0x21a42c687e10462 0x20040ea85810142) (w 0x30aa0cec15f0322 0x1042fd82a103c6 0x16242c1810302f2 0x1ab431089e083fb)))) (q (q (q (w 0x19c43583a70082 0x21740ce85c703fa 0x218402f8129178e 0x864064869b10de) (w 0x1f84118821d0f7a 0x160405088690b1a 0x57c0c8880103aa 0x16042c687e117f2)) (q (w 0x21cc050886903aa 0x286528851880bf 0x31c2057c5b5015d 0x16bc0ef415f9af6) (w 0x264c23c8d828323 0x115c2a788d70112 0x5b61ef816c833b 0x75642f83b90081))) (q (q (w 0x42a0efc5ab0089 0x219403887990a66 0x7f6430850f0db2 0x1e64059822f1b8d) (w 0x3164303851301ba 0x21bc430832903fa 0x4b402184b90992 0x37603481331002)) (q (w 0x7f65f48e2d0b8d 0xc046db8d6f06c9 0x180a10cc4250852 0x3043b842878b06) (w 0xbb417c8a191aca 0x6640cd8a57079a 0x2cc41081c903a2 0x73469c81f4859f)))))) (q (q (q (q (q (w 0x3bc02a83410336 0x4743b880c11b8e 0x20845ba82cf024a 0x4cc0bc40558166) (w 0x176c2e9880110ce 0x1b24074860d0402 0x85c0868db681d3 0x2e5416f8cce839b)) (q (w 0xb3e1da883f0852 0x5e2174c15712d9 0x319a176c8990a3a 0x260a07ccb0d01f2) (w 0x94429d86cf174e 0x24c427b895685eb 0x5ea18bc69b0d6e 0x1ec0ff431b957a))) (q (q (w 0xcce32488f48643 0x2bf4020434580fa 0x8fc3f7880f0a3a 0xe561a288990496) (w 0xd742698c7b11e9 0x2b7c35785c30b76 0x203c34d8c9b1266 0xbf4206840b11fe)) (q (w 0xf541d388fd077a 0x23e41ca8443088a 0xd1444c86cf1186 0x24c447f435d86a2) (w 0x23f41ea85a30832 0x9446028d0708aa 0x1dac2e243958d9e 0xec45a087250ad6)))) (q (q (q (w 0x2d4c053800b0a52 0x1fbc18585a309ee 0x254434d8a911262 0x4d420088fd05ba) (w 0x251c1b988ff101e 0xf540d68ac7139a 0x230c41e88f90bee 0x1f2c02083570d9e)) (q (w 0x29e1a28899072a 0x2a44498866d0015 0x176c66143cd8d36 0x4d45f183cd11fe) (w 0x27344a38373101e 0xd5c461883d11f2 0x41c6a089e1005a 0xef417e83a71856))) (q (q (w 0xd1444c804111fa 0x29c22083950f96 0xdce43383510d9e 0x23d41f48dcd11ed) (w 0x176c29a880f034e 0x230c47c8beb0832 0xf3617e83570d9e 0xfac5c181c111ed)) (q (w 0xdcc1e688ff1afe 0x350408383bd05fa 0x278461588fd005a 0x23e40538441074e) (w 0xd4436788c3107a 0x1f2c1ae804106ae 0xd1444c8867072a 0x8fc6a082ec814f))))) (q (q (q (q (w 0x29c176c2010496 0x219c1ca87cb0082 0x5cc17640a7868a 0x2a1c1f7857c85db) (w 0x203c28e8adf07d2 0x254413487ef146e 0xd5c1c882ed11fa 0x1b3c461883d11f2)) (q (w 0x29c15283451132 0x43c6bc42ed82e6 0x4262c6810885fb 0x4242d5861b0c01) (w 0x142c686af0cb2 0x109a084c3c506da 0x4146d1435d87be 0x1b6409b8176820b))) (q (q (w 0x65a052c0a501b2 0x2940da81bb0ae6 0x1c94390835b0e0a 0xefc5208b8906ca) (w 0x204a052c10d042e 0x6f409887f31032 0xde01b87cf0a56 0x314c4098c190f9d)) (q (w 0xdc45986cf1c92 0x3662e9860a806f 0x244c44e80370081 0x5de29d80d9122a) (w 0x204c1f387330081 0x244c45981771ca6 0x257430786cf0402 0x5de06c89150a76)))) (q (q (q (w 0x6d66c1855b1b1d 0x1f445983b9017e 0x1040d78037113a 0x167441584571226) (w 0x24540bb85d10b96 0x36429d84870aa2 0x2fe408e84b6806f 0x1ee423a8b7e82ef)) (q (w 0x22cc4168315096e 0xca0ddc1fb168a 0x394c57d403388b6 0xdcc05f8d8e86e7) (w 0x265c08d87df1272 0x174c23a81fb0376 0x1046278a53061a 0x12da0ddc24f003e))) (q (q (w 0x2d140dd83151b26 0x93c22b81ae849f 0x1dcc320878e849f 0xce0dd8b450066) (w 0x93c0198a5112c9 0x173c45a40339c4e 0x183c48e86cf0402 0x172c29d80d912ba)) (q (w 0x246c0198a51113e 0xf4a0ddca510082 0xfcc45a8815047e 0x6d2127c947037a) (w 0x158c2ea88151832 0xcc44f824f0252 0xce22b80410a5e 0xce01980d91239)))))))) (q (q (q (q (q (q (w 0x36671381bb12c9 0x36422b81af0066 0xcc32080368067 0xde29d860e8067) (w 0x36636783511799 0x164c2cc8e2712c9 0x1b3c72440338066 0x8cc5a941af8a76)) (q (w 0x1e8432b8558836b 0x93e4bf8a908377 0x1d32186c5dd0d7d 0x43c0ba86d90996) (w 0xdce0198b92862b 0xe562cc8593159d 0x4f6142813d06ed 0xa161618cc90575))) (q (q (w 0xef61a886cb1615 0x19921e6c3b70849 0x1abc5ca83d389a6 0x2c744c3440b8772) (w 0x1b2c19f843c8823 0x10e60e78cee867f 0x4f41418c1f075d 0x230c47c886713ca)) (q (w 0xd5c207880f07aa 0x20f43658cc6827b 0x4f43f742839c52 0x100c14180410796) (w 0x4f446e8284827b 0x10b421582f905e2 0xdb4201840d0506 0x4f671488ff05a6)))) (q (q (q (w 0x2354490826d07a5 0xc7c47b4283858e 0xb1e4578e23050b 0x1acc09e838b1c51) (w 0x136c47e413d9132 0xd4436588dd0cbe 0x90c3f782850082 0x4f471488af1342)) (q (w 0x23da09ec8af058e 0xb1e47a86750c82 0x2d0410685e1101d 0x291428981a90c0e) (w 0x6b436285a30d1a 0x29c479804106ae 0x1b2c1528351058e 0x4f43e58899115e))) (q (q (w 0x9ec3f741a99c52 0x6b641e8a5711fa 0x6a44578e231bf9 0x10427181ac858f) (w 0xd1447982c7077a 0x4f43e588af0352 0x180c2d580ca827b 0x219c43485010fc2)) (q (w 0x6a634986ac8197 0x6b61e2858d1439 0x2caa163c5950fad 0x4e463c8c7d0c62) (w 0xc7e08782d38b5a 0xd163e38a830f2d 0xef63038a7518b1 0xf2e6fd806d0a4d))))) (q (q (q (q (w 0x644194810b1001 0x21cc42f88691bc2 0x21ca085c48710de 0x1f8410f88610196) (w 0x21cc2c6886910be 0x1f12065c5f70362 0x116436481fd0e8a 0x2dea0fec5db0836)) (q (w 0x106c3f089f9023e 0x21a4065898f02a2 0x1acc064894b03fa 0x106c592411f83a6) (w 0x378406e877087a7 0x104092817f02f2 0x37643982250206 0x139c17c83931b59))) (q (q (w 0x1dc405b845d03ca 0x144c06e8d83053a 0x1f8416c859f0c0e 0x179c0fb88670196) (w 0x89420d83830b46 0x217c0fe88690f7a 0x2e1205bc6b30192 0x14ec64340dd87a6)) (q (w 0x7f63128d8283cb 0x2dea0afc15f0849 0x1b240a2429d8066 0x17641198dc8828b) (w 0x217c34d8a431002 0xe4c12f88748727 0x166c14e886710e6 0x92c3678b508727)))) (q (q (q (w 0x2dea1c9c59b0726 0x161c3a443d380be 0x804357815f0b1e 0x21cc34d886110de) (w 0x176454a88008807 0x217c28084030c1e 0x14a412f887507a6 0x13a414e886710e6)) (q (w 0x21d2201c3930fc2 0x17c2808751139e 0x100c2c0839310e6 0x121c5bd439396f6) (w 0x75421880408807 0x7ec43587710206 0xb6420188651bfe 0x168c4ba85a110ba))) (q (q (w 0x21bc2e3853501c2 0x290c400839310c2 0xa7443388730d36 0x20040e183d310be) (w 0x1a6c1e9885f1486 0x38614e886710e6 0xa744338a9510e5 0x1b1c0cb802683ab)) (q (w 0x10a43828331075a 0x1ef43cc810502be 0x15ac50a8239047a 0x1f84439886110de) (w 0x219c28081d51002 0xf4c42f80e1053a 0x1a5c1b28040804f 0x57c2c387490956)))))) (q (q (q (w 0x7ec081869b0d5e 0x21bc01385c70992 0x1f841c9887310c2 0x38414e88670a02) (w 0x9e29d83d310be 0x28543de819d0b8d 0xe4c70b8201042e 0x3840ea88010fc2)) (q (w 0x9c29d83d310be 0x6743de402796f6 0x171c0fd810301d2 0x2dec29d860b0b9a) (w 0xe4c70b802710ea 0x155409c83f6804f 0x277463585430e7a 0x6941d886ae81c3))) (q (q (w 0x27742dc858301c2 0x108402f886508ca 0xac4612886110de 0x27fc34d81831262) (w 0x21a443984910b5a 0x7f413940e9804e 0x1244074885f1882 0xac4612886110de)) (w 0x9c43485ad0306 0x74c8730d36 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1491011),(4,905324690440110213),(5,170161456337575601869779096912309474443270),(6,1176501089039917271056484411686916),(7,19949194611137382822494212),(11,119860593524869),(14,119860593524871),(16,119860593524883),(17,702641815212294172),(19,15100870696),(20,17593863946245),(25,15101255881),(27,1013431976714641568),(28,8117414157133615939717),(29,17047003262),(30,144296340689155804304038070802436505927701),(32,52),(34,436900846203641888),(42,4462645157823357293384627022602280),(43,5866771761404971090020),(44,3914975527847423274356054047203469),(45,122607224676495),(46,113260906021007),(47,110513871978536),(48,8523377657286786998407),(49,8523364146486898344072),(50,1148541613997547677),(51,8080520668986331078804),(54,391835709717291015),(58,238713322386694149),(59,328791911534084101),(62,123708011634760),(63,562985690770677777),(66,7416460400330923974791),(70,55616491349508640773226512),(72,62871559003799854209179781),(80,8523409190180961697925),(81,869295344135118995),(82,1393940869088431678399028477996857713590738961),(83,1013427576855248936),(84,968386633316499591),(87,4685950429613471047711),(91,631416824402252478911513542696),(92,1906761920934667505250779770560516),(93,66195809783272061550067844),(94,2535541388632694783153534759567392),(95,571992890830741529),(97,16948995741288587545664319651470974980),(100,106114147401768),(101,7896071247041629847581),(102,69822882498108619330920513),(104,1153061707440578720),(105,309517049934625059449644195858),(107,67074706038837),(108,1062973220608024745),(109,9445746397715199697049),(110,77077212179052438385106984),(112,778590804504510143203671435431559478238015438962227920921),(113,123708816654469),(114,127008022667399),(115,7121303503895436451997),(116,6198678013752606261273),(117,8275485590898055752009130818682912),(118,1040445326866129032),(122,1035945575529382021),(124,28110698519834970200121348),(126,548888),(132,37782510923150869070675997),(133,20463342473752215923825240695189797636472559632409),(138,123708548612232),(139,17614339965350921695959654504300085273),(143,9408663728693328420904),(149,144296838723706290810476723457673614516228),(157,14647106643980540108804),(158,140202094542912),(161,4561042779112421436030262873390506371004497945),(162,140202833731774),(176,7416419867934277705863),(180,15101206595),(181,7895918115861831000198),(182,37782842869974101360107545),(183,77379554359465331444195487),(184,391835709247488007),(187,66498484149187421605634182),(193,563017030140936269),(200,37782843009597785577349145),(201,5719953972808401096545890828779538),(208,986374640124461203),(209,999920078253678749),(211,1148544912532709545),(212,68726724984883),(213,548905),(214,563003283292266516),(215,1013428127148810399),(218,9445746397714998091933),(219,14314894102872073764880),(220,423386198426509337),(221,8522967770889374326806),(222,571992890495377430),(224,77379775720396965341839517),(225,123709756268701),(226,572013781216280623),(227,5172559208745083154613084496306308),(230,292763115857354777),(231,14352044306644888641580),(236,427876601297051668),(237,9445881507354093674656),(238,968387732828315801),(239,436896997912944672),(241,172884213733439056668080114705259582291998),(242,1013431975439237277),(243,36557684857128993526488914619855372424),(244,9408852908469007163545),(245,1405117106305249999676573964665131479547158553),(246,4685864843627626668057),(247,2535563674272599466825920662413334),(248,1153045214564720797),(249,17614360195764928077464281604348329988),(251,9408843892470236569640),(253,123708817088660),(254,1376359),(255,238706724847099912),(264,77076142290424057174417565),(268,17614096554156082120668584334258864148),(270,4462640204854274332248898251464744),(282,828750302903738504),(292,1153045213155139729),(295,21104030006664844438919634463823945772),(300,218259904036963),(301,224307217989731),(302,213861857525859),(303,140202833838287),(304,77076658808251026444042385),(308,562979093835259945),(309,490925348289355796),(314,10773348923201055662084),(316,3210048755436209037334),(317,563003283292266521),(318,9408879931164470280256),(319,11544076420),(321,13429792686745225437225),(322,15436791894),(323,563003286044237856),(326,1182078347511094949242299233910569138758418471),(335,1012666085185398941849200246788),(336,572025875709927444),(337,1035927981531652230),(339,2398355985748178935849),(341,9445881507352818213009),(342,178283314409024569946511843334),(344,572025878663061551),(346,67798659881706363680014104443079622673),(355,684626316519809057),(358,1806001728584532012),(359,562985691106353184),(361,38386973832958182785490948),(362,441403896880578610),(363,12685009052),(364,100615985537171),(365,102266259734690),(368,14362935382),(370,30830818381368988665061396),(372,1040449724912705671),(374,8301998709598199390233),(375,140753461969069),(377,328793011045695495),(378,68009493836259363757695112),(381,1335422),(382,238718270792998917),(383,262473816915472123455556984870),(385,7932969247588931018900),(386,38388006918186353922916405),(388,7637807818416556556438),(390,1153061708313092311),(392,549493036447866899),(393,131404458352765),(394,1182071540700742911100902374766373612128714758),(395,21104029996758301810123584488713207838),(396,9408879932814342496418),(397,119988322814681399993368580),(398,113260906135695),(399,314466089639593440526574231573),(400,328791911802544145),(401,32946918298147842523758608),(402,131402243891334),(407,15436316700),(409,14362001481),(414,2576175538225075449395465035399212),(415,9408708776786176442543),(416,102266460979345),(418,376377903048437385686906208264),(420,1153045214363517088),(421,262462633466165444101101944862),(422,10201391128),(430,292764215570333727),(436,5839020087),(439,140203236384969),(441,123709488103488),(444,68727664648261),(447,1013430326641549465),(458,1013431426019229760),(459,8302016732800453058632),(461,5839020054),(464,2555846072693502838372161886076950),(465,1013398437515255836),(469,436884902144081949),(470,572025876515348512),(471,262463237633904823839481896966),(473,68725651234845),(477,13503588686185123004494),(478,8032143720095996112946961548836881),(480,8523220013702877814871),(483,8486502191234996043910),(484,2150158270771006118239077379776518),(485,123615875086331373792002073),(486,292768064196575261),(487,140200551833772),(489,12953387048),(510,311992928758686608703401328670),(511,122106193731489567057715232),(512,869299742987010207),(514,2028404386586195586886435954958342),(517,110016861820443816769265708),(520,172883715272948064964789656042571206852640),(522,1148522919883980959),(523,3210012722241076428825),(524,9408852910117939150934),(526,20771337609746077662833545067477958688),(527,1144019320927789214),(535,563009331411722291),(539,4612172442925298786324),(540,2150183025642303247206571399487492),(547,80273342496835),(548,7416307274094698725521),(549,6308945987),(551,15053034108739421585474),(552,887298196832829572),(553,896305396087570564),(559,112163609419908),(563,423386198628032519),(566,12027736546106405347334),(573,127008694264015),(576,963883583378350223),(578,1035945575865442438),(580,58035154677005093749031057),(581,436884902009765913),(584,69827377619015),(585,436899747228540953),(586,990906826919846020),(589,905332389907144840),(592,88859811125191751070040070),(594,562980193548083220),(595,12913288357932668919838),(597,572025877991931983),(600,1013432525396369508),(601,15053020595190753755202),(602,7121271975399778410631),(603,923326993851793540),(605,563003286043729937),(606,932334193106534532),(608,563017030409134125),(609,986377388634980484),(610,3210048751038498021398),(611,119860593524899),(613,53332622811168),(614,9445746386169723355272),(615,140753461706917),(616,53332421566486),(621,563009333559205917),(623,8117468215722508525716),(626,981897979001733253),(631,69827377635407),(633,314467601055266502029913276420),(634,38387453479846891496267846),(636,7933005284632488460420),(637,1040449725382860996),(638,562985691240636436),(641,48854727042712330370368120658547875844),(643,4611978786491718869033),(648,4686035980413466746921),(650,4612122903329062166559),(657,8302025738900263403679),(659,15089733919008555704326),(665,8043721778971679006760),(667,140202833797255),(675,1751949738842415122),(678,119988322846223092274110468),(691,999917328266420359),(692,4611978782643293782047),(694,68725852823612),(696,119988581118641876454522898),(698,1801492083522560018),(699,572007736318550042),(701,563017027187785773),(702,17613609726801645568909298694829056021),(703,2535563661880814667870792604524569),(706,572010485097168925),(709,436891499951816733),(720,69827377741871),(724,17614238573113873849913672600012554271),(729,436892599463444511),(732,50033617788953),(735,4686035980413466574877),(739,981897982156013608),(740,140754603008222),(743,4686035980413466746912),(760,9371954918371362455710),(773,1148541614937571529),(780,8302034753246343700625),(783,37782953708079925550268453),(785,112711217422484),(790,4501505510174120886311),(793,69825498636355),(799,127007486189734),(808,17614096554156082120614521895129235460),(813,118479379190005248588890142),(814,68726724984891),(818,1639370194458083372),(820,15906472108),(824,1648378493358686254),(825,53332152967199),(827,112713432015001),(832,62568921648468431511666835),(833,4161200150),(834,77380624464301681490378945),(837,1071986468787331217),(848,32989308690452),(850,572010485164269593),(858,13503588675189469765710),(862,7181353014),(867,1182057924753260983506807394971399410128404484),(875,14499438108649850052614),(876,1787965337157812228),(878,1751958533056086060),(879,1823994134176776196),(880,1842008532686258180),(881,571992890495377446),(882,178283314408939000453610389508),(883,3252489),(884,3318025),(886,13758963848),(887,3285261),(888,843843),(890,3252501),(891,572017632325591071),(892,3318037),(893,3186967),(894,57429843203460139597349006),(896,212945636025492529259076435972),(898,3318043),(899,3318049),(900,3350817),(902,3219749),(903,3252517),(905,3350821),(907,3252519),(909,140201625657503),(910,1769972931565568044),(912,1783483730447679532),(914,1819512527466643500),(915,1842030525603495980),(918,391843405828882440),(919,3285297),(920,824242854582845526),(927,6789226069127060463679),(929,3252551),(932,14942340130748496445506),(933,1787978535861379090),(934,14610298737421724516418),(935,1801489334743490578),(936,17114603727),(937,262470492148165809933201719312),(941,1148544912331382946),(942,8043748802220925706402),(943,3252585),(944,269902968640626434001976442908),(946,67294743390343628106073905321132367893),(948,144295676237479092629783422816950273032236),(949,3318111),(950,1884201),(951,80273342496875),(953,80273342496868),(954,900800198816596040),(961,864771401797632064),(963,80273342496892),(964,1143994578694602878),(965,963850593599782998),(966,819735405523927094),(967,1035908187637710950),(971,657604719426961424),(976,423386197419933718),(977,1040455222470844551),(983,869283245211238428),(995,684627416702812184),(1002,15089828501747556081668),(1006,454892702778163205),(1007,85766269542453),(1013,1008886589873487968),(1022,9408852909568585629841),(1029,711649014467035166),(1036,1013428127618293917),(1041,968380035106267295),(1043,47833453633555),(1045,119860593524836),(1047,51682885181459),(1050,13422362665),(1051,123708548587677),(1053,10604044318),(1057,4095636594410358423596),(1060,105564056264806),(1062,47832447107091),(1063,1638441),(1064,2150098844208105591415719610859524),(1065,8301904129062719357064),(1067,999917325649174660),(1073,2150098844208105591415721020260358),(1086,7268841412844082880644),(1098,391848905400533023),(1105,32947139744644019507281964),(1116,2150185501824687082370019671310342),(1120,1148541615004549255),(1122,11879620740),(1126,9408668240540165488790),(1130,68723436593188),(1132,562985691106394148),(1134,1153061708178972848),(1136,14647138180724011745284),(1149,633883637795466583818462560413),(1155,123708548628676),(1160,572024229798355023),(1168,68726724976693),(1170,436896996973273119),(1172,292766964819165215),(1173,292766964819157021),(1174,463922444504809545),(1175,463924093772251215),(1176,69827377741886),(1178,8301904132363603280032),(1180,17047535742),(1181,103912372674668),(1182,436896997308620825),(1183,140203236450511),(1184,572025878662799391),(1186,51682885394454),(1187,34088551882774),(1188,391847256133115935),(1189,140202162249881),(1190,689133764974657566),(1191,4612122903329531928601),(1192,562979093835128857),(1193,725147716170547230),(1194,7121271962204766388360),(1196,869283249036984350),(1197,455608181404255965171851526174),(1200,292764215905869846),(1201,140202632290463),(1203,1148519072331456665),(1204,833201119059836952),(1205,127008023060646),(1206,127008023060630),(1207,123709487833241),(1208,19949674366113580356673558),(1209,77380661164109754017243289),(1212,15033229408),(1213,55616233081574212350754844),(1214,869283249036443676),(1217,1153045214430568608),(1218,30240126828564),(1219,262470492037476332793191841836),(1220,711647912471830561),(1226,118210990096519),(1227,112713432014995),(1233,725165861937872960),(1234,1335399),(1235,571992890830938160),(1236,1013396238090027144),(1238,4686035998007800373303),(1239,9371806280889343991966),(1240,7563957791726800871560),(1241,5829873724570430832665),(1245,69824827285535),(1246,968358042658701342),(1247,101166009729078),(1249,633902376256387104909458383001),(1250,869295894495019144),(1251,1040445326731427912),(1252,563017030140600349),(1253,112713432014996),(1255,69827377725500),(1256,571992890495352870),(1257,6789122481387425824901),(1259,5152286701149998147341654684778638),(1260,711652310518341665),(1261,981897982155882520),(1262,274854729019115366590001463342),(1263,391848905400557599),(1264,32989040255012),(1265,572010484829143110),(1266,34088551882790),(1267,8301904129064732737693),(1268,9445602264932790042685),(1269,140753461969100),(1270,77378373727307818400473245),(1271,77077212197062438848536726),(1273,38387896237737305700835372),(1274,292764215503224854),(1275,122060488827037),(1276,140202430685341),(1280,8522967772538641825847),(1282,8523220012053610373207),(1283,1148548761561579679),(1285,391848905400434719),(1286,30240126844950),(1288,17614096561584327188257083269163991089),(1289,238708374114467845),(1290,1013430326641557663),(1291,8117414157133750182035),(1292,62870636653085369849487502),(1294,563000534983155732),(1295,9371909852130196578344),(1296,14610384306913283522592),(1297,1148548761762881695),(1298,8523260544995784310824),(1299,7674552683927042113669),(1300,6789122479188067024919),(1303,4685909879624235933725),(1307,9445602261633315627165),(1310,7416320781044350500996),(1312,562985690770677785),(1314,140753461944496),(1317,7674633752569565028488),(1321,118210789040275),(1322,15436677244),(1323,869298643609600157),(1324,60755274673633356132974724),(1325,314470321470415540720478142508),(1326,572025877991710751),(1329,1153045213423935648),(1332,9445746393866707402911),(1334,1153045214095073440),(1335,7416419867934143488133),(1338,563003284902903825),(1339,633883637721715641268445642897),(1340,855787295844065437),(1341,1148524020201087142),(1345,436862909092601864),(1350,123708548628616),(1351,7121271975399778410649),(1352,69827377872958),(1353,1040455222470705287),(1354,572025877991792671),(1356,819742001922236439),(1357,572025877991768095),(1358,563003286043746333),(1359,17047289982),(1360,13423067166),(1361,13423263798),(1363,702640713217318928),(1364,7379517371482253041727),(1367,1638524),(1369,562985691240456221),(1372,140203236188329),(1374,14647012062339038109700),(1375,7121289990348714803263),(1376,436899747496984607),(1378,47832917008403),(1379,34088551653395),(1380,140202162643145),(1381,869299739899117598),(1385,391843407506776071),(1386,140203236507841),(1387,69825297080351),(1388,7932996253789706584092),(1389,869283249304879120),(1390,9371914363979785339006),(1391,279253416822431769),(1392,876604),(1394,15033172041),(1395,8389484636),(1398,68725651243067),(1399,572024227247915055),(1401,572017631654305817),(1402,127008492937417),(1403,122060220588191),(1404,968374535333118076),(1405,15436333086),(1407,68725651284027),(1408,15034024032),(1409,9408708775685859303581),(1410,8228216236355917185054),(1411,1148544912532709552),(1415,8523702366),(1416,69825297129531),(1417,141295700901952),(1418,1148544913472233662),(1420,262473513614020486333089488917),(1422,572024229395554336),(1423,14905446628855839596585),(1424,562985691508899871),(1425,8264857501485405077600),(1426,140203236507838),(1428,968378385771577503),(1429,314467601055266492132563820548),(1430,711654512695975969),(1431,247725469846462489),(1432,572024230267854903),(1433,1040449725315408017),(1435,572010482681241625),(1436,269902968788186869195566759980),(1437,1015911),(1438,17114652838),(1439,1884284),(1441,14362001449),(1442,118210990366855),(1443,21103644601263457654040081686669410348),(1445,1148544913673625776),(1447,9445602264933595340945),(1450,1040449725382860936),(1451,53332421533776),(1452,1153061707238989983),(1453,119688342092277903713206338),(1454,1040445324516835400),(1455,8228216240753963761694),(1457,118780872779649556926545964),(1458,563003286043754525),(1460,68726725288027),(1461,118211393167519),(1463,69827377872990),(1464,572025878662783005),(1465,563017029805056045),(1467,53198639737299335484866695),(1469,1638568),(1470,572010484358963225),(1472,463906499438460975),(1473,144296838723706290810476723457673614475268),(1476,562985690569318417),(1477,126456051605558),(1478,13423050780),(1480,140202431144134),(1481,13423345728),(1482,563017030878896181),(1484,436900845800628241),(1485,436900845800595473),(1486,828750302635163781),(1487,9445746393866841956512),(1489,436900845800644625),(1490,1035950524204638342),(1492,6198822165229935296552),(1493,563000534513369133),(1494,1148544911525945506),(1497,122060220588185),(1498,572025878662602781),(1501,8486470657789723353222),(1502,1035946125218201734),(1505,828750302635262087),(1506,436896997979987999),(1508,17614177713508382658974751463701684228),(1511,563003285842878496),(1512,563000535318634528),(1513,1153045214564786336),(1515,391858252256043033),(1516,2576128491667288936085707345477676),(1517,391858251249369095),(1519,391848903789715464),(1520,1040449724912951455),(1521,252559716987521837668862312452),(1522,572004985794191385),(1523,436884899660742676),(1525,1153061707239112879),(1527,3468379737510098706453),(1529,391843405828792327),(1531,292768064196567069),(1532,120959769223301),(1533,122601385639958),(1536,15436529718),(1537,4686035998006323879967),(1542,8301827550826086908040),(1543,1040449725181534344),(1546,436871705521192977),(1547,1013431975439507609),(1548,571987392802840601),(1549,127008023060575),(1552,77379554359468630516039833),(1554,572025879535558743),(1557,32989040254996),(1560,105561505874027),(1561,140203236532443),(1563,968375087236694163),(1564,2028404386586195586886435954900998),(1565,1008926177124515936),(1567,262474421489161483201370275844),(1569,572010484829118496),(1570,1040449724912705683),(1571,563003286044024861),(1573,77076142303916159324823576),(1574,572013781216305199),(1579,572004986935435337),(1580,119687567288493311217205314),(1581,869283245211238424),(1582,120959769190533),(1584,391847256133115929),(1585,572004986935042073),(1586,262474118076930293647676858374),(1588,130857387212871),(1590,968375087236694169),(1591,828750302635253896),(1592,14905541226988472623148),(1593,139625333820366856),(1594,8301904129062719258757),(1598,4685909891719534927897),(1601,51682885427219),(1602,968375085223272584),(1604,328798508603850769),(1607,103908211294240),(1608,6752255964253524303897),(1609,436900846270685201),(1611,65965089389670053909351535265074847765),(1612,1033125767164584837124),(1613,69827377856572),(1616,572010485164728400),(1617,828750302903738518),(1618,454896551270432809),(1620,144296838723706290810587421937615168020501),(1621,2150098843603716468584700197396484),(1622,14610298723676822274079),(1623,68726725247027),(1626,140754603008190),(1627,1153061707239137463),(1630,14905446628856175190060),(1631,119860593524860),(1632,138849662721518068680408353185193921757188),(1638,563009333223759925),(1640,1153061707843240140),(1641,16616688747296235092697038377055305734),(1644,563000534983155748),(1645,725163654659670032),(1647,562979092895604761),(1649,144128933447737351),(1651,391842306719981593),(1652,725165861937610782),(1654,8301899612812734611484),(1656,7121262956101197283358),(1658,454899300049502253),(1659,869299743725289634),(1661,10847144930335655264275),(1667,123708817023136),(1668,8080394567646874599564),(1669,8301863596116719902868),(1671,477902285929783029324777259165),(1673,15503581350),(1674,391843406298685460),(1675,716156463525953590),(1676,17613609744134922034277388468646780950),(1681,572024227046481959),(1683,9408708776235615142045),(1686,8523143429417253658646),(1687,8523364146487838040226),(1688,91812912341014),(1689,126454306775068),(1690,1405091241687656415246162025162602923925118998),(1691,140752589529248),(1693,391848903789715476),(1694,247727118711201797),(1696,7895909108658213396501),(1699,126457260245020),(1700,123615875086315979421130761),(1701,6752283041383941660822),(1702,2213847997219260760069),(1706,15033172009),(1707,15033761888),(1708,10200883224),(1711,1071983718800367782),(1715,8522967772538641768473),(1717,9408843892472384053320),(1720,328798508603834385),(1722,127007083225174),(1727,572025875844210733),(1728,15436415016),(1729,1884328),(1730,11275534360),(1732,15436873824),(1733,14352044306644888551455),(1735,15436283928),(1736,10469826588),(1737,1884323),(1738,15436677221),(1739,1884360),(1740,15503483006),(1741,9408668240540165521570),(1743,247607957531442167461206704134),(1744,3579091728801565245449),(1747,122106193731489567527501856),(1748,1153048512159940783),(1749,1040449723772100743),(1750,828762948294140054),(1751,8117414157133615865989),(1753,12885499968),(1754,8264852992934283845665),(1755,292763115857379348),(1757,423386197420032007),(1758,1013431426019295304),(1760,69825095983126),(1761,571987392802971689),(1765,454896551404675113),(1767,17614339905927684190041041413173665798),(1769,1035949974515990728),(1770,106114214813849),(1772,139653413404798),(1773,12214657078),(1774,15436611648),(1775,711652309847171095),(1776,562985691106377760),(1778,13423018008),(1779,702645114888167556),(1780,1153045214363123871),(1782,122106193731488467680346156),(1785,8265123243003834048608),(1787,232759023551496071958751133700),(1788,936859236566245521),(1791,123708548292741),(1792,572017632124198943),(1793,1365185175439622160390),(1794,126454440992798),(1795,544749234625507592137553805444),(1796,109964048523328),(1797,126457260539968),(1799,126457260212248),(1800,30226355516597670351446041),(1801,114362699776135),(1804,119860794826885),(1805,463922444504342535),(1807,1638563),(1808,69825297080375),(1809,140203236270263),(1813,184664628830322705),(1814,1153061707037786271),(1816,562980193548083225),(1819,1013430875927879839),(1820,1010196854899879905402200621122),(1822,140203236507711),(1823,89618586804285),(1824,12886237208),(1825,60755606805102523877343380),(1831,1153045214363574432),(1832,361522017745159093962343129108),(1833,123709488029855),(1834,170158797699022539169002621727426616852512),(1835,67625804152854),(1838,4612140932571314167849),(1839,436884902009708561),(1843,563003284903239712),(1844,120410952949910),(1845,562985691240636452),(1847,16948995716527066676862577939511820292),(1848,105007051874326),(1851,328784215422476295),(1852,121509860581509),(1853,2535556242401123408411066957504534)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2518463 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8940fe8c4313b9 0xac4612886110de 0x21cc34d85ad0306 0x57e1e9885e820b) (w 0x3a44f18543020a 0x372074c02710d2 0x2de42e886b016e 0x20042ac81290272)) (q (w 0x20bc30380d309d6 0x21cc43785ab03be 0x217c112887502e6 0x9c43480e90192) (w 0x37606e886a81a7 0x4cc09c80b71001 0x1b8205bc1730252 0x1564014817d0096))) (q (q (w 0x132c2c184b3016e 0x2184437882f0c06 0x217c112887510e6 0x9c43480e90192) (w 0x42c020404b81a6 0x1e6442e853305b2 0x1bc0358bf310ca 0x20044fc885f044a)) (q (w 0x32c3f0804b0b5e 0x9c43485510192 0x197205bc0e910ea 0x1b841fe8a21089e) (w 0x378408383010db2 0x1044a783b9059e 0x34c439886110de 0xa40bc804b0b5e)))) (q (q (q (w 0x217c112817d016e 0x9c43480e90192 0x41c5c18c64820b 0x25c41ab8a0d059e) (w 0x29d4040410b93ea 0x45c4c386e908ca 0x20208bc225197a 0x316425986e70286)) (q (w 0x45c5c48bd10b12 0x42c007835f104e 0x4144b889f5082e 0x5e4014817d016e) (w 0x32c439886110de 0x32442f82250aa2 0x12c2d280d301d2 0x2172007c02710d2))) (q (q (w 0x2004007813901ba 0x21d402585a30b5e 0x3e013886901d2 0x1342025c51f1925) (w 0x145c39087490276 0x39541eb8cbd005a 0xc0453a8e6b1856 0xee411384251bc2)) (q (w 0x20408f885c8103 0x21844378227059e 0x3c3de802710d2 0x10435980c910be) (w 0x14e402a408190e6 0xd0450c40558b3e 0x2ea413089ef082a 0x7dc062852d144e))))) (q (q (q (q (w 0x2043cc80550b8e 0x3c3de822d1042 0x181a040c7e113f2 0x160c6218de11422) (w 0x273c58882270096 0x2de34d81830772 0x57a069c64513b9 0x104430886f016e)) (q (w 0x21a42a88a1f10ea 0x16205bc873004e 0x15640338d090252 0x208427484630b8e) (w 0x3c3de822d0242 0x210a06ec05f10ca 0x24b45b986af0732 0x34c2a185830aee))) (q (q (w 0x2184437805501ba 0x3c3de822d0082 0x1a6c0c182b1184a 0x9c434893107aa) (w 0x217c02f886510e6 0x21a42a88a1f10ea 0x15605b8799004e 0x21bc5a384c110d5)) (q (w 0xee44e785830306 0x21a415880410d36 0x2de4308873004e 0x2dc274821d16f5) (w 0x1541dc89cf0b02 0x8b40408875143e 0x9c43488730aa2 0x3c3de87e10082)))) (q (q (q (w 0x20628b833680ab 0xc0439480b7930e 0x132c1438b211b16 0x2f141678de1084a) (w 0x16bc1dc821301a7 0xd5414d8d0e81bb 0x1e64322886d06fa 0x2e8c42e896907aa)) (q (w 0x90c43289411536 0x37442f805f0192 0x1f8402a88010b5e 0x21cc430882110de) (w 0x3c3de802710d2 0x2dc4064400f8082 0x21cc020800f0196 0x3e01388690aa2))) (q (q (w 0x168c33080b70c09 0x1c3c3948bb304ea 0xf8c6568d8b10ba 0x21bc1d584291256) (w 0x1634007886710c2 0x4440138869043e 0xee40d68cd91756 0x21a413d87bd0b1a)) (q (w 0x25b46c14055804e 0x252c02a8800816f 0x1abc3de86930d3a 0x163413d8ccd0766) (w 0x3c433802710d2 0x32442f83b910ea 0x177431185c680ab 0xf7c42e8bb30bc6)))))) (q (q (q (q (q (w 0x4844008213084a 0x219c01388691296 0x2af464440cb801e 0x16cc1fe8d3d066e) (w 0xee45ca86af089e 0x1c843938225083a 0x37618086dd0e52 0x43c436864104e9)) (q (w 0x1a4c46c8365164a 0x1c842d1870f01ba 0x21d4430886f083a 0xee4214830107aa) (w 0x21a411282cf129e 0x2bda06ec0c910be 0xf5c400885d0bce 0x3602074c85f1642))) (q (q (w 0x416007886715ea 0x181c26580811421 0x219408285a3050e 0x3a436e80dd0e52) (w 0x253c2148301059e 0x1f8406587bd044a 0x32442f83b900aa 0x21a4430886f10ea)) (q (w 0x1560078867004e 0x160c17183ad0821 0x89457784290b12 0x1a6c1dc89cf172a) (w 0x21a402a815f0103 0x3264378861004e 0x187a065c5b515ad 0x3761b1827101f2)))) (q (q (q (w 0x21740ac80b716f5 0x1ef443580dd06ae 0xdaa007c00f10ce 0x21ac64d800f0c42) (w 0x9c434805516e2 0x90c26f400f8192 0xe9c1dc885f00be 0x1ef40908581001e)) (q (w 0x1545b887e10192 0x57a007c02710d2 0x1a6c00786af0772 0x3e439804100aa) (w 0x2782013c3a90d41 0x13c4a3405585be 0x1a4c5d5404f93ca 0x2de1c5800e80bf))) (q (q (w 0x3192064c2ed0f95 0xf745b140dd809e 0x3dc25089470e2a 0x2522074c357000e) (w 0x348c4f240f787d2 0x16f427a40f987e2 0x31c2082c4ef0cda 0x192403e410b8982)) (q (w 0x16d449841118f9e 0x101c3db81110f9a 0x10243ec87d707aa 0x45e32487ce8223) (w 0x3f41a683050081 0x44608887c307aa 0x2bfc50e8b1919b1 0x2ae46c2411f8772))))) (q (q (q (q (w 0x44608887d91b1e 0x4ee20e85b30b51 0x37b20a1c3e10609 0x47a0afc3f11afe) (w 0xd5c5d589e507ba 0xc2402e86fc823f 0x386424c405d845a 0x676161800e832f)) (q (w 0x5820d2cd751479 0x21c0074161846e 0x159427c8d96810f 0x55c072801b190a) (w 0x75615f800e835b 0x6920fbc9c5001d 0x30ea0d2c551188a 0x23740d384d9127e))) (q (q (w 0x1b2c1868841175a 0x1a0a0d3cd570cea 0x23cc408813f07aa 0x69c20784091136) (w 0x69e36586750d82 0x32aa0fec13f0f41 0x131210ec3dd07ae 0x18dc31c84610502)) (q (w 0x2792130c6750272 0x177c61d4273851a 0x13dc421428d8bca 0x73418088508537) (w 0x5e42148047084a 0x73608683b702fe 0x13c14ec02d1931 0x1eda161c947057f)))) (q (q (q (w 0x1ed2102c217040a 0x1f32102c2051366 0xb8e4ec88110416 0xe5a176c9891b69) (w 0x8943d443098a7a 0x89c3e643318f22 0xcc47842278442 0x37a420f43419216)) (q (w 0x7a62c9825103d2 0x1dd21afc64b0ee5 0xe4e3b9838b8c92 0x115c1c543978066) (w 0x192c00743998ee6 0x117c33480d90757 0xe6422882d10ee6 0x8c052804081b3))) (q (q (w 0x8f411983ad0f2e 0x1e2c223876f0402 0x3644168e41072e 0x131a052c4510ffe) (w 0x2bbc0528a150a46 0x2f944e787ff0b02 0x39041cb878b0d36 0x20b471f845f0a76)) (q (w 0x2961cc845101b2 0x182c12f85cd098d 0x3661cc84510a92 0x3643c480a510a9) (w 0x296228839908be 0x36670f8d751b25 0x1142143c56d050d 0x37543dd42d181b2))))))) (q (q (q (q (q (q (w 0x1dcc22883ab1c82 0x16e40148bc8872f 0xe6610681330b5e 0x3c6b383c11051) (w 0xe5c17d8d930c96 0x1fac228877305a2 0x7c3c340a5814a 0xbee2e9841885a3)) (q (w 0xcc2146c5d50519 0x19646184227844e 0x21611d80848663 0x13920edc6c903b5) (w 0x4c02b4397824a 0xeae2cd861880af 0x228a19fc40d067d 0x19544ee43ad8ca6))) (q (q (w 0xf063298b388767 0x10da02cc0e700b1 0x1a6c57743d38772 0x79e11d81e687d3) (w 0x702082c4690209 0xd0c00741c1886a 0xd1e1a3800e8687 0x3a13bc277001d)) (q (w 0xd3c00743398672 0xd461a8800e869f 0x3a1c2c385001d 0xcec007435386a6) (w 0xabe157800e8677 0x3a04cc099001d 0x27c007409d813a 0x24e049800e813f)))) (q (q (q (w 0x3a047c08f001d 0x22c00740838106 0xe261c4800e8117 0x3a147c28f001d) (w 0xa5c00742918522 0xa5614a800e852f 0x3a04bc097001d 0xadc00742b38566)) (q (w 0xa4e149800e856f 0x3a15dc2bb001d 0xb0400742b98572 0x3e15e800e8583) (w 0xe3215ec2a50721 0x2c3c0f142a5854a 0x109c68c842483c7 0xe462c18ac0871b))) (q (q (w 0x5f2201c09f0939 0x103622985650252 0x1032208c09d0935 0x1e5c111849d00d2) (w 0x30ec20187c70822 0x114c0528775120e 0x103625e84c3096e 0x104644882930f05)) (q (w 0x269442480b70575 0x2362131c26304ca 0x2dc4e14265885e 0x39041a88262882f) (w 0x100c1c5426382e6 0x2943b9826308a6 0x364206438b86be 0x3664229863681b3))))) (q (q (q (q (w 0x362206c7890cea 0x10661af80d98aa2 0x101c14a838506f5 0x1dcc3248418883f) (w 0x10ec1478a568833 0x59420389bf06f6 0xe4a213c36d070a 0x339c4054393906e)) (q (w 0x1e2c4e787890bb6 0xf141c587c70832 0x8c2a785810f0e 0xe2c0528393024e) (w 0x185418487968727 0x345410082150c8a 0x2b5465b878f0f1a 0x16042c989cf0f12))) (q (q (w 0x8c2a7810d078a 0x1b3c1c981f1024e 0xe2c3e380a50f0e 0x28720f8c4190f16) (w 0x4342c082158772 0x1e1c09380230a9e 0x1e0c1c587c7014a 0x39443ba412783e2)) (q (w 0x1f1c30b89830a82 0x2942a781030716 0x22e470d89f28613 0xfa42558bd9075a) (w 0x8cc18486c90f12 0x134c405869706b2 0xd941b582e70d4e 0x40c10a83d31a76)))) (q (q (q (w 0xee4093859b0a9e 0x1dbc22381f10f06 0x1e1c1c587c7014a 0x110a052c4190f16) (w 0x101c093c351070a 0x30ac1b5878d04da 0x101c630878c83e3 0x1e2c1c587c707aa)) (q (w 0xc9434643098832 0x8845c48da68727 0x1e5c03c83448857 0xe9c2208b4f06a2) (w 0x9ec0118231143a 0x1f1c249880b0612 0x10643c587870716 0x11041af8350868b))) (q (q (w 0x9ec0118231074e 0x1f1c249880b0612 0x10643c587870716 0x2832216c0a50fd6) (w 0x4e463081f31982 0x110c1c2878d03e7 0xb9c3b98e5d06a2 0x1abc35886910d3e)) (q (w 0x43c083842d19b2 0x202c1188309068a 0x8c3b784470926 0x1e1c1c587c704f6) (w 0x2943f584190f16 0xe6410685b2868b 0x41c0f943998322 0x1ab40f8878d0d22)))))) (q (q (q (q (q (w 0x2c0c22183a7070a 0x9c41a886211242 0x8c118826f04da 0xe64405830904f6) (w 0x1f1c36583450b12 0x1e1c223876f0716 0x2943f584190f16 0xd4458141f18ee6)) (q (w 0xe144f0878c83e7 0xd445818443074e 0x7c41af82310d96 0x16241cc880b0612) (w 0x1dbc22386cb068a 0xe2c3e3827b0046 0x1fac20c878b0f0e 0x25142bd41f1814a))) (q (q (w 0x1cd436b871d026e 0x1a6c08782d307ee 0x9b62d689310562 0x2614184c2a10695) (w 0xac446a835f04da 0x16b40c183991262 0x1e0c0f887890d36 0x10643c580a50fd6)) (q (w 0x1dbc3c3838b0f8e 0x188464d426d888e 0x1e341c2843b074e 0xd443b9827105a6) (w 0x202c118893107aa 0x1a6c2d681830732 0x10643c581f10f12 0x9ec01184470ede)))) (q (q (q (w 0x1f1c05287eb0f0e 0x1e0c136835f0716 0x2c7c1418a208047 0x218c08386df0db2) (w 0xf2c03680750efa 0x162415a40758772 0x1b843958a21066e 0x43c08386d70db2)) (q (w 0x8941dc82871172 0x1e3a0f8c94f0602 0x2043b98641081a 0x1e1c3b784470046) (w 0xe2c3e380a50fd6 0x2f2052c0410047 0x9b630484ed0ada 0x1fcc40980570f55))) (q (q (w 0x9c6325891280af 0x144232807717c5 0x5ec0158366856b 0xa5400742d3821e) (w 0x1fe21afc353068b 0x11e431e43f79922 0x244c59f864b052a 0x30dc0524419955e)) (q (w 0xade01a82b7085b 0x10b61c480930859 0x1fe20fbc38503ed 0x281464889091bfe) (w 0x5441a98256885f 0xb0408a818f1cf2 0x116c1c48c5d0012 0x2cf4493425783ee))))) (q (q (q (q (w 0x1f5c45d842f885e 0x10401f81f704ae 0xfda01ac63f006a 0x249c5f2881b05b2) (w 0xb1c0be403f9176 0x2424034809d0252 0xe1403e81f70702 0x121c0b98b3d007e)) (q (w 0xb021fbc04111fa 0xfdc3eb8389013e 0xd4052827f068e 0x244c3258b3f155e) (w 0x2cf401f403591fa 0xe1402087d7014a 0x3c15d809f012e 0x2cfc489864b155e))) (q (q (w 0xe921fbc03511fa 0xf3c1c180ff191e 0x23f41108041007e 0x1ec41a888bb0652) (w 0xd1c19d82db06a6 0x27c0ea403f90aa 0x10bc02043a58712 0xe943eb803f0f0e)) (q (w 0xd41fb83511176 0x192c59f8aaf11fa 0x25c57c40359226 0x11d4697896d093a) (w 0x2cfc5578855006a 0x2d5201ac9130c96 0x9dc67b403f8a76 0x9de1c281d506fa)))) (q (q (q (w 0x7321fbc38918d9 0x73608683b71a9a 0xd614a84190069 0xb6a20cc2170399) (w 0xb0219dc3470676 0x27c24f442f852a 0xa541c28a7a8863 0x3cc02980ee886f)) (q (w 0x2f5c3178a0c80a7 0x31d2079c6950272 0x55405244478126 0xe020aacc6f031a) (w 0x114614a8d2d0252 0x114e0aa80870149 0x23541b2802d04e9 0x1c3438e83b106b2))) (q (q (w 0x164c2cc89da86b3 0x11661f3830488ab 0xdea0d6c0870359 0x153a0b3c29302ce) (w 0x30ec3f5857901f6 0x14c4292808b012e 0x2fe207dc497093a 0x165c0e3437b9cf2)) (q (w 0x71e564837b1722 0x72a22ec1a71161 0x72e1d383b91346 0x53e0a781490149) (w 0x1a22080c19f0201 0x39420681010676 0x2402080c6b30cea 0xa5c31d419f8c86)))))))) (q (q (q (q (q (q (q (w 0x37cc07d445f88f2 0x2b245c885650abe 0x2dc04f895a81f7 0x4405b81ac88cb) (w 0x362414a81f68023 0x9fa0d6c9010c96 0xb040ea834304ee 0x2e740aa4277852a)) (q (w 0x10b614a842c82ab 0x1164182873f1021 0x240c14a8389118e 0x11a40d688b088d3) (w 0x6b648489790082 0x24c052814b0701 0xa540d68469810e 0x35544bc89030712))) (q (q (w 0x23940948464835b 0x22c432586490942 0x3e4390871708cb 0x50c6bf89050d36) (w 0x26ec4808357118e 0x25e40d6889b1212 0x19845ec83ba88ef 0x11e639387850d36)) (q (w 0x2d421d833905b5 0x1fac1ea80b70336 0x48450b81cb03a2 0x1fc4021804f15a6) (w 0x16041d383c508ee 0x210423c86ab1936 0x35fc4808811120a 0x256434d80f906ae)))) (q (q (q (w 0x25e446381431162 0x6b444d89091376 0x15640a08464816b 0x1c5c05a85bd0922) (w 0x24044dd89050e42 0x1a6c07c83571afe 0x6b444d88c70286 0x2a05ac9791212)) (q (w 0xec42de8ac5009e 0xd5c05a8e2107d6 0x226c34d8905118e 0x2e0208909035a) (w 0x334a05ac0990309 0x108c5628b8104e6 0xf741ab82a7009e 0x2642178d88835b))) (q (q (w 0xe24194832d0f52 0xf8c4b388108397 0xee41c481cb0846 0xee40d6889b1aaa) (w 0x241446388b10082 0x6b6005890b1212 0x2c48581a71b11 0x26120d6c1ad034f)) (q (w 0x196a017c031005e 0xec435040318e3a 0x155c27885548397 0x9ce14a8d8883a3) (w 0xe2413984690581 0x3c04f8b0084e7 0x24240208e6b04ce 0x9cc44d81a71162))))) (q (q (q (q (w 0xb3c0d9829c854f 0xbfc0a08c39023e 0xd5c73584fd141a 0xa0442680410772) (w 0x231c139889b054e 0x69c4588173120a 0x4a402e411f9212 0x1040cd8415141a)) (q (w 0x1fc50587f11022 0x22c4005890b1082 0xa043d48909034e 0xbb46f0804080bb) (w 0x17444d88cd02a2 0x242c4848841055e 0xca40d388b10016 0x2044176835c80bb))) (q (q (w 0x24c59181888367 0x99c08181d5045a 0x6cc0208e6b09fa 0x366c44d807f0fe2) (w 0x69c458800b1216 0x1743d483291212 0xd1c420833b06a6 0x7443b4405d823e)) (q (w 0x320c2a2856d094e 0x24240d6800b118e 0x22c44828cbd0ed6 0xdc437c8113034e) (w 0x241413782ff197a 0x39ac01683b902e6 0x24040d388b11212 0x86c1ab83650846)))) (q (q (q (w 0xee46f0889b041e 0x1ea402e80410712 0x22c408f832906a6 0x2e6aa8909034e) (w 0xe0202ec08316ed 0x19bc548407f8526 0x16b470d411f87ca 0x5400d82d0834f)) (q (w 0x10241c28166835b 0x22c14981f682cf 0x746178827e8367 0x19d43ad830d197d) (w 0xa3c1be41ad835a 0xa9e16b833e84e7 0xf1a157c2911a25 0x1112168c5d30a6e))) (q (q (w 0x308216bc0b704a2 0x7401142ed816e 0x1fd2178c0170042 0xcb648d87d11c62) (w 0xf440f480d105e1 0xb5c1768d37073e 0x2dc12882631386 0x23ea0f4c3510082)) (q (w 0x1ec63942638496 0x23a43e888150f5a 0x7400b80a4867f 0x291429480178042) (w 0x19d46198351160e 0x8669b8016803b 0x18442948593002d 0x36e12880db1a6e)))))) (q (q (q (q (q (w 0x29a46f48a6d002d 0x111c2294347847e 0xd7612880a3070e 0xdc65368e4f0041) (w 0xe7e6f485d9002d 0xd7415d89af05d9 0xe7c1a880b705ae 0xbb612880db1a6e)) (q (w 0x5a1e3cd31001d 0x2f4c2eb83d18b9a 0x138400b441594c6 0x108e5cf83490c2e) (w 0x27ac1cf850b0be9 0xd2668386150692 0x21e04380930045 0xe32222c00b11e5))) (q (q (w 0xdb400283df0262 0x9d43878778871b 0x1196198891e88a7 0xb52095cdb70255) (w 0x82c1c642d58ade 0x102e229840a871b 0x1b240a28e2d002d 0x316062801688a7)) (q (w 0x11a648b838d1029 0xf4a23bc24313a5 0x9921e9c1cb075a 0x32b41d6870f04ea) (w 0x2352132c2cf1642 0x9941fe869f0816 0xcdc53a83d3021e 0x109418083590e56)))) (q (q (q (w 0xee411282cf0916 0xb3c2fd8baa84cb 0x102e3308ccc866f 0xd5c01e83370171) (w 0xf627e8e6b005a 0x5fa05cc0c7064d 0xbd2063c1791a92 0x27c05b8251099a)) (q (w 0x18f423f832485eb 0xe0a18ec31d0c72 0xcec217415b82b6 0xdf40a58413010e) (w 0xc9e14a83890702 0xcde36485d30b91 0x19d4209c2950c71 0xc3449f801688f3))) (q (q (w 0x1032186c6750d96 0xc32206c08b012e 0xd443658675148a 0xb0c0e786f2861b) (w 0x3a6074802d0226 0x320c5f1411384de 0x16bc0fe83ef08ce 0x33ec36c41cf9292)) (q (w 0x484514426f8e2e 0x30a23ec281141a 0x176c35f40c3820e 0x261223fc6c90cea) (w 0x8343e142a98552 0x399c09d4483960a 0x12863648cb48937 0x2bb2253c35704d1))))) (q (q (q (q (w 0xc6c39044b78762 0x126e180849a8637 0xf741eb83b90afd 0x1d619580748973) (w 0x1d209dc3d90275 0x1d6112848b059e 0x2f9a161c2c31cd5 0x8941ab8b810256)) (q (w 0xb0e16184fc8257 0x242b28c8509f1 0x261c48159013e 0x4ec4c383d71009) (w 0xa1c55483011cce 0x146f082cf084a 0x664011413b8772 0x2cc041808f0392))) (q (q (w 0x8e1a989b10b3e 0xefc623858d04d9 0x30ac1d4812a84db 0x292095c2251a7a) (w 0x5600f80150036 0x1f9200dc5750c59 0x224200fc89b04f6 0x73600287e5039a)) (q (w 0x73210fc21f04d9 0x20420e6c7e5042e 0x9b6482889b071a 0x225c406816d11dd) (w 0x265c3ae432b800a 0x2b241bd81c709f2 0x7c3e041c7802a 0x87c07484fc803f)))) (q (q (q (w 0x2832074c7c31cd6 0x1454600438d957a 0x362459f8ddd15f6 0x4a473886c2877f) (w 0xefc36585631802 0x9ec19743bf8082 0x157c6c7832f838e 0xf666c48d97167e)) (q (w 0xefe02083bf1296 0x4a455089611545 0x3a225ecaf50ac6 0x1f4c7358de105be) (w 0x992261c0050f82 0x192421c44c58c92 0x2e4c25e83be8873 0x12f61df8af5061a))) (q (q (w 0x3a45c98e3d129d 0xc34312800508ca 0x2a8c55782dd1296 0xabc33a8a2305b6) (w 0x541df8af5097a 0x1041df8af51602 0xefc5d983d8877f 0xefe02083bf08f2)) (q (w 0xcc168867b0d7d 0xb461df83370d92 0xb4219bc4b90a0d 0x2bd43b643bf909e) (w 0xe2a168c2d1077e 0x32140c781238246 0xefe2438aae8717 0x1f6c24483971379))))))) (q (q (q (q (q (q (w 0xf7c0818cdb0f2a 0x87c16184fd0096 0x179c2ee85e30b46 0x2a8c580800505a2) (w 0x12e16885d3090e 0x1f9a1ecc2411361 0xd4c04c83d9153a 0x201c4588ba30f3e)) (q (w 0x5c1df85a30096 0x174c2ee85e70bc6 0x1914261404b85a2 0x12c3e187cd05c6) (w 0xb442e985e7077e 0x9b4022813a8097 0x1160b9848705c6 0x16cc0bc8e770ca1))) (q (q (w 0x4c45978d3d0722 0x11440388b10906 0xd5c02581730662 0x174c2d186b31546) (w 0x177400b84c90bce 0xefc24382d10bc6 0x2641c54045800a 0x2e2a025c201165a)) (q (w 0x3ba09dc045061a 0x91c171c0530726 0x2e8c3c885390166 0x1b2c1a884170f6e) (w 0x16c0784247802a 0x2641268bbd054e 0x2a9c3da8011016e 0x181c30185130b1a)))) (q (q (q (w 0x16e18683510b46 0x1ed400880b70095 0x121c5d1805b040e 0x179c2ee8017048e) (w 0x179c70285a30bc6 0x11418683bf05a2 0xb442e98d8880b7 0x5f42468606840f)) (q (w 0xb8a123c131041a 0x1b2c1a88adb0166 0x91c3ed87950a72 0x81c02d827b1736) (w 0x168c022830d0276 0x178c2ee80170bce 0x2eea022c3bf05a2 0x379402dc015064e))) (q (q (w 0xa4c1fb8de48167 0x121c0598045090e 0x4bc18a40b3808a 0x8340bf817d020e) (w 0x2cc2628db2825f 0xdb435e83bf0d66 0x174c5728551008a 0x9ec69940b385a2)) (q (w 0x81c1398a571c1e 0xc34365805b087a 0xe140b3840906a2 0xefc24380450166) (w 0x1163268041002a 0x23bc059c09f0dd9 0x157431b413b8fae 0x153c26a84dd0202))))) (q (q (q (q (w 0x5c2cf83970242 0x5433a85e30bba 0x2a8c5598b8c8203 0x22b46cb83270202) (w 0x178c2ee80170166 0x2d7c00a804505a2 0x177400b86b30166 0x40602282d10bc6)) (q (w 0x14c424b84751b1d 0x4ec08087c908ae 0xb442f185dd002e 0x21c1604101808a) (w 0x16c5de82a3029a 0x2dc20b80b3054e 0x178c2ee80170022 0xc341a886cb05a2))) (q (q (w 0x4041868d8f002a 0x1db429884fa80b7 0x5c080c84f08ae 0x4ee16885e30bba) (w 0x6b459f405b80b6 0x59e36582d10bc6 0x99202dc05b0081 0x5b423c88eb1b2a)) (q (w 0x23ac45688ef0656 0x179c3598b5f117e 0x5b602d82d1008a 0x135c24a81771bcd) (w 0x127424b8061012e 0x5422b847512da 0x2cfc197849680c3 0x5b422b80610a62)))) (q (q (q (w 0xb442f185dd002e 0x5c080805b02e6 0x40616885e30bba 0x5b6080830d1b2d) (w 0x125c0e38d9115b1 0x115c0b3853104f6 0x178c2ee801702da 0x40402d804505a2)) (q (w 0x16c3ad876c80b7 0x178c2ee80170202 0x16e020801505a2 0x2743f881ff0f51) (w 0x1f3437681c700d2 0x16c47280b301f6 0x177400b85d3008a 0x10409d82d10bc6))) (q (q (w 0x16e14a83f6808b 0x8bc4d880c501e1 0x3142968016818b 0x1af2062c3531362) (w 0x3c632c86551662 0x3ee52d8e01130d 0x4061348ca50759 0x1fca062c22f0189)) (q (w 0x29209dc7cf0242 0x6d400b41678106 0x5b611981db0d92 0x66450b80e703f1) (w 0x39e00a823102ba 0x36bc056808f03cd 0x722056c0150462 0x4740cc8a1700b2)))))) (q (q (q (q (q (w 0x109a02cc0150462 0xe1441141778462 0x541c289e6835b 0x76e1258370838f) (w 0xdc20f3c8c50581 0xd0c6d642078d9e 0x5de1c2817702ca 0xada02cc0590149)) (q (w 0x5a117c2bb1b56 0x1c82123c59f0b2e 0x2af4126c3b10786 0x12fc23781968547) (w 0x65e1bd809708b6 0x2d145b5837b0149 0x39a400b42a785b2 0xb4600a82da856f))) (q (q (w 0x27b216dc0150801 0x5452b42e3802a 0xc5600a8a58861b 0x21f2195c01514ed) (w 0x543ad432f802a 0xe4e00a8bac8717 0x33da1ecc0150eb9 0x546a543f7802a)) (q (w 0x109e00a8d268803 0x215a241c0151c0d 0x5451b4489802a 0xc6600a8318891b) (w 0x8420e0c0150381 0x541934211802a 0x98e00a8262864f 0x18a20bc015082d)))) (q (q (q (w 0x5413b4063802a 0xcee00a833a84ef 0x1a2a004c0150011 0xbe402980ef064a) (w 0x110c20383f705ee 0x1b3c2a082530656 0x14e23a80a0802b 0xc0c050c11b010d)) (q (w 0x81a077c15312aa 0xb6c21f420784a2 0x62408c808685b7 0x1b2c20b4119831a) (w 0x1494237843085ef 0xc0e109892885f3 0xb6a192c4b70061 0xb6e17182310686))) (q (q (w 0x5a195c3cd0fd9 0xedc51743cd8b32 0x227c288891a87ef 0x66e0cd82d0882f) (w 0x3162168c6cd0d85 0x34d2218c5fb0ae2 0x9da21fc13906ae 0x192206c385081a)) (q (w 0xc445c1446f8a76 0x8c4186843a892b 0x14ec20a8348893b 0x88c67143498d9e) (w 0x19c525830c8973 0x36a413144bd8a7e 0xa5415d44bf8d9e 0x27e40b644c3870a))))) (q (q (q (q (w 0x6d4229416d8b36 0x1ab20dac6c90836 0x106e34d89cf0ec2 0x182a200c2950801) (w 0xb6405244538b36 0x142424044c79bfe 0xce4186448193ae 0x67216dc2e305b6)) (q (w 0x1b2c1a88675099e 0xbde1a882f68673 0x31a211ac2430469 0x612265c5590502) (w 0xa541c044cd810e 0x135e1c48450899f 0x48a267c389099d 0xb6426641238236))) (q (q (w 0x4841c48151045a 0x1366091818e899b 0x1fe0c5807f0245 0x357a26ec6cd0829) (w 0x2840aa44df8cfe 0x13861c482391a16 0xbd2271c14b010d 0x176c0da42f58d9e)) (q (w 0x86e10d85be836b 0x13963ec85bf0f81 0xb6405282930969 0x139e2c184b6896b) (w 0x31f416984d1187d 0x16b441783570272 0x25c04580a489d7 0x13c650a80168117)))) (q (q (q (w 0x16242fd882f187d 0x59e047816689eb 0xf3a27bc3e910c5 0x5160a2867b05de) (w 0xd5c1b28e0313c1 0x1edc60187d685df 0x206c4dd88a489f3 0x125c709848489f7)) (q (w 0xc7e18f82e4892f 0x143908c650719 0x2af4381438d86da 0xe742d38947032a) (w 0x143518e2107d6 0x27840168b3706da 0xd5c1b28107021a 0x1a645ab8546832b))) (q (q (w 0x97613a870b04ba 0x15fa1cec165083d 0x15ec192441f832a 0x39dc72b85fb044a) (w 0x2f8c0e782b508ce 0xddc0878107060e 0xd5c172813918c2 0x1c84018854c864b)) (q (w 0xdde1ab84b71756 0x30ac17983c30719 0x1f941ce87da85e7 0x5dc40a439d8fea) (w 0x72c18d4467913e 0xe14203837c8637 0x1f94190879c8a03 0x1fd419087ac8a0b))))))))) (q (q (q (q (q (q (q (q (w 0x6a60d483648643 0x123a0e6c1cd1121 0xde61bc822b0a36 0x1d943bd45078e0e) (w 0xa0e490828309a6 0xaea284c07b1505 0x4f447f450b86a6 0x226402288a6827b)) (q (w 0xe1411781f68a1b 0xd7a117c29506a2 0x14240bf87b300d2 0x247402288f68a13) (w 0xd601a88a48a1f 0x1456493804511f9 0x229428cc2951409 0x110228dc91b063e))) (q (q (w 0x1dc279451d8382 0x19c42d3824e89e7 0x1a6c7338b1d0776 0x41c2ff825c849f) (w 0x30ac4f089cf021e 0x9766bf83570d36 0x1d2c2ba84ad0d69 0xc08382f28a4b)) (q (w 0xb3412c86990a4a 0x93c12e83b1049a 0x35fc1ab83590efe 0x1924487869b01f2) (w 0x93e1df8ae5000a 0x160c277830f0765 0x2df40c18b6f1262 0x96634d85b50d4a)))) (q (q (q (w 0x9761e186631935 0xbce3c08b5b0775 0x93e12784871545 0x23dc3fa84671169) (w 0x23d411788b286b3 0x20412c83590c92 0x119e5b8836d0d7a 0x300c1ea8b291011)) (q (w 0xa5411788a9129e 0x119e23388cf1186 0xb74295c6490759 0x204426981650802) (w 0xf941ed8b95139e 0x22c41dc830507ce 0x231c48188f3045e 0xefc34d824f08ce))) (q (q (w 0x1ebc1b841658c9a 0x93e2fb83730d9e 0x93c064c0c9115d 0xefc71881431832) (w 0x1b3c1a342dd82ca 0x1e721a3c8051122 0x158c2a081291912 0x10840e685d51032)) (q (w 0x14121a3c805068e 0x12fa129c24b04a6 0xc4e367868d0626 0x94e367825306e1) (w 0xd1c12984591121 0x1416e86bd1132 0xc82129c165077e 0x71c1c2822f002a))))) (q (q (q (q (w 0x594064837306a2 0x394c55040c984a6 0xb761dc80bf090e 0x134c1f482a10a55) (w 0xee44e7869b172a 0x12b42b689f2868f 0x130439387670b22 0xc1420c83db11ea)) (q (w 0xfa426982dd1186 0x3241dc8b95139e 0x1a6c129836d0d7a 0x3260b285f7077e) (w 0x3220b2c6cf0919 0x1bc1bc40c98c9a 0xad42de87690e0e 0x13cc0af86df1cee))) (q (q (w 0x43c0838dc1141a 0x4e463080f9120a 0xc7c71882e51afe 0x2b402c42538d36) (w 0x127415980c50b2e 0x120431d82970522 0x19ac3ce83d50252 0x8c45cd893109e6)) (q (w 0x20142d68c2506a2 0x227c00f889b1122 0x1acc1df848704a6 0x16600280c90aa2) (w 0x94e09985c109e5 0x1a6c0af85070ed1 0xd444f442919afe 0xa441988ae10d9e)))) (q (q (q (w 0x16f40378e770402 0x13cc1ea8be3056a 0x43c0838dc1141a 0xb9409c8c6101f2) (w 0x17dc129869b1c62 0x2a4414d89308523 0xa5e15081cb0696 0x94c02c82911545)) (q (w 0x3241df8487000a 0xa462d6845080b3 0x127214dc7f10fea 0x9ce1c2840704e6) (w 0xa4640882911029 0xd441c2829b04e6 0x22c45128a0484e7 0xdf214dc36d116a))) (q (q (w 0xe141588903052a 0x309448242dd880e 0x434139434b8caa 0xdb414882dd052e) (w 0x9ce1a5829b070a 0x94e631844d04a5 0x3241298273077d 0x337c3ed427380b2)) (q (w 0xa5415d826702de 0x71c1c280150642 0x36cc00ac6cf06a2 0x1d8425b416f84a6) (w 0x5bc13942919242 0x193406483bf00b2 0x14040889a80b3 0xd1a0b7c4210662)))))) (q (q (q (q (q (w 0x130448042738396 0xc14040876518e2 0x273c26984210662 0xa6e34d8b950772) (w 0xa6c190c633118d 0x315c20d427384e6 0x15ec0ba86971b82 0xd1c3b28c71059e)) (q (w 0xcc4182841907b6 0xee44e784d30842 0x183a1a3c69b172a 0xa542d18c910746) (w 0x233c0b4844b1012 0x9cc2fb8347000a 0xee44e7858104a6 0xefc06480590c9a))) (q (q (w 0x203c022881c80b3 0x22f402288ae8193 0x94e0228a9e82d3 0x10e20edc6cf03b5) (w 0xb7c4a78d3d0662 0xee42108e6b0916 0x1144854273844a 0x94c199434791e6)) (q (w 0xcce02c8253890e 0xc94453803b0985 0xdc649188df123a 0x1fec1bcc51d0885) (w 0x229c6308e3107aa 0x242c3678015047e 0x247445e835106e2 0x1fd41c282e28747)))) (q (q (q (w 0x9ec1a886cb113e 0x233c48188b5064a 0x109c58142e3922e 0x104c448801f06a2) (w 0xefc171867504c2 0x227a171c33300b2 0x103c00a8263065a 0x1b2445a8b5906a2)) (q (w 0xe8c171847f0bb6 0x561998059077e 0x7440283251021 0x205c40486cb086e) (w 0x5440a8807103a 0x561998059077e 0x229c63083d506f1 0x242c36781c70496))) (q (q (w 0x22f43fd835106e2 0x16241cc42e3923a 0x245c46789030926 0x8346d0817c864b) (w 0xcb6099893d0b5e 0xad21b8c45d0649 0x2cbc417855907de 0x227c2d1835718c2)) (q (w 0x71c125859b0ffa 0x233c45a87f5067e 0xdc409981d3090e 0x16467382e3065a) (w 0x71e1df8333002a 0x5c23184c91791 0x9f42d185d70ab2 0x30cc00e88b71152))))) (q (q (q (q (w 0xcb41b886c9038e 0x16e4099807705c6 0x1641df801519ce 0x10c447040158666) (w 0x1d3408781070faa 0x86400ec4b3017a 0x8945e781df1cce 0xcc41dc88cf1206)) (q (w 0x7428441c78842 0xec0ef8e67114e 0x242c1128273179e 0x108419883b911be) (w 0x9cc262401d838e 0x226a0efc4210662 0x19d40ef82610826 0x1641df81c7003a))) (q (q (w 0x1fd200ec0150666 0x205420c85db02da 0x1eca0e3c91d119e 0xe3c64482810a16) (w 0x1641b68139141a 0x77e00a84210666 0x367a0b3c16706bd 0x41c09b86c70c92)) (q (w 0x8846448b891426 0x59c3d9807b1ae2 0x1fec0ef88a705b2 0x237c40e803b0832) (w 0xcc400e81c70772 0xccc00a83bf0842 0x104c402407b80b2 0x1ec33a847f04c2)))) (q (q (q (w 0xcc402c801d038e 0xefc19980150842 0x41c1f1800c803b 0x2c842128429059e) (w 0x34ec03b8c8900de 0x740998bdf0416 0xccc1df80150772 0x574340400d8c9a)) (q (w 0x23c03380a5002e 0xaec00784350106 0xec40ca40158462 0x1661ab8ca8803b) (w 0x1be47c80451245 0x1de1e1826b0351 0x3608b86450019 0x1561da8055134d))) (q (q (w 0xfac46a82bf06e9 0x80c0a3407b86ae 0x4015817f02f6 0xdac1b2827506b6) (w 0x30dc2064001821a 0xf8406e86e28107 0x245402288f4811f 0x45e04e800e81bb)) (q (w 0x51e456822f112d 0x274062416792da 0x240c0d78814832b 0x226a0efc8e9116a) (w 0x2422101c8b1045e 0x22c03142618066 0x22fc461847514a6 0x22a135c005119e))))))) (q (q (q (q (q (q (w 0x5a139c277186e 0x2bd42f285df00c2 0x306413ec81b00c3 0x22ec11788a5056b) (w 0xaee48d800d11de 0xaec057827d11dd 0x9f648d800d04d6 0x3413e826111dd)) (q (w 0x23ac60d8b0e84c3 0x14540068261122e 0x9f60458a9284c3 0x1fe2130c26111f9) (w 0x4344a985a303ca 0xb9409c89bb0376 0xaee48d851b1212 0x22ec15d807d1149))) (q (q (w 0x131a15dc51b1212 0x1fe440d82d904fa 0x7b420c8be5114a 0x247c28d89090576) (w 0x45a13ec91b11b6 0x242413382c7069e 0x168c21f82d113c2 0x1440be855903ae)) (q (w 0xa041838be317e6 0x43c0838a0d07aa 0x247c172813918c2 0x23bc13e892711b6) (w 0x45e13088bb001a 0x22ec08b84371149 0x246c477827d124e 0x242208bc261001a)))) (q (q (q (w 0x8942d187b10756 0x1440be85590442 0x28341ee8be317e6 0x4e4630810f020e) (w 0x236c20c87f905ca 0x45c01a8221923e 0x34130891b11de 0x226c1068804822f)) (q (w 0x5e40bd806900c6 0x5ee4b681290066 0x2b72130c39d0fcd 0x18e4b68063012e) (w 0x23bc2a882b50a29 0x25e48d8035001a 0x75c2d189631035 0x2fcc028817d0ab2))) (q (q (w 0x41c50688bb17c6 0x4e46308221021e 0x249c46d82c505ca 0x23bc01a88fd04fa) (w 0x3408b80971236 0xaa4396409784e2 0x7fa08bc139141a 0xea402c41d780f2)) (q (w 0x2e041b68005076a 0xf5c02c41ff86ae 0x10a421289e105be 0x14112812b03fe) (w 0x4ae1ab8b8106da 0xd020ffc0331185 0x2cec04b4221808a 0x22c14782c0812f))))) (q (q (q (q (w 0xe1420382d9093a 0x24604880a484e3 0xe7a13ec3850969 0x242154cbd314c6) (w 0x21611d8355010a 0x2da41c680070e9d 0x187431087dd0d32 0x934166875f0c9e)) (q (w 0xd5c4c28c2b01f2 0x22b440681ad112e 0x72c34d88e311d6 0x1843f740078542) (w 0x18447c40918fea 0x124506423b922e 0x72c1c6831b157a 0x205a15acc2b049a))) (q (q (w 0x1f74327423b8476 0x8ec12682b50ebe 0xd5c150800d04d6 0x25c34d80f91856) (w 0x22641c282da8577 0xafe0488061115e 0x9c20bdc17b101d 0xb1644c827186a2)) (q (w 0x5ec0488061115e 0x1c13d82bb06b2 0x1fba003c00d012e 0x39c06c426184c2) (w 0x91c00b80ad0bbe 0x12e43d280231666 0xe341188043026a 0x23ac45687ed101a)))) (q (q (q (w 0x35fc13d88e311d2 0x2b634d80f9003a 0x7e2048c0910fb5 0x6540cc815d0bbe) (w 0x25ac0cb87ad01b2 0x27425e819481cf 0x39e07388af0f4e 0x39c40a896b101d)) (q (w 0x1240be82010122 0x12e41ea8a0d0502 0xe34021804f026a 0x746bf827b0476) (w 0x43c056869b01f2 0x3404b80070206 0x20340bb8896800f 0x1b42021c8e3115a))) (q (q (w 0x24615f8061058a 0x203c403822f1009 0xd6413080430122 0x9ec2fb800d000e) (w 0x9ac12c86b3012e 0xc22003c097001a 0x2fbc62140ad8396 0x382073c5ad0922)) (q (w 0x2b407383b309ce 0xac461289310306 0xd2c0c8831f0b5a 0x17dc00680070c66) (w 0x9aa003c0970d36 0x108419880810c66 0x1e04b800d000e 0x386471804511e1)))))) (q (q (q (q (q (w 0x4d63fd80450fdd 0x38428780610279 0x57600380c9001a 0xc6018804f0719) (w 0x34f40bc80c302f9 0x8340988b2f15be 0x34135835702ba 0xe1414a80828187)) (q (w 0x20c21b88fe8107 0x143c0b480c30a1a 0x20e003800d01c2 0x253c69e821d02f9) (w 0xca416f819d00d2 0x39ac1c7848b04ce 0x25c1dc842106da 0x11e447f40c3844a))) (q (q (w 0x4c402280628263 0x38404180c30a1a 0x34135850f00de 0x2b9c1bb4063800e) (w 0x36ec0be85af0bf6 0x28341838be317e6 0x318409c810f020e 0x1be1ab82e506d2)) (q (w 0x22b44788437112d 0x1b2c16d408391d2 0x205444f891d070a 0x1bc13d87f5116a) (w 0x7c21b87e68187 0xe2c00b41318ff6 0x229c44889f906de 0xec1c281d482bb)))) (q (q (q (w 0xb640458479117a 0x20120aec15d052a 0x57440e8807086e 0x9ec03780830262) (w 0x1c03180c30bee 0x248a041c00d012e 0xc9419888a1086e 0x3403780830322)) (q (w 0x1c03180970bee 0xf5c08386c680df 0xee417283691a7a 0xb3c2108331129e) (w 0x13546b54083844a 0x153c59286750d12 0x197c47488f1101a 0x4dc25c87ac8187))) (q (q (w 0x27e413281f1032a 0x233c3fa8815123a 0x122c210833104f6 0x20c11282cf0772) (w 0xb64045800e8263 0x1fec40e88a7052a 0x57423c801e82bb 0x12dc2c080c30262)) (q (w 0xf5449081cb0206 0xff446a82670bee 0x894167894f0602 0xee424583290106) (w 0x1bc21083310322 0x9ec0038063001a 0x27e400b401f812e 0x11e4402417786de))))) (q (q (q (q (w 0x57400f89cb02ee 0x160413380c30262 0x12dc46a89210206 0xca404183fd0396) (w 0xb3c1ea83010322 0x8944a783310916 0x18c03784210772 0x25c13d800d000e)) (q (w 0x34f455e8178800f 0x7d200fc36d000a 0x58c02e80c1037e 0x17608e8125014a) (w 0x8c06282b30029 0x110421d805d00ce 0x279200ac3510462 0x2a444988ac70036))) (q (q (w 0x88c3d2801507aa 0x26141d38267003e 0x16439082cd1856 0x23ac45687ed101a) (w 0xdb4002827b11c6 0xd5c0e289410d36 0x21200ac01d1afe 0x1eac40987f30a7e)) (q (w 0x190400dc8b300ae 0x164390801f0446 0x25041b6800504f6 0x746bf8357038a) (w 0x285c2b3876e803f 0x16041d385a317f2 0x2c3c40b87f70462 0x23e41988ae715c2)))) (q (q (q (w 0x9ec4a08015003e 0x1143208914802b 0x149a00ac015027a 0x12cc3a982a100d6) (w 0xe442c480fb025e 0x1a942da8b7d0196 0x22fc3f68043041a 0x244400a86bd04f6)) (q (w 0x9c4457401f8d36 0x36446ed883b054e 0x1c00f801504f6 0xf6200fc00d012e) (w 0x1bc407d40238342 0x197c1a8868880af 0xf0c12e8c9b1166 0x2dbc289866b00ae))) (q (q (w 0x2df406583910b12 0x7c10686a50b6a 0x1a6c48880150d7a 0x7e0068097000e) (w 0x265c08e802314a5 0x6cc0cb80d915ba 0x5a4286813d008a 0x5400f80e1026a)) (q (w 0x1c04b827b001a 0x202415388c2802b 0x300c04088bf0fd2 0xcc413d85f702de) (w 0x190406e401f8842 0x15e32082648047 0x1084198812b003e 0x1c04b800d002a)))))))) (q (q (q (q (q (q (w 0x9342c189ce802b 0x43c29386d90966 0x24c40c184eb015a 0x16b40408191105e) (w 0x18cc488834b0562 0x1762fb869b034e 0xc441fd86d90e6d 0x3452031c6590596)) (q (w 0x16ac2fd85890792 0xda403181eb06ee 0xb4c26880f318c2 0x2834144828b06ae) (w 0x18ac49e40638272 0x17409c8a0d00c6 0x1ae2c48e3880c7 0x13442fd84f50ab1))) (q (q (w 0xc8c657836680df 0x12ca038c0710056 0x1c43ea86e514ea 0x1fb40f9880c80e3) (w 0xe9c040c01b115a 0xf0406380838352 0x160c2c4827b00d6 0x145c1568366810b)) (q (w 0x16ac49786070d2e 0x18242d28070815b 0x190448a80850c06 0x4dc09680ad00ba) (w 0xb4a038c17f02f2 0xf040414085928a 0x20448a4083922a 0x160c49780828103)))) (q (q (q (w 0xd9450e86970b12 0x88c3208081074e 0x17413d807700e2 0x149c3ea84b880e3) (w 0x1ac0754083821e 0x202041ca750106 0x15ec13a40ad874e 0x1f5472b86971cf6)) (q (w 0x1ac61f8713053e 0xb9c19140c18b12 0x3043048cd90d62 0x20c04083a7050e) (w 0x41c087805d04f6 0x1012060c64100e2 0x1a4428b857b015a 0x24bc70d86070d2e))) (q (q (w 0x9ec32080c10b56 0x11ac20240ad80ba 0x39ec35783611cae 0x2dca040c081074e) (w 0x1904040405f80be 0x88c0ba806f00be 0x9ec038810f015a 0x9c4404405f80ba)) (q (w 0x1445f88a90fd2 0x3404b827b00be 0x66a02fc007002a 0x10ec14780390686) (w 0xe9c118850104fa 0x1fdc56583850b02 0x2b9c57088a1102e 0x17413d805f0662))))) (q (q (q (q (w 0x25c003801500c6 0xfe40f04039801a 0x1b9436b80d50e6a 0x5e4235882f0c0e) (w 0xb2c164817d0052 0x83449e86730b5e 0x18c01c81910266 0x25c003801500ba)) (q (w 0x4ac02b4029801a 0x17401484210662 0x25c0068007002a 0x5607c82b4800f) (w 0xaa2014c0770d36 0x23cc47f86cd047e 0x5a406480e10442 0xd6c01587008073))) (q (q (w 0x11c718895119be 0x59c41b88ae8057 0xd64021817b0122 0x1c01c86b304c2) (w 0x34f400a4043801a 0xac02180770d36 0x9ac0bc817f0252 0x340038039012e)) (q (w 0x1bec3898000802b 0x633287770efa 0xae471814711d1 0x22ba021c1df11ed) (w 0x80a023c8f3014e 0x2dbc2d1802b006e 0x16042c38317061e 0x326c4e7829709a6)))) (q (q (q (w 0xe413583c51c62 0x1a6201bc0470086 0xc3c2825b0a4a 0x1f743938721059a) (w 0x9ac1ab80f90052 0xe40e580770d36 0xdcc1a883128007 0x98401582030a76)) (q (w 0x10c02380370006 0xe404b80150402 0x238a001c00d000e 0x1844794015849e) (w 0x5a014c9031022 0x166c0fd85230386 0x5600a88e4806f 0x11c00a80330051))) (q (q (w 0xc086800d000e 0x231c72988088007 0x19040004005800a 0x12944e78c9b0b1e) (w 0xf1a000c077078a 0x1f7418d8abd00d2 0xd5c45883511202 0x261413381cb0e42)) (q (w 0x22b40ed87ec802b 0x71400a40398066 0x20440d6889b06ae 0x1403b80391162) (w 0x561a88934800b 0x602380010009 0x5a406481af1215 0x11c000804501c2)))))) (q (q (q (q (w 0x11c01c8d888003 0xc3128001021a 0x60038097001a 0x22c448584371135) (w 0xb7444d40039206 0x225a002c8b11022 0x2f4a01cc8ad00fa 0x10e03e86cf19e2)) (q (w 0x273c64d80c7089d 0x33b411e83c50f3e 0x18fc1ca860f0402 0x22d44548807144a) (w 0x1401c853b0086 0xa5c2d085a30b7a 0x33c41a4400585ca 0x11fc45e404380fa))) (q (q (w 0xe402188b5100e 0x154417280050006 0x33b401b87e6800b 0x24ec0334047900e) (w 0x18fc48080170cc2 0x240c47288110fe2 0x7040b240578992 0x22b440687ed002a)) (q (w 0xd243f3401591d2 0x80402b801503ca 0x168c140804902fa 0xf545068c6517b2) (w 0x35fc1f583f11656 0x15441b48c610272 0x14086810f0206 0x1fc4138889a802b)))) (q (q (q (w 0x15e47288b11022 0x15c01c8043008d 0xcd406f822a808f 0x1bbc39787090156) (w 0x13b42c887630ece 0xc4356829109a6 0x1a442ac857b087e 0x2f6c028817d0ade)) (q (w 0x2f8c024804d06ee 0x4e400a8a0d060e 0x11c1ab836918c2 0x40c087810d020e) (w 0x1c04b800d000a 0x1252002c0010aa2 0x31346bf83eb05a6 0xda4630813901e6))) (q (q (w 0x377200ac69b06ae 0x25e401c86250086 0x30aa00ac0150aa2 0xa42018c077087e) (w 0x1d9c1fd85910946 0xc436b85270e6a 0xa2c144837705aa 0x3cc71882d3141a)) (w 0xd5c1b48c610272 0x63 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,376365811650103631436400803865),(1,67704494937345751435886632),(2,376365812240399441795106455577),(3,684600473231360025),(4,968384433085423656),(5,123155570753623),(6,10201145397),(7,792724804889280552),(8,968380033025499176),(10,172884213733461341402508004349979742421017),(11,14631420108),(13,7416041512780362383376),(14,38388006895664506824204313),(15,2576175533993207778840372146774041),(16,1153045214296391840),(17,8456560726),(19,35738087759892),(20,554657891730555616622861942814),(21,60450054503871650151710760),(23,37936842579973),(24,171523084265777587548654469886507848286233),(25,15101255881),(26,127001914949672),(27,8301940144666001514644),(28,1013419872153501750),(29,17047003262),(30,1393940871249055980718707395808251237808439320),(31,1040455223410761864),(32,52),(33,557137702626230871506165350430),(34,2089175),(35,4340802114449962233443861934620700),(37,4361173674477892109143088461840417),(39,34088551882759),(41,1040455223410761861),(42,571992890495377453),(44,17614360195764928077464282705336410133),(45,1040449723704746024),(46,314474552710815723167697772569),(48,8523364146485287649320),(50,1148541613997547677),(53,123315045764145496264917058),(54,391835709717291015),(58,20771337609743961784390299934842495001),(59,68723033874452),(61,314474551087313074802256969749),(62,123708011634760),(63,6789226061979630764072),(65,170158797699022538564539657861521324810257),(66,3468379728163712974853),(67,689131016530862120),(69,110510717607976),(70,55616491349508640773226512),(71,21103644621062941758269228964055973928),(73,84121834528808),(75,83571205644313),(76,84122371432488),(78,110510650499112),(79,110511187370024),(80,689132665798303784),(81,869295344135118995),(82,9798992004),(84,968386633316499591),(87,4685950429613471047711),(89,112713431982120),(90,55616491349509745386070056),(91,106115288473640),(92,71938096822548198350643335),(93,66195809783272061550067844),(94,2535541388632694783153534759567392),(95,571992890830741529),(100,86869875015710),(102,69822882498108619330920513),(104,1153061707440578720),(105,1393940870750534635070855588879369224822456351),(107,67074706038837),(109,1153045214564720793),(110,8456536150),(112,109959619199048),(113,123708816654469),(114,127008022667399),(115,38388006895679901597376533),(116,2141078451509365374299599177683660631248797720),(118,1040445326866129032),(119,64986884076248522906050600),(120,69826169716801),(122,1035945575529382021),(123,391845606865674271),(126,548888),(128,2535571094356827459098052686889001),(130,572025879065714767),(132,37782510923150869070675997),(133,1000293939749595542457611198527),(136,860288144343277592),(137,144296673280108484984461724082789865947157),(138,123708548612232),(139,3209981195944777162772),(140,55616491367525793296457768),(143,572025879065534511),(145,10268876934),(147,9445602264933259804712),(151,17614238570641620622588729482790772744),(154,85770363387932),(157,81920327385112),(158,117656200593472),(161,38388006918186353922859061),(162,9445881507353288368311),(167,87421443301508),(170,828762947488784520),(173,855784545655709843),(175,122106193817080500637327413),(176,7416460413525063573639),(178,1013416031379775645),(181,7895918115861831000198),(182,1148541614937071773),(183,554652148410678809195656421401),(184,391835709247488007),(187,9408879921269470126237),(193,563017030140936269),(200,37782843009597785577349145),(201,5719953972808401096545890828779538),(202,8043685727084177661992),(206,828759099466383400),(207,123152215310377),(209,999920078253678749),(210,69823399088004176815374468),(213,548905),(217,905329640255578152),(218,1148541612319826077),(219,14314894102872073764880),(220,423386198426509337),(221,8522967770889374326806),(222,571992890495377430),(227,4665511319942637105638917506580505),(229,68723436593172),(230,58035154658964850273067033),(231,16949624555412863758636742565744074756),(232,12684927108),(234,828753601908244520),(235,238713322185367569),(236,427876601297051668),(238,968387732828315801),(241,21104029967045927035778136684175392798),(243,6789149507382095675432),(244,77380661308229890298028072),(246,4685864843627626668057),(247,2535563674272599466825920662413334),(251,869295344537632808),(253,123708817088660),(254,423386197419933727),(255,123708547711043),(258,711654513232584737),(259,123709488111769),(264,9408708775686530392221),(266,563000535318700052),(268,17614096554156082120668584334258864148),(269,4686035980413466550289),(271,563003284164976669),(272,118205956489288),(275,1008889889078911009),(279,1040449724376080424),(282,869295893689606280),(292,1153045213155139729),(294,14610384314609596538926),(297,8456421449),(299,4178674085562518085737515502837800),(302,572025878931218477),(303,140202833838287),(305,77379554359468629979152541),(308,562979093835259945),(310,8264961087021922131993),(311,982955222011022847953982242820),(313,571993285329110386848210141224),(315,8523265057949247143976),(316,3210048755436209037334),(317,563003283292266521),(319,11544076420),(321,172884213530612483844347676568154527703061),(322,15436791894),(326,1004420928095117408),(329,100616522227752),(330,127005875298344),(331,21104029996760114239478186765776568340),(333,37220960057513148843226422896052346901),(334,1365185175439756402694),(337,20771337532983820924986807285862031364),(338,105565532897321),(339,968384433085472925),(340,1153045213155164319),(341,9445881507352818213009),(343,15503581224),(344,572025878663061551),(347,968387183273828502),(348,6789194543930004275240),(350,101717040627753),(352,828759099600601128),(353,37781330218940160975011864),(359,562985691106353184),(361,238718269719232517),(363,77379554359467530467352616),(364,100615985537171),(368,14362935382),(370,30830818381368988665061396),(372,1040449724912705671),(374,77380624414741741670965288),(375,18135916674773720695455750),(376,119860593524789),(377,8032148676692188641883245681147970),(378,1013420430030217256),(379,1148524018388901928),(380,968387732828266536),(381,1148541615004549206),(382,238718270792998917),(383,262473816915472123455556984870),(385,436884902009823263),(386,38388006918186353922916405),(390,106115557081245),(394,7416415360485822627972),(396,1148544913673625793),(398,1040449725248290959),(400,123153825849411),(403,9408879909721375940648),(405,60452046689177367575175200),(407,887309742174822532),(408,12885925995),(411,37782842865465004040462361),(412,9408879915221015134248),(413,12483698728),(414,2576175538225075449395465035399212),(418,8523220017553651859496),(419,123153758814294),(420,1013427577392996512),(421,1008876143908839511),(422,10201391128),(423,106114751537192),(424,12953460776),(425,11879456808),(430,1013416031312617512),(431,8523220010955307024424),(436,5839020087),(439,140203236384969),(441,123709488103488),(445,113263187828869),(447,1013430326641549465),(450,106115288719400),(452,101717107744808),(453,140203236368577),(457,140203236270257),(459,119860593139845),(461,5839020054),(463,9445746398264686805151),(464,2555846072693502838372161886076950),(466,7416415367633520762920),(470,4021840609816753848364),(471,262463237633904823839481896966),(473,33551455035463848864268334),(477,13503588686185123004494),(478,8032143720095996112946961548836881),(485,123615875086331373792002073),(486,123709890969806),(487,140200551833772),(488,1148541615004565708),(489,309515235771033296773925142548),(500,572025876515356719),(507,4685909879623900373021),(511,122106193731489567057715232),(513,905332389907210280),(517,4612140932572455116853),(520,58034601211620937035071528),(522,1153061707440529568),(523,69519949814697239953973289),(524,3911007016939516305433),(525,2576175536713659888926702904508444),(526,20771337609746077662833545067477958688),(527,21104029996758602934634219489259233305),(529,77379997225455333127299232),(531,1148524020536574109),(533,1000293939749523462320833110033),(534,69823399006939383589814312),(535,8523224525002375233576),(546,123159664861280),(547,8301904129062719234088),(548,7416307274094698725521),(552,69822255308792517060386856),(553,1148541614937415837),(554,1013431426018902040),(559,1071983718397173800),(562,1572971),(564,8486213898726973825049),(566,12027736546106405347334),(567,1148541613527785629),(571,7121271961105254645893),(572,140203236188200),(573,127008694264015),(574,455612413013654104781242163253),(575,140203236532383),(577,66497709304866584105386116),(578,1035945575865442438),(580,122060220391556),(582,1153027619828261021),(584,69827377619015),(587,8486466158589686390980),(589,170158797698987872616551550432839628750879),(592,140203236532414),(594,562980193548083220),(595,562980193548214313),(597,572025877991931983),(600,1013432525396369508),(603,68725651234869),(605,563003286043729937),(613,8781690562282554449942),(614,6752224489640378671144),(615,1040432129505411112),(619,69822218280196380820168744),(620,828750302635163782),(621,563009333559205917),(622,1148541613528064160),(623,1148544912465666214),(624,8301859079322549526568),(625,6752197464743005823016),(626,628928551690138829373604864024),(631,69827377635407),(632,8301971695155180470431),(635,172884213733369724469429574436891945762822),(636,47758178256986743457095704),(637,819742002123866199),(638,562985691240636436),(641,48854727042712330370368120658547875844),(646,100064014549046),(647,126452293746774),(648,4686035980413466746921),(652,8523219990611120283688),(657,8302025738900263403679),(692,4611978782643293782047),(701,563017027187785773),(702,17613609726801645568909298694829056021),(706,572010485097168925),(709,436891499951816733),(729,436892599463444511),(735,4686035980413466574877),(743,4686035980413466746912),(760,9371954918371362455710),(773,1148541614937571529),(799,127007486189734),(827,112713432015001),(834,77380624464301681490378945),(850,572010485164269593),(862,7181353014),(867,1182057924753260983506807394971399410128404484),(876,1787965337157812228),(879,1823994134176776196),(881,571992890495377446),(882,178283314408939000453610389508),(886,13758963848),(890,3252501),(891,572017632325591071),(898,3318043),(899,3318049),(907,3252519),(909,140201625657503),(914,1819512527466643500),(915,1842030525603495980),(918,391843405828882440),(920,824242854582845526),(929,3252551),(932,14942340130748496445506),(936,17114603727),(937,262470492148165809933201719312),(946,67294743390343628106073905321132367893),(950,1884201),(976,423386197419933718),(977,1040455222470844551),(983,869283245211238428),(1007,85766269542453),(1036,1013428127618293917),(1045,119860593524836),(1047,51682885181459),(1050,13422362665),(1051,123708548587677),(1053,10604044318),(1057,4095636594410358423596),(1063,1638441),(1065,8301904129062719357064),(1098,391848905400533023),(1120,1148541615004549255),(1160,572024229798355023),(1170,436896996973273119),(1176,69827377741886),(1180,17047535742),(1184,572025878662799391),(1186,51682885394454),(1187,34088551882774),(1188,391847256133115935),(1190,689133764974657566),(1204,833201119059836952),(1206,127008023060630),(1207,123709487833241),(1209,77380661164109754017243289),(1212,15033229408),(1213,55616233081574212350754844),(1214,869283249036443676),(1226,118210990096519),(1227,112713432014995),(1236,1013396238090027144),(1238,4686035998007800373303),(1245,69824827285535),(1251,1040445326731427912),(1252,563017030140600349),(1255,69827377725500),(1256,571992890495352870),(1257,6789122481387425824901),(1263,391848905400557599),(1266,34088551882790),(1269,140753461969100),(1273,38387896237737305700835372),(1275,122060488827037),(1276,140202430685341),(1280,8522967772538641825847),(1283,1148548761561579679),(1286,30240126844950),(1289,238708374114467845),(1290,1013430326641557663),(1291,8117414157133750182035),(1294,563000534983155732),(1298,8523260544995784310824),(1312,562985690770677785),(1322,15436677244),(1326,572025877991710751),(1335,7416419867934143488133),(1340,855787295844065437),(1350,123708548628616),(1351,7121271975399778410649),(1352,69827377872958),(1353,1040455222470705287),(1354,572025877991792671),(1356,819742001922236439),(1357,572025877991768095),(1359,17047289982),(1360,13423067166),(1361,13423263798),(1364,7379517371482253041727),(1367,1638524),(1375,7121289990348714803263),(1381,869299739899117598),(1392,876604),(1395,8389484636),(1401,572017631654305817),(1402,127008492937417),(1405,15436333086),(1408,15034024032),(1415,8523702366),(1417,141295700901952),(1418,1148544913472233662),(1424,562985691508899871),(1431,247725469846462489),(1438,17114652838),(1439,1884284),(1441,14362001449),(1445,1148544913673625776),(1454,1040445324516835400),(1458,563003286043754525),(1464,572025878662783005),(1470,572010484358963225),(1472,463906499438460975),(1478,13423050780),(1481,13423345728),(1482,563017030878896181),(1484,436900845800628241),(1490,1035950524204638342),(1498,572025878662602781),(1505,828750302635262087),(1511,563003285842878496),(1516,2576128491667288936085707345477676),(1520,1040449724912951455),(1522,572004985794191385),(1525,1153061707239112879),(1529,391843405828792327),(1531,292768064196567069),(1533,122601385639958),(1536,15436529718),(1542,8301827550826086908040),(1543,1040449725181534344),(1546,436871705521192977),(1547,1013431975439507609),(1548,571987392802840601),(1554,572025879535558743),(1557,32989040254996),(1561,140203236532443),(1570,1040449724912705683),(1573,77076142303916159324823576),(1580,119687567288493311217205314),(1581,869283245211238424),(1582,120959769190533),(1584,391847256133115929),(1585,572004986935042073),(1586,262474118076930293647676858374),(1592,14905541226988472623148),(1601,51682885427219),(1611,65965089389670053909351535265074847765),(1613,69827377856572),(1616,572010485164728400),(1617,828750302903738518),(1626,140754603008190),(1630,14905446628856175190060),(1640,1153061707843240140),(1645,725163654659670032),(1647,562979092895604761),(1651,391842306719981593),(1652,725165861937610782),(1658,454899300049502253),(1667,123708817023136),(1674,391843406298685460),(1675,716156463525953590),(1688,91812912341014),(1693,391848903789715476),(1696,7895909108658213396501),(1699,126457260245020),(1706,15033172009),(1708,10200883224),(1727,572025875844210733),(1732,15436873824),(1733,14352044306644888551455),(1735,15436283928),(1736,10469826588),(1739,1884360),(1757,423386197420032007),(1758,1013431426019295304),(1760,69825095983126),(1761,571987392802971689),(1765,454896551404675113),(1767,17614339905927684190041041413173665798),(1769,1035949974515990728),(1772,139653413404798),(1774,15436611648),(1775,711652309847171095),(1776,562985691106377760),(1787,232759023551496071958751133700),(1788,936859236566245521),(1791,123708548292741),(1796,109964048523328),(1797,126457260539968),(1800,30226355516597670351446041),(1808,69825297080375),(1809,140203236270263),(1813,184664628830322705),(1814,1153061707037786271),(1816,562980193548083225),(1819,1013430875927879839),(1825,60755606805102523877343380),(1833,123709488029855),(1839,436884902009708561),(1845,562985691240636452),(1847,16948995716527066676862577939511820292),(1848,105007051874326),(1852,121509860581509)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2518463 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x229c402846f0fc9 0x13601c88e48093 0x22f402bc5db0c15 0x16046c48043100e) (w 0x1342a883c5143a 0x1ebc365812680bf 0x22c4485889b1596 0x22f403287e680c7)) (q (w 0x18c021853b100e 0x18942a8804d00be 0x11a021c0150062 0xc40218103021a) (w 0x42a88005002a 0x60038097001a 0x205c11f86cf0551 0x447588b7120a))) (q (q (w 0x9ca000c007001a 0x23cc44d8295070a 0x1648188e51162 0x226200ac373115d) (w 0x5600a807d0066 0x3460c802b000a 0xe2002c001000e 0x306400a402b9832)) (q (w 0x3400289790056 0x4f2002c001000e 0xd1c00680e10066 0xeea002c005000e) (w 0x12443c286df08d6 0x15ec00ac7270e4a 0xfd458781b9010a 0x1a5c226854507da)))) (q (q (q (w 0x1a6c6318a9b0b82 0x92c26e402b8266 0x5f2018c8a70fca 0x4cc5f9805104f2) (w 0xda473782e48087 0x82441786e4808f 0x14668a872d03b2 0x2242018c07d0061)) (q (w 0xc445a88bd08f2 0x5a001c04d0006 0x114c24b85cd08ae 0xc445e87e70ea2) (w 0xc602685510a76 0x1b2c1c284270879 0x1fc444d83510812 0x189401888b11216))) (q (q (w 0x20dc6ee40038006 0x2faa018c6251b22 0x15ec131869117f6 0x1b3c3f6805906a2) (w 0xc447588ad11e2 0x31841ea836906ae 0x11c02886251b12 0x2cbc16983ef0086)) (q (w 0xd5c1b48c6101ee 0x4cc673802b0006 0x25c0068001000a 0x4dc2364001800e) (w 0x16dc2a18dc10aa6 0x162c88003895a 0x42a015c233006d 0x204c018c3050eca))))) (q (q (q (q (w 0x1a6c21083311012 0x273c64d84d3152a 0xc43f940378772 0xcc401b802b0fd2) (w 0x326c269869b0842 0xc608183b9139e 0x1d94638825d11cd 0xcc401888bf060a)) (q (w 0x273c64d84d30842 0x1d9c00240378772 0x9c03b87270e8e 0xfa42108331006e) (w 0xee44e78c9b09a6 0x1a5c25589f2800b 0xa6c03b836517b2 0xcc4463830507b6))) (q (q (w 0x134c1f4869b0842 0xde1dc89cf1936 0x99c0bf80690689 0x85c0e68329119e) (w 0x434520841919be 0x7b401b80050362 0x237a002c4210662 0x233c45f80379696)) (q (w 0x378416786c70652 0xcc41dc820b1642 0x10e083810f0842 0xac40a84791039) (w 0x1fd423f87da808f 0x11c02440518ff6 0x11fc406404780a2 0x128202cc8e911e2)))) (q (q (q (w 0x11a440e8c6107aa 0x14402c802b008e 0x10e081810d0086 0x22c0528a93038d) (w 0x11c0288125023a 0xca401b88ce808f 0x1640238a410832 0xcc402182e51a76)) (q (w 0x65411340378842 0xb4c67a81070d8e 0x4e427e83d713f2 0x226c136835718c2) (w 0x10643f8890108f2 0x240c47288c71216 0xcc41dc8005006e 0x25c00380010842))) (q (q (w 0xac6c84005801a 0x2a5401bc1031076 0xb3c6384043821a 0x16dc6e0893102ea) (w 0x10c45f841b0eca 0x4142108331021a 0xee44e78c9b09a6 0x1dc32083ac8087)) (q (w 0x326c269811f004e 0x1ea2013c3b9139e 0x1d942b5842b032a 0x239446388110836) (w 0x9c08680430fe2 0x273c64d810509a6 0x108419883b9152a 0xb3c1cd86c6804f)))))) (q (q (q (q (q (w 0xee41058b210266 0x41c08784210662 0x114c12f83d08087 0x7ec2cd802b103a) (w 0x5c2c9860a808f 0x1fec3ed87510bb6 0x5b2023c1fb008e 0x23c440687ed0bb6)) (q (w 0x40c0868043008e 0xcec2d181a28087 0x11cc0078553002e 0x1bb424f829308c2) (w 0x47429d808b014a 0x15c3ed400f9bfe 0x11c024800f0ff6 0x1fb40da8896801f))) (q (q (w 0x3e00788f1101a 0x99c00786411c21 0xd941b585810d2e 0x10c27e8d3b042a) (w 0x18940138d890772 0x4003800d000a 0xac6a04005812e 0x3e0818033101e)) (q (w 0x5a013c3b9017d 0x157c4fb80e3138e 0x20343f685d50912 0x3400788e311d2) (w 0xbec30540438206 0x8842cd88ff03f6 0x10c01380e1026a 0x40038097001a)))) (q (q (q (w 0x10e0868103000a 0x3a023c1ff117d 0x25c0008005004e 0x20642948dd2801f) (w 0x238c40687ed0baa 0x404b8027001e 0x140218625021a 0x140218023001a)) (q (w 0x9c3208028801f 0x3c47283471202 0x40038097001a 0x1bb4278400f800a) (w 0x474291808b0a76 0x203c2cd802b0466 0x225a014c0330fde 0x238c4068e531856))) (q (q (w 0x9e1dc80270052 0x1062014c5930799 0x9c1dc8c2b0d7a 0x3c0068005008e) (w 0x226a013c0970002 0x2fc27e8811054e 0x231c47984190fe2 0x34013890511ca)) (q (w 0x25c00083b9000e 0xa2013c00f000a 0xbea014c60b0ea2 0xa423c849708ae) (w 0x1434019853b0ea2 0xee401988ff1856 0x3c01380e1068e 0x340038001000a))))) (q (q (q (q (w 0xcc5a14001812e 0x3400088350002 0x1e64b824c800b 0x204420c82a70fe1) (w 0x5bc00f88c711e6 0xee405f80f1066e 0x204c5f0889c801f 0x7e5a1864b0eda)) (q (w 0xbf40f782a31b95 0x74003402786ae 0x6c4808c15083e 0x38c434d80d7004e) (w 0x243a003cd7f1b86 0x3c00f80070c96 0x1d4c03c812e800f 0x16d432588cb001f))) (q (q (w 0x13bc35285890b06 0x306435e8d5516fa 0x13bc0074007800e 0x16d45be85890b06) (w 0x34003400f8d4a 0x20d404b80050002 0x13da002c001001a 0x1f445940078772)) (q (w 0x1dc1e9401d913a 0x7c01b8030803f 0x2e541f4841909a6 0x192c00e83b9139e) (w 0x15f200ec5f70d36 0x45c6e18d7f07d6 0x760d5801d18c2 0xcc457385811c6d)))) (q (q (q (w 0x5200ec01d102e 0xfd458781b904d2 0x2144a2854507da 0x4cc6318a9b0b82) (w 0x5634d81ab003a 0x1e0b88077000d 0x1a5c6e084ab0835 0x761ff810102ea)) (q (w 0x23ac08b80070071 0x7200fc015117e 0xfa414184d30eca 0x1a6c1dc89cf172a) (w 0xaf40b2401d821a 0x1fb400e88ad00fa 0x23ac2fb801f021a 0x40028015117e))) (q (q (w 0x54406800d012e 0x3404b8001000a 0x2f944dd804c803b 0x342fb8015003a) (w 0x560028001012e 0x2404158805d052d 0xd2c08b80070c96 0xecc3a18002800f)) (q (w 0x174073818305e6 0x1a6c1588c250b5a 0xe1a580071aaa 0x9a4248819f1085) (w 0x25142ac83ed07ea 0x2a6c2e0800f15e6 0xc841a580030266 0x25c0068005002a))))))) (q (q (q (q (q (q (w 0x192c06e40038002 0x922002c0030002 0x75c3d540078d92 0x1b2423782ab0fe6) (w 0x1eaa007c9151026 0x38ac48a87f3000e 0x192c007813319ce 0x3e3258000800f)) (q (w 0x4006800711ce 0x1d2003c003000a 0x192c1dc89011196 0x1c0028001012e) (w 0x7653c8210802b 0x1b436c85170779 0x88c50981070106 0x9ec00d8079182a))) (q (q (w 0x5400789011196 0x1c0028001012e 0xe9c00e87f6801f 0x2b8449184db081e) (w 0x194c48288170662 0x1c0018097001e 0x340c88d54801f 0x140078007012e)) (q (w 0x1d6429040158002 0x16bc10686070796 0x12bc25488d3120a 0x3c0998e2b002a) (w 0x1c0028001001a 0x561dc8074801f 0x29433e82990171 0x7416c830d0866)))) (q (q (q (w 0x103c2468397057a 0x5445686cb0e36 0x6443f6880d13f2 0x22fc47888e504f6) (w 0x25c006800f11d6 0xc00280070002 0x401987c88003 0x1846c74003801a)) (q (w 0x343e484f9000b 0xc3e680450fb2 0x143e440078002 0x1f02002c00d0002) (w 0x1143ec822f1282 0x363c00087b70f9a 0x1c3e180030002 0x43e580050002))) (q (q (w 0x292001c0010fae 0x22c08a8a9308b6 0xa54088815a800b 0x3b43768016800f) (w 0x8043c88a15013a 0x14ec35984e50436 0x1f2400280070f82 0x1e00087d7001a)) (q (w 0xaa007cc5b0691 0x1f0c00387b5023a 0x154400281d3001e 0x43e487cd0006) (w 0x9fc1af4007801a 0x7243c880b1013a 0x3fc100820f040a 0xee4212845502d6))))) (q (q (q (q (w 0x1f0c31f838307ce 0x1f0403e82950222 0x6400387b714ba 0x1f243e680050026) (w 0xc3eb8551001a 0x8c450b40078002 0xbbc2c083a71bbe 0x13bc0128ca1014a)) (q (w 0x57c3e188430dbe 0x35fc0dd8dbb1c42 0x1f041ab89ad1906 0x1ae4335845f0a32) (w 0x27243da82b1184a 0x3f434d80070b5a 0x189400687c90fa6 0x1e00080030fae))) (q (q (w 0x10541a9899704a9 0x2d2c0028751002e 0x30cc364847f0632 0x1f0c67a80e8802b) (w 0xd5c00087d301fa 0x1b2c6258cb48033 0x1f3423c87c10032 0x1c3ec87cf002a)) (q (w 0x1f2400186250fae 0xd32001c00d0002 0x400187d10002 0x95a000c0011ab2) (w 0xe04398818116ba 0xe24243809f02aa 0x16c1704003852a 0x400180078002)))) (q (q (q (w 0x23dc0198d96801b 0x3600680159206 0x5c619814311fd 0xbd454688af138e) (w 0x5cc07e84451132 0x121c059809f001a 0x17c462e40198002 0xfc17c81a5051a)) (q (w 0x27c02282e915ea 0x6447e401b8002 0x6600080b30036 0x173a00dc3531819) (w 0x2dc429401d841e 0x1e9400e8b93003f 0x24c200ec0010036 0x21c0a685630b46))) (q (q (w 0x11ec18e801d004b 0x2a7c4b78aa107e6 0x2abc0068aa3008a 0xb8400080e50246) (w 0x960128000803b 0x26a410085bf1719 0x6f2013c001030e 0x22ca013c0270252)) (q (w 0x19240128027003e 0x2a841f98aaf003a 0x2a8c072896f0246 0x40228a9f001a) (w 0x64580801905c2 0x11dc052400d802a 0x4640a68157010e 0xb5c0e882ec802b)))))) (q (q (q (q (q (w 0x661a886cf088e 0x24c4e9401d816e 0x41c481190e62 0x405b8014803f) (w 0x419784ce802b 0xdfc54a8804804b 0x11c40098017004a 0x2a340598005022a)) (q (w 0x4e000809f0a76 0x2a8c2708a951541 0x2c01a80010026 0x2e4a009c00d0002) (w 0x133c1ae814b000a 0x2242012c0010016 0x1acc00580250032 0x4c000817312d2))) (q (q (w 0x5247214013801a 0x660008239000a 0x40b980fd0285 0x6454c81bc804b) (w 0x41b687a30246 0x2c0128aaf0842 0x201a012c001001a 0x1e8c17a81230032)) (q (w 0xe7c06d40278002 0x2a8412886cf1a0e 0x2015c0011726 0x9c015401d803a) (w 0x9400e88bb14ba 0xdb435980010016 0x12009c00d0026 0xc9c2678a9f0296)))) (q (q (q (w 0x2cc4f540058002 0x2a8c36486750a76 0x160008005114e 0xec0a5808703a9) (w 0xe2414a8327099e 0x48c00c401d8002 0x423f8a9f0f46 0x1ecc067801a8033)) (q (w 0x20742b4820f055e 0x11c400b8c33124e 0x27c3d18a8d0166 0x804010401b8002) (w 0x15a461986c90ea2 0x6c5578aa1153e 0x141b684210032 0x34000800b0026))) (q (q (w 0x6e36681e88033 0x3400580130009 0x30cc00b40058002 0x2a3405988bd08e2) (w 0x2a7a010c09f05ea 0x840008b930036 0x64002836d0002 0x34000800b0026)) (q (w 0x624050818c800b 0x12943f340138002 0x6600081030242 0x8627e81031c85) (w 0x127c0a288c10909 0x14ec05986c90052 0x205454a891d013e 0x1448d800b09c2))))) (q (q (q (q (w 0x96000800d0aa2 0x205411c814f0041 0x1084000891b14ba 0x23045d24021913e) (w 0x3d4010891d0052 0x1429d80b3093e 0x27c006800b0aa2 0x146cb80250002)) (q (w 0x297400d891c8043 0x4c44f814f102a 0x94405b844706ba 0x1448d8021116a) (w 0x16000800d0016 0xe00080031131 0xba4201845b0349 0xc005c09f08ea))) (q (q (w 0x54426740038002 0x3f444c80af101e 0x8635e800102e6 0xe240ac842d0315) (w 0x3940918aa3004b 0x8600180010042 0xc01080070a19 0x2a8a001c625000a)) (q (w 0x135c5514007803a 0x1400080070b5a 0x6da00ec0030c4a 0x16bc06940219b16) (w 0x2cc0bb88050426 0x22941dc821f0fca 0x11940b980fd114e 0x10840018625000a)))) (q (q (q (w 0x1f7a013c001003a 0x317426f84291cf2 0x80418a803b0652 0x5541c083a50582) (w 0x27c0138389052a 0x390a013c01d0002 0x3174090822d1a2e 0x273c5b885810fca)) (q (w 0x146440288a50772 0x119400e8027015e 0x40b980fd0006 0xe2108625000a) (w 0x40b981090079 0x42427e8113124a 0x1400081731cd6 0x18942328aaf003b))) (q (q (w 0x382013c0030842 0x9e013802b84a6 0x5cc1b1829d06c9 0x158c47e40318002) (w 0x23c18586bb0b46 0x13c07880310752 0x4a41fb805513a2 0xd5c3128005128e)) (q (w 0x9c019c00307c2 0x40b980fd060a 0xc01383e10c4a 0x3f40a18032806f) (w 0xc312800102e6 0xf8450080368067 0xc3128005004e 0xdbc50382f0804f)))))))) (q (q (q (q (q (q (q (w 0x2cf414089e507aa 0x9c33a80b30006 0xf7c5fb40378002 0x2c47f80370192) (w 0xde0018001004e 0x4d40bb83030191 0x23f41dc80b3006e 0xc312800511fe)) (q (w 0xde01380010016 0xedc17f82811679 0x119400e89271226 0xdc00186250842) (w 0x1fe433b81768073 0x74493881b0072 0x1401b892508ca 0x400184210c4a))) (q (q (w 0x28040198027804e 0x14001802707c2 0x2c09e40038c4a 0x9e00180010056) (w 0x2dc04c834f0339 0xae40948d308057 0x2dc04c834f030a 0x168c58a40338002)) (q (w 0x103c01987b11732 0x40c0e7881b046e 0xd8c1b28267005a 0xd5c000817301fa) (w 0xce4778625000a 0x25cc21e8a991ce1 0xcc1d38b130726 0x22ec05b892706da)))) (q (q (q (w 0xbdc3fc40338002 0x449388bb0066 0x140a019c0270006 0xc201bc6f50e2e) (w 0x37da018c3570282 0xb400081731b76 0xe61ab836506c6 0x31641fd8589096d)) (q (w 0x283418380390b5e 0xdc39b8031128e 0xd8c1b28ae1005a 0xd5c000817301fa) (w 0x2e4a016c0050212 0x373c50640318006 0x16bc6dd813f1292 0x4a01bc00506ae))) (q (q (w 0xdc4be83a10252 0xf0c002810906ae 0xc013802d0762 0xc405b80330c4a) (w 0xbdc3fb403f8002 0x424018803f1246 0x1401380010066 0x4a472140318c4a)) (q (w 0x6401b83a119d2 0xd5c1b688b70fce 0xf0c00281090002 0x672019c02d0762) (w 0xee1a883390076 0xdc1d0812912f5 0x1fda01bc3570002 0xcc05b8037046a))))) (q (q (q (q (w 0x42401683c30762 0xb6000809f000a 0xb445d80b70075 0x40138031013e) (w 0x1c013c0030c4a 0xbac1e7837c800f 0x289444882c103aa 0x27c0b98969117a)) (q (w 0x25a4003809f0076 0x40b98003004e 0x123c248806a800f 0x8a428f80731942) (w 0x40b980fd083a 0x1c9438387271376 0x38846bf8b0f0562 0x22b2013c02f0b5a))) (q (q (w 0x1e8409480271c86 0x9346328ce904de 0xac46bf87e70072 0x3f445d80190212) (w 0x26ec1b6800102e6 0x388458783571b76 0x10ea00cc0050b5a 0x25f41ea83a706a2)) (q (w 0x16b408489310072 0x9e00080b71376 0xe9c1a88abf1401 0x8dc05b85ad0072) (w 0xdb4002802709f6 0xc00380190002 0xfc41d7402f8c4a 0x3f40158a0104ce)))) (q (q (q (w 0xd5c6dd800102e6 0x189400285ad161e 0x142d68b990f62 0x58426c402b8c4a) (w 0xac477809f0063 0x9c27d8237005e 0x41b68019016e 0x189400280070006)) (q (w 0x16b422888908033 0x25a43128005000e 0x40b980030032 0xbe00c8aa28057) (w 0xbc26784e3085d 0xc00c896906a2 0xbe015800102e6 0x8040b081230119))) (q (q (w 0x2ed425d8b65100a 0x27c13b82350fca 0x1c2d6802f090e 0x644b48625000a) (w 0xac00081730006 0x2e4a00cc019006a 0xc00088af0016 0x2534651402b8032)) (q (w 0x405b80190126 0xbc23e82c0805f 0xac1a88001016e 0x1fbc07787da805f) (w 0x144a0897d005e 0x2dc00c80070c4a 0x52015c0010056 0x2724015402f8486)))))) (q (q (q (q (q (w 0x1c34d8625000a 0xac00188ba8057 0x90c00a88fc8067 0xac00c87f90002) (w 0x2c47e40158066 0x279418583b28017 0x16cc2c583f30dee 0x3f42c288ef1036)) (q (w 0x14008804b02e6 0x6c400080b701de 0xac019801511fa 0x5631280070032) (w 0x52018c2370061 0x64000802b0016 0x22bc02d88908017 0x1fbc121801e802b))) (q (q (w 0xa54547880f176a 0x1c31280051132 0x2c00a817312d2 0x7e00080030032) (w 0x20145da802f0fc9 0x440778123004a 0x1c3128005003e 0x2c00a817312d2)) (q (w 0x1e00080030032 0x133c0fb80930e61 0xc00c800b002a 0x2c44c82950002) (w 0x94452401f8032 0x1c00f80110246 0xc00c800b002a 0x77415b40038002)))) (q (q (q (w 0x7445a400782a6 0x1ac205400b8006 0x16ac2d287270e92 0xb0c01c83d7197a) (w 0x2e0401e8cf50772 0xd5c000817301fa 0xc70580118212 0x382200ac4650016)) (q (w 0xd5c0058015112a 0x2e0018a5508ca 0x1b240688dbd0c21 0x23c440682390bb6) (w 0xc70589df0c8a 0x2c2228001000a 0xbdc3fa400b8002 0x448d891d0212))) (q (q (w 0x1fb200ac6450006 0x42400a88f105ee 0x2c0018a550002 0x400d8dd8802b) (w 0x2c00a84450006 0x382005c36d0002 0xc005850f0c8a 0x22d448b801c8017)) (q (w 0x4200ac0031236 0xc2328ddd13be 0x17344154011802a 0x190401480b30ea2) (w 0xc00884451272 0x2cfc00a80010016 0xb448d40118006 0x4246c840198006))))) (q (q (q (q (w 0x7617a84448037 0x7e00880010016 0x6400f801b167d 0x4421080b7046a) (w 0x4005809f0006 0x2c011850e8017 0x138c009400b8006 0x1092008c00102aa)) (q (w 0x2c841678de10936 0x1fd426688150426 0x245c00288e9043e 0x40b980fd113e) (w 0x365a009c3b90006 0x40c24140198006 0x16042c48c5d0432 0x40b980fd017a))) (q (q (w 0x8466d401b8772 0x6c2d586070a2e 0x109416784650602 0x3f410f8bcf1bc2) (w 0x8041dc809f02e6 0x6e00083890022 0x1fa00fc1230315 0xe2404f80f5062a)) (q (w 0x6400580031802 0x1c140c9400b8002 0x57c488833d03c6 0x35fc64180391c42) (w 0x5cc07e801514ba 0x1a6c35c8c250002 0x11940c18c010b5a 0x1a6c00185ad1392)))) (q (q (q (w 0x183c2a58e42802b 0x14ec2588239029e 0x190407a81150166 0x1404f8a5d15f6) (w 0x2c00c8015088a 0xc60080010006 0x20145da87e4800b 0xc411a801d004e)) (q (w 0x27c0058005016e 0xc59f80010032 0xc00988b4800b 0x1fb2009c00506da) (w 0x2bc10f880d099a 0x3f432288eb115a 0x203200ac00102e6 0x13847058645152a))) (q (q (w 0xc0098015088a 0x4e00080050016 0x56001801b1bb9 0x46c20881e70749) (w 0xdb407a83150316 0x4c001809f0712 0x2bea00dc0050002 0x1114270801b152a)) (q (w 0x2c0018013002a 0x1eb2009c001000a 0xa4c25d8123016a 0x133454782370fea) (w 0x41c4800302a2 0x461218010802b 0x5440a8bb51a8e 0x16b400083890006))))))) (q (q (q (q (q (w 0x48c05a87a4802b 0x8dc3f682930976 0xe240a884cd151e 0x443f6401b8002) (w 0x16b400d880d176a 0x41c480150c8a 0x3d418a801e8023 0x1114008809f0366)) (q (w 0x2c001801306ba 0x2cfc00080050712 0x1600182850006 0x3f444f81431169) (w 0x2cfa005c00102e6 0x18a454840118006 0xc371800b07c2 0x37740018c010022))) (q (q (w 0x11400189390006 0xbc000400b800a 0x250407787db000a 0x405b800516e2) (w 0xc49c800b0022 0x3622008c005008a 0x4e000800305ea 0x34322820711c9)) (q (w 0x4c00080050aa2 0xc600800b0022 0x400480188007 0x17c2001c003000a) (w 0x116c62e849909fe 0x213a002c47515ea 0x2600180010112 0x213c00081571329)))) (q (q (q (w 0x105c48e400b8006 0x400280030c8e 0x36001884f008a 0x4600180530ed9) (w 0x9140088aa90655 0x8040a680a5001a 0x1934000818f0316 0x3600182a50016)) (q (w 0x2540528c451219 0xc323864b0002 0x225c28888ee8023 0x19342a8801101c2) (w 0x36005800d0006 0x247444f83f70fe9 0x292008c0451206 0x1fb2009c095188a))) (q (q (w 0x2394070889707ee 0x8e411680110026 0x340a9818b0312 0x191c32685510002) (w 0x48c00182a50016 0x692005c0010016 0xa006c01300a6 0x564b680118eda)) (q (w 0x303a004c0090151 0x1c00480110026 0x40ac8014800f 0x22cc0058003109e) (w 0x292004c0030c96 0x31141748013000a 0x1600080450022 0x108c34287a30019))))) (q (q (q (q (w 0x305c367853b0ba2 0x114000800504a2 0x112405d40058012 0x19dc1bd8121002e) (w 0x400380048013 0x144278002800b 0x5cc03d81ca800b 0x29bc05240078002)) (q (w 0xe1c09080a31786 0x1447a400b8486 0x22006c0030c96 0x22cc409884309d2) (w 0x129c4dd80070252 0x191c07e81bb0286 0x30942d6884f0eda 0x345b887f30562))) (q (q (w 0x192c00081731226 0x33440940078006 0x227400588b3152a 0x345b887f3000e) (w 0x213c000864b1226 0x7f2003c0030eda 0x3409f85af0996 0x192c00389150cea)) (q (w 0x232004c0030eda 0xa9472f813b19b6 0x3f421083b9043e 0x227400481731226) (w 0xc325864d0002 0x1c6c71682f08017 0x22cc365838b081e 0x227400488130016)))) (q (q (q (w 0x1db43258007122a 0xcbc0c340098006 0x14fc6fc824108b6 0x1fcc09d87ab0136) (w 0x22cc1dc821f1cbe 0x1c48a80091c46 0x244c07e884f0eda 0x40b980030c96)) (q (w 0x263648cd0800f 0x144452e800f1165 0x48c0fd8009122a 0x213c3b687a30a76) (w 0x5cc001864b1226 0x140038445001a 0x2a5448a400b8002 0x48c40981fb0012))) (q (w 0x1db43d1853b019a 0x227403e88b3109e 0x3400384450016 0x193400280011226) (w 0x2080030c96 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h52 h58 h59 h60 h64 h106 h108 h120 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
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
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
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
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2518463 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3963,(R u1 Z3 1),(R u1 Z3 1)⟩,Z777,Z1582,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨Z164,(R Z4040 u90 90),Z164,Z164⟩,Z936,Z1813,Z2852⟩,⟨⟨(R (R Z455 u89 89) u105 105),(R Z4133 u114 114),(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,(R u21 Z1131 21),(R u101 Z1987 101),Z3427⟩,⟨Z592,(R (R Z1391 u89 89) u123 123),Z2329,Z3821⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3982,(R u65 Z32 65),(R u65 Z32 65)⟩,Z794,Z1606,(R u52 Z2554 52)⟩,⟨⟨Z188,Z4059,Z188,Z188⟩,Z985,(R (R Z1870 u108 108) u116 116),(R u57 Z3117 57)⟩,⟨⟨(R u106 Z498 106),(R Z4159 u126 126),(R u106 Z498 106),(R u106 Z498 106)⟩,(R u85 Z1169 85),(R Z2034 u56 56),Z3521⟩,⟨Z651,(R u85 Z1481 85),(R Z2379 u126 126),Z3904⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4000,(R u65 Z71 65),(R u65 Z71 65)⟩,Z814,Z1656,(R u60 (R u52 Z2649 52) 60)⟩,⟨⟨Z331,Z4080,Z331,Z331⟩,(R Z1040 u116 116),(R u101 Z1896 101),(R (R Z3259 u123 123) u125 125)⟩,⟨Z532,(R u120 Z1218 120),(R u120 Z2057 120),Z3635⟩,⟨Z705,Z1517,Z2401,Z3924⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4020,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 (R u1 Z849 1) 21),Z1765,Z2770⟩,⟨⟨Z386,Z4102,Z386,Z386⟩,(R u21 Z1078 21),(R u101 Z1939 101),Z3327⟩,⟨Z555,Z1296,(R (R Z2218 u105 105) u108 108),Z3742⟩,⟨(R Z749 u143 143),Z1560,Z2424,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3967,(R u1 Z11 1),(R u1 Z11 1)⟩,Z782,Z1586,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨Z176,(R Z4044 u90 90),Z176,Z176⟩,Z954,Z1825,(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨Z465,(R Z4139 u126 126),Z465,Z465⟩,(R u21 Z1141 21),(R u101 Z1997 101),Z3475⟩,⟨(R Z614 u108 108),Z1428,Z2343,Z3865⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3986,(R u1 Z37 1),(R u1 Z37 1)⟩,Z798,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u52 Z2601 52)⟩,⟨⟨(R Z270 u5 5),Z4065,(R Z270 u5 5),(R Z270 u5 5)⟩,Z992,(R u37 Z1876 37),Z3168⟩,⟨Z512,Z1182,(R u120 Z2045 120),Z3545⟩,⟨(R Z666 u69 69),Z1501,Z2386,Z3909⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4004,(R u1 Z91 1),(R u1 Z91 1)⟩,Z818,(R u37 (R u1 Z1666 1) 37),(R u60 (R u52 Z2661 52) 60)⟩,⟨⟨Z344,Z4086,Z344,Z344⟩,(R u21 Z1052 21),Z1905,(R u120 Z3298 120)⟩,⟨Z539,Z1222,(R u122 (R u106 Z2160 106) 122),Z3661⟩,⟨Z719,Z1529,Z2408,Z3928⟩⟩,⟨⟨⟨Z141,Z4025,Z141,Z141⟩,Z894,Z1782,(R (R Z2804 u114 114) u126 126)⟩,⟨⟨Z400,Z4107,Z400,Z400⟩,(R u21 Z1085 21),Z1958,Z3357⟩,⟨Z559,(R (R Z1313 u58 58) u154 154),(R (R Z2222 u105 105) u123 123),Z3752⟩,⟨Z758,Z1565,Z2428,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3972,(R u65 Z19 65),(R u65 Z19 65)⟩,Z786,Z1591,(R Z2484 u108 108)⟩,⟨⟨Z180,Z4050,Z180,Z180⟩,Z969,Z1845,(R u57 Z2924 57)⟩,⟨⟨Z476,(R Z4143 u114 114),Z476,Z476⟩,(R Z1154 u151 151),Z2009,Z3495⟩,⟨Z618,(R (R Z1444 u90 90) u124 124),(R Z2351 u42 42),Z3895⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3990,(R u1 Z45 1),(R u1 Z45 1)⟩,Z806,Z1642,Z2613⟩,⟨⟨Z287,Z4070,Z287,Z287⟩,Z1021,(R u37 Z1882 37),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z518,Z1196,(R u120 Z2049 120),Z3598⟩,⟨Z671,Z1507,Z2390,(R Z3916 u126 126)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4008,(R u1 Z104 1),(R u1 Z104 1)⟩,Z822,(R u101 (R u65 Z1692 65) 101),Z2700⟩,⟨⟨Z353,Z4090,Z353,Z353⟩,(R u85 Z1061 85),(R u37 Z1911 37),(R (R Z3313 u124 124) u126 126)⟩,⟨Z544,(R u120 Z1226 120),Z2170,Z3670⟩,⟨Z723,(R (R Z1551 u90 90) u126 126),Z2413,Z3933⟩⟩,⟨⟨⟨Z152,Z4029,Z152,Z152⟩,Z903,Z1797,(R Z2829 u56 56)⟩,⟨⟨Z404,Z4113,Z404,Z404⟩,(R u85 Z1107 85),(R u37 Z1969 37),Z3384⟩,⟨Z564,Z1358,(R u37 Z2284 37),Z3769⟩,⟨Z768,Z1571,Z2432,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3976,(R u65 Z25 65),(R u65 Z25 65)⟩,Z790,Z1597,(R u57 Z2490 57)⟩,⟨⟨Z184,Z4055,Z184,Z184⟩,Z979,(R Z1866 u108 108),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z486,Z4149,Z486,Z486⟩,(R u85 Z1159 85),Z2022,Z3503⟩,⟨Z645,(R u21 Z1455 21),(R u106 Z2366 106),Z3900⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3994,(R u65 Z66 65),(R u65 Z66 65)⟩,Z810,Z1649,(R (R (R Z2642 u113 113) u116 116) u123 123)⟩,⟨⟨Z293,Z4074,Z293,Z293⟩,Z1036,(R u101 Z1891 101),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z522,Z1213,(R u120 Z2053 120),Z3610⟩,⟨(R Z695 u142 142),Z1513,Z2395,Z3920⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4016,(R u65 Z118 65),(R u65 Z118 65)⟩,Z830,Z1751,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z365,Z4094,Z365,Z365⟩,(R u85 Z1068 85),(R u101 Z1934 101),Z3321⟩,⟨Z548,(R u57 Z1242 57),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3696⟩,⟨Z743,Z1556,Z2417,Z3939⟩⟩,⟨⟨⟨Z158,(R Z4035 u90 90),Z158,Z158⟩,(R (R Z931 u90 90) u114 114),Z1801,(R u120 Z2839 120)⟩,⟨⟨(R u1 Z415 1),Z4127,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u85 Z1111 85),(R u37 Z1974 37),Z3418⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u101 Z2304 101),Z3813⟩,⟨Z773,Z1575,Z2437,(R Z3959 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3964 u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,Z778,Z1583,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨Z173,(R Z4041 u90 90),Z173,Z173⟩,Z941,Z1814,Z2858⟩,⟨⟨Z459,Z4134,Z459,Z459⟩,(R u21 Z1132 21),(R u101 Z1988 101),Z3445⟩,⟨Z608,(R (R Z1393 u89 89) u123 123),Z2332,Z3823⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3983 u90 90),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z795,(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z189,Z4060,Z189,Z189⟩,Z988,(R u37 Z1873 37),(R u57 Z3118 57)⟩,⟨⟨(R u106 Z500 106),Z4160,(R u106 Z500 106),(R u106 Z500 106)⟩,(R u85 Z1170 85),Z2042,Z3522⟩,⟨Z654,(R u85 Z1487 85),Z2382,Z3905⟩⟩,⟨⟨⟨Z88,(R Z4001 u114 114),Z88,Z88⟩,Z815,Z1657,(R u52 Z2651 52)⟩,⟨⟨Z334,Z4083,Z334,Z334⟩,(R Z1041 u116 116),(R u101 Z1898 101),(R (R Z3260 u123 123) u125 125)⟩,⟨Z533,Z1219,(R u57 Z2076 57),Z3645⟩,⟨Z706,Z1518,Z2402,Z3925⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4021,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 (R u65 Z862 65) 85),Z1770,Z2771⟩,⟨⟨Z391,Z4104,Z391,Z391⟩,(R u21 Z1080 21),(R u101 Z1940 101),Z3328⟩,⟨Z556,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2219 u105 105) u108 108) u123 123),Z3746⟩,⟨Z753,Z1561,Z2425,(R Z3944 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3968,(R u1 Z15 1),(R u1 Z15 1)⟩,Z783,Z1587,Z2470⟩,⟨⟨Z177,(R Z4045 u90 90),Z177,Z177⟩,Z956,(R u52 Z1828 52),(R u120 Z2909 120)⟩,⟨⟨Z470,Z4140,Z470,Z470⟩,(R u21 Z1142 21),(R u101 Z1998 101),Z3488⟩,⟨(R Z615 u108 108),Z1437,Z2344,Z3866⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3987,(R u1 Z38 1),(R u1 Z38 1)⟩,Z801,Z1634,(R u52 Z2604 52)⟩,⟨⟨(R Z272 u5 5),Z4066,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u52 Z996 52),(R u37 Z1878 37),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z515,Z1187,Z2046,Z3546⟩,⟨(R Z668 u69 69),Z1503,Z2387,(R Z3910 u114 114)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4005,(R u1 Z92 1),(R u1 Z92 1)⟩,Z819,(R u37 (R u1 Z1672 1) 37),(R u60 (R u52 Z2662 52) 60)⟩,⟨⟨Z346,(R Z4087 u114 114),Z346,Z346⟩,(R u21 Z1057 21),(R u37 Z1907 37),(R u120 Z3299 120)⟩,⟨Z541,(R u120 Z1223 120),(R u106 Z2161 106),Z3663⟩,⟨Z720,Z1540,Z2409,Z3930⟩⟩,⟨⟨⟨Z146,(R Z4026 u114 114),Z146,Z146⟩,Z897,Z1785,Z2806⟩,⟨⟨Z401,Z4108,Z401,Z401⟩,(R u85 Z1103 85),(R u37 Z1959 37),Z3359⟩,⟨Z560,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2276,Z3755⟩,⟨Z762,Z1566,Z2429,Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3973 u114 114),(R u65 Z21 65),(R u65 Z21 65)⟩,Z787,Z1592,Z2485⟩,⟨⟨Z181,Z4051,Z181,Z181⟩,Z970,Z1848,(R u57 Z2925 57)⟩,⟨⟨(R Z481 u42 42),(R (R Z4146 u114 114) u126 126),(R Z481 u42 42),(R Z481 u42 42)⟩,(R u85 Z1156 85),Z2011,Z3496⟩,⟨(R Z639 u5 5),(R (R Z1446 u90 90) u124 124),(R u106 Z2356 106),Z3896⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3991,(R u65 Z63 65),(R u65 Z63 65)⟩,Z807,Z1643,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨Z288,(R Z4071 u114 114),Z288,Z288⟩,Z1023,(R u37 (R Z1888 u5 5) 37),Z3211⟩,⟨Z519,Z1199,Z2050,Z3601⟩,⟨Z684,Z1510,Z2391,Z3917⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4013 u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,Z823,(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z359,Z4091,Z359,Z359⟩,(R u85 Z1062 85),(R u37 Z1913 37),Z3317⟩,⟨Z545,(R u120 Z1227 120),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3689⟩,⟨Z724,(R (R Z1552 u90 90) u126 126),Z2414,Z3934⟩⟩,⟨⟨⟨Z154,(R Z4032 u126 126),Z154,Z154⟩,Z904,Z1798,(R Z2830 u56 56)⟩,⟨⟨Z405,Z4124,Z405,Z405⟩,(R u85 Z1108 85),(R u37 Z1970 37),Z3412⟩,⟨Z565,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u37 Z2285 37),Z3774⟩,⟨Z769,Z1572,Z2433,(R Z3953 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3979 u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,Z791,Z1598,Z2511⟩,⟨⟨Z185,Z4056,Z185,Z185⟩,Z980,(R Z1867 u116 116),(R u57 Z3106 57)⟩,⟨⟨(R u106 Z489 106),(R Z4152 u126 126),(R u106 Z489 106),(R u106 Z489 106)⟩,(R u85 Z1166 85),Z2024,Z3505⟩,⟨Z647,(R u21 Z1456 21),(R u106 Z2368 106),(R Z3901 u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3997,(R u65 Z67 65),(R u65 Z67 65)⟩,Z811,Z1653,(R (R Z2643 u113 113) u116 116)⟩,⟨⟨(R Z296 u69 69),(R Z4077 u126 126),(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1037 u116 116),(R u101 Z1892 101),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z528,(R u120 Z1215 120),(R u120 Z2054 120),Z3611⟩,⟨(R Z697 u142 142),Z1514,Z2398,Z3921⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4017 u90 90),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 (R u1 Z836 1) 21),(R u106 Z1753 106),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z369,(R Z4099 u126 126),Z369,Z369⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1936 101),Z3322⟩,⟨Z550,(R u57 Z1245 57),(R (R Z2196 u59 59) u171 171),Z3697⟩,⟨(R Z745 u143 143),Z1557,Z2418,Z3940⟩⟩,⟨⟨⟨Z159,(R Z4036 u90 90),Z159,Z159⟩,(R Z932 u114 114),Z1808,(R u120 Z2840 120)⟩,⟨⟨(R u65 Z434 65),Z4128,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1128,(R Z1983 u167 167),Z3422⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R Z1388 u89 89),(R u101 Z2311 101),Z3816⟩,⟨Z774,Z1577,Z2439,Z3960⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3965,(R u1 Z7 1),(R u1 Z7 1)⟩,Z780,Z1584,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z174,(R (R Z4042 u90 90) u114 114),Z174,Z174⟩,Z944,Z1817,(R u120 (R Z2906 u116 116) 120)⟩,⟨⟨Z460,Z4135,Z460,Z460⟩,(R u21 Z1133 21),(R u101 Z1995 101),Z3447⟩,⟨Z612,Z1425,Z2333,Z3825⟩⟩,⟨⟨⟨Z35,(R Z3984 u90 90),Z35,Z35⟩,Z796,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2594⟩,⟨⟨Z258,(R Z4063 u126 126),Z258,Z258⟩,Z989,(R u37 Z1874 37),Z3129⟩,⟨⟨(R u106 Z503 106),Z4161,(R u106 Z503 106),(R u106 Z503 106)⟩,(R u85 Z1171 85),(R u120 Z2043 120),Z3524⟩,⟨Z656,(R (R Z1496 u89 89) u125 125),Z2383,Z3906⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4002 u114 114),(R u1 Z89 1),(R u1 Z89 1)⟩,Z816,Z1658,(R u60 (R u52 Z2655 52) 60)⟩,⟨⟨Z335,Z4084,Z335,Z335⟩,(R u21 Z1044 21),(R u101 Z1901 101),(R Z3261 u125 125)⟩,⟨Z534,Z1220,(R u57 Z2080 57),Z3649⟩,⟨Z714,Z1519,Z2404,Z3926⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4022,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 (R u65 Z868 65) 85),Z1773,(R Z2776 u56 56)⟩,⟨⟨Z392,Z4105,Z392,Z392⟩,(R u21 Z1081 21),(R u101 Z1941 101),Z3351⟩,⟨Z557,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z2220 u105 105) u108 108) u123 123),Z3747⟩,⟨Z754,Z1562,Z2426,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3969,(R u1 Z16 1),(R u1 Z16 1)⟩,Z784,Z1588,(R Z2482 u108 108)⟩,⟨⟨Z178,(R (R Z4048 u90 90) u126 126),Z178,Z178⟩,Z959,(R u52 Z1837 52),(R u120 (R Z2910 u116 116) 120)⟩,⟨⟨Z471,(R Z4141 u114 114),Z471,Z471⟩,(R u21 Z1143 21),(R u101 Z1999 101),Z3489⟩,⟨(R Z616 u108 108),(R (R Z1442 u90 90) u124 124),Z2345,Z3868⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3988,(R u1 Z43 1),(R u1 Z43 1)⟩,Z804,Z1636,Z2607⟩,⟨⟨Z284,Z4067,Z284,Z284⟩,Z1018,(R u37 Z1879 37),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z516,Z1190,(R u120 Z2047 120),Z3547⟩,⟨(R Z669 u69 69),Z1504,Z2388,Z3911⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4006,(R u1 Z100 1),(R u1 Z100 1)⟩,Z820,(R u37 (R u1 Z1677 1) 37),(R u60 (R u52 Z2667 52) 60)⟩,⟨⟨(R Z349 u69 69),(R Z4088 u114 114),(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1908 37),Z3300⟩,⟨Z542,(R u120 Z1224 120),(R u122 (R u106 Z2163 106) 122),Z3665⟩,⟨Z721,(R (R Z1548 u90 90) u126 126),Z2411,Z3931⟩⟩,⟨⟨⟨Z149,Z4027,Z149,Z149⟩,Z898,Z1788,Z2823⟩,⟨⟨Z402,Z4109,Z402,Z402⟩,(R u85 Z1104 85),(R u37 Z1960 37),Z3372⟩,⟨Z561,Z1341,(R u37 Z2278 37),Z3756⟩,⟨Z763,Z1569,Z2430,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3974,(R u65 Z22 65),(R u65 Z22 65)⟩,Z788,Z1595,(R Z2486 u108 108)⟩,⟨⟨Z182,Z4052,Z182,Z182⟩,Z971,Z1857,(R u57 Z2926 57)⟩,⟨⟨(R Z483 u42 42),(R Z4147 u114 114),(R Z483 u42 42),(R Z483 u42 42)⟩,(R u85 Z1157 85),Z2016,Z3500⟩,⟨(R Z640 u5 5),(R u21 Z1449 21),Z2359,Z3897⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3992,(R u65 Z64 65),(R u65 Z64 65)⟩,Z808,Z1645,Z2639⟩,⟨⟨Z290,Z4072,Z290,Z290⟩,Z1027,(R u101 Z1889 101),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z520,(R Z1204 u56 56),(R u120 Z2051 120),Z3608⟩,⟨(R Z692 u142 142),Z1511,Z2392,Z3918⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4014 u126 126),(R u65 Z116 65),(R u65 Z116 65)⟩,Z824,(R Z1737 u42 42),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z360,Z4092,Z360,Z360⟩,(R u85 Z1064 85),(R u101 Z1932 101),Z3318⟩,⟨Z546,(R u120 Z1228 120),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3690⟩,⟨Z730,Z1553,Z2415,Z3935⟩⟩,⟨⟨⟨Z155,Z4033,Z155,Z155⟩,Z906,Z1799,(R u120 Z2837 120)⟩,⟨⟨Z406,(R Z4125 u114 114),Z406,Z406⟩,(R u85 Z1109 85),(R u37 Z1971 37),Z3415⟩,⟨Z566,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u37 Z2287 37),Z3795⟩,⟨Z771,Z1573,Z2434,Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3980,(R u65 Z27 65),(R u65 Z27 65)⟩,Z792,Z1599,(R u52 Z2545 52)⟩,⟨⟨Z186,(R Z4057 u114 114),Z186,Z186⟩,Z982,(R (R Z1868 u108 108) u116 116),(R u57 Z3111 57)⟩,⟨⟨(R u106 Z492 106),Z4153,(R u106 Z492 106),(R u106 Z492 106)⟩,(R u85 Z1167 85),Z2026,Z3517⟩,⟨Z648,(R Z1470 u157 157),Z2370,Z3902⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3998,(R u65 Z68 65),(R u65 Z68 65)⟩,Z812,Z1654,(R (R (R Z2644 u113 113) u116 116) u123 123)⟩,⟨⟨Z300,Z4078,Z300,Z300⟩,(R Z1038 u116 116),(R u101 Z1894 101),Z3257⟩,⟨Z529,Z1216,Z2055,Z3612⟩,⟨Z699,Z1515,Z2399,Z3922⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4018,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 (R u1 Z842 1) 21),(R u106 Z1756 106),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z372,(R Z4100 u126 126),Z372,Z372⟩,Z1076,(R u101 Z1937 101),Z3323⟩,⟨Z551,(R u57 Z1248 57),Z2214,Z3701⟩,⟨(R Z746 u143 143),Z1558,Z2420,Z3941⟩⟩,⟨⟨⟨Z160,(R Z4037 u90 90),Z160,Z160⟩,(R (R Z933 u90 90) u114 114),Z1809,(R u120 Z2841 120)⟩,⟨⟨(R u65 Z437 65),(R Z4131 u126 126),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1129,(R u101 Z1985 101),Z3424⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R (R Z1389 u89 89) u123 123),(R u101 Z2317 101),Z3817⟩,⟨Z775,Z1579,Z2444,Z3961⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3966,(R u1 Z9 1),(R u1 Z9 1)⟩,Z781,Z1585,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z175,(R Z4043 u90 90),Z175,Z175⟩,Z945,Z1818,(R u120 (R Z2907 u116 116) 120)⟩,⟨⟨Z462,Z4136,Z462,Z462⟩,(R u21 Z1140 21),(R u101 Z1996 101),Z3473⟩,⟨(R Z613 u108 108),Z1426,Z2339,Z3854⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3985,(R u1 Z36 1),(R u1 Z36 1)⟩,Z797,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u52 Z2600 52)⟩,⟨⟨Z261,Z4064,Z261,Z261⟩,Z990,(R u37 Z1875 37),Z3166⟩,⟨⟨(R Z506 u90 90),(R Z4167 u126 126),(R Z506 u90 90),(R Z506 u90 90)⟩,Z1180,Z2044,Z3525⟩,⟨Z657,Z1500,Z2385,Z3908⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4003,(R u1 Z90 1),(R u1 Z90 1)⟩,Z817,Z1659,(R u60 (R u52 Z2656 52) 60)⟩,⟨⟨Z343,Z4085,Z343,Z343⟩,(R u21 Z1046 21),(R u101 (R Z1904 u69 69) 101),(R (R Z3263 u123 123) u125 125)⟩,⟨Z538,(R u120 Z1221 120),(R Z2086 u42 42),Z3651⟩,⟨Z718,Z1521,Z2406,Z3927⟩⟩,⟨⟨⟨Z139,Z4024,Z139,Z139⟩,Z883,Z1774,(R u120 Z2795 120)⟩,⟨⟨Z395,(R Z4106 u114 114),Z395,Z395⟩,(R u21 Z1083 21),Z1957,Z3353⟩,⟨Z558,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z2221 u108 108) u123 123),Z3749⟩,⟨Z757,Z1563,Z2427,Z3946⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3971,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z785,Z1589,(R Z2483 u108 108)⟩,⟨⟨Z179,(R Z4049 u90 90),Z179,Z179⟩,Z967,(R (R Z1840 u44 44) u164 164),(R u120 (R Z2911 u116 116) 120)⟩,⟨⟨Z473,(R Z4142 u114 114),Z473,Z473⟩,(R u21 Z1144 21),(R u101 Z2000 101),Z3491⟩,⟨(R Z617 u108 108),(R (R Z1443 u90 90) u124 124),Z2349,Z3870⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3989,(R u1 Z44 1),(R u1 Z44 1)⟩,Z805,Z1640,Z2610⟩,⟨⟨Z286,Z4069,Z286,Z286⟩,Z1020,(R u37 Z1880 37),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z517,Z1193,Z2048,Z3548⟩,⟨(R Z670 u69 69),Z1506,Z2389,Z3913⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4007,(R u1 Z102 1),(R u1 Z102 1)⟩,Z821,(R u37 (R u1 Z1678 1) 37),(R (R u52 Z2670 52) u56 56)⟩,⟨⟨(R Z352 u69 69),Z4089,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1060 85),(R u37 Z1910 37),(R u120 Z3310 120)⟩,⟨Z543,Z1225,(R (R u106 (R Z2165 u105 105) 106) u108 108),Z3668⟩,⟨Z722,(R (R Z1549 u90 90) u126 126),Z2412,(R Z3932 u114 114)⟩⟩,⟨⟨⟨Z150,Z4028,Z150,Z150⟩,Z901,Z1796,Z2824⟩,⟨⟨Z403,(R Z4112 u126 126),Z403,Z403⟩,(R u85 Z1106 85),(R u37 Z1961 37),Z3376⟩,⟨Z563,Z1353,(R u37 Z2281 37),Z3765⟩,⟨Z767,Z1570,Z2431,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3975,(R u65 Z23 65),(R u65 Z23 65)⟩,Z789,Z1596,(R Z2487 u108 108)⟩,⟨⟨Z183,Z4053,Z183,Z183⟩,Z972,(R (R Z1865 u108 108) u116 116),(R u57 Z2928 57)⟩,⟨⟨(R Z484 u42 42),Z4148,(R Z484 u42 42),(R Z484 u42 42)⟩,(R u85 Z1158 85),Z2020,Z3501⟩,⟨(R Z644 u5 5),(R u21 Z1452 21),(R u106 Z2362 106),Z3899⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3993,(R u65 Z65 65),(R u65 Z65 65)⟩,Z809,Z1646,(R (R (R Z2641 u113 113) u116 116) u123 123)⟩,⟨⟨Z291,Z4073,Z291,Z291⟩,Z1029,(R u101 Z1890 101),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z521,(R Z1205 u56 56),Z2052,Z3609⟩,⟨(R Z694 u142 142),Z1512,Z2394,Z3919⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4015,(R u65 Z117 65),(R u65 Z117 65)⟩,Z827,(R u106 Z1749 106),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z363,Z4093,Z363,Z363⟩,(R u85 Z1066 85),(R u101 Z1933 101),Z3319⟩,⟨Z547,(R u57 Z1239 57),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3694⟩,⟨Z734,Z1554,Z2416,(R Z3938 u126 126)⟩⟩,⟨⟨⟨Z156,(R Z4034 u90 90),Z156,Z156⟩,Z921,Z1800,(R u120 Z2838 120)⟩,⟨⟨(R u1 Z408 1),Z4126,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1110 85),(R u37 Z1972 37),Z3417⟩,⟨(R (R Z586 u28 28) u140 140),(R (R (R Z1365 u28 28) u59 59) u155 155),(R Z2299 u173 173),Z3810⟩,⟨Z772,Z1574,Z2435,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3981,(R u65 Z31 65),(R u65 Z31 65)⟩,Z793,Z1605,Z2548⟩,⟨⟨Z187,Z4058,Z187,Z187⟩,Z983,(R (R Z1869 u108 108) u116 116),(R u57 Z3112 57)⟩,⟨⟨Z496,(R Z4158 u126 126),Z496,Z496⟩,(R u85 Z1168 85),Z2029,Z3519⟩,⟨Z650,(R u85 Z1475 85),(R u106 Z2373 106),Z3903⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3999,(R u65 Z69 65),(R u65 Z69 65)⟩,Z813,Z1655,(R (R Z2645 u116 116) u123 123)⟩,⟨⟨(R Z323 u5 5),Z4079,(R Z323 u5 5),(R Z323 u5 5)⟩,(R Z1039 u116 116),(R u101 Z1895 101),(R (R Z3258 u123 123) u125 125)⟩,⟨Z531,(R u120 Z1217 120),(R u120 Z2056 120),Z3613⟩,⟨Z702,Z1516,Z2400,(R Z3923 u90 90)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4019,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 (R u1 Z847 1) 21),(R Z1761 u114 114),Z2753⟩,⟨⟨(R Z376 u136 136),Z4101,(R Z376 u136 136),(R Z376 u136 136)⟩,(R u21 Z1077 21),(R u101 Z1938 101),Z3325⟩,⟨Z554,(R u57 Z1251 57),(R (R (R Z2217 u105 105) u108 108) u123 123),Z3703⟩,⟨(R Z748 u143 143),Z1559,Z2421,Z3942⟩⟩,⟨⟨⟨Z161,(R Z4038 u90 90),Z161,Z161⟩,(R (R Z934 u90 90) u114 114),Z1811,Z2849⟩,⟨⟨(R u65 Z443 65),Z4132,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u21 Z1130 21),(R u101 Z1986 101),Z3425⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R (R Z1390 u89 89) u123 123),(R (R Z2325 u105 105) u125 125),Z3820⟩,⟨Z776,Z1580,Z2450,Z3962⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

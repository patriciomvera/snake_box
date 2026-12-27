import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2730340 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 123155772080156) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1384489) (lf 47834058006599) (lf 679987)) (node (node (lf 112711552966797) (lf 105565330604086) (lf 112711552966797) (lf 112711552966797)) (lf 12953460911) (lf 53331750363153) (lf 1720444884832075870)) (node (node (lf 47832447049751) (lf 16644866148) (lf 47832447049751) (lf 47832447049751)) (lf 101717107974297) (lf 68725987057741) (lf 3326247)) (node (lf 2080612369) (lf 9298023808194401632412) (lf 61029808365607) (lf 3391859))) (node (node (node (lf 13221568645) (lf 126454441230366) (lf 13221568645) (lf 13221568645)) (lf 368675) (lf 14027399367) (lf 1728691)) (node (node (lf 936845489248256140) (lf 125357211287616) (lf 936845489248256140) (lf 936845489248256140)) (lf 3959873587) (lf 1761491) (lf 17249067257)) (node (lf 7895918115861830975622) (lf 136901614182553) (lf 16980353181) (lf 3424567)) (node (lf 6510092313) (lf 106115691372719) (lf 909419) (lf 3506559))) (node (node (node (lf 11208417415) (lf 876579) (lf 11208417415) (lf 11208417415)) (lf 15906250925) (lf 7315529805) (lf 17114783975)) (node (node (lf 29139004497941) (lf 15436636262) (lf 29139004497941) (lf 29139004497941)) (lf 103916265447603) (lf 14967038151) (lf 3162371)) (node (lf 120409073885339) (lf 16845889723) (lf 140202833862863) (lf 3424585)) (node (lf 125905692598437) (lf 9371806279240076607646) (lf 139104127590573) (lf 16644177936))) (node (node (node (lf 84122371432581) (lf 15771959336) (lf 84122371432581) (lf 84122371432581)) (lf 12819243183) (lf 7449731143) (lf 17114816699)) (node (node (lf 99516339626117) (lf 125358687682646) (lf 99516339626117) (lf 99516339626117)) (lf 1396149973036613654) (lf 16711950537) (lf 3326229)) (node (lf 990895282651873420) (lf 139101174472891) (lf 1153045214564942032) (lf 3375457)) (node (lf 56628540203047) (lf 581699) (lf 140203773255855) (lf 126454038577176)))) (node (node (node (node (lf 1204359) (lf 16644276252) (lf 1204359) (lf 1204359)) (lf 97318121824421) (lf 56630687883271) (lf 2007267)) (node (node (lf 96216999387271) (lf 117659958689846) (lf 96216999387271) (lf 96216999387271)) (lf 11879686313) (lf 123709085573265) (lf 14093884496544365527102)) (node (node (lf 100615582834835) (lf 138553901154406) (lf 100615582834835) (lf 100615582834835)) (lf 136902151184567) (lf 139103322218715) (lf 3244331)) (node (lf 4362330137) (lf 35738356211743) (lf 1108016365720846534) (lf 3187075))) (node (node (node (lf 13221798021) (lf 139648580960286) (lf 13221798021) (lf 13221798021)) (lf 1433773) (lf 936859236700815496) (lf 2040053)) (node (node (lf 1812127763) (lf 16644571200) (lf 1812127763) (lf 1812127763)) (lf 12148170899) (lf 14430134419) (lf 141304358772929)) (node (lf 1261021641035644936) (lf 9150418326558640242840) (lf 53332690034775) (lf 3391803)) (node (lf 319523) (lf 140200686117039) (lf 1958123) (lf 86871082516496))) (node (node (node (lf 1122313) (lf 17046683683) (lf 1122313) (lf 1122313)) (lf 12684992653) (lf 14027432133) (lf 17249018041)) (node (node (lf 86321931657363) (lf 16913031292) (lf 86321931657363) (lf 86321931657363)) (lf 101716973625493) (lf 1843415) (lf 3227907)) (node (lf 981886983818403986) (lf 1548349) (lf 140202699612319) (lf 3260747)) (node (lf 99517413499013) (lf 106115691421873) (lf 69826438291535) (lf 86871619387416))) (node (node (node (lf 92919001391241) (lf 100067638165556) (lf 92919001391241) (lf 92919001391241)) (lf 16040452263) (lf 16040730831) (lf 1711436586065690716)) (node (node (lf 6641530511650192507012) (lf 138552827412566) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 101717107859607) (lf 6376104027) (lf 3490073)) (node (lf 86441664369572064459407374) (lf 106115557138605) (lf 130307497681061) (lf 3514795)) (node (lf 96218610196615) (lf 1630403) (lf 16040960177) (lf 138548666662936)))) (node (node (node (node (lf 1089541) (lf 92369580261406) (lf 1089541) (lf 1089541)) (lf 101716168319113) (lf 127008023109831) (lf 2023651)) (node (node (lf 96217938911367) (lf 16644489270) (lf 96217938911367) (lf 96217938911367)) (lf 106114751733905) (lf 123709085556881) (lf 9445881521099733975230)) (node (node (lf 118209782161559) (lf 16912449643) (lf 118209782161559) (lf 118209782161559)) (lf 106115288703129) (lf 15101305037) (lf 3211569)) (node (lf 6510092319) (lf 69823216705591) (lf 1108016365720617126) (lf 3416479))) (node (node (node (lf 4765048839) (lf 12885426211) (lf 4765048839) (lf 4765048839)) (lf 1925295) (lf 1794253) (lf 16980549813)) (node (node (lf 10403094675) (lf 13423370312) (lf 10403094675) (lf 10403094675)) (lf 1482805) (lf 1613973) (lf 17249050849)) (node (lf 828746454143238280) (lf 4228341787) (lf 69825498701855) (lf 3350935)) (node (lf 29140078370853) (lf 140200551866527) (lf 13429720636300764741676) (lf 100065222246416))) (node (node (node (lf 40134925950981) (lf 11274838056) (lf 40134925950981) (lf 40134925950981)) (lf 3288719399) (lf 14832738501) (lf 8389615707)) (node (node (lf 10537312403) (lf 123158724870216) (lf 10537312403) (lf 10537312403)) (lf 9002857885867424759956) (lf 16711950551) (lf 3416479)) (node (lf 4093878293) (lf 35738221977629) (lf 8265145767599913156766) (lf 3408215)) (node (lf 1026919682631073957) (lf 141300197728441) (lf 16040911055) (lf 100065759117336))) (node (node (node (lf 7379454317793297612932) (lf 109963242962996) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 8781505959783715618958) (lf 13893165199) (lf 139105067180221)) (node (node (lf 30238650343447) (lf 15033262176) (lf 30238650343447) (lf 30238650343447)) (lf 7010591510958326464662) (lf 16846135515) (lf 3326235)) (node (lf 122608365592731) (lf 139101174472877) (lf 1099008066820260004) (lf 3309933)) (node (lf 127004935774343) (lf 125907840344261) (lf 140753462198480) (lf 92369446043676)))) (node (node (node (node (lf 4630683653) (lf 13087522846) (lf 4630683653) (lf 4630683653)) (lf 828755251310133384) (lf 8486466154191170060422) (lf 2056403)) (node (node (lf 1187857) (lf 13087801408) (lf 1187857) (lf 1187857)) (lf 1466419) (lf 8265082710607389065360) (lf 141304359002361)) (node (node (lf 100615985488007) (lf 139654889193596) (lf 100615985488007) (lf 100615985488007)) (lf 136901614280857) (lf 123709890863261) (lf 3506485)) (node (lf 6509797393) (lf 96114251527134608856825886) (lf 6912811049) (lf 3359103))) (node (node (node (lf 13355786375) (lf 14362001443) (lf 13355786375) (lf 13355786375)) (lf 4094009381) (lf 1925327) (lf 17114800375)) (node (node (lf 7748434236364146507923) (lf 15033983072) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1387141674136125460) (lf 1540282755446358086) (lf 17249018049)) (node (lf 87421711769747) (lf 12685107355) (lf 69825364418591) (lf 3522881)) (node (lf 55528894275589) (lf 140200551768223) (lf 16980484301) (lf 117657408552976))) (node (node (node (lf 84122371432583) (lf 123156577386536) (lf 84122371432583) (lf 84122371432583)) (lf 7449468967) (lf 15906480269) (lf 17114833147)) (node (node (lf 10537345173) (lf 16644636744) (lf 10537345173) (lf 10537345173)) (lf 1499191) (lf 1843353) (lf 3383707)) (node (lf 121508719730829) (lf 68723570810909) (lf 141302345490653) (lf 3440987)) (node (lf 1368103) (lf 1153027620231151800) (lf 16040714415) (lf 109961363914776))) (node (node (node (lf 95118293082253) (lf 126455917625396) (lf 95118293082253) (lf 95118293082253)) (lf 106114751783081) (lf 8781650092566125265038) (lf 9445872513899808129212)) (node (node (lf 47832447000599) (lf 139653010145376) (lf 47832447000599) (lf 47832447000599)) (lf 9076653869361651826838) (lf 16846119067) (lf 3227941)) (node (lf 999903581552459918) (lf 139100905971869) (lf 1099008066820014244) (lf 3309935)) (node (lf 127005875298439) (lf 13758931077) (lf 140753461969072) (lf 10469531676))))) (node (node (node (node (node (lf 1106053) (lf 125354795368476) (lf 1106053) (lf 1106053)) (lf 26940786663461) (lf 56630687899719) (lf 1666398938913718322)) (node (node (lf 918828891648401540) (lf 12214362166) (lf 918828891648401540) (lf 918828891648401540)) (lf 11879702673) (lf 14027448521) (lf 1720444884832075838)) (node (node (lf 47832446984199) (lf 139653278580836) (lf 47832446984199) (lf 47832446984199)) (lf 136901614297269) (lf 68725987057693) (lf 3457321)) (node (lf 4362330141) (lf 9298010295745849426076) (lf 61029808136231) (lf 3506547))) (node (node (node (lf 11074117765) (lf 10604077086) (lf 11074117765) (lf 11074117765)) (lf 483373) (lf 13490512009) (lf 9224480056518695862450)) (node (node (lf 936845489248256136) (lf 126456722931776) (lf 936845489248256136) (lf 936845489248256136)) (lf 3691405331) (lf 1794259) (lf 141304358969537)) (node (lf 7896026202252887867526) (lf 7084382990303170461848) (lf 139103053652125) (lf 3473719)) (node (lf 6510092305) (lf 106115691372703) (lf 876643) (lf 3539327))) (node (node (node (lf 13355901063) (lf 1925155) (lf 13355901063) (lf 13355901063)) (lf 12684992677) (lf 6241755205) (lf 17114783927)) (node (node (lf 29138736029701) (lf 2031683) (lf 29138736029701) (lf 29138736029701)) (lf 103915996995749) (lf 16577650887) (lf 3187075)) (node (lf 120407194820755) (lf 12550824091) (lf 123710025097375) (lf 3162443)) (node (lf 99517145063557) (lf 1581121) (lf 139104127393965) (lf 138548129792016))) (node (node (node (lf 92918464454789) (lf 16644374568) (lf 92918464454789) (lf 92918464454789)) (lf 16040468655) (lf 7449862223) (lf 16846119099)) (node (node (lf 10537312389) (lf 126458199326806) (lf 10537312389) (lf 10537312389)) (lf 11437260579116744491030) (lf 16711753881) (lf 3211543)) (node (lf 8117414155484147122316) (lf 103916399665309) (lf 106993846205060452603936802) (lf 3408225)) (node (lf 56628540137479) (lf 680003) (lf 9372022478413690945710) (lf 10201423896)))) (node (node (node (node (lf 1597575) (lf 138548935098396) (lf 1597575) (lf 1597575)) (lf 101716168335525) (lf 127007486189767) (lf 2007251)) (node (node (lf 96217938927759) (lf 123157516910646) (lf 96217938927759) (lf 96217938927759)) (lf 106114751766673) (lf 14027448465) (lf 141304358985919)) (node (node (lf 87421443301511) (lf 139653412798566) (lf 87421443301511) (lf 87421443301511)) (lf 136901614297257) (lf 123709890977949) (lf 3260715)) (node (lf 6509813785) (lf 69823350956087) (lf 1108016365720846502) (lf 3219847))) (node (node (node (lf 7231862348606289805445) (lf 11274616867) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1532077) (lf 12175328519692063703106) (lf 16712114357)) (node (node (lf 5570224147) (lf 138551351017536) (lf 5570224147) (lf 5570224147)) (lf 12550856883) (lf 1728709) (lf 17249050873)) (node (lf 10268893321) (lf 9150449853405433495704) (lf 69825498701911) (lf 3277117)) (node (lf 417827) (lf 140200686117023) (lf 1925347) (lf 9663963152))) (node (node (node (lf 40133852209159) (lf 98967321215016) (lf 40133852209159) (lf 40133852209159)) (lf 15906349229) (lf 14832771277) (lf 1153058410315284664)) (node (node (lf 99516071190675) (lf 17046683715) (lf 99516071190675) (lf 99516071190675)) (lf 103915996881045) (lf 1761481) (lf 3252619)) (node (lf 981886983952621714) (lf 35738222026805) (lf 122609976598687) (lf 3293515)) (node (lf 125906229502117) (lf 106115691389105) (lf 69826438291503) (lf 10200834072))) (node (node (node (lf 110511187435657) (lf 105565196386356) (lf 110511187435657) (lf 110511187435657)) (lf 12819226767) (lf 14027448463) (lf 1711436586065690684)) (node (node (lf 1237015) (lf 139652339056726) (lf 1237015) (lf 1237015)) (lf 105015642841255) (lf 6241869907) (lf 3522841)) (node (lf 105014032031895) (lf 106115557138589) (lf 125909316706469) (lf 3309923)) (node (lf 127005338443943) (lf 1728707) (lf 17248936113) (lf 139648178307096)))) (node (node (node (node (lf 1409359877) (lf 98966650126366) (lf 1409359877) (lf 1409359877)) (lf 6789194545579406164104) (lf 127007486173319) (lf 2023635)) (node (node (lf 113811198828687) (lf 138550679928886) (lf 113811198828687) (lf 113811198828687)) (lf 12953460905) (lf 14027432081) (lf 9445881521099197104318)) (node (node (lf 100615985488019) (lf 17047576702) (lf 100615985488019) (lf 100615985488019)) (lf 136902151184565) (lf 16980386013) (lf 3375413)) (node (lf 1946361873) (lf 69823216672815) (lf 9076870067985174806694) (lf 3441021))) (node (node (node (lf 9597689991) (lf 548899) (lf 9597689991) (lf 9597689991)) (lf 128655344124076) (lf 1925325) (lf 2007269)) (node (node (lf 10403111059) (lf 14362001475) (lf 10403111059) (lf 10403111059)) (lf 33538661720085) (lf 1098999269451923604) (lf 17249050817)) (node (lf 1269787) (lf 94905178124558541550665754) (lf 69825364451415) (lf 3375425)) (node (lf 29139809902597) (lf 105015642808479) (lf 16980484325) (lf 105562780467216))) (node (node (node (lf 22541666230281) (lf 13087604776) (lf 22541666230281) (lf 22541666230281)) (lf 4228259887) (lf 15906480325) (lf 8389615675)) (node (node (lf 12147925139) (lf 125357748158536) (lf 12147925139) (lf 12147925139)) (lf 9002839869819446395028) (lf 16711868569) (lf 3449251)) (node (lf 6241361941) (lf 68723839311925) (lf 1843297) (lf 3424599)) (node (lf 1026915284316102788) (lf 141300197728433) (lf 16040911023) (lf 105563317338136))) (node (node (node (lf 86321394720901) (lf 117659824472116) (lf 86321394720901) (lf 86321394720901)) (lf 1450033) (lf 16040845519) (lf 9445872513900345131228)) (node (node (lf 47830836387863) (lf 15772418144) (lf 47830836387863) (lf 47830836387863)) (lf 9076653869361651925158) (lf 14832853147) (lf 3490079)) (node (lf 855771350710796430) (lf 139101174472861) (lf 1062975421309026468) (lf 3211631)) (node (lf 100617059360903) (lf 15369576645) (lf 140753462198448) (lf 98966515908636)))) (node (node (node (node (lf 9463472261) (lf 109961766567966) (lf 9463472261) (lf 9463472261)) (lf 828759099802173576) (lf 1646665) (lf 2056371)) (node (node (lf 114910844559501) (lf 109964048269376) (lf 114910844559501) (lf 114910844559501)) (lf 3691421747) (lf 1728595) (lf 17249067261)) (node (lf 118208171532423) (lf 106115288604825) (lf 139103322218653) (lf 3522869)) (node (lf 6510092317) (lf 106115691405495) (lf 6778593321) (lf 3383707))) (node (node (node (lf 10134610055) (lf 15033172003) (lf 10134610055) (lf 10134610055)) (lf 7315234853) (lf 1794243) (lf 16712130791)) (node (node (lf 1220629) (lf 15301640259) (lf 1220629) (lf 1220629)) (lf 1387137825643986964) (lf 1540282755446358038) (lf 141303956119745)) (node (lf 102815008792731) (lf 16845873339) (lf 140202833862875) (lf 3547567)) (node (lf 88255274378863047984037892) (lf 7084410014100092207262) (lf 16980484269) (lf 123154966773776))) (node (node (node (lf 92918464454791) (lf 125355600674856) (lf 92918464454791) (lf 92918464454791)) (lf 7449600047) (lf 8707854109071898083468) (lf 16980599003)) (node (node (lf 99516071190661) (lf 138551887888456) (lf 99516071190661) (lf 99516071190661)) (lf 1396149973036711974) (lf 2040009) (lf 3490067)) (node (lf 846763051944411276) (lf 95509714830349899919622172) (lf 15101321425) (lf 3490139)) (node (lf 30239724216359) (lf 1153027620231151792) (lf 140203773452495) (lf 117657945423896))) (node (node (node (lf 112710479126669) (lf 16644472884) (lf 112710479126669) (lf 112710479126669)) (lf 97318524493969) (lf 1712209) (lf 9335178535360133824700)) (node (node (lf 47830836371475) (lf 126459138850916) (lf 47830836371475) (lf 47830836371475)) (lf 9076653868811560468630) (lf 9224371956933029675162) (lf 3309861)) (node (lf 999903581552427150) (lf 139100905906333) (lf 1892455) (lf 3342703)) (node (lf 819750800968704134) (lf 15369543813) (lf 140753327751344) (lf 13087506460))))) (node (node (node (node (node (lf 1204357) (lf 126454307012636) (lf 1204357) (lf 1204357)) (lf 3288670217) (lf 47833655336967) (lf 2023669)) (node (node (lf 918828892453707908) (lf 13087719478) (lf 918828892453707908) (lf 918828892453707908)) (lf 106114751766697) (lf 114912858284177) (lf 1720444884831944766)) (node (node (lf 84022336846697872777953286) (lf 15772467302) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 106115288719529) (lf 12839366271999406604316) (lf 3162411)) (node (lf 6509813789) (lf 1564735) (lf 127008828350631) (lf 3252619))) (node (node (node (lf 13221601413) (lf 16644292638) (lf 13221601413) (lf 13221601413)) (lf 483375) (lf 14027399365) (lf 16980582645)) (node (node (lf 936845489248239752) (lf 12885778496) (lf 936845489248239752) (lf 936845489248239752)) (lf 12282405043) (lf 1728659) (lf 17249067233)) (node (lf 7896026205551422750854) (lf 9150449853405433594024) (lf 9298167940976811278492) (lf 3506487)) (node (lf 10625612833327407104016) (lf 140200686117047) (lf 1007723) (lf 83572547584016))) (node (node (node (lf 13356032135) (lf 2031651) (lf 13356032135) (lf 13356032135)) (lf 11611185293) (lf 7315497029) (lf 16577781975)) (node (node (lf 29139004465157) (lf 2031811) (lf 29139004465157) (lf 29139004465157)) (lf 103916265447589) (lf 14430036119) (lf 3195139)) (node (lf 120409073901723) (lf 16845856923) (lf 140202833862815) (lf 3195211)) (node (lf 125906229469349) (lf 1441187619047702576) (lf 9298226494919463764140) (lf 139647641436176))) (node (node (node (lf 110510650499205) (lf 138549740404776) (lf 110510650499205) (lf 110510650499205)) (lf 12819226791) (lf 14027448519) (lf 9372081034554964132026)) (node (node (lf 12147990677) (lf 15772336214) (lf 12147990677) (lf 12147990677)) (lf 105015777091751) (lf 1117015867253129368) (lf 3375385)) (node (lf 990895282651824268) (lf 139100906021045) (lf 15504023779) (lf 3440993)) (node (lf 88859811084653856798556166) (lf 811075) (lf 17248936173) (lf 15771828248)))) (node (node (node (node (lf 1597587) (lf 139648446742556) (lf 1597587) (lf 1597587)) (lf 101716705222823) (lf 127008023060679) (lf 2007219)) (node (node (lf 113810124972175) (lf 125356540198966) (lf 113810124972175) (lf 113810124972175)) (lf 12953460909) (lf 14027432137) (lf 9445881521099734106334)) (node (node (lf 100615985504407) (lf 2031723) (lf 100615985504407) (lf 100615985504407)) (lf 136901614297241) (lf 16980353243) (lf 3309867)) (node (lf 4362330129) (lf 69823350956079) (lf 1071983720075411622) (lf 3375485))) (node (node (node (lf 1105927) (lf 12080021539) (lf 1105927) (lf 1105927)) (lf 1925293) (lf 1695949) (lf 16980549861)) (node (node (lf 82814444134824463330082835) (lf 139650862661696) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12282388627) (lf 1810629) (lf 141304224751841)) (node (lf 12416393365) (lf 9150449853405299277976) (lf 53332690001951) (lf 3211583)) (node (lf 811043) (lf 105015911309471) (lf 2056427) (lf 92368640737296))) (node (node (node (lf 40134925950983) (lf 100066832859176) (lf 40134925950983) (lf 40134925950983)) (lf 15906218125) (lf 15906513101) (lf 2056315)) (node (node (lf 10268876947) (lf 17047249022) (lf 10268876947) (lf 10268876947)) (lf 6936804533563976614036) (lf 2040023) (lf 3293443)) (node (lf 1286173) (lf 68723570860085) (lf 140202699514015) (lf 3342667)) (node (lf 125906229436549) (lf 141300197744825) (lf 13503516619794991923246) (lf 92369177608216))) (node (node (node (lf 110512261177481) (lf 12080144436) (lf 110512261177481) (lf 110512261177481)) (lf 16040583343) (lf 14966972615) (lf 1711436586065559612)) (node (node (lf 30238247673875) (lf 125359358771296) (lf 30238247673875) (lf 30238247673875)) (lf 105015642841239) (lf 104576584825608357357961242) (lf 3195163)) (node (lf 122606218076311) (lf 139101174472885) (lf 130307497435301) (lf 3342697)) (node (lf 100616656707719) (lf 1859779) (lf 17248919729) (lf 86871887822876)))) (node (node (node (node (lf 2483101701) (lf 100066161770526) (lf 2483101701) (lf 2483101701)) (lf 828759099802173604) (lf 127008023044231) (lf 2023603)) (node (node (lf 927837190414786694) (lf 139650191573046) (lf 927837190414786694) (lf 927837190414786694)) (lf 11879653521) (lf 14027399313) (lf 9445881518900173848766)) (node (node (lf 118208171532435) (lf 16913465468) (lf 118208171532435) (lf 118208171532435)) (lf 101716973658265) (lf 15101304989) (lf 3391797)) (node (lf 4362313753) (lf 69823216672799) (lf 6913040457) (lf 3506557))) (node (node (node (lf 10134560903) (lf 1597475) (lf 10134560903) (lf 10134560903)) (lf 1417261) (lf 1695939) (lf 16443547829)) (node (node (lf 14161207443) (lf 14362894422) (lf 14161207443) (lf 14161207443)) (lf 11363464594523139899412) (lf 1761367) (lf 141304224555201)) (node (lf 10404368998033204142098) (lf 12819341499) (lf 52232909938719) (lf 3408193)) (node (lf 55528894308389) (lf 140200551833775) (lf 15906676941) (lf 13087408144))) (node (node (node (lf 40133852274697) (lf 109962437656616) (lf 40133852274697) (lf 40133852274697)) (lf 7449485359) (lf 13758931085) (lf 8523833435)) (node (node (lf 86321931657349) (lf 126457259802696) (lf 86321931657349) (lf 86321931657349)) (lf 9002857884217955877012) (lf 1843401) (lf 3514795)) (node (lf 103914386186381) (lf 68723839311901) (lf 6510338141) (lf 3490135)) (node (lf 1026919682362613892) (lf 869299194305118384) (lf 17114718415) (lf 10201096216))) (node (node (node (lf 95117487743109) (lf 123157382692916) (lf 95117487743109) (lf 95117487743109)) (lf 35737416622121) (lf 14966972559) (lf 9445872513900345131196)) (node (node (lf 30238247673863) (lf 16644833376) (lf 30238247673863) (lf 30238247673863)) (lf 9076653869361651925142) (lf 14967070931) (lf 3293473)) (node (lf 999886538786652302) (lf 103915996946589) (lf 1099004218327990436) (lf 3244399)) (node (lf 127005875364007) (lf 125907571875973) (lf 130857723101360) (lf 100066027552796)))) (node (node (node (node (lf 10000343173) (lf 117658348077086) (lf 10000343173) (lf 10000343173)) (lf 828759099802157192) (lf 12101424440460528091144) (lf 1859795)) (node (node (lf 792713258540826760) (lf 117660629778496) (lf 792713258540826760) (lf 792713258540826760)) (lf 3959857203) (lf 6107619411) (lf 141304359002337)) (node (lf 118209782210711) (lf 136902151184553) (lf 16980353229) (lf 3359031)) (node (lf 4362280977) (lf 106115691405471) (lf 197918938923048) (lf 3408255))) (node (node (node (lf 11208351879) (lf 15301640227) (lf 11208351879) (lf 11208351879)) (lf 11879686309) (lf 1053962173398220994) (lf 16712130775)) (node (node (lf 29138736029715) (lf 15302418532) (lf 29138736029715) (lf 29138736029715)) (lf 11363464594523139899412) (lf 1540278906820018198) (lf 17248821441)) (node (lf 120407194837147) (lf 12819325107) (lf 123710025195679) (lf 3375433)) (node (lf 99517413531813) (lf 9371810785588751548590) (lf 15906480301) (lf 125353990062096))) (node (node (node (lf 110510650499207) (lf 126455112319016) (lf 110510650499207) (lf 110510650499207)) (lf 7449468943) (lf 1695823) (lf 16980598971)) (node (node (lf 10268876933) (lf 139651399532616) (lf 10268876933) (lf 10268876933)) (lf 1396149973036711958) (lf 1646745) (lf 3178773)) (node (lf 990878240020267148) (lf 106115557187765) (lf 17248821471) (lf 3178845)) (node (lf 30239321546759) (lf 1153027620231119024) (lf 140203773452463) (lf 123155503644696))) (node (node (node (lf 95118293049477) (lf 138550545711156) (lf 95118293049477) (lf 95118293049477)) (lf 11879702697) (lf 53331750412361) (lf 9445872510601273245884)) (node (node (lf 47832446984211) (lf 15301697636) (lf 47832446984211) (lf 47832446984211)) (lf 106115288719541) (lf 1810525) (lf 3211559)) (node (lf 8191210140077751713934) (lf 7084401006900703232156) (lf 7449927779) (lf 3482023)) (node (lf 1035923583082487942) (lf 8412634141899923931268) (lf 1007699) (lf 109961632350236))))) (node (node (node (node (node (lf 1597573) (lf 10469859356) (lf 1597573) (lf 1597573)) (lf 10920688686960707141640) (lf 56630687948871) (lf 2056437)) (node (node (lf 87420906365063) (lf 109963377180726) (lf 87420906365063) (lf 87420906365063)) (lf 97318390276241) (lf 15101206735) (lf 1720444884026638398)) (node (node (lf 87421443301523) (lf 16644882534) (lf 87421443301523) (lf 87421443301523)) (lf 106115288719513) (lf 15101305051) (lf 3195179)) (node (lf 2080579601) (lf 69823350956091) (lf 131407143297191) (lf 3449251))) (node (node (node (lf 11074183301) (lf 138549069316126) (lf 11074183301) (lf 11074183301)) (lf 10994736881380318609442) (lf 13490495625) (lf 16712114405)) (node (node (lf 1543675923) (lf 15772155968) (lf 1543675923) (lf 1543675923)) (lf 12550840499) (lf 14698602707) (lf 17249067201)) (node (lf 1253401) (lf 9150449853405433594008) (lf 1826911) (lf 3522871)) (node (lf 303139) (lf 106115691307167) (lf 1941739) (lf 85771570872336))) (node (node (node (lf 7305658333200028598407) (lf 16912449571) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15906218149) (lf 7315628109) (lf 16577781943)) (node (node (lf 10182728842672787832836) (lf 16912449603) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 103916265447573) (lf 9076798001593970114710) (lf 3219847)) (node (lf 981886983952629915) (lf 9224227824150620029082) (lf 122610245099679) (lf 3244363)) (node (lf 125905424130181) (lf 106115691421881) (lf 1957999) (lf 85772107743256))) (node (node (node (lf 92919001325701) (lf 139649252048936) (lf 92919001325701) (lf 92919001325701)) (lf 11745419407) (lf 14966989007) (lf 2072701)) (node (node (lf 12147925125) (lf 16644751446) (lf 12147925125) (lf 12147925125)) (lf 105015777091735) (lf 1794139) (lf 3408153)) (node (lf 1302559) (lf 139100906021021) (lf 1876069) (lf 3490145)) (node (lf 100617059377319) (lf 1614019) (lf 16040960209) (lf 16644243480)))) (node (node (node (node (lf 106662426886276) (lf 10603487262) (lf 106662426886276) (lf 106662426886276)) (lf 101716705222821) (lf 127007083520135) (lf 2056439)) (node (node (lf 113811198713999) (lf 126456051843126) (lf 113811198713999) (lf 113811198713999)) (lf 11879686289) (lf 15101206733) (lf 9445881521099734106302)) (node (node (lf 100615582834823) (lf 2031851) (lf 100615582834823) (lf 100615582834823)) (lf 106115288703145) (lf 14832853149) (lf 3326251)) (node (lf 6509813777) (lf 69823350956063) (lf 1108012517094375590) (lf 3391869))) (node (node (node (lf 2617434119) (lf 12214255651) (lf 2617434119) (lf 2617434119)) (lf 1532079) (lf 1679555) (lf 2072821)) (node (node (lf 10134659219) (lf 13422362691) (lf 10134659219) (lf 10134659219)) (lf 837769598330101906) (lf 1810581) (lf 141304224751809)) (node (lf 12416393353) (lf 4228358203) (lf 69825498701903) (lf 3277119)) (node (lf 1351717) (lf 140200551866551) (lf 1941613) (lf 98965710602256))) (node (node (node (lf 40133852209157) (lf 105564391079976) (lf 40133852209157) (lf 40133852209157)) (lf 1433647) (lf 14027432077) (lf 8523849851)) (node (node (lf 99516339626131) (lf 117661166649416) (lf 99516339626131) (lf 99516339626131)) (lf 9002857885867424759972) (lf 1761433) (lf 3350935)) (node (lf 1946378261) (lf 35738221977645) (lf 9371954918371161194702) (lf 3359063)) (node (lf 810742502202318980) (lf 106115557171377) (lf 17114718439) (lf 98966247473176))) (node (node (node (lf 7379382255801213173892) (lf 13087703092) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 16040452239) (lf 16040714439) (lf 1711436585126035516)) (node (node (lf 47830433718291) (lf 126458870415456) (lf 47830433718291) (lf 47830433718291)) (lf 105015642742935) (lf 14967087323) (lf 3244315)) (node (lf 105014032031887) (lf 106115557073053) (lf 1099008066820260036) (lf 3178861)) (node (lf 127005875314855) (lf 1613893) (lf 15906513073) (lf 10469269532)))) (node (node (node (node (lf 2483200005) (lf 105563719991326) (lf 2483200005) (lf 2483200005)) (lf 792726454291169416) (lf 7896134315035445444742) (lf 2056419)) (node (node (lf 927837191354310790) (lf 12885450816) (lf 927837191354310790) (lf 927837191354310790)) (lf 12953460881) (lf 15101206673) (lf 9408965512754617893054)) (node (node (lf 118209782145171) (lf 17047683198) (lf 118209782145171) (lf 118209782145171)) (lf 136901614280873) (lf 139103322218701) (lf 3424565)) (node (lf 6509797401) (lf 96111964126363120197550110) (lf 6913040425) (lf 3539325))) (node (node (node (lf 11208302727) (lf 13422362659) (lf 11208302727) (lf 11208302727)) (lf 3288703013) (lf 1794255) (lf 2007221)) (node (node (lf 12013756563) (lf 15033172035) (lf 12013756563) (lf 12013756563)) (lf 1387141674136125476) (lf 47834326425623) (lf 17249018081)) (node (lf 10404369013426366930962) (lf 12685107379) (lf 69825364418639) (lf 3506497)) (node (lf 55528894341157) (lf 140200551833759) (lf 15906676909) (lf 109960827043856))) (node (node (node (lf 40134926082057) (lf 117659019165736) (lf 40134926082057) (lf 40134926082057)) (lf 4228243495) (lf 15906611405) (lf 8523833403)) (node (node (lf 99516339658901) (lf 13422649416) (lf 99516339658901) (lf 99516339658901)) (lf 9002857885867424645268) (lf 2040033) (lf 3547567)) (node (lf 121506572230797) (lf 68723570810925) (lf 1585320401457348688) (lf 3539287)) (node (lf 1026919682631049348) (lf 9445602264933595545776) (lf 17114718383) (lf 13087473688))) (node (node (node (lf 112709673787525) (lf 125356405981236) (lf 112709673787525) (lf 112709673787525)) (lf 11215841098488869093392) (lf 16040714383) (lf 9445872513900345000124)) (node (node (lf 47830433718279) (lf 138553498501216) (lf 47830433718279) (lf 47830433718279)) (lf 9076626847213796245654) (lf 14967070875) (lf 3178789)) (node (lf 999903581552459926) (lf 139100905971885) (lf 9003074083391570215076) (lf 3285391)) (node (lf 127005338427527) (lf 15369609413) (lf 1153052362329948336) (lf 105563585773596)))) (node (node (node (node (lf 11074084997) (lf 123155906297886) (lf 11074084997) (lf 11074084997)) (lf 385069) (lf 13490512069) (lf 1859763)) (node (node (lf 936828446616682632) (lf 123158187999296) (lf 936828446616682632) (lf 936828446616682632)) (lf 3557187603) (lf 5839151123) (lf 141304359002305)) (node (lf 118209782145159) (lf 136902151184537) (lf 14832738461) (lf 3408183)) (node (lf 6509764625) (lf 140200686117051) (lf 893035) (lf 3441023))) (node (node (node (lf 13355835527) (lf 15435874339) (lf 13355835527) (lf 13355835527)) (lf 12685025453) (lf 6241787981) (lf 16712130743)) (node (node (lf 29139004465171) (lf 15435874371) (lf 29139004465171) (lf 29139004465171)) (lf 1387141674136010772) (lf 1540282755446259734) (lf 9482770506747171569856)) (node (lf 120407060603027) (lf 12819325083) (lf 140202833862871) (lf 3408201)) (node (lf 95119098552453) (lf 9371810785588751483038) (lf 139104127590605) (lf 126453501706256))) (node (node (node (lf 92919001325703) (lf 11275165736) (lf 92919001325703) (lf 92919001325703)) (lf 11879702695) (lf 7449747535) (lf 17114816731)) (node (node (lf 12147957909) (lf 123159664394326) (lf 12147957909) (lf 12147957909)) (lf 1396146124410372118) (lf 2039961) (lf 3277077)) (node (lf 990895282651873428) (lf 106115557187741) (lf 17248821469) (lf 3318163)) (node (lf 56628540153895) (lf 1153027620096901296) (lf 131407143362735) (lf 125354526933016))) (node (node (node (lf 112710479093893) (lf 139650057355316) (lf 112710479093893) (lf 112710479093893)) (lf 106114751783057) (lf 53331750395977) (lf 2089087)) (node (node (lf 47830836371463) (lf 15772450916) (lf 47830836371463) (lf 47830836371463)) (lf 101717107974313) (lf 68725987057755) (lf 3309863)) (node (lf 2080612377) (lf 9298023808194401697964) (lf 6912794663) (lf 3359091)) (node (lf 1035927981531652230) (lf 1630279) (lf 1007667) (lf 117658213859356))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x248dc4030971 0xbe248ec0fd0206 0xb5a178c2f10c2a 0xdd4166c2cd0c1a) (w 0xbd217cc0e10392 0x70c166491f854a 0x193c342492181c2 0x56a492c3951247)) (q (w 0x8ca493c243048a 0x1a121cfc39f0752 0x115404149298bfa 0x19f430386789257) (w 0x19f629684be8cf3 0x1d3a496c31105a1 0x1e6c38e492f8f36 0x24c629889248e3b))) (q (q (w 0x1d8c499c7910f1d 0x15e249ac6690ec7 0xb6a2b9c5730c12 0x6ec113839303b6) (w 0x1b0c36586f70e12 0x15e600086c10d92 0x1bde30a861f0b15 0x5740b283390295)) (q (w 0x1a142ff82dc926f 0x1b4c36a879f0e4a 0x12ea49cc7530eaa 0xa6c16e493b8c02) (w 0x1964339493d8202 0x1e6c3cc493f8c5e 0x1a144a1c78d1283 0x251632785390cda)))) (q (q (q (w 0x251e09c80cf02b5 0x19f24a4c0c10571 0xc84427494b81e6 0x1ab444f494d9152) (w 0x1aec455494f8d5e 0x19ca35dc94f11ee 0xe9c119494f8c1e 0x136c438439d873a)) (q (w 0x226a4a9c87b12a3 0x255e454895589b6 0x256626f84dd11b1 0x25643f384db0fb1) (w 0x196434f867692b7 0x1cd63c8873492bb 0x22aa4afc31f1299 0x22b24b0c6a30d32))) (q (q (w 0x25864b089190d5e 0x218a4b1c78b0e89 0x25364a6895f0636 0x1d824afc6590ced) (w 0x180a3cdc7990f36 0x218a3bfc6d90efe 0x8ca18cc3150632 0x1e1c38b49658772)) (q (w 0x245c34f88a88e2f 0x1c4a4b0c961122a 0xedc17a49678e3a 0x1da43b349698c86) (w 0x1cd639a87148ecf 0x1f343e9831d0fcd 0x17f4340496b929a 0x212c190887a92db))))) (q (q (q (q (w 0x196433a43198632 0x25c61c5868492df 0x1bb24afc69d12bd 0x1b8c08246ed8f16) (w 0x25d60de823292e7 0xb424bbc0df0fe5 0xa1411949798c2a 0x25f614983de92f7)) (q (w 0x23aa15ac29b0569 0x19e24bfc6390c7a 0x1d7c3a549818b66 0x260e113842b0e1a) (w 0x26162d485d70465 0x34c4c3c2a905a1 0x262e069800e9313 0x19da4c6c1bd0599))) (q (q (w 0xeac1ee498f86da 0x89c367870e9323 0x1c3e32182f48d9f 0x19da4c9c9290971) (w 0x8ca4cac3790c62 0x3644bb49978cba 0x266611e823292ef 0x3a4cdc7910e29)) (q (w 0x16e433c48c5918a 0x79c17845238a46 0x267e1d78232933b 0x268631c86990c95) (w 0x17c24d1c3170c95 0x190c17b49a58b66 0x1c363868226934f 0x12ea4d4c29307b9)))) (q (q (q (w 0x206400749ab9252 0x26b6149821a9033 0x1e4a4d7c37307bd 0x19b415c87938e2e) (w 0x26c6060850306b2 0x262a4d9c7930cd9 0x140c336498b81ce 0x26de2e285f4936b)) (q (w 0x19b416d871d0f19 0xb6a4dcc64f0716 0x97c1ea49bb8716 0x13dc2a749bd84ca) (w 0x5ec0b9846d137f 0x270e1f985749383 0xada4e2c6630c45 0x271e1ac85031366))) (q (q (w 0x1dca4e4c1910f91 0x258e2e6842b12c6 0x1b543cf87551325 0xb6c39087250da6) (w 0x1d4a36ac38b0a56 0x12e43cf89938f0e 0x1b542ff860112e2 0x5ec4e446d58a56)) (q (w 0x27363c387409397 0x1f4417482e51395 0x17e24e5c1d90daa 0xb9413281fb041a) (w 0x18ec4e587eb0d2a 0x273e32c868c9397 0x1c863cf87870e41 0x17e23c3c68505b6)))))) (q (q (q (q (q (w 0x80418481fb04be 0x19244e5896b0fa6 0x274633286229397 0x1f424e9c3770465) (w 0x275e0f789d58daa 0x5e21b2c36513a5 0x13fc24e84ed0266 0x1dcc36387450856)) (q (w 0xe3c1c685cd0f92 0x1e7c4918681070a 0x14ac3ea87e30eb2 0xe342e649d38c9e) (w 0x276632789230d02 0x5ec17583ad13a1 0x43e880ff0f92 0x1f543e587e5123a))) (q (q (w 0x16bc33542eb81d6 0x27463c68668923b 0x1e6422184450db2 0x1dcc3a389d90856) (w 0x1b1436486c70d96 0x126c24e80ab05d6 0x193c33f87d50fc6 0x110c2ab44458fd2)) (q (w 0x1b64369876113a6 0x110e295874f0ea6 0x111400880710145 0x12fc2f681a30f4a) (w 0xfbc221856f0972 0x1fa4295804507fe 0x1f643e6859b0fbe 0x274c28085568887)))) (q (q (q (w 0x412222c52b0eca 0x1b1436386e30322 0x2ac25c41058002 0x13402886d5020a) (w 0x1d043a9841d097e 0xffc22184450da6 0x1f643ea87cb03b2 0x1363e687e90a56)) (q (w 0x188c17a83410cc9 0x4400789d5055a 0x1d1c36586c905d6 0x127424f80eb0856) (w 0x1d4c25c84bf0936 0x13423f89d30da6 0x1f8c3f281d907fe 0x117421b87d90faa))) (q (q (w 0x105c236846508e2 0x14ac33f804507d2 0x1f4c4eb87e90fb6 0x7642bd86b90d56) (w 0x119423689cb0c96 0x1f6c1f4841708e2 0x161c2c284db099a 0x18a431d83ff008a)) (q (w 0x2ae49a8556809b 0x416368878f0cd9 0xb4a175c7630cd9 0xa6c15b444392ea) (w 0x126e15282d2888b 0x192c02686a10fd5 0x11c4232846d1396 0x136c26687db082e))))) (q (q (q (q (w 0x18ec1ff83e90c52 0x12e2026c587008a 0xa9c11945ed8a56 0x1b4e2df856e8d8f) (w 0xb6a36cc5bf0ae1 0xdec11942db8536 0xcfc1de436786ce 0x2e2371c17b02ea)) (q (w 0x90c11947418552 0x247c16982d1075a 0x33c007474f854a 0x1e843b385568ea7) (w 0x1d523b1c9310a62 0x1d9639287558ed2 0x8ca3ccc0cf130d 0xe2c16d49358556))) (q (q (w 0x261e327866c92eb 0xf6a4e5c39b07b1 0x16f421e49d38692 0xfa42fc85f308ca) (w 0x17e412085f093ab 0x276618e83ba93af 0x12fa4edc4c10d29 0x197c2a849dd8eca)) (q (w 0xcf4314862293bf 0x2786132831d0776 0x278e2f889d70b89 0x27844f2c6290c95) (w 0x1a34236855109ea 0x13d6022826503f6 0x181c33089d90c95 0x11413281fb09ea)))) (q (q (q (w 0x192c10689d489eb 0x16b4303865f0466 0x105a4ecc04503f6 0x279e23689e189b6) (w 0x13d41d889d90d1a 0x1142a983e904ca 0x8340fd44f5896a 0x279c34a49d984be)) (q (w 0x1141f484f513cf 0xfa44f344f5896a 0x279c17289e493cf 0x11431d84b509ea) (w 0x8ca27ac5850b0e 0x1a3412f89e78cc2 0x119423685f913ae 0x133447284db082e))) (q (q (w 0x11431d83e909ea 0x68444e44f58b0e 0x27ae3b282de93d3 0x27b607c829b097e) (w 0x27b24f7c4db110d 0x11942fc49f18a56 0x27d626d841713e7 0xfa418481fb04be)) (q (w 0xfa44fa49f7808a 0x1140fd825f13eb 0x27ee26d885493f3 0x154c0c589c1102d) (w 0x136c20b847113fb 0xba40d083e913ff 0x27dc02289f905ca 0x8344fa49f78b0e))))))) (q (q (q (q (q (q (w 0x27de2c3804513ee 0x27da375c6d70dd5 0x13d627a804d099a 0xf7c1ee836f0739) (w 0x18ec27a89e493ef 0x268e31589a289eb 0x1b2636586c90001 0x17c2365c6270add)) (q (w 0x11342e249f98932 0x5da500c5f30bf2 0x129c4e24a038276 0x27162d785f4894f) (w 0x24d60fa893505e9 0x1c9a502c2a5059d 0xaa400747278dae 0x28261688921140f))) (q (q (w 0x582505c1eb0465 0x1b5c38d4a0d8276 0x1c6e0e58a048daf 0x89a24dc3030935) (w 0x1d1c21547098e12 0x283e1ae82328e8f 0x28461ba83630465 0x281a504c3171412)) (q (w 0x281e16b82d10386 0x16b430d833b0885 0x284e09e84fa8887 0x1b9a50ac65f0a92) (w 0xb4250bc7150f22 0x90c1684a19804e 0x1abc18e864a9437 0x2dc1574a1d8c4a)))) (q (q (q (w 0xabe1818a04816f 0x15c250fc303123d 0x3c41704a218b82 0x28960cb87f69447) (w 0x1b040004a278342 0xe5451146c18d86 0xb4401387528d87 0xa941818a11055e)) (q (w 0x288e49787128ea7 0x279a381c77d0e05 0x7d43a9477d8b5a 0x279e50481fa8ea7) (w 0x2782504c6590d1d 0x28a626689e187d2 0x161c0228a2b93e6 0x12d44fa4a2d84be))) (q (q (w 0x28be0d0804c93eb 0xba41728a0913fe 0x161c02283e903f6 0x189431d864b009a) (w 0x27d24ffc4b5145a 0x161c02289ff041a 0x27d6312863b0c96 0x1344fa84cd13d1)) (q (w 0xc244ec8a2a93eb 0x11431d864b13ea 0x22224fac6250b0e 0x27c444e49ff899a) (w 0x23aa4f8c88110d6 0x1aac4fa4a2b899a 0x12cc010800e93eb 0xb4c10e86210552))))) (q (q (q (q (w 0x262c50381bd047e 0x70c252800e945b 0x1b1c4c582d30c46 0x10e44f38525145a) (w 0x136c20b842d086e 0xc5c5038443099a 0x161431d81ef03d6 0xfa4022898b0c56)) (q (w 0x1b1e0cb87f08887 0x1a524f3c1a1109d 0x161c31d86650c92 0x105c236843713ea) (w 0x15d2503c04507d2 0x3c4db8a2d87f6 0x281c31184a51463 0x161c31d82c1058a))) (q (q (w 0x8a44fa862b0b0a 0x10b412f8265045e 0x136c1f4841708ca 0x28c2160c0450462) (w 0x10b44c582d30552 0x18ac1f4841708ca 0x3c0e689b6940f 0x10b431184a5136f)) (q (w 0x18ac1f4841708ca 0x136c1608a070586 0x27d4114823104be 0x18ec02285870b0a) (w 0x281e30084bc8b0b 0x192c2c286a10cc9 0x27d4315863b0582 0xfa420b8437045e)))) (q (q (q (w 0x1334022823109b6 0x161c32489f28583 0x161602283e9082e 0xb4416682a9136d) (w 0x262c2c385850c56 0xb0412f822913ea 0x133420b8465085a 0x11411884db07d2)) (q (w 0x8cc1ae8a268463 0x136c20b84390ea6 0x126c1688243099a 0x8c40fd8303054a) (w 0x154c1f4898b0886 0x18ac4fa804d008a 0xb0602289e08463 0x27c2221c13902bd))) (q (q (w 0xffc26686b90342 0x8c6118804d03b2 0x19b22c2c0790141 0x1c543c782b90bfe) (w 0x133416046d18da2 0x28bc35088ac8583 0x592118c6b90462 0xa3c050471580fa)) (q (w 0x8cc007807d0ea7 0x27f40ba83ad0272 0x289c453804507d2 0x67c3d9818b102e) (w 0x1cc3a9823280fb 0x44c0bc800f0276 0x1194236807d05de 0x205c3d982c108e2)))))) (q (q (q (q (q (w 0xfa40c5819f144e 0x8c40fa804d008a 0x133435086b9114e 0x1f635c88aa809b) (w 0x2382118c59b1005 0xbbe46782c18b36 0x2e23c7c59b1205 0x278606889b78272)) (q (w 0x1a5a026ca2f0099 0x7bc42749f18762 0x13427a49f59102 0x18404f404d89be) (w 0x27f635585f889eb 0x188a517c13d02bd 0x155a1a2c3450686 0x99c04e4a3188fe))) (q (q (w 0x13d603984f49467 0x27c219cc33906fd 0x99c04a49f18cc2 0x283e1b48a0e812b) (w 0x1a5451ac46d1451 0x28de02281fb04ca 0x1df247bc4d711ed 0x28e62d6865f13aa)) (q (w 0x1a3251dc9670571 0x1144ec8a39146a 0x18ec2c38a3703d6 0x105c21089d6946b) (w 0x1a3c34a877d08da 0x28d40fa82e513b6 0x161c02283e90c76 0x23e2210c63b13ca)))) (q (q (q (w 0x13421089db89ae 0x18ac181864a8843 0x1a8402689da946b 0xe3c34244218842) (w 0x11342f9438f8a72 0x99c04b4a378bf2 0x100c29c84be9473 0xf6413f8a0e947b)) (q (w 0xa2c1cf4a3f87ba 0xb3a520c3d907be 0x90433a861b047a 0x291604580a29487) (w 0x291e114822b077d 0x292631d85650b1d 0x292e00280030241 0xaba526c07902c9))) (q (q (w 0x1eda50cc2a51432 0x8ca029c05700a6 0xb3a527c35f06de 0x294611582a703a6) (w 0x294e021804505ed 0x21ea4c5c3e91315 0x15942c54a558c52 0x2966279814894af)) (q (w 0x293a52dc28107b9 0x29761ee83df0742 0xa041198a4f1395 0xe724e5ca5d051a) (w 0x29761ec83df051a 0xbd412f810f03f9 0x97c1ee4a5f85e6 0x29861b48a0f073a))))) (q (q (q (q (w 0xf641ef828b0739 0x2996045827094c7 0x283c530839d04fe 0x8ca530ca6306d2) (w 0xf7c1cd83a1051a 0x7d41794a6787b2 0x29ae1cd823294d3 0x19e2536c13b068d)) (q (w 0x4ec0af4a6f8a26 0x29ce2d9867494e3 0x163a4ccc2611331 0xa9c4cc4a758072) (w 0xb5e1ef82d105ae 0x164c53bc6170d1d 0x187c1674a798c82 0x187c1694a7b8c12))) (q (q (w 0x7e417b4a7d8c12 0x2a06045817a94ff 0xefa541c0870145 0xed44cf43bf866a) (w 0x2a1631b82d2933f 0x2a1e31a81cd05a5 0xa9448f826505ed 0x2a2e31b82d09513)) (q (w 0x247a546c64714d1 0x2a241df4a8f8c8e 0x286c16943bf923e 0x1400181249437) (w 0x1ce639d87389523 0x29239dc99f123d 0x8c0b24a93892e 0x2a5e2ad868c952b)))) (q (q (q (w 0xb44544874f077d 0x190c39d474f854a 0xe94321891e8e77 0x2a6e04684789533) (w 0x27254ec77d0d1d 0xf7254fc037007a 0x1041794aa1873a 0x16d41f8856e9547)) (q (w 0xdc41b08232954b 0x8a41178382954f 0x2aa62b285888707 0x1df2555c64f0d05) (w 0x2ab634a86910bae 0x2abe152810d12d1 0x173c4f889651559 0xa341ef49658c82))) (q (q (w 0x185c2bb4ab186d2 0xec434845778ce6 0x19d2559c77d0466 0xb4416b861b0b4e) (w 0x1a5216bc36d07b2 0x223a349c6930c1e 0x49234ac8210202 0x74a092c2a50552)) (q (w 0x24aa55ac023048a 0xf451c492b804a 0x25601e80949473 0x178a332c5ad0cc9) (w 0xfa420b45e38b52 0xff61f383fc882f 0x171220cc3e90831 0x18ac15745c58b4e)))))))) (q (q (q (q (q (q (q (w 0x287e31f8a1e855f 0x2da24dc62b0935 0x18fc51a40b78686 0x28d617e8a988687) (w 0x16c254cc301155d 0x6a40f245b18b3e 0x17362d085cc83cb 0x6ea2b1c5a30ac5)) (q (w 0x18b436c41bb834e 0x270e31989c28db3 0x2862510c62d1441 0x18cc5164a198606) (w 0x28f60798a3c945b 0x290a2bbc62d0aed 0x191c49a4a4386ee 0x8b611689d4926b))) (q (q (w 0x22bcc1a70af1 0x1b1400046cd8d9a 0x2b636d80ac8003 0x89a362c705044d) (w 0x1c2c11346db8e0e 0xcce3948332844f 0x10aa382c7430855 0x1d2421547078e8a)) (q (w 0x1ca63a5842a8e17 0x13b2215c74d0855 0x1d6427647438eb6 0x158e3b5856289db) (w 0x180a3a2c7810c05 0x1e4419946038f06 0x1d163c887448667 0x1bca374c7690dd1)))) (q (q (q (w 0x1da405646f38ed2 0x1d0e3b48742815b 0x1c12362c7890d89 0x1e2c00047058f12) (w 0x1b6e3c586da8003 0x1be2383c78b0e0d 0x1ddc11346f98f0a 0x1c2e3bb870a844f)) (q (w 0x1b3237ac75f0de9 0x1d7c39446cd8ebe 0x1bc639886f08e53 0x1b82380c7310e01) (w 0x10d400746e18e62 0xfae1f5800e886b 0x3a1f3c3e7001d 0xfa40074731906a))) (q (q (w 0xfb61f6800e87d3 0x3a217c42f001d 0x214c007443b8876 0x1d2e45e800e8e93) (w 0x3a3a6c8b1001d 0x232400747599132 0x1d7e466800e8eb7 0x3a3b4c8b5001d)) (q (w 0x2304007476b910a 0x1e063eb800e8eef 0x3a3c1c8b9001d 0x1ed4007478590de) (w 0x3e3fd800e8f13 0x10f2006c00d0879 0x2c21e4007800e 0x10f63158a188017))))) (q (q (q (q (w 0x290a2b1c1ad0ac5 0x24d4178478b8c62 0x286c00f81d28f23 0x3446247b585a6) (w 0x1f5e48780070016 0x1fee08781091189 0x20d61c4810105b9 0x7bc429c6470b1d)) (q (w 0x1e8c39382dc90df 0x16d424785f0910b 0x14ec2a0800a9133 0x86411e81d69163) (w 0x286c1c082d0916b 0x1c3a45cc61b0cc2 0x100c43c470f933e 0x101436448bd90e2))) (q (q (w 0x230625d84bf093e 0x22e2464c1c305a5 0x7bc2c548b98c0e 0xf7249ac5cf119b) (w 0xa2c53549d58752 0x28661ef83d904fe 0x19da521c3a107b9 0x9ac04e4a6b8a42)) (q (w 0x9c1674aaf84c2 0x8cc52882a7156f 0xf7c1ec878b04c2 0x2ad40b2478b85ae) (w 0x9044cb4a51859a 0x1a42120c6790cee 0x18c43c549978cb2 0x9fc119478b86da)))) (q (q (q (w 0x3b43644ab98516 0x2a6054813481db 0x2e255dc2a714d9 0xb72254c4a9022a) (w 0x180416e4abd8546 0x2b0632e8676957f 0x74a561c08d0141 0x115c33b4ac5847a)) (q (w 0x152c2a387d6958f 0x2c00687589593 0x77416f4acb800e 0x1c005875e959b) (w 0x1940524acf9226 0x1745414ad180e6 0x2b4e1d583da9507 0x19400384850149))) (q (q (w 0x1e404e448580e6 0x3d40764ad5810e 0x3c607882dc81db 0x167c2d2866b1221) (w 0xe64113872e81eb 0x941fe4399865e 0x3940b284b308aa 0x2a0c462472f8c6e)) (q (w 0x46c4624ad795a2 0x9543414115822a 0x1a9c569425384a6 0xa9417e82d095a7) (w 0x29961d98a6495b3 0x1d1a56dc5cf0bf1 0x281256ec47f08fa 0x2b7e17e863106da)))))) (q (q (q (q (q (w 0x2b8616a861b0ced 0x16962d285a10d01 0x1a4a570c63115c1 0x12842594ae38b9e) (w 0x117e22f868095cb 0xbea573c02907cd 0x16ec0e94ae983ea 0x2bb6073875a95d7)) (q (w 0x1732565c8a71595 0x17544e74aef8eea 0x23424580a095e3 0x1744208847895e7) (w 0x152e2a5808d0916 0xeac556828d07b5 0x1dc42d84af58d4e 0x1dec2e64af78e52))) (q (q (w 0x2bee2e7858a95f3 0x2bf62e981f50b15 0x34003800b0ed1 0x185c34b48e591ca) (w 0x166c26588d895ff 0x2362580c8e71202 0x2c164808b038b36 0x2ab2583c65d0cf5)) (q (w 0x2a72584c6a7073e 0x1a9c1468281073e 0xdac0728ad8953b 0x14743eb4b0b8c6e) (w 0x2c3e14b83da961b 0x173c54e85cf146d 0x9a41194b118d4e 0x185c32e858f0b12)))) (q (q (q (w 0x2c4e33c86770b76 0x120e241848d0fad 0x1b0c246c7211261 0x234245809e8d87) (w 0x2c5e32e8674962b 0x74a58cc4cd1601 0xc0c3158a05087a 0x2c6e2e98590887b)) (q (w 0x10f258ec59b1119 0xefe50f83bf148e 0xff221ec00b15cd 0x166c46e4b1f800e) (w 0x1a3430b858a9643 0x1622591c6a10b9e 0x134592c68d0c2e 0x2c8e3508b230b9e))) (q (q (w 0x2c9e450859b1135 0x244e489800d159d 0x1a5a567c69912dd 0x9b45074b2988de) (w 0x29865318a61147e 0xa3614682810465 0x2cae07280e7001d 0x2cb616a8ab502b5)) (q (w 0xb72597c2830141 0x2caa399c7330e3a 0x9a40fd4b2b81a6 0x228a598c58f0b12) (w 0xb42599c8a10b2e 0x2b1c5674ab7956e 0x13c62788664958f 0x592567c64f0d01))))) (q (q (q (q (w 0x147449f4b3580f6 0x22c0504b378b72 0xee43474b398506 0xecc5344b3b8bae) (w 0x39450882d094d3 0x136c58c82ee967b 0x21c04e42ef9602 0x2ad431082d49603)) (q (w 0x2adc57582ce9633 0x2bae30786150cea 0x107259fc45307f9 0x78c16f4b4187fe) (w 0x1c3438486cd01da 0x16c03187589687 0x28c00d80a0968b 0x1086210858a968f))) (q (q (w 0x2d2631c867f0b12 0x52a5a5c3530cd5 0xd043324b4d8166 0x15b4259468b8d16) (w 0x28c00d8084969f 0x18c416b401b8142 0x2d463218a0885af 0x290a5a9c5b30ce5)) (q (w 0x299c1b08aa7051a 0x29fe3238a7e96ab 0x105a5abc4fd1289 0x173c54e4b5988ca) (w 0xdc53a4b5b8c82 0x2d762fe84ba94eb 0x248c32781050f39 0x2822082c50306b2)))) (q (q (q (w 0x1acc5aa4b5f8d3e 0x2d86045817296ab 0x2d8e558839f07b1 0x12ca4c8c6a71321) (w 0x72c2b84b658946 0x18ec3254b678b6e 0x1624026858a96d3 0x2dae2b28570809b)) (q (w 0x4c25b6c6a10c95 0x1b2a06ac0d500c2 0x97c04e4b6f8aca 0x2a8c50f4b718116) (w 0x192a551c2a50c7e 0x100c25f4b738d56 0x2dde02081fc96eb 0xd7e1af8ab913ed))) (q (q (w 0x2de61b9852112b9 0x2dee31d85650099 0x189c2d9894f16e5 0xd7e1af8a62929f) (w 0x192a5bec639132d 0x7f25bfc63f0d46 0xdd438d4b8184be 0x2e0e0708a868e37)) (q (w 0x12f20b6c16d02b9 0xc3c4be4b8581f2 0x2e262b28622970f 0xb3416882a915cd) (w 0x2e360d088969717 0x24e25c5cb8b0965 0x1a4a5c7c52b0716 0x9bc0bd4b918bae))))))) (q (q (q (q (q (q (w 0x2e5624b85609727 0x1a32205c40b0b11 0x1a4a5cbc6410b9e 0x2e6e2ea8b998a82) (w 0x19e25cec247039d 0xdcc33b4b9f86e6 0x71418782cc9743 0x2e962a286929747)) (q (w 0x2e9e2ea854d0d25 0x2ea631785210cf5 0x18b432c83710ce9 0x18cc5a94bab8b82) (w 0x2eb626688b296a7 0x1f525d7c6591675 0xb425d8c31f032e 0xa6c0784bb38626))) (q (q (w 0x2df634c8b7c81e3 0x230a5dac5d30be9 0xa2451b4bb789be 0x2eee3138b6c9773) (w 0x3c25dec64f12e1 0xa6c30140f1872a 0x180e32783e507c6 0x15c208dc11b098d)) (q (w 0x2ef444b4bbf8b66 0x2f0e1898b8c9783 0x14841b989811175 0x2ec442887f90b36) (w 0x231c1c58897063a 0x21b414d860305ba 0x1d5432587271786 0x1f542f680f90eae)))) (q (q (q (w 0x22bc26b84df116e 0x18a431d83e307c2 0x2f0446346039166 0x1d543d086ab0d72) (w 0xf8c1f0852b0bda 0x1fe435088ca8ff3 0x22ce16285708ff3 0x2e12463c62b1765)) (q (w 0x2ef25d8c3e307c2 0xa6c15c4bb38a56 0x17c18d821a9783 0x2f161ce83d49787) (w 0x57a5e3c5150ac1 0x15142b04bc986d6 0x2c5e2d98b169797 0x263a5e6c5650ae9))) (q (q (w 0x18b4539498f8d6a 0x2de63178b7894e7 0x2f3e29d865f09f5 0x2f4623384690d25) (w 0x2f4e14d838b05b9 0x135c4614bd581f2 0x2f661a982b697af 0xb4a36ac1df0da9)) (q (w 0x7142ba8bdb8962 0x22fc2ca88bb17bb 0xc5c30886150c76 0x225a5efc6291346) (w 0x18e44658b8f1352 0xb741c286290c96 0x21b43ab87270536 0x22bc3fc8bb117be))))) (q (q (q (q (w 0x3e45eb88b709b6 0x21b626f87d51106 0x124c5d8c07b0149 0x21b418e8b8c97bf) (w 0x2f5c45b84df0faa 0x173c30188ca90db 0x166c45f88bb16f6 0x1fe443688510b32)) (q (w 0x136c4578883096a 0x192a301cbd7116e 0x2dea3fcc62b0626 0x180c5d6486d8b9e) (w 0x1a6c5d746039186 0x22de2b2856e9107 0x2dca45dc5d90be5 0x7bc10c48bf8c4e))) (q (q (w 0x2e3635889809197 0x19642d9869b0ce5 0x18945b94bad8c5a 0x144c34e893e96e7) (w 0x2ebe0f782f6927f 0xbda542c0df1509 0x18d41694bd78c3e 0x32c1694be1854a)) (q (w 0x2bc25f1c635038a 0x9140e74af18a82 0x2f9e2db857097cb 0x2fa632183b705f5) (w 0xb7a5f5c4b10ae9 0xec455d4bed9276 0x8cc3be8a111577 0x5725f7c28f0506)))) (q (q (q (w 0x1e1a5f8c51900f6 0xe2c32789b90aaa 0x25ee13c897a8aab 0xd9c2e9827d0be5) (w 0x9f410d49b98cf2 0x191c1794bf383d6 0x2fde320858897eb 0x2fe622384e90855)) (q (w 0x2fee2e786410b21 0x2ff61c883931305 0x90c5ffc029039d 0x19cc30b85710d96) (w 0x300635585b31302 0x2722601c56510dd 0x1acc33c4c058342 0xd9c5834c0786e6))) (q (q (w 0x343c04b078466 0x30263f280070016 0x302e25280d30e81 0xb725a8c99f16a1) (w 0x24bc38e80f91276 0x303e19a8232981b 0x304633b86730496 0x26d632783591369)) (q (w 0x6ea609c3570cd9 0x1b3437c8103159a 0x26aa37cc70d0e12 0x2f62566c38b0a56) (w 0x20da60ac1a70356 0x305e41f84db0b32 0x232260cc4df0f95 0x2e260dc63701ce)))))) (q (q (q (q (q (w 0x7410c460b8c16 0xa9460d4c1d8386 0x7d452b4c1b85fe 0x307e24b80a294af) (w 0x1cc24b6c96d0975 0x1cc6003800b001a 0x20fa610c0f905bd 0x305a611c63b0b2a)) (q (w 0x288260bc64b0c76 0x133441c4c258396 0x309e0d088309073 0x30a62e786411411) (w 0xe2c615c7210d05 0x6ac0d48c20985b 0x193c2958680985f 0x30ce35187f89863))) (q (q (w 0x20dc6118bdd1079 0x192c30a861109b6 0xc4c35c8c171056 0x6843e54bdd8c56) (w 0x2f744188c1789be 0x1a425eec4d71076 0x7ac58d4c238c82 0x283c1cf8a5a9637)) (q (w 0x21125b1cb631562 0x11bc20b4bdd97ba 0x4c261bc58b186b 0x137c4224c3980be) (w 0x18a435c864a9877 0x30544164c3d8c7e 0x30f44184c3f97ba 0x1cc261ec99b187e)))) (q (q (q (w 0x1cc6421851f0a1e 0x310631983f30965 0x211261ecc3d1089 0x20c461e8c438612) (w 0x25f261ec99b187e 0x25f6422831d0d72 0x17441ce87311499 0x67c5bd880f0f56)) (q (w 0xf6c26b883b0316 0x211441f82730d72 0x166c2cc8207107a 0x6a44be882b00ae) (w 0x2112398c1a71086 0x1c0c398883709b6 0x3041a487230fde 0xaec15b82df0176))) (q (q (w 0x20c461e882f01f2 0x6a461d87cb187e 0x2f7441681a70356 0x21b441f41a79336) (w 0x20dc2cd8599107a 0x1cc626b84db1076 0x100429b845f0839 0x1dbc5b7870507de)) (q (w 0x166441e85b1107e 0x136c41b80570b36 0x16bc42088330442 0x1dfc33584eb088e) (w 0x1cc4424864f130e 0x1e7439f81ad0356 0x1b5c3cb871306a6 0x20b40d38845182a))))) (q (q (q (q (w 0x2114185882b17ba 0x20ba0d6cc431062 0x6ac0d481ad1842 0x1f2a0d5c1a70e3e) (w 0x309a0d5c1ab1876 0x135c41d864b0d72 0x30bc417863f0c52 0x21140d581a70e3e)) (q (w 0x2d220d3c8451832 0x14843f741ab8b9e 0x4a441e80c11802 0x136c41b80570b36) (w 0x30bc07c87250dd2 0xc7441787cb1056 0x2f744168309063e 0x6b60d388470c5e))) (q (q (w 0x1f2c295840313d9 0x20bc424883f106e 0x18e431d84db09be 0x20b40d4864b0c7e) (w 0x69c423862f17ba 0x1abc0d684d71076 0x2dba0d3c1a7108e 0x305c41d41a9895a)) (q (w 0x69e0d3883109ae 0x21120d6c6190965 0x191c52b41a7834e 0x192c3048b488443) (w 0x20e222fc6a10b9e 0x11a42f141a7834e 0x17ea275c5f30bf6 0x148a398c5b9091e)))) (q (q (q (w 0x1994311473f86e6 0x2de1a280b7027a 0x1f520d3c1a71089 0xf942b1477f976e) (w 0x1eae1818aa28ac7 0x30a23e5c69f1755 0x18e461947d58d36 0x117e320845e8fdf)) (q (w 0x2b4a39fc6b30e7d 0x1904591480f852e 0x13631d804c9057 0x29a2416c6411269) (w 0x18d438d482f8c8e 0x20c63168b168e37 0x263a419c6ab129d 0x167c5fc48378c62))) (q (q (w 0xc5618a8be29073 0x2b1a41dc6591171 0x1904588483d8cb2 0x210631b8b3c907f) (w 0x2d8a421c60515d5 0x18dc5c548458d4e 0x21263138c00908f 0x16421dfc303077d)) (q (w 0x2eea2c6c58d0c22 0xaa418a45918c72 0x20f634c883c862b 0xefa41fc433107d) (w 0x1b43e043bf8c7e 0x11540b0486d90c6 0x18645a7445588a2 0x148433b867915c2))))))))) (q (q (q (q (q (q (q (q (w 0x10f245cc0e506f2 0x10942fc85d9001a 0x114c0e983fd041e 0x12cc16882330052) (w 0x186c32e865b048e 0x2b8433c85ad0c32 0x14840728379132a 0x1504346420f8c5e)) (q (w 0x10f630386050bb6 0x273a2d6c1b90575 0x1a945ca49358d3a 0x18fc185864a929f) (w 0x1aac4c0820e92fb 0x19e24c7c52106f2 0x263c513499588a6 0x2fb252bc4d7113e))) (q (q (w 0x1f4a534c71d125e 0xfaa52bc4df14ae 0x188400f87b500be 0x2b1e07c81289547) (w 0x2b8632c869f1845 0xdde2dd83770cf1 0x86a077c0ef0975 0x100c25e4aeb83d2)) (q (w 0x262c20f84b29623 0x26a41e9821c962f 0xf2410e43d38386 0x19c0e182cd07a6) (w 0x12ca0e1c31101be 0x10ec1f383c98a4a 0xff425943d3885e 0x14c429688ea9647)))) (q (q (q (w 0x20742958828967b 0xa4c5e14b3d967a 0x6144044b4f8082 0x41c5c5c82516c7) (w 0xdb431b8b4f07a6 0x37c0e184df06d6 0x12945a783ea9757 0xf4a5a7c1c31756)) (q (w 0xb4c3108bab9872 0x37c31b8315038a 0xdac1b681c30622 0xaa45d54315969e) (w 0x37c31b82d30c42 0xdac1b681c30622 0x2ede26f890e9757 0x2c8a3b1c4810ec5))) (q (q (w 0x302c0a3843109e6 0x37c0984147894a 0x51a591cb4f0622 0x2a8c1e941478c6e) (w 0xf221e9c0df0c6e 0x153c5c943c987fa 0x112c551c6a70bea 0x10b418883dd08ae)) (q (w 0x114c2248aa288af 0xf2421684570966 0x51c0a1839d07ba 0x17c1e984a51816) (w 0x2edc507897b1646 0xdac5a783151756 0x18dc1b4836d06ba 0x13740e1831101be))))) (q (q (q (q (w 0x1a410d4147899e 0x24543b18916862b 0x20944ac88910f82 0x13741fe84b309fa) (w 0x2b6416886211746 0x1acc26f863701be 0x10ba1e4c3110d4e 0x26f418a83c91786)) (q (w 0x37c18882d10552 0x8cc0e182930c6e 0x2edc5e282d1054e 0x37c16681bd0526) (w 0x2e1c18881470c6e 0x51e26f88f5028e 0x1fb20e1c4df11e9 0x1e9a18ac7a90332))) (q (q (w 0xc5618a8185031e 0xf2614d83530aa9 0x15821e9c699139d 0xbc222bc48f0a32) (w 0xf122aac3a3060a 0x1cce1c5829b0e66 0x57c1358249181d 0x1d8e0bb817502ba)) (q (w 0x14d607985350975 0x2a8e304861d0965 0x2360c1a70d81 0x69c3644001834e) (w 0x1b360d386cc8d93 0x1b3a386c1a70e19 0x69c38446cf834e 0x1b160d386c48e13)))) (q (q (q (w 0x89a36dc1a70db5 0x69c4604227834e 0x260e0d389829183 0x3b21ccc1a70731) (w 0x69c5a140ed834e 0x2d0e0d38bfc9647 0x15420d3c1a70df1 0x133442b46f989de)) (q (w 0x1f9c26788e6969f 0x133426f87da9727 0x223a5d5cb931747 0x291c0eb4bb78c76) (w 0x2eee355897c948f 0x1bfe36686ff03c9 0x17d2466c5651199 0x1bea5e1c247047a))) (q (q (w 0xf4a0ddc1bb0d9a 0x18945dd43d38c72 0x18e431d890a8df7 0x1c00587829777) (w 0xf7a5eec8f3001a 0x30ac16d4be3949e 0x172e0f085cb0726 0xaea228c4511329)) (q (w 0x7c10a4995836a 0x92c0b24bed8436 0x282c2c64bf9849a 0x30061808a8897fb) (w 0x1416382875d0a09 0xadc15c80170375 0x2ae403a809c8377 0x44b9470580c2)))))) (q (q (q (q (q (w 0x1d7617f8a048003 0x25ce06d8301150d 0x2eba502c99f0d2d 0x3e416e4baf8c8e) (w 0x191c4664c0b8536 0x303e01c8416919b 0x30562c580450b11 0x16a460a4c1795ce)) (q (w 0x105408d4c198b56 0x16a414b89f88237 0x135c2d384390866 0x1ae436585f1084a) (w 0x243c2d585a70b52 0x18e4347442591fe 0x165c43044338d46 0x2ddc17a4425884a))) (q (q (w 0xa4c212486185e6 0x105c26888f2884b 0x16a42c48c19009a 0x241431d85ab0872) (w 0x13844794439884a 0x16ac2d48439009a 0x1a3a212c425120a 0x3e453444398c82)) (q (w 0x16ae07c84be89a3 0x15ba212c425121d 0x1d1247fc57117fe 0xfec0154905893e) (w 0x3f425d49f980e6 0x2d7e3208b5e96ef 0x30662958b8f097d 0xbca610c1a111e5)))) (q (q (q (w 0x135c4874c23854a 0x2504494891a984f 0x1cd41e24c29925e 0x30ae30682f28e6b) (w 0x229a617c4df0fc9 0x309c47984250342 0x169c2f9890f185e 0x1a1a212c6b90b52)) (q (w 0xe2c5c7893b110a 0x2c422d3c52b01f2 0x135c61045a9925e 0x109445384df0fca) (w 0x24ec2c18786884b 0x169c2958b8f1832 0xafa2d3c0f90716 0x14ac2ab47e5835e))) (q (q (w 0x221649d8884914f 0x3e45de88f39272 0x259c15b4c198716 0x30860da82b692cf) (w 0x16aa613c3490571 0x109448745ab8a56 0x14bc2e48680884b 0x1b16362876e8b93)) (q (w 0x1294156811313c1 0x1c240ee86c88edf 0x194c1a6866a921f 0x30be17f891e93c3) (w 0x1bf2619c043082d 0x1c3261cc1e50db6 0x5921c3c38d070e 0x125c2fb4c3b804a))))) (q (q (q (q (w 0x30fe27e815e987b 0x31a621c1030d91 0xada360c6c10dba 0x1b5c1e282db0406) (w 0x7f2101c7390e4e 0xedc0bd803d04ce 0x2fa43f646dd97d2 0x1b72622c7f5101a)) (q (w 0x15144a746dd8a8a 0x31263528692988f 0x312e2e78545076e 0x1caa570c3ab15c1) (w 0x2ab2113c35b044e 0x207a1adcaf506de 0xc0439d472b9532 0xdd45284aad884a))) (q (q (w 0x1cae395888a94a3 0xbd24d3c301134d 0x163a57ac307074a 0xe841194c4d83f2) (w 0x313e21282f50736 0x10aa628c2a5134d 0x6c42bc4c538caa 0x11a2bcc1b50536)) (q (w 0x15945fb4047810e 0x190c57a4bf78b9e 0x100c394856295eb 0x190c17d45638802) (w 0x1fd41b9888098ab 0x267e212899e98af 0xf6a62cc5b30ae5 0x17fc3344c5b86e6)))) (q (q (q (w 0x1aa63548bca98bb 0xb325e5cbad10f9 0xf40fe4c5f8622 0x2f960118be498c3) (w 0x10e2056c0fd0159 0x159457d4c638b9e 0x1cac3ee4afb8c82 0x319630b856e8e57)) (q (w 0x24d632085dd1269 0xe7a55ec0fd1579 0x1094119439f884a 0xe76212839c8467) (w 0x27da3c8c4250f21 0x109450049f7884a 0xd9e21283669403 0x283a508c4251421))) (q (q (w 0x10945274a0f884a 0x278e21289e2949f 0x259252ec42514b9 0x10944cc4965884a) (w 0x299e2128a669333 0x2a82531c42514c5 0x10945534aa1884a 0xd962128364954f)) (q (w 0x1d3a559c4251565 0x109439d474f884a 0x28fe2128a3e8e77 0x1a387c4250e1d) (w 0x10943c54007884a 0x28662128a188f17 0x902520c4251481 0x109455c4241884a))))))) (q (q (q (q (q (q (w 0x2e212800a9573 0x22c2006c4250019 0x109458948b1884a 0x2a762128a9c9627) (w 0x2c22242c4250909 0x109458f4b09884a 0x21062128840963f 0xa32530c42514c1)) (q (w 0x1094422428d884a 0x2d6e2128b5a908b 0x272a5aac42516a9 0x10941af49cb884a) (w 0x30462128c1086bf 0x25ea5a8c42516a1 0x10944dc497b884a 0x2fbe2128bee9373))) (q (q (w 0x1d8a583c425160d 0x10945e24763884a 0x2f8e2128be2978b 0x2ff2502c4251409) (w 0x10943824bfd884a 0x10962128a0a8e0b 0x21ac43f8ae110f1 0x29c0004a0b9026)) (q (w 0x1cac47c40018efe 0x1c3c240a790ea 0x1e1608c82f08e57 0x1fd43f68a991019) (w 0x1c006876a95c3 0xa0c2e98a6498cf 0x343ad4a6583ea 0x34005877698d3)))) (q (q (q (w 0xda41cf4c6b800e 0x31be1b5880c98db 0x1cae006800b0e55 0x1d22638c1c117cd) (w 0x2e1a3a4c007001a 0xe6c4bd4b8786da 0x290a639c3df07b2 0x31cc1b08aa712f6)) (q (w 0x2e461dc8b909487 0x25e2639c3b90465 0x261434b49798c0a 0xaa4c2c61b054e) (w 0x2c634402b80e6 0x8dc1e24c69800e 0x1e9a11bc2b70376 0xa5410d4c75833a))) (q (q (w 0x18d40e28bcc98ef 0x294638d8a5098f3 0xed44cf8a111319 0x31ee059815e931b) (w 0x269a63ec18d0f49 0x22c04e49a783da 0x9f4144823298ff 0x320e09d82329903)) (q (w 0xd9c0b2815f00f2 0x18d40e2875c990b 0xecc1d682328ebb 0x15242a68aca990f) (w 0x34005800e9913 0x90c33c4c8b800e 0x1d8e09c8762991b 0x1f1c06780e10f01))))) (q (q (q (q (w 0x269e15289a6991f 0x32462a4854d17b9 0x6de1a781b7056d 0x319a1a7c00b0e91) (w 0xe6c11947498016 0x319e1528bae8737 0x324e5d7861f10dd 0x2fd264ac25703c9)) (q (w 0x1ad45c34bf583de 0x1e160f68784970f 0x1d8a64bcc810435 0xa141ce4763820e) (w 0xd844bd8aa0850b 0xe841cd4c9986e2 0x326e3238c008737 0x327608981190f05))) (q (q (w 0x16324cec3b31339 0xaac64b4c9f8bce 0x7bc6498baf0846 0x328611d82b6992f) (w 0x1ac4651c4870ac1 0x329e35e89ca994b 0x32a66438a030465 0x3192129c2530789)) (q (w 0x31965a985b30c5a 0x32ae5f681d70429 0x2312656c28d07b5 0x163a657c1190226) (w 0x1fec39d4c37986e 0x286c627874e9963 0x1adc4be4c4f854a 0x32d6607821a9967)))) (q (q (q (w 0x11bc1198289192e 0xbc437b886f04da 0x18fc17b82ab0c3e 0x32de0e08a20992f) (w 0x32e6083810b1189 0x1f5a65dc5d30b15 0x12443eb4cbd8a16 0x1df455d4cbf8912)) (q (w 0x182c1684abb8466 0x182e15480cf0272 0x1f5a575c27d15d5 0x150c6524cc18a86) (w 0x33162a487d69987 0x2312663c19f0f81 0x16c56a4cc9806e 0x332e3588b5295ab))) (q (q (w 0xb32666c26102f5 0x8ca06bc0d71422 0xb4416682a7037a 0x2b52668ca11199f) (w 0x1a8c4854ad5850e 0xc0eb4cd39146 0x142c28c800c99ab 0x22d645a821a99af)) (q (w 0x1a0a4d0c6251341 0x16344834cd984b2 0x33762ea87d699b7 0x15ca65ec5191979) (w 0x1f5a66fc5b507e2 0x3312670c53b0a82 0x18e45b64cc58a9a 0xdbc2eb8a0096db)))))) (q (q (q (q (q (w 0x109465d4ce3949e 0x320465a44258466 0x324c15586f708de 0x2fb2649c1ef175e) (w 0xe341294cb59902 0xe36024812884a7 0x325a672c5c70b19 0x6743e04c9783de)) (q (w 0x33a609c88c499cf 0x8de39c86d7046d 0x15d2675c1ef186d 0xfa2676c6050c22) (w 0x5ac0af4cef94a6 0xe6612b839882d7 0x280a362c6c50b61 0x121c3eb4a038762))) (q (q (w 0x261c4a18bb299e3 0x33d61d982fa99e7 0x25f2675c63f19d5 0x4f40ae4cf78c4e) (w 0x33ee313864a99f3 0x30da1ccc3570731 0x108c10d4c378c76 0x339267ec1ef10de)) (q (w 0x2340514ce587fe 0x340620b859299ff 0x19042ee83b91411 0x340e13c82409413) (w 0x187c1558cbb0465 0x34163238c8705f6 0x89a4e9c38513a5 0x290a113c32f0472)))) (q (q (q (w 0xc2c64b4239860a 0x4de09b81689487 0x5a658d83671625 0xf6264bc3670ced) (w 0xa1664c83df050a 0x12ea2bcc1b30af1 0x98412049eb93d6 0x8cc2ef8c089933)) (q (w 0x342601f84169a0f 0x177c23984770dc5 0x1f2e3e5839e8bbf 0x19643478473132d) (w 0x30d661a8b309a17 0x34361ff81d91491 0x1abc189836d1085 0xc4c18488689087))) (q (q (w 0x34462bc82ba9a1f 0x4a2689c5bb073d 0x295c4354a17942e 0x1f54689896e9a2b) (w 0xf6c536828c9a2f 0x346e04882329a33 0x17ca68ec4ef0fad 0x2d6c2e787d51a26)) (q (w 0x347e2cd89009a27 0xfd61fa81cd0ae9 0x2efa690c0410b1d 0x17745af4bbf8c5a) (w 0x2d7e5538371073e 0x1d32691c39d1959 0x349600680070016 0x32aa681cd0307b5))))) (q (q (q (q (w 0xa32655c30503ce 0xfc436948319062 0x1b4e2dc85fa87e3 0x197402685d30465) (w 0x244a693c5bb0c2e 0x8ca489c5cf0ba2 0x2bf433c8d298b76 0x34ae33b86170cba)) (q (w 0x17ca696c3b10465 0x2912697c5bb047e 0x46420b4a458506 0x7d4661858d1a0a) (w 0x2043eb4d3186ce 0x34ce0af8165027a 0x17ca205c5d10815 0x1a4269ac26904be))) (q (q (w 0x2d444cf85d51a3a 0x25bc33b85bb0b72 0x25be321869b0cb2 0x20025a8c23d0bf5) (w 0x2d442b84d1d832a 0x8f42b84b5191fe 0x7646724d3791fe 0x34ee489804c9a73)) (q (w 0x1b52639c3b118e5 0x174c69846d58806 0x1e42698c36706f6 0x185c47f4d3d990e) (w 0x28241b34d3f8ce6 0xcd41be4d418cee 0x33d60fa8cf486fb 0x17062e08c8d1441)))) (q (q (q (w 0xada510c5dd0441 0x191c67a4c8d8362 0x350e02c88c499eb 0x24c048826f1a01) (w 0x20f6312883c9a8b 0x319a4b9c2a512e5 0x1a745784c6785fe 0x22e631a88b895e3)) (q (w 0xfd2398c6b10e61 0x191c57e43f58c6a 0x14d624e853495fb 0x2b2502c6431409) (w 0x284455d40ad8546 0x2aee3538d128547 0x158a58bc637162d 0x18544c243e587ca))) (q (q (w 0x261617f898c8ac7 0x35122efc5db0bbd 0xeac1ad498d84ce 0x338e3538ce286b7) (w 0x114c1fe842715d5 0x91c0e982a70466 0x12cc2b688470006 0xb4430d867b0c42)) (q (w 0x39416686310a42 0x22e4107442786f2 0x2b624f80ac841f 0x1d8a1f2c5a307c9) (w 0x1ad414240c98192 0xd6e353835a850b 0x2dca2d1c37319c5 0x24d460847638c76)))))))) (q (q (q (q (q (q (q (w 0x15c5634847932e 0x16cc4598a729173 0x19e432e8d28926b 0xd9e1b389978cee) (w 0x3302563c76310f1 0x2e441b34aeb8a7a 0x324c2378c329983 0x32a2601c8cd1806)) (q (w 0x5da540cc871502 0xc1c5aa4c33827a 0x66c0d087c699c7 0x25cc50d8cb09a27) (w 0x2d224b9c301054a 0x15825a4c5650bb6 0x33343714cb18912 0x34a65758560999b))) (q (q (w 0x19d26a2c4890fad 0x16ec697858b0c12 0x1f542e7899f05ca 0xb9632386590d36) (w 0x15945b5824311fd 0x16cc28d89b88ceb 0x2b04119451b8d62 0x2062560c63106ca)) (q (w 0x303c5fe4d47801a 0x2fce11785d317e6 0x2c006800707d9 0x185c304867697fb) (w 0x352e26d88f49a93 0x267c4d08d2f12dd 0x1a6c3ea85cf05ca 0x68426a8d4a85cb)))) (q (q (q (w 0x21da4b7c41b12b6 0x353642589a18b36 0x2342582cb0510c5 0x354646c8d4f89ae) (w 0x21d26a9c59b11d9 0x34c46954d5589ae 0x148453283669a63 0x207c3dd880114cb)) (q (w 0x209469888089aaf 0x6546ab84d70a26 0x191c3178189033a 0x23d26abc4b51a63) (w 0x355c3558d598d62 0x1f626abc96f0342 0x1f343ef8d5b8b36 0x1d8a6abc96f1aae))) (q (q (w 0xf0c6ab88910646 0x26de25289b69aaf 0x357648084d711d9 0x357e43184d710b1) (w 0x358632c86991a81 0x358e2d981a91091 0x19d45c64d659aae 0x23d42898d678b66)) (q (w 0x355c6b2862f0342 0x143428e834e9acb 0x35946b187e6869f 0x166c4504d579aae) (w 0x22342cd88869acb 0x2c9c3578b690612 0x1aac5324b278c5e 0x220451388170f66))))) (q (q (q (q (w 0x282a532c19f0316 0x282e293852b0a5a 0x2c9e6ab84db164d 0x135c4458309113d) (w 0x199c35d863b0c96 0x35a63578b688d77 0x35ae426884f0612 0x18bc6b58d63164d)) (q (w 0x14845cf4b279aae 0x25765af895c973f 0x316a6b5c5d30bf1 0x1f0440483a3052e) (w 0x62c0cf8197104a 0x355c45486b30fce 0x2c0a62dcb271122 0x359c4808d5789aa))) (q (q (w 0x35b628988630c5e 0x9026b7c4d511b1 0x23d2120c3db04fe 0x135447a4d6d9ada) (w 0x2c9c62d8d6c9ae3 0x29ae53587c6964f 0x316e03980e302c9 0x150c6b6c08d02f5)) (q (w 0x35d623380a29ae7 0xf7a6bbc08d02f6 0x2d7264cc3d91932 0x21ba6bcc38f0a72) (w 0x75a675cceb0086 0x35ee10a8bed048e 0x1bec6bec1a11151 0x14345864d7f964e)))) (q (q (q (w 0x9861308232961b 0x2c9c6bf86fb11e9 0x360669386769aff 0x222c6c1c1a11101) (w 0x1ab44be4d7f9afe 0x12d426a8d308d5b 0x18bc35688a90aa6 0x19341c789168d5b)) (q (w 0x144c317867712be 0x257e20b858c871f 0x2242356c6b10d59 0x2c9c6bf86ad09ae) (w 0x34c6357897c8d5b 0x32bc155897b17d9 0xc141d1855505e6 0x20922aac1ef0c8e))) (q (q (w 0x23d42aa897b8316 0x2a9a2aac62f1a62 0xa4c60183711956 0x191c18284d51a56) (w 0x12d42aa86b50a26 0xc746b445558c5e 0x1ab42aa88911807 0x322a2aacb270c5e)) (q (w 0x21d2356c50d0a3a 0x71c5164cab8342 0xfa44374d318aca 0x6fc4654d6987da) (w 0x44c6b482e7190e 0x125c6b54d7f8232 0x36163588367052a 0x14cc24e865509d9)))))) (q (q (q (q (q (w 0x195622483fc89db 0x190434e8545108d 0x68444548478cb2 0xa7614e82b89b0f) (w 0x15543e886fb0fcd 0x127c37f4555964e 0x36260cb8874964f 0x29a46c5cd3912d9)) (q (w 0x3442214d8d8b56 0x18bc2898d848887 0x65426b87c11012 0x363e26b88a89b0b) (w 0x3e409480551b0a 0x2f4c6c74d858aaa 0x3e46c286e50e3a 0xa5410b4d858aaa))) (q (q (w 0x110c3c18d9183e2 0xaec1a481af18b6 0x20044cd85210572 0x65438f881f0f76) (w 0xa6c5e981a10312 0x364e07c81290092 0x316c2218d910eb1 0xae415d8349035e)) (q (w 0xe4c5934d918a42 0x24bc6068a690976 0x2c9e07c82d90c06 0x205c59387131b21) (w 0x1ecc2958a270316 0x8042bd8d93113e 0x3e409480490536 0x4a4025804f00aa)))) (q (q (q (w 0x33944b64d9181f2 0x76444f852b0b56 0x24bc4a082df17a6 0x36146c886e50e3a) (w 0x33962aa829b01f2 0x211e4128847122d 0x18bc0c4851309ae 0x14846b04d859b1e)) (q (w 0x200447a881f11f2 0x18bc0c481950342 0xe143ea89169ac3 0x36146b04d8f9816) (w 0x20f26c8cce51ac3 0x342c2a48bdd184e 0x207c47c869916fa 0x205a41ec63b0342))) (q (q (w 0x289c0c585211a82 0x258444f88ad0cb2 0x199c6728d851b22 0x13846a849618c5e) (w 0x6844b08d931ade 0x33966b08555033a 0x1b9438e8bd31b1d 0x20f42aa80f919ca)) (q (w 0x2f4c41a83851b0a 0x1b944cd871d1816 0xa6c07c8ce50dce 0x25046c6483d8aaa) (w 0x339629580f9125e 0x20f64b0883d12ad 0x9342e18d450149 0x29bc33b839d0cb6))))) (q (q (q (q (w 0x170e28986b50482 0x258639387a30d09 0x19344128c0b0a72 0x90433b85c3070a) (w 0x170e28986b50c5e 0x1bfc0bc81330159 0xb7c293839d0116 0x5fc38e8b27104a)) (q (w 0x202412787130e32 0xdcc1b88aa7184e 0x15ec3e082910b86 0xa6c10082d90c06) (w 0x2b607c81290092 0x2b2099c31d16d1 0x4a4025804f00aa 0x18bc35a813301f2))) (q (q (w 0xe146138d02815b 0x1b944cd871d1816 0x144c14d80ad0dce 0x4cc6b7862f0d6a) (w 0x340a056c62f0d6a 0x231456a839d0d66 0xdcc2908c5b0886 0x62c40487c1104a)) (q (w 0x23d43178197033e 0x339437240ad815a 0x309e0cb88f48b87 0x2de44ae88090a26) (w 0x20f460180ad122e 0x21aa056c5550c5e 0x21ec60184d71956 0x35ba056c62f015a)))) (q (q (q (w 0x218c39286e91172 0x2f4c41a8846907b 0x20f4289829b0c5e 0x68447a484781f2) (w 0x211e45488471957 0x211a681c4db11a1 0x155416c83230ec6 0xd841464847815a)) (q (w 0xe1464c83dd06c3 0x144c35a883d1816 0x127c688483d8c5e 0x180c29583910976) (w 0xa6c16f81dd05b2 0x2094359835e83bb 0x65c0c587c11012 0xca441e88f5033e))) (q (q (w 0x211c2aa80ad05b2 0x302a688c4d7107b 0x904326838512c2 0x1fc41b985210cee) (w 0x4a402a81970f5a 0x1abc2e1852b01f2 0x25865af8d168b87 0x1abc42c85c310ce)) (q (w 0x2d7e6b188ec8b87 0x169629585a503b9 0x1c2268bcd631205 0x6c40d988fd1182) (w 0xae415d8a49065e 0x2df429384bf07fe 0x95c5af85a51a2e 0x302c16f838503b2))))))) (q (q (q (q (q (q (w 0x1c744978941132a 0x22e437386e51336 0x3e416c86030b86 0x155414d80ad0c5e) (w 0x95e688883d108e 0xe74043824d0139 0x90462d83cb0e9a 0x14841af8b9f0886)) (q (w 0x14c3fe881b06e6 0x62c02486af09b6 0x3e4029c129032e 0x25042d28c0c865f) (w 0x1b944cd871d125e 0x3e4295832f0dce 0x143428e8d24865f 0x136c46e895d1a16))) (q (q (w 0x302c1c286af0c76 0xcbc02986e50e3a 0x3e412b89fb1a06 0x20f42aa80ad0c5e) (w 0x2b1a029cd11108e 0x21ec16c857b0646 0x95e2aa80ad00a6 0x7641ff8a491a99)) (q (w 0x21d45058a69097e 0x22e4372892f09ae 0x95c1e184db10e2 0x2b4029887b1096) (w 0x14e2aa857b01f2 0x19643f5852b12e1 0x14c3f340ad8c9a 0x1b60368cfe84af)))) (q (q (q (w 0x17b2018c031097d 0x1bfc1ff85ad1446 0x40c0ec82590b1a 0x15ec5e98975157a) (w 0xe2c14d82d90c06 0xd4453542598b8e 0x266c15c832f8692 0x2dec3ef82590e3e)) (q (w 0x2b449486870b8e 0x18bc1c5852b0536 0x349c33c40ad8402 0x18bc15c83490cee) (w 0x2b43d1829b0dae 0x66c3e340ad8fa6 0x1f4c056852104b3 0x2b4191864a815b))) (q (q (w 0x1f7431d862f05b2 0x14c3e7825709ae 0x2b612b86ab0aaa 0x356a1a8c59b0fbd) (w 0x300c2d2c7cd09b6 0x358c3ef45ad8c5e 0x95c056862f1806 0x95c05685ad00a6)) (q (w 0x170469f40ad80a6 0xcbe317832e8b5b 0x17063178521192d 0x20d43e48a0904b2) (w 0xae432c87130e3a 0x1f3c14d87d3065e 0x2b43f586990cb2 0x95c2aa84d70fba))))) (q (q (q (q (w 0x1fac34c896100a6 0x14c3178257015a 0x7ac1b387f480a7 0x303c2c640ad83de) (w 0x32942f785e7042e 0x320439842578ac2 0x162c25985d1163e 0x185c30c865d0cb6)) (q (w 0x966289862f0c1e 0x329412b8cd5082d 0x2d6212bc561193e 0x2a8c2fc8119083e) (w 0x2bf413e85d31a0a 0x34ac0b4836706f6 0x14840f786470c5e 0x96626a8258865f))) (q (q (w 0x95c29e832f0e91 0x16e433b837b1986 0x18bc28982590ce6 0x22a212bc4b5104a) (w 0x135412b82598312 0x144c05688090a36 0x18bc02980c10176 0x2c7c259425791ea)) (q (w 0xcbe31786190cb6 0xfdc005800d07cd 0x624412437b87f6 0x341f584b2883f) (w 0x15560058007163e 0x330c30f81191a01 0x8a4323882f1a7a 0x135420f85d303ea)))) (q (q (q (w 0x12d444888a906ce 0xcb440485130c5e 0x95c47a80530182 0x170e13e8d7a84af) (w 0x12e212bcd7d04ad 0x2bba1f0c3e107c6 0x12fc4b688c108c2 0x95e6ac825687c7)) (q (w 0x139225cc55309c9 0x19ce2a985ef896a 0x95a343c18b102d 0xe6c12042579afa) (w 0xdcc0b28bf91256 0x2e7c33b86190966 0x224440483730a42 0x14c06080bb0c5e))) (q (q (w 0x90612b86b304ae 0x25b425d825b1251 0x90443d425787c6 0x196c2518a128483) (w 0x7ac2e143e38a42 0x1ac428d83671372 0x170e07c8acc8a37 0x209432d8cf11a51)) (q (w 0xd241c786770a46 0x359c48081b5056e 0x23d4358851b10c6 0x266c3aa87a30b86) (w 0x2f4c38f87250e4e 0x18bc40488a90a42 0x21ec07c829b0182 0x90416c8053064e)))))) (q (q (q (q (q (w 0x6d40d881a68483 0xc9e61d8b3e834f 0x196c25987d70816 0x352433b860f0c32) (w 0x148439f8b9f1302 0x1acc317880906e6 0x90402980bb0182 0x29a40188b268483)) (q (w 0x1fca018c92f01f2 0x90443d438f832e 0x148451388008483 0xff40018a288817) (w 0x16cc4fe8aa308ca 0x146e13e8cbb0b72 0xd9c4dc81690ba6 0x25f426d80ad0fea))) (q (q (w 0x2ec26b840b0d56 0x300c02980c10c76 0x3572056c2410c4a 0x340c6af8d630b36) (w 0x2b6056824109ae 0x102e3f882310ff9 0x2b431281a114c9 0x360460340ad8482)) (q (w 0x1fd462b85210a47 0x1abc3b183090d76 0x90431280ad0786 0x26aa056c0530182) (w 0xe2c5e98b8f0e42 0x250412b46bb8a56 0x7ac28d4257925e 0x136c31d89b902d2)))) (q (q (q (w 0x1aac29083670ba6 0x119419741698c4a 0xa0433b8b130bf2 0xc8c6b1873f06e6) (w 0x14841b385d302d2 0x1aac3b1863b1002 0xcbe31284db09ae 0x189460181690fed)) (q (w 0x8c611887f08a37 0x189429083730a45 0x358c20585238d56 0xcbc35d851b0646) (w 0x90405d876309b6 0x3e416c80530182 0x358c4d040ad815a 0x254c05d81691096))) (q (q (w 0xe3c056824100a6 0x2b412084d710ea 0x180c14d81a6815b 0x28242e041a785b2) (w 0x13542aa42418cb2 0x2bc45d685b90a76 0x62c414432f972e 0x146e0c587ec8817)) (q (w 0x22a2398c18b1029 0x1a6c5bc8241083e 0x30405689171012 0x84465473f80a6) (w 0x4643af8aa30052 0x290c26d811319d6 0x358c3c740298616 0x237425a802910ce))))) (q (q (q (q (w 0x304406852109b6 0x2b402980bb0e7e 0x1cfc26b88f90816 0x5a41914029815a) (w 0xa40b4c7630a46 0x30405688f9101a 0x14c05d873f09ae 0xb9631282e48053)) (q (w 0x176c291c54d07a5 0x304412086ac8e93 0x30450487490faa 0x90634c86590c4a) (w 0x227a28dc51b1001 0x1542356c81f0312 0x1ab23a4c42d0862 0x90428d8b7902d2))) (q (q (w 0x2ec26b802905ca 0xa639f80530182 0x1534120c51d0e55 0x2e5c59d8c110a92) (w 0x190432c869b0faa 0xa4056887f0c5e 0x144c34e832e8a37 0x18bc02980bb127e)) (q (w 0x2b443f86410cb2 0x62c43a40ad8052 0xa428d8813015a 0x9062868240815b) (w 0x14cc197c49d0975 0x1a763bf86c08a37 0x3fe36480ff1181 0x2dda009c0130d39)))) (q (q (q (w 0x2b43f346ad893e 0x424f84ba8d83 0x358c1a840018d3a 0x2b44ad86fb0f9a) (w 0x2b742ab44bb8d82 0x1c6438b876709da 0x54c0a781511842 0x76c16d414f8a56)) (q (w 0x1b240a741538726 0xa6c29582570206 0x308205fc0bf018a 0x1f7c05f871302a2) (w 0x1f4c4b58c031ac6 0x5a414d87c70336 0x1d8c4ad84bb0fa2 0x1f8c3e7877f0af6))) (q (q (w 0x1b0426b87dd0c5e 0x2b43f580530176 0x1f1c0cd87d2817f 0x1f7417281691576) (w 0x1b0402980bb09ae 0x27a029c0ad017e 0x1b3c57c40ad810e 0x3161cd8790817f)) (q (w 0x19e432e85bb1a45 0x18b45b5414f8cee 0x5a639a8c2082a3 0x2a9a172c29b1841) (w 0x12ee1ee83df04ca 0x24bc534857f097d 0x15fe2cc88d889db 0x53a360c5971201)))))))))) (q (q (q (q (q (q (w 0xbca0a7c62f0a42 0x2032310c6130c42 0x40425f4717832e 0x4044ee893c8e6b) (w 0x26fc0bd473f872a 0x1e460458d7702e6 0xa6c08089dd1069 0x20562cc884a8fab)) (q (w 0x20be3e0805511b1 0x33ea41ac19f0f6d 0x8ac1dd483d863a 0x175429143bb8452) (w 0x1f342cb87de8a47 0x17b630085ec908f 0x1c7449781dd1819 0x77637386e51336))) (q (q (w 0x2eda47ec3090c95 0x14845d049298c7e 0x12b4365493f8c5e 0x25c62d9883312bb) (w 0x2d4c632865b06f5 0xdec32d8b52932b 0x2dec5b785d1095a 0x77445c49a18b66)) (q (w 0x1f320eec0f90a56 0x165442d49b989be 0x210e42187f8937f 0x22fc4eec61112e1) (w 0x210e52b83131086 0x24b245fc53b172d 0x15345c8492d81be 0x265e553899693f7)))) (q (q (q (w 0x8ca4fec3ab174d 0x197465b8c811176 0x1cfa45dc5b30c2e 0x179c2b0473f8a72) (w 0x179e20c84788ac3 0x12ca45dc8bb1329 0x2bc07449958c26 0x282e51d8c0a9413)) (q (w 0x260442486171165 0x20ce2d98b531066 0x2c42424c59710a9 0xddc56048b38c02) (w 0x2e9c4fd8d2c86ef 0x53e1b9814e9447 0x201451dc1970fc1 0x29ae0cb87f494cb))) (q (q (w 0x26aa55dc1970f99 0xe540808939110a 0xdc41b68d3e910b 0x92400d49819302) (w 0x16cc4c0401b8142 0x15dc16584b29303 0xa0c11945778c5e 0x1ab6356869c9357)) (q (w 0x2212560c08d02f1 0x3ec07f48858a72 0x2c640b240fb9182 0x16409840ff8e5e) (w 0x2b1e1418bb48e5f 0x2b36340825b0b99 0x1ff256ec2830f21 0x5c34e4aef8336))))) (q (q (q (q (w 0x2bc607e8c428d3b 0x15ba57cc69b1981 0xfaa224c44d0892 0x6843f5444d800e) (w 0x28562518a149623 0x12fa589c11905f5 0x3ba07bc0f70812 0x22ec66540ef893e)) (q (w 0x34bc1be44098a26 0x1ac4204437d8baa 0x162c02284168813 0x7e4589449f8b12) (w 0x2c6611783769627 0x7bc17f86471845 0x1aac35988a8963f 0x235442488d2964f))) (q (q (w 0x2cee07c86ba9093 0x23ea59fc9bf10b9 0x2d7e2cc8b598b36 0x218a424c849167e) (w 0x16544804b3f9372 0x2df62ca87de96ef 0x3e42d38b8f16b9 0x6841a845a78a56)) (q (w 0x2cfe0d08b3e96bb 0x83c59f8b5d15dd 0x1aac42484df00a6 0x2cfe68e87dc95df) (w 0x137c029820f15de 0x2bbe58286ab1092 0x210c5aec4df00a5 0x21245828aef0d56)))) (q (q (q (w 0x1a12421cb0509ae 0xada577c6570722 0x1bf40dc86db0696 0x40c0db81e50dfe) (w 0x1b5c16d8abd05ba 0x28020dbc29b0e4e 0x8b411941b98d4e 0x197c3308afd0b12)) (q (w 0x173c5ad84390c2e 0x2a1a1a5c3a50d4e 0x174455446ff81ce 0x250e4a18b4a957b) (w 0x243a4d0c6ab1341 0x294c20b490f83b6 0x163c17b85d1098a 0x3b416f4a538b16))) (q (q (w 0xa6c05e80c3121e 0x162402281fa81db 0x18545364b058b16 0xd741464a6d8c1e) (w 0x2ac452e8aa1171f 0xef613683bc9543 0x2e860ce81890f51 0x2e8440b81870f65)) (q (w 0x16ec1b88678976b 0x2ede3028c2a8b77 0x1e2a603c4d90fcd 0x21223c5c23905fa) (w 0x1e2e3c5805309aa 0xf62424c6b50472 0xbf41b681cb0736 0x144c5a942fd95be)))))) (q (q (q (q (w 0x16b2424c6b51092 0x185c30382390ce2 0x2e3428986b505fa 0x8e43c588490a26) (w 0x165446c42398d6a 0x132426b88e685fb 0x91447f42398472 0x136411c45ad8ae2)) (q (w 0x19c62878a148473 0x2aa23c5c4c50831 0xdc41ce48498c76 0x2fdc0228afa86e3) (w 0x2aa61ab8c8c942b 0x28b2000c6ad0001 0x29d2356c1cd14fa 0xaac1464a7597ae))) (q (q (w 0x48256fc86107ba 0xc2c4654bd7815e 0x2fb41448c869197 0x282e14d8a0a981f) (w 0x215a611c5c50be9 0x2e743654c2b85de 0x1d2a5cec6270aea 0x16cc0a84c3b8b2e)) (q (w 0x310e223850482a3 0x315e32c869b14e5 0x31961ec899907bd 0x13f42818b2b0965) (w 0x221448b4b2b8c6e 0x2d9631b8b64991b 0x2a2a4d3c10f134d 0x1ae42fc4a8b81be)))) (w 0x2dae3198b6a992f 0x64fc59911b9 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,6936816843471500443858233213370372),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,702641815212294172),(9,1033125766064871907334),(13,62871669742819887648219278),(20,76473081297118850762317849),(21,59243416400319521383055493),(24,8376949633909195151582347344945156),(35,59847953106111429574983815),(38,1121527164602957921),(41,1139537711398584407),(54,62871780477327526306504849),(62,1157563659410440256),(74,113260906021007),(83,67704494910301063121977368),(84,10404368998033204142103),(85,37783433354953239219109968),(86,7674561686727914750087),(91,345768760463617649278324521429855204778139),(95,33551602663459632861003820),(98,8523265057949247438998),(100,8191345248066774179987),(106,6789108968389319204997),(107,6789217066326187810969),(118,540419908405385789073630399235132445892629),(119,1540282755445891091),(120,11437553313092724842521),(122,208924121587772),(123,12618036868861837647879),(125,983027757818548728225922801668),(127,4949472510447221340058818767462548),(130,38388006895683748747452445),(138,1117010915759415428),(141,74357461301979076927676551),(146,7896021713497137275014),(153,9445854496202427998377),(155,389329884951174371177438964367626783047694),(163,1008912431551160473),(167,1153060605781074077),(168,139103724937380),(169,11437553313092724973609),(180,250083535267882063511752671273),(181,66497967581804913314947220),(182,67405731727066671241920652),(211,421967749017621098016838501415330152333316),(212,1121526065091354845),(213,140204444541154),(214,1130537661654139028),(219,4828255632155160073100154185134072239816556584),(220,77078319231427828094730412),(221,51177306242105847302383458256748167174),(225,15033639008),(238,21103644608690191010825628886476464148),(242,10847144907794660253702),(257,1072075721353374567144484126761),(263,140754468380829),(272,1071983720276615343),(275,307041168638461097597651427356),(278,9445804942310728138925),(280,1026913084486787100),(281,12483674284),(283,589385676195812714953657517110199597547526),(284,139103321989303),(288,1139532215585505332),(297,115464222261428487545389103),(299,8376949633909195151592244694401028),(300,136352327000089),(304,105015844151468),(322,9335065917328412975263),(326,12953534641),(334,1387141674538803220),(337,9408654724793481027741),(343,1121499673590669476),(346,11363464595622852853780),(352,1026938368556605481),(358,846777897163456660),(363,9445872482560236757140),(365,1396149973036736550),(370,11363649245956488470569),(373,1589839396126556220),(375,15301525545),(376,855785096552431766),(380,828761848849604741),(382,136352864460901),(394,86871888756833),(396,101715093651496),(403,586852495510456504837333033108),(407,1540282755714834454),(409,126035017979635242799349786),(412,9298023808193998979227),(417,140754199961781),(418,9076897086833086128283),(421,1148553160413421751),(423,1139532215585407016),(424,1026904282823467032),(429,9408947485158948462749),(431,9445602261633114284177),(432,139101174472881),(434,139100905971886),(435,9445872510600199127197),(440,1139516821416157343),(443,1153060607593193646),(445,125908712800453),(446,5192928284427059079938650437746844),(449,1135011022027219100),(451,14905541226988472623148),(454,1261083213888143380),(455,810733701343641625),(460,2555893127108827505275501581492254),(461,106115691372716),(462,106115691282591),(463,140200686117036),(477,864796144030818462),(478,9372022455321329352886),(479,5152348602382944499075917903282326),(484,38388006895667805359087654),(489,1148557009912447198),(496,188022797295683),(497,1139532766213562525),(498,30226798351064124178899015),(499,108311694327940),(500,109411205955716),(501,116008275722372),(502,124804368744580),(504,9335151505515361181897),(506,1031448572972146821),(510,1026932878649892996),(516,139103590686889),(517,1144001175227211801),(523,963883583378350214),(524,1035945575462789254),(527,136350045577241),(528,75264709141078651300274302),(530,9076838540036319576233),(531,139100570427549),(533,15053020595190753755202),(535,112709740839044),(537,9408965514403885097150),(538,113809252466820),(540,9445881521099197178046),(541,120406322233476),(542,9445881518349948297423),(545,990895282786115731),(546,1387141674270367780),(548,1099004218328096973),(550,8043730788922128744582),(552,1153060606586691772),(554,923346238124040346),(555,1153045214564819101),(559,140204444541112),(577,136354073288905),(578,65893984345899656180539525),(582,11474446839726003904543),(589,1121496924677243028),(591,74357719596934553090506952),(595,74357940935341591244529842),(596,7932901679850289528979),(604,1117010368755073121),(605,9445872482560236716199),(616,15237433991081509568537),(629,9445877009802451091630),(630,15237474527328594223126),(632,1144052860663341242),(634,7674552683927042113669),(642,262472305979671133941301526556),(653,1540300897656692758),(657,1148557009912193183),(666,1540281106178498585),(677,1040449725315408017),(682,604183656060532898428089860244),(688,9445809456357461180636),(689,9408839381174900383916),(697,129757741613220),(699,5192923327529778987905855465693365),(700,421971238626495623837783361260723659489286),(703,136352864460841),(706,7674638263315883761806),(710,130857387475110),(712,140204444524728),(721,9408866404422468894877),(722,1121488676393361432),(723,38387195238940657437827097),(724,15237474523479968129046),(725,103367843486942513972305945),(726,73753182891143742128193677),(728,1639370194458083372),(733,1153060607593291949),(736,1153060609606402205),(737,945889557857517472536567668761),(738,1135037413527748780),(740,14093884496543895789647),(741,4686022490505305563183),(742,1648378493358686254),(751,72241841050086835198615702),(753,1144045712428351662),(755,4827783005190447967763901656973446),(758,12618144956902162350131),(759,1117015866313211991),(769,1491011),(773,56826302738945650591973523),(784,950363987329343654),(810,1026935627428962436),(818,1144052860663316666),(824,140202430685341),(825,1117002668952002647),(826,73753182900152591254454440),(828,1153060608667254972),(830,12618009843414641926166),(835,864777996383813657),(837,1157563659545428159),(841,1153061708313116862),(842,8486322015906839584791),(846,1365185175439622160390),(852,9408852908468268966047),(854,1031425481885515909),(861,38386973832963681350492182),(864,136354743509033),(865,38388006895662306659917849),(866,32947139744644019507281964),(867,756690505815097369),(868,1787965337157812228),(869,1121526064957112516),(870,1823994134176776196),(871,1842030525603495980),(872,15385147558008749203476),(873,1153060606788083888),(874,314467903397401870129397424169),(875,3547445),(876,1139536614974398628),(877,1769972931565568044),(878,631418941572030871145016451222),(880,3350805),(881,628940642424331266672783704206),(884,3514649),(885,3547417),(886,3219739),(888,3350811),(889,3514655),(890,3318049),(891,130857387319462),(892,8265145769249180598430),(893,139104932520105),(895,1031425481885761669),(896,3350823),(897,3481897),(898,58337533764408135539343493),(899,14499618272979467206722),(900,1783483730447679532),(901,14794766178158820032578),(902,1819512527466643500),(903,9408668240540568223894),(906,8117414164280441471109),(907,1144000075715584025),(909,8449437548707872874653),(910,3383607),(912,3137847),(915,3547447),(916,14942340130748496445506),(917,981897982156111924),(919,6789090952341408063623),(920,819742000110026777),(921,38385793119740276307787798),(922,12617996332615760011295),(924,3547457),(925,9408668240540769550486),(927,4685864846376405737503),(928,7748447747163028619411),(929,129661795582611912733114394),(930,1878068121400131634),(931,14610298737421724516418),(932,1008928926440464542),(933,1026900988382969956),(934,900800198816596040),(935,5152341179578412069757485218709652),(937,936843839980814476),(938,3514711),(940,864771401797632064),(941,1134987379439861884),(942,1031427681043259561),(943,1143994578694602878),(945,139104932913336),(946,2810167),(947,3514721),(948,963850593599782998),(949,819735405523927094),(951,100615985537171),(955,1035908187637710950),(958,140204578291884),(959,548888),(960,684627416702812184),(961,1008886589873487968),(962,7010591510957722427527),(963,38387896201690914952200230),(964,657604719426961424),(965,1035937878813892742),(967,1144039658133987369),(968,42207532655818064223487422192606650504),(969,3121461),(972,9002857885867424587923),(973,3137889),(981,1121500773102297223),(986,604183654732200676539210301577),(997,1148557008569901247),(1002,28412966809700322802835487),(1003,136354073264332),(1010,1387199398966370324),(1015,140204444229813),(1020,1153058410314866869),(1021,1116993323170717828),(1031,1148524020469325969),(1034,810740298816233524),(1036,711649014467035166),(1045,1148554809681100897),(1046,1148544913740587177),(1047,1117002668414541833),(1048,9445872502352050094257),(1049,77380587629368027217887400),(1050,900799096821448729),(1051,9335178524913699397813),(1052,15053034108739421585474),(1053,77078282130749907755303060),(1054,9445854497301805408425),(1055,140203236368577),(1056,828761849185288349),(1057,1139536063473451095),(1058,140200686059701),(1059,1026913084218597400),(1060,1121527164602982598),(1065,1040455772025577638),(1072,609136019573626447386241253544),(1078,1117003217700716560),(1079,1040455772025577641),(1089,1148557009710604447),(1090,69824827285535),(1100,1153052361860325581),(1107,12987079838376689066064),(1112,1148541615004549255),(1113,12618036865012607639574),(1114,68915560930593840873668740),(1115,1099008066954502340),(1116,84628017435285879810891796),(1117,9445872514449094181033),(1118,8486403092793753395252),(1119,9445881521098727366875),(1120,983027757818548728225922727940),(1122,136349240836228),(1123,9187347846801680384148),(1124,73751264213560905203613829),(1125,9187518980837935972488),(1126,1071983720276615337),(1138,981902380337037398),(1145,115759333124481663594061846),(1147,138555176222816),(1150,9445854497302812041399),(1151,73753182891143742128226472),(1154,15385134050510213890067),(1159,2150098843603716459575852614696964),(1161,1076487319165960318),(1165,12618036868861838114889),(1166,1711498158918287420),(1167,9076653869361651949718),(1168,6936804533563372576901),(1169,1720444885033271358),(1170,14093884498192558907423),(1171,779213455781740692),(1172,136905774383158),(1173,108313439240333),(1174,9002880406064584867993),(1175,3383639),(1176,14093884498192760234015),(1177,3416445),(1178,633901773896676367116755476661),(1179,66498963570875804693971084),(1180,12655038443398636167190),(1181,1540282755446104086),(1182,11437373172956055117855),(1183,1153060609606557853),(1184,3383679),(1185,14130768977492395434037),(1186,38388006873161902319960095),(1187,6936791010669057171596),(1188,11363464594523139842073),(1189,12618009843414641926169),(1190,101715093749800),(1191,1148541614937571473),(1192,136901277843508),(1193,12080185396),(1194,136902083149888),(1195,12885491776),(1196,1253448),(1197,589848),(1198,1121526064957112541),(1199,71939609626716073085943942),(1200,9445881522748867272897),(1201,274854729019115366590001463342),(1202,9445881510652762488991),(1203,1400652473018236964),(1204,9408668240540568117398),(1205,101709120864280),(1206,115465033918161135642271766),(1207,1646657),(1208,1139547610292175032),(1209,631424382439402580109776068756),(1210,11437553318590417379366),(1211,84122639171612),(1212,1112492474403037332),(1213,136350045839385),(1214,1153058410180567209),(1215,136905774579798),(1216,77380587606841782139625640),(1217,262470492037476332793191841836),(1218,77076068480927015890034836),(1219,1711437685778513980),(1220,1098981675520925843),(1221,109413554888838),(1222,609136323133382041685091147919),(1223,139104932503709),(1224,1148524020201029791),(1225,3449175),(1226,1112523263144657044),(1227,9445872510600199282862),(1228,105015844151461),(1229,3416373),(1230,6789226074075533926550),(1231,140200551833772),(1232,1139547610426417249),(1233,1153058410314768553),(1234,1153060608801546448),(1235,9408663735840825090183),(1236,1153027620231119017),(1237,102266461061265),(1238,869295894495019144),(1239,9445872482560236716189),(1240,37783433305389451108917273),(1241,1391681012522254396),(1242,14020097521897922011165),(1243,6567757048903082606739),(1244,136900472274968),(1245,11437553318590417354790),(1246,869298094524981415),(1247,1026913080930017320),(1248,628941247698974383220349649038),(1249,125909249630372),(1250,130855843790957),(1251,37783433305389451108974621),(1252,711652310518341656),(1253,1153027619828457629),(1254,3449161),(1255,9445881522749001547998),(1256,1855551774141546588),(1257,1153027619290603581),(1258,9445881489759491457199),(1259,140753461969069),(1260,833265998501306502),(1261,139654687866976),(1262,1139547611500159160),(1263,77078282274886538522902686),(1264,1711436585125765173),(1265,9445868003702574022860),(1266,140754200477880),(1267,864783493941755929),(1268,963875879883816985),(1269,28412966863738020437475350),(1270,28412966809694825110355993),(1271,136901412061238),(1272,9408947493956987871391),(1273,1153052360383717552),(1274,8523260544995784310824),(1275,9445602261634255151261),(1276,69217054412140212074381445),(1277,1153061706232357023),(1278,1153061706232504479),(1279,136901412175926),(1280,9445868003702573760684),(1281,9408839379524156366998),(1282,9408965508355497320620),(1283,1540278906014556182),(1284,6641530511650326749316),(1285,26296424243129542303227924),(1286,8117414171977157157004),(1287,106115557138606),(1288,103915996954781),(1289,75566055071195379098968221),(1290,140203236565127),(1291,1391626030229389320),(1292,9445602263833815474321),(1293,9002839869819446468756),(1294,1139547611432755369),(1295,1121500773102297238),(1296,1148544913941913775),(1297,1153061706232332447),(1298,864776896872185881),(1299,105563586043929),(1300,136903023714438),(1301,139654687866966),(1302,125909249327237),(1303,8117553784115361456276),(1304,12986944728738600427593),(1305,6494042135699504857224),(1306,1148524020133961878),(1307,140753461944496),(1308,113260906135695),(1309,1035911484024823837),(1310,103367843513964111937658905),(1311,9445602264933327085713),(1312,9445881489759759958161),(1313,9187518997881305768086),(1314,936844940431990920),(1315,628942455813101224312129699972),(1316,1121523316177813670),(1317,963857191877664901),(1318,8117414164280441471121),(1319,106115557081245),(1320,544749234625593171526932471956),(1321,609136323133318982494751965350),(1322,16443146292),(1323,1139547607808778304),(1324,995397782700515474),(1325,1153027620231119023),(1326,1153027620096901279),(1327,4990042272347147856988088550359193),(1328,9445602261634590695569),(1329,9445602263833815277713),(1330,1035913686403563617),(1331,1153027620096901303),(1332,15237433991081509568534),(1333,819740900598399001),(1334,9113547359708362563741),(1335,1153060608667295932),(1336,8117414171977157157012),(1337,1153060609606852796),(1338,609136321583715909211664752775),(1339,9445881518900173889726),(1340,77380661366797577248817318),(1341,1022420481855627428),(1342,1022418282630906004),(1343,8523224525002509566087),(1344,67102135271649454511538321),(1345,7674750854955969683591),(1346,828761849185206425),(1347,8449437547608159715461),(1348,9076626847213997645974),(1349,846777897163571353),(1350,8523251547150365376687),(1351,8523251547150365401238),(1352,963870386419851397),(1353,1013406682913538184),(1354,8117414159882394960005),(1355,77380661420849021799112913),(1356,1148518522441425049),(1357,71939277558301698171330705),(1358,1148553160883183793),(1359,792725353370058887),(1360,1153027619828441247),(1361,124809335308436),(1362,1099004218328064201),(1363,139101174472878),(1364,11363757328498919055401),(1365,1720444885033402430),(1366,9408663735841026416790),(1367,860283745827127432),(1368,1153027619828441261),(1369,77380661402821424854696095),(1370,125355601207437),(1371,9002857885867424759941),(1372,106115355779217),(1373,756688306791841821),(1374,1108012517295775942),(1375,1396161518378606614),(1376,8191286718314182819985),(1377,7674777876553733906572),(1378,1026918033095172228),(1379,1062976519612522641),(1380,1117015317564457119),(1381,981897982156210240),(1382,945896811412547758550583722047),(1383,1720444885033402462),(1384,7674750854955835465861),(1385,1148524020469465247),(1386,6383334645262242160775),(1387,614081131044552415654418989201),(1388,9002880406064719110292),(1389,1153061707843240112),(1390,5152286701149666038393783142457480),(1391,5192905994554511962464472683364520),(1392,54709649410832983379918876),(1393,1153061707843354814),(1394,1098999269787467924),(1395,108312969494662),(1396,74357461157846294518423702),(1397,1117016417612955807),(1398,9297974246605583335548),(1399,1720444882952609847),(1400,14647106643980540108804),(1401,932341890560434316),(1402,9408708772937214402710),(1403,269902968788186869195566759980),(1404,77078356151934276554973341),(1405,140203236565158),(1406,127008761110703),(1407,9408947493957323702462),(1408,6493970066010503446663),(1409,136352864444457),(1410,74357719596934550942761128),(1411,76473561164703735578198173),(1412,1148553159809441964),(1413,106115154485405),(1414,139104865722574),(1415,1153027620231151761),(1416,1143997876692328513),(1417,74357461157846294518292615),(1418,932332543772033160),(1419,8117513258868225253510),(1420,1153060607593242805),(1421,1108012515215138985),(1422,1026920775497990185),(1423,1040435979809628329),(1424,1144024264971427881),(1425,3456759802610970293228846808983953707041439748),(1426,77380661402830224773333190),(1427,17249050688),(1428,77078245480477032680317118),(1429,63475837468670134038831197),(1430,4949472500775113761823840569344148),(1431,936844939492442252),(1432,74357461319984127709347974),(1433,1035953271506206761),(1434,8117490733720443977873),(1435,140754603188429),(1436,936844940431990924),(1437,38386973832963681350492185),(1438,1144031963700273247),(1439,1008892088639291457),(1440,12101960372664677203976),(1441,2576128490155799620174094440783916),(1442,7084310912915574169664),(1443,936845489248256133),(1444,1148554809681158351),(1445,14020088513050138124341),(1446,981886983952621719),(1447,136900472651816),(1448,633899053297005844492358942888),(1449,1153060609606852828),(1450,139101174431927),(1451,66797837569700770466988063),(1452,1035953265466482729),(1453,140203236270257),(1454,1139547610426015831),(1455,126459138613289),(1456,7010550965365929853073),(1457,136349911621663),(1458,990912327699570836),(1459,1099004218327867565),(1460,1153058410180960440),(1461,129757876101284),(1462,140204444647608),(1463,1121526065091354820),(1464,6457112614357020278920),(1465,139104933036216),(1466,12618036868861838041110),(1467,136354743509065),(1468,140204712665245),(1469,1121527164602982497),(1470,1026904284836995096),(1471,9408961008052458684599),(1472,1035925232349929606),(1473,8449437547608159789189),(1474,12617964804669589348377),(1475,1139534413736353961),(1476,75566940623003906559590578),(1477,136350046322785),(1478,1139536614907412668),(1479,106115557138609),(1480,1153061707238989983),(1481,16643702808),(1482,1153045214564941969),(1483,1153061709118496990),(1484,9445881514501254799550),(1485,1153061707440578750),(1486,75264081897717705106325636),(1487,1153060608667033757),(1488,86871082803225),(1489,16710811672),(1490,9445881514501254660255),(1491,1153061706232479903),(1492,1139548160517439645),(1493,704536),(1494,140204712960220),(1495,8523224525002509721750),(1496,7674768869354344947848),(1497,115457101809195093984813111),(1498,105563720646681),(1499,1103486374659940518),(1500,1153052360249286825),(1501,136905774579814),(1502,14093884498192558989367),(1503,139103590695076),(1504,1387141674270367764),(1505,130855843766437),(1506,7121289990348714901663),(1507,1153045214564843677),(1508,8117436686676624883860),(1509,9408870922864898834484),(1510,1099005318040944804),(1511,9408852908469007302810),(1512,1153061706366836926),(1513,11437553318590417379350),(1514,93696436884977388666396697),(1515,7895918115861831000198),(1516,11363757335096190189604),(1517,9002898418264071094436),(1518,1008926177124515936),(1519,923334691171475592),(1520,8449437548707872800916),(1521,9445602261634255274141),(1522,98967322140813),(1523,1099004218327802020),(1524,9408663734191356371094),(1525,1099004218327728277),(1526,828759099802173573),(1527,9408654726441876037777),(1528,8301958157414907936913),(1529,571992983282154449124866752681),(1530,8523251547150365376681),(1531,140203236565190),(1532,1067474069576982676),(1533,140203236311206),(1534,124809201172684),(1535,887308094182588581),(1536,9076622342514455814294),(1537,9335174031760170688681),(1538,86871619936321),(1539,16644841496),(1540,981897982155882520),(1541,11437373172956055117849),(1542,15237433991081979469849),(1543,57732997112669319889936517),(1544,77380587633871626241040558),(1545,14020088513049064284205),(1546,1108016365720846471),(1547,74357719596934551949320338),(1548,38388006882169101775986713),(1549,100617462030469),(1550,6789217063577542893701),(1551,1013406682913554568),(1552,11363649245956354228265),(1553,76171108312835801694470316),(1554,1139536614974202029),(1555,136354474467353),(1556,124826276812127629019258942),(1557,125358688239702),(1558,11474446838077608960055),(1559,9076653868811761819798),(1560,14093884498193632993367),(1561,8191340761509711290518),(1562,4990064567660894311008860789604486),(1563,75264155684703896891342982),(1564,262474118076930293647676858374),(1565,8412372896833289904169),(1566,9445804952208077619345),(1567,846763051944411229),(1568,1031445275041407124),(1569,269902968640626434001976442908),(1570,440756830163169145189180882972),(1571,1148541614802854033),(1572,1148548761964495038),(1573,1148544913673478303),(1574,9076838540037124972679),(1575,628947897897719350262158770324),(1576,9408663735840623763606),(1577,123315119627687931564097602),(1578,9408695262138332397718),(1579,140204712960188),(1580,139103590449316),(1581,990895282651799685),(1582,1711436585126035507),(1583,7121289988698641997972),(1584,1035923583082487951),(1585,1153061709118496958),(1586,9445602263833949700261),(1587,1040432131384615062),(1588,1135026966690889852),(1589,1035947774888738918),(1590,1148524020670898357),(1591,9371815288088531288092),(1592,1099004218327802025),(1593,140200551743647),(1594,702640711069302809),(1595,828755251309977736),(1596,1040457421158785193),(1597,8117414155483945795731),(1598,684626312559845400),(1599,6494042131301458346120),(1600,12483698857),(1601,783720903834050715),(1602,76472675441731484377055377),(1603,105015642783903),(1604,9408843892471847182400),(1605,981897982155915292),(1606,1144050650632871967),(1607,6678405983748827086872),(1608,9408848406517640323168),(1609,69823362190029475353534614),(1610,10847144917140509089798),(1611,1121527163059183792),(1612,77380587606836832525320376),(1613,8523220020303169265814),(1614,8264965591174996852832),(1615,1144024264971444265),(1616,11363685274753373192237),(1617,1153045214564942031),(1619,1013416031379972253),(1620,67102135280663800726134934),(1621,136354474762265),(1622,1153027620231151802),(1623,1116993323573371012),(1624,9445746397716005118097),(1625,1121530462734835881),(1626,837770697103425669),(1628,1116980129031184516),(1629,1108012517094187174),(1630,1117016417478754461),(1631,1117016417277452433),(1633,1139534415548506271),(1634,1148554259388268703),(1635,136349106315289),(1636,1116984526607818884),(1637,1139548160047980764),(1638,628940642424331268322051145870),(1639,73751411801025943365296276),(1640,73751264213558706180432020),(1641,9482747976646218530880),(1643,1013431426018943123),(1644,14093884496541143916583),(1645,1117023562760503398),(1646,1148554260462125260),(1647,125907840344228),(1648,1148554259522642124),(1649,139101174423705),(1650,124830113842983000930181145),(1651,136349106053145),(1652,9150301219222755262596),(1653,616563963369094323335022846103),(1654,135805055565988),(1655,74356280539203979342659716),(1657,314474552489432276284576596023),(1658,8523220018653901873302),(1659,1153058409173934249),(1660,8117553768172308562060),(1661,1153058410315161784),(1662,69823804916390844010201257),(1663,7674777876553733906568),(1665,136904230830152),(1666,8523220015354763010198),(1667,591805162288193768964094099480),(1668,963883583378350223),(1669,9445881522749001294014),(1670,1121523316176773159),(1671,1121502422502916148),(1673,85772108308545),(1674,1139547607807819828),(1676,633900865099139614818897748125),(1677,837764099362381959),(1678,1008892084880941081),(1679,136354743263273),(1680,9076838540037124710535),(1682,981897982156275784),(1684,77380403053827703516528799),(1688,127008962322565),(1689,614084758006532751171282772116),(1690,140753327480999),(1691,73753182891143742128267432),(1692,127001042673703),(1693,75264155684706096182706273),(1694,8523224525002106986646),(1697,9150274191577006022788),(1699,65894058146376852752597022),(1701,15034032224),(1703,136902620217416),(1705,1026943866785833001),(1706,136901278040116),(1707,136354542166057),(1709,900803495136141336),(1714,1026926273056210985),(1716,8523220013704153186436),(1717,1153048512159940783),(1718,8191286718314182787217),(1719,16644841544),(1720,16644644960),(1721,8301967182756440096913),(1722,8228180198764080906376),(1724,115465033918148489311936534),(1726,136352327540761),(1727,69822513563232643100893320),(1729,864791190523265049),(1731,1008906376451637273),(1732,1008905276067389465),(1733,7748727289401961281181636551303190)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2730340,get4 s2730340 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2730340 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22b2652c5951205 0x136c5904cb78d72 0x219a660c9171643 0x31bc4564cd58b36) (w 0x245c4ed81a1032e 0x1ae45314c6f8fd6 0x67c45687c50626 0x1fac26b88f90342)) (q (w 0x1fac26b88f90816 0x10462088abc99e3 0x8a411e824709d5 0x137c6378cf09a03) (w 0x242a637c91710fe 0x34465b78cf18b32 0x12c40ea81cf048e 0x136c46e82b1004e))) (q (q (w 0x344446e41d590ce 0x102a688c24709b6 0x242c0268913027a 0x20343f588f9193e) (w 0x58c3f588ad032a 0x3444256856b07ee 0xac40e78243048a 0x65440681d509ae)) (q (w 0x219c3f584db115a 0x16d469d8cf082c7 0x12cc55184a30d96 0x102e1fd88dd0c52) (w 0x6243e28b151051 0x143c28f80070346 0x65440688f90816 0x58c00f80230fd6)))) (q (q (q (w 0x136c45681d509ae 0x136c46e878f10ce 0x11ac04e402390ce 0x244c2f94163814a) (w 0x1ae4123823d1a02 0x74438b850f0a3e 0x1fac26b88f90562 0x65c3f540238046)) (q (w 0xc2435c8cfa8817 0x244c5bd456b8c7e 0x143c28f871799e2 0x23e4011840b101a) (w 0x219c26d88dd09ae 0x12cc25187168047 0x136c46e88670c52 0x90c12281648e2f))) (q (q (w 0x1c5e47c871717fe 0x2a8c3c7c5b50add 0x1c5e314871707ee 0x7445ffc24302c9) (w 0x102c4068717156a 0x75426b88f90562 0x271a011c9170046 0x137c01141d18c9a)) (q (w 0x137c48b4023922e 0x1f1418e835e83ab 0x65c0cf88ad101a 0xe721afc9db0342) (w 0x298c14883dd0486 0x32dc1af87ea8487 0x8e48b802303aa 0x245c01181a113b5))))) (q (q (q (q (w 0x8e63781d50fd6 0x20a426b818b11f1 0x8c0ea89170fd6 0x7566908b308047) (w 0x147c2878163000d 0x147c287800686bf 0x2bc059815a8817 0x3041ac82be8e2f)) (q (w 0x13ce279814a8f8b 0x592487c34d121d 0x2f3219cc15d0672 0x97c02349c78c4e) (w 0x11e04389c10f22 0x15945dd84211091 0x276e3528ada8843 0x13bc233844b0e55))) (q (q (w 0x1cae13780968897 0x21e25e6cb5d10f1 0x254c26f80530b2a 0x21dc266887310fa) (w 0x29ca5e5cbcb18df 0x90468587cb06fa 0x196431c8bcb0a42 0x906637887d0d32)) (q (w 0xc743e785a710d5 0x21da1bec2010632 0x2dcc30889710b2a 0x21f44a88b5d10f2) (w 0x2f3440a89508d33 0xdf443c47cb90fa 0x1f2c1858b5d10d2 0x90443f887d0d32)))) (q (q (q (w 0xdf624986d28483 0x90612084cd10e5 0x355234cc59910f1 0x18fc32542418482) (w 0x1cd2369c8691a1e 0x1e7c4398993117a 0x4cc32589310c7a 0x14c629882410da6)) (q (w 0x155a369c62916d9 0x2954325473585d6 0x1f2e43d86a30c72 0x205631c8a770099) (w 0x325a434ca4f07b5 0x173c5ad8617152e 0x21c42cc88790356 0x212c351863909c2))) (q (q (w 0x21c643d87cb063a 0x154412684f702c1 0x2b4c2f9844b08ce 0x15940dc8c970b46) (w 0x6ac2e7882b16b6 0x21d435182410cce 0x21e42cc89508373 0xc7442588710372)) (q (w 0x21ec266887b0f96 0x112e4ea8be28373 0x6e43f984d71b11 0x6e643d84df0f9e) (w 0x1f3c40989f7071d 0x106c31484df0a62 0x21fc18e829312a6 0xe3e43d86b90372)))))) (q (q (q (q (q (w 0x212c35c8b690d31 0x14c643d8629071e 0x293c1b785d31401 0x1a6647989228aa3) (w 0x15443e5c5d316f5 0x1a641c283db149e 0x65c3d787f3052e 0x3e42cc8879033e)) (q (w 0x1f3c29585311a1e 0x199c26684df10e6 0x1ae412081b910fe 0x6e61c7884b10f6) (w 0x293a120c13d02f1 0xe3e4fb8a5d0502 0x1a620dcc1b912a5 0x2da2298c52b01f2))) (q (q (w 0x1144ec47af8c4e 0x3552022c5890b16 0x20c20dcc87b0372 0x25da3f9c281154e) (w 0x19142084813829a 0xdec2da88b68823 0x1cae23b872a9063 0x212e5fb8a15082d)) (q (w 0x1fca438c38b0d05 0x22c00d47f38d66 0x1fc22d401b84fe 0x1a16566868490e7) (w 0x2cda43bc0590159 0x11f42ab48798d36 0x1a9c2f1452f8a5e 0x12ca43ec5f50bf6)))) (q (q (q (w 0x18cc1f984a501a2 0xa5c35e8c3c90ff 0x23ce2878a12917b 0x12a24a8c50f19f1) (w 0x293c1ea41438286 0x254e04380a08953 0x9fc55c8a4f1419 0x18cc1fd8ae492e3)) (q (w 0x27563538ae292ef 0x1a44608826d139d 0x130c34b49cf8cb2 0xc843f444c18982) (w 0x8fc13044c390ca 0x2540b9423f866a 0xaac09d82fb012b 0x10b42328c2284c3))) (q (q (w 0x210413e8b1b17e6 0x136c266804d0c3e 0x256a19ac63b062e 0x17c45a49d98b2a) (w 0x268c3048c370006 0x138c269863b16d2 0x105c2368b2889a7 0xfe403b845a89c7)) (q (w 0x191c2078c4c80ef 0xb441748740881f 0x9b417d4741854a 0x88632381f50442) (w 0x45c0068aa5082d 0x214c2c582fb08de 0x188c1a086630012 0x191c2b282a5094a))))) (q (q (q (q (w 0x34c3a048b58c6a 0x188c1a2833b116a 0xa942b28647094a 0x34c16a47418c6a) (w 0x72c2b8824b116b 0xa942b281f50466 0x2f9a4fbc7410c6a 0x88417b82330592)) (q (w 0x1d0431a82a5015e 0x2836323856513ee 0x72c2b8824b05a9 0x196c0064a138c6a) (w 0x13c458b43f187e2 0x2d420b862307e2 0x8cc5108221022e 0x162c2378a0d1426))) (q (q (w 0x243a089f710a6 0x18d415285650c8e 0xfc631a8b668443 0x128c1bd878f0015) (w 0x10c17d83410c46 0x18d41528587082e 0x159457e83f10466 0x23121a0c5d10c8e)) (q (w 0xf9a237c1f9039a 0x11ba278c575145a 0x7e427885e50686 0x18d411083410b1e) (w 0x2b9c2b786470aca 0xd042c781f909e2 0x191c11086350aca 0xfa40e684f08683)))) (q (q (q (w 0x15942c5858903f2 0x11be32382210c6a 0x161e2f283431189 0x103c1fa83f30ade) (w 0x18d42b2846f0682 0x161c2c443418442 0x73457383e90ade 0x191c2b2822109e2)) (q (w 0x105462642218c6a 0x15941a082210c8e 0xd063238b128443 0x29fa1f4c1890fd9) (w 0x1c3c3a743f5821e 0x15ba207c2a51436 0x266220ac63306f6 0x374462446f8556))) (q (q (w 0x10c42a740cd819a 0x42c39740dd885a 0x13c63198b888217 0x161e16e8c9505bd) (w 0x96e491825b159d 0x1c3e28385110fad 0x300a397c13b02f1 0x1a9c4fe46258c4a)) (q (w 0x1d3e2a28c908e83 0x10823c5c0430f15 0x18dc4c444218af6 0x1c16115870490a7) (w 0x1ab2496c6371259 0x189c3c746ad81ce 0x23ce25188f28f1f 0x265a34fc69f12c1))))))) (q (q (q (q (q (q (w 0x189c41949618d66 0x53e359814e9067 0x27e21a5c6430695 0x168405f498981c6) (w 0x25ce31a8972817f 0x2a824c0c6b31301 0xf8446049978d7a 0x18b631689349183)) (q (w 0x3ea49ac22917e5 0x15dc33c40fb87c2 0x3fe07280fe87c3 0xce22bbc64714a5) (w 0x22fa33ccbe517fe 0x1b245fc6a50cbe 0x97c2c5406d852a 0x1df632086170efa))) (q (q (w 0x1dec21585330d09 0x1ae43fc49f798a6 0x16f62de845a93f3 0x317a4a4c3591291) (w 0x166446849fd81b6 0xfec4e384db11de 0x104c55e4a0d839a 0x18ec2b2878f0016)) (q (w 0x288618489ca9427 0x8ca529c497165d 0x295630f82ab18e2 0x2fd2539c5491865) (w 0x292c0918d7f0616 0x16644844005800a 0x24242cc88da8247 0xa9417f88c894ef)))) (q (q (q (w 0x4f428584fa9193 0x29fe2c1896c89f7 0x209a54bc6b912f9 0x147c0ae4aa18316) (w 0x7bc67e85769573 0x105e20b8b30959b 0x2b8e35c831f14b9 0x205635085cf1029)) (q (w 0x1a4632f85490d21 0x245256dc6a715b5 0x11642e24ae789be 0x14ac12d424d849a) (w 0x29563198a5488b3 0xb72589c52b1831 0x281e38e892f140e 0x17ca4d5c28f1355))) (q (q (w 0x2d244254b178b6e 0x2cbe6758a429653 0x135c43a81a10f9d 0x6e626f81b910d6) (w 0x21ea3a9c0790ea5 0x110433441b98372 0x32b2220c5010aae 0x125454147cf8d66)) (q (w 0xdc0ff486b852e 0x198c638842490eb 0xd1a43dc5650c0e 0x113c0424a838cc6) (w 0x8a413f8aaf0146 0xf645c783dc810b 0x1ac44d2427f8d72 0x6e41888844889f))))) (q (q (q (q (w 0x2abe2a08ca2934b 0x24fa507ca0f0371 0x17e259bc62f035a 0x1f3c472826d090e) (w 0x2c642dc865b0502 0x144c537883706ee 0x6e22dcc1b906da 0x34c57647cf86da)) (q (w 0x23962b283f0906f 0x195c15083910665 0x29ec5f582cc8caf 0x12bc64c4a6f8c6e) (w 0xb5e1b6863705ae 0x22c0bc81551671 0x293c4b88c7e86db 0x28be2878a2e94f7))) (q (q (w 0x293a576c4df0fbd 0x293a0aac15516c2 0x20c45654b19874e 0x20ec0dc4b498c66) (w 0x135c0c588d09077 0x2ac413f839d1036 0x136c3ec83130d72 0x160e2c185aa84ff)) (q (w 0x9fe26f827f0371 0x2ac630686071a31 0x2b7c1d181851035 0x2d545b487fd0706) (w 0x18fc5108a6712fa 0x299e35c82b10612 0xe741d385b709d5 0x133446743cb8796)))) (q (q (q (w 0x20d6587883489d7 0x110457b4adf8d72 0x101c24e866b1552 0x27ac3c687130ec2) (w 0x14ac07c8a6913da 0x235c45784cd119e 0x101e0ef864f0536 0xd2452e83cb15bd)) (q (w 0x1b0c469881b080e 0x1ae446a81df0b2e 0x9fc3148a67110e 0x101e33f84db10aa) (w 0x1542361c3851069 0x14c44674551879e 0x1b0c457c4cd10ab 0x199c35c85670aa2))) (q (q (w 0xa6c32789b10ffa 0x235e2f48d368d87 0x235c1ed8385115d 0x2dec2b285d3149e) (w 0x101c5b486c311a6 0xac432789b10ffa 0x299c443829b0d72 0x101e26d827f0c52)) (q (w 0x3492361c5cf0841 0xe7c2198bd10cbe 0x17cc2fc8a370b6e 0x22be31c86b9153a) (w 0x293c3fec1970ff9 0xeac0c5881a93d7 0x175c4f5883515bf 0x237435c88d3115e)))))) (q (q (q (q (q (w 0x1ae42d183da906b 0x1edc14b8adf0ace 0x20d43fe88dd033e 0x2152203c4db080e) (w 0x192c46e83850c7a 0xc741498b6d07ba 0x299c44386b9080e 0x9fe13f84db0c52)) (q (w 0xa4c1ef83730ff9 0x3492203c6b9063a 0x14742f985fb08d2 0x26043f985b30a1a) (w 0x101c27586b91086 0x136c314827f11b6 0x2aa43c98c1284ff 0x9fe13f895a880f))) (q (q (w 0x9fc2d1c4db1a9d 0x18f6307893e84ff 0x3c23dbc59711a5 0x136c275448d891a) (w 0x13ee29e84fa8ffb 0x20d607887211249 0x2afa000c0170001 0x306c0dc40178e4e)) (q (w 0x5dc23a817290ab 0x241614f8904915f 0xbc2492c1e7176d 0x6e24f5c037006a) (w 0x18cc5724a679616 0x7cc0448270957f 0xa345278a708113 0x2b9c3f441f38502)))) (q (q (q (w 0x27f60e489fc94e3 0x1342f284b10d95 0x1ebc2b286b71116 0x73c18e8d8295bf) (w 0x271c12382c9004e 0x135c258888b16de 0x222a096c12d0fa2 0x2d564d08b0b89ae)) (q (w 0x20f25aec0450bf1 0x2f6241ec63b0d72 0x21ec27881b90532 0x1b5c25581af038a) (w 0x1e8c3658571082a 0x225461885d10bca 0x2d5444986270c76 0x1594585804d0b8e))) (q (q (w 0x20f444084cd1112 0x30c214cc64908be 0x6ac44a864f1286 0x6e444988810b5e) (w 0x264c2f682b690f7 0x30c43d1879f0dae 0x17b436188948bdb 0x6bc1058a4907fe)) (q (w 0x6e41a9887b0ae2 0x220414c87af1346 0x18ec2668889107a 0x171c5aa88930c4e) (w 0xa662b28b0b009a 0x1b0a43dc4df0645 0x13f433c49438cfe 0x179456f866d0ae2))))) (q (q (q (q (w 0xa64313888106a6 0x24cc4da87f50c9e 0x1342e38c310f3a 0x250c44a81b90aca) (w 0x19245858b551126 0x16b42588bfe95bf 0x16bc365857111fe 0x189c336866b09fa)) (q (w 0x1ae456f45ad8fea 0x11ec2d78b5091ff 0x1d9c32788a70cd2 0x30c43ce89330f42) (w 0x8ca56fc8950b8e 0x5940af8079067e 0x174c0cf87b1161e 0x1f441a48adf09fa))) (q (q (w 0xa64313831f0b5a 0x24cc4da87f50c9e 0x1342e38c310f3a 0x250c44a81b90aca) (w 0x23fc3d7812d1616 0x1ebc43d8b551126 0x4b64ff829911fe 0xa6626f81a10fa1)) (q (w 0x18ec4fc8b0b1102 0x6843f4412d825a 0x16b652a8acc863f 0x16b218fc4df063d) (w 0x2bf41858cf70bd6 0x12c433c45ad8aca 0x16bc27e86cb0ae2 0x24cc3e38b4b0cda)))) (q (q (q (w 0x193c618879d0336 0xf0c31384df0fd6 0x6845d181b906a6 0x6ac02685c70b5a) (w 0xc7e110831f0aca 0x6ee15c80bd0375 0xc7a2f5c4df0fd1 0x8ca18fc12d1342)) (q (w 0x5940af8079068a 0x189c62d8b9d0962 0xd2448e86748f63 0x67c28787b30f62) (w 0x1e740cb89330fee 0x18ec266889d1862 0x2d2425185c70c4e 0x22ac327804d0ba2))) (q (q (w 0x15940d588ad1342 0x88457e84df0fa6 0xc7c2b2804d0b5a 0x1f4a026c12d0ad6) (w 0x17fc5a5431f89be 0x19d626b88de8bff 0x1aac2d9895d1065 0x19e440047b18aca)) (q (w 0x227c2b28571032a 0x7e405c83e68cf3 0x8cc68282ab068a 0x16dc33c41f995fa) (w 0x12ac1fd8c9d03f2 0x189c31d84b1095a 0x1f742b28189103e 0x15ac26f87b1113e)))))))) (q (q (q (q (q (q (q (w 0x102a0fcc4d70442 0x6743dd8339162a 0x9c00f81951002 0x271c5ce85b717ca) (w 0x62440f81f916de 0x137c26b889f0fba 0x1ec42b2856b0442 0x2332026c04d025a)) (q (w 0x136096804d0b5a 0x187c43784c5165d 0xc2c31d82f305e2 0x1a8c099412d83de) (w 0x131626f87d083f3 0x2a322d6c5ff0571 0xe8454645ff876a 0x19e6279815a8743))) (q (q (w 0x134476859b1a05 0x207c6078c9c8d47 0x4b426f87dd0312 0x13345218d030836) (w 0x1a8c42c830b03de 0x183456647b19116 0x227c54b82930c12 0x1a8c42c830b0f62)) (q (w 0x1fc0b646a39116 0x13ec00384570a32 0x1464285800682db 0x173c30b84388f63) (w 0x28440b244398356 0x1a8e26b86a290df 0x4ca43dc04d1639 0x2134466c6b90c52)))) (q (q (q (w 0x174c19a487b90f6 0x334447fc229066b 0xa64351491d81ca 0xa664f7887b1102) (w 0x21ee2c6820d146d 0xa24465800503ad 0x2ebc021840d0846 0x18342c78acd0aee)) (q (w 0x7bc4be84d30c12 0xd0c026863b0616 0xb0442b40058532 0x8a41418a0083af) (w 0xb062cd87cc8507 0xc3402687df000a 0x256c14c862916d2 0x103626d88d2861b))) (q (q (w 0xc34211c1a112ad 0xa643148b690612 0x6846b244d38d46 0xc24186804d09a6) (w 0x1a8c14c862916d2 0xc3400289e689a7 0xa643148b690612 0x240a002c4d30d46)) (q (w 0x1ae46b243099642 0x291a186c04d000a 0x2d1458d81131082 0x31dc1ff821517da) (w 0x1ecc3fb84bf052a 0x1e7c0cf81971326 0xbb4075852b1246 0x4b4521889d070a))))) (q (q (q (q (w 0x1a84026863b099a 0x1a8c20d86ab1156 0xc34427830b13ea 0x255414c80050d72) (w 0x1ae418f80050d72 0x166c42b42ed800a 0x13426681d6861b 0x303c6b444d389d6)) (q (w 0x20740898119025a 0xa640f7830b1486 0xbb43518191099a 0x68435144d389a6) (w 0x32d43c044eb85da 0x1f240898119075a 0x7bc521812d09be 0x64425a82990616))) (q (q (w 0x13ac35184d305da 0x13426f835089a7 0xd4627584d31372 0xd44269c4df0fb1) (w 0x136c17686a30342 0xbb4026830885db 0x1ba026c0050d42 0xa5401a8c871496)) (q (w 0x232c649812d0512 0x8c26d84cd042a 0x219c0f784df0c92 0x1435082ed009a) (w 0x18ec4fc40058532 0x4b60f58cba809b 0xa6623985590a9d 0x22d2176c24b0b89)))) (q (q (q (w 0x137c58843098552 0x11ce47c88ad06a3 0x11ca197c529065d 0x2dec500447389ae) (w 0xf6a275c2290ba6 0x198c311833d066e 0x1ae431d84eb0466 0xfdc2db891311ae)) (q (w 0x240c2b284210ae2 0x23e425588670b36 0x137c02984d70266 0x8c31d89f90d72) (w 0x11cc26d88dd0c52 0x17942b8433d9456 0x18a40998cd48843 0x271c48184db11ba))) (q (q (w 0x23e219ec023067a 0x11ca1a8c4d706a2 0x68447c433d867a 0xcf41a88cb688e7) (w 0xa5451b8c88867b 0x117c32485cf1056 0x67c3d9818b102e 0xeec5004351867a)) (q (w 0xe6415c4529852a 0x1c9438c8c0b05be 0x5921ccc29b01f2 0x2f022acc51f0102) (w 0x6841a8457186a6 0xd4431481f886a3 0x320451b4351867a 0x15242a683b11812)))))) (q (q (q (q (q (w 0x20544b58321180a 0x1a842e7845f1056 0x194439a43b18402 0x714537457789fe) (w 0x18a435c8b688b8b 0x66c48e87c68c93 0x159c32487d316e6 0x18a426b87dd0c76)) (q (w 0x2dec0e284208c93 0x19243ef84218aca 0x18a426b87dd16d2 0xf1412881b68c93) (w 0xbc07e8739046e 0x2ecc1e486bb0f46 0x1ae419e87d30716 0x14c14d87e90762))) (q (q (w 0x135c3ee86490372 0x15ec2668b690fb6 0x80400282d90c06 0x2017c6290fc6) (w 0x2f4c15b82b90206 0x1e7c39386d71326 0x2ecc0c881050f46 0xcf4295838b0003)) (q (w 0xd4c002829b0762 0x8044b583170372 0x8de28f8c08836f 0x2eaa0dbc1b71745) (w 0x8040db84c300a6 0x1f720dbc321062e 0x6de19081b709ae 0x6dc1a984df005d)))) (q (q (q (w 0x7ac30f8cba84a3 0x1f1c0728cd105a2 0x137c017834906aa 0x18ec12881b90c56) (w 0x1aac3f4402f836e 0x6dc31484df16d2 0x1ae43e9402f805e 0xbc31484df16d2)) (q (w 0x235c022402f836e 0x137c3ee40458aca 0x176c5cc41b789ae 0x80e14d820284a3) (w 0x87c13a81690b61 0x118c39489630ee2 0x2ef434184e9088e 0x1e8c4c380f50cd6))) (q (q (w 0x180c32782030f2e 0x5a61a9829b05b2 0xb643018357121d 0x29046368a3e8407) (w 0x1abc3fc8052843f 0x293c0af42758c76 0x24cc4da87c7016e 0x30c4442879d0f92)) (q (w 0xcf425684b10956 0x2ca45ce85d30372 0xc13a87e913f2 0x15945bd85c7186a) (w 0xbc00282d90c76 0x12d420d84df0fa6 0xb0213ac629036e 0x137c13a87df005e))))) (q (q (q (q (w 0x9d426687da84eb 0x169213ac95b09be 0x20c460442c1805e 0x39444287c9145e) (w 0x1f1c50885d10c4e 0x15940d5833d0336 0x2dec2e98275000a 0xe2c0b481b9036e)) (q (w 0x1f7c2b281ab067a 0x15ec3e687db0582 0x9d4333802f000a 0x5a61c581688583) (w 0x20aa160c4df0581 0x37c0dc43218a92 0xb0626682c081bf 0x1fa20b4c66702d1))) (q (q (w 0xc8c2b282c10c5a 0xbc00282d90f5e 0x341a1d8c2750786 0x2dec1d8865b0cba) (w 0x1ebc1918c25036e 0xf0c017800505b2 0x159416087e904ea 0x2dbc16284508763)) (q (w 0xc8c1d885bf0db2 0xbc00282d90f5e 0xb043f482750786 0xb0c33d42758aca) (w 0x196c28684a309e2 0x1fa435582748587 0x9d626f82c10fbe 0xbc13a8d5b0f99)))) (q (q (q (w 0x5e2017c4db09be 0x227a13ac08b0772 0xdec50942c19a3a 0xb0401743b18ba2) (w 0xb846868b848583 0x1e8c3cf87271326 0xbc07c838b10e2 0x5c3d143b9800a)) (q (w 0x3e41c588710772 0x5e3278005005e 0x39450881711659 0x6540c48801103e) (w 0x185c30f8283172e 0x1b0c0d585cf0872 0x1eec0dc862b0cfe 0x135c017889f033a))) (q (q (w 0x2f744d58af282e3 0x2cb428f8ab50276 0xa0c50880ff05aa 0x185c30f856511e6) (w 0x122c514428381ca 0xa0c5ae8c150b12 0xb6431d81951002 0x6e43158b6909b6)) (q (w 0x221440f819d0f76 0x133446f8171067a 0x135c002802f113e 0x5e00b8d528507) (w 0x306429382830b8e 0x136c4688171067a 0xbc26688df113e 0x135c42c8667000a))))))) (q (q (q (q (q (q (w 0x1c42328a4482e3 0x212460a8b05082e 0x166c4768565141a 0x6743dd80170b8e) (w 0x1a8419e8885103e 0xb6431d885902e2 0x136c46881b9024e 0xbc26688df113e)) (q (w 0x2f6a00bc4d7000a 0x31e40e28425066e 0x5c62b288e50b8a 0x135c0dc8a110581) (w 0xb060728d1c8507 0x227c0968283199e 0x18ac26b8317005e 0x17d2096c63b0372))) (q (q (w 0x24d4216846505da 0xa0c58d827d0ba6 0x4b430f82c105a2 0x199c00b831702e2) (w 0x136c0dc862b0c76 0x135c01784cd113e 0x16cc0d48832802f 0x1d8c35583171086)) (q (w 0x136c0dc801711ee 0x5e26b84cd11be 0x5c026c04d0371 0x4b626688de802f) (w 0x28ba0d4c3ff14f1 0x30d42e983b11422 0x166c450856516f6 0x39400282d90c76)))) (q (q (q (w 0x12d40c58817109e 0x5c0d081b90836 0xcd2141c04d005e 0xc5c668822902e2) (w 0x263c072862b0c76 0xa0c0b8c1b9002e 0xa9c1a28a828507 0xec450882330946)) (q (w 0x23945bd8c350ba6 0x18ec2668c2b0aca 0x6e4315800505b2 0xa0e141841b002e) (w 0xc5c31d8b7311fd 0xb0600b82830372 0x18ac16080e519a1 0xb0614181b9062e))) (q (q (w 0x268c00b862b0841 0xa0c160863b0372 0xb0607281b88507 0x32243d98bef146d) (w 0x6840c5819f102e 0x6e4350882b0b9e 0xbb6026802f002e 0x129c56584550f1d)) (q (w 0xef450882a7067e 0x15945bd84110ba6 0x22ac29882ef113a 0x18ec0d0884f14ae) (w 0xe1400b81b90c56 0xcf400282d9005e 0xcde005844c866b 0xa0c0b882ed0669))))) (q (q (q (q (w 0xbc0268a27009a 0x68400b404d802e 0x13413f8957005e 0xac401487fc802f) (w 0x1360178127002e 0xac4014862503ad 0xbc0268127002e 0x5c158802913d2)) (q (w 0xa433a802f024e 0x5c01781270562 0x135c0d088de809b 0xc698841682e3) (w 0x268446f41d78aca 0xac4014804d09ae 0xa60178127002e 0x13639286e90251))) (q (q (w 0x20d2014c4cd0051 0xa0e46f881f0a72 0xbb63278c2d17a5 0xba19ac27f1135) (w 0x135c096433f832e 0x1ae41c7412d867e 0xee6594833c868b 0x135c46f81a1005d)) (q (w 0x12341dc43bd899a 0x23a40028017103a 0xbc26b88df0052 0x22721dcc4cd09b6) (w 0xf2626683bd107a 0x2e742588a2f0761 0x30d400185d3149e 0xb6431d83b90792)))) (q (q (q (w 0x136c00b82b1000a 0x2dec2b2812d0ffe 0xef444e84d711be 0xc7429443b1899a) (w 0x278c42b84670932 0x1416c87490b36 0x238426d88cf0052 0x20ac2e7845f0762)) (q (w 0x133426b88df102a 0x2ee45fe43b98d42 0xeac2a68c730646 0x205435083b90642) (w 0x6ac22f85cf1056 0xbc093800505b2 0x135c46f80170562 0xc741864321899a))) (q (q (w 0x20740d0889d068a 0x5c190833d091a 0x1ffc01488e9000a 0xbc26b88df025a) (w 0xec447084db119e 0x1e4c5e0412d899a 0x135c44f430d8cd6 0x30450b89488643)) (q (w 0x3041ac830c8763 0xc8c1d58aa0861b 0x19fc22f881506a2 0x5c158812705b2) (w 0xa401788f7000a 0x1e45798c688773 0x2c3c517839d0ab2 0x1f0c14b84eb149e)))))) (q (q (q (q (q (w 0x3044058aa1033e 0x4cc43281dd0176 0xcf435d88ab0d72 0x236c48886290772) (w 0x136c014801711ee 0x14017812d01f2 0x1142cd87bc8267 0xac458783db1562)) (q (w 0x1f2c52743b98402 0x5c16c83b90aa2 0x279413f8029000a 0x1d9446043b98c76) (w 0xb64301870901da 0xee2076c0c301f2 0x22e407688070d72 0x5c0cf833f04fe))) (q (q (w 0xee60178005025a 0x226c45280ed1171 0x1b943898aa90772 0x1426d80170536) (w 0x3394099802f025a 0xe441c2852b1626 0x4cc09685310726 0x161a1dcc005005e)) (q (w 0x13c02588c10eca 0x11744af404b81f2 0x30c44fb81d90b8e 0xb420287a113da) (w 0x1c2446086c90eaa 0xb64301857b0d9e 0xe4c1c880f9096a 0x193c3c684410a62)))) (q (q (q (w 0x2f467287610a56 0x3284335402d8186 0x12c09443bd86ae 0x14ac07c857b005a) (w 0x1b6c37e87090dca 0x33943c68713077a 0xe441c9829b0c9e 0x229444d802d8a62)) (q (w 0x217c016404b9626 0xee4025827f119a 0x136c0178005002e 0x23c2025c133025a) (w 0x111c4c343b989ae 0x95449989631696 0xbb438f85330a6e 0xd4c3998bd51832))) (q (q (w 0x3e416c8603113e 0x263452743c98c9e 0xe7405b83db02f2 0x1145b585b70956) (w 0x6bc47689c70aca 0xac416c82b705ca 0x5c01480050536 0x136c35c89e50c52)) (q (w 0x216409684b50c76 0x105e19e804b119a 0xe9c5ee85d11609 0x15941ed839d0ab2) (w 0x166c10388ed04e6 0xd241598203145e 0x2ec42c805705b2 0x5ca103c0c3017a))))) (q (q (q (q (w 0x29240ea8b31007a 0x16dc1ff80b7073a 0x2dac2b284bf0956 0x6bc4768527138e) (w 0x81c15b82e5082e 0x1c0c37487550252 0x1c7c39187251336 0x18ec01482b105b2)) (q (w 0xec440086290d72 0x3e4466885900ae 0xee426b83c90536 0xbc00b812d0266) (w 0xcf4025857b000a 0x11465d8868816f 0xe140ec8d530aca 0x200405b8c0b05be))) (q (q (w 0x279442c80570762 0x18a41e486b9119a 0xac416c857b09ae 0x1407c80170536) (w 0xcf402583b9005e 0x353c096863b0266 0x11619e84db0096 0xb41de80ed03b9)) (q (w 0xe441c9878d0e26 0x12342988ce51046 0xa0c327829b0a56 0x12d426d802f002e) (w 0x4cc19e8005025a 0x226a016c4d7008a 0xb413f88d11626 0x136c017800509ae)))) (q (q (q (w 0xb619e8133025a 0x1be427b81610461 0x17cc2338bfd049a 0xeac1e385f9146e) (w 0x20543508323153a 0x6ac22f85cf1056 0x154c19f83511652 0xac409382d90c76)) (q (w 0x136c0148005002e 0x4b4016867f096a 0x1d3c1dd4045805e 0x7e4106887b1402) (w 0x2ca4022802905b2 0x173c22f84db096a 0x12fc1ff8bfb0c12 0xe1460587250eaa))) (q (q (w 0x2e5c29380170872 0x3e435081ab0c2e 0xb4017812d000a 0x12641268a9e808b) (w 0x28dc2f9855b08ce 0xc8c0fd8b5b0bf2 0xffc5fd8265008a 0x302c3928755097e)) (q (w 0x10e45cb83850a4e 0x117c2e786a10c2e 0x49c16c8b290356 0x136c01480170562) (w 0xb400280f9096a 0x353a014c02f025a 0x9fc22f832306a2 0x136c016867f0052))))))))) (q (q (q (q (q (q (q (q (w 0xbc09380170562 0x6e2002c00505b2 0x65463a4017862e 0xb64d58b468053) (w 0x2d3a017c36b0371 0x149c1ad4045896a 0x12e4a584bf1022 0x10cc045808f13bd)) (q (w 0x293c58485d704e2 0xe140ec8b0f06de 0x1ae414d8c0b05be 0x2de14b80f90c72) (w 0x2dc0dc8313043d 0x1d5c393819f0f5a 0x100c31c86b90096 0x3e413f800510ba))) (q (q (w 0x2164363885910ae 0x15ac4df404b89ae 0x1442e804b109a 0x11602289b904fe) (w 0x1992025c3130371 0x137c55d40b78676 0x4b62ca885c81db 0x2162099c27f000a)) (q (w 0xd3a076c7f101da 0x1fcc2fd85f308d2 0x4cc42d88330b66 0x6ea099c6b910ca) (w 0xef458781e30692 0x6e43d6829b13da 0x1b5c4998313033e 0x1d5c3a883450796)))) (q (q (q (w 0x22143e685ab1022 0x2d3c26f852b0806 0x214442d856b109a 0x9fc35c800510ba) (w 0x216402288670c9e 0x9fa022c13301da 0x135c0028045025a 0x3b614b8bb0808b)) (q (w 0x6e2096cb2b0371 0x15346b64133956e 0x13c06181288357 0x6b630381ac809f) (w 0x6ee1ee836107b1 0x28bc4a8836f0105 0x2d1c03841dd8862 0x25442aa41e38146))) (q (q (w 0x1cc572897707f2 0x135c43141f98816 0x26e402289e6840f 0x83650f81b8808b) (w 0x2e9a10fc2a90371 0x39443742318d42 0x9ce319883081cb 0x16ea141c3b70d21)) (q (w 0xc440dc42a98d66 0xade1ba81b88567 0x6e20e4c1c90371 0xb3c0dc41bd837a) (w 0xb4e16981b8859f 0x6e217cc2f90371 0xb440dc4311923e 0xc0e18181b885a3))))) (q (q (q (q (w 0x6e2189c35d0371 0xb540dc431786d2 0xb3616681b885ab 0x6e219dc9470371) (w 0xac4074433d9242 0xcfe31b81b881d3 0x6e2070c0e10371 0x32c0dc40cf819e)) (q (w 0x34e06981b88197 0x6e206dc0db0371 0x39c0dc42c7858e 0xb2616481b881cf) (w 0x6e21a7c62b0371 0x18d40dc43518c62 0xc3e18781b886b7 0x6e217fc2ff0371))) (q (q (w 0xa940dc43018602 0xa9e15381b8854b 0x6e21aec3630371 0x72c0dc41c5838a) (w 0x7360e681b88397 0xca2196c2b10659 0xac419143298562 0xc9615883248647)) (q (w 0xdfa0e7c2b1039d 0xb140dc43618562 0xb2e16581b8858b 0x6e21b1c3790371) (w 0x28440dc42af855e 0xdae24d81b886d3 0x6e21a1c3430371 0x2a640dc4375946a)))) (q (q (q (w 0xdfe50d81b886f3 0x6e21b2c3650371 0x2a240dc43b98e76 0xf2654381b88777) (w 0xe0a1e5ca7d0371 0x4940dc43838562 0x105e3da81b8824b 0x6e2210cad90371)) (q (w 0x29840dc44259082 0x10e63d581b88867 0x6e21dfc3bf0371 0x21140dc444d965a) (w 0x117e38d81b888a3 0x6e2231c8c70371 0x2e0c0dc44699792 0x126e60e81b88933))) (q (q (w 0x6e2255ca850371 0x2fbc0dc44b197c2 0x51e0a381b88987 0x6e2107c20f0371) (w 0x1fbc0dc44e99316 0x13c660081b889d7 0x6e2294cc2f0371 0x31440dc454d955a)) (q (w 0x156662781b88aab 0x6e22adca8f0371 0x323c0dc45638ac6 0x169663381b88b0f) (w 0x6e22d8cc9b0371 0x182c0dc42a38546 0x16fe3ae81b88b77 0x6e22e2cb870371)))))) (q (q (q (q (q (w 0x26140dc460b94a2 0x18ae57081b88c4b 0x6e2316c9790371 0x1e640dc40d781ae) (w 0x109e21381b88c63 0x6e231ac9730371 0x2c7c0dc4637925a 0xf861f081b88c77)) (q (w 0x6e207fc0ff0371 0x1ab40dc437786ee 0x19464cb81b88c93 0x2822029c2b100a5) (w 0x317c0dc465d8562 0x1a8e54581b88d07 0x6e2158c2b10671 0x214c0dc4339934e))) (q (q (w 0x1abe5b281b88d5b 0x6e2110c2210371 0x27e40dc440f881e 0xfc61f881b88d87) (w 0x6e2363c6ff0371 0xb5c0dc46c99192 0x1b6653781b885af 0x6e2184c3090371)) (q (w 0x20dc0dc46f993fa 0x1bfe47281b88dfb 0x6e2161c2c30371 0x124c05240e581ca) (w 0x6c60d882be8373 0x9fa381c599119d 0xc7442b87098b32 0x238a38dc00511c6)))) (q (q (q (w 0x215c384c0050e12 0x13602682de8e47 0xb6c1c286b91351 0x1c7438488570e36) (w 0x90c3dc473b8e26 0x1cec0ec8193042a 0x215c38d86b90526 0x65c46f42438e12)) (q (w 0x90c4a488e9050a 0x1c2442b871b0536 0x5fc40e42438ffe 0x237a121c7ff0486) (w 0x24fc26b88e9091a 0x1ae4121838f103a 0x90e4bf860f0e36 0x351a142c64f1361))) (q (q (w 0xa8a384c00b000e 0x18ea39dc369149a 0xd7416a463b8c4a 0x6c5074749854e) (w 0x32bc6bc88248037 0x1d3e4a0892f01d6 0x16b64cd89330b59 0x24bc5348d8b097d)) (q (w 0x1854169475d9282 0x19e40b247638c0a 0x78e24b81e28cf3 0x239a3b2c6b30375) (w 0x29723b8c8e3000a 0x6ee35981bb06e2 0x1e3e47381271745 0x1b4a3c9c21f136d))))) (q (q (q (q (w 0x1e6644e88e70e36 0xcde25284a3066d 0x1eae2db81cb0ae5 0xc23d6c1f71975) (w 0x3e426885ab14fe 0xc64a0892f0a56 0x14923d7c61115fd 0xa8c5528347028a)) (q (w 0x183c3088233141e 0x18cc58485631722 0x1a9c1f987ab09aa 0xb242f483d6868f) (w 0x10a401f80a28593 0x67c3e0829700ba 0x135447a841b12b6 0x256c21184db07e6))) (q (q (w 0x136c26a88f50836 0x176211895a807f 0x135426d88f50836 0x10a60cb880887af) (w 0x149647a8309005e 0x67c1378b470f81 0x283c1e883cf0bf2 0x231432480e705aa)) (q (w 0x18cc01f83d70a4a 0x135447a841b12b6 0xfe4e1861f09b6 0x23d420d8cc712b5) (w 0xfc24a84d509b6 0x39e4cf868e807f 0x256a1e7c495198d 0x299c21443d78342)))) (q (q (q (w 0x106c4ad896f1152 0x149626d84d511ea 0xe7c6398c0512ad 0x256c1c28531122e) (w 0x310450782c88ac7 0x184c5c886930ade 0xd1c58486a70c22 0x14b42958825122e)) (q (w 0x158c33386330a4e 0x1eac2928891007e 0x23d426588e707e6 0x106c26e84db09aa) (w 0x7640ef8cda8593 0x77c26889d083bf 0xa6423685f50b5e 0x147c3eb808d02f2))) (q (q (w 0x110c09c864f025a 0x28bc56b8917094a 0xa5c587886b101e 0x67c0c587c1104a) (w 0x65c40482c1005e 0x256c4b788a90592 0xfc0e288630ac6 0xfcc3d585251122)) (q (w 0x135447a84cb11ce 0xf3c20d84dd09b6 0x256c26a84db11ea 0xb2c33d403f8836) (w 0x10a2096c6331882 0x187409681798a42 0x16cc62c856f0c2e 0xfcc319803f122a))))))) (q (q (q (q (q (q (w 0x135447a841b12b6 0x5e44ad403f89b6 0x136c26a88f50836 0xa042ec85f4825b) (w 0x120c3eb8423149e 0x309c404850f0a3e 0x23d420d895b0ad2 0x20920bcc4db09aa)) (q (w 0x67c0c587c11586 0x120c3eb8a4f0502 0xa66214850f02b2 0x18cc0bc8aa500ba) (w 0x135447a841b12b6 0xa6447a405d89b6 0x256c02e8cdf0846 0x136c26a88f50836))) (q (q (w 0x1a3c2778cdc80bb 0x5e61cf86a71612 0xe741ea876f0651 0x1f5c036829715ae) (w 0x62c28787c1104a 0x65c23d8809033e 0x245c327852b0156 0x16dc0d088a902f2)) (q (w 0x270c2b986170b5e 0x13741f98ced19be 0x135447a841b12b6 0x245427e84cb11ce) (w 0x17401f84db025a 0xa5c24281ce80bb 0x62c3e0882500da 0x20243eb8483033e)))) (q (q (q (w 0x2843e0406d832e 0x2f0c1228477033e 0x120c3eb806d047a 0x65c404850f0a3e) (w 0x135447a803f00ba 0xfe26d841b12b6 0x108a02ec42911e9 0x23d420d895b007e)) (q (w 0x209201fc4db09aa 0x21fc56b406d910a 0x20944048495052e 0x67c0c581970f82) (w 0x136c47a841b12b6 0x684454803f09aa 0x136c26a895b11ea 0x14ac4b6403f8836))) (q (q (w 0x2e6a055c941125e 0x72416a412d8d4a 0x72603d8b3882f3 0x8f6261807315e5) (w 0x2162122c51f1669 0x1164318207008a 0x81e03980e102c9 0x20240bf8cc31049)) (q (w 0x32c214cc4d70a26 0x53c41242c98a86 0x2de44738917110a 0xa6626b84c90532) (w 0xb2e46c8b7511cd 0xa6416ac4d70fcd 0xc6c022429989b2 0x135426b88d88637))))) (q (q (q (q (w 0x1f5c0028c6a868f 0x241c26c8052873f 0x145c284839e879f 0x102402289810b32) (w 0x16541e743f38c5e 0xfcc26b88e71202 0xa6614c83470992 0x13245c688430b71)) (q (w 0x1f3c26a86b50b8a 0x23d214cc5130532 0x119c27a43cf89b2 0x4f409c854f118a) (w 0x210a1f9c17302f6 0xb6a035c06900d6 0xe4c38e894119b2 0x18c409988c485b7))) (q (q (w 0x14a44ce860506d2 0x4ce17f8785054a 0xcf4364892506d1 0xbfc0998caf01c2) (w 0x18c02d88c48267 0x38c0fc4409808a 0x108e4ec87e083f3 0x252233c5bf0089)) (q (w 0xfc1774095915e 0x121600288e30e06 0x1ff2268c4af0ced 0x1447188e10b2a) (w 0x13bc45d8b5289df 0x121624280450d56 0x1214290819b0ffd 0x118a27ac4d711be)))) (q (q (q (w 0x185425782430f9e 0x1c6c37d8b731112 0x13d444e878f0fb6 0x1c8c44e4243890a) (w 0x1e3a121c24309ea 0x8740224463899e 0x121601782cc843b 0x12be304861f05a1)) (q (w 0xf7a0e2c1c50089 0xb4a140c6bd0502 0x142606584f5843e 0xb5a28bc3170df1) (w 0x122c3eb42d78d66 0x150e65c817a8a4b 0x12d400d802d01ba 0x22c189802f08c6))) (q (q (w 0x66440440dd941e 0x11ec39a4313805e 0x140c18987c101ba 0x2454404839d0c9e) (w 0xd243e7802f062e 0x245c231852b0aa6 0xdc2c7890681bb 0x240409889d90072)) (q (w 0x145c0e58cb9118a 0x18dc153828d178a 0x18b434181270d5a 0xb4201cc2b3095e) (w 0x20220e5c6070c36 0xe2189c50309be 0x40434c403995c6 0x223a28bc8871036)))))) (q (q (q (q (q (w 0x158e25f84030d32 0x145c2b185990d29 0x2cf4491879f1326 0x22144454517896a) (w 0x32ec28b4563903e 0xe141e089bd0ac6 0x114153828d07aa 0x51c31b85590046)) (q (w 0x12bc316812b067e 0xacc16b8ae7134a 0x4ae23186830072 0xf541c281d50a2d) (w 0x4942b1828d0086 0x8c2108045054e 0x4c419f81470c6e 0xb5c57380390256))) (q (q (w 0x12bc3168463096a 0xe64d286830566 0x496231856311f1 0x18da01cc4dd0071) (w 0xe435e8c65054e 0x1eea01cc2b30d06 0xc5440f88010302 0x49426f8b8a8257)) (q (w 0xe401782b30866 0x23d20a3c9a509b2 0xe7452d40dd81ba 0xe418b82b3141e) (w 0xbc26c81470256 0x19fc092412b8072 0x1a9c47c412589b2 0x49626c812b024a)))) (q (q (q (w 0x2e2a0a3c6a70255 0x4ac01c802f0d72 0x51c06e4125824a 0x137c092803909b2) (w 0x3ac33e8824824b 0x118c5bf837506f2 0x18d45bb412b8566 0x1f3c573864f122e)) (q (w 0x20920a3c1250072 0x4ac06e8181830a 0x51c336878d125e 0x49419f83491012) (w 0xbc3e78ae70626 0x241c23184030072 0xe450783a109be 0x256409282a50566))) (q (q (w 0xe626c84df11ea 0xe202fc05f0089 0x11ac04b403981be 0x8a41458705014a) (w 0x864022409780c2 0x4964d6804481bb 0x173c4258b5b13e5 0x33a2095c6a717ee)) (q (w 0x51e0bd8177010e 0xa9417981e706d1 0x18404e41d585fe 0x424133881900e6) (w 0x75452f82f3021e 0xadc1b4899f0772 0xc041bc8643054a 0x1ea418082a50d46))))) (q (q (q (q (w 0x19fc16c862b06f2 0x1cc00f8b708433 0xdac1bf87810546 0x83417985870226) (w 0xa941a783030872 0x105a145c3b70c86 0x79c12f809d067e 0x126403982a30116)) (q (w 0x44c2c3878105f2 0xa944b482f30232 0x282159c3b70c86 0x22c12f82d78926) (w 0xc4e03d851f01ca 0xbec53981ab1812 0xc561db8643054a 0x1cc04e806509c9))) (q (q (w 0xb1401543178116 0x13940b283f900ca 0x8f4039840b1812 0x44c2c387810ce2) (w 0xacc18a811d0232 0x30143d28d130516 0x66c0c881a30432 0xb543ee402b8aa6)) (q (w 0x13e450242198056 0x24dc458822904c6 0x26c24880e502ba 0x2616085150012) (w 0x27c03d88b1129d 0x2628a8c1f0012 0x19e201dc03b006a 0x8ac15b80790e2e)))) (q (q (q (w 0xa940de84aa8137 0x28e460f423d8602 0x1a43c18435052a 0xee4179810910aa) (w 0x190c152823d133e 0xce418083790056 0x63440c423d8432 0xcfc20742638f12)) (q (w 0x32c145c6430602 0xf0c42a82630212 0x86411e833906f2 0x98e26c881e847b) (w 0x8641bc802b0306 0x98e1bc82628567 0x218216ac4d90431 0x267c52f82f31466))) (q (q (w 0x204c039809b00c2 0xb5440087bb0f06 0x190c152810f0212 0x98c0c6830106f2) (w 0xac10c823d0566 0xdc06f81308057 0xac278855503fa 0x190c10c8301047a)) (q (w 0x14a40458c608057 0x31142a283b702f6 0xa9416c80290fda 0x6540c486430cfe) (w 0x834412410f8056 0xa9436e81fd076a 0x1c2428c80e48433 0x1e41da853b0a82)))))))) (q (q (q (q (q (q (w 0x8f65d08189133e 0x8f4131c515129d 0x1b745d0821918aa 0xac0c482a5021e) (w 0x1e428a80e48433 0x22072c99f076a 0x39417d8037007a 0xa9436e8ba10432)) (q (w 0x26087802b0c86 0x7b417c80cf1031 0x25a417b83b90c4a 0x43c00482ff0a52) (w 0xac0c48643054a 0x6ac1898bdc8013 0x207c1db8be914e6 0xa9400488010f76))) (q (q (w 0x6540c481a1033a 0x165446840098056 0x22c476809d00ca 0xba45c081fd0932) (w 0x1cc08c88ef054a 0x130c18b4065993a 0x190c15282f30606 0xda40bc409d876e)) (q (w 0x19419f809d0546 0x47464e80e1054a 0xbfc0ea833c80cb 0x207c64e83b700ca) (w 0x19632188010f76 0x2763c48515188d 0x4b422b8691000d 0x44c04e85450d4a)))) (q (q (q (w 0x2403286430232 0x6740d08189032a 0x2761db802b024e 0x178423c84d50f15) (w 0xda42a08489011e 0x2fc40af8bcf0e12 0x20645eb80b3016a 0x132428a803b1496)) (q (w 0x24032809d1742 0x6740d08189032a 0x2aca01dc02b024e 0x23e2a286430d4a) (w 0x141c64581491581 0x9d204ec22b0a22 0x23a05ac22f14b2 0xedc2a280b5013a))) (q (q (w 0xa43f68113188e 0x65400480650076 0x49c0ce81a10312 0xa662580098056) (w 0x72c5a6822b01cd 0x35c1b48ab502b6 0xa9418088130bfe 0x16f2015c2210c86)) (q (w 0x115428c8081091e 0x1a3415b8b4d1162 0x29e430b899f075e 0x48402080430b26) (w 0x173c45f86a50056 0xae01480090c86 0x1824677849b0d91 0x190c152882d17f6))))) (q (q (q (q (w 0x2401581ef05fe 0xda449382cc8057 0xee17383b5133e 0xda438b8ab50599) (w 0x18ec11082a50bfe 0x150434b4041815e 0x57c3038cd70bb6 0x1ebc2c54043889a)) (q (w 0x2ed463e87c880cb 0x14ec2a0800d17e2 0x10c1b485dd00ca 0x18ec01d804105d2) (w 0xac05781090166 0x88432183c3054a 0x1f22015c0290012 0x1f1a01dc1950306))) (q (q (w 0x136401dc03b07d2 0x1a5a015c0290056 0x1ec427985db0cc2 0x106039820702b6) (w 0x1041b485dd1891 0x10e0c487e68083 0xac0888009000a 0x26c4cf804080cb)) (q (w 0x1f2440c8ba101c2 0x45c08f803b00ca 0xa401581110a7e 0x1f72014c0090c86) (w 0xae602881f0312 0x2401480051955 0x10600480050fce 0x10418085ff0849)))) (q (q (q (w 0x1fb2020c009054a 0x2002032c19b0322 0x19603280a70306 0x19fc16c812706f2) (w 0x2cfa040c0410052 0x104040808f9a26 0x312c04740298052 0xda201dc0090076)) (q (w 0x2f1c07f823d15d2 0x125c28a833f09aa 0x190c1528ba10d4a 0xa462585a50442) (w 0x2400287e70012 0x8dc39d40418076 0x161c0d187a50356 0xac539814d0fba))) (q (q (w 0x1e0c07082448103 0x6ac03c8bdd0676 0x2040ce81a10f76 0x33d453982a306d2) (w 0x10401583b70682 0x2401482a50076 0xb6421280648077 0xde4093867f054a)) (q (w 0xa401d83010b62 0x10f466b40418012 0x249c285855f0296 0x204c06b860b081e) (w 0xc041bc85a50c86 0x1962a6822b0b62 0xf0c014828b0075 0x3c0c188188103)))))) (q (q (q (q (q (w 0x19404080db0196 0xde418083f50082 0xa9400480290076 0x18141bf40098786) (w 0x27ac01b8c8705ee 0x6440e14029854a 0x137c412403b89b2 0x1562020c10d0076)) (q (w 0x23d4032c34f0c7e 0x10400483010103 0x202204dc0df09b2 0x37c032809d8336) (w 0x2418080410136 0xecc04583f2814f 0x109441287c10052 0x68c26c82a5099e))) (q (q (w 0x26c06f80650262 0x29c00483010082 0x200440980808053 0x10401481830322) (w 0xa6004830109b2 0x1eea020c0370159 0x1f72040c7a50342 0x2a7a04dc19d0346)) (q (w 0x1e43c182af1332 0xeb407080cf06d2 0x19417b83bb190e 0xa9447a863f041a) (w 0x2a7c56282ae814f 0xda422f807915aa 0xeec64380e10b0e 0x18fc106806505ee)))) (q (q (q (w 0xa9405381a10fce 0x204015814d0012 0xbca053c0290136 0x321c1b4801f16e2) (w 0xdfc16882d300e6 0x1e041a7863f015f 0x53415287e70b0e 0x18fc07080ae8167)) (q (w 0x68447a8c9d069e 0x29c08c81130166 0xa94015809b0102 0x1cc52940a78052) (w 0x13840f140af8116 0x79c12f80af195e 0x27a057c08b0232 0x3841e48073082e))) (q (q (w 0x13ec6578cbf0266 0x2edc310860f0c7e 0xecc04580af05e6 0xa94212409f854a) (w 0x10c412409f813e 0x29c04f84d70087 0x1b24423409f8052 0x44c2c387810792)) (q (w 0x6343f087c90232 0x1f9c3d28005069e 0x27c0a68029054a 0x67426b87c0815f) (w 0x27e053809f015e 0x1f04057c2c100c9 0x2ce04f8009033a 0x2405980af0fcd))))) (q (q (q (w 0x2b12057c09f0052 0x125c35b80a319f6 0xdc01e81ed055e 0xeec070858706d2) (w 0x1f9c31f806505ee 0x5340148009054a 0xf6057809f014e 0x7f41df8ab50081)) (q (w 0x125c35b8cb319f6 0xbdc1dd8369055e 0xa94002834f0c7e 0x27c05380090786) (w 0x1ec0564009815e 0x321c54089eb15d6 0x19624b80870ea6 0x13ec59c807b0fad))) (q (w 0x4cc307861303fa 0xc442ad82f11ae6 0x2312056c065092e 0x321c1b482f90b76) (w 0x209403280ad0766 0x2bc01e81890012 0x4c0a7013e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1416267477408951249535312181486815401545711640),(2,2040039),(3,119860593524869),(4,828762947286736948),(5,119860593524871),(6,119860593524883),(7,702641815212294172),(9,1033125766064871907334),(11,136901614182452),(13,515044718680813020649050218548),(17,17047003262),(20,100615582130228),(21,123155906756673),(22,936850986806395013),(23,106115556941876),(24,1022576859423557065249462099972),(28,12953264180),(29,10268188703),(31,1876169),(32,7674597723221850685575),(33,136350046289985),(34,1376296),(35,42207532655818064186521871503011676295),(37,136902151184436),(38,16624574865259053319356424),(39,10330505473188882989061),(41,1139537709519003701),(46,136354475507737),(47,84121834545192),(50,5030594710340632613025205139415175),(53,9335079406134445023319),(54,1116979577530015799),(59,8707854109071897665669),(62,1157563659410440256),(64,1008889889078910992),(66,477902587829106451718490620036),(68,71938096854073946101915783),(71,123155772538945),(74,7010514936568910889104),(75,477897147035715376582063341701),(77,123155503390737),(78,136349911621697),(84,10404368998033204142103),(85,15237582622516415488022),(91,1144052860663316669),(95,4095636594410358423596),(98,8523265057949247438998),(100,8191345248066774179987),(102,136349710721158),(103,86321663205428),(105,10000425012),(106,6789108968389319204997),(107,6789185535630768283700),(110,828753601908244520),(111,10268876852),(116,5756068780064155664437),(118,7674768878700193783944),(119,1540282755445891091),(120,11437553313092724842521),(122,208924121587772),(123,12618036868861837647879),(125,119998505593084561550729220),(130,38388006895683748747452445),(133,6789117975588439728263),(138,1117010915759415428),(141,74357461301979076927676551),(145,1135033558256656425),(146,869295894293446696),(149,9408879935014238224577),(150,140202833731774),(155,389329884951174371177438964367626783047694),(161,8080642276071874658451),(163,614085361879016134941273628804),(167,139101174227101),(168,139103724937380),(169,11437553313092724973609),(170,477902286114173899521553211533),(177,932341889620869256),(180,38388006918185803495940137),(181,66497967581804913314947220),(182,42540367024654714735253421508955111557),(184,1121513960731320345),(192,136350045839389),(211,421967749017621098016838501415330152333316),(212,77380661366797576711749703),(213,9408771827179013193873),(214,138003474841748),(216,11363464594522804396052),(219,16710893592),(220,923334690366128264),(221,139101174431903),(222,95119098552372),(225,15033639008),(226,125905154768936),(228,7674768868804723450001),(230,125905155432500),(231,774711505958502453),(232,75864707303714712369528861),(235,609136323244062509427561250949),(238,66195809783272061550067844),(239,9150657026126594252839),(242,10847144907794660253702),(249,8117436684477735870612),(252,604179726535029226184434131077),(257,2535563662182935433296210846433284),(259,8117414155483543019572),(263,140754468184116),(270,828759099466383400),(271,12013690932),(272,127008962437172),(275,307041168638461097597651427356),(278,9445804942310728138925),(280,1148554808070226079),(281,12483674284),(284,139103321989303),(287,12819341489),(288,8191340761509711290510),(289,139104932773974),(290,923341288241266833),(294,138554371768461),(296,9445881510652964102334),(297,115464222261428487545389103),(299,8376949633909195151592244694401028),(300,136352327000089),(301,1720444885033271343),(304,4989982851225372839188888946917520),(305,1148541614937055377),(313,1040457422635385037),(319,16711688264),(320,1013416031648415919),(321,9445881518898898460831),(322,38388006895661207953580057),(326,12953534641),(332,139103321989175),(334,1387141674538803220),(338,12282388532),(339,12550823988),(340,139102986444973),(343,1121499673590530100),(344,623988277804234892915739033653),(346,11363464595622852853780),(347,103915459944500),(352,10537312308),(353,5132058769976383924506498212077620),(354,103916265316404),(355,103916265185332),(356,9445746396615620681873),(357,103372308125991632708026390),(358,846777896022474804),(359,9002857885867223318580),(360,9002857885867223187508),(361,9002839868169239298100),(363,923334690366144652),(365,15237582629110666403887),(370,11363649245956488470569),(373,1589839396126556220),(374,38388006954214600514904086),(375,15301525545),(376,855785096552431766),(382,136352864460901),(383,101717107875892),(385,136901614297140),(388,1098981674178469940),(390,37783433354930146722947097),(391,106115288604724),(396,101715093651496),(397,106115288473640),(399,136902083084312),(400,136902083346496),(401,7084382990302365024309),(402,9150449853405433495605),(403,586852495510456504837333033108),(404,9150418326557834805301),(406,9150449853404493840437),(407,1540284404982276118),(409,126035017979635242799349786),(410,136902620020800),(411,14161658060),(415,2007092),(417,140754199961652),(418,1121502422436667549),(419,1843272),(421,140203236270263),(423,16712114228),(424,16980549684),(429,16443547700),(430,103916399468596),(431,66799645494767073151221893),(432,9298023808194401632309),(433,139100905775156),(434,139100905914420),(435,9445872510600199127197),(436,103915527053364),(438,549708248595942827329437540497),(440,1139516821416157343),(443,1153060607593136180),(445,125908712800453),(446,1153060606586519697),(449,1135011021691519029),(451,14905541226988472623148),(454,1261083213888143380),(455,1153027619828261021),(460,582584350045143931915580874082809567977492),(461,106115691372716),(462,106115691282591),(463,119860593524838),(464,8523265057949247488175),(472,37780887443024900887068680),(478,114859316620756203868667949),(485,1022418281489924148),(487,16644251744),(489,1148557009912447198),(491,6510149697),(496,633901773380099974109601497140),(497,1139532766213562525),(498,30226798351064124178899015),(499,108311694327940),(501,116008275722372),(502,124804368744580),(504,125909249400884),(510,1026932878649892996),(515,37783433282871452972195881),(516,1116972981668618280),(518,136904499298376),(520,127008962699471),(522,1062975421309206734),(524,1035945575462789254),(527,136350045577241),(529,126454038568984),(530,828760199649271860),(531,139100570230836),(532,136349911621657),(533,15053020595190753755202),(535,112709740839044),(537,9445602261633114185780),(538,113809252466820),(541,120406322233476),(544,114860939934234693262360653),(545,990895282786115731),(546,1387141674270367780),(548,1099004218328096973),(549,9445881489759491457181),(551,1139541562978214096),(552,140200686059572),(555,1153045214564819101),(556,14093884498192760496175),(561,1253462),(563,1031427681042202664),(564,8117436673482283974708),(567,860288146155643045),(569,1144037459110666265),(577,136354073288905),(578,7121271964953813876788),(582,38388006895662307666550809),(591,74357719596934553090506952),(595,74357940935341591244529842),(596,7121298997547969659037),(600,8449437548706731819060),(604,1117010368755073121),(605,9445872482560236716199),(608,9408965508355027689662),(610,136901411913752),(616,9445872513900344737941),(617,136902620020760),(625,631424986976031819071848169606),(628,109411407282228),(629,140204444229684),(630,15237474527328594223126),(631,136904500232278),(634,9002839860471584153652),(642,262472305979671133941301526556),(644,9002839860471919697972),(653,1540300897656692758),(657,1148557009912193183),(658,1117012568382734481),(663,12987079838376689000521),(664,38388006895679900456771609),(666,1540281106178498585),(673,74961592026247086516322436),(677,1040449725315408017),(680,633901470964173111270768582813),(688,9445809456357461180636),(693,136904567169207),(696,11363757335096324431892),(697,129757741613220),(699,4612122919274396909628),(700,421971238626495623837783361260723659489286),(703,136352864460841),(705,6936898554770341732061924385153049),(706,7674638263315883761806),(710,130857387475110),(712,140204444524728),(721,16710893640),(723,38387195238940657437827097),(724,15237474523479968129046),(725,103367843486942513972305945),(726,126035128867268016761905172),(736,1153060609606402205),(737,945889557857517472536567668761),(740,14093884496543895789647),(741,4686022490505305563183),(742,1648378493358686254),(751,72241841050086835198615702),(753,1144045712428351662),(755,4827783005190447967763901656973446),(757,138555176222744),(758,2576175537922622588514282166984740),(759,1117015866313211991),(769,1491011),(798,1153060609405231261),(804,125906430500916),(808,1013416031379775540),(810,1026935627428962436),(811,15385156547615750807578),(814,5756068781163868618805),(818,1144052860663316666),(824,140202430685341),(825,1117002668952002647),(826,136903559741526),(834,115465919361883271307444302),(835,864777996383813657),(837,1157563659545428159),(840,9445881518898898518175),(844,38388006882169101574660118),(846,1365185175439622160390),(847,1148557009576845505),(852,9408852908468268966047),(855,990912327699300404),(861,38386973832963681350492182),(864,136354743509033),(865,136905708019764),(866,32947139744644019507281964),(867,1031425481684066356),(869,1121526064957112516),(870,1823994134176776196),(871,1842030525603495980),(872,15385147558008749203476),(873,17114800312),(874,314467903397401870129397424169),(875,3547445),(876,1031427681110229044),(877,1769972931565568044),(880,3350805),(881,628940642424331266672783704206),(884,3514649),(885,3547417),(886,3219739),(888,3350811),(889,3514655),(890,3318049),(891,130857387319462),(894,1134989028707237940),(895,127008962355252),(896,3350823),(897,963880278332981289),(899,14499618272979467206722),(901,14794766178158820032578),(902,1819512527466643500),(903,136354543149262),(906,8117414164280441471109),(909,1121513967912951894),(910,3383607),(912,3137847),(915,3547447),(916,14942340130748496445506),(917,131402243891334),(919,8191210155471250104462),(920,819742000110026777),(921,38385793119740276307787798),(922,37783433305411993916276796),(924,3547457),(927,4685864846376405737503),(928,140201625657503),(929,129661795582611912733114394),(930,1878068121400131634),(931,14610298737421724516418),(932,9002853371271070253108),(933,1026900988382969956),(934,900800198816596040),(935,1022613432602728661173228200001),(937,936843840786145422),(938,3514711),(940,864771401797632064),(941,1134987379439861884),(942,124830113842981351662739478),(943,1143994578694602878),(945,1112490274037334068),(946,139101174481080),(947,3514721),(948,963850593599782998),(949,819735405523927094),(951,100615985537171),(952,14362132566),(955,1035908187637710950),(958,9408970011955728621740),(959,548888),(960,684627416702812184),(961,1008886589873487968),(963,38387896201690914952200230),(964,657604719426961424),(967,14362550358),(968,42207532655818064223487422192606650504),(969,5866771763054439981108),(972,140202094542912),(973,3137889),(982,1108012517094187143),(987,1026930673116053545),(994,11363757328497979400217),(999,139101174472756),(1002,28412966809700322802835487),(1003,136354073264332),(1010,1387199398966370324),(1017,139103590424753),(1021,1116993323170717828),(1031,1148524020469325969),(1033,86321931657268),(1036,711649014467035166),(1047,1117002668414541833),(1052,15053034108739421585474),(1053,77078282130749906077515828),(1055,140203236368577),(1061,9408879935014238273736),(1076,9445602264932790157469),(1077,905329638645047431),(1078,1117003217700716560),(1081,71334740861516989099909253),(1082,1035927981531652233),(1083,7674561691126296838279),(1084,17114833101),(1086,71335109796399012845584558),(1089,1148557009710604447),(1090,69824827285535),(1100,1153052361860325581),(1107,12987079838376689066064),(1111,932349587141902486),(1113,12618036865012607639574),(1115,1099008066954502340),(1118,1071986468787331217),(1119,140203236532443),(1122,136349240836228),(1145,1126021967331451037),(1147,138555176222816),(1150,9445854497302812041399),(1154,15385134050510213914643),(1165,12618036868861838114889),(1169,1720444885033271358),(1172,136905774383158),(1173,108313439240333),(1175,3383639),(1176,14093884498192760234015),(1177,3416445),(1180,12655038443398636167190),(1181,1540282755446104086),(1182,11437373172956055117855),(1183,1153060609606557853),(1184,3383679),(1186,38388006873161902319960095),(1188,11363757328498918924313),(1190,101715093749800),(1192,986375740105851020),(1193,7674638255618497020039),(1194,136902083149888),(1195,12885491776),(1196,1253448),(1197,589848),(1200,1139544860908855470),(1201,274854729019115366590001463342),(1202,9445881510652762488991),(1203,1400652473018236964),(1205,101709120864280),(1208,66498041319241612252029068),(1210,11437553318590417379366),(1213,136350045839385),(1217,262470492037476332793191841836),(1219,1711437685778513980),(1220,8449347462419258081413),(1222,609136323133382041685091147919),(1224,1148524020201029791),(1226,1112523263144657044),(1229,3416373),(1237,12483698833),(1239,9445872482560236716189),(1241,1391681012522254396),(1242,14020097521897922011165),(1245,11437553318590417354790),(1248,628941247698974383220349649038),(1250,130855843790957),(1252,711652310518341656),(1253,1153027619828457629),(1254,3449161),(1255,77380661434359821083853020),(1257,1153027619290603581),(1258,1148544913472233662),(1259,140753461969069),(1260,6913040408),(1261,1148544913673683120),(1262,1139547611500159160),(1264,1711436585125765173),(1266,140754200477880),(1269,855785096552194183),(1270,28412966809694825110355993),(1272,9408947493956987871391),(1277,1153061706232357023),(1280,9445868003702573760684),(1281,9408839379524156366998),(1283,15237402456538739040278),(1285,26296424243129542303227924),(1290,140203236565127),(1291,1391626030229389320),(1292,9445602263833815474321),(1294,1139547611432755369),(1296,1153058406758015133),(1297,1153061706232332447),(1298,864776896872185881),(1302,125909249327237),(1303,986391683158745236),(1304,12986944728738600427593),(1307,140753461944496),(1309,1035911484024823837),(1310,103367843513964111937658905),(1314,936844940431990920),(1318,8117414164280441471121),(1319,106115557081245),(1321,1013406133157740684),(1329,9445602263833815277713),(1330,1035913686403563617),(1331,106115154288692),(1332,15237433991081509568534),(1333,819740900598399001),(1334,9113547359708362563741),(1336,16912449560),(1337,9408825870374541697174),(1338,609136321583715909211664752775),(1339,1135033563357347881),(1341,544751954929949145337651363976),(1344,67102135271649454511538321),(1352,963870386419851397),(1353,1013406682913538184),(1354,8117414159882394960005),(1357,71939277558301698171330705),(1361,124809335308436),(1363,139101174472878),(1364,11363757328498919055401),(1365,1720444885033402430),(1367,1153061707440685263),(1369,77380661402821424854696095),(1372,923324245609709708),(1374,1108012517295775942),(1375,1031445275376910484),(1379,1062976519612522641),(1380,1117015317564457119),(1383,1720444885033402462),(1384,7674750854955835465861),(1385,1148524020469465247),(1387,614081131044552415654418989201),(1389,1148544912532709552),(1390,5152286701149666038393783142457480),(1395,16912687228),(1397,1117016417612955807),(1398,136904499298328),(1399,1720444882952609847),(1400,14647106643980540108804),(1401,932341890560434316),(1402,9408708772937214402710),(1403,269902968788186869195566759980),(1404,77078356151934276554973341),(1405,140203236565158),(1408,6493970066010503446663),(1409,136352864444457),(1411,76473561164703735578198173),(1414,139104865722574),(1415,1153027620231151761),(1418,932332543772033160),(1419,1153052361859924141),(1420,869299744127836317),(1425,3456759802610970293228846808983953707041439748),(1426,77380661402830224773333190),(1427,17249050688),(1433,1035953271506206761),(1435,77380587498737247328641172),(1436,936844940431990924),(1437,38386973832963681350492185),(1440,12101960372664677203976),(1441,2576128490155799620174094440783916),(1443,936845489248256133),(1449,1153060609606852828),(1451,66797837569700770466988063),(1452,1035953265466482729),(1453,140203236270257),(1455,126459138613289),(1457,136349911621663),(1461,129757876101284),(1462,140204444647608),(1467,136354743509065),(1470,1026904284836995096),(1477,136350046322785),(1480,1153061707238989983),(1481,16643702808),(1482,1153045214564941969),(1483,1153061709118496990),(1487,1153060608667033757),(1489,16710811672),(1490,9445881514501254660255),(1492,1139548160517439645),(1493,704536),(1494,140204712960220),(1497,115457101809195093984813111),(1501,136905774579814),(1503,139103590695076),(1504,1387141674270367764),(1506,7121289990348714901663),(1507,1153045214564843677),(1511,9408852908469007302810),(1514,93696436884977388666396697),(1519,923334691171475592),(1521,9445602261634255274141),(1531,140203236565190),(1532,1067474069576982676),(1538,86871619936321),(1539,16644841496),(1540,981897982155882520),(1542,15237433991081979469849),(1546,1108016365720846471),(1547,74357719596934551949320338),(1548,38388006882169101775986713),(1552,11363649245956354228265),(1556,124826276812127629019258942),(1564,262474118076930293647676858374),(1565,8412372896833289904169),(1567,846763051944411229),(1569,269902968640626434001976442908),(1571,1148541614802854033),(1579,140204712960188),(1581,990895282651799685),(1582,1711436585126035507),(1585,1153061709118496958),(1593,140200551743647),(1597,8117414155483945795731),(1599,6494042131301458346120),(1601,783720903834050715),(1602,76472675441731484377055377),(1603,105015642783903),(1604,9408843892471847182400),(1606,1144050650632871967),(1614,8264965591174996852832),(1618,1144039658134233161),(1619,1013416031379972253),(1620,67102135280663800726134934),(1621,136354474762265),(1623,1116993323573371012),(1628,1116980129031184516),(1629,1108012517094187174),(1630,1117016417478754461),(1632,139646433271849),(1634,1148554259388268703),(1635,136349106315289),(1636,1116984526607818884),(1637,1139548160047980764),(1638,628940642424331268322051145870),(1641,9482747976646218530880),(1648,1148554259522642124),(1649,139101174423705),(1650,124830113842983000930181145),(1651,136349106053145),(1657,314474552489432276284576596023),(1661,1153058410315161784),(1663,7674777876553733906568),(1664,1153061158020030629),(1665,136904230830152),(1668,963883583378350223),(1673,85772108308545),(1674,1139547607807819828),(1677,837764099362381959),(1679,136354743263273),(1684,77380403053827703516528799),(1689,614084758006532751171282772116),(1690,140753327480999),(1692,127001042673703),(1694,8523224525002106986646),(1697,9150274191577006022788),(1701,15034032224),(1703,136902620217416),(1707,136354542166057),(1717,1153048512159940783),(1719,16644841544),(1720,16644644960),(1721,8301967182756440096913),(1722,8228180198764080906376),(1726,136352327540761),(1731,1008906376451637273)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2730340 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf640481950fcd 0x2401e84d7011d 0xa401e40098052 0x1f9a04fc0090606) (w 0x29e00483030052 0x51c54082b7040d 0x81c02088c4815b 0x2bac03d8b3906d2)) (q (w 0xbec6b98cbd015a 0x582020c497054a 0x1d4c579816f197a 0x321c1b48079051e) (w 0x8ca056c4970766 0x1d4c536807b1672 0x51c043804115d6 0x125c10388c5195e))) (q (q (w 0x1ec5754041815a 0xda41b6808b14a6 0x1cbc01640af892e 0x2bac6b9808d195e) (w 0xb624b8519197a 0x2ce09c80cf02bd 0x2b4057802d0082 0x27c00483030f82)) (q (w 0x68447a80a7033a 0x10c0048303014e 0x2601480090606 0x1daa014c43f0a09) (w 0x1e0a016c2390532 0x148459b404189ae 0xb40cb8782813f 0x2062053c00f0eb6)))) (q (q (q (w 0x1e0c053814f0316 0x2312016c75b005a 0xb460480a789be 0xb6217843b086a) (w 0x1f5c26b81a10f05 0x1d64217843b086a 0xb60538781005a 0x112056c4cd1189)) (q (w 0x1466940af943a 0x32e19f8308816b 0x202067c6430505 0x1a9455740818136) (w 0x36e21682728137 0x2882070c49301d9 0x167c36240e58d72 0xe001809681cf))) (q (q (w 0x2bda04bc5a112c5 0x1cc1af40ed8b3e 0x216135808481ff 0x16b2084cb1902a9) (w 0xbc00d410f86a6 0x4461d682608037 0xb0a08bc64f04a5 0x6cc0d3411d86a2)) (q (w 0x4861e88550823f 0x112099c2870089 0x6fc02241478512 0x52e0de80448293) (w 0x1120aac2790089 0xa4c022415b8522 0x5be185804482c3 0x1120bcc31d0089))))) (q (q (q (q (w 0xc3c0224183860a 0x69e14a8044831b 0x1120dec2090089 0x9ec02241bf84fa) (w 0x1a603480448397 0x112033c0670089 0x16c022406380c6 0x75617f804480b7)) (q (w 0x1120f1c1e70089 0x7ac02241e783d2 0x7ae0f8804483d3 0x1120f7c1ef0089) (w 0x71c02241c18382 0x7c61058044838f 0x112103c2110089 0x5c02241ed83da))) (q (q (w 0x82610a8044802f 0x112105c2130089 0x85c022420d8436 0x7ee10081fa808b) (w 0x74a0fec20103f9 0x8040e741d38402 0x846100832a839f 0xcb2038c20100e1)) (q (w 0x80419442138402 0x85e1008322842b 0x15d2100c2010649 0x7142ba42198c66) (w 0x91c0e7421b86b6 0x189c36585750457 0x15d4115856e846f 0x28044f6821a8457)))) (q (q (q (w 0x7fc3c182690a56 0x100c3af8d010ed6 0x1d3431c863f09ae 0xfb41f384db0c96) (w 0x10ec1cf802d0cce 0x18a4002842f086a 0x13343b481bd03b2 0x1d620dec8c503e2)) (q (w 0x1adc35c87830342 0x112a0dec8c5037a 0x9940fd41f18636 0x8f611b8c3a83ff) (w 0xf72123c35519e5 0x2312129c1610306 0x3943b5425f89ae 0x100c05387810b56))) (q (q (w 0x39613f80050eee 0xa5c1ee823d02f1 0x67c4918789070a 0x3c07287550f42) (w 0xf9c016852b032e 0x1ae4053878107da 0x2b43b480050eee 0x1ae40bc89e4801f)) (q (w 0x8dc2ca874a815b 0x3c3af8639015a 0x2314002827f0eee 0x1e0c1f683e70eb2) (w 0x6843c0400f84be 0x97c3c1800f014e 0x1d642ca827e801f 0x2db43a5875f0b4e)))))) (q (q (q (q (q (w 0xfb41f380170436 0x143bb800f069e 0x1d32072c0a70f02 0x1ddc072859909b6) (w 0xd0a020c041000a 0x396020876b001e 0x8bc15781fd0379 0x1a2c33280b705e6)) (q (w 0x1a841f5843b0c46 0xa9431f830301ca 0x199c1f680410ed6 0x140538781005a) (w 0xb600788c5069e 0x231401684cd0ed1 0x9601281ac805b 0x1cc020c1a71525))) (q (q (w 0x4a400a82ba814f 0x60c09240158186 0x4cc03180a4816f 0x7b401640e580ea) (w 0x6e60d381b8824b 0x6f600284df0fc1 0x8be0a381bf0465 0x15ca11bc1ef0419)) (q (w 0x17ea11ec5b507ee 0x36a12fc1610d7a 0x9b40be42618862 0x178c058855d04de) (w 0x3a432e85f50bf6 0x1f0403d81a7188e 0x22a412c819d104a 0x97c24787e7085a)))) (q (q (q (w 0x71c0e284151546 0x123c11e85b508b6 0x236413089070b32 0x14441fb8431085a) (w 0x2c626b84d509b2 0x3a624785b504bd 0x2820bec97112a5 0x32ba019c0a50066)) (q (w 0xb04242425981c6 0x7600e807084bf 0x28b2130c3071395 0x8320e3c565038e) (w 0x9a617882f708de 0x872135c1e30465 0x346c016426d828e 0x5dc0bd81390276))) (q (q (w 0x9be0e284b082ef 0xa139c0690261 0xd3414e400380ea 0x9d602d8b0080eb) (w 0x2a04016813300f2 0x8fc10442798ede 0x285c15f427b85e6 0x104408e841484fb)) (q (w 0x19142d981510aca 0x58418d89ae823b 0x8cc0a5821c8507 0x2752143c1e7006e) (w 0x16cc19342898756 0xdcc5cf8521013e 0x27e05d80c1101a 0xb34167861b09a1))))) (q (q (q (q (w 0xa2e31787cf031a 0x1df2148c1e91975 0xa4e2e789db13ae 0xb2143c2870411) (w 0x1e006800b000e 0x58456d8a37090e 0xb1a005c5cf117e 0x12cc1ee83db042a)) (q (w 0x123c26c85f708a6 0x1984003828d0a22 0x318c12886070c32 0x3600585cf117e) (w 0x178a128c5d7146d 0xa561ed85f70706 0x3c17d80e302d9 0x24430b861f0c3a))) (q (q (w 0x7d4138898d0126 0x191c3b788690ba6 0x19c00740918746 0x524092405f80be) (w 0x2ec139409384d2 0x874033802c824b 0x35c3a481bf050e 0xc641ad85091026)) (q (w 0x1a440034067838a 0x1a06bc6a5025a 0xa841994149811a 0x1bb436d81350ca6) (w 0x43a09ac2770e22 0x1a0b6c07501ce 0x9b20d5ca730356 0x70c3ee42698296)))) (q (q (q (w 0x1e409980a484db 0x9ce3208b248267 0x9de0df81e90419 0x2594139822f0459) (w 0x173c320854513e2 0x129a116c6a5117e 0x1524003422f854e 0x2bec50a81fe84e7)) (q (w 0x228401c87de83ff 0x6ae08681aa853b 0x1a9445f8899000d 0x143400342a18b9e) (w 0x57409c800e8547 0x147c03d805b00c6 0x112007c1a717be 0x62440f42af838a))) (q (q (w 0x6e603d81b88567 0x3b611180ed13c1 0xa0a111c37b157d 0x52405142838d66) (w 0x5260d380a397be 0xc6c0dd42b780d2 0x28c24580068587 0x1c1a163c1a717be)) (q (w 0x4ec04a42cf89ce 0xb9e18d83d485ab 0x39e5548c2101cd 0x89e15c82270575) (w 0xbc411a82ab04d5 0x31cc0bb426b85ea 0xb1a174c07300f2 0xadc3e042f38092))))))) (q (q (q (q (q (q (w 0x1f0215bc47b0902 0x526241886d0292 0x185c2ec8449000d 0x1f9a17bc5fb0be6) (w 0x12d45d542f98342 0xe14135838685f7 0x8cc15582f484d7 0x36c3eb42ab990e)) (q (w 0x166448342ff8822 0xc0e01f86c08603 0xb2182c4c911e9 0x115c003430980b6) (w 0x6e204dc09b0d4a 0x16cc17b41b980d2 0x81c2b942f796a6 0x72e0e58c7e840f))) (q (q (w 0x89a185c5971119 0xd5c0d842278dae 0xc3e2ca889a8363 0xbde5a9865b05ed) (w 0x4841ed87150739 0x18c53d4311871e 0x572189cc5b00e6 0x34409c84430212)) (q (w 0x293c0f180b681a3 0x46a05bcc5b00c6 0x128417f85470c8a 0x124c03d817c862b) (w 0xc5e23a8d7482fb 0x38602480e1105d 0x8e614c82391121 0xbea14cc183194d)))) (q (q (q (w 0x18c0b1431b824e 0x2340bd811500e6 0x344016415b82b6 0xc4c191c115063b) (w 0x17602e87e6864b 0x1a193c9b31781 0xc92194c51f0a1e 0x1c120850f010e)) (q (w 0xc920adcac902b6 0xc920bec51f02fa 0x2bcc13a80070a1e 0x5f40ad839d00f2) (w 0x1740b0819f0f82 0x1f5a0adc7e711ea 0x56c4bd417d95e6 0x1f9c6be88f50fce))) (q (q (w 0x143c191415b91ea 0x18cc17f831503f2 0x16644838d1f0a96 0x67c3e088a911b2) (w 0x68447a84cb12f6 0x56c47a87e700ba 0x1cac45e405d8992 0x92412580330142)) (q (w 0x28641ee83a30736 0x172019c6bd092e 0x9c042405d8636 0xf7c098820b154e) (w 0x58403484bb0eca 0x21658682a8804f 0x23120adc6a703e1 0x23620f8c10b01aa))))) (q (q (q (q (w 0x133402e41f98602 0x228c057890880bb 0x21d410e420b800a 0x166445142418412) (w 0x9d62ca888c8497 0x1f02154c05d0971 0x2c468f43158326 0xc8e02e84e48637)) (q (w 0xc9637286010b51 0x22a402e823909c9 0x16044828b228657 0xb7c57783bd002a) (w 0x2b3c499864f0536 0xb1c167872c802b 0x1d40248057072e 0x320a167c1670252))) (q (q (w 0x32bc46288af0112 0x122c0468753168e 0x32bc08489508113 0x3c18983d50fae) (w 0x22419485990306 0x22443b782cf0176 0x171c1c28297002a 0x2b3c49185c90f82)) (q (w 0x1e84220819f08b2 0x1bac36b89330ec2 0x24bc3aa88090e4e 0xb2c0cb87570ea2) (w 0x22a448688c30a56 0xcac48a864f0fce 0x236402e88e7120e 0x125c16482948113)))) (q (q (q (w 0x16bc417838509fa 0xc341d88a0b064e 0x193c40480c106b2 0xa6c35e8915122e) (w 0x23643f3859902c2 0x42602e88e7120e 0x266c50389d31781 0xa5609486e70dca)) (q (w 0xb2621684871a51 0x1af469480e916ed 0x23ca074c8d90b32 0x1f5c0ee8951004a) (w 0x2ec074848f15d6 0x584201882f052a 0x239c46c87e70b32 0x1af428a82c900ba))) (q (q (w 0x9424b80e8804b 0x9648381090a2a 0x15c1d883250251 0xc5414b80330306) (w 0x17446c88e70182 0x7e414c40e98fce 0x9444880e91012 0x2454454808911ea)) (q (w 0x9648b89070656 0x20bc0708aeb1729 0x23d43878c468113 0x3a63f38315032e) (w 0x2ec47a800f198d 0x3842eb8295174a 0x19c456987d7149e 0x16640b080e91012)))))) (q (q (q (q (q (w 0x17447384030fce 0xeac3a086a711b2 0x1c3c24786a881c3 0x33c3eb84e50e82) (w 0x1a9c3a080e11122 0x1744548907004a 0x16bc24b85fa804b 0xa6c1d8830d105e)) (q (w 0xef461c40cf8fce 0x266c49982db00ea 0x4a420286e70dca 0x14540448295009a) (w 0x239c48680cf1012 0xa6c02e86bd11b2 0x58432787e71122 0x239c02989150af6))) (q (q (w 0xe3c404408980ba 0x236402b82150762 0x33e3f388910536 0x3860b081c70621) (w 0x115c5ca81dd0fad 0x3a635e85150592 0x4842fd824d02c9 0x2bac29e80db091e)) (q (w 0xe3c28a80e101d2 0x1f9c05d80c11012 0x1af402e88e700a6 0x22448b40db82c2) (w 0x245406780db0016 0x1af402e88e700a6 0x162438785608113 0xffc2b28abd16d6)))) (q (q (q (w 0x6d425e85271202 0x1f14300893b035e 0x14c48a87e71292 0x1b9c4cd805d11ce) (w 0x442067c6e5125e 0xa340f982c904b2 0x1740488515052e 0x4a2048c6470d7a)) (q (w 0x24440480c1019e 0xe8c323825300ae 0xaa447a86bd0112 0x1f9c46c88a9004a) (w 0x1f9c6b98314804b 0x33e18a87e68113 0x33c5ca831b15d5 0x24440480890e1e))) (q (q (w 0x23d435e825303f2 0xe8c07588d90552 0x1f9c01280f91122 0x96454805d11ce) (w 0x1f9c21b819f0291 0x1c943aa80f68113 0xef43868b230d9a 0x2f4018878d0e26)) (q (w 0x14ac327829b0186 0xc629883910726 0x294522824d10f9 0x67c3e0886d092a) (w 0xfc0b087e70112 0x1f9c0cb8809029e 0xfc36088a9004a 0x946b88907004a))))) (q (q (q (q (w 0x245c1c285308123 0xe3c0908ad307b6 0x125456b40a5922a 0xca43e084430187) (w 0x2f040448349033e 0x22443f381971012 0x28bc5228a4e8113 0x1f040a4886d092a)) (q (w 0x1c4c04480bb033e 0x294353891719ca 0x65c404803f02c2 0x239c3f380531122) (w 0xa5c1ea408980ba 0x67c61087c10692 0x14c467283850e26 0x8541c786a7122e))) (q (q (w 0x202401f89010112 0x1f9c448829b032e 0x1744738053122a 0x9445480911ae2) (w 0x24606187c08113 0x17442e98d330465 0x120c09d824d0bea 0xfc517815f02ca)) (q (w 0x7d437b83a0814b 0x30e1e88a4f0ba6 0x1dbc048819f0fcd 0x22401281971012) (w 0xa5c66340898fce 0x22645487e70112 0x24635e8d6b10d1 0x9601280891ae1)))) (q (q (q (w 0x241a044c12b1a3d 0x944bd40cf8606 0x2c45bb40db8fce 0x1af45e38ce101c3) (w 0x2364201873f122e 0x174473817f1012 0x61c3e084971152 0x23d401288250fce)) (q (w 0xc5440440e981b6 0x22440c182990066 0x23d43f3890701d2 0x3a6454816101b6) (w 0x1734112825d026d 0x1a2407d86ef0eea 0x1e8c027853501de 0x1c9c37286f30eaa))) (q (q (w 0x3c42008c0d0e4a 0x3cc39f817f072a 0x29d2027c5390c9e 0x82400f806f006a) (w 0x191c0f782370066 0x245c02788910306 0x584074857b0016 0x20943f3805d11ce)) (q (w 0x8e448a86bd004a 0x236445480db11ea 0x2d6c1d48be28017 0x241c4048917001a) (w 0x8542cc817f009e 0x239c01288251122 0x245435e87e700ba 0x22a406d88f50472)))))))) (q (q (q (q (q (q (q (w 0x2a006c00b11b2 0x5fc412401f83f2 0xd63f380250067 0x2442fd85b70735) (w 0x1f0424b8d1f0d7a 0x23d40128825030e 0x236400588a901b6 0x202400f800d0fce)) (q (w 0x61c3e0400b806a 0x94412800b052e 0x35c2005c8a90fce 0x2be2005c00b01b6) (w 0xb1a006c879198a 0xf4005401f8812 0x2bac1f187d6804b 0x1ac428982c901c2))) (q (q (w 0x14c48380250086 0x236400588e7122a 0x26a01ac32300ba 0xd82029c5150ce2) (w 0x254451786630492 0x32bc654406f91e6 0x4d2048c133148a 0x266c49980bd077a)) (q (w 0xbb438f8a0b04aa 0x3e45ea838b0e66 0x26e32783530536 0x266c49788b30571) (w 0x2f609486e70dca 0x2ec3b7806f003d 0x1b3a06dc00b0786 0x1d441c823b022e)))) (q (q (q (w 0x1b4408789410e6e 0x1b9c37286e91336 0x1d61a9812904fa 0x38654080e504f1) (w 0x224406d807501d6 0x230c29985370136 0x199c02e88e7121a 0x59c0a68527006a)) (q (w 0x1f041918497004a 0x36e00587e7033a 0x12444880a70121 0x245c29980db0136) (w 0x6743e0849704c6 0x174473890d02ce 0xd4191800b0fce 0x10c012814d0a4e))) (q (q (w 0x16640b440918016 0x261c621866a81b7 0x1cc3a740e58c9e 0x17447382b11502) (w 0x1dc03840e98786 0x28c04680870fae 0x3a4147858517f2 0x145403780e50f1a)) (q (w 0xf0c48688c30176 0x149c1a986670aa6 0x125c0a685370a66 0xc8c012819d0f82) (w 0xd404880db1122 0x239c3f3800b11b2 0x21cc3eb406f80ba 0x2fe40ae8021027a))))) (q (q (q (q (w 0x2a4c65e801d00e2 0xa3c2c28079011a 0x3ac5408065003b 0x36c448806f00ea) (w 0x940ce87c1092e 0x239c48688c30a6e 0x149c01a832300ba 0x84c3f388d900ae)) (q (w 0x8600583c30122 0x94037c26319cd 0x2c3f38021122e 0x2c02185270646) (w 0x32bc20480a68043 0x1dbc20440758226 0x1d40708aeb17be 0x6743e08497034e))) (q (q (w 0x1744738c191122 0x8400580350fce 0x1ba03bc323004a 0x1dc48b806f8a8a) (w 0x94191800b0fce 0x5b203bc00b0086 0xafc223825b036a 0x1b4408789410362)) (q (w 0xd4c37386e51336 0x7624b801c8123 0xbc457581c903f9 0x746438a811a7a) (w 0x4a2032c49700ca 0x14540ae40918122 0x8cc09d80910176 0x32bc00e80731672)))) (q (q (q (w 0x125c03280eb0232 0x2244012819d0f82 0x239c0c48c19104a 0xd419187e700ba) (w 0xf0c03b82130042 0x1bc3f3401d8016 0x7448b83230016 0x760058043004a)) (q (w 0x4cc03a853d1501 0x20944488025058e 0x17447381891832 0x124010800b006a) (w 0x20bc24b88d900ae 0x8619187e7003a 0x945ef8ce1178d 0x69c01089170d4a))) (q (q (w 0x1244178057092e 0x1f9c46c8323003a 0x35c417c800a803b 0x1dbc016400b803a) (w 0x863fd8130803b 0x964e084711a11 0xb0c412828316c5 0x258201ac00b1152)) (q (w 0x22dc2f985d3095a 0x241c68f87f30b66 0x19646c80578b32 0x192037c4dd0015) (w 0x2c9c01a800b09ba 0x19645489150c5e 0x96c2308a31012d 0x1d9c16584bf0a36)))))) (q (q (q (q (q (w 0x1e5449789410156 0x230c28189b50f1a 0x239c48b852b11b2 0x15f4482407580ba) (w 0x8ec37082bd018e 0x2b3c2e48b430856 0x24cc3d0866b1246 0x1d5c3a887550dae)) (q (w 0x49c48688c30596 0x174473852b0016 0x2a5203bc29b0c9e 0x241c13b821d149e) (w 0x13f427f850100ee 0x224465c8011122e 0x202406c8131021a 0x2c0b0899100ea))) (q (q (w 0x24bc165825680ef 0x4403b866d0f1a 0x236446181311972 0x193c02e88e70a56) (w 0x1d440480d9122e 0x1de00581611322 0x12cc0ae836f1255 0x24609c84a50886)) (q (w 0x183404884fd0e69 0x4e43e080b90902 0x17c03484a5020e 0x14ac46c80d900ee) (w 0x245c327805d11ce 0x5844c880751012 0x28e0c080778016 0x1f0444880b70ff5)))) (q (q (q (w 0x1d543d0818f1262 0x7ac63d88c4814f 0x9dc1068a91149e 0x29c1658907046e) (w 0x4c4412852d02c2 0x58a053c8e701b2 0xe143e082e702b2 0x13f41948945031e)) (q (w 0x20944738161014e 0x2de0b0815a814f 0x63c3e08069014d 0x28c40480b7122e) (w 0x2c02e8077104a 0x2c4a6800b09ba 0x293203bc0651152 0xa2448b40a3878e))) (q (q (w 0x742053c5270a56 0x1904480868f036a 0x1a9c09585cf0756 0xa6c2cc890700ea) (w 0x236400583071122 0x110407340db80ba 0x1e3438987610cd6 0x2fc280840681c3)) (q (w 0xcbc25f8461012e 0xe44070892f0156 0xa6c32786990726 0x114c32a85f6817f) (w 0xca43eb81ad07f2 0x190434780d90ce2 0x4ac2e783ab16b6 0x2fc48b86a70e82))))) (q (q (q (q (w 0x29c46180db1012 0xc1c4488599120e 0x17447388d90016 0x7641c281a881b7) (w 0x24bc534893d097e 0x240461087130e3a 0x241c353812b0b9e 0x174473829b0b32)) (q (w 0x14b464680e191b2 0xc1c44880db104a 0x36e02e88e70016 0x17447380a70601) (w 0x39e2cc80be814f 0x364098810d1122 0x230c48b80751012 0x17447388d90016))) (q (q (w 0x20240cc87c081d3 0x1a9c4c8838f052e 0x236406d80a701d2 0x594061830081d3) (w 0x4c43fd807301fe 0x1f0406c8261052e 0x22140c788091122 0x2364005891700ea)) (q (w 0x239c074882501b6 0x112c5b140c380ba 0x1a9c2bf890716b6 0x3a441280db0186) (w 0x12a40fa83008187 0x25409d828d01d3 0xe8c3b782f103e2 0x3640738891021a)))) (q (q (q (w 0x230c48b80751012 0x239c06d80a70016 0x241a04ac8d900ba 0x2544c8857f16b6) (w 0x2d5c0b2409581b6 0xbd41b78079070a 0xab40fc8647018a 0x16403087fb118a)) (q (w 0x202444887c101b2 0x245c03a8885031e 0x1d602e88e70016 0x384483834b1121) (w 0x209429680750afe 0x36c02e88e7012a 0x33144ea40758186 0x1d204ac3ab107e))) (q (q (w 0x22a4032807700de 0xf740aa8aa680cb 0x334098407587b2 0x29e0c787c080ef) (w 0xb0c1418825004e 0x3ac4548915164e 0x9e005894d00ca 0x4e405c860d0121)) (q (w 0x4c402f8069094a 0x13f4281880901b2 0x4943e040918016 0x1d9c2ab84810572) (w 0x19b43cb87950dae 0x264448b852b0c9e 0x239c46c829b02c2 0x2534013809100ba))))))) (q (q (q (q (q (q (w 0x22a403280eb0016 0x1f040348076804f 0x58425488090332 0xe8c17881ed03c6) (w 0x3ac45480271122 0x9e005894d00ca 0x3640988069014d 0x2c07581851012)) (q (w 0x25340328027104a 0x3212013c06f0016 0x1e4455340778f22 0x33fa05cc297161e) (w 0x2e41ce80850916 0x6643e0812f052e 0x53c40485530016 0x2582042c05d122a))) (q (q (w 0x1d046628b0d1722 0x3ac593808510f2 0xc1c4488101104a 0x18bc032800b1152) (w 0x21602e88e7122a 0x248c05486570f39 0x10ac5a189830de2 0x1e7434240a98202)) (q (w 0xf9439487450ef2 0x17b205cc401096e 0x1e1c0d98393012e 0x17443a381df15e2) (w 0xa6c48688c308ba 0x193c02e88e70a56 0x26540eb40c3920e 0xdea066c63307f6)))) (q (q (q (w 0x18cc066822b03ba 0xf342fc40db8aca 0x1744061802508ca 0x166c48080b901b6) (w 0x230c27e850103e6 0x209414d80eb121a 0x15dc04c864f0202 0x66440480d90902)) (q (w 0x245c2958599120e 0xc1c44888d90aa6 0x26602e88e70016 0x120404c82eb114d) (w 0x193c02e88e711b2 0x25043424099922e 0x1ca417287790e26 0x2e614d84010172))) (q (q (w 0xdec043813d02e5 0x30c066822b005a 0x40441280eb004a 0x2e400580d90aa6) (w 0x230c486852b0c9e 0x239c46c89170c66 0x241c2b2889100ba 0x28e051839c81c3)) (q (w 0x34405180e11a3d 0x1404281880901b2 0x209407584fd09fe 0x166404c87c10202) (w 0x2c183889111b2 0x15e204cc05d11ce 0x1b5c4a0844515de 0x19b43cb878d0e4e))))) (q (q (q (q (w 0x14ac327809901a3 0x3f448688c3122e 0x2c18388910206 0x293a04cc05d11ce) (w 0x7cc3eb8ad304a2 0x140c40480d90ce2 0x3863a086a709fa 0x240432689b305c9)) (q (w 0x1a9c02e812b18c6 0x2641d580e10602 0xc1c4488101104a 0x17447388d90016) (w 0x2144548065004e 0x241c09080a48133 0x3640f989010b2e 0x13f42818809007e))) (q (q (w 0x47a052c6670016 0x250416d844515de 0x1e5c3c687270dae 0x14ac32780a50cda) (w 0x224402e88e7121a 0x33a052c00b060e 0x3f40528917012a 0xc1c4488101104a)) (q (w 0x264005805d11ce 0x9c03288a9010a 0x33418e80da810b 0x30c2c68901006e) (w 0x209416c80eb0b36 0x193c05c89070202 0x230c486852b0b32 0x17447388d901b2)))) (q (q (q (w 0x9425485d30016 0x13fc2a98599120e 0x4c427e81f30a02 0x2454281880901b2) (w 0x3ac46c89170376 0x1744738101104a 0x117405440258016 0x1e1c11a8d3303b6)) (q (w 0x941c2839d1632 0x1404281880901b2 0x243446184fd09fe 0x2454327852b0536) (w 0x404412800b0376 0x34402e88e7122e 0x230c48b852b0c9e 0x245408180fd121a))) (q (q (w 0x239c08088250376 0x2d6c180402580ba 0x40441280251322 0x9602e88e711b2) (w 0x2564548ce31229 0xe8c0f980e905e1 0x1e4053409981b2 0x241c062836f02ca)) (q (w 0x36404c88250b32 0x25427e85031012 0x236445480251122 0x1940758027010a) (w 0xcc436d40a58016 0x12743a18773046a 0x241c04b85cd018a 0x229c297847f0b32)))))) (q (q (q (q (q (w 0x1d9c4918acf04b6 0x19b43c687951282 0x14ac04a864f014a 0x2c48688c3122e) (w 0x17447388d901d6 0x9c04280251122 0xc0204bc8a900ca 0x2bd41d2861b18c6)) (q (w 0x9444880970d4e 0x3ac454800b11b2 0x1bc042802700ca 0x23643178056804b) (w 0x2c454894d164e 0x1fc65c8176804f 0x11742a78d330fae 0x243446183851686))) (q (q (w 0x107202bc165122e 0xaec200847d0032 0x27344c180510366 0x1e7c0ed82030dae) (w 0x248c3c380fd0f46 0x13fc28080570d32 0x14ac48688c309fa 0xd5c1a6864f0536)) (q (w 0xd6440480d9145e 0x209446c83490016 0x239c48b8553110a 0x1d743b0401980ba) (w 0x6942958481114e 0x241c1c9870d0dea 0x236448685990d32 0x1a12028c9170a56)))) (q (q (q (w 0x12042cc88a70f36 0x11c11940578a56 0x1f04051807900b2 0x1b34008802d00ae) (w 0x230c367870d0ef6 0x236406c8553121a 0x54a023c91711ce 0x5da02cc4590e42)) (q (w 0x11742a78d33073a 0x5940af813b008e 0x36451785530886 0x243438686cd0022) (w 0xe740b940479186 0x2bcc03c808d02ae 0x117402b87c1052e 0x1b3c3bd80470652))) (q (q (w 0x3ac07e810300b2 0xd5c404801900a2 0x24543278359069a 0x22444428825004e) (w 0x49c486894d060e 0x941a488a90016 0x174473891711b2 0x13f40b58090804f)) (q (w 0x36451782b7114e 0x1e843b383591012 0x2c1ea83851246 0x941a488a902c2) (w 0xd448a852b004e 0x174473891711b2 0x764034820c808f 0x4040c782e30f82))))) (q (q (q (q (w 0x1e8c3938047104a 0x24541ea83851246 0x2c14d8161006a 0x14ac01283491152) (w 0x9c02e88e7122e 0x1a40018020808f 0x20940c780d90f82 0x202417383a30736)) (q (w 0x22440b0809506b2 0xd24454800b008e 0x15a001c027004a 0x2f143e08d3308ba) (w 0x193c22181f303e2 0x236406c81bb122a 0x2bcc03c8bc48043 0x117402b87c1052e))) (q (q (w 0x3ac3bd80210652 0x16440480510d9e 0xd641a683570032 0x20940dd89150c9e) (w 0x2c093890d110a 0x236401283491152 0x9c02e88e7122e 0x43404c40198006)) (q (w 0xe6c1ea402191b2 0x29c023c29700f2 0x3640b28021104a 0x2022028c4fd0043) (w 0x224404a83590042 0xd2401380030032 0x8600588a9004a 0xf5414b82d50519)))) (q (q (q (w 0x15e1d1810d05e2 0x1e7449989c50cd1 0x2841c284771246 0xa5c023848b07aa) (w 0x2094194818f0f82 0x2024028802100ae 0x224404a864f06b2 0x14ac01380030032)) (q (w 0xd24454800b122e 0xe02e88e7004a 0x18bc34f81f90069 0x6600188a9122a) (w 0x2dc2bf8089120d 0xc00c83591012 0x22a4005805d11b2 0x1072001c06f004a))) (q (q (w 0x1c4c39e82b50026 0x4e1c584031852 0x6614d896712e9 0x794380876d0b39) (w 0x1140d780130032 0x12cc1f783fd0ace 0x994039847b0946 0x93c0e58a45058e)) (q (w 0x32140dc806900ee 0x49c0d187c1034e 0x3f4075862f0a56 0x36429086bb0206) (w 0x23640cd8809122a 0x239c2a98885104a 0x2c48b800300ba 0x660d187c08027))))))))) (q (q (q (q (q (q (q (q (w 0x110c517805f058e 0x36429080130692 0x20940cd8809122a 0xc02e88e7110a) (w 0x542009c00b122e 0x3540358229039e 0x3640988521190a 0x1b5410089070032)) (q (w 0x20940cd88090026 0x236435d888501d6 0xb6447383c30016 0x17448a89170006) (w 0x2009c00b09ba 0xa6c1c5801306a6 0x14ac001800b024e 0x602e88e7122e))) (q (q (w 0x350a009c19b0005 0x2c54194402180c2 0xa3c5ef817c804b 0x2c06c89510562) (w 0xd61d98adc804f 0x9a023c5211909 0x9600183c3004a 0x8cc043813b02e5)) (q (w 0x1cc03c88c5190e 0x8401a8047004a 0x1f0408680d90ede 0x2c0c881a3104a) (w 0x154c02e80011122 0x600988090006 0x2c3388069058d 0x1f0400988090002)))) (q (q (q (w 0xc0c888250346 0x18bc290800c804f 0x26ac5798328801b 0xba40f88a030192) (w 0x1cc012405181b2 0x68c3e0800b00c2 0xc0c88825001a 0x3600080131012)) (q (w 0x4e4662807b1571 0x3465c88c500a2 0x400580d90216 0x68c3e080131012) (w 0x9c1008191104a 0x72012c0030786 0x124c03d8877001a 0x209400083b70356))) (q (q (w 0x4c40480250322 0x2c00181a30f82 0x2e5a000c00b079e 0xe2a084870526) (w 0x140de80f9111d 0x1d41b88a628017 0x137c3f5400d82f2 0x762cc888e8027)) (q (w 0x1f6a012c4d70001 0x90c47440278f1e 0x15e26d88d480a3 0x1f2202cc1190059) (w 0x67404d405f89be 0x1860c48c190a66 0xa1440e83450ffd 0x237c444829b091a))))) (q (q (q (q (w 0x1c6c32584d70c7e 0x1e6444e88eb0d72 0x4314805d00a2 0x1cc4a882c680cb) (w 0x684032406b80c6 0x19602e80010cea 0x1aac0cb893f1009 0x23bc48488a30c1e)) (q (w 0x1be00080050416 0x6ea03ac0f90179 0x1f0c3d987a902f2 0x1f9402240778002) (w 0x27b43ab81d90dae 0x207a022c52b0b56 0x11447b889f001a 0x12402a8077034e))) (q (q (w 0x100c000873f00ea 0x29aa022c06500de 0x2204057860f127e 0x11400088931116) (w 0x18fc0b789e4808b 0x1e9c0cf880080ab 0x1de0bc834480eb 0x1fe44f819f0f65)) (q (w 0x1dc307893f104d 0x403a807f015a 0x194201873f0182 0x1dc006880a80eb) (w 0x19345a988a0801b 0x9c42e386810b2a 0x22c0ec87a1070a 0x14844f687551272)))) (q (q (q (w 0x1fdc29585ab008e 0x4006889f1156 0x69c03280f90806 0x11e0bc83de801b) (w 0x209c3f6881706e6 0x1cfc03a81a7001a 0x2ec03284030002 0x18f4057400d8182)) (q (w 0x3444988810fea 0x402a80450182 0x1aac03e404580de 0xd240b0804680df) (w 0x116000806f008a 0x1d5c49c8197044d 0x344f684bf03c2 0x14ac201829b01f2))) (q (q (w 0x227c45188a51102 0x1540328005008a 0x132006c00100de 0xa6c07c804903b2) (w 0x225404f821d0412 0x5e45b689190046 0x4314806502c2 0x17044418686808b)) (q (w 0x19640008639144a 0x11444f88ab115a 0x106c006806f00aa 0x160c534400d8002) (w 0x116295892f0156 0x34023c27f12ad 0x3600084d70002 0x28ec41080771009)))))) (q (q (q (q (q (w 0x400288ef009e 0xf72026c065024e 0x1be505804f870a 0x3d203ac34907bd) (w 0x199c02280310f1a 0x1dc400403181f2 0x1bc0608031103e 0x134201873f00ea)) (q (w 0x58402a860300ca 0x1cc2018c00102f2 0x222c0cb87f500ee 0xc600080550062) (w 0x1c4c39387a10029 0x1d5c3a887550dca 0x172c07c85ab008a 0x22042958403002b))) (q (q (w 0xc444f88a3114a 0x180c032864f000a 0x4023800100aa 0x1dc4144031801a) (w 0x23e40cb880d0316 0x116000817916da 0x67c09482f30f65 0x59c33883990dd2)) (q (w 0x1a1c07c88ad114a 0x17542458a9a809b 0x16c64480070832 0x67c3d982c7001e) (w 0x19c4000800500ba 0x13405d88ad0836 0x1a1c03281970fee 0x18a4022889f1102)))) (q (q (q (w 0xc4006800100aa 0x52018c001008e 0xaaa00ac64f0a56 0x69c10e80350126) (w 0xd40318308806b 0x464035802c806b 0x1fdc3b787b3006a 0x38c02c8034808b)) (q (w 0x1fdc3b787b3008a 0x18fc0b7819f0d0e 0x17420180151102 0x1445188a5112e) (w 0x19445681970002 0x1a8435c8955113e 0x135c00680010062 0x122c2f3400d8002))) (q (q (w 0x1c045805b0bb2 0xdf41f18367058e 0x149c47b8521034e 0x184400881f0f76) (w 0x65451e819d097e 0x3e402e841b0806 0x170c478800511de 0x1c943aa87270f46)) (q (w 0x18a4006806517aa 0x1e8c2e18d030002 0x2f5439287270eaa 0x56032800d0002) (w 0x14018c1a111dd 0x11cc00640458002 0x170444182b2808f 0x68447b88010cb2))))) (q (q (q (q (w 0x40068195008e 0x2d4c30b8bbe808f 0x8c4068521194a 0x8e00681951232) (w 0x288a026c1a10019 0x1661bd85d5162e 0x8a023c015008d 0x5402280470c72)) (q (w 0x2342011c00d0002 0x400684db0342 0xe3416340238046 0xac04086e90ce2) (w 0x49c2b88719011e 0x122c2fc404581f2 0x69c00780070baa 0x200401580810ce2))) (q (q (w 0x11405d80c1009a 0x34032812708e6 0xa8a007c0150046 0x18a41e989cf0baa) (w 0x361a00ac8790c72 0x154012800d001e 0x2cec47b400f8002 0x18444540239126)) (q (w 0x8c0d0819511e2 0x3c35b86ab001a 0x34239800100ca 0x400786b70d42) (w 0x9600280568047 0x1aa008c0110059 0x1dbc01a8c9d01c6 0x684047802b0102)))) (q (q (q (w 0x1a84006812700ba 0x5bc31f800f0d6e 0x1664006c0010046 0x29940a78820801f) (w 0x62c09385991146 0x2fc14b89d28047 0x2c3df86b90a62 0x14ac30188a3111e)) (q (w 0x1940118123033e 0x16640068001000a 0xfc450400b801a 0x9fc44d88a30b2e) (w 0x3400080050016 0x8e26b88ee8017 0x3c00080050016 0x226c270889e8057))) (q (q (w 0x4005802b04fe 0x8c59d801c8017 0x14032800d0016 0x7600685990002) (w 0xc2a015c0250001 0x1942d38887007e 0x34005801d0056 0x165c01f88ec8017)) (q (w 0x168a015c4d711a2 0x2e000801d0016 0x1c045807b05ad 0x1d041d58691149e) (w 0x62c14b882115a6 0x28ec402819f0f7e 0x228c4858bbb016a 0x2c0938001000a))))))) (q (q (q (q (q (q (w 0x40028023001e 0x2d6200ec00d0b32 0x4002890b0b22 0x741e182170016) (w 0x342cc8127001a 0x1160008025003b 0x11e46e803f1205 0x165c02385910819)) (q (w 0x7413f82170016 0x114093800d0002 0x228c35c88fc8017 0x14314800b0c7e) (w 0x1401181a10002 0x3e007800b8002 0xfc45085970019 0x3c13f889b0016))) (q (q (w 0x353a00ec1a10002 0x740154045807e 0x4006800b001e 0x3600081bd0017) (w 0x412007c9dd19f5 0x1f1c00785eb009e 0x137c3e9816100ee 0x9c295896b0002)) (q (w 0xc7a00ec05d0016 0x2c000802b8d72 0x742ca8aec808f 0x340008013008e) (w 0x1a74222401d8016 0x2df2023c29b0572 0x14841b381bf05ee 0x426f87c70c52)))) (q (q (q (w 0xd4c023404d8016 0x40c389804d0fd2 0x1aec0cd8c2901fa 0x1543e8852b0716) (w 0x3400084df0fd6 0x1740058027003a 0x1aac00585ea809b 0x1c4c023404f8002)) (q (w 0x1aec61480fd0206 0x14ac0cd83530716 0x131402e800b004e 0x4009800b0002) (w 0x3400e804d009e 0x46400840578016 0x9ac15f829f018e 0x1ca411d83bd0dbe))) (q (q (w 0x13fc07689830e16 0x11042e481171246 0x1d843d089870cd6 0x1d5439c86d71266) (w 0x1dfc3ab8751125e 0x40b7863f06a6 0x17400580270a56 0xd404040118c9e)) (q (w 0x100c2a984bf01d6 0x165400840358a56 0x66c3e3876f006a 0x137c0b787e30fd6) (w 0x13402780570c7e 0x9c00e800d0002 0x1f42006c05d0016 0xac008c4df00aa))))) (q (q (q (q (w 0x4c02f84030e7e 0x1740058027037a 0x137c4e440138002 0x3400980010016) (w 0x42cc81bc801b 0x3600680138016 0x1b4a00ec5990fc1 0x148c139402b92d6)) (q (w 0x5429387d50f92 0x174005802710f2 0x344a00ac0010d42 0x16dc2b980590ce2) (w 0x51c2ca87df0382 0x18e42938b911566 0xac35084df037a 0xd6000800b001a))) (q (q (w 0xe1411e8231000d 0x1c9c22282dd035e 0x12fc27687570e26 0x17400580270002) (w 0x164103404d8536 0x19ac0d382c70b5e 0x246c0d185fd0f4a 0x1c4c36b892f0f2e)) (q (w 0x13407e8103008e 0x1f1c33885950fbe 0x18a45b680350336 0x4400a87e906a6) (w 0x17401381bd0806 0x3401586a109be 0xac60280010016 0x400684df0016)))) (q (q (q (w 0x6dc005895b0026 0xa8a000c0010016 0x2b44016400b8a3a 0x3624a829710d6) (w 0xa82008c54500a5 0x70a001c6a50006 0x914003401389b2 0xf2c5df4015945e)) (q (w 0x9e00081c50632 0xae00083631751 0x9e00080df004d 0x2cc30785d3182d) (w 0xac2908363160e 0x54445b809d0002 0x241c41285650dfe 0x256436a88850b66))) (q (q (w 0xae000802706b6 0x224400082210601 0x9c4ac84df0056 0x6444fd8824804f) (w 0x315c5d683650016 0x9c26f89170d36 0x2e009878f0002 0x133c0058d151151)) (q (w 0x2e000803915ce 0x8cc013c001045d 0x1044148821b06f6 0xd6c32285650dfe) (w 0x13d4016402b8002 0x82410e80370dfa 0x7141ad81610c92 0xa2a01ac001031a)))))) (q (q (q (q (q (w 0x16c15740478d66 0x13600081bf03ce 0x11a027c0010239 0x133448a40478002) (w 0xbec2668d7c80a7 0x40e2804680ab 0x1334182805300aa 0x14c0278300808f)) (q (w 0x1334023803f11b2 0x2c01f84b8808f 0x1764227404f808e 0x196c1f0837b090e) (w 0x1ac466583770c32 0x13c47a85130b66 0x1bf2027c001122a 0x119c137827b03da))) (q (q (w 0x5c0e2863f054a 0x164448c40538002 0x23dc00289090b4e 0x22aa02ac001002e) (w 0x14c4498055006a 0x2c3f4804700a2 0xfc53b4035809e 0xd601a804f000a)) (q (w 0x83c025808f1a29 0x426b86ab001e 0x2e01a804f0016 0x403383f10701) (w 0xf2c16682d3054e 0x199c1ad80df0632 0x4007c1c50016 0x301c13640358fce)))) (q (q (q (w 0x13e01c87e6808f 0x1e4a01ac001006a 0x2f7c29240518002 0x1b8c666813d148a) (w 0x7344c4405382ea 0x30fc62e40558002 0x77c2d7813b1376 0xc5c20985f11356)) (q (w 0xb6400a848b0bbe 0x199c33f85530d7e 0x163423d8b4080af 0x7dc522820507de) (w 0xda41e285750ba6 0x14c02b8349058a 0x2c33f82d906b6 0x159426e88d90716))) (q (q (w 0x154016808703e2 0x406f80510042 0x1b540cd89071012 0x1ce43938933139a) (w 0x236441287c101d6 0x1a643d1879d0f3e 0x14ac1c58bb30346 0x22a400584dd110a)) (q (w 0x1f9c01a84630026 0x8610f81428027 0x4e000804f0025 0x3e0008039001d) (w 0x401c803b1151 0x40e68a2c806b 0x11b423885430077 0x15945fb81ff1096))))) (q (q (q (q (w 0x236416c8599120e 0x12d401a8825122e 0x4c0078bab09ba 0x34c169400f8fce) (w 0x63412f4013843e 0x68400740358002 0x2b240bd404f91ea 0x2e2c1d38267022a)) (q (w 0x58412082090c92 0x13c454818d006a 0x71411e88f505b2 0xaba015c0010056) (w 0x4024882f034e 0x239c264802a8093 0xac09385ee8057 0x4a027c03f001e))) (q (q (w 0x332410440138002 0x4c0b08649043a 0x41ad81c5031a 0x5141f8823280a3) (w 0xcdc3eb8611179e 0x4b406b8b910e1e 0x245c41286a519c2 0x41c2838b0712)) (q (w 0x32c517801e80a7 0x39200fc0010582 0x14dc299801f0692 0x65400889170d32) (w 0xb643018043007a 0x1e342a9890d024e 0x100c503819d0f82 0xac00580f911b2)))) (q (q (q (w 0x8f4029800f007e 0x46000804f038a 0x1cf433780290839 0x16341ff8a070f1a) (w 0xd241b481e90092 0x14545ca801f0bca 0x67401e81950f82 0x149c29b8533104a)) (q (w 0x245c1f78699110a 0x2dac00182190b5e 0x14c00889070aca 0xb64301800b047a) (w 0x236448681c5024e 0x3c01f802b01f2 0xe000804f0aa6 0xe00180511151))) (q (q (w 0x4fc11987ad0059 0xca4111815f004e 0x1bfc1ad82c1005e 0x191420885650076) (w 0x15b400940118002 0x32ec60a8d35118a 0x9c35782330ba6 0x1bfc17f83290c92)) (q (w 0x241c2b284110c8a 0xd6c33f86bf0b32 0xb0446c800b0cce 0xf0c108803f0992) (w 0x3c093800305b2 0x15fc001400b8002 0x197c260401f807e 0xbfc5fb85cf03fe)))))))) (q (q (q (q (q (w 0x2c48b801f120e 0x241a005c00305b2 0x2c45485990022 0xfc40488d90006) (w 0x13a4010802c8017 0x151c08a811b098e 0x159425082ff0076 0x5345c580010c8a)) (q (w 0x239c00f89070016 0x1632005c8e7060a 0x4603880370826 0x3c09386730015) (w 0x15b4563401f807e 0x18543b184b3084a 0x4160835b0c26 0x162c52281fa8043))) (q (q (w 0x4624f8c150022 0x174c2e883690029 0x1f0424b80210022 0x6241088825033a) (w 0xb0409382d90786 0x12d42b2803b0a2a 0x1664483801f11ea 0x2364001800f0016)) (q (w 0x1a008c001007e 0x2e542fc84f70ba2 0x5940418297092e 0x22a435e802f08d2) (w 0x159437f803b0022 0x23640018599120e 0x23d40588515007e 0x4600082c1003e)))) (q (q (q (w 0x1f0424b801b161d 0x65c47a86bd0326 0x1bfc4428825073a 0x4440481951152) (w 0x23640058599120e 0x40078003007e 0x20240cb88f50162 0x138a00ac00f0022)) (q (w 0x7fc10884e91076 0x4ac3208a1517ee 0x49c16c8015122e 0x2c2cc8907096a) (w 0xfc46c8003001e 0xb2001c0010022 0x8741048649006e 0x37411f89ea8017))) (q (q (w 0x40f681d50412 0x4c363802d001f 0xd6c0e281d508ce 0x2a008c001054a) (w 0xd6c0e2801302c2 0x3c462400b8002 0x75423380130d8e 0x2244152835b038a)) (q (w 0x23642cc80010006 0x22441108907007e 0x2e8c001c0010006 0x562668002801f) (w 0x3c00a81710005 0x5c005889c801f 0x6e0008003099a 0x6c00a870311c5))))) (q (q (w 0x3c0018005007e 0x2040268368801f 0x4c01684df011e 0x5c324835b038a) (w 0xa1a00ac0010006 0x41b4835d037e 0x1b6426b80148037 0x40018017038a)) (q (w 0x137c00e895a802b 0x7600a8003000a 0x742cc81a10089 0x135c0188003002a) (w 0x5600e8003000a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,53),(1,2031845),(2,2040039),(3,14631420108),(4,12281454644),(5,125907034898472),(6,7416460399781033951377),(7,1876054),(8,15369429032),(9,134152767963283),(10,1876033),(11,136901613223976),(12,136349106315329),(13,6973698012364137357352),(17,136904633532512),(18,16710942792),(22,9798992004),(23,106115556941876),(25,136350045282329),(26,106113879220264),(28,12953264180),(30,136349912072257),(31,1876169),(32,1013389640147730472),(35,16643784728),(37,136902151184436),(52,84122371432488),(54,1116979577530015799),(78,136349911621697),(86,136905708019752),(101,103365100068916),(114,63140905975320217622819762066220875804),(165,95118829191208),(176,12953460776),(198,106115287646248),(211,11879456808),(222,16710942744),(226,125905154768936),(233,1026915284114505769),(263,140754468184116),(278,1148544913673281576),(281,12483674284),(284,139104865755329),(291,314474552489432276284576555037),(293,1035933472310951977),(294,138554371768461),(308,828757448319205416),(314,1026920777511411766),(315,1040432680737505320),(319,16711688264),(320,1013416031648415919),(334,1026875694917255192),(339,12550823988),(352,10537312308),(360,9002857885867223187508),(375,15301525545),(382,136352864460901),(391,900825485503406144),(396,101715093651496),(400,136902083346496),(404,14832746653),(410,136902620020800),(415,2007092),(418,1121502422436667549),(419,1843272),(423,16712114228),(429,16443547700),(436,103915527053364),(491,6510149697),(516,1116972981668618280),(527,136350045577241),(529,126454038568984),(530,828760199649271860),(531,139100570230836),(532,136349911621657),(537,9445602261633114185780),(545,990895282786115731),(552,140200686059572),(577,136354073288905),(617,136902620020760),(629,140204444229684),(631,136904500232278),(693,136904567169207),(706,7674638263315883761806),(721,16710893640),(723,38387195238940657437827097),(804,125906430500916),(808,1013416031379775540),(865,136905708019764),(876,1031427681110229044),(910,3383607),(952,14362132566),(987,1026930673116053545),(1031,1148524020469325969),(1090,69824827285535),(1147,138555176222816),(1172,136905774383158),(1184,3383679),(1197,589848),(1260,6913040408),(1283,15237402456538739040278),(1298,864776896872185881),(1303,986391683158745236),(1330,1035913686403563617),(1331,106115154288692),(1336,16912449560),(1365,1720444885033402430),(1401,932341890560434316),(1409,136352864444457),(1433,1035953271506206761),(1455,126459138613289),(1462,140204444647608),(1481,16643702808),(1501,136905774579814),(1506,7121289990348714901663),(1519,923334691171475592),(1521,9445602261634255274141),(1548,38388006882169101775986713),(1618,1144039658134233161),(1621,136354474762265),(1632,139646433271849),(1635,136349106315289),(1679,136354743263273),(1692,127001042673703),(1701,15034032224),(1707,136354542166057),(1719,16644841544),(1726,136352327540761)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2730340 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x137c00b800b0fa5 0x134c2cc80010006 0xc00a81bd007e 0x1b6400d8a24803b) (w 0x2c0098649005a 0x541ad81c5002e 0x4e0008003003a 0x67c41084330f7d)) (q (w 0x1b0c35c8bbb110a 0xcd42cc88a30096 0xc002803f0026 0x4007801d002a) (w 0x5c0058320801f 0x8a009c0010006 0xfc19a80130b32 0x540078003000a))) (q (q (w 0x2c2cc8334801f 0x12c002888f007e 0x5400780031102 0x92c19a400b8002) (w 0xfc2b58011002a 0xe001800b000a 0x62c3e0880f1049 0x4168400b833e)) (q (w 0x46000804a801f 0xd3a009c0010581 0x419f40158002 0x7600082a68037) (w 0x109200fc00106d1 0x422840218002 0x9e000820e8047 0x32a014c00109d5)))) (q (q (q (w 0x4533402b8002 0xc60008426805b 0x1942017c001005d 0x400b40378002) (w 0xe60008038802f 0x63201dc0010631 0x4004403f8002 0x10e000814a8013)) (q (w 0xa72022c00104d1 0xfc01b40018002 0x3e017800e806f 0x245200ec01d0465) (w 0x6845c9404991ee 0x2f12025c8f51152 0xd40218161005e 0x4c0074035807e))) (q (q (w 0x62c3f3400f8036 0xd4412401b8072 0x1f9a00dc8f50036 0x6c4048039032e) (w 0x12c17788f50037 0x10e26680358006 0x10c01a800309dd 0x10e0018900806b)) (q (w 0x91a01dc03b0fcd 0x10a025c8090a06 0x169c454404d93b2 0x22a2027c035009a) (w 0xec01888090336 0x74010403194e2 0x6200ec277008a 0x12c00cc01d00d2))))) (q (q (q (q (w 0x1f9c01a88a9120e 0x35f4027803b0062 0x260048890803b 0x1f7a00ec01d1152) (w 0x8600284df0846 0x136c18740318006 0xc2022c8a11146 0xc00280450342)) (q (w 0x1374581401d803a 0x743f380031202 0xc01080319afa 0x1400e8b330342) (w 0x1f9a00ec0030062 0x6c00e40218072 0xc6010801c8037 0xbc221800d198d))) (q (q (w 0x161403981d2808b 0x340468af30056 0xca40cf87c1052e 0xbc5178483008a) (w 0x20240098885104a 0xc42728003032e 0xd400e8039096a 0xb4214400d8036)) (q (w 0x7400680211122 0x42ca81bc801b 0x6001827f0786 0x6e00181971005) (w 0x6c2ca81971009 0x140568615001e 0xd14532400f8022 0x3c2cc88851042)))) (q (q (q (w 0x9fc00880050072 0xd400e800d0002 0x18fc13a89288003 0x3e13f8003015a) (w 0x166c001859911f5 0x413f8005001e 0x168a000c01d001a 0x1447788ed0b2a)) (q (w 0x447a80030002 0x2006c4c90003 0x135c000400f89b2 0x2f8a008c0031202) (w 0xfc35e802f0502 0x5040af401b82c2 0x174400f8233000e 0x93403c85f50ba6))) (q (q (w 0x69c24b804117be 0x138446740078006 0x3447387710b2a 0x1f9a006c0110002) (w 0x1b4006400f801e 0x110c2048006803b 0x3940ce83490f82 0x230c48685530f1a)) (q (w 0x4c28a814d122a 0x34e455540078002 0x1c744a08a0705c2 0x1c0ca88088027) (w 0x306429b85330026 0x16546b74007920e 0x3e400380110002 0xf2003c01d0716)))))) (q (q (q (q (w 0x1ac411c88a9004e 0x49c00085530092 0x4c33380068027 0x1e004800d001e) (w 0x6c40480370065 0x3c00388a90002 0x135c00080111aae 0x5c01d40018002)) (q (w 0x13426a8caa800f 0x62004c04305fa 0x2448387e7000e 0x11c003c1a1013a) (w 0x241c116841e801b 0x1c47a89170012 0x242a003c001001a 0x1c004c005194a))) (q (q (w 0x136c46e80030002 0x5c5b68001000e 0x245a003c007002a 0xfc011400d8002) (w 0x3600680071152 0x5400b8b6d1159 0x1e0008007001a 0x32007c4db0019)) (q (w 0x237400180010012 0x340148001001e 0x33044814007800e 0x60018001000e) (w 0x10a426d802f0015 0x256c00084db1152 0x92000cd4b07ae 0x1c00088d90f6e)))) (q (w 0x1a000c3470006 0x16002800316be 0x140018d1f000d 0x2) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h28 h44 h52 h58 h59 h60 h64 h81 h106 h108 h120
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2730340 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3952,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z989,Z1770,(R u57 Z2928 57)⟩,⟨⟨Z293,Z4050,Z293,Z293⟩,(R u120 Z1217 120),Z2029,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z531,(R Z4145 u60 60),Z531,Z531⟩,Z1423,Z2343,Z3506⟩,⟨(R u16 Z779 16),Z1550,Z2607,Z3835⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3974,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1045 21),(R u108 Z1849 108),(R u121 Z2944 121)⟩,⟨⟨(R Z403 u80 80),Z4071,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u57 Z1248 57),(R u121 (R u106 Z2093 106) 121),(R u120 Z3295 120)⟩,⟨Z560,Z1440,(R u106 Z2374 106),Z3575⟩,⟨(R u16 Z796 16),Z1584,(R u37 (R u21 Z2716 21) 37),Z3885⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4005,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1106 85),(R u37 Z1908 37),(R u121 Z3036 121)⟩,⟨⟨Z471,Z4090,Z471,Z471⟩,Z1315,(R u108 Z2201 108),Z3317⟩,⟨Z654,(R u85 Z1488 85),Z2416,Z3654⟩,⟨Z922,Z1605,Z2797,(R Z3915 u60 60)⟩⟩,⟨⟨⟨Z178,Z4029,Z178,Z178⟩,(R u85 Z1157 85),(R u37 Z1970 37),(R u121 Z3144 121)⟩,⟨⟨Z502,Z4125,Z502,Z502⟩,(R (R Z1366 u28 28) u59 59),(R u108 Z2266 108),Z3420⟩,⟨(R Z721 u80 80),Z1530,(R Z2485 u80 80),Z3758⟩,⟨Z954,(R u37 (R u1 Z1672 1) 37),Z2852,Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3958 u60 60),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1016,Z1785,(R u121 Z2932 121)⟩,⟨⟨Z332,Z4055,Z332,Z332⟩,(R u120 Z1221 120),Z2046,(R Z3237 u59 59)⟩,⟨⟨Z541,Z4152,Z541,Z541⟩,Z1427,Z2358,Z3521⟩,⟨(R u16 Z783 16),Z1559,(R Z2641 u116 116),Z3866⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3980,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1060 85),(R Z1867 u116 116),(R u121 (R u106 Z2975 106) 121)⟩,⟨⟨(R u1 Z417 1),(R Z4076 u60 60),(R u1 Z417 1),(R u1 Z417 1)⟩,(R u121 Z1271 121),(R u121 Z2106 121),Z3300⟩,⟨(R (R Z589 u28 28) u44 44),Z1444,Z2383,Z3591⟩,⟨(R u21 (R u1 Z842 1) 21),Z1588,(R u101 (R u85 Z2742 85) 101),Z3897⟩⟩,⟨⟨⟨Z141,Z4015,Z141,Z141⟩,(R u85 Z1110 85),(R u101 Z1932 101),(R u108 Z3097 108)⟩,⟨⟨Z486,Z4100,Z486,Z486⟩,Z1328,(R u108 (R u106 Z2250 106) 108),Z3321⟩,⟨(R Z669 u69 69),Z1500,Z2424,Z3666⟩,⟨Z926,Z1634,Z2823,Z3919⟩⟩,⟨⟨⟨Z184,Z4034,Z184,Z184⟩,(R u85 Z1168 85),(R u101 Z1987 101),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z506,Z4131,Z506,Z506⟩,Z1375,(R u37 Z2278 37),Z3437⟩,⟨Z750,Z1537,Z2574,Z3763⟩,⟨Z968,(R u101 (R u65 Z1698 65) 101),(R u120 Z2889 120),Z3938⟩⟩⟩,⟨⟨⟨⟨Z35,Z3963,Z35,Z35⟩,Z1029,Z1808,(R u121 Z2936 121)⟩,⟨⟨Z343,(R Z4062 u60 60),Z343,Z343⟩,Z1225,Z2052,Z3260⟩,⟨⟨Z548,Z4158,Z548,Z548⟩,Z1432,(R u106 Z2366 106),Z3546⟩,⟨(R u16 Z787 16),Z1566,(R Z2645 u116 116),Z3875⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3987,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1068 85),(R u101 Z1891 101),(R u121 Z2979 121)⟩,⟨⟨(R u65 Z437 65),Z4080,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1288,(R u108 (R u106 Z2158 106) 108),(R u120 Z3304 120)⟩,⟨(R Z612 u80 80),(R u21 Z1461 21),Z2392,Z3613⟩,⟨Z894,Z1595,(R Z2776 u56 56),Z3902⟩⟩,⟨⟨⟨Z157,Z4020,Z157,Z157⟩,(R u21 Z1130 21),(R u101 Z1936 101),(R u57 Z3111 57)⟩,⟨⟨(R u106 Z492 106),Z4105,(R u106 Z492 106),(R u106 Z492 106)⟩,Z1337,(R u108 Z2255 108),Z3331⟩,⟨(R u16 Z683 16),Z1512,Z2430,Z3718⟩,⟨(R Z931 u81 81),Z1645,(R u120 Z2838 120),Z3924⟩⟩,⟨⟨⟨Z191,Z4038,Z191,Z191⟩,Z1180,(R u101 Z1997 101),Z3193⟩,⟨⟨Z518,Z4135,Z518,Z518⟩,Z1388,(R u101 Z2310 101),Z3449⟩,⟨Z766,Z1541,(R Z2589 u116 116),Z3816⟩,⟨Z972,Z1750,(R u120 (R Z2906 u116 116) 120),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3968,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1039 u116 116),Z1815,(R u121 Z2940 121)⟩,⟨⟨Z353,Z4066,Z353,Z353⟩,Z1235,Z2059,Z3291⟩,⟨⟨Z555,Z4167,Z555,Z555⟩,Z1436,Z2370,Z3569⟩,⟨(R u16 Z792 16),Z1577,(R u52 Z2657 52),Z3880⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3997,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1081 21),(R u101 Z1896 101),(R u121 Z3026 121)⟩,⟨⟨Z455,Z4086,Z455,Z455⟩,(R (R Z1311 u28 28) u58 58),(R (R Z2191 u44 44) u59 59),(R u120 Z3308 120)⟩,⟨Z645,(R u85 Z1481 85),Z2401,Z3619⟩,⟨Z903,Z1599,(R u120 Z2793 120),Z3908⟩⟩,⟨⟨⟨Z172,Z4025,Z172,Z172⟩,(R u21 Z1142 21),(R u101 Z1941 101),(R u121 Z3132 121)⟩,⟨⟨(R u106 Z498 106),(R Z4111 u60 60),(R u106 Z498 106),(R u106 Z498 106)⟩,Z1341,(R u108 (R u106 Z2262 106) 108),Z3341⟩,⟨Z717,Z1519,Z2464,Z3737⟩,⟨Z936,(R Z1655 u80 80),(R u120 Z2842 120),Z3928⟩⟩,⟨⟨⟨Z287,Z4043,Z287,Z287⟩,Z1213,Z2009,Z3208⟩,⟨⟨Z522,Z4140,Z522,Z522⟩,Z1392,(R u101 Z2322 101),Z3491⟩,⟨(R Z774 u80 80),Z1545,(R Z2593 u116 116),Z3824⟩,⟨Z982,(R u106 Z1756 106),(R u120 (R Z2910 u116 116) 120),Z3947⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3953,(R u65 Z19 65),(R u65 Z19 65)⟩,Z990,Z1773,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R Z296 u69 69),Z4051,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u120 Z1218 120),(R u120 Z2043 120),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z532,Z4147,Z532,Z532⟩,Z1424,Z2345,Z3512⟩,⟨(R u16 Z780 16),Z1551,Z2613,Z3840⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3975,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1046 21),(R u108 Z1853 108),(R u121 Z2945 121)⟩,⟨⟨(R Z404 u80 80),Z4072,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u57 Z1251 57),(R u121 (R u106 Z2096 106) 121),Z3297⟩,⟨Z562,Z1441,Z2375,Z3577⟩,⟨(R u16 Z797 16),Z1585,(R u37 (R u21 Z2719 21) 37),Z3886⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4006,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1107 85),(R u37 Z1910 37),(R u121 Z3038 121)⟩,⟨⟨Z473,(R Z4097 u60 60),Z473,Z473⟩,Z1319,(R u108 Z2204 108),Z3318⟩,⟨Z657,(R u85 Z1490 85),Z2417,Z3661⟩,⟨Z923,Z1606,Z2799,Z3916⟩⟩,⟨⟨⟨Z179,(R Z4031 u60 60),Z179,Z179⟩,(R u85 Z1159 85),(R u37 Z1972 37),(R u121 Z3150 121)⟩,⟨⟨(R u106 Z503 106),Z4126,(R u106 Z503 106),(R u106 Z503 106)⟩,(R Z1367 u59 59),(R u108 Z2269 108),Z3424⟩,⟨Z722,Z1532,Z2511,Z3759⟩,⟨Z956,(R u37 (R u1 Z1677 1) 37),Z2858,Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3959,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1017,Z1797,(R u121 Z2933 121)⟩,⟨⟨Z334,Z4056,Z334,Z334⟩,Z1222,(R u120 Z2047 120),Z3241⟩,⟨⟨Z543,Z4153,Z543,Z543⟩,Z1429,Z2359,Z3522⟩,⟨(R u16 Z784 16),Z1560,(R Z2642 u116 116),Z3868⟩⟩,⟨⟨⟨Z87,Z3981,Z87,Z87⟩,(R u85 Z1062 85),(R u37 (R Z1888 u5 5) 37),(R u121 Z2976 121)⟩,⟨⟨(R u1 Z421 1),Z4077,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u121 Z1274 121),(R u108 (R u106 Z2145 106) 108),(R u120 Z3301 120)⟩,⟨(R u108 Z600 108),Z1445,Z2388,Z3602⟩,⟨(R u21 (R u1 Z847 1) 21),Z1589,(R u101 (R u85 Z2745 85) 101),Z3898⟩⟩,⟨⟨⟨Z150,Z4017,Z150,Z150⟩,(R u85 Z1111 85),(R u101 Z1933 101),(R Z3100 u116 116)⟩,⟨⟨Z488,Z4101,Z488,Z488⟩,Z1331,(R u108 (R u106 Z2251 106) 108),Z3322⟩,⟨(R Z670 u69 69),Z1501,Z2426,Z3668⟩,⟨Z927,Z1637,Z2824,Z3920⟩⟩,⟨⟨⟨Z185,Z4035,Z185,Z185⟩,(R u85 Z1169 85),(R u101 Z1988 101),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z512,Z4132,Z512,Z512⟩,Z1378,(R u37 Z2281 37),Z3439⟩,⟨Z762,Z1538,Z2577,Z3773⟩,⟨Z969,(R u101 (R u65 Z1703 65) 101),(R u120 Z2894 120),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3964,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1036,Z1810,(R u121 Z2937 121)⟩,⟨⟨Z346,Z4063,Z346,Z346⟩,(R u120 Z1226 120),(R u120 Z2053 120),Z3261⟩,⟨⟨Z550,Z4161,Z550,Z550⟩,Z1433,(R u106 Z2367 106),Z3563⟩,⟨(R u16 Z788 16),Z1571,Z2646,Z3876⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3989,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1892 101),(R u121 (R u106 Z2980 106) 121)⟩,⟨⟨(R u65 Z443 65),Z4083,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1305,(R u106 Z2168 106),(R u120 Z3305 120)⟩,⟨Z618,Z1470,Z2394,Z3614⟩,⟨Z897,Z1596,(R u120 Z2790 120),Z3903⟩⟩,⟨⟨⟨Z158,Z4021,Z158,Z158⟩,(R u21 Z1131 21),(R u101 Z1937 101),(R u57 Z3112 57)⟩,⟨⟨(R u106 Z495 106),Z4106,(R u106 Z495 106),(R u106 Z495 106)⟩,Z1338,(R u108 Z2259 108),Z3333⟩,⟨(R u16 Z684 16),Z1513,Z2435,Z3719⟩,⟨(R Z932 u81 81),Z1647,(R u120 Z2839 120),Z3925⟩⟩,⟨⟨⟨Z284,Z4040,Z284,Z284⟩,Z1182,(R u101 Z1998 101),Z3205⟩,⟨⟨Z519,Z4136,Z519,Z519⟩,Z1389,(R u101 Z2311 101),Z3465⟩,⟨(R Z771 u80 80),Z1542,(R Z2590 u116 116),Z3820⟩,⟨Z979,(R u106 Z1752 106),(R u120 (R Z2907 u116 116) 120),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3969,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1040 u116 116),Z1818,(R u121 Z2941 121)⟩,⟨⟨Z395,Z4067,Z395,Z395⟩,(R u57 Z1239 57),Z2064,(R u120 Z3292 120)⟩,⟨Z556,Z1437,Z2371,Z3570⟩,⟨(R u16 Z793 16),Z1580,(R u52 Z2663 52),Z3881⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3999,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1083 21),(R u101 Z1898 101),(R u121 Z3027 121)⟩,⟨⟨Z459,Z4087,Z459,Z459⟩,(R (R Z1312 u28 28) u58 58),(R (R Z2193 u44 44) u59 59),Z3309⟩,⟨Z647,(R u85 Z1482 85),Z2411,Z3620⟩,⟨Z906,Z1600,(R u120 Z2794 120),Z3909⟩⟩,⟨⟨⟨Z173,Z4026,Z173,Z173⟩,(R u21 Z1144 21),Z1957,(R u121 Z3137 121)⟩,⟨⟨Z499,Z4112,Z499,Z499⟩,(R (R Z1363 u28 28) u59 59),(R u108 (R u106 Z2263 106) 108),Z3408⟩,⟨(R Z718 u80 80),Z1524,(R u108 Z2466 108),Z3739⟩,⟨Z941,(R Z1656 u80 80),Z2849,Z3930⟩⟩,⟨⟨⟨Z288,(R Z4047 u60 60),Z288,Z288⟩,Z1214,Z2011,Z3209⟩,⟨⟨Z525,Z4141,Z525,Z525⟩,Z1393,Z2325,Z3495⟩,⟨(R Z775 u80 80),Z1546,Z2594,Z3825⟩,⟨(R Z983 u81 81),(R u106 Z1758 106),(R u120 (R Z2911 u116 116) 120),Z3948⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3954,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u52 Z1008 52),Z1774,(R u121 Z2930 121)⟩,⟨⟨(R Z298 u69 69),Z4052,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1219,Z2044,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z533,Z4149,Z533,Z533⟩,Z1425,(R Z2351 u42 42),Z3517⟩,⟨(R u16 Z781 16),Z1553,Z2636,Z3854⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3978 u60 60),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1050 21),(R u108 Z1855 108),(R u121 Z2973 121)⟩,⟨⟨(R Z405 u80 80),Z4073,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u121 Z1265 121),(R u121 (R u106 Z2100 106) 121),(R u120 Z3298 120)⟩,⟨Z564,Z1442,Z2379,Z3578⟩,⟨(R u16 Z798 16),Z1586,(R u37 (R u21 Z2720 21) 37),Z3895⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4011 u60 60),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1108 85),(R u37 Z1911 37),(R u121 Z3039 121)⟩,⟨⟨Z476,(R Z4098 u60 60),Z476,Z476⟩,Z1325,(R u108 Z2205 108),Z3319⟩,⟨Z660,(R u85 Z1493 85),Z2418,Z3663⟩,⟨Z924,(R (R Z1628 u28 28) u64 64),Z2804,Z3917⟩⟩,⟨⟨⟨Z180,Z4032,Z180,Z180⟩,(R u85 Z1166 85),(R u101 Z1985 101),Z3155⟩,⟨⟨(R u106 Z504 106),Z4128,(R u106 Z504 106),(R u106 Z504 106)⟩,Z1372,(R u108 Z2274 108),Z3432⟩,⟨(R Z723 u80 80),Z1533,(R u121 Z2516 121),Z3760⟩,⟨Z959,(R u37 (R u1 Z1678 1) 37),(R u120 Z2887 120),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3960,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1020,Z1799,(R u121 Z2934 121)⟩,⟨⟨Z335,Z4057,Z335,Z335⟩,(R u120 Z1223 120),(R u120 Z2049 120),Z3258⟩,⟨⟨Z544,(R Z4156 u60 60),Z544,Z544⟩,Z1430,(R u106 Z2361 106),Z3524⟩,⟨(R u16 Z785 16),Z1562,(R Z2643 u116 116),Z3873⟩⟩,⟨⟨⟨Z88,Z3983,Z88,Z88⟩,(R u85 Z1064 85),(R u101 Z1889 101),(R u121 Z2977 121)⟩,⟨⟨Z429,Z4078,Z429,Z429⟩,(R u121 Z1277 121),(R u108 (R u106 Z2154 106) 108),Z3302⟩,⟨(R u108 Z607 108),Z1446,Z2389,Z3608⟩,⟨(R u21 (R u1 Z849 1) 21),Z1591,(R u101 (R u85 Z2746 85) 101),Z3900⟩⟩,⟨⟨⟨Z151,Z4018,Z151,Z151⟩,(R u85 Z1112 85),(R u101 Z1934 101),Z3105⟩,⟨⟨(R u106 Z489 106),Z4102,(R u106 Z489 106),(R u106 Z489 106)⟩,Z1335,(R u108 (R u106 Z2252 106) 108),Z3325⟩,⟨Z671,Z1507,Z2428,Z3670⟩,⟨Z929,Z1639,(R Z2829 u56 56),Z3922⟩⟩,⟨⟨⟨Z186,Z4036,Z186,Z186⟩,(R u85 Z1170 85),(R u101 Z1995 101),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z515,Z4133,Z515,Z515⟩,Z1379,Z2299,Z3443⟩,⟨Z763,Z1539,Z2586,Z3800⟩,⟨Z970,(R u101 (R u65 Z1704 65) 101),(R u120 Z2900 120),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3965,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1037 u116 116),Z1811,(R u121 Z2938 121)⟩,⟨⟨(R Z349 u69 69),Z4064,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u120 Z1227 120),(R u120 Z2056 120),Z3262⟩,⟨⟨Z551,(R Z4165 u60 60),Z551,Z551⟩,Z1434,(R u106 Z2368 106),Z3564⟩,⟨(R u16 Z789 16),Z1572,(R u52 Z2650 52),Z3878⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3990,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1076,(R u101 Z1894 101),(R u121 Z2981 121)⟩,⟨⟨(R u65 Z447 65),Z4084,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1309 u28 28),Z2170,Z3306⟩,⟨(R Z640 u5 5),(R u85 Z1475 85),Z2395,Z3615⟩,⟨Z898,Z1597,(R u120 Z2791 120),Z3905⟩⟩,⟨⟨⟨Z159,Z4022,Z159,Z159⟩,(R u21 Z1133 21),(R u101 Z1938 101),(R u57 Z3117 57)⟩,⟨⟨Z496,Z4107,Z496,Z496⟩,Z1339,(R u108 (R u106 Z2260 106) 108),Z3337⟩,⟨Z705,Z1516,(R u16 Z2439 16),Z3722⟩,⟨(R Z933 u81 81),(R Z1653 u80 80),(R u120 Z2840 120),Z3926⟩⟩,⟨⟨⟨Z285,Z4041,Z285,Z285⟩,Z1187,(R u101 Z1999 101),Z3206⟩,⟨⟨Z520,(R Z4138 u60 60),Z520,Z520⟩,Z1390,(R u101 Z2313 101),Z3473⟩,⟨(R Z772 u80 80),Z1543,(R Z2591 u116 116),Z3821⟩,⟨Z980,Z1754,(R u120 (R Z2908 u116 116) 120),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3971,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1041 u116 116),(R Z1840 u44 44),(R u121 Z2942 121)⟩,⟨⟨(R Z400 u80 80),Z4069,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u57 Z1242 57),(R u57 Z2076 57),Z3293⟩,⟨Z557,Z1438,(R u106 Z2372 106),Z3572⟩,⟨(R u16 Z794 16),Z1582,(R (R (R u52 Z2669 52) u56 56) u60 60),Z3882⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4001,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1103 85),(R u101 (R Z1904 u69 69) 101),(R u121 Z3028 121)⟩,⟨⟨Z462,Z4088,Z462,Z462⟩,(R Z1313 u58 58),(R (R Z2194 u44 44) u59 59),(R u120 Z3310 120)⟩,⟨Z648,(R u85 Z1484 85),Z2412,Z3652⟩,⟨Z920,Z1601,(R u120 Z2795 120),Z3910⟩⟩,⟨⟨⟨Z174,Z4027,Z174,Z174⟩,(R u21 Z1145 21),Z1958,(R u121 Z3138 121)⟩,⟨⟨(R u106 Z500 106),Z4113,(R u106 Z500 106),(R u106 Z500 106)⟩,(R (R Z1364 u28 28) u59 59),(R u108 (R u106 Z2264 106) 108),Z3412⟩,⟨(R Z719 u80 80),Z1527,(R u108 Z2467 108),Z3742⟩,⟨Z944,(R Z1657 u80 80),Z2850,Z3931⟩⟩,⟨⟨⟨Z290,Z4048,Z290,Z290⟩,(R u120 Z1215 120),Z2016,Z3210⟩,⟨⟨Z528,Z4142,Z528,Z528⟩,Z1421,Z2329,Z3500⟩,⟨Z776,Z1547,(R u52 Z2595 52),Z3830⟩,⟨(R Z985 u81 81),Z1761,(R u57 Z2924 57),Z3949⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3955,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1010 u28 28),Z1782,(R u121 Z2931 121)⟩,⟨⟨Z331,Z4053,Z331,Z331⟩,Z1220,(R u120 Z2045 120),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z539,(R Z4151 u60 60),Z539,Z539⟩,Z1426,(R u106 Z2356 106),Z3519⟩,⟨(R u16 Z782 16),Z1557,Z2639,Z3861⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3979,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u108 Z1859 108),(R u121 Z2974 121)⟩,⟨⟨(R u1 Z408 1),Z4074,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u121 Z1268 121),(R u121 Z2102 121),(R u120 Z3299 120)⟩,⟨Z565,Z1443,Z2382,Z3579⟩,⟨(R u21 (R u1 Z836 1) 21),Z1587,(R u101 (R u85 Z2736 85) 101),Z3896⟩⟩,⟨⟨⟨Z139,Z4013,Z139,Z139⟩,(R u85 Z1109 85),(R u37 Z1913 37),(R u121 Z3040 121)⟩,⟨⟨(R Z481 u42 42),Z4099,(R Z481 u42 42),(R Z481 u42 42)⟩,Z1326,Z2222,Z3320⟩,⟨(R Z668 u69 69),Z1496,Z2421,Z3665⟩,⟨Z925,Z1633,Z2806,Z3918⟩⟩,⟨⟨⟨Z181,Z4033,Z181,Z181⟩,(R u85 Z1167 85),(R u101 Z1986 101),Z3158⟩,⟨⟨(R u106 Z505 106),(R Z4130 u60 60),(R u106 Z505 106),(R u106 Z505 106)⟩,Z1373,Z2276,Z3433⟩,⟨Z724,Z1536,Z2541,Z3762⟩,⟨Z967,(R u101 (R u65 Z1692 65) 101),(R u120 Z2888 120),(R Z3937 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3961,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z1026,Z1801,(R u121 Z2935 121)⟩,⟨⟨Z336,Z4058,Z336,Z336⟩,(R u120 Z1224 120),(R u120 Z2051 120),Z3259⟩,⟨⟨Z546,(R Z4157 u60 60),Z546,Z546⟩,Z1431,(R u106 Z2362 106),Z3525⟩,⟨(R u16 Z786 16),Z1563,(R Z2644 u116 116),Z3874⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3985,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1066 85),(R u101 Z1890 101),(R u121 (R u106 Z2978 106) 121)⟩,⟨⟨(R u65 Z434 65),Z4079,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1282 u81 81),(R u108 (R u106 Z2156 106) 108),Z3303⟩,⟨(R u108 Z611 108),(R u21 Z1449 21),Z2390,Z3610⟩,⟨Z883,Z1592,Z2753,Z3901⟩⟩,⟨⟨⟨Z156,Z4019,Z156,Z156⟩,Z1129,(R u101 Z1935 101),(R u57 Z3106 57)⟩,⟨⟨Z491,Z4104,Z491,Z491⟩,Z1336,(R u108 (R u106 Z2253 106) 108),Z3328⟩,⟨(R u16 Z672 16),Z1511,Z2429,Z3716⟩,⟨(R Z930 u81 81),Z1643,(R u120 Z2837 120),Z3923⟩⟩,⟨⟨⟨Z189,Z4037,Z189,Z189⟩,(R u85 Z1171 85),(R u101 Z1996 101),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z516,Z4134,Z516,Z516⟩,Z1384,(R u101 Z2304 101),Z3445⟩,⟨Z764,Z1540,(R Z2588 u116 116),Z3810⟩,⟨Z971,Z1712,(R u120 Z2901 120),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3966,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1038 u116 116),Z1813,(R u121 Z2939 121)⟩,⟨⟨(R Z352 u69 69),Z4065,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u120 Z1228 120),(R u120 Z2057 120),Z3263⟩,⟨⟨Z554,(R Z4166 u60 60),Z554,Z554⟩,Z1435,Z2369,Z3566⟩,⟨(R u16 Z790 16),Z1574,(R u52 Z2651 52),Z3879⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3993,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1077 21),(R u101 Z1895 101),(R u121 (R u106 Z2982 106) 121)⟩,⟨⟨(R u65 Z449 65),Z4085,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1310 u28 28) u58 58),Z2185,(R u120 Z3307 120)⟩,⟨(R Z643 u5 5),(R u85 Z1478 85),Z2399,Z3618⟩,⟨Z901,Z1598,(R u120 Z2792 120),Z3906⟩⟩,⟨⟨⟨Z161,Z4024,Z161,Z161⟩,(R u21 Z1140 21),(R u101 Z1939 101),(R u57 Z3118 57)⟩,⟨⟨Z497,Z4108,Z497,Z497⟩,Z1340,(R u108 (R u106 Z2261 106) 108),Z3339⟩,⟨Z706,Z1518,(R (R Z2456 u44 44) u64 64),Z3724⟩,⟨(R Z934 u81 81),Z1654,(R u120 Z2841 120),Z3927⟩⟩,⟨⟨⟨Z286,Z4042,Z286,Z286⟩,(R Z1205 u56 56),(R u101 Z2000 101),Z3207⟩,⟨⟨Z521,Z4139,Z521,Z521⟩,Z1391,(R u101 Z2317 101),Z3488⟩,⟨(R Z773 u80 80),Z1544,Z2592,Z3823⟩,⟨Z981,(R u106 Z1755 106),(R u120 Z2909 120),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3972,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1044 21),(R u108 Z1846 108),(R u121 Z2943 121)⟩,⟨⟨(R Z401 u80 80),Z4070,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u57 Z1245 57),(R u57 Z2080 57),Z3294⟩,⟨Z558,Z1439,(R u106 Z2373 106),Z3574⟩,⟨(R u16 Z795 16),Z1583,(R u37 (R u21 Z2710 21) 37),Z3883⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4003,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1104 85),(R u37 Z1907 37),(R u121 Z3029 121)⟩,⟨⟨Z465,Z4089,Z465,Z465⟩,(R (R Z1314 u28 28) u58 58),(R (R Z2195 u44 44) u59 59),Z3313⟩,⟨Z651,(R u85 Z1487 85),Z2414,Z3653⟩,⟨Z921,Z1603,Z2796,Z3911⟩⟩,⟨⟨⟨Z175,Z4028,Z175,Z175⟩,(R u85 Z1156 85),(R u37 Z1961 37),(R u121 Z3143 121)⟩,⟨⟨(R u106 Z501 106),Z4124,(R u106 Z501 106),(R u106 Z501 106)⟩,(R (R Z1365 u28 28) u59 59),(R u108 (R u106 Z2265 106) 108),Z3417⟩,⟨(R Z720 u80 80),Z1529,(R u108 Z2473 108),Z3756⟩,⟨Z945,(R Z1658 u80 80),Z2851,Z3932⟩⟩,⟨⟨⟨Z291,Z4049,Z291,Z291⟩,Z1216,Z2022,Z3211⟩,⟨⟨Z530,Z4143,Z530,Z530⟩,Z1422,Z2332,Z3505⟩,⟨(R u16 Z778 16),Z1548,(R u52 Z2604 52),Z3833⟩,⟨(R Z988 u81 81),Z1765,(R u57 Z2925 57),Z3951⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

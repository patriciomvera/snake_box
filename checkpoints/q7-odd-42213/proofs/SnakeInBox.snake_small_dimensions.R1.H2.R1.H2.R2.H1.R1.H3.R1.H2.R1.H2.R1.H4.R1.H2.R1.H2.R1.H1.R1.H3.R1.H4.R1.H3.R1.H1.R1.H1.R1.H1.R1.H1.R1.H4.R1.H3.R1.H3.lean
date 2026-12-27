import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2746917 : Store4 := (node (node (node (node (node (lf 57349) (lf 7315267629) (lf 16846151899) (lf 3244363)) (node (lf 1216014783430647814) (lf 1396146124410372118) (lf 17114587351) (lf 3359103)) (node (lf 47830433718291) (lf 175926021586976) (lf 17114783927) (lf 47830433718291)) (node (lf 12819112091) (lf 14027432081) (lf 3326223) (lf 12819112091))) (node (node (lf 11074084997) (lf 7449468967) (lf 68725718556749) (lf 3424599)) (node (lf 1204243) (lf 94905178124558541550665754) (lf 9445746396616225063072) (lf 1490998)) (node (lf 118209782161559) (lf 117661570228358) (lf 68726792364093) (lf 118209782161559)) (node (lf 2214797329) (lf 14430134419) (lf 3522841) (lf 2214797329))) (node (node (lf 13355786375) (lf 3288702993) (lf 123709890863261) (lf 3539297)) (node (lf 15944596496389) (lf 8389107741) (lf 16980484269) (lf 15944596496389)) (node (lf 119307817394325) (lf 7315497029) (lf 1720444884026638398) (lf 119307817394325)) (node (lf 3557072901) (lf 9003002018649834291348) (lf 3309867) (lf 3557072901))) (node (node (lf 10268778631) (lf 1482805) (lf 69825364418639) (lf 3285391)) (node (lf 99516339626131) (lf 8523341879) (lf 203417839091762) (lf 99516339626131)) (node (lf 981886983818403986) (lf 16040845519) (lf 3260675) (lf 981886983818403986)) (node (lf 3288653861) (lf 15101272279) (lf 3277117) (lf 3288653861)))) (node (node (node (lf 1204359) (lf 7315234829) (lf 53332555817045) (lf 3178833)) (node (lf 13892706439) (lf 9076653869361651925142) (lf 53332690051105) (lf 3506559)) (node (lf 47832446984211) (lf 5704818693) (lf 8389615707) (lf 47832446984211)) (node (lf 12819062927) (lf 15101206673) (lf 3522833) (lf 12819062927))) (node (node (lf 11074183301) (lf 12819226791) (lf 105181121531399715726917660) (lf 3359067)) (node (lf 82814444134824463330082835) (lf 9224227824150620029082) (lf 23891312676) (lf 123159664394326)) (node (lf 12282159239) (lf 972891882010476680) (lf 14020088513050138345532) (lf 12282159239)) (node (lf 10805813401) (lf 1531274456545771588) (lf 3490077) (lf 10805813401))) (node (node (lf 13356032135) (lf 1466419) (lf 139103053717661) (lf 3457381)) (node (lf 46730922074117) (lf 103916399665309) (lf 1648386740299874350) (lf 46730922074117)) (node (lf 7969822190145161576596) (lf 14832738501) (lf 9445881521099197104318) (lf 7969822190145161576596)) (node (lf 3557072901) (lf 1540282755446358038) (lf 3391797) (lf 3557072901))) (node (node (lf 10268844169) (lf 1387141674136010772) (lf 15101321435) (lf 3539315)) (node (lf 99516339658901) (lf 140200551866551) (lf 2007219) (lf 99516339658901)) (node (lf 85837127663781805736280084) (lf 53331750395921) (lf 3416479) (lf 85837127663781805736280084)) (node (lf 162730942447652) (lf 123709622493337) (lf 3408193) (lf 162730942447652)))) (node (node (node (lf 1409359877) (lf 15906218149) (lf 51133398294557) (lf 3375445)) (node (lf 44533509398537) (lf 101717107974297) (lf 1585320401457250336) (lf 1179664)) (node (lf 10256777044238822162438) (lf 14295801989) (lf 8255135803) (lf 10256777044238822162438)) (node (lf 999903581619568790) (lf 5704933395) (lf 3211543) (lf 999903581619568790))) (node (node (lf 1543577607) (lf 16040583343) (lf 123709890977949) (lf 3293535)) (node (lf 7748434236364146507923) (lf 8389107771) (lf 24025874502) (lf 2064508)) (node (lf 1253401) (lf 1794255) (lf 9445872513900345000124) (lf 1253401)) (node (lf 15100813465) (lf 1531274456545656852) (lf 3424553) (lf 15100813465))) (node (node (lf 1677795335) (lf 3959873587) (lf 9298154428528259072156) (lf 3408231)) (node (lf 46732801187861) (lf 139100905971885) (lf 1958065) (lf 46732801187861)) (node (lf 1270046982634954770) (lf 1695823) (lf 141304359002337) (lf 1270046982634954770)) (node (lf 3154436103) (lf 8191327264458147414166) (lf 3522869) (lf 3154436103))) (node (node (lf 9887797121271134789636) (lf 9002839869819446395028) (lf 140202833862863) (lf 3219847)) (node (lf 117110136316053) (lf 17114325175) (lf 2056403) (lf 117110136316053)) (node (lf 103914386186381) (lf 1712335) (lf 3547567) (lf 103914386186381)) (node (lf 163831125229612) (lf 1794139) (lf 3522881) (lf 163831125229612)))) (node (node (node (lf 4630683653) (lf 3288719399) (lf 53332555767837) (lf 3490133)) (node (lf 7674566190327676371080) (lf 1531963) (lf 8302034753247350751392) (lf 123155772080156)) (node (lf 12282175639) (lf 5839052807) (lf 17114816731) (lf 12282175639)) (node (lf 2214830105) (lf 14430150867) (lf 3408153) (lf 2214830105))) (node (node (lf 4764917767) (lf 3288719377) (lf 123709890928845) (lf 3408225)) (node (lf 46730922074131) (lf 4094074909) (lf 8389501005) (lf 46730922074131)) (node (lf 1261025489527685140) (lf 6241787981) (lf 2089087) (lf 1261025489527685140)) (node (lf 123705863938193) (lf 8117540287063797563540) (lf 3162411) (lf 123705863938193))) (node (node (lf 1677860873) (lf 12148170899) (lf 53332690001999) (lf 3178861)) (node (lf 83418980840616371454885892) (lf 1564735) (lf 1153052362329948336) (lf 83418980840616371454885892)) (node (lf 12550643867) (lf 6375989319) (lf 3187075) (lf 12550643867)) (node (lf 319495) (lf 9076798001593970114710) (lf 3473719) (lf 319495))) (node (node (lf 112710479093893) (lf 34638307680295) (lf 14967070935) (lf 3441021)) (node (lf 117110136283269) (lf 4228358177) (lf 16980549845) (lf 117110136283269)) (node (lf 8117414157133615939732) (lf 15101206733) (lf 3178765) (lf 8117414157133615939732)) (node (lf 1417261) (lf 104576584825608357357961242) (lf 3293509) (lf 1417261))))) (node (node (node (node (lf 155653) (lf 7315234853) (lf 14967070875) (lf 3260747)) (node (lf 9731956871) (lf 1396149973036613654) (lf 17114587343) (lf 3383707)) (node (lf 30238247673863) (lf 175925887369248) (lf 16577650871) (lf 30238247673863)) (node (lf 10805764239) (lf 1843409) (lf 3440913) (lf 10805764239))) (node (node (lf 10000375941) (lf 7449600047) (lf 51132995575837) (lf 3473751)) (node (lf 1543675923) (lf 12819341499) (lf 7315431461) (lf 123159530176596)) (node (lf 12282159251) (lf 14564253893) (lf 1711436586065690716) (lf 12282159251)) (node (lf 53328528744465) (lf 14698569875) (lf 3195163) (lf 53328528744465))) (node (node (lf 11208351879) (lf 401425) (lf 139103322218653) (lf 3375461)) (node (lf 29139004497941) (lf 68723570810925) (lf 1957999) (lf 29139004497941)) (node (lf 101715094446217) (lf 7315628109) (lf 9445881521099734106334) (lf 101715094446217)) (node (lf 434213) (lf 1761367) (lf 3326251) (lf 434213))) (node (node (lf 84122371432581) (lf 1387141674136125476) (lf 12913288357382577635406) (lf 3342703)) (node (lf 117108525670547) (lf 8523341871) (lf 2023669) (lf 117108525670547)) (node (lf 1286173) (lf 8781650092566125265038) (lf 3293443) (lf 1286173)) (node (lf 2617548809) (lf 123709622509721) (lf 3277119) (lf 2617548809)))) (node (node (node (lf 9798992004) (lf 15906250925) (lf 68725987057755) (lf 3211601)) (node (lf 927837190414786694) (lf 9076626847213796245654) (lf 1585320401457348688) (lf 3539327)) (node (lf 47832446984199) (lf 1459212463857246212) (lf 8389615675) (lf 47832446984199)) (node (lf 14966546575) (lf 1728595) (lf 3358995) (lf 14966546575))) (node (node (lf 13221666949) (lf 11745419407) (lf 105181121517887267174711324) (lf 3391835)) (node (lf 10134659219) (lf 1548349) (lf 195720318058532) (lf 1753174)) (node (lf 14429642887) (lf 745549) (lf 1711436585126035516) (lf 14429642887)) (node (lf 10805813393) (lf 1531274456545771540) (lf 3522845) (lf 10805813393))) (node (node (lf 1122313) (lf 3691421747) (lf 139103053652125) (lf 3506533)) (node (lf 46732801155093) (lf 139100906021045) (lf 17114718415) (lf 46732801155093)) (node (lf 7969822186296669536392) (lf 15906611405) (lf 9445881518900173848766) (lf 7969822186296669536392)) (node (lf 11544076420) (lf 1540278906820018198) (lf 3424565) (lf 11544076420))) (node (node (lf 1155085) (lf 6936804533563976614036) (lf 123710025162959) (lf 3252619)) (node (lf 117108525703317) (lf 17114325179) (lf 2056439) (lf 117108525703317)) (node (lf 85837127663781805736280076) (lf 1513262256791076940) (lf 3449251) (lf 85837127663781805736280076)) (node (lf 162730271342600) (lf 14564368537) (lf 3440961) (lf 162730271342600)))) (node (node (node (lf 2483101701) (lf 12684992653) (lf 68725718605853) (lf 3391829)) (node (lf 82208726765350394861289480) (lf 12416630964) (lf 1585320401323032608) (lf 1245208)) (node (lf 10268893331) (lf 116561924366468) (lf 17114833147) (lf 10268893331)) (node (lf 999903581619568782) (lf 6107619411) (lf 3227927) (lf 999903581619568782))) (node (node (lf 4764803079) (lf 16040452239) (lf 139103053766869) (lf 3318163)) (node (lf 1220629) (lf 68723570860085) (lf 24025874470) (lf 2080894)) (node (lf 18143619768341) (lf 14631420108) (lf 9445872513899808129212) (lf 18143619768341)) (node (lf 15100813457) (lf 121510330671253) (lf 3457321) (lf 15100813457))) (node (node (lf 13745036271621) (lf 3691405331) (lf 1826911) (lf 3424615)) (node (lf 46732801122309) (lf 139100905971869) (lf 2105581) (lf 46732801122309)) (node (lf 1270064576834273307) (lf 5436465223) (lf 17249067233) (lf 1270064576834273307)) (node (lf 385063) (lf 9076798002144061571222) (lf 3359031) (lf 385063))) (node (node (lf 86321394720901) (lf 9002857884217955877012) (lf 15101321423) (lf 3375485)) (node (lf 99516339626117) (lf 17114325167) (lf 2056371) (lf 99516339626117)) (node (lf 121506572230797) (lf 14027448465) (lf 3383707) (lf 121506572230797)) (node (lf 1433773) (lf 6376104027) (lf 3547567) (lf 1433773)))) (node (node (node (lf 78582687194285503361908741) (lf 4228259887) (lf 68725987057741) (lf 3539285)) (node (lf 7674638256168252850316) (lf 4228358203) (lf 9445746397716005191840) (lf 1277980)) (node (lf 14429659287) (lf 14430101703) (lf 17114816699) (lf 14429659287)) (node (lf 53328528777241) (lf 14698586323) (lf 3424537) (lf 53328528777241))) (node (node (lf 4765048839) (lf 3288719377) (lf 139103322218709) (lf 3440993)) (node (lf 29139004465171) (lf 8389107765) (lf 8389500973) (lf 29139004465171)) (node (lf 1261021641035644936) (lf 7315529805) (lf 1720444884832075870) (lf 1261021641035644936)) (node (lf 123705863905425) (lf 9003002018649834406036) (lf 3195179) (lf 123705863905425))) (node (node (lf 9739988966106397196292) (lf 12550856883) (lf 69825498701911) (lf 3342701)) (node (lf 86321931657363) (lf 4228341815) (lf 1007699) (lf 86321931657363)) (node (lf 14698127515) (lf 7449731143) (lf 3195139) (lf 14698127515)) (node (lf 3691372583) (lf 123709622509781) (lf 3506487) (lf 3691372583))) (node (node (lf 112711552966797) (lf 34638307581975) (lf 17114587355) (lf 3473789)) (node (lf 6641530511650192507012) (lf 1441185969645944864) (lf 16980549813) (lf 6641530511650192507012)) (node (lf 8117414157133615939724) (lf 1712333) (lf 3293453) (lf 8117414157133615939724)) (node (lf 3288703013) (lf 14967087323) (lf 3342661) (lf 3288703013))))) (node (node (node (node (lf 141838207991812) (lf 4094009357) (lf 9224371956933029675162) (lf 3293515)) (node (lf 11745239183) (lf 101717107859607) (lf 1843297) (lf 3408255)) (node (lf 47830433718279) (lf 1613893) (lf 2056315) (lf 47830433718279)) (node (lf 12819112087) (lf 15101206673) (lf 3457297) (lf 12819112087))) (node (node (lf 11074117765) (lf 91277957943850287122137102) (lf 68725718556701) (lf 3490135)) (node (lf 1812127763) (lf 12685107355) (lf 23891640388) (lf 1736788)) (node (lf 14429642899) (lf 1777863) (lf 1711436586065690684) (lf 14429642899)) (node (lf 6509830169) (lf 1744981) (lf 3277083) (lf 6509830169))) (node (node (lf 13355835527) (lf 11879702673) (lf 139103053717709) (lf 3391845)) (node (lf 46731190542357) (lf 68723570810909) (lf 8523735119) (lf 46731190542357)) (node (lf 6789122479188201341064) (lf 7315496973) (lf 9445881521099734106302) (lf 6789122479188201341064)) (node (lf 303109) (lf 52232641372183) (lf 3359023) (lf 303109))) (node (node (lf 9731907717) (lf 1387141674136125460) (lf 123710025195735) (lf 3482023)) (node (lf 117110136283283) (lf 11732696719070832541742) (lf 2056437) (lf 117110136283283)) (node (lf 51131384569869) (lf 1712209) (lf 3326211) (lf 51131384569869)) (node (lf 3288653833) (lf 14564384921) (lf 3350935) (lf 3288653833)))) (node (node (node (lf 1089541) (lf 12684992677) (lf 53332555816989) (lf 3244369)) (node (lf 26939175837705) (lf 9076653869361651826838) (lf 1585320401457348640) (lf 85771570872336)) (node (lf 10256632912558071889926) (lf 14295867589) (lf 8523833435) (lf 10256632912558071889926)) (node (lf 855771900466610318) (lf 5839167571) (lf 3178773) (lf 855771900466610318))) (node (node (lf 13221798021) (lf 16040452263) (lf 123709890978005) (lf 3277149)) (node (lf 10403094675) (lf 4094124085) (lf 195720318058532) (lf 1835104)) (node (lf 14429905047) (lf 181425459019852) (lf 9445872513900345131228) (lf 14429905047)) (node (lf 15100813469) (lf 1531270608053633044) (lf 3375401) (lf 15100813469))) (node (node (lf 13745036271623) (lf 3959857203) (lf 8265136760400524181660) (lf 3539301)) (node (lf 29139004465157) (lf 139100906021021) (lf 17114718383) (lf 29139004465157)) (node (lf 7969822190145161576584) (lf 14832738445) (lf 9408965512754617893054) (lf 7969822190145161576584)) (node (lf 1368103) (lf 1540282755446259734) (lf 3473717) (lf 1368103))) (node (node (lf 24740957921293) (lf 9002857885867424759972) (lf 140202833862871) (lf 3449251)) (node (lf 99516071190661) (lf 12819292335) (lf 2023635) (lf 99516071190661)) (node (lf 85837127663781805736230924) (lf 1513254010252525584) (lf 3457285) (lf 85837127663781805736230924)) (node (lf 162730942447624) (lf 15101272217) (lf 3473729) (lf 162730942447624)))) (node (node (node (lf 4630585349) (lf 15906349229) (lf 53332555767885) (lf 3424597)) (node (lf 82209907429036952849072136) (lf 12416630936) (lf 123710025212121) (lf 98966515908636)) (node (lf 100615582834835) (lf 1630279) (lf 16980599003) (lf 100615582834835)) (node (lf 999903581619536014) (lf 5839151123) (lf 3277079) (lf 999903581619536014))) (node (node (lf 1543626759) (lf 1450033) (lf 121510733455517) (lf 3342687)) (node (lf 15944596496403) (lf 68723570860061) (lf 24025546790) (lf 15944596496403)) (node (lf 13745439023113) (lf 1679437) (lf 9335178535360133824700) (lf 13745439023113)) (node (lf 88521223381137) (lf 134704470204565) (lf 3506473) (lf 88521223381137))) (node (node (lf 1140924421) (lf 12282405043) (lf 53332690034775) (lf 3457383)) (node (lf 83417800140907063963435012) (lf 139100905906333) (lf 17248919729) (lf 83417800140907063963435012)) (node (lf 1270064576834265106) (lf 6376005711) (lf 17249050849) (lf 1270064576834265106)) (node (lf 3691307015) (lf 9076770979996205891734) (lf 3408183) (lf 3691307015))) (node (node (lf 95118293082253) (lf 9002857885867424645268) (lf 17114603743) (lf 3391869)) (node (lf 117108525670533) (lf 1144019321196298414) (lf 1728691) (lf 117108525670533)) (node (lf 6936696433977169445004) (lf 15101206735) (lf 3178761) (lf 6936696433977169445004)) (node (lf 1532077) (lf 8255168603) (lf 3178821) (lf 1532077)))) (node (node (node (lf 9463472261) (lf 7449485359) (lf 53332555702301) (lf 3359063)) (node (lf 7674638256168252850312) (lf 4228341787) (lf 9445746397716005126304) (lf 116560312827956)) (node (lf 100615582834823) (lf 13893165191) (lf 2072701) (lf 100615582834823)) (node (lf 2214830097) (lf 14295916691) (lf 3473689) (lf 2214830097))) (node (node (lf 10134560903) (lf 401453) (lf 123709890928797) (lf 3490145)) (node (lf 46731190509587) (lf 4094009373) (lf 1639378441399271468) (lf 46731190509587)) (node (lf 1261025489527685128) (lf 5436448781) (lf 1720444884832075838) (lf 1261025489527685128)) (node (lf 1351717) (lf 9002984002601856041108) (lf 3244331) (lf 1351717))) (node (node (lf 84122371432583) (lf 12282388627) (lf 69825498701903) (lf 3211631)) (node (lf 99516071190675) (lf 8523341883) (lf 1007667) (lf 99516071190675)) (node (lf 120407060603027) (lf 7449862223) (lf 3227907) (lf 120407060603027)) (node (lf 3691307015) (lf 14564384981) (lf 3522871) (lf 3691307015))) (node (node (lf 918828891648401540) (lf 1396149973036711974) (lf 140202699579599) (lf 3506557)) (node (lf 1237015) (lf 175926021685296) (lf 16443416757) (lf 1237015)) (node (lf 8117414157133615890572) (lf 14027432081) (lf 3326221) (lf 8117414157133615890572)) (node (lf 4094042157) (lf 16846135515) (lf 3162443) (lf 4094042157))))) (node (node (node (node (lf 1106053) (lf 7315365933) (lf 1810525) (lf 3342667)) (node (lf 13892722831) (lf 7010591510958326464662) (lf 53332690051153) (lf 3441023)) (node (lf 47832447000599) (lf 5704884293) (lf 8523849851) (lf 47832447000599)) (node (lf 12819112079) (lf 1712273) (lf 3490065) (lf 12819112079))) (node (node (lf 13221601413) (lf 12819243183) (lf 68725718491165) (lf 3539287)) (node (lf 5570224147) (lf 12819325083) (lf 23891640356) (lf 138552693194836)) (node (lf 118209782145171) (lf 1777861) (lf 1711436586065559612) (lf 118209782145171)) (node (lf 6509830161) (lf 51132995510293) (lf 3293467) (lf 6509830161))) (node (node (lf 13355901063) (lf 11879686289) (lf 121510330736797) (lf 3424613)) (node (lf 29138736029701) (lf 95509714816837451367415836) (lf 8523735087) (lf 29138736029701)) (node (lf 7969714099905612644488) (lf 14832771277) (lf 9445881521099733975230) (lf 7969714099905612644488)) (node (lf 3557138469) (lf 1540282755446358086) (lf 3375413) (lf 3557138469))) (node (node (lf 10268778629) (lf 1387137825643986964) (lf 140202833862875) (lf 3359091)) (node (lf 86321931657349) (lf 12819325111) (lf 2007251) (lf 86321931657349)) (node (lf 85837127537679366701088780) (lf 53331750412305) (lf 3350935) (lf 85837127537679366701088780)) (node (lf 1333091880531165192) (lf 15101272277) (lf 3375425) (lf 1333091880531165192)))) (node (node (node (lf 872488965) (lf 11611185293) (lf 68725718605909) (lf 3342673)) (node (lf 44532435656713) (lf 9076653868811560468630) (lf 12986944728738600452128) (lf 123154966773776)) (node (lf 10256777027746147745798) (lf 13758931077) (lf 8523833403) (lf 10256777027746147745798)) (node (lf 999887088542466190) (lf 6107603027) (lf 3277077) (lf 999887088542466190))) (node (node (lf 1105927) (lf 12819226767) (lf 139103322218715) (lf 3211615)) (node (lf 10403111059) (lf 4094124061) (lf 7449665575) (lf 139653010145376)) (node (lf 118209782145159) (lf 1695949) (lf 9445872513900345131196) (lf 118209782145159)) (node (lf 10805780625) (lf 12544200348022960848916) (lf 3408169) (lf 10805780625))) (node (node (lf 1140924423) (lf 3557187603) (lf 9298167940976811278492) (lf 3359079)) (node (lf 46731190509573) (lf 103915996946589) (lf 16040714415) (lf 46731190509573)) (node (lf 7969822190145161560200) (lf 8707854109071898083468) (lf 17249067261) (lf 7969822190145161560200)) (node (lf 3691372583) (lf 9076798002144061571270) (lf 3506485) (lf 3691372583))) (node (node (lf 9887797121270329483268) (lf 9002857885867424759956) (lf 15101321431) (lf 3187075)) (node (lf 117108257235077) (lf 140200551833775) (lf 2023603) (lf 117108257235077)) (node (lf 121506572230805) (lf 15101206735) (lf 3514795) (lf 121506572230805)) (node (lf 162730942431240) (lf 1008925627905638552) (lf 3506497) (lf 162730942431240)))) (node (node (node (lf 2483200005) (lf 1433647) (lf 68725987057749) (lf 3473749)) (node (lf 82209907429036952849055752) (lf 12416614552) (lf 9445746397716005191888) (lf 116558702215196)) (node (lf 10268893319) (lf 5839118407) (lf 16980598971) (lf 10268893319)) (node (lf 1318945) (lf 6107586579) (lf 3375385) (lf 1318945))) (node (node (lf 2617434119) (lf 401455) (lf 139103053766813) (lf 3375457)) (node (lf 29138736029715) (lf 4094074925) (lf 1941613) (lf 29138736029715)) (node (lf 10330320810210796666888) (lf 5436448837) (lf 9445872510601273245884) (lf 10330320810210796666888)) (node (lf 123705863938201) (lf 9003002018649834406084) (lf 3522857) (lf 123705863938201))) (node (node (lf 1677795333) (lf 12550840499) (lf 69825498701915) (lf 3539303)) (node (lf 83418980732527781374738436) (lf 1135011022429913260) (lf 2105521) (lf 83418980732527781374738436)) (node (lf 10537361555) (lf 7449747535) (lf 3162371) (lf 10537361555)) (node (lf 450599) (lf 9076798002144061472918) (lf 3424567) (lf 450599))) (node (node (lf 112710479126669) (lf 1499191) (lf 140202699612375) (lf 3416479)) (node (lf 117110136348821) (lf 4228358193) (lf 1126035163149123762) (lf 117110136348821)) (node (lf 8117288054694580748428) (lf 14027448465) (lf 3326217) (lf 8117288054694580748428)) (node (lf 12483674284) (lf 6376087579) (lf 3227973) (lf 12483674284)))) (node (node (node (lf 10000343173) (lf 4228243495) (lf 68725987057693) (lf 3408215)) (node (lf 7674638256168252833928) (lf 8254906427) (lf 9445746397715736690848) (lf 1474612)) (node (lf 118207768879239) (lf 14430036103) (lf 68727732019293) (lf 118207768879239)) (node (lf 6509830173) (lf 14698602707) (lf 3490073) (lf 6509830173))) (node (node (lf 11208302727) (lf 3288702993) (lf 139103322218701) (lf 3514795)) (node (lf 46732801122323) (lf 8389107757) (lf 16980484301) (lf 46732801122323)) (node (lf 1261025489527668744) (lf 6241755205) (lf 1720444884831944766) (lf 1261025489527668744)) (node (lf 368677) (lf 9003002017000365523092) (lf 3260715) (lf 368677))) (node (node (lf 9731907719) (lf 12550824083) (lf 69825364451415) (lf 3244399)) (node (lf 117108257235091) (lf 4228309039) (lf 679987) (lf 117108257235091)) (node (lf 120409073885339) (lf 7449731087) (lf 3252619) (lf 120409073885339)) (node (lf 11678310534) (lf 119311441764505) (lf 3522875) (lf 11678310534))) (node (node (lf 1216014781417381894) (lf 1396149973036711958) (lf 14967038159) (lf 3539325)) (node (lf 30238247673875) (lf 175926021685280) (lf 17114783959) (lf 30238247673875)) (node (lf 10805797015) (lf 15101206733) (lf 3211535) (lf 10805797015)) (node (lf 3288702989) (lf 14832853147) (lf 3195211) (lf 3288702989))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ad618b8459078d 0xa1e14384ef0519 0xa362cd866d0c75 0x9ae13584e904e9) (w 0x14fa13ac2550511 0xe341e444e98a0e 0x1ade26d853e8c77 0x14ca35cc6770c89)) (q (w 0x992299c53709ca 0x11f41e745378196 0x1a0c30e46bb89fe 0x1afe34185d28d7b) (w 0x18e4360c6770ce9 0x106c24685230d87 0x15c00246c58972 0x41c09c46c780a2))) (q (q (w 0x13b427885428d93 0x1b3635e85968d97 0x137413f46cf8792 0x15bc34385db0a7e) (w 0x1b4631086250ad6 0xee2369c4df0791 0xeea1dcc3c109ce 0x144c29643c189e2)) (q (w 0x97417a46d589f2 0xe341d5425f84be 0x1b5e27f83d285eb 0x1a0c34046d98236) (w 0xf5a36ec6730db7 0xc6c1e8c3d109da 0xc441de46df88d6 0x992371c0f90dc3)))) (q (q (q (w 0x13ec35846e58186 0x1ba61f586a48dcf 0xfb435646eb8d26 0x3c41dd46ed8d26) (w 0x187434186108ddf 0x1bce33b85e88de3 0x15fc37ac6710bfd 0x60008081065a)) (q (w 0x1a04040c6830c6d 0x138237bc4910aff 0x172a333c5730cce 0xf9435446f98cda) (w 0x199431146fb87da 0x1afc2e346fd8caa 0x140417882888dff 0x1c0e33b86128e03))) (q (q (w 0x20430e47058c72 0x18f2383c3c70103 0x1c262f7863d8c7e 0x1852385c6f30b91) (w 0xc341db470d8cda 0x14be289852e8e1f 0x13fc240831f07ad 0x1bbe27e86ee87af)) (q (w 0x14fa388c31f07a1 0x1a0c2f3471385c2 0x168e33885a28e2b 0x179a086c5910219) (w 0x6a40c645918d7e 0x17ac37c82688e2f 0x1a5a38dc2fb0e33 0xee234ac69501e2))))) (q (q (q (q (w 0x6a40c74697861a 0x174e2e9827c8e3b 0x99a38fc3830941 0x3c435247218496) (w 0x15bc2d447238d3e 0x1c9627c86a48b53 0xcb42e086330c09 0x13ec34f472783e2)) (q (w 0x1cae18f800a8e53 0x170e0f885670b85 0x1cb616984fb0a61 0x1b62397c51703ed) (w 0x19ac2c946d98902 0x3a4075869c8b27 0x13e41dd46958d2a 0x19dc2e4469d8892))) (q (q (w 0x112c25f85328e63 0x1cd631f85ce8e67 0x1ce613387378c32 0x1aaa39dc24b075a) (w 0x199430b473d87ca 0x12a41d6873f8c92 0x1d0e169826e8e83 0x1a02174c2e903ed)) (q (w 0x1c2c18146818e2a 0x1d1631f86188e2b 0x14ca3a3c4f507a9 0x11bc1e84749896e) (w 0x1d36341864e8e97 0xa2a3a7c50d0a7d 0x125a3a8c4ed09ea 0x17040f84753887e)))) (q (q (q (w 0x6c423a849e8b83 0xe8c0ae84048eab 0x1d5e35b83c882bb 0xa2a3acc41f02d9) (w 0x13ec3a1475b8a06 0x164417f474384aa 0x1be637c86788ebb 0x149a3afc66d0cf1)) (q (w 0x1d8613486f98df2 0x1a5a1fec3fd09ed 0x1a40a34763888e 0x1d9e170827c8ecb) (w 0x1d76170875d04f9 0xbfc379c6f30ce9 0x1dae33b85ae8ed3 0x53a3b6c1e90b92))) (q (q (w 0x19b42f5476f81ce 0x137c13247718b62 0x1dd633686208ee7 0x175a2a1c5130a85) (w 0x9f42ebc6870cda 0x19ac2ae47778a7e 0x1dee00285bd0ef3 0x16c23bec2d103ed)) (q (w 0xb2c3be45b18cda 0x143bc86008efb 0x19d42934779865a 0x1b0c293477f8ad2) (w 0x1e0e12582628f03 0x174a3c2c45b078d 0x10dc20245d38ae6 0x174c31b478782b6)))))) (q (q (q (q (q (w 0x1e2e17083008f13 0x7da3c6c24b04f9 0x12a2166c2cd05aa 0x15fc29f478f8386) (w 0x15962b385648f23 0x12922b3c2590161 0x7da322c5690c8a 0x9c413782e7041a)) (q (w 0x19ca3c9c25504ea 0x18fc31247958d7a 0x7a22edc5db0c4b 0xbe427447978386) (w 0x19cc343848d0a4e 0x18842b9856b0c6e 0x141c1c683c70c3a 0xb843c642f9882e))) (q (q (w 0x106406883aa8ae7 0x188636184928c3b 0x1b0e246870905fd 0x992383c7070919) (w 0x1da429347998576 0x1e7638582fe8f37 0x1e04246479f84ca 0x1e86040848c8f03)) (q (w 0x149228dc51b03ed 0xaec18187a38de6 0x176e2ed82808f4b 0xf4a2d0c5710b41) (w 0x1c3433c47a788f2 0x149c26d83aa8f53 0x15bc33c86190f57 0x15be2e585cf0ad6)))) (q (q (q (w 0x172e2af855d0009 0x137c2b586150755 0x15bc29382650cf2 0xeac37887848ad7) (w 0x1dac3094615871a 0x1dae26f83aa8c33 0x6423d6c2bb0ad5 0x116c17c47af82b2)) (q (w 0x1ec602c813c85f3 0x148a3d6c0cb0f59 0x95413647b38682 0x16de2b885b68f6b) (w 0x1c822eec5710bb9 0x5640fb47218196 0x15c62b885d08f6f 0x9922e8c77b03e1))) (q (q (w 0x1dee26e856f8ade 0x1eb63d682bb0196 0x16f40f847b9882e 0x1eee3d483aa8b7b) (w 0x7da300c6010659 0x14aa3dec2cf0592 0x136c29347bf8de6 0x184c33a83a90f83)) (q (w 0x56c20247c38ad2 0x16623e2c51908f6 0x27a3e3c5c90cee 0x1ae42d747c98356) (w 0x836106826e8f97 0xc023e6c0cb04cd 0x56415447cf8bd6 0x157c2ae86c68fa3))))) (q (q (q (q (w 0x157e26e853e8abb 0xeb4363c7030b31 0x15642ab80048fa7 0x15660ab81908aaf) (w 0x16742d9c6650b65 0x1f5e20c848c8fab 0x15322edc5db0795 0x1b1c09c47d985e2)) (q (w 0x40c09e47db8756 0x166e336859a8fbb 0x1e843c247df8bd6 0x6f40f347a188b6) (w 0x1f8e28985448fc3 0xf2a3f2c24b0501 0x1f7c09e47e789be 0xb843cd47e98606))) (q (q (w 0xaec29247eb8a0e 0x1fbe063813e8fdb 0x9943f8c4dd0a4d 0x15a42e486750fe7) (w 0x9922e4c6390ad3 0x19d609c859f0e6a 0x1cd61e680810921 0x2c23fac2470135)) (q (w 0x1fe607187f782ae 0x1fee33e85cf0fe5 0xeea3fec6830b59 0x3442b747ff8892) (w 0x1e74131456f858a 0x20061cc83d28f3b 0x118c19686f50c5d 0xa9615282d68deb)))) (q (q (q (w 0xc0a045c22b0115 0x141c389422b8486 0xa0a402c45b1007 0xee2403c3010b22) (w 0x16dc0f44809860a 0xb040cc83029017 0x15be212856e901b 0x203e062842505e9)) (q (w 0xeaa408c0850139 0x1d7c3234813884a 0x49c1d083d48ebf 0x49c00548158a06) (w 0x18ec37883aa902f 0x206623a85468de3 0x1eee21287bb0a4d 0x9b240dc6fd0795))) (q (q (w 0x20760fa82570396 0xa2a40fc6770ca1 0x1c9a410c0470092 0x1282411c4c5098e) (w 0x209e21f882586f2 0x129a323c66d0c8d 0x12ec0df85290ebe 0x1cfe39f84a48a53)) (q (w 0x184a32ac6650ca9 0x184e1d584b5103e 0x127a3afc375093d 0x1ff4327481f88de) (w 0x1dbe033876e8c9f 0x522324c6650c91 0xca23fec14d003e 0xf6c4004829860a))))))) (q (q (q (q (q (q (w 0x15962b280049003 0xf42415c46507a1 0x2140ca482d88da 0x20c6041809c905f) (w 0xa2a174c2ef05d1 0x8a612a82750452 0x9c2177c6810a81 0x11b436b420d841a)) (q (w 0x17c62f985f08daf 0x149a3c9c2290f25 0x21c1b148338a0e 0x20de0e58270906b) (w 0x1bc2329c66d0ca5 0x141c29e466d871a 0x151c266851a8de3 0x46438048398a96))) (q (q (w 0xbac2a3483b84aa 0x152a41ec51b03ee 0x72a2a4c54909d6 0x22a012c025041e) (w 0xf8436f408b8086 0x152e148883a841f 0x121ebc12b07ad 0x156c00245638ac6)) (q (w 0x162b080048ab7 0x2a200dc56d0035 0x16e40f840a98b16 0x15b62dd81f08ac3) (w 0x8920f8c5bf03e1 0x177c15042258b8a 0x162e2fe832c8543 0xcb22dcc5ff0659)))) (q (q (q (w 0x181419645bb8c06 0xcb6303832c8b7f 0xfe22e2c62907f1 0x19a427043f98c56) (w 0x2a634180a889c3 0x1712112c6830449 0x19dc1fc45c58d06 0x1616332858487f3)) (q (w 0x161a00dc6650035 0x18fc2cf45878c7e 0x16ae2f985aa8b3f 0xa822c4c5f30b11) (w 0x19bc2b042a18be6 0x162e337858a8ac3 0x15b22adc6710ab5 0x19c42dc456d8ce2))) (q (q (w 0x177e33585f68b73 0x7c2002c6610009 0x19842dd41f18cc2 0x15ee319857a8b77) (w 0x17e22d3c6330b4d 0x18cc31845f38c66 0x158e31985628bef 0x16022dfc6330b7d)) (q (w 0x17942bb45818bca 0x15f62f2857c8aef 0x12b22f2c1c3094d 0x9342e845f98386) (w 0x9a413281c1049e 0x17fe35c878e8bfb 0x180e34585dd04fd 0x12a410083410e4d))))) (q (q (q (q (w 0xdd424b4605894e 0x18a6368863a8c0f 0x9b2315c71504c5 0x207412b80298052) (w 0x17d62fa830a8c63 0x18ce1c8838f0ef1 0x31409f86c70761 0xa6c393463f8832)) (q (w 0xc041c781bf043e 0xeac0f781ed0606 0x166c38185b30bd6 0x198609f85990b3a) (w 0x1cba332c0510c65 0x82e29985310416 0x17422b5c77b0ad5 0x151a0e9c1d303b2))) (q (q (w 0x18c413746698a26 0x3fc2e5463184ae 0x19be22b874e8cd7 0x12ca338c0c1027d) (w 0x1654088467783ae 0x95c3e84683800a 0x4f413d81ec8d8f 0x96428a82a884f7)) (q (w 0x2c19981f702ae 0x1d40418087010a 0x27c04e807300ee 0x11e41cf87868553) (w 0xdf419946df8a2a 0xaa602582a906e6 0x9641d081250161 0x9ea38ac0e102ae)))) (q (q (q (w 0x1a0a13dc5b70b42 0x7b406480b9006e 0x16dc2d0813f027a 0xeac02b86648e9f) (w 0x199620c80c5027e 0x2e43bdc1030ac9 0x1e1e09f813d0192 0x207607f80b90271)) (q (w 0x20ee02b80510ac9 0x12323c3c81d0f0e 0x115c337857f8afe 0x3fc13f483f8812) (w 0x73c2e1856504a2 0x7b40e281bf03aa 0x94c13f484183de 0x20ec420484381fe))) (q (q (w 0x115c246483b9086 0x19a2422c4091083 0x101c3a4484789fe 0x1b6c35b83aa9093) (w 0x123431c86370e06 0x212e23b83328d6f 0x13fc3f1884706c2 0x2cc0de8272909b)) (q (w 0xb1c0f885e0909f 0x4fc42781ee858f 0x163a2f0c5b10b36 0x1034420458f800a) (w 0x213e1ee83ba9083 0x2d409c485181ee 0x15742de485381fe 0xc0416d82df04f6)))))) (q (q (q (q (q (w 0x214c2f88303057a 0x75c25a455d8b42 0x215e1a4833290ab 0x112442cc0f70775) (w 0xd2c298485b89f6 0x2136289852f109a 0x1c3a42ec31b0d75 0x11e4199485f888a)) (q (w 0x4b41e9847988fe 0xe641ee885f0a06 0x218e05a856290c3 0x21960398065013d) (w 0x19aa418c05f1061 0x4ac38841038206 0x394433c00b0cd7 0xf741db83bb0622))) (q (q (w 0x3043bd48698732 0x1dee09f8853027a 0x1bd2435c4170925 0xf42436c5270a12) (w 0x142c293486f88fe 0x2a15ac2b510e3 0x1b8a418c8651062 0x111c19946e389fa)) (q (w 0x2174439c435088f 0x3dc1cc83dd0776 0x4ac005487589fa 0x4bc40b412b824a) (w 0x13f41cc8850902f 0x105c20f86a50d36 0x87429e4851880e 0x95414a48778436)))) (q (q (q (w 0x12f243cc26b04e6 0x80443dc58b0cb2 0x12b600c84ac90fb 0x18261b6858b0c11) (w 0x17ea43fc2010979 0x17ee00c830b0aca 0x22061cc83dd07a5 0x19a2441c54f0a85)) (q (w 0x7f4295488585e2 0x12e41838644910f 0x21c615888709113 0x222e25c83370949) (w 0x12d206cc58f01b1 0x864259458f8072 0x32409f421d843a 0xc1c319488d80ae))) (q (q (w 0x12c2447c3ab0762 0xd661ac889186ba 0x12b22c7c0370b1d 0x2d421544ad838a) (w 0x16ec2e5862d0172 0x13cc298442b8c02 0xd0c43e489384e6 0x21fc2e1865a90fb)) (q (w 0xb74287853e912b 0x22661a184a4912f 0x1a9a449c4fb1125 0xd5c29d46a789fa) (w 0xbfa44dc45d0922 0x28c06c489d85ba 0x1f7602887dc81b3 0x29e05c80a70755))))) (q (q (q (q (w 0x7ba443c201110d 0x14c244fc1c500ae 0x13ec450c5130a9e 0x1a9e27d86a69147) (w 0x4fc3eac7d503dd 0x229e16c853e914b 0x1832454c12d051d 0x223c1b680b90b96)) (q (w 0x1912306c05100b2 0x148a322c3370676 0x18041d483f50946 0x29c01b85cb0c66) (w 0x183409e81ef03da 0x4421fac355111a 0x9ec10f85bd0b26 0xdc2f8830110e2))) (q (q (w 0x4fc05185b703da 0x183a088c5a1027a 0xcf4037836d0afa 0x164e277827284f7) (w 0xd261de8349089d 0x14ba307c4cb0a85 0x13ec16888ab8982 0x22b631881f685a3)) (q (w 0x22be04383770135 0x2272458c4cd0ef9 0x8f42e0489d8562 0x153c16848b3846e) (w 0x22de0d58690916b 0x22e62f386db0a7d 0x20c245dc8510d55 0x22fe38a88bd8356)))) (q (q (q (w 0x90c3488235070e 0x230e17282fe9183 0x178c460869b0582 0x17c4360887103e2) (w 0x8dc24986410c72 0x230435548c5847a 0x220433286a4918f 0x19e409685a10e1a)) (q (w 0x1bd428485270cfe 0xb0422986ab0a06 0x118c2fb88b28ccb 0x16ac17f816b053a) (w 0xcf4295867f0be2 0xb041aa832b0972 0x231c34d866502d7 0x1a8435588c506aa))) (q (q (w 0x91c12287b68bef 0xe1c0d588310322 0x1c5409680590d22 0x18e436086ab0222) (w 0x1a6c18082d9057e 0x19042f883030582 0x231624984530ccb 0x182c33c88710ad9)) (q (w 0x164306836d0e1a 0x178c172460d80ae 0x17b40f8830105cb 0x7b433f85b310e2) (w 0x1eda463c60d0e9e 0x6ac4188191048e 0x167c341813c8f6f 0x19842da80c90172)))))))) (q (q (q (q (q (q (q (w 0x1a44017805903da 0x1aac09687b703be 0x14a2464c1cd0d42 0x232410b88c7057e) (w 0x4b4178828f039a 0x140c37a85090e2a 0xd541b2845304aa 0x21d435286a1118a)) (q (w 0x15b2294c6ab0d66 0x4b431787b7042e 0x114c35584630e2a 0xafc16c835506ca) (w 0x17a418183010562 0xcac1b488890d22 0x1aac43a86a50a52 0x14a635086b3118a))) (q (q (w 0xf7444086e3102d 0x222c1fa86a50732 0x1ae4360859b0b62 0xc0c2f485eb0e06) (w 0x140c294869b0582 0x1a8446284530d56 0x17c446145298bee 0x8dc0f885e30c82)) (q (w 0x123431c86c110e2 0x230434d45e3847a 0x1aac2f182c10bef 0x120433245e38a52) (w 0x14a42f1848d0d56 0x1c9a294c6a10d66 0x18e42f88889113a 0x191c25245e38c82)))) (q (q (q (w 0xcdc29184a58cf2 0x178c24986090972 0x178e28388810d4a 0x18be43886f31139) (w 0x90c11b823d0bc5 0x227622b845d08a6 0xc043b8c77103d9 0xafc39382e303a2)) (q (w 0x2e406488330b96 0x1643a786610cfe 0x74631786010c12 0xc0415f82e30bc5) (w 0xda444485e90606 0x220424986a503a2 0x115c22e84530cca 0x1a84281812d113a))) (q (q (w 0xbdc27441d18d56 0x2c079817485ef 0x1dc04c80830316 0x19941c381ab08f2) (w 0x1c5402580590d22 0x1b6c34d82f70222 0xaac16082bf0d82 0x1e0432086390c6e)) (q (w 0x14a428381d1091a 0x44635586a11176 0x107c35288750d35 0x3040b4418b882e) (w 0x14242d3856302aa 0x214c43885271166 0x16842d586c10fba 0x74616086410c72))))) (q (q (q (q (w 0x19fc16d82510541 0xfdc30585270ada 0x5ac37a836d0a12 0xb040e8849306aa) (w 0x90c35588c10d36 0x1a6a0b5c23d046e 0x5aa0e8c8c103a2 0x1aac08886b30316)) (q (w 0x1a9440e856282d7 0xb7c15f88750b82 0x1f7444f869b10e2 0x157436083010606) (w 0x18e42f885a10b6e 0x222c43642a18c82 0xc0c2f486b90d82 0x18d423142f786aa))) (q (q (w 0x1bd444485990f0e 0x1f721fbc49306aa 0x9ac2e581bd0faa 0x198405980b90192) (w 0xfd2231c5bd0c1a 0x1c0c360859b0b62 0xb7c18085e90bd6 0x1a941fb832b08c6)) (q (w 0xb0415f869b10ea 0xd5417b82ab0562 0x1acc0c582a10926 0x9dc14a816b0d56) (w 0x12320b5c1310222 0x1234150818b03a2 0x1aac359816b0316 0x12b400d416b8222)))) (q (q (q (w 0xcdc19e81c500ae 0x210c3ee84930b96 0x17742d086470c7a 0x19fc33c867b0cfa) (w 0x16f439384b90a46 0xcb200dc237047a 0x16c4291883b0972 0x17a42f586bf0d82)) (q (w 0x115c00d83010bce 0x18bc170850708ba 0x6c2bf87128037 0x4440b5850710a2) (w 0x205c1e9401b8d56 0x83441b41118a06 0x1b8c27e825901ca 0x114c088829510ce))) (q (q (w 0xf520b5c3990dc6 0x62e281831f025e 0xef4201831b10ad 0x39405888150776) (w 0x4440c5800b024e 0xe6437184fd04aa 0xdec18683288223 0xf5423b803d0666)) (q (w 0xe6427f885d079e 0xaf42e041d1863e 0xc0418182dd05c6 0x1f8c458884c8543) (w 0x1ac42a782d105d2 0xbfa17bc5030dce 0x225c393432b9172 0xfde3be88ac87eb)))))) (q (q (q (q (q (w 0x12fc26c83470a59 0x11dc23e82270666 0xfdc26685430a8a 0x13fc289854f05a2) (w 0xbfa1a3c6e70d62 0x1dec157859b0bd6 0xd1a1fbc32d0e4e 0x7da17bc2f7052a)) (q (w 0x9143db834785ce 0x118e0d58831048e 0x403844ad870e 0x25c04a82e3040a) (w 0x17ac2c183010606 0x9cc01b87e08003 0x4fc44680b30856 0x1c62cd85b1027a))) (q (q (w 0x1a4402c82430002 0x15e41698715095a 0x105420c858b0d36 0x11742298255090e) (w 0x2184352812d08ae 0x12b2000c6e70d62 0x59a243c12d0e2a 0x1a0c30480a5067a)) (q (w 0x16ac31c81390926 0x223c30d87030b42 0x1a44243869b018a 0x1aac02b805100b2) (w 0x90c04a41678d42 0x1a6c01a84870d22 0x223405380c50d06 0x1624381813d027e)))) (q (q (q (w 0x124c32086390b42 0x1a6a256c6a10d56 0x182424383070c7e 0xd409e45298d22) (w 0x8142da80930b3e 0xb8c0de82c703de 0xc0c13985cb05ba 0x2cc05c80c90602)) (q (w 0x178433085eb0b06 0x1a6c169824304c2 0x1ac443086a504aa 0x1f7c09f455d8dce) (w 0x157406282a10af3 0x90c1b486010b7e 0x40b384ad0a52 0x117422b88610d4a))) (q (q (w 0x1b9c35886ab08a6 0xf7408840018d42 0x59e11a88be8223 0x1cbc29a42a18d36) (w 0x12fc294c245095b 0x6ac0fc84790552 0xb8c16384870dbe 0xc0418182d905ba)) (q (w 0x98432085f10542 0x16434883870dce 0xa86358869b05a6 0x1a422aec6db0a81) (w 0xc020b3c05902ce 0x91c29442ef85de 0x6ac23c82a9097e 0x1a4416c84870dbe))))) (q (q (q (q (w 0xbba154c2d300b2 0xa84248835702ce 0xaa402c8691070e 0x44435284190d36) (w 0x59e35886e7080e 0xc0411b823d07e9 0x190431b85f10db6 0xaa40b386090922)) (q (w 0x102420a84190d36 0x1a9437386b1080e 0x1a0a0b3c0590222 0x16841d581390722) (w 0x123431c87030c82 0x112c21b83328543 0x1a4411a87c88a53 0x112c23c84868b07))) (q (q (w 0x942c183010552 0x31434d82d304e6 0x19042f882a10166 0x1a441c38167091a) (w 0x12c02b805100b2 0x412a86e70d62 0x6c09882f70d66 0x1aac35081110d4a)) (q (w 0x7340df81e682cf 0xb8c07e828f058e 0xc0c09e82d905ba 0x17c42d085b70602) (w 0x82c26a84ac8543 0x1a4445f8247048a 0x1904248836506ce 0x1a6c16985f70542)))) (q (q (q (w 0x1ac413084070832 0x1a9412a85030dce 0x17dc150420b8222 0x19042d0813f018a) (w 0x98410582a9891a 0x44435282550a06 0x182437b83f48417 0x121e1218237047a)) (q (w 0x10ac10280350125 0x4f409f888d0606 0x16cc2c3859f0bda 0x7340df81e70b6a) (w 0xb74171828f0b86 0xc04096832d05b2 0x124430480710bd6 0xb4c24382a10c82))) (q (q (w 0x102420a84190d36 0x140c37386b104c2 0x59c10582a904aa 0x95400081110d4a) (w 0x1acc13086a10a06 0x4c4355801b05ee 0xd61ee816a8003 0x166c2f588c10601)) (q (w 0x1064196869b0f0e 0x158c4594071882a 0x177417f8843055e 0x144447861b0be2) (w 0xfda049c0c500ae 0x1a6c049863f060e 0x8f43488387117e 0x1c411a8243046e))))))) (q (q (q (q (q (q (w 0x124c322832c8127 0x17bc2cd863d0f0e 0x24c18085e90bd6 0x115c01a86a500e2) (w 0xd6170813108ba 0x1c6203847910d1 0x1c4c26e81d70ecd 0x190431b85dd0db6)) (q (w 0xf7442f8071091a 0x10642fb40718732 0x1ac437380710d4a 0x12441ab832c8127) (w 0x17bc2cd863d0f0e 0x24c18082ef0bd6 0x1c4352883f082a 0x24e17086b10dce))) (q (q (w 0x8dc11e850f058d 0x1b6c18082ff0e26 0x190431b80c50be2 0x1a94049848d0d6e) (w 0x4170803500e2 0x1acc37386b104c2 0x4c4355801b05ee 0x4ac23c83d08003)) (q (w 0xd632781ec8037 0x75c25487cb03d5 0x19dc1ad84b480e3 0xdec199409383ae) (w 0x1ccc199411186e2 0x60d2800082cf 0x13a20b5c7691065 0xd5424642058afe)))) (q (q (q (w 0x150c118883c8417 0xc02150c2d1108e 0x141c3c042a98af2 0x107c160879a85a3) (w 0xdc63d182fe85ef 0xfde22e84570b7d 0x10ae28782510eed 0x16b222bc7030759)) (q (w 0x1f2c25444878ba6 0x15762ae8636895b 0x12322bfc6670c21 0xd425a45838e12) (w 0x105c246458783ae 0x17861b484928b13 0x9c22f1c41f0919 0xa3424845f789e6))) (q (q (w 0x3e4005428d827e 0x18be18d83328c1b 0x9fa31ac2450135 0x1b8a31fc5e70d7e) (w 0x1efc18146458732 0x198637983028c8f 0x199618d847f079d 0x1f3a306c0e50c19)) (q (w 0x3941de467b8b36 0x1a0e38283aa8cfb 0xa413746f5891a 0x1bde01e83288053) (w 0x4be18f812f07a1 0x5f2382c5070a75 0x111436a470980ee 0x21404d46d5897e))))) (q (q (q (q (w 0xbcc2a2472f848a 0x21c199474f899a 0x1dee10e83008ed3 0x124a1acc3590921) (w 0x76c13e420b8416 0xd4c25841db85be 0xd661ac878786ae 0x7604e801d0135)) (q (w 0xf3a04dc2410605 0x3241d8479b88ee 0x67c3eb47a38612 0x1d7e239875e8f6f) (w 0x14b23e4c5010fc5 0x1d141d747cb8aaa 0x136c1e443af8c96 0x123404083c88f9f))) (q (q (w 0x1f5609083d28103 0x13a4283877f0d09 0xf523bfc41f058a 0x2a3ebc1210ea2) (w 0x45c0a647e180c2 0x2023f1c05d035e 0x136c0404815880e 0x1884295481d8f02)) (q (w 0x20c603a809e8c43 0xa1a1eac39907a9 0x1e442464837839a 0xf3437e84b08f23) (w 0x210e155816c9077 0x102c22a83930101 0xafc4438302908f 0x21461c1849e909b)))) (q (q (q (w 0x41c1e5485387c2 0x21a6125826490af 0x21b61db802b0775 0x4e243ac19b0925) (w 0xb843684887834a 0x116c3db488b88b6 0x225e26685488f6f 0x8ce2a482330329)) (q (w 0x125a1f4c3e90ddd 0xee2377c38307c2 0x126244ec0f50622 0xe1424c48ad8366) (w 0x22ee1c4849c9173 0x22fe160842502d5 0x23061cc83df0db1 0x230e26584710a91))) (q (q (w 0x9923aac5530ea9 0x120c2a448c581a2 0x112429a48c78996 0xe0c24c48c989f2) (w 0x233623781ad1197 0x51a405c80b0c99 0x15c432648cf80ce 0x1d960d7876491a3)) (q (w 0x234e33385c704c9 0xbfa1a4c3490775 0x235615d863f8c7e 0x14f246bc2430601) (w 0x15c413348d985c2 0x23760d9849e91b7 0x237e1e7804707a5 0x238612582e104fd)))))) (q (q (q (q (q (w 0x238e32b85dd0ecd 0xf7442fc4f910bd 0x3ac3ff48e58732 0x1ffe1cc83df09f2) (w 0x19aa473c47f0cd5 0x1262335c46f07c2 0xe0c24e48e986fe 0x89e11384d891d7)) (q (w 0x23b622081ad0931 0x14aa46ec47511b9 0x1dc04f48ef8576 0x153c15048f18702) (w 0x23ce0cf82fe8543 0xf4a3d3c39f0f4d 0x1840a648f5873e 0x6dc0a4411d823a))) (q (q (w 0x23e6178828e91ef 0x9c23ecc5010fb1 0x52247dc0f109fa 0x1043eb48fd8362) (w 0x183a3ebc503007e 0x140447c460f88e2 0x23fe15d82fe91f3 0x1b1a480c0650651)) (q (w 0x7dc28d87bd05d6 0x240e12382450d8f 0x2416220807702ed 0xa0416d80a30ba1) (w 0xcb20edc27d03b6 0x20d21a1c34307e6 0x34c2b2483586e6 0x105c3e14907817e)))) (q (q (q (w 0xe7407285668f87 0x1f2617487c88acf 0x854151c2a303ed 0x1e6a10ac5310a5a) (w 0x512296c4ff073e 0x10e4387479b80d2 0x107c16087808e1f 0x206e40d84b49213)) (q (w 0xaa602c82430551 0x1b8a322c3dd0c89 0x6ec04e490b87d6 0x16409f490d8712) (w 0x141c22d853a921f 0xbd620b82f49223 0x14c238fc3ed0e3d 0x13c41df49138886))) (q (q (w 0x20260598808922b 0x226c1a984db0f09 0x245e12d87d09137 0x2466283867f0a4d) (w 0x213e1cc84f9109d 0x246e0dd8389093d 0x24760dc838510c9 0x2182482c1b91209)) (q (w 0x67c17b486189f2 0x7461ee81d085ef 0xa82154c1a10551 0x105419642a189fe) (w 0x304431491f8812 0xefc01681ca8183 0x224c29984f10422 0x112407b82d30e5a))))) (q (q (q (q (w 0x163c2e8486389f2 0x98c10d829b0146 0x1e3414081e904ce 0x92c2ee85b70ae2) (w 0x7f413145d183ae 0x16dc2b885d103d2 0x7a20fec1d70496 0x75c10e8223090e)) (q (w 0x28c2b1421d8cee 0x12a414080190b1e 0x1cc435c86bf04ce 0x70c12585af0b5a) (w 0x44133448783ae 0x7f6125857103fa 0xc2c284839109c1 0x541a0887f0ac6))) (q (q (w 0x193425484a70c0a 0x7ac0f4803303fa 0x15842f98659090e 0x75c25a80930b82) (w 0x8760e1824b043a 0xe46288839709c1 0x142c185863309c1 0xd04300887b0bbe)) (q (w 0x155c1c785f48617 0xc2c288839109c2 0x129c1a08201043a 0x24c0fe864d0952) (w 0x12d40f5803303d2 0x197c264409383ae 0x76402881ea83fb 0x87639b826883b3)))) (q (q (q (w 0xc2e01281ad02f9 0xe3e28a84370e59 0xe4613388d10951 0x18ea1cbc5011109) (w 0x138609c84878d9a 0x137c29387a91025 0xf9c24b451189ba 0xf8c48d45618706)) (q (w 0x28c2fd45d188da 0xf222efc13f027a 0xc5c3bc45f38202 0x18ec1e381010c0b) (w 0x42412982808c67 0x10843d983a88cbf 0x352366c6c10e06 0x42c06ac5570b1a))) (q (q (w 0x12723d4c1070212 0x12723d9c37f0882 0x26a409c36f08e2 0x84c151409b8342) (w 0x1c740bb8179045e 0xdc08742138322 0xf42087c27f04fa 0x2402020c03d0082)) (q (w 0x1184393422f8622 0x93429b42a388be 0x1c762a883968a6f 0xce624883390919) (w 0xf7e34983df0d55 0x221606d80e70015 0x240630482410e4d 0x1e3c25383410979))))))))) (q (q (q (q (q (q (q (q (w 0x155c2ba43418386 0x115420486f48aeb 0xe41a987789237 0x122c00c83070146) (w 0xeac1d483c70c76 0x1a2438187750c7a 0x116c1c686850d0e 0xc0c16d88b28ef3)) (q (w 0x67c2f1492185fe 0x248e3a684b28bc7 0x8a2492c1c304cd 0x156c08642298522) (w 0x7c60f882e4821b 0x1802172c0a301a9 0x1fca2adc45908aa 0x1b04398842501a2))) (q (q (w 0x231615c88c48fe7 0xc4407783eb0771 0x138c2778028924f 0x24ae0eb878c9253) (w 0x129a496c5a10275 0x643d4480b9016 0x2b4005492f8752 0x222c1e6402b8056)) (q (w 0x1d441e940ad88b6 0xab415b85c28ea3 0x24ce38582fc9263 0x77426289070685) (w 0x1c4c13285251066 0x1cc4360878d0a7a 0x179c2f486bf0db6 0x141c170824b05fa)))) (q (q (q (w 0x14442bf47138576 0x93c0e9457f884a 0x131c2de4907849a 0x15d62ba805a926b) (w 0xc0249bc3190969 0xbc440c4939834a 0x46c1e848198a02 0x24f605f810c9277)) (q (w 0x193e3cb864f0965 0x222c36986030a81 0x1e5e22d810705c2 0x1dda49fc3090c65) (w 0x222c05686d3095e 0x41c170879708b6 0x1dde2058822815b 0xc0a3cbc38d0751))) (q (q (w 0x1b4c30145838b06 0x41c301c8030da2 0xaac17e46d185c2 0x24ac37f82629283) (w 0x70c13149438496 0x251e1268262928b 0x10f423783db0931 0x6fc11e81ee87b7)) (q (w 0x97409187f883df 0xc2425447f9873a 0x108429144a9838a 0x16f40ea85ca8a47) (w 0x404082856483ab 0x252e0d288fe9293 0x12624a6c1070cd9 0x4b4400494f87ce))))) (q (q (q (q (w 0xb742e049518a06 0xe34366495385c6 0x178620d85e08d9b 0x1e324aac10b0b95) (w 0x24da0f0c2fd03c2 0x88c259478d83ba 0x3bc0a54223843e 0x43c0028594926f)) (q (w 0x43e1b38726800b 0x1d922cac25d0fed 0x69c46b495781ce 0x231426f861c91af) (w 0x116022818e89bf 0x137e2b8870309bd 0x256602881050275 0xf2a38ec4750e39))) (q (q (w 0x256e4a485650632 0x244e2aa82d31225 0x226618388990751 0x224631983171121) (w 0x11841e3835b0e09 0x172c448860092bb 0x22463a686bd071a 0x10a62dd862d0851)) (q (w 0x247a316c4bb0a49 0xec0f5495f9292 0x258611e85bc8077 0x258e0e182b904d1) (w 0xadc4b2c1c704d1 0x18b615f862c92cf 0x1d0e07482910e85 0xa224b4c565123d)))) (q (q (q (w 0x229e2758505114e 0x24f211cc2390b79 0x1434196493d81a6 0xd6e2a0853f06b6) (w 0x179413482070979 0xe408642078386 0x143c14d853e92d7 0x25b61a984908537)) (q (w 0xa3a4b7c1b70e3d 0xfb40a449718a02 0x1084207860092e7 0x8e611f823892eb) (w 0x8e410c857503d5 0x251a10cc5cb0b7a 0x8640f442398566 0x28c086421983a6))) (q (q (w 0x9f414f8666847f 0x6fe0df85bc853f 0x77a2bac65b040d 0x110c4b746678086) (w 0xce019803a928f 0x251a01dc03103d5 0xdc01d41eb8aaa 0x23aa019c0330796)) (q (w 0x6c44b9403b835a 0x94414f43cb8232 0x25be16f85c0853f 0x20f24b9c383092d) (w 0xbcc44b474f8e9e 0x7da44bc77d107b 0x1374131497785e6 0xab415b85c092f3)))))) (q (q (q (q (q (w 0x25e64bc852692f7 0x1522119c2f30465 0x6c434c497d85e6 0x225c451497f8352) (w 0x3f438048978a9e 0x22e61f688b89303 0x84a1a3c2ed068d 0x11d401d421382ae)) (q (w 0x260e23a88968077 0x261615b81c704c5 0x24f601c80cb1279 0xce44a483530659) (w 0x4cc0648491108a 0x44c109413388b6 0xd4e1f6811c8427 0x261e09181290015))) (q (q (w 0x262635c87031131 0x262e1a387af03ed 0x23f243bc87705f9 0x4643c948fd8232) (w 0x1a6c0628692931b 0x18ec09983c6931f 0x4ce1c686250c7a 0xf1e1bc830f0651)) (q (w 0x1a0a214c33f0851 0x1a0e1c687b70832 0x1eee28382c10f75 0x44e08981170015) (w 0x59a4c8c4310665 0xcca0b3c51508e6 0x59c475499388e6 0xb4c37389130aaa)))) (q (q (q (w 0x1f6a0b3c1ad0d62 0x110c0b349958332 0x265e23d833282cf 0x1c0c35c889906b5) (w 0x1e8406786390aca 0x1edc41f845b0ef2 0x10641c682e10d06 0x222c31d435b833e)) (q (w 0x1cb434d477988b6 0x1592396c4070832 0x1e3635a832d0f1a 0x1ede07487bd04d5) (w 0x20241fc92d0c4d 0x2f40cf835b0216 0xd6e22d838d0832 0x1e3244cc2e309d1))) (q (q (w 0x1cd23c6c6bd0e9a 0x105c3ed4735862e 0x266625d82a2925b 0x11239fc73f0751) (w 0x19ec09e4045808e 0x266e06e800a8cf7 0xcca4c8c4411321 0x265a233c46708e2)) (q (w 0x72439d44718906 0x21de1718876932f 0x260635082491301 0x20ee23083171075) (w 0x9924cec1570015 0x1e5431d46d38da6 0x2a3cac45b1066 0x34434148219042))))) (q (q (q (q (w 0x10842078726933f 0x1ebe17587ae9343 0x1b7641986dd1009 0x23122bcc57905fd) (w 0xc6430249a38e62 0x268e4d185d48c0b 0xeaa4d2c0870139 0xc244cb49a78822)) (q (w 0xeac184895e932f 0xcca4afc38d075a 0xcca4d4c42f087e 0x209c24d875f085e) (w 0x176a24dc1b10dda 0x209a2edc1dd0632 0xcca4d5c6ad0dda 0x1ab23afc75f08d2))) (q (q (w 0xb6c4b7471d8e3a 0x1ab424d869292df 0x126c4d5875e8937 0x1ab434981b10dda) (w 0x1d7e4a982fa8937 0x1f6c2cc842908ad 0x195425844298272 0x176e08585da88af)) (q (w 0x187239cc7390755 0x17e230ec5cf0e8a 0x101c1d38533096e 0xa7e35f829e8bf3) (w 0x144c2a283610cd1 0x19a60d187b086c3 0x81e39886b9040d 0x1c820d1c1a3121d)))) (q (q (q (w 0x1c862ea87310386 0xa023d8c83f0c75 0xa06083824b0e42 0x14cc35c84b70bc9) (w 0x19b41e484070c3e 0x15c41344721871a 0x1c8431d82ab0c4e 0x117c19647218386)) (q (w 0x187630e8268907f 0xcca4d5c7c70275 0x12a404949ad87f6 0x176435c85b30caa) (w 0x26be12581c30baa 0x1ae41d588490bc9 0x1da404e49b18e06 0xe14217843f0ed3))) (q (q (w 0x12c02c86911176 0xccc1b988bc9367 0x5f40ad815700ee 0x75c14049b582f2) (w 0xeac49186108503 0x26e63e38268936f 0x7da4ddc4c103ed 0x25b44af49bd85d6)) (q (w 0x1af43a2863d0f0a 0x9a427085c70b9e 0x116c1c681c30196 0x914408495f834a) (w 0x25b603387e09023 0x139c272815f0809 0x32c0d286f482bf 0x18ec11f83aa937f))))))) (q (q (q (q (q (q (w 0x16dc35e87450066 0x26fc32686430c96 0x15d2325c38d08b6 0x93c2b8864912b6) (w 0xeac39c861b0c2e 0x70c3a083070612 0x24aa2bac0cb071a 0x92c17088c50dfe)) (q (w 0xb5426687c88c2f 0x18143c246ff859a 0x192c35e84150812 0x2fc069838d0c86) (w 0x16cc019810c8c97 0x1734184824f0d7a 0x1c843a088d30b8e 0x70c22d838d04d2))) (q (q (w 0x19541ac48c592be 0x18cc30086370c46 0x256e1c685cb1122 0x256c0e283090e81) (w 0x1bd40828101082a 0x256e1c684e11236 0xbfc4e0c6810abd 0x151a4e1c2e10eba)) (q (w 0x1f2417484cb135a 0x14bc29884c1097e 0x26b6280854f0a26 0x1ccc4e2c471072d) (w 0x153c15c89c78d36 0x129c42483aa9393 0x17342e786490e8a 0x70c1c689c904d2)))) (q (q (q (w 0x3444e348498a9e 0x21262a7869f1092 0x1bfc34d80d10c39 0x70c1c688490556) (w 0x1acc38e854f0d3e 0x105430f893e8c3b 0x26c43a0891b020a 0x32c0d284e1137e)) (q (w 0x129a38ec1c3071a 0x1734204864910f6 0x86412782670e72 0xc1c18482b7055a) (w 0x129a10cc1c30e82 0x1ce432484070e92 0x231413484dd0b9a 0x19442c786b50432))) (q (q (w 0x26c439085af0c3e 0x1c740e1851d071a 0x1bf43c2472188b6 0x8fe11f80390b1e) (w 0x1d40b983470e2d 0x1a4403480870132 0xccc11f8081034e 0x6a429984370222)) (q (w 0x17e425384b70232 0x1a4c39080d30c96 0x267c34d87330e3a 0x9dc0e1838d08b6) (w 0x74c459880a82e7 0x1f34156824f0ac6 0x19342b8826912ce 0x101c29984b7094e))))) (q (q (q (q (w 0x1d04184851d0aea 0x16bc0e1861f0066 0xce24d838d1362 0x34434989470d35) (w 0x1ab401984378196 0x22cc327403382e6 0x40441181d30ac6 0x246c15b82ad020a)) (q (w 0x116c0d2895f09c2 0x70c3a083070612 0x102443d4173871a 0x1c0c35c85e50756) (w 0x1ad401c82190b5e 0x1d04183851d0f0a 0x86615b838d0386 0x19642c7824f0aad))) (q (q (w 0x15c4103865504ce 0x70c313861f0c46 0xc0c0d3805a840f 0x21ec43e857703de) (w 0x1ce4253850d123e 0x16cc32485e911a6 0x4342e68731049e 0x1ad410c803904d2)) (q (w 0xc2428e82070f0a 0xe340e18741060e 0x20ec43d403982e6 0x259c2f282ad1046) (w 0x10242b886b904d2 0x18ec33686270c3e 0xe343a083070072 0xe622d81c30a3a)))) (q (q (q (w 0x182c16e85a302a1 0xdb428683f90cde 0x1a2424587870c12 0x18940d386550c6e) (w 0x20430f86230d7a 0x8fc18383a70c76 0x34c05f864b0f1e 0x116c4cf80390196)) (q (w 0x70c1c685550d5a 0xd94034881080b7 0x18dc0d3848b0d22 0x18ec1d386bd0102) (w 0x1a4c166878f0352 0x1a6c069864b047e 0x116c4cf803912be 0xe615581c3071a))) (q (q (w 0x7e40f48347106d 0x252432d834110fe 0x23aa086c1c301fa 0x18ec09c8453032e) (w 0x14740988297021a 0xe343a083070612 0x126c34f81c3094e 0x167c3a283ab080e)) (q (w 0x173c35e85b30c92 0xe3413485c70b9a 0xe435682ab0386 0x9dc30e805b0066) (w 0xe435684370d3e 0x9dc30e805b0066 0x10243c640338d3e 0x99c39c83070b8e)))))) (q (q (q (q (q (w 0x92c1c689970e76 0x8f43b689848073 0x126c01c80d303b6 0x197c2b986b30a9e) (w 0x92c0eb89af0bb6 0x70c01986a10502 0x25da019c38d0d3e 0xd1c0ca403985d6)) (q (w 0x4361b3849080b7 0x5ce02c81a11149 0xc2444f86190759 0x41402887b083b7) (w 0x81e028813c83f3 0x157a10cc24d0e4d 0x27043cf423f8db6 0x1cc42af82648503))) (q (q (w 0xbf42f385e90db6 0xd062a8860e85d7 0x244a1b6c5530ba1 0x6b41ed43a789f6) (w 0xfe60dd88b887b7 0x2252150c4810541 0x140c3a844378402 0x14362a786fe8917)) (q (w 0x229a288c4250a21 0x70c049455189e6 0x15ce0d589b48127 0x84a2bac2c50fe5) (w 0xe34319421381b6 0x163e20387da8aef 0x1bd22d1c1071329 0x6642c745af871a)))) (q (q (q (w 0x14cc28b89ba8b1f 0x24a28bc2cd0a62 0xbea2e8c74d0b66 0x181425a42fb8bce) (w 0x176e0398986896b 0x22aa2f2c4691325 0x1ebc11981f7059a 0x20f428b42338a9e)) (q (w 0x69422d895a8a2f 0x17e635986ad0d26 0xcc3a186830d35 0x1a8435685f90d66) (w 0x59e28e81668bf3 0x18442d0888d1121 0x134441a460f8c36 0x10bc24a83331366))) (q (q (w 0x6cc1928555087e 0x127a192c0590d22 0x115a24ac8270bca 0x18141968623098a) (w 0xeb418485650aee 0x104621184110c1e 0xd3c299806b1085 0x6cc45d85e5097e)) (q (w 0x4fc02c83250d22 0xeac30d85a10b56 0xc9c34983830aaa 0x4040fc838d0822) (w 0x1acc0b3869b09c2 0x1ae01985f90d26 0x1c0c4c489a71121 0x4fc0ed85990b2e))))) (q (q (q (q (w 0x6cc34880590486 0x59c34d806b092a 0xe340fc84e10202 0x17e41c185550066) (w 0x59c34d406b8d26 0x1d7a0edc6930332 0x17bc04b816500da 0x4fc2ce859f0b0a)) (q (w 0x1a441b580590486 0x16e42df81b30c16 0x12142038423093a 0x23ac192849e80db) (w 0x4fc02c86910366 0x1b41d5861b0b42 0x1a4c1c18555071a 0x1a6c22f846108a6))) (q (q (w 0x1acc0ed806b02ce 0x126a035c0330bf2 0x1554242806b0262 0x20bc4c5406b8bf2) (w 0x4744cd4097868e 0x4640d888fd0ffa 0x18a208ec3ed0522 0x1a4c359810705c2)) (q (w 0x1b43ed416580d6 0x15541c181db0852 0x1ab4019838d0a3a 0x1ac34981070ef2) (w 0x59422f846108a6 0x344b4406d8d66 0x15cc199807d06a2 0x14d426a84c1097e)))) (q (q (q (w 0x56c139889309e6 0x101c0be8179004a 0x9f2006c2d309f6 0x1b6c2af8541095e) (w 0xeac30d86110bba 0x3a40d4800d0c2a 0x1a0c084810b0d36 0xcc1c6845b0ef2)) (q (w 0x1ac03686b305c2 0x1ab42aa849a801b 0x360368131001a 0x13ec4d688b10f91) (w 0x8ca035c8b50a9e 0x1a6c169873308e2 0x153c27d8197033e 0x144c39685ae80db))) (q (q (w 0x3407e806d0a9e 0x144c396866d0066 0x1b6019800d0a9e 0x260a03ec1070935) (w 0x1f4356866d080e 0x34035854f0d42 0x184a036c06d0066 0xe3403e83c50e5a)) (q (w 0x153c019806b0d42 0x152203ec00d0a26 0x1cb44db84c30072 0x114c01988b5071a) (w 0xe600685130a9e 0x153c24d858f112d 0x144c35683a70d36 0x114c0eb807d0072)))))))) (q (q (q (q (q (q (q (w 0x1ac350838d00da 0x2a006c033001a 0x56c0c8402f805e 0x1b614082fe8073) (w 0x19ea013c0270625 0xb1a03ec0590342 0xbfc11b823d0536 0x22da0b2c1a51272)) (q (w 0x101c2d0817d0cd2 0x59e1e480810c4e 0x4142e581ef0b79 0x2cc0128167026a) (w 0x59416e82e3034a 0x16d434482d310f2 0x4cc34f87290bde 0x32406580c50172))) (q (q (w 0xe3428e8693131e 0x9622d800d0166 0x10643d0896b0101 0x1a6c06780bd033e) (w 0x341c682770e86 0x1c2099c13108b6 0xb9418481c50022 0xcc130813102c6)) (q (w 0xb84314810b001a 0xd6c34d413588b6 0x4cc350800d026a 0x1ab435980250066) (w 0x13ec1658630804b 0x14bc108826a8267 0xbcc27d877d03ee 0xccc494813306c2)))) (q (q (q (w 0x1ccc1c781cb052a 0x21e42a788b500d6 0xcc27d898f05a6 0x4ce012800d0166) (w 0x25f209ac54b0065 0x14a426586c708e2 0x153c45a87331146 0x596012803305a6)) (q (w 0x129c3a781bd0b25 0x1cfc183878d0c86 0xd2c22683f107f6 0xe94451852f096e) (w 0x13ec28980b3071a 0x106400680bd019e 0x59e45a854f0d36 0x1d3435a81fd0ced))) (q (q (w 0x75c0f485ad0d7a 0xa7c16d82fa83b7 0x6fe0df81da83df 0x172c18c804f0b0d) (w 0x91434881ef037e 0xdec25f84d9046a 0xbcc2a481d708e2 0x85c2a78539071a)) (q (w 0x59c155877d099a 0x67c00680bd019e 0x4d435081650d36 0x9609980250066) (w 0x1ab205ec063028d 0xc2c4494025804a 0x2cc2aa844305a6 0xce0198025001a))))) (q (q (q (q (w 0x31401284850935 0x155400680330d36 0x179424e400d804a 0x70c46d4025835a) (w 0x40436781388067 0xe743fb40cf872a 0x4d64b385fc8267 0x5f20b2c95305fd)) (q (w 0x65207ac07301ea 0x6fe2398167810e 0x76e21984450665 0x12fc42f84f10f95) (w 0x7e611d893883df 0x2a0fec24d04c9 0x7ec18140e381c6 0x81a0fdc2b704d2))) (q (q (w 0x175c3ab4207820a 0x116c17088e11116 0xbfc16e88b28423 0x57419942338606) (w 0x155c2c680d684d7 0xa0620e872681af 0x1c7a04cc0830131 0x6c414dc5550876)) (q (w 0x17fc4048268853f 0xb2e4998944858f 0xb9609c87c710d1 0xbee0cd80c30ce9) (w 0x1b4a185c24b020e 0x16642cb87310d7a 0x41c33443138272 0xd2e0618312864b)))) (q (q (q (w 0x30c1adc9b9027d 0xae417d43618572 0x234413442fb8496 0x4de02c813686d7) (w 0xb921c7c4831079 0x2ac07d42e5820e 0xf9c1bc849681f7 0x6640e18360874f)) (q (w 0x231c1c789bc86c3 0xf262df88b2871f 0xb7c1f8c2370601 0x51c1ce87e087f7) (w 0x44c1f589270776 0x3ac2248411924e 0xfc617183f08847 0x2632214c24503ed))) (q (q (w 0x1c2222c0f10522 0x252202ac1c500aa 0x15c338407180ae 0x115e02b87ee889b) (w 0x1b6c35e889b0921 0xaf411e8302892b 0x126e1488792892f 0x2552211c4f90845)) (q (w 0x6a421141098212 0x31c05b85648847 0xdce1b989a4893f 0x7ba25bc54f0a2d) (w 0x7be1f3843b09f2 0xf3226ac39b0f89 0x17ca1e6c1050632 0x28c06b4395872a)))))) (q (q (q (q (q (w 0xae40cf879c8147 0x13ee36a89c489b3 0x41c056888b0f9d 0x69c34640ad88b6) (w 0x1c2c4a24517833e 0x14be0cf82b90606 0xf3a299c067126d 0x4b4144454989ce)) (q (w 0xeaa2b9c2d90abf 0x32c09c45778ee6 0x107c16287808b1b 0x7560e781d48b1f) (w 0x18044ba841301ad 0xd1403740d78b96 0x164e090828e868b 0x2434153824703ed))) (q (q (w 0x20440df8087031e 0x1f42153c1bb06ea 0x25ca2dac4eb09de 0x268c47045b9885e) (w 0xa3a2ebc6a10496 0x3439240498092 0xc6c1e745f38d56 0x17fe23586068bf3)) (q (w 0x17e623583e10bf1 0x1522302c4650b71 0x541d8454989c6 0x19042d080c9027e) (w 0x13521d8c6390e06 0x4409c44d5886a 0xc44474011827a 0xc63d18139027e)))) (q (q (q (w 0x1822303c40b0659 0x49c058423b8476 0xf3a058c3a104ba 0x9ba093c4ef09ea) (w 0x98415582c10d2a 0xf3e0d0822a84df 0x182e0e182e11285 0x12307c44111d1)) (q (w 0x2fe12580bf01a6 0x63a069c2930291 0x10e4412416182c2 0x171c2e885cc8c23) (w 0x4b447c45d18496 0x18560d0890e8c27 0x1d2a30cc12d012d 0x25ba30ec3e30236))) (q (q (w 0x92c46a461f857e 0x2e406485628c47 0x18a627e83b68c4b 0xefa318c07502e9) (w 0xefe27e84070c1a 0x237a306c46b11bd 0x88c3bd463388ca 0x190e02f80988447)) (q (w 0x15c4325c6c112f1 0x2512336c6410c72 0x19be39886c10fe2 0x192a115c1a70455) (w 0x109c393464b8e62 0x19d60eb87e48ce3 0x41c3c187c70279 0x1a0e15d879c8cf7))))) (q (q (q (q (w 0x9a233ec4fd0cf9 0x19f2346c0c3058a 0x6a4109467d873a 0x5dc152817c8427) (w 0xb040ce8302854b 0xe460e183908d2b 0xeea35ac46511e9 0x10f44a746cf886a)) (q (w 0xe7407283ba8da7 0x137c31c439d89fa 0x30c3cf44df8c82 0x14f237ac24b0332) (w 0x1b6c06b880306ba 0x179c00b80bb006e 0x1a0c3cf863f084e 0x92c3ae87eb05fe))) (q (q (w 0xb0417086f50a0e 0xd76059896281af 0x113a341c2371271 0xb42198c32f0662) (w 0x39c46742d188b6 0x1bd63df8694889f 0x73418a8747051d 0x1cba258c4b30962)) (q (w 0x194c25946fd8702 0x16be20b85ae8dff 0x1a1a38bc25103a9 0x1f5229ec53d0dfe) (w 0x1aea37fc3e50a06 0x46c3b246bb8d96 0x1c7e1c288dc8e3b 0xd3a054c1530151)))) (q (q (q (w 0x220a03cc30f00f2 0x54e265847d09fe 0x1862187c05d0131 0x8842e046198356) (w 0xedc01584048443 0x1c8627284048057 0x150a36ac54f0da9 0x144c2a382150462)) (q (w 0x235a10ac4f90a9e 0x141c2c7423185c2 0x163e1ef83ba8a87 0x190a24ac45b0929) (w 0x22c0c6437d86fa 0x22e12d8159051e 0xff2321c19f1211 0x8dc0f843a38746))) (q (q (w 0x15bc068851087fb 0x1ac42b7869a8a23 0x1aaa2b7c6a50d3e 0x1a52396c6a5001a) (w 0x13f422246958486 0x14ce1f58532888b 0x14ac10d833b0e4d 0x2134438830305fe)) (q (w 0x113410385ca8677 0xbf410085248e73 0x8741d64201857e 0x10b421c8332843b) (w 0xbf43798832875b 0x64a292c2e10582 0x8241a246f382b2 0x1cee2378950868b))))))) (q (q (q (q (q (q (w 0xe9a0dfc1b3037d 0xf9c38743a78872 0x164e28185928e1f 0x22a2319c39f0c65) (w 0x11f435d473f8a06 0x144616285108d77 0x25a049c24b0125 0x90c0b940978356)) (q (w 0x1f6121807c82e7 0x1bd2153c473054d 0xf9406946f58582 0x8ee11d890081a7) (w 0x1262258c5030961 0x1d0e24283ed12fe 0x26a174c2e91071 0x1404174409b857e))) (q (q (w 0xdd61ba836285d3 0xfce28483f30a4d 0x1d1e0d281070101 0xdf2372c2c50dc9) (w 0x187c180437d80ee 0x1b2431288b31242 0x187e2d085f1040e 0x1b2602b80c90275)) (q (w 0x137413c820103a9 0x18d20eac25304a2 0x75414142798712 0xe20eac2e104fe) (w 0x24a01cc47b0352 0x17543988925018e 0x31e2ec86550b66 0x101231ac43d1139)))) (q (q (q (w 0x7820adc15b0862 0x1c720f0c5dd0be2 0x190424a471d87ca 0x17423a4c5970b42) (w 0x42c40d45d18612 0x11ec2a343198632 0x10b41f445478a32 0x37441043e98736)) (q (w 0x17da3a5c25501da 0x9543ad45f789ca 0x4e4038813e8e9f 0xafc25d864680e3) (w 0xe0c3aa4647847a 0x1d562a985608ea3 0x18922c5c58b0be9 0x116c36845f5820a))) (q (q (w 0xac4128863e8eaf 0x1af43f3827e84a3 0x91c214475b8d7e 0x1d7e21285248853) (w 0x74a3b6c4250fd5 0x17c411841d38172 0x198431647738d16 0xfc2330c2bf047a)) (q (w 0x18f424a477b8d02 0x1e5a3c2c5e70bde 0x1dcc4024787882e 0x1e3617088f28ee7) (w 0x21d23cbc0750fe9 0x6b4369479d883e 0x8d400e47a188ea 0x183419947b1901a))))) (q (q (q (q (w 0x5c4397460d8c66 0x18ce04281ab0326 0x126a3a9c5550ea5 0x1e0a24dc4e709da) (w 0xdf20f0c57103c2 0x11f4425437d8356 0x94e129871688fb 0x139e12a829111f5)) (q (w 0x92c49285d10721 0x1c5e20b83aa8ba3 0x31e12580c71255 0x56a2d7c45b0b5d) (w 0x574395415b88d2 0x1a5a0aec51908ee 0xfb407884698872 0xc6105803088ef))) (q (q (w 0xd8a105c46d05d1 0xf1a174c31b08d6 0x1c1f680670642 0xf41434067865e) (w 0xf9c234403d807e 0xd8e1018268865f 0x1dda00fc01f0015 0xab429b43c78836)) (q (w 0xfc44bd823288d3 0x1466336848c8467 0x1aa229bc4dd0fd9 0xe5439c466d801a) (w 0xafe15f85c28d2f 0x1eb229bc53704c9 0x1cc41634777880e 0x434f42c78386)))) (q (q (q (w 0xab416e82ca8003 0x1c641e7424d849a 0x1a0427442cb8196 0x92c3cc46819296) (w 0x3417a86b08e33 0xe4612583908f07 0x2fa128c2db04a1 0x24bc17a40bf806e)) (q (w 0x1a1415d87030ef2 0x105c1c688050dba 0x9fc05f827c85eb 0x19b435140bf8496) (w 0x9fc129828284fb 0x9fe08d886e84a7 0xc3a1cdc39b0d9d 0xbcc0c9430f835e))) (q (q (w 0x1ef43184193810a 0x3840ab81930d8e 0x5d403a86c685e7 0x1b240ea41758326) (w 0x179c33985970bba 0x41c42b875b0c4e 0x94a0eac38d05c2 0x141c17b46318d92)) (q (w 0x170416f86828cdb 0x3fe07f88868b83 0xc22aec55d0919 0x1e92341c19b0832) (w 0x4941e946c98a0e 0x1be437246cf8742 0x1e7a372c425058a 0x22723bcc24b05c2)))))) (q (q (q (q (q (w 0xc5441447998892 0x13e401583ba8f3f 0x7228ac5150866 0xa8434f401d8852) (w 0x11602283208543 0x1a7a3d2c0eb0ec5 0xa434f43bf877e 0x59e24181668053)) (q (w 0x9fa241c4e51229 0x4941e8427f8636 0xcee1f9833a8f7f 0x1d4a07bc0f70d3d) (w 0x89c2a2437f86fe 0x3a434f4227899a 0xfce15d856a81d3 0x1a7a05ec1af0179))) (q (q (w 0x864132425984b2 0xbfc181821b03f6 0x142420587808433 0x12e41b486208437) (w 0x66406181fa86d3 0x186c33f87aa83f7 0x102c2d5816c8817 0xb3c34f440b884a)) (q (w 0x9b6136869e859f 0x1a7a138c2710d3d 0x3c434f427584ea 0x9ce139869e81e3) (w 0x1a7a079c0f30d3d 0x37434f40e181c2 0x396072869e81bb 0x1a7a076c0ed0d3d)))) (q (q (q (w 0x13f434f40f981f2 0xa46148869e899b 0x1a7a12ac2550d3d 0xb2434f425784ae) (w 0xa5e13082968593 0xb5a149c2610525 0xb4c34f42d784c2 0x13f6373869e85a7)) (q (w 0x1a7a2b5c7b50d3d 0x1ef434f45ab8f26 0x152e2a5869e8dcf 0x1a7a106c20d0d3d) (w 0x216c34f47538efa 0x1c5638a869e8efb 0x1a7a353c6a70d3d 0x1b8c34f4781916a))) (q (q (w 0x159e2b3869e8dc7 0x1a7a322c6450d3d 0x240c34f47939216 0x1ed6431869e8f57) (w 0x1a7a114c2290d3d 0x1b1c34f47bd912e 0x1ede3db869e8d8f 0x1a7a035c06b0d3d)) (q (w 0x9bc34f411d823a 0x3ee13080fa84df 0x1a7a069c26101a5 0x984152439d873a) (w 0x18a6314869e854b 0x15ba33ec67d0d3d 0x111434f426184c2 0xfa61f4869e888b))))) (q (q (q (q (w 0x1a7a2b7c74f0d3d 0x1d2c34f45f78bee 0x139e273869e8e97 0x1a7a24dc49b0d3d) (w 0xbcc34f447788ee 0x5d60ba869e85e7 0x214a34fc8590d3d 0xac415f474f88da)) (q (w 0x1f16240893a857f 0x5d60ba81930dcd 0x2172071c89d01c5 0x9d20c9c39907ba) (w 0x166c34b42758522 0x1a5e2f385eb0d7a 0x1a5c479849712a5 0x116c0cf85bf0c02))) (q (q (w 0x33a3e3c41d081a 0x16f410385cb0182 0xfc422682dd12a6 0x1e143a488f3092e) (w 0x30622d819f0f8e 0x1904420833907e9 0x165c2d087490db6 0x33a1fac3f1092e)) (q (w 0xd64304444d816a 0x17cc45082ab079e 0xce4203840d0786 0x178c358848d0922) (w 0xfd43a686410d66 0x1a5c39c85970b42 0x136c32143f5889a 0x1cc43608536889b)))) (q (q (q (w 0xc7c37b83d4892f 0x249c06f800a89b7 0x8c269834e8a6f 0x11bc1d3880101f6) (w 0x138c26d85370c52 0xde418683990e1e 0xde41ed832f07c2 0x21b439083328047)) (q (w 0x17e440080fb02fe 0x5fe011839907c2 0x3ec107802b0665 0xf8427184eb10da) (w 0x232a015c0230732 0x20ac19940fb82fe 0x5fe18f83e1041e 0xccc232802b11e9))) (q (q (w 0x241ce80ab041e 0x2a015c02307c2 0xe641f084e310da 0x2a055c02b0cd6) (w 0x2ac07d866b0c8a 0xae1f0802b08de 0x37c005811f02fd 0xf6a055c023124e)) (q (w 0xae055802b0706 0x18341dc83110015 0xe6401583bb09c6 0x1012055c3e10046) (w 0xccc23288f5015e 0x138c27285f90156 0xf84011802b0776 0x49410740238732)))))))))) (q (q (q (q (q (w 0x8c21c842d0666 0xca4020801e8057 0x1b84005401f8766 0xc6c2a48399003e) (w 0xac01183e10cd6 0x8c1d6846b0706 0x10bc21f862e803f 0xae0d687b28047)) (q (w 0x1ac2020c74d10a9 0x13bc138400d801a 0x1c0c2bb40ab89c6 0x47c0a340af8e62) (w 0x2a07dc06107ca 0xae431f412581b6 0x238c259417f8496 0xc6e170853d09ba))) (q (q (w 0x24943c780190125 0x96409940938496 0xb1420f85688267 0xa062068280869f) (w 0x1221bcc5f10d29 0x8ec1814047808e 0x1ce405a80708093 0x81c24f43a78b36)) (q (w 0x241c133407180e2 0xe0c36941e383c6 0x154c4614267835a 0x1eac03988ae8767) (w 0x155423786ee8773 0x1cc079817c87b7 0x2fe06580be80e7 0x16aa079c2b90ef1)))) (q (q (q (w 0xbd4006417d8522 0xd5415d833a85eb 0x1f0c251864a8677 0x1b0420b82bb11de) (w 0x1ccc11382cc880b 0xf6a113c37b097e 0x132c35d437b8886 0x24418143db8c5e)) (q (w 0x3142d1408f811e 0x2460068425071a 0x1cb214dc29b0e59 0x1cf4388429f853e) (w 0x8ca08fc11f0786 0xa3a119c4570ac6 0x764119442d8246 0x10be2f885a10b6e))) (q (q (w 0x79420a88230965 0x211405382dd047a 0x14411982ff0606 0x1d142e3874d06b6) (w 0x4e439885e90c7a 0x69413485cf0b3e 0x7961f68750814f 0x201a1adc1210451)) (q (w 0x1e1c0064439839e 0x1eac41886c6887f 0x107c29544439022 0x14543174465858a) (w 0xc7e18f839911ca 0xc0c16e823d0b85 0x11ae1f8893105fe 0x6540c880831339))))) (q (q (q (w 0x5e00b80a28947 0x18d2051c54b0d25 0x21433344b387ce 0x151c19944db832a) (w 0x154c277c3b30056 0x145628082f108ea 0x1a6c05181a50d5a 0x1eea051c0a30332)) (q (w 0x65c1a94537871a 0x37400543538522 0xa441a983cb01da 0xa2c271820c86a7) (w 0x95401e803f068e 0x1a3c0ce86988517 0x2ac11487b70a2e 0x3b40a280630042))) (q (q (w 0x4641a98291032e 0xa2c2ca800a8043 0x3a40a2849b0157 0xa443cd42298522) (w 0x8a434c819d0d1e 0xd4c0cb81190042 0x1aa429b86b08517 0x1bea13ec6a304fa)) (q (w 0x2c3f1827d0786 0xa2c05980f101ba 0x8a434c819d0d1e 0xa4405181970d5e) (w 0x28e010811906a6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,53332085735449),(2,6287759921559154487898967522721796),(6,8322211925),(8,1261025489527685125),(11,25388807397082652425232390),(13,972895730703843460),(14,7674683292164526555269),(15,15101255893),(16,824242853374230561),(17,1139534415615680711),(18,9445746396615688159389),(19,116561924366477),(20,9002857885867223064628),(21,1153045214564819101),(23,9798975495),(24,7140250064340488503568602849550356),(25,238047824592916),(26,197365558722568),(28,9408825870374407446678),(29,1153061707440685213),(30,855785096552194183),(32,27716534327),(34,8191318252310351839386),(35,9076694405056833142919),(36,792308828962308567589221515296),(42,37387086471173),(45,8191178622027588354190),(51,1013427577661104261),(53,140204712583220),(54,38386863039906499495460884),(56,15090697708022389800985),(57,66497856775238581174181940),(60,8707854109071897763973),(62,34086538362897),(64,29319919527919614859411478),(69,4989982851225372839189438702731408),(71,1441196415006154761),(72,391859900516638745),(73,13209472207588038205493),(75,8191178622027387027601),(76,7674566190327542120583),(77,1441220603255398417),(81,824242850891202593),(83,314466089565828982229604442132),(84,68627115144758503900436649918075142163),(85,4259761634015457009599832350818356),(86,572010484828921881),(87,15384998935372755279892),(88,968374535534575763),(94,7969682573058819367045),(95,93694924242954495960981525),(96,38386973859997374077968409),(99,34088551882777),(103,3468379716618840866835),(105,64986478139789211503591477),(106,15717068780756244143063044),(107,4686035974915774218269),(108,25389360799404313821626372),(110,84122639949876),(112,86321663205428),(113,8117540287060240408710),(114,117107988783156),(116,86321931657268),(118,84122639835188),(120,117108257234996),(121,4685720721840937345044),(122,66498779238544706290983045),(123,117108525670452),(124,117107988668468),(125,968361891083747463),(127,10330613560679451492371),(129,1787959290313760772),(132,1787976884513071108),(134,12986944728737727643665),(135,240187571441019947888413081617),(136,1786065),(137,10268893316),(142,123707340300340),(143,122060220342407),(146,707149264137011332),(147,999917878962077875),(149,14429642884),(151,999917878961954951),(153,7859020123015071555636),(154,11363464594522871332870),(155,10330320810210796666897),(169,140204712845519),(173,1126023616599310493),(174,77077138554231571340304516),(175,9039904516195933970589),(176,549711270762787296477539614862),(178,14906410433261091520544),(179,9408771827179080302737),(181,4686035995257343541280),(185,19792887185425),(186,631416521322197805518631870516),(190,74357940741650519021486132),(191,2287643992258695634966),(197,972895731106373767),(201,140202162692303),(209,1261061223655571473),(223,1013423728363749521),(232,140202162692231),(233,25691813687303246029430788),(234,38388006850642805208309785),(236,162730137034759),(237,139103053717710),(240,1950092727538868277),(241,93089243663378085088141316),(242,17114603673),(245,139103321694361),(247,139103322153165),(248,4648863265240792809516),(252,11806353090425982754833),(253,11807303344999421419545),(254,1387141674538803220),(256,14020966716627682312237),(258,38388006895683750760792096),(259,1261055726567235591),(261,9445881507353757933740),(262,9002839868169843277876),(263,123709488226454),(264,4685909891718528278550),(265,999920074092650643),(266,9408979023552426246357),(268,6491133671436443305623673979011092),(269,4612122919274396745760),(270,25692699239116721896062996),(272,1819515276245696551),(273,196834056593440),(274,124825649438156246720233486),(275,77380661434362020241186973),(277,175928370495505),(279,7969952820925654245509),(280,1441221706256932881),(281,792366254635728103074009595910),(284,1387177408666705956),(285,3320778767723590533169),(287,1860056471401119795),(294,69822948220976),(296,562982392705581078),(297,11437260579116341706756),(298,12282388532),(299,12550823988),(300,12013690932),(303,1144019320726470803),(304,1135023664799326258),(307,123709958037661),(309,75566055071188231870718099),(310,9002857885867223318580),(311,604170356326697856801511546932),(312,9002839868169239298100),(313,9002857882567748780084),(314,9076653868809882615860),(316,8301823051074750234764),(317,2988723844902211919876),(319,118761685901465),(320,29319882571365127322697757),(323,855785096552431766),(326,29319919473846178935898120),(328,101717107744820),(329,12416630837),(331,12416385077),(333,1139534415145468057),(335,139103322161305),(336,140204712845364),(337,38386900045993434027507756),(338,623988277066311086771828523061),(339,8301967162414870962312),(340,34086538346513),(346,1711436584052023325),(351,224858516987950),(355,15385575468153338036277),(356,103916399468596),(357,3136216737647740264465),(358,139100905914525),(359,103915459944500),(360,38388006895682650913603616),(361,139100905775156),(363,1135011022429847605),(370,26296350433634148407255060),(372,8781663607213365256334),(373,38386863039906499495591956),(375,4685968442362444513312),(377,77077212075463598836686900),(378,4685909891720541560860),(379,563017030140674077),(380,4686035998007800537158),(381,3578916077418162888726),(389,29319661129369800717606937),(391,936832844864520327),(393,232759023736076107084845989908),(396,391858251249270791),(397,69826370789414),(399,9335052419175995318471),(402,10330613578273650843665),(405,4686022485557973057568),(406,224306412503116),(407,123709353992340),(408,1135030266232430748),(412,1585320401457225760),(413,940931148534572090232270135328),(416,1148557009711014095),(417,1837528577726980174),(418,1207024624592855044),(419,12819292332),(420,5111771402567281864138860839272596),(421,232759023736076107085114449942),(423,15385147560757058314260),(428,1612482187155333152),(429,9076766458802043297844),(430,169334790332445),(432,29139004497928),(433,11363685274753373151252),(436,37782510945680962305130513),(437,1607818055877165076),(438,1148541614467260561),(440,4612235516959716245536),(441,932341890627543176),(442,8781663611061588770958),(444,238052656259089),(445,139103322169501),(446,112710479126663),(447,1139534415682797773),(455,140754602811564),(456,37387086766100),(458,1540282755445891091),(459,1153061709319749815),(461,9002997515050206601364),(462,990910679572701236),(465,9076897084084910964883),(467,127254533739068898020663321),(470,123709890928846),(471,13171389646529085603860),(472,13023815693936053395461),(473,140202833731774),(476,77076658673141387415822388),(479,7859258839083149664308),(480,9261364524272049627284),(483,38388006958735794878496812),(484,405366852517576753),(486,1540282755445891079),(487,175925887180817),(488,999917878962077846),(490,9076770979996407218326),(491,140202229817479),(493,77380661276717339505189068),(495,119311306506264),(500,1013430326977044532),(504,175930383654944),(505,563000536660877332),(506,119989466688488441118957593),(507,1824027674583752780),(508,1013431976714248337),(509,175925551816736),(510,4648863265240792834092),(514,1878069770600489013),(517,37782068079683264107937804),(520,9003002016997009727636),(529,139102516387993),(532,12483698833),(533,4685896367176019271718),(534,9076653868811560468627),(535,130870905684988903995678738),(539,4575283464424686755886),(540,2287643989510923223062),(543,1531277205459083332),(545,77076695566629534834950196),(546,1108002618603675700),(547,995415378712182941),(550,563003286044172317),(551,7969714102104837243013),(555,1261037034869563397),(561,67103057658391635908771985),(562,14020088505352818434077),(563,140202833862860),(564,1387155418434150425),(565,1842148177978236960),(568,17114587340),(571,1013427027905290292),(572,14967038156),(574,140202699579596),(577,1130524467044843668),(579,1265563178176782358),(581,67103352950426848959185046),(586,124834577955048838641868832),(587,15385147566804842225684),(589,7785350241959946649652),(591,1842001386330562566),(593,67102393472022190935384196),(594,25569361988),(596,23891451909),(598,19931889700),(600,108206830817327539433947246),(601,123709353599109),(602,108202181661297530428866564),(603,9408979022452914618525),(614,16443416628),(618,140202431127709),(620,3578947602616963858461),(621,8191210144476200878225),(623,1589824000480419869),(624,28412966877236173258014740),(627,959367336950964276),(628,1720444885033271358),(631,77380661402823077343510685),(637,1153061709319676087),(638,16442687540),(646,1148557005885464733),(648,68725181423645),(650,140202833535133),(651,85771571437601),(652,309514329740872973494287368224),(653,140204578291884),(657,14020088513050138288205),(658,4686035995256873680925),(660,139103053660317),(662,1148538315999994054),(663,436878304268910621),(665,959367885968556165),(673,38388006895683748143300637),(677,140200014716980),(680,115461676867485035196833886),(683,213856219611140),(684,8191210140627708854419),(685,1783478785128718412),(686,38387453493361539474243616),(687,9076766462650938220722),(688,1153045214564942037),(689,222652312633348),(690,224851335888900),(691,959351393092788276),(692,15385147558008749203476),(693,9002857885867558862900),(694,216057927548972),(695,7932928714642998607924),(696,3547445),(697,9076766459352336187455),(698,1878069769794920477),(700,2287666498711490560008),(701,3318029),(702,3350797),(703,844312890225880709680372883476),(704,3350799),(705,3579091739246187642912),(706,3481873),(707,38486598352904),(708,12987070831177568526368),(709,3320792278522472734724),(710,10330559516384881221654),(711,73752592523266991143436312),(712,2629943),(713,7932955736241568268441),(714,7748456756011550802067),(717,3449113),(719,3514649),(720,3547417),(723,3318043),(724,3514653),(725,74357940746170611323273268),(727,38388006895679902000087060),(728,3449129),(729,3481897),(730,1112493574183149725),(732,9445872500154973249752),(733,220458121805900),(734,217707194990636),(735,222657145061452),(736,122113314134165774141849625),(737,224854020571180),(738,124826092304153396034289690),(740,13023964316573926596628),(741,218254266122244),(744,46732935602196),(745,1860020734655873062),(747,6715186846715754029078),(749,824245053606207629),(750,3547447),(751,693271812246240726328182636550),(752,12987070831176427241489),(753,1585335794821480477),(754,15101321420),(760,3547457),(762,14942254559603240132629),(763,1130504672546816052),(765,3099395315889445421062),(766,93089501958331363569598470),(767,9445746396616225120463),(768,217709342736460),(769,38388006882169101574660118),(770,9445872500154771898583),(771,15053106167432971141196),(772,405368501919383568),(773,69823015346229),(775,8302034751047588905117),(776,9445746394417000456352),(777,1148536114761842854),(778,153933305774097),(779,572003885611655197),(780,8191322743263783526545),(782,123709488152729),(783,1072093856163118581907668074521),(784,37782916796576829731733536),(785,4611965271844411670550),(786,1824004580007124998),(789,2213848007116409045024),(790,208915598884909),(791,119861197504711),(792,767607452300534540426729955350),(793,67103057689934427164221585),(797,1540282755446382614),(798,3514721),(801,563017030140936221),(802,118211795263540),(803,68725651120160),(804,3481957),(805,15385147558008749203492),(807,60476696690726),(809,3449191),(810,3481959),(815,1396163716931960851),(816,68727664386080),(818,1108004270019068111),(820,1261061223655587857),(821,15101255815),(822,572025878662856733),(823,1878069770264739893),(824,309513120667416354780671737885),(826,170427993726998),(827,24025874487),(829,215419702752330945951726510088),(830,972894630654926900),(832,38388006895683748747452441),(833,871612556682188534181227864084),(838,11363757328497979400217),(842,175930249289745),(846,9335025395928627650708),(847,73752592536779443454320692),(851,134698496589876),(858,9076811514592278274198),(859,314466089898014508338383159316),(860,3416421),(862,3383639),(863,3383607),(864,3416445),(865,3579091739246321958944),(866,4612235510914549915680),(868,4686036004052832485408),(869,1153061708313116883),(870,15385147574503235821645),(871,1108007568621101203),(872,4686035996358532849689),(873,8302034749398522790045),(874,140204712829133),(875,9408852906269715611798),(876,1148536666665402521),(877,3383679),(878,38388006895682650913603639),(879,139102919516317),(881,972894631594336308),(882,37783433251346255580471321),(883,103915527053364),(884,14563876948),(885,14563311640),(886,14563409944),(887,1153045214564942039),(888,1720444885033402430),(889,8191210155471317213326),(890,4612172457767900258321),(892,1391681012522254396),(894,923334141616988300),(895,999917328870596761),(896,1148519072331612310),(897,3416405),(898,1720444885033402462),(899,29319919527919614859722784),(900,66498484090639526938181777),(901,2629941),(902,3449173),(903,1099002018432434381),(905,4686035991408583024688),(906,118208037281844),(907,12544348973407935283220),(908,1387177408398270484),(909,18740564052032768300023828),(910,118207768854673),(911,1153061707440652433),(913,84122639433780),(914,16980549716),(915,3320765255823988736044),(916,16980549684),(917,118210855846020),(918,16980295892),(919,936844940499099788),(920,3416373),(922,29319919505397768230535190),(923,2793781),(924,119996218165263984652132370),(925,123709488275639),(926,14563876950),(927,968378385771675814),(928,382851052866928660),(929,8302034753246813429788),(930,3514709),(931,29319919527919614859599897),(933,74356280539203977664962612),(934,3383655),(935,1153061707440644256),(937,139100905914420),(938,1148541614937571541),(939,4686035998007800291353),(940,703187724824897537175839735820),(941,15237402456538739040278),(942,4685743240939793858592),(943,4686035991408582983709),(944,37783433282875301464145940),(945,972894631258988692),(946,972861642219094161),(947,1396185707164614694),(948,65894131933363044940390536),(949,1531274456545517588),(950,38388006841621861051400221),(951,7969822190145430036613),(952,176474837794824),(953,4686035998007800291345),(954,3449175),(955,995364242830303257),(956,4685743240939995136020),(957,210564999929888),(958,9335025395928627650612),(959,38388006895683748747452445),(960,140204712501300),(961,1531277205459083284),(964,1589804757013643302),(965,1441221703438303264),(966,11806488217657130016797),(967,23891312693),(968,38387896215219308503482400),(969,959382179619577908),(970,314474552489432276285918773270),(971,7674624745370176069774),(972,1139529467276009605),(973,6789122479188201341073),(974,12987070831176628543513),(975,972891877848703045),(976,1148541614333493405),(977,1531274456545304581),(978,972894631258988697),(979,1108005919353659542),(980,26296165952668867930267652),(981,1148515222295814196),(982,563000536660877337),(983,9408839379524223475862),(984,6490886104587260233808294204121113),(986,1153060607123234868),(988,563003285439946777),(989,4686035991410394767380),(990,1148557008100360244),(991,999917878962077843),(992,1711436584052219964),(994,1148536666665304217),(1001,1265558230038773780),(1003,65289927187904617560219783),(1004,1148555359906676919),(1005,27808430166941764950343700),(1006,1261038134381191175),(1007,2629913),(1009,972878684850626695),(1012,2213825479221123923976),(1013,4686035995257209282592),(1019,7748434238013413949587),(1020,117110270566547),(1021,15790975927630359339028),(1023,1139528917520195737),(1026,14093884498192760496183),(1027,2287643989510319243286),(1030,1441220603456757785),(1031,12544348967910376710169),(1032,936844940499099784),(1033,9445881507354093674656),(1034,66796730625444760787353622),(1035,118209782145156),(1036,1153061709118447799),(1038,309514329740872988338164072470),(1039,9445746394417134698656),(1041,4685972943763988234284),(1046,9408852906269715513494),(1049,1711437685778513980),(1050,1071978770998018193),(1055,15053115173532311601228),(1056,12987079838376621506589),(1059,4612122917624860639254),(1062,14020966716625668907040),(1063,1139531666433941652),(1064,1153045214564909216),(1065,1153045214564901024),(1067,12617964804669589348377),(1070,1148536666665402575),(1072,139102651064503),(1074,7674638256169058181253),(1075,999917878961651844),(1076,1387141674270367764),(1077,12987070831176964505632),(1078,9003002018649834406021),(1080,208915598639163),(1081,121510330744989),(1083,14094753694022032130095),(1088,1108007568553975958),(1090,86321931657350),(1092,229256563695693),(1094,1261054627055607813),(1100,1720444885033271343),(1102,990910679572783237),(1104,1148557009576755388),(1110,8302034753247350751377),(1111,932341890627543180),(1113,27112456241),(1118,936845490053595281),(1119,4686035991409052614685),(1120,140202162692249),(1124,9335178530960543547549),(1126,1013430876934693021),(1129,4501374882143480987668),(1131,175928370511889),(1132,1720444884832075831),(1138,139102651064525),(1139,118761685901447),(1142,8302034751047790600349),(1144,7563957791726800871560),(1145,1441205211233746973),(1147,68010047175511386971357332),(1148,1148518522240155798),(1151,1441220604396478496),(1154,8301958157414907936913),(1155,238718820750254084),(1160,14093884498193632993367),(1163,9224227824150620070045),(1164,1945624866401779772),(1166,1013406683718885509),(1167,1837521980522930254),(1169,27716861990),(1170,169328347856916),(1171,120960574496901),(1174,309514329408786528776199782420),(1178,1783495278876639276),(1182,3136266277794537988117),(1184,175934544527408),(1188,1842020078028251140),(1190,28413151353713248679698452),(1193,222109872152620),(1195,7969700589106730508421),(1196,1261055726097432583),(1198,115465033918169381509677135),(1200,217707195015214),(1201,169328347684884),(1202,1387141674136084500),(1203,169328347815956),(1206,10268852361),(1207,222105577119788),(1208,9408695262138332397718),(1210,1783494178157273166),(1216,1148519063673528343),(1219,12282159236),(1223,85772108210197),(1224,123709890871453),(1228,314474552932167644853226127406),(1230,86322065752196),(1231,4685909891720541544477),(1232,37782363340203724858834988),(1236,139103322218702),(1237,1391626030229389320),(1249,4685896366076239069216)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2746917,get4 s2746917 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2746917 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8a60cf80e90d35 0x65c0a280690a2d 0xa4408c80a30452 0x8a40a2849b0156) (w 0x46414881970146 0xfc04c40218042 0x28e0108692807f 0xf42f280770131)) (q (w 0x20c3cb8347012e 0x1dc199403d8712 0x1a6c0cc86928133 0x6661ca85ca8157) (w 0x1ca010c0210155 0x8a62518097059e 0x1b9c039803f0015 0x8a42f280770e5e))) (q (q (w 0x95414781bf1322 0x26440bd403f8712 0x91c3cb88af0312 0xbb41a386e700ea) (w 0x1cbc0fb40758712 0x17943cb85b500ee 0x261c2518083007e 0x1d41c480730016)) (q (w 0x9e403b85e4807f 0xe243738633010a 0x261c379801c8313 0x17940df8087003b) (w 0x8a61c484411322 0x9e60ab80e102f1 0x1d40c48229007e 0x8405181a10d22)))) (q (q (q (w 0x28c0d286ad032e 0xfe1f2827e8043 0x3203ac80f0019 0x154c40940a385f2) (w 0x8a609185948313 0xba213ec5af0019 0xf9c308427f86de 0xa3e266869e8517)) (q (w 0x32174c5890019 0xa443a542f98d9a 0x82e2a9820a86a7 0xc62137c2bb04dd) (w 0xaec24b431983ba 0x22e173808a86df 0x1fda1e5c50710ed 0x6ac0ba425f84be))) (q (q (w 0xfd60d283f482eb 0x1b72062c0c50d05 0x1faa24bc2f50582 0x26c0b244a38576) (w 0x133413941658342 0xf6419183d289c7 0x46c39e83d08647 0x145e149814887a7)) (q (w 0xf7434e818b01c5 0x49229bc3990892 0x4840a681490fae 0x31e17080c6824b) (w 0x526322867d0015 0x100c27b83b50161 0xf5412e862f0802 0xc3440b83230016))))) (q (q (q (q (w 0xe640c585030622 0xc8e439889c8163 0xc8c296843502b9 0xe84114415d8326) (w 0xed639583d48743 0x3b2058c0b10291 0x5260a3814d0526 0x2c20a6c2c10ed9)) (q (w 0x5f2058c3990316 0xacc0fe417d899a 0x134426b854483fb 0xf564d582688567) (w 0x234c12789070969 0xeac25d840f0a3e 0x1d343248745094e 0xc242e385cd0b9e))) (q (q (w 0x70c3a08269060e 0x2a200c00d071a 0x116c1e643238646 0x119c1f38850879b) (w 0x3742d5428b8516 0x23c41994115822a 0x103e1bf83328807 0x54c36f82270665)) (q (w 0x89e27f85130a9e 0x6bc01c81670665 0x10c41ed833282cf 0x154c37783e10882) (w 0x1f0438b43db88da 0x10c620b87030d82 0x77a136c25704d9 0xc540204435810a)))) (q (q (q (w 0x8b40ef44b587a2 0x8b6023854d12e2 0x6d438444d189ea 0x20b4278822c89ef) (w 0x8b623684ff0dae 0xf4205ec11b0179 0x48427f86ff09a2 0x10d621a818c89a3)) (q (w 0x103a13ac12104e9 0x13fc2a983410b72 0x189407f434188da 0x18c00540ff8ac6) (w 0x10a40418157013e 0x25c0c8807b0702 0x4640b387af032a 0x18c20141678356))) (q (q (w 0x116408640638772 0x64615d81e0821b 0x23c20cac0ef0015 0x23c43b441e1836a) (w 0xddc19943b98356 0x5c437e83328807 0x21430c818d08fe 0x4b416682d505da)) (q (w 0x16a042c6df0356 0xddc043879708fe 0x247a02dc1ab025a 0x5c622e848908d6) (w 0xe0427b830f1109 0x16c042833300ee 0x112c199418d8dbe 0x63636f805b031a)))))) (q (q (q (q (q (w 0x167c39885ef0431 0x164405f42198b32 0x259a05fc2e105fe 0x2fc3bc42cd8e62) (w 0x85436a847c817f 0xc7c00d421589fe 0xf74472886d08f2 0x1d8c19942d58732)) (q (w 0x74442e815d01c6 0x2a071c39907ba 0x96c144430f8ff2 0xed20fbc34703ee) (w 0x182c35085030ff2 0x227409580e30d66 0xaec352869b07ba 0x70c1b5878e8257))) (q (q (w 0x105c20f812a8513 0xc141c8412b880e 0xf7405986a1076e 0x101c34d884f0a6e) (w 0x4ac35884f90732 0xdae1828288863f 0xae406183dd076e 0x101c1cc84f9063e)) (q (w 0x5ea18fc12b0d62 0x1dc1be8079133a 0x1b7c0d58333097e 0xb8c0874077870e) (w 0xaa412682b7051a 0x69412182cb00b2 0x1da03cc1c30196 0x1a8434882ab00b6)))) (q (q (q (w 0x70c0638079014e 0x101c11386b30196 0x106434d8409082a 0x4ac358831f0d4a) (w 0x78c03f822480f3 0x22cc393895300a2 0x115c09f86151046 0x166c2c0846912ce)) (q (w 0x17a42f5891f0e62 0x5c422e83f70bce 0x1ac411386b300f2 0x105420481a50256) (w 0x1a9420c869b0196 0xae41b54079863e 0x2cc35887ff0d36 0xe641ef858f076e))) (q (q (w 0x101c1e187250d4a 0x1e4349812b0d62 0x3ec227800a80ff 0x31e1d0800a814f) (w 0x46c07d844f0a2e 0xf0c059873d0352 0x106434d80790d26 0x92401940fb80fe)) (q (w 0x73425885930cae 0xce177864f05b2 0x247c4b3870b08d5 0x105420484c51046) (w 0x84c08f800a821f 0x934087803308a6 0x63434881a70486 0x46c22785d10d42))))) (q (q (q (q (w 0x1cf411386b30352 0x1ac420383c301f6 0x1a6c03c86930256 0xf3a019c07f0832) (w 0x1a9203cc6150fbe 0x2334356407f803e 0x1ab41f084070066 0xac19940fb8066)) (q (w 0xae0d681890aa6 0xe7c35a84eb02b5 0xcc1f086ac821f 0x18142ff8332823f) (w 0x1fa095c55506fe 0x47c09586b1084a 0x1ab407d846f0d36 0x175a019c4070066))) (q (q (w 0x4aa07dc0fd0242 0x259208fc3e308de 0x13e416a412b8586 0x5c637c886882b7) (w 0x38c0c9815d088d 0x76c10a40e387ba 0xcec249415382a6 0x1b042f78641091a)) (q (w 0x5762cc859f0b42 0x220435884530a85 0x626281812d10c2 0x1cc4381876b1249) (w 0x1de443086a0831b 0x66c0a986b30572 0x1a6c34980c30d5a 0x78e1b3848e8327)))) (q (q (q (w 0x169c1a2800302a9 0x1a5440688b30af6 0xad423285270a12 0x16a433f816902da) (w 0x1a343fd85e90ae2 0x64c35882c5069e 0x1a6c0cd80c30386 0xe35686930066)) (q (w 0x1fe40c586650645 0x5561ee83990a06 0x128c358844902b5 0x1acc01981550d42) (w 0x1ab434981a501c6 0x1cdc4b140038006 0x137c05785990062 0x1ab4019819b0572))) (q (q (w 0x1a4c00186a50196 0x1de29480768063 0x1a84348808500b6 0x89c359877900f2) (w 0x1dc02d86a0810b 0x68c2de86910206 0x16641f8888d0b1a 0xaac11386b30bd2)) (q (w 0x1ac404282ad056e 0x63406581a50f72 0xc434d80330196 0x1ab434980030d4a) (w 0x83c08783328007 0x1ad4199403187c2 0x1ba02dc3e1041e 0x155c2be80a5026e))))))) (q (q (q (q (q (q (w 0x82425e86590cb6 0x76425383070612 0x5b40e180cb0f1e 0x19242cf85a902d2) (w 0x258c2e685cf0b66 0x1a9406580330a3a 0x2ac3498003003e 0x157a037c69b0572)) (q (w 0x1a8416c82490a06 0x141c06b816b0dca 0x7c35286930066 0xae405582970006) (w 0x1be03786b10d36 0x7cc0ef812d0915 0x1744350820b025e 0xf8403786b308da))) (q (q (w 0xc00f86a50196 0xdec037c2970d26 0x4b401840778006 0x5c4350846f11da) (w 0x1dc35882bb0a0e 0x1bc1c183db0d66 0x7c1f086a50196 0xe01986930006)) (q (w 0x1be1e1845307a5 0x134203bc8c10d65 0x120417886d909e2 0x67c079408587ca) (w 0x2ec0668004814b 0x77435f80a50496 0xb843c6875d0bce 0x4c41e181530d66)))) (q (q (q (w 0x67c12582b90006 0x35c03b40058d36 0x1ac203bc19f0006 0x1634d8077000a) (w 0x47a03bc24b04c1 0x2fc35240a59352 0x67c15c83c3000a 0x622057c6b30d36)) (q (w 0x10da05fc69b033e 0x23cc181829d1066 0x19fc11184a702d2 0x1d3432485a90bd2) (w 0x17342e787310ae2 0x3440e189630b8e 0xccc19a80bf0d4a 0x2bc35085030f4e))) (q (q (w 0xcc359811b007e 0x67c15c800307ca 0x3442e8403f8d36 0x1634d80050d4a) (w 0xfc00280850d41 0x292002c6ad0006 0x1a6c00180fb041e 0xfe002801f0d4a)) (q (w 0x20cc33f857112c5 0x1acc15c803f0d62 0x1a9434d80d10066 0x8b201fc005003e) (w 0x48437f82d909ea 0x17440e186a10e36 0x1a4415d81970486 0x11b41b686b10e9e))))) (q (q (q (q (w 0xf9401f83410aa6 0x7c35280d10006 0x31a002c69b000a 0x24a01fc0610286) (w 0x1cc435c85b30caa 0x75c3b385d50bb2 0xebc3c740618496 0x62c194838b060a)) (q (w 0x2cc06d88850e56 0x444092803f028e 0x5543d3844f0d4a 0xf9400280330352) (w 0x1a8428180030242 0x34a019c6b300c2 0x46c1eb8085110a 0xc1f280050352))) (q (q (w 0x239c00540038066 0xce0ae813e800b 0xb8415d81911231 0x18615c878c807f) (w 0x1ab2042c28509b5 0x24e229845b04ce 0xdf4052c5e51159 0x2fe27283c0815f)) (q (w 0x31e0d282b90695 0x1acc066c54f09f5 0x34e173891681a3 0x35e36a8471096d) (w 0x4f42df841b02b9 0x1a84083862312de 0x1a4c0d280030d56 0x30c20f803281b7)))) (q (q (q (w 0x8f43f44033834a 0x69435080db020e 0x116422a82bb0d26 0x19c206dc0030d56) (w 0x118441983cb03f6 0x1b6c36082bb08be 0x7f42cf85ef0b2e 0x3ee2cc87310186)) (q (w 0xae21e84d50055 0x154c28082f109dd 0x80c1e585c28207 0x1b6c2f781fd0686) (w 0x167c398856906de 0x4ec1ea85990b2e 0x1cc409a410f8576 0x47e15d813f0b32))) (q (q (w 0x166439881c304d1 0x15542b041258576 0x162a09bc72d0876 0xa243b0833f084a) (w 0x3ec09f80570386 0x1ab409b86b10a0e 0x1aac22d845f08c2 0xae405584530006)) (q (w 0x3ee349869b0186 0xe5c350810705f5 0x1aac09b854f0d5a 0x1a6c22986930006) (w 0x182209dc0fb0d66 0x1d643ce808f067a 0x15a42d4863d0bd2 0x116420f80330ff6)))))) (q (q (q (q (q (w 0xce06182b908aa 0x1c7a047c3610d25 0x1a4420086a507ce 0xc355808f00b2) (w 0x154c34980c30572 0x1ac401986ad011f 0x2ac07d86b30276 0x1a4c00186ab0d36)) (q (w 0x24c25b86b28067 0x3439687250892 0x24e22986ab0d62 0x15e42cc82cd12a5) (w 0x86207dc0cb027e 0x5410e413b8576 0x4ec09c89490026 0xe3406582bb01f6))) (q (q (w 0x1eb4210832d0b7e 0x704184821c8027 0xe3406582bb1292 0x1a943d68421065a) (w 0xe0c22981ad0da6 0x117c230845b0d5a 0xc35580330126 0xa6405440158d26)) (q (w 0x22f413284290b8e 0x15c2e580a1049e 0x1a4400a810f00a2 0x16ec2d280130342) (w 0xe343d6842112ea 0x6b436986a50196 0x117c23086ad0706 0x114c34986ab08b6)))) (q (q (q (w 0xcc04982bb02c6 0x106c09d40138006 0x17242f0401582ba 0x14c2e5855b0836) (w 0x22f43d784288143 0x40405086910356 0x4fc09c80fd020a 0xb9435087f9002a)) (q (w 0x11540d282bb08a6 0x1a9426a811108b2 0x1acc34980930f72 0xc35580330026) (w 0xcb420d8368802b 0x8e41e483028143 0x57439885ef0836 0x2a615d85990b3e))) (q (q (w 0x13cc19984cb0fb1 0x3f41968701066a 0x36c054813d00e2 0x69422982970386) (w 0x1acc26a845908aa 0x1ee435286ab0026 0x1a4c00180330126 0x13424f80a080e3)) (q (w 0x17a420d864a809b 0x8d424f8303065a 0x1a441dc80510386 0x54038804b009a) (w 0x1ee435284d50222 0x1aac0d2845508b2 0xcc04982bb0d26 0x5600986b30006))))) (q (q (q (q (w 0x1aac17281030d41 0x24c15d84530d26 0x4c35980030066 0x1a4c06580150d5a) (w 0x54356802b0d4a 0x114c01980130d66 0x65c3bb849c809b 0x154c1c180030126)) (q (w 0x54356802b0d4a 0x114c01980130d66 0x122009c04d0d26 0x124419c84951082) (w 0x173c398863d0bd2 0xb8c16e81350b8e 0x34400ac2b900da 0x41406180ab0e5a))) (q (q (w 0x31c15c830b0d42 0xc355869b0026 0x17242f140338d26 0x4c01986b1083e) (w 0x1a4c34d80c30572 0x4dc0f785e48067 0x8ca026c72d0093 0x173c398859f0bd2)) (q (w 0x1b4038c2e3026a 0xc4c08081050d66 0xae400980ab0186 0x1a4c00186ab0d36) (w 0xcc356869b011e 0x1b408280708067 0x1a4c0d280cf0626 0x1c600980030d56)))) (q (q (q (w 0x261c214855101a5 0xe1c0d580f5117a 0x5cc21786910d16 0xaac3fc82970386) (w 0x112405686a100e2 0x694067872d0066 0xc35586b10d26 0x41c35040718026)) (q (w 0x2284155850d0626 0x1a4c0d280710d66 0x1aac00687250026 0xc358872d0892) (w 0x7bc01240718066 0x1c435683830aaa 0xc358872d0892 0x18b441140258066))) (q (q (w 0x15c436d867f0e0a 0xb7436281350b8e 0x1acc340850705c6 0x69418981050436) (w 0xc35582bb0026 0x22f2038c693004a 0x1c04348825b0852 0x1354088829700f2)) (q (w 0x1a8407e87f900e2 0x1ee417283130d4a 0x1a4c00186ab034a 0x9415d80330026) (w 0x1b24398836280e3 0x16f40b282410bd2 0xaec02985cb0ac6 0xa1c01e81de80a7)))))))) (q (q (q (q (q (q (q (w 0x14c3488811052e 0x3f4082811f0096 0x1aac1c18313019e 0x1ab401981ad0006) (w 0xb643bc86a100e2 0x1a4c03682dd05c6 0x1acc00980250576 0x1b6259830e80a7)) (q (w 0xf403684010d49 0xa5c34881ad0576 0x1aac35986d10d42 0x1a4c02981a10006) (w 0x1c435680250026 0x4ac2fe403d8066 0x18ec17186270ae2 0x1b411a86a505d6))) (q (q (w 0x3f40918129117a 0x1a840928959007a 0xe0c15d80330da2 0xc35580710d5a) (w 0x1a4401286b30026 0x9634980530342 0x127435084071299 0x1e8423a86a50206)) (q (w 0x154c1c186ab035a 0xcc00986930006 0x9601280710d5a 0xf3419c85fb0f1d) (w 0x10bc31386410c9a 0x69405b80cb0386 0x1aac35980250026 0x1b4a01ec6930006)))) (q (q (q (w 0xe0c19781ad0bca 0xcc01e86ad00a7 0x9406586a50166 0x112406b403d8d26) (w 0x32c35280330e4a 0x1b601e8693004a 0x1c61e787df0cd1 0x18ac02582350771)) (q (w 0xa9203cc24b0cf6 0x91412381f70bb6 0x1a8428087f9117a 0x44405981ab00f2) (w 0xa5c01e803309aa 0x1a940e18519080e 0x1aac00980250196 0x1b435882bb0006))) (q (q (w 0x2602009c693034a 0x164038862b0cf6 0x70c00986910486 0x1aac15d803d052e) (w 0x1ac434981a50006 0x119c015401380da 0xf400986ad065e 0x9405980cb0d4a)) (q (w 0x1aca009c6930066 0x1502012c4170f2a 0x143c36d85630442 0x7240e380bb006e) (w 0x270c0bf832b0bce 0xae403084d901e6 0xae170824b033e 0x1cb401584230d35))))) (q (q (q (q (w 0x1acc22d80130d62 0x5a015c0030d56 0x84438c82630216 0x1dfc34582f50ae2) (w 0xb8401582bb100a 0x116c00981310496 0x5e00186ab0d66 0x20c015c0df0329)) (q (w 0x17a420382c68067 0x116c121822b0b06 0x5201bc2b9033e 0x2cc06f80ef005e) (w 0x1ba401b86910eca 0x116c0cf899f0d4a 0x46400186ab0d66 0x5600b86a10026))) (q (q (w 0x3ac017c96d028d 0x46435286e90ff2 0x24f41f940378352 0x28c15d8417004a) (w 0x5434d8037001a 0x1acc00980030d56 0x1c1a00ac0170d42 0x5e0cf841f089a)) (q (w 0xaec20b81c30a31 0x142c17b4025801a 0xf62df872712de 0x6bc3f1802b029d) (w 0x14bc121869100d2 0x1a84125869b0526 0x1dba030c01307d6 0x6a428b81130526)))) (q (q (q (w 0x4c1f5806101d6 0xcdc386843e80c3 0xb6c19d823b0cf2 0x18e447f83030926) (w 0x3415d84170bd2 0x18e4174845908aa 0x1a9400686a1080a 0x1b600186ab00c2)) (q (w 0xa4c3cd80fd0ce9 0x105c0d483f30166 0x1a44009872d00ee 0x10142ea806d034e) (w 0x1a8403086a5001a 0x272030c0030d56 0x4640d781470066 0x8bc19883208067))) (q (q (w 0x1b61c383eb124e 0x8d403483870065 0x17a434a83030d22 0x67c15c841f0c96) (w 0x70c00983eb0d36 0x5403080cd0d62 0x18400983a5006e 0x8ac33785e8806f)) (q (w 0x4c22981670d22 0x144434d82bb082e 0x1aac01b86a5001a 0x18400a82f10006) (w 0x91c28d82b280e3 0x1a4403483b91022 0x4440388025034e 0xbc408c81a90072)))))) (q (q (q (q (q (w 0x5403085010026 0x1a9400685110d36 0x5600186ab006e 0x22140b78089031d) (w 0x149c1bc867e804b 0x39c0898024806f 0x12642038036804b 0xcba01bc38307da)) (q (w 0x1cc42ba86a506ba 0x90c0ce83030bd2 0xb1428380370bca 0xc0d8829b0d62) (w 0x1acc00a86ad0026 0x156201cc69b0d22 0x51c17e896d05b2 0x1a8433f81190be2))) (q (q (w 0xaec01f8833004a 0x1d0c20389910486 0x6dc0b1838307da 0x5435681eb0d62) (w 0x2cc20040258026 0x1e9435280030d56 0x1a4401285e50576 0x7ac35883ed0d66)) (q (w 0x4c00a86ad0072 0x1ec04582d6807f 0x8a40bb817909da 0xfc0a3896d02ae) (w 0x1a9412187130d42 0x19c22087a50226 0xc01285e508e6 0x6dc34886b307da)))) (q (q (q (w 0x1ab401c81eb0d62 0x1a92012c013002a 0x1f8c0a786170056 0x1a435983ed0526) (w 0x5435680250376 0xae34d86a10026 0x141c20381c30ec1 0xb1408c81470166)) (q (w 0x1a6c359829b0d62 0xfb4034802b0006 0x5435680250376 0x135c01940398026) (w 0x70c3b084250d4a 0x51c05980390942 0x1a6c162802b0232 0x141c034838507da))) (q (q (w 0x940dd829b0d62 0xc00980150d5a 0x22140a740038d66 0x2bc442402b8fc6) (w 0x46415381471322 0xe141f6802b0526 0x1ab401281bb00d2 0xe0018013002a)) (q (w 0x1ab400181e50025 0x1dc434a4003802a 0x5622a821a8027 0x181a012c0830015) (w 0xe540a8402b8836 0x11541c985090b8a 0x183c02d40338d7a 0x2a01cc12d0a06))))) (q (q (q (q (w 0x18bc23f88e70f7e 0xef421981db0622 0x13e41cc83dd109e 0x4b4281805a807f) (w 0x18612e842c80b7 0x2a01fc8e5007d 0x4840be407180ba 0xc16988c880ef)) (q (w 0x1df427a84e280f3 0x1ee00180f705a6 0x3dc22480bf00f1 0xc09940838006) (w 0x110c0f084028113 0x44c044800b00ba 0x6a407887ab00c6 0x197a02ec00309aa))) (q (q (w 0x1da031c5cb03ae 0x1de001850301e2 0x22e00183dd0161 0xa3c38a800510e5) (w 0x29a002c0030732 0xf9407481a90e2a 0x174a047c0030236 0xbdc17f85e709ba)) (q (w 0x125a049c19f0582 0x110a050c00d082e 0x1702051c0030356 0x1f7407f8871109a) (w 0xec42f885a10d82 0x2a60d286410c72 0x2b600182c904d9 0x17e02f80650015)))) (q (q (q (w 0x9c2032c003059d 0xc13940af8006 0x2de00180f68163 0x39205dc00301b9) (w 0xc07640c38006 0x32e00180f8818f 0x1ca2066c00304b1 0xc26640cf8006)) (q (w 0x34e001825481a3 0x13f206bc00304ad 0xc39140db8006 0x37e001856a81bb) (w 0x1b9a072c0030b55 0xc2a540e78006 0x3b6001820c81d7 0x1c52077c0030ea5))) (q (q (w 0xc35340f38006 0x3de001878081eb 0x1b8a07cc0030541 0xc06c40fb8006) (w 0x6001800081b3 0x159a014c0030051 0xc32240ff8006 0x42e00187928207)) (q (w 0x352087c0030f55 0xc3d440d58006 0x49600187b4823f 0x1aa094c0030f79) (w 0xc08e406b8006 0x4ae001839c823b 0x1112096c003077d 0xc2b741338006))))))) (q (q (q (q (q (q (w 0x4de00185f6826b 0x139a09dc00306a5 0xc24d41438006 0x5460018476829f) (w 0x3820a9c00307d1 0xc14840e18006 0x56e001817482ab 0x3c2074c00301d1)) (q (w 0xc17940f18006 0x1ce001807282bb 0x820b2c00304f1 0xc1ad40218006) (w 0x456001811482cf 0x9d20b4c00309c5 0x255c03840038006 0x532038c0e9028e))) (q (q (w 0xea0a6c69b0156 0x154c16c83b31322 0x5b639686b08077 0x1a6a042c1b30109) (w 0x1eec34d416f917e 0x5ce05980e902e3 0x219a0b8c98f02e1 0x120bac10307ba)) (q (w 0x5d2002c10307ba 0xfc47280c308f2 0x1a6c33686b0807f 0x1a841708005007e) (w 0x1635686ab0d4a 0x2a01fc0290395 0x1a4a061c0c30196 0x1435280770002)))) (q (q (q (w 0x22c35440cb8d56 0x1600280cb0d46 0x46c07980e9014d 0xfc056408b87ca) (w 0x2ec012403f81ae 0x1c741c3809d0292 0x8d434881af00d2 0x1a8417083010462)) (q (w 0x8fa012c11b07ca 0x1043b3831500de 0x75c01285e70d7e 0x1a4c35686a105c2) (w 0x67c045869a804b 0x1ab43498025032e 0x166c31e80c4804b 0x17a42f585ef0e06))) (q (q (w 0x1ab4000802480df 0x5041cf8160804b 0xf441ec804303ea 0x4ec06f800b0396) (w 0x45407280ef018e 0x140c0aa8167026a 0x25b40a54043819e 0x3a40a7825f0e7a)) (q (w 0x59c001812102aa 0x1ada045c5030d26 0x10c07284530166 0x4840aa86b101b6) (w 0x19b4281800305b2 0xb64045869b0832 0x8428186930006 0x34c2b940038a72))))) (q (q (q (q (w 0x400140438a06 0x1aac00280250d5a 0x160eb831a8007 0x72a012c31d0015) (w 0x1e64041807b0982 0x123426e878880f7 0x131415e82810f22 0x1421589c3098e)) (q (w 0x1a6c0cf82e103ae 0xc22d83eb00f6 0xe2c07e8814800b 0x72c0858533124e) (w 0x554010814301da 0x37400286a101a6 0x3d422d86b10d26 0x1e2002c003001a))) (q (q (w 0x1ec26983270906 0x258203cc1250892 0x85c361858305ba 0x116c15580ef0182) (w 0xc9c05f407b834a 0x134c29840838906 0x160a041c0830a6a 0x116c11e82bd0182)) (q (w 0x1ec041408b834a 0x24d203dc45b07ea 0x20e361855d055e 0xfd40d2807b080e) (w 0x16f203dc08b08b6 0x1ec04ec2e305ba 0x1e434d83f50116 0x1e600680f508b6)))) (q (q (q (w 0x208c2de823705dd 0x1074060840d055e 0x116c04181a508b6 0x22c04e808b034a) (w 0x1e405b869b07ea 0x14358800308b6 0x16001800d0d4a 0x3f404486eb00e1)) (q (w 0xb843488603036a 0xe9434980dd0ee6 0x141c22d86430d36 0x4b4276813280f3) (w 0x72c1688007005a 0x5540a180ed04de 0x1e435080d30042 0xe94001869301ba))) (q (q (w 0x12aa003c00501a2 0x6f42e580570bbe 0x5a42de8207072a 0x14842d086b90eea) (w 0x1a1434382ab0562 0x13a4102832b0d16 0x198422d86c5074a 0x18da016c507034a)) (q (w 0x208c1e3848d0066 0x1984362891108b6 0x141c22d8643034a 0x12341ac802a8067) (w 0x1a1c34486530c7a 0x254c2e185a70066 0x694330802d05ba 0x2dc3ab86a101a6)))))) (q (q (q (q (q (w 0x141c22d86430d36 0xb63bd88988057 0xc22d81a50056 0x25b2003c005000e) (w 0x4640a781450452 0x1a8434d81550352 0xe3405081730c86 0xc22d86a50d26)) (q (w 0x17d44a9402b8a0e 0x191c13e8081040a 0x1a940d2838d082e 0x116c00280070056) (w 0x3b40e540038006 0x1e2138998800b 0x41c3ee801100c5 0xe00186ac8023))) (q (q (w 0x207a015c0b700a5 0x15541f183830362 0x161a019c0030d62 0x1c402586910486) (w 0xf8c07480f3028e 0x187418a811b0362 0x20cc020867280a7 0x1a6c160807f084a)) (q (w 0xc30e831500a6 0x3a447b40538066 0x55402186a502de 0x1a8401080770242) (w 0xcc029800307c6 0x1e2a019c6ab0d26 0x16a029c1a10486 0x133c13f405786fe)))) (q (q (q (w 0x49c014818301de 0x26a4011801b041e 0x207c23786ef06fe 0x36c1f08383052a) (w 0x4c435882770aaa 0x15a00dc0030066 0x1ac41f086a108de 0x6e355801b0006)) (q (w 0x1a4435f85e700a5 0x75c48e80fd0506 0x2c42984d70062 0x19ac07981ad11da) (w 0x4c4170814d08de 0x7c352838307c2 0x804318401f8006 0x17c42ee85a10d82))) (q (q (w 0x6a011c68b0d0a 0xe200fc033003e 0xc0d6846f07c2 0x21434840298d42) (w 0x19fc39f85f10d2a 0x5ac41982d90086 0xa434d82c1084a 0x34c39d86a50042)) (q (w 0x7c001846f0d42 0x12e4291401b8036 0x6e00d86aa803f 0x1fac1b880070655) (w 0x1a6c05582c104a2 0x1e28382e10036 0x1d6c14184af0de1 0xa014c6bf0db6))))) (q (q (q (q (w 0xdca018c3c3053e 0xdc11a869100d2 0x1a6c20382c10a4a 0xac20885e50666) (w 0x3c4068850702a2 0x1ac400181b102a6 0xce349801b0062 0x25b4121894102c9)) (q (w 0x44c3b281470d22 0x6c43a185e500ce 0xde1c1869b01d2 0x7c31688711045) (w 0xf14014401f8a0e 0x101c00f86730082 0x2364229845f0e86 0xc435885070a7e))) (q (q (w 0xcc352869305c2 0xc1c1801b0d42 0xc2408f8252803f 0xdc20383a90756) (w 0x177438186c10402 0x7c34586850be2 0xf0c00184850dda 0xb8401886b10a0e)) (q (w 0xcc352838d0d26 0xca200fc01b0d42 0x11441ff8045004e 0xfe404f8373069a) (w 0x6c424286ed00d2 0x14fc22983890d26 0x90c33986910db6 0x10943af8833046a)))) (q (q (q (w 0x1a9400f81630582 0xc35082e10066 0xc435885070786 0x1a4c08e86930036) (w 0x8dc21c401f8006 0x1e17080ab000e 0x24140e5813704d5 0x3840b2815700ca)) (q (w 0x26440d6891d117a 0x5ec0af8098804f 0x91c0738159007e 0x264401382450852) (w 0x1a4422984c3106a 0x1f4368831511b2 0x1a940ea83830046 0x141c00381ad0056))) (q (q (w 0xb8414a804d0d62 0x41c09883c30006 0x1e00d801f0d42 0x252002c005015d) (w 0xa8c29d835706be 0x149c2098427065a 0x17b436d86c10b0a 0x90c34a85e70bd2)) (q (w 0x170c160850700b2 0x30c27680468047 0xcbc186870f0652 0x34c09580a500be) (w 0x17c43d8402781a2 0x21c0df867f130e 0x9c20383ad1066 0xb7401186910366))))))))) (q (q (q (q (q (q (w 0x1802011c2d905c6 0x12e42f58343074e 0x5ac17f846108be 0x141c00d832b06e2) (w 0xb0433080230582 0x12434d86b10a0e 0xf0c1c183e70056 0xc010801f0036)) (q (w 0x257441f4023800e 0x1af436d82f909d2 0x4142f385e90aca 0x1f418080c90172) (w 0x141c1c682430552 0x81c0cc4027801a 0x16843ba85bd111a 0xcac34586870562))) (q (q (w 0x34283802d09d2 0x5944c384628053 0xbb4319402b80e6 0x7404b402d81ce) (w 0x26440438797068e 0xa4229802d0056 0x6b401080270d22 0x34098838d02e2)) (q (w 0x4f2001c0030706 0x1f4c446401d890e 0x40431285630612 0x1892013c38d020a) (w 0x7600e84e100a2 0x1f6c2cc82070c49 0x118415189a105f2 0xb744a98027003a)))) (q (q (q (w 0x141c330838d05c6 0x1984001801b001a 0x8c352800d0a0e 0x6c00f80070042) (w 0xccc23d81288007 0x153c07b838f03b6 0x3341d140078daa 0x30c00583bb0692)) (q (w 0xb6c17f400b81a2 0xb7c0fc401b8562 0x3c1aa827a803b 0x1e7424681ff011a) (w 0x166431c880d027e 0x2ac218840b00de 0x10941608131131e 0x5a007c6a50d36))) (q (q (w 0x1cd200bc459062e 0x129200fc45906ce 0x12e4310852b066e 0x182425d86208047) (w 0x9e20f82c1007a 0x1ac2014c0030d65 0x1aaa015c029000e 0x13c2b1402d81c6)) (q (w 0x7a40f6865f038a 0x248c32b85ad0bba 0x15b432e84c90cee 0x1044203864712de) (w 0x201c12882df0352 0x90c0eb80b701a2 0x22401740318006 0xbe05b80fd0352))))) (q (q (q (q (w 0x1a42018c1a70061 0xd44017803100ba 0x1bac1cd87a50666 0x1a9401680b701a2) (w 0x160668004805b 0x2a016c02d0d25 0xe6427f81d10206 0x1a9428e86eb0d56)) (q (w 0x45c036400b8052 0x24a017c7650226 0x78a018c2df039e 0x149c284872708b2) (w 0x1b0431e84b9056a 0x90c2f485ef0dea 0x67c32382c10d2a 0xbc3484033883e))) (q (q (w 0x1bac34d80310066 0x1a94356851d01e2 0xb4349800b0786 0x1ab401486a50056) (w 0x3ac349400b8d42 0xa4075800a8057 0xe1c02f80a28017 0x7940058692805b)) (q (w 0x28a005c6930052 0xc9409e86910096 0x434393402f820e 0x9442f0801d0136) (w 0x17bc08381a5108e 0x762d086410b3e 0x6ac45e88650009 0xbc00e8691021e)))) (q (q (q (w 0x34405b84d50222 0x1600386b1034a 0x19fc2ee85a10021 0x116401384b90a56) (w 0x191c40e80330b7a 0x1a6c20f80310582 0x1ac41288847000a 0x4c40d28295000e)) (q (w 0x2c0148001020e 0x1ac2002c6ad0d42 0x12b40f3400780d6 0x23e40e28019039a) (w 0x19a40d180fd01b2 0x1640b180d3040e 0x463fc802d0d22 0x7c40de821f03cd))) (q (q (w 0x26c15582b10162 0x16cc2f788d70456 0x90c008859d0b3e 0x1fe4016869100b2) (w 0x34c13b80d1016e 0x1c0058001034a 0x1802008c0030052 0x5420f80170046)) (q (w 0x40400cc7390582 0x62013c1a50002 0x40138139016a 0xff44794019834a) (w 0x1b042f788710606 0x191c00c85990b3e 0x4434d841f0582 0x1c00581a504ee)))))) (q (q (q (q (q (w 0x1ab400280030052 0x3fc07d8024800b 0x61c0c086cb06ea 0xeb41d984cb030a) (w 0xa2c1f384750eaa 0x1a9400280290aa6 0x400e8324800b 0x600086ac800f)) (q (w 0x1a42005c3a50009 0x179c06380bd0d2a 0x1b3c25a872b0d36 0x120408d87c5011e) (w 0x13fc35080f90d62 0x1a4c39e80290d26 0x1942008c0010d56 0x132439386771112))) (q (q (w 0x140068847003e 0xc2402a40198006 0x16f433180190212 0x191c1fd801b057e) (w 0x3420b81a70456 0xe1c0514019800a 0x12a406a401b80d2 0x1c0c35c865f0f06)) (q (w 0x642f385e90d7e 0x141c681d70632 0x1a4c0b1801b0d22 0x5c011803c8033) (w 0x5420b86470062 0x140cf800d0582 0x1ab400880190d36 0x1e7a00ac0290d42)))) (q (q (q (w 0x55c21f885700be 0x56c1b2861b0c4e 0x2cc348886b0c3e 0x2a41f7825108a6) (w 0x3c3a3892d000e 0x5409881a5020e 0xf0c006838d082e 0xa435086ad0022)) (q (w 0xaa003c00b000a 0x601480070002 0x7c410f80350445 0x90c11588d70562) (w 0xc20b864700b2 0x48c21a4003800a 0x6ac004806102ae 0x261788501005a))) (q (q (w 0x1e8c43881d303d9 0x1c0c36085b10f06 0x90c00185e90bd6 0x9dc004869100b2) (w 0x8407586930c8e 0x3c002800d082e 0x3400380eb0d26 0x1401486ad0002)) (q (w 0x90c00940018016 0x1a4c38f869100b2 0x1a6c35881d703ca 0xf841ed83410aa6) (w 0xe01480010d42 0x82c0f981df0c25 0xa4236812f01a6 0xe001800107c2))))) (q (q (w 0x6e423a815d0059 0x1a6c01d807d0d22 0x79434981070122 0x1e00286a10d56) (w 0x263c282857f00e9 0xb0407588190d26 0x5b42a985150d36 0xc00386ab071a)) (w 0x2c00280290002 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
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
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h32 h44 h58 h59 h64 h79 h100 h116 h120 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u115 := (R u120 (R u116 (R u100 Z2679 100) 116) 120)
  have u114 := (R u120 (R u116 (R u100 Z2685 100) 116) 120)
  have u124 := (R u120 (R u116 (R u100 Z2690 100) 116) 120)
  have u84 := (R u120 (R u116 (R u100 Z2692 100) 116) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4011 u60 60) u124 124)
  have u81 := (R (R Z4012 u60 60) u124 124)
  have u20 := (R (R (R Z4031 u60 60) u84 84) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u50 := (R (R (R Z4145 u60 60) u114 114) u124 124)
  have u51 := (R (R (R Z4151 u60 60) u115 115) u124 124)
  have u53 := (R (R Z4156 u60 60) u124 124)
  have u117 := (R (R Z4157 u60 60) u124 124)
  have u49 := (R u57 (R u51 (R u50 Z2490 50) 51) 57)
  have u113 := (R (R (R (R (R Z2537 u81 81) u97 97) u114 114) u115 115) u117 117)
  have good : Claims4 f s2746917 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1080 21),(R u101 Z2316 101),Z3665⟩,⟨(R (R Z326 u5 5) u15 15),(R (R Z1365 u28 28) u59 59),(R u79 Z2427 79),Z3880⟩,⟨Z516,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R u121 Z3038 121),Z516⟩,⟨(R u79 Z753 79),(R u120 Z2053 120),Z3390,(R u79 Z753 79)⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1142 21),Z2346,Z3719⟩,⟨Z406,Z1470,Z2487,(R (R Z4062 u60 60) u124 124)⟩,⟨Z548,(R (R Z1817 u97 97) u115 115),Z3178,Z548⟩,⟨(R u32 Z794 32),(R u121 Z2106 121),Z3439,(R u32 Z794 32)⟩⟩,⟨⟨(R u65 Z118 65),(R u32 Z1196 32),Z2370,Z3764⟩,⟨Z470,(R u32 Z1516 32),(R u120 Z2794 120),Z470⟩,⟨Z604,(R u37 Z1911 37),(R (R Z3236 u59 59) u64 64),Z604⟩,⟨(R u20 Z897 20),Z2169,Z3524,(R u20 Z897 20)⟩⟩,⟨⟨(R u100 Z176 100),Z1288,Z2399,Z3823⟩,⟨Z491,(R u32 Z1560 32),(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59),Z491⟩,⟨(R Z669 u69 69),(R u101 Z1998 101),Z3323,(R Z669 u69 69)⟩,⟨(R u20 Z990 20),(R u100 Z2254 100),Z3602,(R u20 Z990 20)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1086 21),Z2330,Z3689⟩,⟨(R u79 Z344 79),Z1390,Z2439,Z3885⟩,⟨Z528,(R u50 Z1732 50),(R u57 Z3111 57),Z528⟩,⟨(R u79 Z764 79),(R u120 Z2057 120),Z3399,(R u79 Z764 79)⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1166 85),Z2353,Z3733⟩,⟨Z429,Z1496,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z4124⟩,⟨(R u79 Z555 79),(R u100 Z1866 100),(R Z3183 u58 58),(R u79 Z555 79)⟩,⟨(R u79 Z804 79),(R (R Z2138 u44 44) u58 58),Z3456,(R u79 Z804 79)⟩⟩,⟨⟨(R u65 Z130 65),Z1235,Z2374,Z3780⟩,⟨Z474,Z1532,(R (R Z2830 u53 53) u56 56),Z474⟩,⟨Z614,(R u101 Z1936 101),Z3261,Z614⟩,⟨(R u50 Z903 50),(R (R Z2193 u44 44) u59 59),Z3564,(R u50 Z903 50)⟩⟩,⟨⟨(R u100 Z185 100),(R (R Z1314 u28 28) u58 58),(R u79 Z2412 79),Z3841⟩,⟨Z497,Z1592,(R u121 Z2934 121),Z497⟩,⟨Z694,Z2026,Z3331,Z694⟩,⟨(R (R (R u20 Z1011 20) u28 28) u52 52),Z2262,Z3615,(R (R (R u20 Z1011 20) u28 28) u52 52)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1109 85),Z2336,Z3707⟩,⟨Z372,Z1423,(R (R Z2460 u44 44) u64 64),(R (R Z3915 u60 60) u124 124)⟩,⟨(R Z538 u15 15),(R u100 Z1753 100),(R u57 Z3124 57),(R Z538 u15 15)⟩,⟨(R u79 Z773 79),(R u57 Z2074 57),Z3424,(R u79 Z773 79)⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1170 85),Z2359,Z3755⟩,⟨Z455,(R u32 Z1504 32),(R (R (R u51 (R Z2615 u49 49) 51) u52 52) u59 59),(R (R Z4165 u60 60) u124 124)⟩,⟨Z565,(R u101 Z1895 101),Z3207,Z565⟩,⟨(R u79 Z810 79),(R (R Z2143 u44 44) u58 58),Z3510,(R u79 Z810 79)⟩⟩,⟨⟨(R u20 Z149 20),(R u57 Z1248 57),Z2380,Z3786⟩,⟨Z478,Z1544,(R u120 (R u116 Z2892 116) 120),Z478⟩,⟨(R (R Z639 u5 5) u15 15),Z1958,Z3293,(R (R Z639 u5 5) u15 15)⟩,⟨(R u20 Z942 20),Z2218,Z3570,(R u20 Z942 20)⟩⟩,⟨⟨(R Z272 u5 5),Z1338,Z2416,Z3868⟩,⟨Z501,(R u79 Z1598 79),(R u121 Z2940 121),Z501⟩,⟨Z705,(R u120 (R u100 Z2043 100) 120),Z3339,Z705⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2276,Z3619,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u21 Z1130 21),Z2342,Z3713⟩,⟨Z401,Z1447,Z2483,Z3952⟩,⟨(R u79 Z544 79),(R u51 Z1785 51),(R u121 Z3143 121),(R u79 Z544 79)⟩,⟨(R u32 Z789 32),(R u121 Z2093 121),Z3433,(R u32 Z789 32)⟩⟩,⟨⟨(R u1 Z103 1),(R u20 Z1188 20),Z2366,Z3759⟩,⟨Z463,(R u32 Z1512 32),(R u50 Z2770 50),Z463⟩,⟨(R (R Z588 u28 28) u44 44),(R u37 Z1907 37),Z3211,(R (R Z588 u28 28) u44 44)⟩,⟨Z818,Z2165,Z3517,Z818⟩⟩,⟨⟨(R u20 Z158 20),(R u121 Z1271 121),Z2387,Z3810⟩,⟨Z484,Z1553,(R u120 Z2909 120),Z484⟩,⟨(R u79 Z647 79),(R u37 Z1969 37),Z3318,(R u79 Z647 79)⟩,⟨(R u51 (R u20 Z946 20) 51),Z2222,Z3577,(R u51 (R u20 Z946 20) 51)⟩⟩,⟨⟨Z291,Z1352,(R u79 Z2421 79),Z3876⟩,⟨Z505,(R u32 Z1609 32),(R u121 Z2978 121),Z505⟩,⟨Z720,(R u100 Z2048 100),Z3372,Z720⟩,⟨Z1076,Z2299,Z3639,Z1076⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u21 Z1083 21),(R u101 Z2317 101),Z3666⟩,⟨(R u79 Z331 79),(R (R Z1366 u28 28) u59 59),(R u79 Z2428 79),Z3881⟩,⟨Z520,(R (R u32 (R Z1632 u28 28) 32) u64 64),(R u121 Z3041 121),Z520⟩,⟨(R u79 Z755 79),(R u120 (R u100 Z2054 100) 120),Z3394,(R u79 Z755 79)⟩⟩,⟨⟨(R u65 Z66 65),(R u21 Z1144 21),Z2347,Z3721⟩,⟨(R u1 Z408 1),(R u85 Z1475 85),(R u50 Z2560 50),Z4115⟩,⟨(R u79 Z550 79),(R u100 Z1846 100),(R (R Z3179 u58 58) u64 64),(R u79 Z550 79)⟩,⟨Z795,(R u121 Z2109 121),Z3443,Z795⟩⟩,⟨⟨(R u65 Z126 65),(R u32 (R u20 Z1199 20) 32),Z2371,Z3775⟩,⟨Z471,Z1518,Z2806,Z471⟩,⟨Z605,(R u37 Z1913 37),Z3258,Z605⟩,⟨(R u50 (R u20 Z898 20) 50),Z2170,Z3525,(R u50 (R u20 Z898 20) 50)⟩⟩,⟨⟨Z178,(R (R Z1310 u28 28) u58 58),(R Z2408 u15 15),Z3825⟩,⟨Z492,(R u32 Z1562 32),(R u121 Z2930 121),Z492⟩,⟨Z671,Z2009,Z3325,Z671⟩,⟨(R u20 Z992 20),Z2256,Z3610,(R u20 Z992 20)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u85 Z1106 85),Z2332,Z3690⟩,⟨(R Z349 u69 69),Z1391,(R (R Z2456 u44 44) u64 64),Z3886⟩,⟨Z532,(R (R Z1734 u33 33) u36 36),(R u57 Z3112 57),Z532⟩,⟨(R u79 Z765 79),Z2064,Z3401,(R u79 Z765 79)⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1167 85),Z2354,Z3735⟩,⟨(R u65 Z434 65),Z1500,(R (R u50 (R Z2566 u49 49) 50) u58 58),(R (R Z4130 u60 60) u124 124)⟩,⟨(R u79 Z556 79),(R u37 Z1875 37),(R (R Z3184 u58 58) u64 64),(R u79 Z556 79)⟩,⟨(R u79 Z805 79),(R (R Z2140 u44 44) u58 58),Z3458,(R u79 Z805 79)⟩⟩,⟨⟨Z141,(R u57 Z1239 57),Z2375,Z3782⟩,⟨Z475,Z1533,(R u120 Z2840 120),Z475⟩,⟨Z615,(R u101 Z1939 101),Z3262,Z615⟩,⟨(R (R (R Z932 u81 81) u84 84) u114 114),(R (R Z2194 u44 44) u59 59),Z3566,(R (R (R Z932 u81 81) u84 84) u114 114)⟩⟩,⟨⟨Z247,Z1335,Z2413,Z3854⟩,⟨Z498,(R u79 Z1595 79),(R u121 Z2935 121),Z498⟩,⟨Z695,(R (R Z2032 u36 36) u56 56),Z3333,Z695⟩,⟨(R (R (R u20 Z1013 20) u28 28) u52 52),(R u100 Z2264 100),Z3616,(R (R (R u20 Z1013 20) u28 28) u52 52)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1110 85),Z2339,Z3708⟩,⟨Z374,(R (R (R Z1442 u84 84) u96 96) u124 124),(R (R Z2461 u44 44) u64 64),(R (R Z3937 u60 60) u124 124)⟩,⟨(R u79 Z539 79),(R (R Z1763 u97 97) u114 114),(R u121 Z3132 121),(R u79 Z539 79)⟩,⟨(R u79 Z774 79),(R u57 Z2076 57),Z3425,(R u79 Z774 79)⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1171 85),Z2361,Z3756⟩,⟨Z459,Z1507,(R (R (R u51 (R Z2616 u49 49) 51) u52 52) u59 59),(R (R Z4166 u60 60) u124 124)⟩,⟨Z566,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3208,Z566⟩,⟨(R u79 Z812 79),Z2161,Z3512,(R u79 Z812 79)⟩⟩,⟨⟨Z152,(R u57 Z1251 57),Z2382,Z3787⟩,⟨Z479,Z1545,(R u120 (R u116 Z2896 116) 120),Z479⟩,⟨(R (R Z642 u5 5) u15 15),(R u37 Z1959 37),(R u120 Z3298 120),(R (R Z642 u5 5) u15 15)⟩,⟨(R u51 (R u20 Z943 20) 51),Z2219,Z3572,(R u51 (R u20 Z943 20) 51)⟩⟩,⟨⟨Z284,Z1339,(R u79 Z2417 79),Z3873⟩,⟨Z502,(R u79 Z1599 79),(R u121 Z2941 121),Z502⟩,⟨Z706,(R u100 Z2044 100),Z3341,Z706⟩,⟨(R u85 Z1060 85),(R u37 Z2278 37),Z3620,(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨Z61,(R u21 Z1131 21),Z2343,Z3715⟩,⟨Z403,(R u21 Z1449 21),Z2484,(R (R Z3958 u60 60) u124 124)⟩,⟨(R u79 Z545 79),(R u100 Z1796 100),(R u121 Z3144 121),(R u79 Z545 79)⟩,⟨Z790,(R u121 Z2096 121),Z3434,Z790⟩⟩,⟨⟨(R u1 Z104 1),(R u32 Z1190 32),Z2367,Z3760⟩,⟨Z465,(R u32 Z1513 32),(R u50 Z2771 50),Z465⟩,⟨(R (R Z589 u28 28) u44 44),(R u37 Z1908 37),(R (R Z3232 u59 59) u64 64),(R (R Z589 u28 28) u44 44)⟩,⟨Z821,Z2166,Z3519,Z821⟩⟩,⟨⟨(R Z163 u36 36),(R u121 Z1274 121),Z2388,Z3817⟩,⟨Z486,(R u32 Z1554 32),(R u57 Z2924 57),Z486⟩,⟨(R u79 Z648 79),(R u37 Z1970 37),Z3319,(R u79 Z648 79)⟩,⟨(R u51 Z954 51),Z2250,Z3578,(R u51 Z954 51)⟩⟩,⟨⟨Z293,Z1358,(R u79 Z2424 79),Z3877⟩,⟨Z506,(R u32 (R Z1627 u28 28) 32),(R u121 Z2979 121),Z506⟩,⟨Z721,(R u120 (R u100 Z2049 100) 120),Z3378,Z721⟩,⟨(R u21 Z1077 21),(R u101 Z2304 101),Z3641,(R u21 Z1077 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u21 Z1084 21),Z2325,Z3668⟩,⟨(R u79 Z334 79),Z1375,Z2435,Z3882⟩,⟨Z521,Z1712,Z3105,Z521⟩,⟨(R u79 Z756 79),(R u100 Z2055 100),Z3395,(R u79 Z756 79)⟩⟩,⟨⟨(R u65 Z67 65),Z1154,Z2348,Z3722⟩,⟨(R u1 Z417 1),(R u85 Z1481 85),(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),(R (R Z4121 u60 60) u124 124)⟩,⟨(R u79 Z551 79),(R u116 (R u100 Z1852 100) 116),(R (R Z3180 u58 58) u64 64),(R u79 Z551 79)⟩,⟨(R u32 Z796 32),Z2117,Z3446,(R u32 Z796 32)⟩⟩,⟨⟨(R u65 Z127 65),(R u120 Z1218 120),Z2372,Z3776⟩,⟨Z472,Z1519,(R u51 Z2823 51),Z472⟩,⟨Z612,(R u37 Z1915 37),Z3259,Z612⟩,⟨(R u50 (R u20 Z899 20) 50),Z2188,Z3536,(R u50 (R u20 Z899 20) 50)⟩⟩,⟨⟨(R u100 Z180 100),(R (R Z1311 u28 28) u58 58),Z2409,Z3830⟩,⟨Z495,(R Z1579 u15 15),(R u121 Z2931 121),Z495⟩,⟨Z691,Z2011,Z3327,Z691⟩,⟨(R u20 Z995 20),(R u100 Z2258 100),Z3613,(R u20 Z995 20)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1107 85),Z2333,Z3691⟩,⟨Z365,Z1392,(R (R Z2458 u44 44) u64 64),Z3896⟩,⟨(R Z533 u15 15),(R u100 Z1749 100),(R u57 Z3117 57),(R Z533 u15 15)⟩,⟨(R u79 Z771 79),(R u57 Z2067 57),Z3412,(R u79 Z771 79)⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1168 85),Z2356,Z3746⟩,⟨(R u65 Z437 65),(R u32 Z1501 32),(R (R (R u50 Z2567 50) u52 52) u58 58),(R (R Z4138 u60 60) u124 124)⟩,⟨(R u79 Z557 79),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3205,(R u79 Z557 79)⟩,⟨(R u79 Z807 79),(R (R Z2141 u44 44) u58 58),Z3508,(R u79 Z807 79)⟩⟩,⟨⟨Z146,(R u57 Z1242 57),Z2377,Z3783⟩,⟨Z476,Z1536,(R u120 Z2841 120),Z476⟩,⟨Z616,(R u101 Z1940 101),Z3263,Z616⟩,⟨Z936,(R (R Z2195 u44 44) u59 59),Z3568,Z936⟩⟩,⟨⟨Z261,Z1336,Z2414,Z3861⟩,⟨Z499,(R u79 Z1596 79),(R u121 Z2937 121),Z499⟩,⟨Z697,(R (R Z2034 u36 36) u56 56),Z3334,Z697⟩,⟨(R (R (R u20 Z1014 20) u28 28) u52 52),(R u100 Z2267 100),Z3617,(R (R (R u20 Z1014 20) u28 28) u52 52)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1111 85),Z2340,Z3710⟩,⟨Z378,(R (R (R Z1445 u84 84) u96 96) u124 124),Z2462,Z3944⟩,⟨Z541,Z1765,(R u121 Z3137 121),Z541⟩,⟨(R u79 Z775 79),(R u57 Z2080 57),Z3427,(R u79 Z775 79)⟩⟩,⟨⟨(R u1 Z99 1),Z1182,Z2362,Z3757⟩,⟨Z460,Z1510,(R (R (R u51 (R Z2618 u49 49) 51) u52 52) u59 59),Z460⟩,⟨Z567,Z1905,Z3209,Z567⟩,⟨Z814,Z2163,Z3514,Z814⟩⟩,⟨⟨(R u20 Z153 20),(R u121 Z1265 121),Z2383,Z3789⟩,⟨Z480,Z1546,(R u120 Z2900 120),Z480⟩,⟨(R (R Z644 u5 5) u15 15),(R u37 Z1960 37),(R u120 Z3304 120),(R (R Z644 u5 5) u15 15)⟩,⟨(R u20 Z944 20),Z2220,Z3574,(R u20 Z944 20)⟩⟩,⟨⟨Z287,Z1340,(R u79 Z2418 79),Z3874⟩,⟨Z503,(R Z1601 u96 96),(R u121 Z2944 121),Z503⟩,⟨Z718,(R u120 Z2045 120),Z3351,Z718⟩,⟨(R u85 Z1062 85),(R u37 Z2290 37),Z3632,(R u85 Z1062 85)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u21 Z1133 21),Z2344,Z3716⟩,⟨Z404,(R u21 Z1461 21),Z2485,Z4039⟩,⟨Z546,(R u100 Z1798 100),Z3158,Z546⟩,⟨(R u32 Z791 32),(R u121 Z2100 121),Z3436,(R u32 Z791 32)⟩⟩,⟨⟨(R u65 Z116 65),(R u32 (R u20 Z1193 20) 32),Z2368,Z3762⟩,⟨Z466,(R u32 Z1514 32),(R (R Z2777 u53 53) u56 56),Z466⟩,⟨(R (R Z590 u28 28) u44 44),(R u37 Z1909 37),(R (R Z3233 u59 59) u64 64),(R (R Z590 u28 28) u44 44)⟩,⟨Z883,Z2167,Z3521,Z883⟩⟩,⟨⟨Z172,(R u121 Z1277 121),Z2390,Z3820⟩,⟨Z488,(R u32 Z1557 32),(R u57 Z2925 57),Z488⟩,⟨Z651,(R u37 Z1972 37),Z3321,Z651⟩,⟨(R u51 Z956 51),(R u100 Z2251 100),Z3579,(R u51 Z956 51)⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z1363 u28 28) u59 59),Z2425,Z3878⟩,⟨Z512,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u121 Z2982 121),Z512⟩,⟨Z723,(R u100 Z2050 100),Z3380,Z723⟩,⟨(R u21 Z1078 21),(R u101 Z2310 101),Z3661,(R u21 Z1078 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u21 Z1085 21),Z2329,Z3670⟩,⟨(R u79 Z335 79),Z1388,Z2437,Z3883⟩,⟨Z522,(R u50 Z1729 50),(R u57 Z3106 57),Z522⟩,⟨(R u79 Z758 79),(R u120 (R u100 Z2056 100) 120),Z3397,(R u79 Z758 79)⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1157 85),Z2349,Z3724⟩,⟨(R u1 Z421 1),(R u85 Z1487 85),(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z4122⟩,⟨Z554,(R u116 (R u100 Z1858 100) 116),(R (R Z3181 u58 58) u64 64),Z554⟩,⟨(R u32 Z797 32),Z2135,Z3447,(R u32 Z797 32)⟩⟩,⟨⟨(R u65 Z129 65),(R u120 Z1224 120),Z2373,Z3778⟩,⟨Z473,Z1525,(R u51 Z2824 51),Z473⟩,⟨Z613,(R u101 Z1933 101),Z3260,Z613⟩,⟨(R u50 Z901 50),(R (R Z2191 u44 44) u59 59),Z3563,(R u50 Z901 50)⟩⟩,⟨⟨(R u100 Z182 100),(R (R Z1312 u28 28) u58 58),Z2411,Z3833⟩,⟨Z496,(R u79 Z1591 79),(R u121 Z2933 121),Z496⟩,⟨Z693,Z2020,Z3328,Z693⟩,⟨(R (R u20 Z1010 20) u28 28),(R u100 Z2260 100),Z3614,(R (R u20 Z1010 20) u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u85 Z1108 85),Z2335,Z3696⟩,⟨Z371,Z1393,(R Z2459 u64 64),Z3909⟩,⟨(R Z534 u15 15),(R u100 Z1751 100),(R u57 Z3118 57),(R Z534 u15 15)⟩,⟨(R u79 Z772 79),(R u57 Z2070 57),Z3417,(R u79 Z772 79)⟩⟩,⟨⟨Z88,(R u85 Z1169 85),Z2358,Z3752⟩,⟨(R u65 Z443 65),(R u32 Z1503 32),(R u51 Z2613 51),Z4140⟩,⟨Z558,(R u101 Z1889 101),Z3206,Z558⟩,⟨(R u79 Z808 79),(R Z2142 u58 58),Z3509,(R u79 Z808 79)⟩⟩,⟨⟨(R u20 Z147 20),(R u57 Z1245 57),Z2379,Z3784⟩,⟨Z477,Z1543,(R u120 Z2842 120),Z477⟩,⟨Z617,Z1957,(R u120 Z3292 120),Z617⟩,⟨(R u20 Z941 20),Z2217,Z3569,(R u20 Z941 20)⟩⟩,⟨⟨(R Z270 u5 5),Z1337,(R u79 Z2415 79),Z3866⟩,⟨Z500,Z1597,(R u121 Z2938 121),Z500⟩,⟨Z704,(R u100 Z2042 100),Z3337,Z704⟩,⟨(R (R (R u20 Z1015 20) u28 28) u52 52),(R Z2272 u124 124),Z3618,(R (R (R u20 Z1015 20) u28 28) u52 52)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1129,Z2341,Z3712⟩,⟨Z379,(R (R (R Z1446 u84 84) u96 96) u124 124),Z2482,Z3950⟩,⟨(R u79 Z543 79),(R u51 Z1782 51),(R u121 Z3138 121),(R u79 Z543 79)⟩,⟨Z777,(R u57 Z2083 57),Z3432,Z777⟩⟩,⟨⟨(R u1 Z102 1),(R u32 (R u20 Z1187 20) 32),Z2365,Z3758⟩,⟨Z462,(R u32 Z1511 32),Z2753,Z462⟩,⟨(R Z586 u28 28),(R u37 Z1906 37),Z3210,(R Z586 u28 28)⟩,⟨Z816,Z2164,Z3515,Z816⟩⟩,⟨⟨(R u20 Z155 20),(R u121 Z1268 121),Z2385,Z3792⟩,⟨Z481,(R Z1548 u96 96),(R u120 (R u116 Z2903 116) 120),Z481⟩,⟨(R u79 Z645 79),(R u37 Z1961 37),Z3317,(R u79 Z645 79)⟩,⟨(R u51 (R u20 Z945 20) 51),Z2221,Z3575,(R u51 (R u20 Z945 20) 51)⟩⟩,⟨⟨Z288,Z1341,Z2420,Z3875⟩,⟨Z504,(R u32 Z1608 32),(R u121 (R Z2945 u113 113) 121),Z504⟩,⟨Z719,(R u120 Z2047 120),Z3359,Z719⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z2291 37),Z3635,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u21 Z1140 21),Z2345,Z3718⟩,⟨Z405,(R u21 Z1462 21),Z2486,(R (R Z4047 u60 60) u124 124)⟩,⟨Z547,(R u100 Z1800 100),Z3166,Z547⟩,⟨(R u32 Z793 32),(R u121 Z2102 121),Z3437,(R u32 Z793 32)⟩⟩,⟨⟨(R u65 Z117 65),(R u20 Z1194 20),Z2369,Z3763⟩,⟨Z469,(R u32 Z1515 32),(R u120 Z2793 120),Z469⟩,⟨(R (R Z591 u28 28) u44 44),(R u37 Z1910 37),(R (R Z3234 u59 59) u64 64),(R (R Z591 u28 28) u44 44)⟩,⟨(R u50 (R u20 Z896 20) 50),Z2168,Z3522,(R u50 (R u20 Z896 20) 50)⟩⟩,⟨⟨(R u100 Z174 100),(R u121 Z1280 121),Z2394,Z3821⟩,⟨Z489,(R u32 Z1558 32),(R u57 Z2928 57),Z489⟩,⟨Z654,(R u37 Z1974 37),Z3322,Z654⟩,⟨(R (R (R Z985 u81 81) u84 84) u115 115),Z2253,Z3596,(R (R (R Z985 u81 81) u84 84) u115 115)⟩⟩,⟨⟨(R (R Z322 u5 5) u15 15),(R (R Z1364 u28 28) u59 59),(R u79 Z2426 79),Z3879⟩,⟨Z515,(R (R u32 (R Z1629 u28 28) 32) u64 64),(R u121 Z3037 121),Z515⟩,⟨(R u79 Z751 79),(R u120 Z2051 120),Z3384,(R u79 Z751 79)⟩,⟨(R u21 Z1079 21),(R u101 Z2311 101),Z3663,(R u21 Z1079 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)

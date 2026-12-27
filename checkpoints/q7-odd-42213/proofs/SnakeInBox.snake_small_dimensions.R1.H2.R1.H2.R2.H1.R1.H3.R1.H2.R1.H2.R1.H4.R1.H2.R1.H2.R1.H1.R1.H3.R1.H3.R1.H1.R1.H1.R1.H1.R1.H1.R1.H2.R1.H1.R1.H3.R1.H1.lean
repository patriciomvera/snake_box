import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2570404 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1335403) (lf 57349) (lf 57349)) (lf 7449600047) (lf 186922681647124) (lf 3260675)) (node (node (lf 9887797121270329483268) (lf 1925315) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1405189058262908968) (lf 23623090256) (lf 3211577)) (node (lf 12483518610) (lf 55530236715013) (lf 68727060930661) (lf 3457381)) (node (lf 127005875298439) (lf 1925325) (lf 1666398938913718322) (lf 876560))) (node (node (node (lf 2483101701) (lf 117659019165736) (lf 2483101701) (lf 2483101701)) (lf 11879702697) (lf 999917878962077846) (lf 3178773)) (node (node (lf 46731190509587) (lf 136352864600136) (lf 46731190509587) (lf 46731190509587)) (lf 68723570745373) (lf 61029808365607) (lf 3293509)) (node (lf 303139) (lf 1630279) (lf 139104127393965) (lf 3375473)) (node (lf 10920724719606218129416) (lf 15906513101) (lf 25233924152) (lf 15301640220))) (node (node (node (lf 1543626759) (lf 126455917625396) (lf 1543626759) (lf 1543626759)) (lf 33538930286629) (lf 14967087323) (lf 3326245)) (node (node (lf 47830836371475) (lf 131955757547606) (lf 47830836371475) (lf 47830836371475)) (lf 69823216607263) (lf 136904835916005) (lf 3359055)) (node (lf 88255274414894044026257412) (lf 127008023109831) (lf 140203907735783) (lf 3539321)) (node (lf 1417379) (lf 16040730831) (lf 208915598884924) (lf 14227767326))) (node (node (node (lf 40134925950983) (lf 131953610063926) (lf 40134925950983) (lf 40134925950983)) (lf 34638307680279) (lf 8523604047) (lf 3457327)) (node (node (lf 1237141) (lf 139653412798566) (lf 1237141) (lf 1237141)) (lf 1548465) (lf 136905372803241) (lf 3490139)) (node (lf 56628003282983) (lf 110514274869385) (lf 13577312605488510795824) (lf 3506559)) (node (lf 7315234829) (lf 7583965201) (lf 140754602934462) (lf 548899)))) (node (node (node (node (lf 1106053) (lf 16643981347) (lf 1106053) (lf 1106053)) (lf 12819226791) (lf 990910679573102740) (lf 3416479)) (node (node (lf 10035389090457605750796) (lf 16644595832) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 8254890043) (lf 106993846205060452603936802) (lf 3391803)) (node (lf 33537050976269) (lf 97926681079912863791333380) (lf 68727060930605) (lf 3408231)) (node (lf 8486322024707295297670) (lf 1794243) (lf 2039989) (lf 16912449552))) (node (node (node (lf 2483200005) (lf 15771959336) (lf 2483200005) (lf 2483200005)) (lf 16174686381) (lf 119311441764553) (lf 3277079)) (node (node (lf 46732801187861) (lf 125358553464916) (lf 46732801187861) (lf 46732801187861)) (lf 16980091067) (lf 1612345298024710182) (lf 3342663)) (node (lf 1351843) (lf 56630687899719) (lf 69826572574823) (lf 3482023)) (node (lf 128104984289445) (lf 14832738445) (lf 140754200363224) (lf 16107044892))) (node (node (node (lf 79187223900077411688054791) (lf 136351522422836) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 11363464596172608782356) (lf 139103053717709) (lf 3326247)) (node (node (lf 47832447049751) (lf 126459138850916) (lf 47832447049751) (lf 47832447049751)) (lf 11732696719070564040734) (lf 132506789404873) (lf 3391829)) (node (lf 99517145063557) (lf 8486466157489704943750) (lf 140203773452495) (lf 3375485)) (node (lf 1532079) (lf 1712209) (lf 2089087) (lf 876574))) (node (node (node (lf 9740205138888510980100) (lf 13422362691) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 11437233557518980268054) (lf 52232909938719) (lf 3375413)) (node (node (lf 14563860617) (lf 16644923512) (lf 14563860617) (lf 14563860617)) (lf 1597507) (lf 9150666052579048063144) (lf 3408225)) (node (lf 56628540203047) (lf 8560262142083443769540) (lf 141303419314353) (lf 286736)) (node (lf 12684992677) (lf 114912791199944) (lf 17249067261) (lf 13422362659)))) (node (node (node (node (lf 1204359) (lf 17046683683) (lf 1204359) (lf 1204359)) (lf 1450033) (lf 1540282755446358086) (lf 3547567)) (node (node (lf 3422724115) (lf 17047249022) (lf 3422724115) (lf 3422724115)) (lf 104466222637210) (lf 55531981545509) (lf 3211583)) (node (lf 34636696870935) (lf 112713432342661) (lf 110016382146554406048989228) (lf 3539303)) (node (lf 26940786663433) (lf 5436448837) (lf 1876181) (lf 1335324))) (node (node (node (lf 11074084997) (lf 139649252048936) (lf 11074084997) (lf 11074084997)) (lf 3959857203) (lf 16711885015) (lf 3440925)) (node (node (lf 12147925139) (lf 131955623329876) (lf 12147925139) (lf 12147925139)) (lf 1135011022429913260) (lf 128108608413863) (lf 3457353)) (node (lf 55528357437477) (lf 56630687883271) (lf 69826572574767) (lf 3539315)) (node (lf 1044928033423917192) (lf 7449747535) (lf 8523833435) (lf 286750))) (node (node (node (lf 11208351879) (lf 13087719478) (lf 11208351879) (lf 11208351879)) (lf 12685058213) (lf 138553297895628) (lf 3522857)) (node (node (lf 12282159251) (lf 136354743648356) (lf 12282159251) (lf 12282159251)) (lf 17114325175) (lf 128108608430249) (lf 3539285)) (node (lf 125906229502117) (lf 44535120453641) (lf 9372026984762365821102) (lf 3473789)) (node (lf 1053944579064430754) (lf 5436465169) (lf 1720444884026638398) (lf 16912449566))) (node (node (node (lf 11342520453) (lf 14362001475) (lf 11342520453) (lf 11342520453)) (lf 12752183462) (lf 105785658223678075989245982) (lf 3506485)) (node (node (lf 1777801) (lf 17047576702) (lf 1777801) (lf 1777801)) (lf 811075) (lf 1925227) (lf 3514795)) (node (lf 88859811120685952352403462) (lf 8560262142083443753096) (lf 9445818464106941382832) (lf 12214255632)) (node (lf 1433647) (lf 5704933395) (lf 17249050873) (lf 14362001443)))) (node (node (node (node (lf 1597587) (lf 11274838056) (lf 1597587) (lf 1597587)) (lf 62125695672361) (lf 122610110881943) (lf 3326217)) (node (node (lf 10403111059) (lf 126457259802696) (lf 10403111059) (lf 10403111059)) (lf 68723570860061) (lf 1603336999258325028) (lf 3350935)) (node (lf 10551960982613777399830) (lf 125908377182341) (lf 132507057823917) (lf 3211631)) (node (lf 10920724719606218145828) (lf 5167947789) (lf 3080313) (lf 1597468))) (node (node (node (lf 7231862348606289805445) (lf 109963242962996) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 92484965266054652776169490) (lf 1117012018962530504) (lf 3522847)) (node (node (lf 14295670933) (lf 125358687682646) (lf 14295670933) (lf 14295670933)) (lf 69823216705567) (lf 127558852591782) (lf 3195211)) (node (lf 55528894341157) (lf 127007486189767) (lf 110621361578709332567834702) (lf 3424633)) (node (lf 385059) (lf 6375989263) (lf 2072701) (lf 12214255646))) (node (node (node (lf 7305658333200028598407) (lf 125356540198966) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1499191) (lf 6376087583) (lf 3260715)) (node (node (lf 14429905047) (lf 15772467302) (lf 14429905047) (lf 14429905047)) (lf 1144019321196298414) (lf 136904835899593) (lf 3473751)) (node (lf 8412526040113556504708) (lf 1477220814650114056) (lf 62129856946225) (lf 3383707)) (node (lf 7315267629) (lf 5436448785) (lf 141304358756543) (lf 12080021539))) (node (node (node (lf 900812293645844612) (lf 15435874371) (lf 900812293645844612) (lf 900812293645844612)) (lf 66524279136309) (lf 139652943790286) (lf 3424567)) (node (node (lf 32437673631771) (lf 138555109113976) (lf 32437673631771) (lf 32437673631771)) (lf 46734412161093) (lf 1007723) (lf 3342691)) (node (lf 127005875314855) (lf 12175328519692063703106) (lf 1007667) (lf 14227767312)) (node (lf 4228243495) (lf 1744981) (lf 3187075) (lf 15435874339))))) (node (node (node (node (node (lf 155655) (lf 1925283) (lf 155655) (lf 155655)) (lf 91277957943850287122137102) (lf 1531270608053633044) (lf 3293443)) (node (node (lf 13691617421) (lf 16107044931) (lf 13691617421) (lf 13691617421)) (lf 1531963) (lf 23623090256) (lf 3227961)) (node (lf 14631002258) (lf 55531042086981) (lf 62129722662989) (lf 3506533)) (node (lf 6715398561535624495238) (lf 1695939) (lf 2072825) (lf 1925136))) (node (node (node (lf 4630585349) (lf 125355600674856) (lf 4630585349) (lf 4630585349)) (lf 16174686383) (lf 122060287959190) (lf 3227925)) (node (node (lf 46732801122323) (lf 138551887888456) (lf 46732801122323) (lf 46732801122323)) (lf 11658617006051033448476) (lf 61029808136231) (lf 3342661)) (node (lf 319523) (lf 47834058006599) (lf 9298240007368015970476) (lf 3408241)) (node (lf 97318121824421) (lf 14832738501) (lf 17249018089) (lf 15435874332))) (node (node (node (lf 2617434119) (lf 12080472116) (lf 2617434119) (lf 2617434119)) (lf 33538930286613) (lf 14967070875) (lf 3211559)) (node (node (lf 47832446984211) (lf 136353804124246) (lf 47832446984211) (lf 47832446984211)) (lf 11732696719070832541742) (lf 128108608659657) (lf 3178833)) (node (lf 99517413531813) (lf 127008023044231) (lf 132507192058031) (lf 3187075)) (node (lf 1532077) (lf 14966972615) (lf 1711436586065690684) (lf 14362001438))) (node (node (node (lf 40133315338245) (lf 136351656640566) (lf 40133315338245) (lf 40133315338245)) (lf 34638307581975) (lf 6375989279) (lf 3522863)) (node (node (lf 14563860629) (lf 16107044971) (lf 14563860629) (lf 14563860629)) (lf 2105533) (lf 132506789159081) (lf 3211615)) (node (lf 30239321546759) (lf 119310502125705) (lf 1657386792661942320) (lf 3539327)) (node (lf 11879686309) (lf 101553901283135817486237712) (lf 1153061708313116862) (lf 1597475)))) (node (node (node (node (lf 1204357) (lf 16644333688) (lf 1204357) (lf 1204357)) (lf 16040452263) (lf 1761367) (lf 3449251)) (node (node (lf 10035389090457605734408) (lf 16912449603) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 4228341787) (lf 1876069) (lf 3244349)) (node (lf 1279055281468424212) (lf 97926681115943859833552900) (lf 68726792429645) (lf 3424615)) (node (lf 1384489) (lf 1925339) (lf 2072805) (lf 17046683664))) (node (node (node (lf 4630683653) (lf 131952670539816) (lf 4630683653) (lf 4630683653)) (lf 16174686377) (lf 14564384981) (lf 3326231)) (node (node (lf 46732801122309) (lf 126458065109076) (lf 46732801122309) (lf 46732801122309)) (lf 12685058221) (lf 1612349146650951718) (lf 3375433)) (node (lf 1368227) (lf 47833655336967) (lf 62129856897103) (lf 3359091)) (node (lf 792726454291169416) (lf 15906480269) (lf 8523849851) (lf 16643981340))) (node (node (node (lf 10134560903) (lf 138550545711156) (lf 10134560903) (lf 10134560903)) (lf 11363446580124630417428) (lf 121510666338508) (lf 3375401)) (node (node (lf 47832446984199) (lf 15301697636) (lf 47832446984199) (lf 47832446984199)) (lf 12819325111) (lf 132506789404841) (lf 3424597)) (node (lf 125906229469349) (lf 1646665) (lf 140203773452463) (lf 3391869)) (node (lf 1925295) (lf 5436465225) (lf 1720444884832075870) (lf 1925150))) (node (node (node (lf 11342520455) (lf 13423370312) (lf 11342520455) (lf 11342520455)) (lf 11437260579666835849238) (lf 69825364418639) (lf 3391797)) (node (node (lf 1220745) (lf 16912449643) (lf 1220745) (lf 1220745)) (lf 565315) (lf 9150634525732254580904) (lf 3440993)) (node (lf 56628540137479) (lf 7969930299079227113608) (lf 9445818464107210014928) (lf 1335312)) (node (lf 15906218149) (lf 131955422773452) (lf 141304358969585) (lf 13423108168)))) (node (node (node (node (lf 1335431) (lf 17046986878) (lf 1335431) (lf 1335431)) (lf 26941189333009) (lf 1540282755446358038) (lf 3383707)) (node (node (lf 3422740499) (lf 116561655005256) (lf 3422740499) (lf 3422740499)) (lf 1548349) (lf 59930162274341) (lf 3244351)) (node (lf 52228882915351) (lf 117111478853765) (lf 110016824881924623630434348) (lf 3178861)) (node (lf 31339370061861) (lf 7315529805) (lf 1876149) (lf 11274616860))) (node (node (node (lf 13221568645) (lf 100067638165556) (lf 13221568645) (lf 13221568645)) (lf 3557187603) (lf 14564368585) (lf 3490077)) (node (node (lf 14295408787) (lf 136353669906516) (lf 14295408787) (lf 14295408787)) (lf 1564735) (lf 131407143297191) (lf 3490121)) (node (lf 29139809902597) (lf 98530627489893313900199942) (lf 69826438291535) (lf 3252619)) (node (lf 1044931881915957384) (lf 6375989319) (lf 8523833403) (lf 1335326))) (node (node (node (lf 11208417415) (lf 109963377180726) (lf 11208417415) (lf 11208417415)) (lf 12685058197) (lf 1826911) (lf 3162411)) (node (node (lf 14429642899) (lf 138553766936676) (lf 14429642899) (lf 14429642899)) (lf 17114325167) (lf 136905372803301) (lf 3359063)) (node (lf 125906229436549) (lf 44535120437257) (lf 9372022478413690945710) (lf 3506557)) (node (lf 1417261) (lf 5436448841) (lf 14093884496544365527102) (lf 17046683678))) (node (node (node (lf 13490004101) (lf 14362894422) (lf 13490004101) (lf 13490004101)) (lf 12752183446) (lf 140202699612375) (lf 3522869)) (node (node (lf 118757323341960) (lf 136355548954736) (lf 118757323341960) (lf 118757323341960)) (lf 1614019) (lf 893035) (lf 3539297)) (node (lf 100617059377319) (lf 647245) (lf 9445818463007429755056) (lf 548880)) (node (lf 3288719399) (lf 6107619411) (lf 17249050865) (lf 14362632278)))) (node (node (node (node (lf 873787397950718084) (lf 13087604776) (lf 873787397950718084) (lf 873787397950718084)) (lf 62125695639569) (lf 119311441649815) (lf 3178765)) (node (node (lf 84672462880915) (lf 13422649416) (lf 84672462880915) (lf 84672462880915)) (lf 33538661785629) (lf 1603340847750348836) (lf 3547567)) (node (lf 10551960982613777399822) (lf 8412634141899923931268) (lf 139104396091597) (lf 3285391)) (node (lf 10920688686960707141640) (lf 7315496973) (lf 25233924152) (lf 13422362652))) (node (node (node (lf 1105927) (lf 116560312827956) (lf 1105927) (lf 1105927)) (lf 1482805) (lf 6376087635) (lf 3178789)) (node (node (lf 954862087049461892) (lf 126458199326806) (lf 954862087049461892) (lf 954862087049461892)) (lf 34638307647519) (lf 1071984270166769830) (lf 3244363)) (node (lf 55528894275589) (lf 127008023060679) (lf 110620845065368920025317422) (lf 3449251)) (node (lf 483375) (lf 100949364644900102929432590) (lf 68727732019261) (lf 548894))) (node (node (node (lf 1122313) (lf 126456051843126) (lf 1122313) (lf 1122313)) (lf 34638441930803) (lf 6376054863) (lf 3309867)) (node (node (lf 118209782145171) (lf 131956831289446) (lf 118209782145171) (lf 118209782145171)) (lf 1564861) (lf 136904835899561) (lf 3490135)) (node (lf 1368103) (lf 1477224663142154248) (lf 62129722499121) (lf 3408255)) (node (lf 4094009381) (lf 7583965257) (lf 140203773386943) (lf 12080930868))) (node (node (node (lf 15944059559941) (lf 15436636262) (lf 15944059559941) (lf 15944059559941)) (lf 66524279136297) (lf 23623090256) (lf 3473719)) (node (node (lf 50029859676187) (lf 139654620758136) (lf 50029859676187) (lf 50029859676187)) (lf 55530505183301) (lf 1941739) (lf 3375461)) (node (lf 127004935774343) (lf 1695949) (lf 811091) (lf 14362001424)) (node (lf 3154436111) (lf 46734814781461) (lf 3195139) (lf 15436374118))))) (node (node (node (node (node (lf 286727) (lf 16107044899) (lf 286727) (lf 286727)) (lf 11879702695) (lf 1531270608053633044) (lf 3326211)) (node (node (lf 25840603766799) (lf 16107724912) (lf 25840603766799) (lf 25840603766799)) (lf 4228358203) (lf 2883664) (lf 3309881)) (node (lf 14631256219) (lf 55531042021381) (lf 62129722662957) (lf 3539301)) (node (lf 8486285992611741450374) (lf 1794255) (lf 2040037) (lf 16107044880))) (node (node (node (lf 2483134469) (lf 126455112319016) (lf 2483134469) (lf 2483134469)) (lf 11879686313) (lf 118761685827734) (lf 3326229)) (node (node (lf 29139004465157) (lf 139651399532616) (lf 29139004465157) (lf 29139004465157)) (lf 11658900734477227884572) (lf 1612349146651181126) (lf 3211591)) (node (lf 417827) (lf 56630151028807) (lf 9298226494919463764140) (lf 3441009)) (node (lf 128104447402149) (lf 15906480325) (lf 16712016089) (lf 876572))) (node (node (node (lf 4764917767) (lf 15772057652) (lf 4764917767) (lf 4764917767)) (lf 33538661720085) (lf 122060556427418) (lf 3227943)) (node (node (lf 30238650327047) (lf 138552827412566) (lf 30238650327047) (lf 30238650327047)) (lf 11732696719070832541726) (lf 128108608659625) (lf 3293521)) (node (lf 95119098552453) (lf 7896134315035445444742) (lf 140203907735759) (lf 3219847)) (node (lf 1925293) (lf 16040714439) (lf 208915598770236) (lf 15301640222))) (node (node (node (lf 40134925950981) (lf 138550679928886) (lf 40134925950981) (lf 40134925950981)) (lf 11437260579666835947558) (lf 8523603999) (lf 3178801)) (node (node (lf 1237129) (lf 16108052592) (lf 1237129) (lf 1237129)) (lf 2105521) (lf 136904835670185) (lf 3318163)) (node (lf 56628540153895) (lf 128106595147913) (lf 1657386792527724592) (lf 229392)) (node (lf 11879686285) (lf 132505178595529) (lf 140203706269886) (lf 1335363)))) (node (node (node (node (lf 1335429) (lf 16912449571) (lf 1335429) (lf 1335429)) (lf 16040583343) (lf 47834326425623) (lf 3482023)) (node (node (lf 1543675923) (lf 16913031292) (lf 1543675923) (lf 1543675923)) (lf 8254906427) (lf 59930162520133) (lf 3277117)) (node (lf 1279055281468424204) (lf 117111747322053) (lf 68726792429613) (lf 3457383)) (node (lf 26940786663461) (lf 1053962173398220994) (lf 2072789) (lf 245788))) (node (node (node (lf 4630814725) (lf 136350717116456) (lf 4630814725) (lf 4630814725)) (lf 1080961229026328744) (lf 136903762043081) (lf 3293467)) (node (node (lf 10182836931262867980292) (lf 14227955796) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 16980091061) (lf 131407277777095) (lf 3408201)) (node (lf 1351717) (lf 56629748359175) (lf 62129856897071) (lf 3391859)) (node (lf 1044931881915957412) (lf 5436465223) (lf 8389615707) (lf 16912449564))) (node (node (node (lf 11208302727) (lf 139650057355316) (lf 11208302727) (lf 11208302727)) (lf 11363464594523139899412) (lf 138553297944788) (lf 3408169)) (node (node (lf 10256632915856606773254) (lf 15772450916) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 17114325179) (lf 136904835915977) (lf 3473749)) (node (lf 125905424130181) (lf 44535120453701) (lf 9372026984762366017742) (lf 3416479)) (node (lf 1532067) (lf 62127843434569) (lf 1720444884832075838) (lf 16107044894))) (node (node (node (lf 13490004103) (lf 14227767363) (lf 13490004103) (lf 13490004103)) (lf 11437260579116744491030) (lf 52232641437727) (lf 3424565)) (node (node (lf 1777813) (lf 16913358972) (lf 1777813) (lf 1777813)) (lf 581699) (lf 9150666052579047833768) (lf 3473761)) (node (lf 88858040197222780681601030) (lf 8560262138234951729288) (lf 9445818464107210014896) (lf 11274616848)) (node (lf 15906218125) (lf 5839167571) (lf 17249067257) (lf 14227767331)))) (node (node (node (node (lf 1597575) (lf 98967321215016) (lf 1597575) (lf 1597575)) (lf 62125695688745) (lf 1540278906820018198) (lf 3522823)) (node (node (lf 10134659219) (lf 117661166649416) (lf 10134659219) (lf 10134659219)) (lf 33539064504349) (lf 1603340847750594628) (lf 3277119)) (node (lf 52231030431771) (lf 125907571875973) (lf 139104396091621) (lf 3309933)) (node (lf 26940786647049) (lf 5436448781) (lf 1745077) (lf 12080021532))) (node (node (node (lf 13221666949) (lf 12080144436) (lf 13221666949) (lf 13221666949)) (lf 3959873587) (lf 16711885013) (lf 3522845)) (node (node (lf 12147925125) (lf 138552693194836) (lf 12147925125) (lf 12147925125)) (lf 34638576148511) (lf 130857454854342) (lf 3539273)) (node (lf 55528894308389) (lf 98531217785703672605851654) (lf 69826438291503) (lf 3375481)) (node (lf 1044931881915941000) (lf 7449731143) (lf 8255135803) (lf 11274616862))) (node (node (node (lf 13355901063) (lf 116560447045686) (lf 13355901063) (lf 13355901063)) (lf 12148056213) (lf 6376087639) (lf 3195179)) (node (node (lf 12282159239) (lf 139653278580836) (lf 12282159239) (lf 12282159239)) (lf 140200551866551) (lf 132506789388489) (lf 3408215)) (node (lf 6641602578041397330052) (lf 1477224663142154308) (lf 1974385) (lf 3539325)) (node (lf 3288703013) (lf 62127843418185) (lf 141304358887647) (lf 11274616867))) (node (node (node (lf 110512261111941) (lf 15301640259) (lf 110512261111941) (lf 110512261111941)) (lf 12282282134) (lf 140202699579599) (lf 3359031)) (node (node (lf 1269787) (lf 138554572243056) (lf 1269787) (lf 1269787)) (lf 1630403) (lf 909419) (lf 3228003)) (node (lf 127005338443943) (lf 745549) (lf 1007715) (lf 1597456)) (node (lf 4228259887) (lf 5839151123) (lf 17249018097) (lf 15301640227)))) (node (node (node (node (lf 1089541) (lf 109962437656616) (lf 1089541) (lf 1089541)) (lf 11215841098488869093392) (lf 122609976533143) (lf 3326221)) (node (node (lf 1220629) (lf 15772221512) (lf 1220629) (lf 1220629)) (lf 68723570810925) (lf 1062977070777794724) (lf 3178821)) (node (lf 10551960982613777367054) (lf 8412670170696942895236) (lf 139104396091565) (lf 3309935)) (node (lf 10920724715757726105608) (lf 14027432133) (lf 25233924152) (lf 14227767324))) (node (node (node (lf 1543577607) (lf 117659824472116) (lf 1543577607) (lf 1543577607)) (lf 33538661834773) (lf 8255168603) (lf 3227941)) (node (node (lf 1237015) (lf 14362173526) (lf 1237015) (lf 1237015)) (lf 69823216672815) (lf 130857387475110) (lf 3293515)) (node (lf 88253503491431971867082756) (lf 118210990497927) (lf 110621361578709332567638062) (lf 3473785)) (node (lf 10994736881380318609442) (lf 14027448519) (lf 208915598884972) (lf 1597470))) (node (node (node (lf 22541129293831) (lf 12214689846) (lf 22541129293831) (lf 22541129293831)) (lf 34638441930791) (lf 8523604055) (lf 3326251)) (node (node (lf 118209782145159) (lf 136354877866086) (lf 118209782145159) (lf 118209782145159)) (lf 1564849) (lf 128108474212521) (lf 3391835)) (node (lf 30239724216359) (lf 1477224663142137864) (lf 1657386792662171728) (lf 3441023)) (node (lf 7315234853) (lf 5436416017) (lf 140754603065566) (lf 12214255651))) (node (node (node (lf 24740957921293) (lf 1925187) (lf 24740957921293) (lf 24740957921293)) (lf 66524279119913) (lf 23623090256) (lf 3506487)) (node (node (lf 10404224882845128286226) (lf 139654889193596) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 55531042054213) (lf 1958123) (lf 3391845)) (node (lf 100617059360903) (lf 1679555) (lf 811059) (lf 15301640208)) (node (lf 7449468967) (lf 186922681647172) (lf 3227907) (lf 876579))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16107462768) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 16040468655) (lf 186922681532436) (lf 3350935)) (node (node (lf 43432789811215) (lf 16643981379) (lf 43432789811215) (lf 43432789811215)) (lf 4094124083) (lf 6913040483) (lf 3326265)) (node (lf 33537051025429) (lf 97926090784102505085681668) (lf 68727060930637) (lf 3359079)) (node (lf 8486322021408760414342) (lf 1925327) (lf 2040021) (lf 16643981328))) (node (node (node (lf 4630618117) (lf 11275165736) (lf 4630618117) (lf 4630618117)) (lf 132503030833321) (lf 122060220711062) (lf 3211543)) (node (node (lf 46731190509573) (lf 117661971955796) (lf 46731190509573) (lf 46731190509573)) (lf 12685107381) (lf 1612349146651181094) (lf 3227975)) (node (lf 811043) (lf 43435608825863) (lf 1957999) (lf 3457393)) (node (lf 128104984289447) (lf 15906611405) (lf 141303956185305) (lf 1925148))) (node (node (node (lf 4765048839) (lf 131953475846196) (lf 4765048839) (lf 4765048839)) (lf 11363464596172608782372) (lf 139103053766869) (lf 3309863)) (node (node (lf 47830836371463) (lf 139652339056726) (lf 47830836371463) (lf 47830836371463)) (lf 11732696719070832476190) (lf 136905372803303) (lf 3375445)) (node (lf 125905692598437) (lf 8486430125394151096454) (lf 140203907735727) (lf 3342715)) (node (lf 1433763) (lf 16040845519) (lf 1153060608667254972) (lf 15435874334))) (node (node (node (lf 40134926016521) (lf 139650191573046) (lf 40134926016521) (lf 40134926016521)) (lf 11437260579666835947542) (lf 69825364451415) (lf 3326259)) (node (node (lf 1777815) (lf 16643981419) (lf 1777815) (lf 1777815)) (lf 140750240579760) (lf 9150666052579048063176) (lf 3375457)) (node (lf 56627600613383) (lf 119310502109321) (lf 132507191877809) (lf 245776)) (node (lf 15906250925) (lf 132505178579145) (lf 141304359002353) (lf 1597603)))) (node (node (node (node (lf 1597573) (lf 16912769148) (lf 1597573) (lf 1597573)) (lf 16040452239) (lf 52232641372183) (lf 3514795)) (node (node (lf 1812111379) (lf 17046683715) (lf 1812111379) (lf 1812111379)) (lf 94905178124558541550665754) (lf 59930162520101) (lf 3326269)) (node (lf 1279055281468375052) (lf 125907840344261) (lf 68726792233005) (lf 3506535)) (node (lf 22542605918217) (lf 1679437) (lf 2072757) (lf 286748))) (node (node (node (lf 10000343173) (lf 138549740404776) (lf 10000343173) (lf 10000343173)) (lf 3691421747) (lf 14564384969) (lf 3326235)) (node (node (lf 10182981046450943836164) (lf 15772319828) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 16980091053) (lf 131407277777063) (lf 3424585)) (node (lf 29140078370853) (lf 56630687948871) (lf 69826572574799) (lf 3506547)) (node (lf 8560081976655523119240) (lf 6376005711) (lf 8389615675) (lf 17046683676))) (node (node (node (lf 13355786375) (lf 12214362166) (lf 13355786375) (lf 13355786375)) (lf 11363464596172608667668) (lf 138553297944780) (lf 3457321)) (node (node (lf 10256777031044682629126) (lf 131956697071716) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 12819292335) (lf 136904835915945) (lf 3490133)) (node (lf 99517413499013) (lf 40136939708425) (lf 8855513644349823500462) (lf 3441021)) (node (lf 1925307) (lf 7583965263) (lf 1720444884831944766) (lf 16643981342))) (node (node (node (lf 110512261111943) (lf 14228676692) (lf 110512261111943) (lf 110512261111943)) (lf 104465886920854) (lf 69825364418591) (lf 3473717)) (node (node (lf 14563844233) (lf 17046683755) (lf 14563844233) (lf 14563844233)) (lf 680003) (lf 9150666052578913616040) (lf 3490145)) (node (lf 88859811084653856798556166) (lf 8560262142083443769480) (lf 9445818464107209818288) (lf 12080021520)) (node (lf 8707709976289488437388) (lf 6107603027) (lf 17249067249) (lf 14228414548)))) (node (node (node (node (lf 1335443) (lf 100066832859176) (lf 1335443) (lf 1335443)) (lf 26941055115281) (lf 1540282755446259734) (lf 3178761)) (node (node (lf 10403094675) (lf 125357748158536) (lf 10403094675) (lf 10403094675)) (lf 68723570860085) (lf 1603340847750594596) (lf 3326271)) (node (lf 52231030431767) (lf 117111747289221) (lf 132507057823949) (lf 3342701)) (node (lf 31338833158153) (lf 7315497029) (lf 2039929) (lf 12214255644))) (node (node (node (lf 13221798021) (lf 13087703092) (lf 13221798021) (lf 13221798021)) (lf 3691405331) (lf 16711885001) (lf 3359007)) (node (node (lf 14295408773) (lf 139652204838996) (lf 14295408773) (lf 14295408773)) (lf 69823216705591) (lf 130857454854310) (lf 3162443)) (node (lf 55528088969221) (lf 118211393167559) (lf 69826438094895) (lf 3408249)) (node (lf 385069) (lf 7449862223) (lf 114248139091603012690067514) (lf 12080021534))) (node (node (node (lf 13356032135) (lf 117659958689846) (lf 13356032135) (lf 13356032135)) (lf 103366241058964) (lf 8523604059) (lf 3244331)) (node (node (lf 14429642887) (lf 15435915366) (lf 14429642887) (lf 14429642887)) (lf 140200551833775) (lf 132506789388457) (lf 3424599)) (node (lf 8412490009117514285188) (lf 12101424440460528091144) (lf 62129856946257) (lf 3359103)) (node (lf 4094042157) (lf 7583965261) (lf 141304358887615) (lf 11275624488))) (node (node (node (lf 13490266249) (lf 15302418532) (lf 13490266249) (lf 13490266249)) (lf 31339772813353) (lf 122610177982670) (lf 3408183)) (node (node (lf 17044376608787) (lf 139654083887216) (lf 17044376608787) (lf 17044376608787)) (lf 1613893) (lf 876643) (lf 3309923)) (node (lf 100616656707719) (lf 745551) (lf 1007699) (lf 13422362640)) (node (lf 7449485359) (lf 6107586579) (lf 3162371) (lf 15302156388)))) (node (node (node (node (lf 1409359877) (lf 116559507521576) (lf 1409359877) (lf 1409359877)) (lf 11216124826914795126800) (lf 122060287959238) (lf 3522833)) (node (node (lf 29139004465171) (lf 131954818023496) (lf 29139004465171) (lf 29139004465171)) (lf 68723570810909) (lf 1892455) (lf 3227973)) (node (lf 1335331) (lf 8412670172895966150788) (lf 132507057627309) (lf 3342703)) (node (lf 10920724719606218145800) (lf 14832771277) (lf 25233924152) (lf 14362001436))) (node (node (node (lf 4764803079) (lf 125356405981236) (lf 4764803079) (lf 4764803079)) (lf 29140480991253) (lf 12765696389844703002650) (lf 3309861)) (node (node (lf 30238650327059) (lf 15772336214) (lf 30238650327059) (lf 30238650327059)) (lf 69823216672799) (lf 132506789404901) (lf 3342667)) (node (lf 88255274378863047984037892) (lf 127007083520135) (lf 110621361574202983892762670) (lf 3506553)) (node (lf 1433773) (lf 14966989007) (lf 1711436586065690684) (lf 13422362654))) (node (node (node (lf 40133315338247) (lf 15772074038) (lf 40133315338247) (lf 40133315338247)) (lf 31339772698647) (lf 6376054815) (lf 3440943)) (node (node (lf 963870385950048390) (lf 138553901154406) (lf 963870385950048390) (lf 963870385950048390)) (lf 2105535) (lf 136905372803273) (lf 3440987)) (node (lf 25841275035655) (lf 128106595147973) (lf 1657386792662171696) (lf 3473791)) (node (lf 7315365933) (lf 62127843385361) (lf 140754603065534) (lf 12215148598))) (node (node (node (lf 42333143965709) (lf 1597547) (lf 42333143965709) (lf 42333143965709)) (lf 1405154423445291048) (lf 2883678) (lf 3522871)) (node (lf 10404369013426501148690) (lf 46734143692805) (lf 1941613) (lf 3424613)) (node (lf 127005875364007) (lf 1794253) (lf 679987) (lf 15435874320)) (node (lf 4228243471) (lf 1531270608053633044) (lf 3252619) (lf 1925155))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x10422dbc4f90b6d 0x116c20848ff8652 0x16ac2e74901865e 0x104a482c2bf1207) (w 0x15dc1fe490787da 0x1d3c36689098b7a 0x1bfc380860b0c1a 0x183628082fd0936)) (q (w 0x242e16682d303a1 0x1bf2486c5770b9d 0x11d420f490f8e9a 0x244e3ac86d29223) (w 0x2456254857d04d1 0x241248bc7590ce9 0x1d343a5491988ca 0x16f448ec6e91237))) (q (q (w 0x142c490c47f123f 0xaf40ae82649247 0x18ec32b813f037a 0x17dc2fe85f90bfe) (w 0x25c0804925800e 0x173c2bc82668203 0x183c3ae867d124f 0x24a636b86db0c16)) (q (w 0x99a495c57f0825 0x24be064892d845e 0x1d5a498c3ed0801 0x24d63a489338eb2) (w 0x1c8a49bc5c10b9e 0x15742de89399236 0x16242c788f89277 0x24fe24384a4927b)))) (q (q (q (w 0x250621a84371125 0x250445084331165 0x1d5c3ac87349287 0x1b1a4a3c59d128b) (w 0x18c24a4c6d30eb2 0x23f24a5c66d0e76 0x1ae24a6c5ed0be2 0x1d64373494f8e8a)) (q (w 0x120c4a9c75712a3 0x184c395858092ab 0x255e39d866c8e57 0x23ea4acc33d00b1) (w 0x256e4a688f90bd2 0x1b6638687290db1 0x214c4aec4e50b51 0x15ec24c495f90c6))) (q (q (w 0x257e4af881692c3 0x1ba44b1c74d0d91 0xfb423e83ff12cb 0x25464a886d287ff) (w 0x9e4125496788fa 0x43c4a5824c92d3 0x25ae4a884109297 0x1bba4b6c33b0971)) (q (w 0x25c6240896f8de2 0x10924b9c6e90901 0x1cec36549758676 0x25e62bb85ca92ef) (w 0x101c4bdc96508f9 0x25fe19e842092fb 0x1e72313c6270199 0x7424c0c7950172))))) (q (q (q (q (w 0x10dc4244983844a 0x242c45b49859072 0x9924c3c7ef115e 0x9920ffc1ff03f6) (w 0x8bc4b449898cea 0x224c05c883892d3 0x26363ac87209317 0x160c425498f8e0e)) (q (w 0x2e445949918b12 0x183c31949939092 0x160c2c688b28c67 0x211c05c88b0932b) (w 0x1674307873e932f 0x1b9435e46ef8dde 0x26660de83790cb6 0x266e2c785831091))) (q (q (w 0x20e24cec17704e9 0xb9a4cfc8a10b12 0xcf400d49a18456 0x269615982729347) (w 0x19760de86070cb9 0x10124d3c0c90f2d 0xcf421249a9921a 0x19ac3a687369357)) (q (w 0x25a44d7c59d135b 0x15f424c49b184f2 0xdb41ce836e9367 0x18ae303862a936b) (w 0x6a4dbc74d0cd5 0x19c2444c80b1112 0x92c4dcc6cf0de2 0x10dc46149bb8806)))) (q (q (q (w 0x10c444a49bd885e 0x1b324dec9bd1142 0x100c4dfc7010e52 0x12124e1c4991383) (w 0x110c23c49c592ca 0xb5616a81d0938f 0x9344e4c57f0809 0x27164e284069397)) (q (w 0x268a4e6c6f10d9d 0x8ac0da49a385ea 0x4a409581b0939f 0x274e39d873893a3) (w 0x1c1a4eac9630e6d 0x276637d89d78eb2 0x12a24edc5b10b9d 0xb7c13949dd93b2))) (q (q (w 0x196e32d81bc93bf 0x158c4c6c98d0ead 0x26342e649e18ba2 0x13440bd81b293c7) (w 0x279e1e2855293cb 0x6d24f4c9d50b31 0x104a4f5c2250286 0x1ef400d49ed921a)) (q (w 0x35c06987bd8f66 0x9d43ef49ef8f86 0x7ac2b649f18256 0x6ca4f9c4e3036a) (w 0x22524fac4e30456 0x1d3a4fbc3410672 0x1cec3a7495792ae 0x27ee4ab85c093f3)))))) (q (q (q (q (q (w 0x5e442b89190f85 0x24de2d5893693fb 0x3ca4ffc5ed116d 0x1e72500c0bd013a) (w 0x27ec1234a03853e 0x15fc12449fb853e 0xde44a78718940b 0x1b5a504c53b140f)) (q (w 0x28363ae8a0b8e76 0x1bac507c73b0d5d 0x120c509c35b1423 0x1d7439d8678942b) (w 0x285e39985fc8cf3 0x1aea50cc0070cae 0x285e1bc8007142e 0x170248fc91f08f5))) (q (q (w 0x28762428a1b923a 0x1aea50fc22f048d 0x15d424b4a218e66 0x289622e84109447) (w 0x289e364874d0d59 0x8bc1324a2986aa 0x28b609a84989457 0x1812517c9530b9d)) (q (w 0x1d0c35b46058c0e 0x1252303c3790c36 0x1b2437e83fd0af6 0x11944aa461b8c12) (w 0x155c2e546fd9232 0x1d243ae847b0b7a 0x1b5c309860b0dce 0x1b6a4aac4110da6)))) (q (q (q (w 0x19f633e8a318de2 0x16f2519c1350331 0x2a42004a358b56 0x28e6096824a946f) (w 0x11fa51dc91d0909 0x259423f496b92d6 0x21642808860947b 0x29061f68410947f)) (q (w 0x15aa50dca1b08fd 0x11fa521c57103ce 0x19f420b4a4592a2 0x15ac5218524948f) (w 0x19f633e82689487 0x120a524c6f10d65 0xcec4294a4b87c2 0x293e17e83fc949b))) (q (q (w 0x101c528c9770e9d 0x17042bb840094a7 0x183c3a786cf14ab 0x19b633686710c16) (w 0x17f62ff85fd000d 0x10022ffc6131311 0x1d3c2bf860b0d96 0x182e33685c10492)) (q (w 0xd5e2038a2706ad 0xfb420089491449 0x82410282e68c27 0x92c2bf84009313) (w 0x29661e4856a94af 0x15b42b883a10a49 0x225c280889e94b7 0x20e417e883e94bb))))) (q (q (q (q (w 0x298632e871e94bf 0x298e42c82fd10a5 0x1dba532c3970b79 0x18443284a6787ba) (w 0x19fe308867e8ca3 0x211a534c17503a1 0x29ae41f85010bea 0xd6a536c2b30b99)) (q (w 0x18443394a6f87b6 0xc1417f88968c23 0x286650c81bc8ce7 0xf6c30486ad06a9) (w 0x17d42de88470e96 0x29c641c8a6b14be 0x101a539c66d0491 0x23541ed82fd1452))) (q (q (w 0xd52514c8a511ee 0x17b45144a7587b6 0x195c0de4a778bea 0x29e62be82648caf) (w 0x16f453dca510801 0x10042bb85bc94fb 0x15e42bf8a7c94ff 0x2a0e2ba84949503)) (q (w 0x74235dc6bb06f1 0x246c3564a85854e 0x140417e83550b7a 0x1ea43cd8a8787b6) (w 0x15dc2e04a898f42 0x1824364874b07fa 0x1c9e39487269517 0x12142b28a8d8dda)))) (q (q (q (w 0x2a4617e8354951f 0x27241254a9387b6 0x2a563a6866b0d92 0x1dda358c7290d61) (w 0x173a54bc3db07c2 0x17dc0034a998af2 0x1ca432745f78bf2 0x193e33e84148bf3)) (q (w 0x11fa33ec2d10bbd 0x29145124a9b88a6 0xfb45124a9d88ba 0x2a7e1178268944b) (w 0x20e2550c4650f81 0xf6c4604aa387b6 0x183e3078752954b 0x2a9e304874b0b79))) (q (q (w 0x1702554c1350339 0x2ab61248aab8af2 0x1826304866b0e96 0x19ae1a08aa513ed) (w 0x20c24fbc4530845 0x2ab2552c82108ba 0x23d2557c7530ce2 0x28dc3d64ab18bea)) (q (w 0x289436987590d8e 0x2ad63ac864a9567 0x16a2559c3ed1565 0xf0c1a28ab7886e) (w 0x231455988fd0bba 0x12c402b82f50642 0x161c45a89910966 0x10c42d44ab98b06))))))) (q (q (q (q (q (q (w 0x2ae62588ab91577 0x2ac255ec4650fa1 0x1bac2414ab187b6 0x2ac454886af0e76) (w 0x161c45a88a30642 0x2af42c1858511a6 0x2ae419d894d0b06 0x17b455988fc8d5f)) (q (w 0x22d455c86af118a 0xc844c885830b0e 0x2ac606487d28d5f 0x2ae61f68415144a) (w 0x140455ec5f511ed 0x90c2e085c50b56 0x1d643a486c70802 0x2ae61f68ab90da6))) (q (q (w 0x2afe14f80a914e5 0x193c0648a9d0fa5 0xfb4117832102b6 0x1d643a485c08c9f) (w 0x289430986d30486 0x193c55c88d50b56 0x27f2121c5850642 0x16f43a5874d0eb6)) (q (w 0x20842fa88c10a02 0x16ac2c288b904ee 0x2afc3cf464f8d5e 0x90c463864f13fb) (w 0x9b2121c22f0d5e 0xafc06487630cfe 0x22dc22e87c1120a 0x1abc0ad8243114e)))) (q (q (q (w 0x1702121c22f0b0e 0x1d5c3ac87491406 0x16ac2c38465120a 0x193e2c388b70f82) (w 0x1ab42fa8a9311ed 0xbf41fe86c90e9a 0x15dc2d588d5114a 0x17d40548a889527)) (q (w 0x11fa53bc58514ee 0x1d5e3ab87590dce 0x1f32544c4651232 0x1f143df85f5150e) (w 0x16145498a771512 0x90c19d864f0642 0xf6c52642438d5e 0x1ba4512847b10ae))) (q (q (w 0x16f43a5874d0daa 0x11942fa8a3f10c2 0x219c3dc85ab0642 0x1614357824310aa) (w 0x19b412642438b0e 0x291652284168c9f 0x2f406c88c708be 0x29de19087d313be)) (q (w 0x2482522c4651489 0x22e42fa88c10a02 0x11942d58321148a 0x286a522c0d9017a) (w 0x29144ef4a87853e 0x16f2522ca770b0a 0x2a041264a778a02 0xa7c05485010cda))))) (q (q (q (q (w 0x1f142fa878d0f9a 0x1f043da87c5026a 0x161c1218179148a 0x2982121c6af0b0a) (w 0x8042c0853b024e 0x155c14b823d0762 0x172c48184f303be 0x1cbc2de85c108f6)) (q (w 0x1bc43a486e70eba 0x1b5c36d87590e76 0xfb451286130da6 0x16fa309c45d0b56) (w 0x1b8a369c509053a 0x11c62388379129e 0x90a36bc5770821 0x161453842438bda))) (q (q (w 0xc842f6884d0b56 0x161c41d46db8b12 0xcec2c486db0dc7 0x29da36dc2430d5e) (w 0x11744aa494f8ea6 0x17d442688470b56 0x20f441d83ed0bda 0x1b6c12186af0642)) (q (w 0x117c3e942438b0e 0x1bf43e146db88ba 0x29161558a8492ab 0x90a530c0c90f81) (w 0x2a4445c42438b12 0x1b5451289bd0cd6 0x17043a5874d0d5a 0x28a2335c3210b56)))) (q (q (q (w 0x19ac42687af0152 0x16ac48f466b8642 0x22c422e83db0a02 0x229c44988a9116e) (w 0x21341f68a9c8e97 0x1e7a48fc29f107a 0x247c3ca87af0c26 0x1774521874b0cd6)) (q (w 0xe1c1bd83c3077a 0x16142188437068a 0x127c2c485870b52 0x15c17a83210b2e) (w 0x1abc2dc84b30962 0x26342af42438486 0x19440cc466b8b96 0x19d43ac86fa8d5f))) (q (q (w 0x1d2e2be84968ceb 0x29442e0491f8496 0x28a614f80a91262 0x290e2b883a10ad9) (w 0x12924f1c9e30abd 0x2a0620a8a718af6 0x2662542c5290b95 0x1d72544c0f901f6)) (q (w 0x152c0e84a938e76 0x289e513835c9573 0x1092560c9f90dfd 0x25242004ac381b6) (w 0x29ec2e04ac5920e 0x15402b827494f7 0x2b260968256958f 0x2662565c3c50aa1)))))) (q (q (q (q (q (w 0x12a2566c5330a6a 0x1cec3924acf8af6 0x2b4e385855f15a3 0x129a56ac2090309) (w 0x2b1c56a4ad395a6 0x364212827504e6 0x24c44a4841495ab 0x241256bc3ed0652)) (q (w 0xa7c4e54ad988de 0x15d425249cb8152 0x101452885c295b7 0x1bfe39d86fe95bb) (w 0x4c42e18ac1092d 0x137c4724adf8a1a 0x26fc24a4ae1913a 0x2a4e549870a95c7))) (q (q (w 0x2b7a386c7290e19 0x3644f84adf8542 0x1c1a56acad513e3 0x137c4584707956a) (w 0x9dc4264ab59126 0x9dc4324ae590ce 0x20fa573c5831322 0x2a22574c85904ee)) (q (w 0x1d842e84aeb810a 0x2bbe28085be95db 0x12f2578c94907f9 0x9c2579c5270642) (w 0x12be16885df095e 0x2bd6366866f1395 0x36421284b104e9 0x2bde05e82748963)))) (q (q (q (w 0x16a257cc7290e01 0x19c41264afb898e 0x1b3c51686f10afa 0x2a439483fd0e02) (w 0x1c0609a82fd15ea 0x1ce257ec17f04e1 0x2bfe2e089f993f2 0x2c0e2d58b018b32)) (q (w 0x105c582c9130e69 0x2c261948599160f 0x104a585c9450b31 0xfb4586c599160a) (w 0x28365068906961f 0x240a588c2d104e1 0xc412b4b139616 0x2754200402f805e))) (q (q (w 0x1cdc2cc4b158b32 0x22c429488aa962f 0x23a413d885e9633 0x11bc5068ad89637) (w 0x13c25c4a0d8192 0x1bc439f859895b3 0x2c142cc46b38d66 0x16f449c8564960b)) (q (w 0x13b625e84ec9273 0x1a58ec3df06b9 0x1f454446058c0a 0x24e258fc10b021e) (w 0x19c1ae4b218b56 0x2c964fc85989647 0x1f320c0c18104e9 0x612593c8610192))))) (q (q (q (q (w 0x177c13885470a82 0x1044089810a9653 0x1d3439d86d50c62 0xb52318c6c90d96) (w 0x82c13842d585ae 0x9cc10482748d93 0x2cae24384a68d97 0xdba596c3ed1629)) (q (w 0x2b4439c4b2f867e 0x2c00480de8e73 0x56c159826e8017 0x2b261498ac895a3) (w 0x12a2598c2d504e5 0x2cd61948b33890e 0x22c259bc2d104e5 0x174259cc7790436))) (q (q (w 0x1cec3854b3b9526 0x1cee12c89f08e17 0xaa615782a903a1 0x7260df81c90561) (w 0x12f2158c3ed1589 0x183c2e24ac58a4e 0x1a6c31c460f8d9e 0x212413d88328c73)) (q (w 0x9f413b88628d9f 0x1a7a367c6cf167b 0xc24510c3791442 0x1f440648864967f) (w 0x1f1c064885a9683 0x228c17e88d29687 0x2d1e2378902968b 0x61a5a4c2d30bc1)))) (q (q (q (w 0x13f42a941878256 0x153627e854c8aa7 0x153a1a4c2f50691 0xbd41a3454f89fa) (w 0xd1617a8344868f 0xc6a18fc2f3063d 0xbcc18e431b85e6 0x60e0958182863b)) (q (w 0x6120c4c12b0311 0x13f42a841858256 0x148e27d85228aa3 0x55a292c4fb0a49) (w 0x4a40aa41578252 0x566094815882ab 0x2b2a4f3c4fd13cd 0x13cc2894acb89fa))) (q (q (w 0x144627985108a27 0x5c20b6c12302d9 0x48c0b741718246 0x8e6092823882df) (w 0xc22185c2eb0615 0xbb4199430985d6 0xcd617683348667 0x14f209ec1210279)) (q (w 0xbac183453d89ea 0x14fe27a853e860f 0x14ea29cc4f50a71 0x13dc244453b89ea) (w 0x4fe090813e8913 0x27920a0c1210281 0x10b44d549e580de 0x27ce11389f29357)))))))) (q (q (q (q (q (q (q (w 0x2b52566c4f51599 0x4844924ad584b2 0x180e3018006924b 0x1a2fdc5fb000d) (w 0x185402440078c02 0x180632981bc8093 0x6f230ac6550379 0x198410141bd8cb2)) (q (w 0x195632f82028ca7 0x8e2101c6630405 0x1a2414742398cce 0x196635b8378851f) (w 0xde232fc6b906f1 0x1afc1bc46618d7a 0xeee36083ba86f3 0x10fa331c6dd087d))) (q (q (w 0x1b7c21f46678dc2 0x1a2637a8488887f 0x122235bc6f90911 0x1cb42c044898dee) (w 0x1af639885808d73 0x16da2c0c72f0b01 0x1d6431b45b78e8e 0xeee3ac83ba8c6f)) (q (w 0x198a147c74d051d 0x1d3435c46638e9a 0x194e39486528d73 0x18d2333c6f10ccd) (w 0x1a6c30f46358d36 0x12634d80488c3f 0x1802101c69b0405 0x1d0c32c46018e86)))) (q (q (q (w 0x17ee3a285fa8cb3 0x197a30ac7450c29 0x1ccc311465f8e8a 0x18f6399863c8c47) (w 0x1a0a322c7330c89 0x1ccc34f46838e66 0x1a7e39986a68d37 0x1a344c7330d11)) (q (w 0x1c6c0de40078e36 0x18b6372862c837b 0x1b12350c6e50d41 0x1b9430146a78dca) (w 0x198637286608c07 0x190234bc6990d2d 0x1a6431746418d32 0x192634c86488c5f))) (q (q (w 0x189230cc6990c31 0x1a6434746258d32 0x187634c861c8d1f 0x8e2343c6990d0d) (w 0x220400d42398d32 0xe0e1c1801a8d33 0x6a179c2f30035 0x21fc00d46bf8fc6)) (q (w 0xba6174801a8d83 0x6a17ac2f50035 0xe2400d437d86fa 0x1b1640d801a8713) (w 0x6a36ec8770035 0x21bc00d46df90d6 0x1b96446801a8dc3 0x6a378c8910035))))) (q (q (q (q (w 0x21cc00d46f5910a 0x1be6428801a8def 0x6a38dc87b0035 0x1dd400d4729906e) (w 0x6e3cc801a8e5b 0xe3200cc0190719 0x3c1c6472f8fce 0x5600a838c801f)) (q (w 0x1a621c6c8030e5d 0x47c35f46999006 0x1b0640086c08d7f 0x1ada174c7e505d1) (w 0x49c24446b7824e 0x1a2609386888913 0x1b72362c7d70d89 0x1fac36f46dd8fee))) (q (q (w 0x1b863f786e08dbf 0x1bc2372c80f0dc9 0x201c37a46f19026 0x1bde3f986f68deb) (w 0x1c6a37cc7df0df1 0x1f6c394471b8ff6 0x1cb63b5872c8e53 0x1c0200dc7910035)) (q (w 0x4d448f4701853e 0x1cc609a849a8e5f 0x243c09a89b3048d 0x644444733936e) (w 0x1d0e474800f002a 0x1d1606a80d105e5 0x1d1e06a80d11111 0x184437f874b048d)))) (q (q (q (w 0x14042df87550e9e 0x5e425c474b826a 0x1d8c33f82668e9b 0x28dc3188ad68eb3) (w 0xca41f680a9053e 0x6c40f181588c63 0x5ec26889e50ed7 0xafc13c892e8eeb)) (q (w 0x166c4d682488f33 0x26623f1c279045e 0x126427981d9072e 0x15042b647e7892e) (w 0x14a4420481b8996 0xbd41b64837908e 0x1d1606880d50e8a 0x21c08c8aeb0239))) (q (q (w 0x1ce42b24851823a 0x125a39cc3df0b32 0x15d4337886b95f2 0x140409a874b048e) (w 0x10923a5c74b0af2 0x1a74183486f817a 0x125c2ba85bc90e7 0x285a43bc90f1236)) (q (w 0xd7243dc3f107de 0x4b424c487f87b6 0xff404e857b04ae 0x258c4878881880e) (w 0x258c4e48248910b 0x15e4539488d936e 0x59c50c460b8c16 0x115c4ed489182c2)))))) (q (q (q (q (q (w 0xf3c1eb8378923f 0x2796281855c9367 0x11fa50bc1651655 0x13d42af4a7388b2) (w 0x4840cc4aeb89e6 0x26cc2424b4b8246 0x2d3e11b8266969b 0x11fa5a8c5f90e79)) (q (w 0x6ec1644b5388ae 0xb443e942c5858a 0x243420042c98f72 0x1ba437389631266) (w 0x11cc3a14b5588fe 0x2d66246872a96af 0x12a25adcb531699 0x11942e84b5d82ca))) (q (q (w 0xcdc4884b5f857e 0x2d8e2bc826496c3 0x9a25b2c0bd0845 0x17a42f04b6782c6) (w 0x121c29484a496d3 0x2db61eb848496d7 0x1fd25b7c2b90b9d 0x2dc60908127092e)) (q (w 0x12525b9c3fb0d71 0x21d44458b758a02 0x23aa5bbc2eb05e2 0x2de627984f90b7e) (w 0x1a525bdc50110ed 0x2df614282c7037a 0x16f25bfc2d10bc9 0x16bc2e04b8189f2)))) (q (q (q (w 0x113a5c2c2991707 0x7dc2e64b878882 0xbac1fe4b8983ea 0x1c4c2894b8b85de) (w 0x2e225c6c4f30cb2 0x2d8e0fa81f316c6 0x87e10f86010cc9 0x1b0e1f186590d85)) (q (w 0x144a5c7c33b083d 0x18143514b9183b2 0x2e4e175802b060e 0x17725cac4290845) (w 0x13dc24b4b978bce 0x2e6e2f385e09733 0x17bc5cec2d10bc1 0x2e860fa8264973f))) (q (q (w 0x6725c0c4f31701 0x17125d1c1230242 0xc0c30d4ba583ae 0x1142544ba78a16) (w 0x7dc0f98b2a9753 0x2eb62a088de9757 0x125c5d7caf90e79 0x21ea5d8c4870b3e)) (q (w 0x2e2c20084070606 0x2ea60218ba89767 0x25b25dac2b304c9 0x23dc45288e10992) (w 0x2ee614682c6976f 0x12525ddc5410ae1 0x13d42e54bbd890e 0x163c4754bbf89f2))))) (q (q (q (q (w 0x17a42f988f69783 0x23d42f788fc9787 0x15042f14bc39786 0x2f1e19d84b4978b) (w 0x2ea25e4c5410992 0x13cc5cc4bcb890e 0x14340eb85be9733 0x2f3e54185be979b)) (q (w 0x2f325e8c03705e5 0x6725e6c50d1446 0x5436e4bd38052 0x2e925eac00f0032) (w 0x10a44ba4ba583b2 0x2f662328b1297af 0xd745edca490e7d 0x12ee2a084ba97bb))) (q (q (w 0x186a5e8c12917a1 0x12525efc3910726 0x17325f0c4f309ee 0x1c3439e4be38b66) (w 0x29b25f3c59f17cb 0xe4c4844a6d8a4e 0x1c542884be98722 0x1a7c35d4beb8cc2)) (q (w 0x2fbe27f857297db 0x5fe2a1817f096d 0x6400780150ded 0xcec2134543917e) (w 0x2fce2a084b497e3 0x1d0c1f3830d06d5 0x107c21284730096 0x1212186c33d16c2)))) (q (q (q (w 0xfbc1fe4a139426 0x17bc48585e097eb 0x8a448585de97ef 0xc041ac4bf98bde) (w 0x2ff6560849497f7 0x121c50b83b50951 0x15045214bff82ca 0x17bc2a08bf90992)) (q (w 0x300e2148b8e9803 0x1082602c2bd0cb5 0xf2423e4c078642 0x132419d836e9813) (w 0x1d5e3ab89029817 0x30363e08465116d 0x303e3e8846511f9 0x1194608c5ab1435))) (q (q (w 0x30562a085dc9827 0x19fc3884c178bd6 0x118422b86609833 0x118422b86ba9837) (w 0x17fe2ff864a983b 0x159260fc53f0abd 0xf642424c218a02 0x8a411181d09847)) (q (w 0x13f42ee88f0984b 0x22141498a8a984f 0x186e280861a9853 0x16f2615c90f0929) (w 0xc7c1b64c2d8b5a 0x82c0c14c2f936a 0xda2618c4b9096a 0xda2619c36f0066))))))) (q (q (q (q (q (q (w 0xa4c2e24c35863e 0x11fc4b28400986f 0x1774106854e9873 0x149c5954c3b8bc2) (w 0x2cac0c6855e987b 0x108261fc727092e 0x172a620c33d01ba 0x172a4a9c47f12a6)) (q (w 0x151c2ef4c438b56 0x311e1e08550988b 0xf2c1aa83b30905 0xbec28584949893) (w 0x3136190841e9897 0x1c52627c0470665 0x314628883090d42 0x314e38189cd07f9))) (q (q (w 0x129262ac16b04d1 0x14f262bc3b1075a 0x118c2414c598e32 0x317627f85c498b7) (w 0x12d262fc473083d 0x129a630c5410992 0x17042ba85e50a4e 0x1cdc39a891b13ae)) (q (w 0x15dc5804c638b32 0x1bac4e985989603 0x12da633c47f18cb 0xd1a634c4b50486) (w 0x31b62568c6b878a 0x1136228837f0899 0x1cfa228c45f0f69 0x31c623f8c6f92de)))) (q (q (q (w 0x137c639c5f50b51 0x31de1ee848298eb 0x31e629485ab1275 0x19ae29485ab0cd5) (w 0x278e28085ab13c5 0x2b7263dc7270ac5 0x101256ec5750af6 0x15dc4e04c7d939a)) (q (w 0x270656e85c3092a 0x2fe263fc90f162d 0xbf41ac4c818a82 0x321627f849c9907) (w 0x15ca56cc04d15b1 0x3c3624c878a2e 0x4b4308824c9913 0x32361ee876c9917))) (q (q (w 0x1202647c5ab150d 0x324e2e08c91923a 0x254623f89510825 0xf7464acc650905) (w 0x326606c8422992f 0x326e229845f1042 0x323a64ecc6f0905 0xa7c49b4c9f88ca)) (q (w 0x1ed464d8c66926f 0x161c4168279102e 0x28dc2bb8a869943 0x32962bb8a1a9947) (w 0x11fc37489631945 0x114622888209947 0x3252653c5e90bbd 0x82c0c24ca987b6))))) (q (q (q (q (w 0x9cc13884af01aa 0x32ae2f6867d0b52 0x2084656c3ed12a1 0x9cc64d80bd01b2) (w 0x160c4174c9b8f6a 0x328464d881e995f 0x32c60548b549937 0x20c43da84650f26)) (q (w 0x207c64d82b305a2 0x3642124c9b9942 0x32d62f585a89967 0x1b544b18a370f25) (w 0x1ed4064845f0826 0x328440f882107da 0x153a65bcc9b102e 0x2d242ee83c5095a))) (q (q (w 0xf842b244ad883e 0x26640b4826c9693 0x328c6248113022a 0x1b34358867f045e) (w 0x3ec07c89630dd2 0x101c36886350216 0x312c09c829f0152 0x1b343088af9049a)) (q (w 0xbf424384070da2 0x137c263881d104a 0x8bc41388190faa 0x44e14f881f0152) (w 0xf5c4d9861d0101 0x12b4229848107c2 0x4ec09c80fb1062 0x934087810b1232)))) (q (q (q (w 0x184431a893312de 0x17143aa87490ea6 0x2064089882b0a02 0x1614411822f104e) (w 0x1ed414f881f0152 0x160c41785a90f26 0x24cc48c87b48227 0x16ac14f85c10e92)) (q (w 0x20bc08985ed1062 0x20b465b87930b06 0x328464d881704f2 0x45622f89508227) (w 0x108c41044ad87da 0xd1a624c45308be 0x32862118c9b8786 0x32de29583250949))) (q (q (w 0x121265cc5290ba1 0x1112546c563151a 0x70c0f582570202 0x3222080c37f0a4a) (w 0x151428f8019002a 0x20a408085dd17ee 0x114c63341018fae 0x1782080c101088b)) (q (w 0x5a45954525888a 0x15bc5e48527104a 0x118c1e488211332 0x1214539881d08be) (w 0x25bc5c282fd08fe 0x246c5d38c2913ae 0x166439b87350e7e 0xb74485881703a6)))))) (q (q (q (q (q (w 0x4043da852505a2 0x209c40c87d51052 0x406411882f0fae 0x151c16984450bc5) (w 0x1f5c4148101148a 0x322622f89068203 0x34c65dc7b51042 0x3244834cbd817a)) (q (w 0x2f406b8cba997f 0x20844bf881c9977 0x1ed43b6845f07ba 0x1ed265dccbb08a6) (w 0x13541b84c499892 0x20742f78101062a 0x1db41f083dd1056 0xf242c7844d01ca))) (q (q (w 0x32ec6248cbd0d8a 0x1e4c632847f090a 0x312640f8113102a 0x312265dc7350b31) (w 0x11943da4b05960a 0x32f663284849893 0x11946334cc187ba 0x20c4662c7b51987)) (q (w 0x14c44a94b05960a 0xa8428386571836 0x246c5c285c10b7a 0x2d6e2d58b5b0dd2) (w 0x20b2663c3e118f1 0x44c40a8b050b12 0x33261ed8cbc960b 0x332e50d857712a1)))) (q (q (q (w 0x44c40a85951609 0x2c161d585228227 0x33362fb869d0611 0x17ea51dca3b0b89) (w 0x1a041fe84010056 0x31c374827f12c6 0x254423f80c90182 0x20643ea87b508be)) (q (w 0x2084219881f07da 0x306089823b085e 0x28da667c42f08a1 0x11fc3c986e912c6) (w 0x10bc41083ed199e 0x30440a8433103e 0x16cc2e740c18226 0x28dc2c78814999f))) (q (q (w 0x24cc48686e912c6 0x11941ed84830dce 0xb4441882b30f6a 0x10d42cc882c99a3) (w 0x1bac4e98cd1103e 0x1ed441884650906 0x2a92668c3db05a2 0x20b4654845316d2)) (q (w 0x334e66884350856 0x9ca66acc491061 0x165c21c8cd781b2 0x10e640e8cd319a2) (w 0x11ec22985e11549 0x205451b89630dd2 0x17c441083ed0b1e 0x207c21c882d0862))))) (q (q (q (q (w 0x44c3c98cd119a6 0x10e6060881d07b6 0x9ca552c4530bc1 0x2d6c4184cd181ce) (w 0x1a1c3418cd105a2 0x1f542cb82810d0a 0x96408988271032 0x32a221cc439105e)) (q (w 0x32f4416468388ca 0x20741ed84390d0b 0x161441144398182 0x1ba44b183fd05fa) (w 0x1e4a5adc3ed08f6 0x2bc447f44398872 0x32345ad4af185fa 0x10d4410881f08a2))) (q (q (w 0x325c3b64b5b8862 0x30440e8b5b105a 0x2b3c47f4b5b8226 0x244c4eb815b159f) (w 0xacc05e873504de 0xca45898b090b32 0x31245cf883099a3 0x10e44158b5b08a6)) (q (w 0x11340a881008873 0x163c07682570f26 0x9e40df8815148a 0x10c440f882d17ee) (w 0x44c3eb88290856 0x11442f78439102e 0x10c4342410188a6 0x40441583db08a2)))) (q (q (q (w 0x3354060881d0226 0x28c457640c196b6 0x1b22080c8ff0a52 0xf242b74113841a) (w 0x14c0c2443989fe 0x1146517847e889b 0x1292342c4c118d1 0x2dd2364c4170db2)) (q (w 0x26342ae4aed890e 0x42a4c6c529150a 0x17b42f040f581ea 0x244c4eb8a8096b7) (w 0x2dd610281849503 0x101a624ca930b99 0x121c24b4cd385fa 0x16ac4a385cc99ab))) (q (q (w 0x10ee21d840099b3 0x336e091812504c9 0x16725bbcc7f16ed 0x245c39a49d593aa) (w 0x1394267834699bb 0x33863668b8a99bf 0x1a12671c5ed111d 0x17c44454ce58a4e)) (q (w 0x26e64dc824899cf 0x33a643689e91715 0x149c2a084a510f1 0x275c2d5888f0bba) (w 0x1cdc39a88830d72 0xbbc176859d16ee 0x4525bbc5b905e2 0x1cd42ce4ceb8192))))))))) (q (q (q (q (q (q (q (q (w 0xd52677c72b19db 0x29d2678c2eb05da 0x1252679c2eb05da 0xbc4175859b175e) (w 0x68c25b4cf58a02 0x33de4a48b8a8347 0x1dca67cc0a90491 0x16723b9ccf107ba)) (q (w 0x27dc23f4cf184f2 0x33f639b859a99f7 0x1dc0794cff921e 0xbc41768b5c9a03) (w 0x30d66198c349a07 0x1092682c6110e09 0x2442683c4230786 0x161c4434d098682))) (q (q (w 0x34362c488349a17 0xbc4177822f0b01 0x1542114d0f8b56 0x70c0ab4d11883e) (w 0x14c21684249a27 0x345e02984249a2b 0x161c4368cf71481 0x1ac43b94a4185da)) (q (w 0x337666e859c8ee7 0xbbc117827919dd 0xa7c1244cef85e2 0x34662ca883499ef) (w 0x15142f14d1b84f2 0x166c5f284a49a3b 0x348611786b89a3f 0x33da691c22f0491)))) (q (q (q (w 0x15ca692c22f04f2 0x2c404d4d278456 0x9ec2cf4d2981a6 0x138c03b83709a57) (w 0x7b60f685229a5b 0x21e2291c07306d5 0x340e26388799a06 0x2062679c6b119e5)) (q (w 0x21a427284cd10f2 0x16a4427870d19e6 0x161c4368ce10862 0x1eee22f87ba90f3) (w 0x33864388a419482 0x343c671487990f2 0x16245c58835139a 0x21e4427858710da))) (q (q (w 0x30c468a84b899c7 0x339a679c4cd0676 0x2ada43cc87919c6 0x220c671c4df0bea) (w 0x28b46864ce790f2 0x21d46818709121e 0x16a427084d31032 0x213c17882eb0bea)) (q (w 0x1b3243cc8791106 0x339c4348b8b0ee6 0x1dce43c843510da 0x3442434c3e50ae1) (w 0x114c241487988a6 0x340e0c584ea99cf 0x8bc22985ef16ed 0x223c67a88830916))))) (q (q (q (q (w 0x1dcc4438cef0b56 0x1cfc4b7847f109e 0x222c3b988870b3a 0x164443a4b778b1a) (w 0x11fa43acd1916ee 0x346c43a4b7788be 0x213e4278773110e 0x33a243ac9e907f9)) (q (w 0x1dce3b98887109e 0x6c2427cc0906e1 0x5e413a4cef82f2 0x34360fe853c99eb) (w 0x1cd448987bb0821 0x1eee17782ed0b32 0x27d2687c5ed1595 0x131c6394d1580ee))) (q (q (w 0x1eec52088869a33 0x346e22284228f77 0x21c4215877301b2 0xb441374d2f8f76) (w 0x34ce5f285989a63 0x33a267fc27d19fd 0x335c3b94ce99a5e 0x1dc374884e9a5f)) (q (w 0xd1c0c2896309ca 0xf0c56382431716 0x364211842508a6 0x34bc10487730862) (w 0x1eec4388ce9110e 0x1dcc06c827510da 0x342a3ddc7bb10e2 0x1eee3dd884f99d2)))) (q (q (q (w 0xd6019803501e5 0x11e25c5c04f1965 0xc7c2ec837f86fe 0xcdc2c285870b52) (w 0x2b0c139842306be 0xc721afc0d9006a 0x36421880350b0a 0x213c3dd8a4110e2)) (q (w 0x26ac17445d98ee6 0x1dcc06c803506be 0x33842ec87bb086e 0xd46748886806b) (w 0x30cc1d2831e806b 0x24ac13442e986d2 0x3c00c86e0863f 0x1b821afc8af002a))) (q (q (w 0x15422ecc0b1016a 0x8844c147bb840e 0x260e51e8a36909f 0x2cd4194818f06b1) (w 0xadc15e8998831f 0x29062d589209357 0x129425481fd02d9 0x33862d589529587)) (q (w 0x33a605180ab0c09 0x1702685c92b04cd 0x1702697c5ab053e 0x13143a64d35853a) (w 0x32c5b3813e9a6f 0x196c32b86030c7a 0x91c0ee85c49a73 0x34ee48d89b7053a)))))) (q (q (q (q (q (w 0x244c13480470829 0x32c3a087350cfe 0x2cd436c84169a7b 0xc8420b46d98652) (w 0x3506232847e9a7f 0x49c09183290951 0x351628084969a87 0x16f26a3c5950fd9)) (q (w 0x1fd42808b711582 0x12c62588ad49a93 0x12624cec0dd1339 0x49c0908d4b85fa) (w 0x353e22f8b0e9a9b 0x166a6a8c21b1695 0x129a6a9c5f90e7a 0x35562cd8be597ca))) (q (q (w 0x355e06a80d10d7d 0x356605880b50d7d 0x2f962948be50b31 0x165422f8b0f0fd9) (w 0x2f406c87b10fe2 0x20326adc5891012 0x1ec42328b130b1e 0x2cdc40882730566)) (q (w 0x356e2c488091ab6 0x177a4bcc9790825 0x18640344d5d8a82 0x357e2ce88088c33) (w 0x20226b0c2bf0f61 0x17cc2f8880517ca 0x336a5f2c1270246 0x2cec2534d619ac2)))) (q (q (q (w 0x149c22985e29677 0x4941f686b89ac7 0x3243d84d65824e 0x161c3f64d6784d2) (w 0x35ae03387689ad3 0x16ac6b6c45d0b95 0xb840ba81aa9adf 0x1c40a48257148a)) (q (w 0x1ffc08f80d30d7e 0x285235fc3431ab2 0x114c02d876907ba 0x35666ac842301e6) (w 0x35c617e8c29162d 0x35c46b9c5930fe9 0x1afc6ac842b0fda 0x1624404858f101a))) (q (q (w 0xd0c19d87e90642 0x19446b58ba28d7f 0x20246ad87dd04f6 0x1d042cd4d598b12) (w 0x1afc3ea827b1ab2 0x356c3ee833b0fd2 0x35ca35fc5891012 0x1cdc48787ed1a9a)) (q (w 0x162440485990b2a 0x35ae222841e9ab3 0x1afc6ac87e9085e 0x2dc235fc5891012) (w 0x19fc6b34baf975e 0x494091859d0e82 0x16244048d5b0fba 0x2dc26b3c6bf0fe2))))) (q (q (q (q (w 0x296a6b9c7f50a02 0x1ec26bac5ef0a82 0x1fb46ba8811141a 0x1ffc11585930b2a) (w 0x1afc3f8858f101a 0x1fa4268807713d6 0x359c13d87d51ab2 0x16244048d5b0fba)) (q (w 0x14045d785988d7f 0x203435f88050fea 0x164c2c488090b1e 0x2ebe03b81b48d7f) (w 0x35662c485991011 0x197c2d683ef0d71 0x1fb417e83330d4a 0x14092840b0b2a))) (q (q (w 0x2dc428587fd0fc2 0x48439b890f0932 0x129c1da858f101a 0x356439a89d70952) (w 0x1fe42c987f5024e 0x14f2002c1230d7e 0x6e42d585ad140e 0x140428587fd0fc2)) (q (w 0x203439b890f16e2 0x12a425383b50b1e 0x49c6ac873513ae 0x1afc3fc85930fea) (w 0x35946a341278246 0x1cdc00287f1024e 0xa7c3c740059ab2 0x49404e824d024f)))) (q (q (q (w 0x6e600287d90242 0x1afe00281270fb1 0x20223f0c91b0b81 0x1afc3f047fd8b0e) (w 0x12dc1e283448d7f 0x281e6998d428fc3 0x2012093c127048d 0x2dc63fa8b710a02)) (q (w 0x21a2262c4cb098a 0x48409348698a8a 0x26dc00287d9024a 0x21a41a4836c9a67) (w 0x20143f485ef0866 0x5343fc8d73140e 0x6cc0da8179006e 0x355c03880d50816))) (q (q (w 0x2c1401c4d43966e 0x35cc18c814d093a 0x350c1158225100a 0x6e459b8d5700e2) (w 0x9f413c87d50fba 0x16e400287d91a66 0x202448785ab1022 0x26dc3f686bf0b0e)) (q (w 0x138c26e8b708373 0x13143fc8a070fd2 0x1f64699827d0faa 0x161c404890f000a) (w 0x1f720dcc1b90fda 0x327c3c7431984d2 0x131600287d90f62 0x1fb43fe81b9162d))))))) (q (q (q (q (q (q (w 0x1afe2a08c688373 0x1ec43c7845f1945 0x193a3fec0050fb2 0x484092829f0152) (w 0x6e2327c0050fb2 0x31fc6a641b98ffa 0x1d0430882468ffb 0x16744d6824a940f)) (q (w 0x143ec8121024a 0xfb451b878e935b 0x1e3a582c0050fb2 0xa4c1734b718152) (w 0x1ba45bb87b098ff 0x31fa3d8cb0512c6 0x2d2c12382b30422 0x19fc328861119b6))) (q (q (w 0x1f6413b8121024a 0x16343f64b05800a 0x6e60dc880d0f62 0xaa23d8cd510ed1) (w 0xb446534b4b8a8e 0x6cc072827498ff 0x336e11584cb02f2 0x2aea35fc4c70d7d)) (q (w 0x17d40dc87f109c2 0x6e455d87f09a67 0x10c456a4d438bea 0x35343828b050fba) (w 0x137c26387f50fd2 0x6e43f88d4309a6 0x35a469987d50bea 0x160c6b9880c960b)))) (q (q (q (w 0x2be458288050b0a 0x272c3c74d338cde 0x48427287e905fa 0x161c3f680050fb2) (w 0x1c0c4e687f51a66 0x2c1440285851ae6 0x1ec24e5c583101a 0x1f5425887dd04ee)) (q (w 0x35cc38286511396 0x10c42c18585101a 0x2c1440281b90fe2 0x35223d8c0050fb2) (w 0x16142f688110b56 0x10c42c185a9101a 0x2c1440281b90fe2 0x2dc412547b18f62))) (q (q (w 0x143ec8121024a 0x357a4e5c58d0fda 0x36418c4b058f62 0x1cdc5824319817a) (w 0x32e24e5c9cb136e 0x27cc38688050ebe 0x279c0e88b3300ee 0xb2c40887f9068e)) (q (w 0xf0c0bc81730566 0x9cc59b84530642 0x364211842504ea 0x9e43ea87dd133a) (w 0x162c3fa89cb04fa 0x1f643ff811f0246 0x20240dc87f1000a 0x34c4ba499d8f62))))) (q (q (q (q (w 0x494091831893cf 0x33d2091c1b90fe2 0xf042a9431981b2 0x14744f9c56d0ae6) (w 0x47c16782cb03a2 0x5cc1544b058ffe 0x336c58282e704de 0x1f7406c8b370456)) (q (w 0x47c13e82790faa 0x1fc400287d90ffe 0x47e3d888090372 0x20123ffccdd1455) (w 0x1fc421787e91992 0x26743d888090372 0x26b65b889ac900b 0x10ac3f68805023e))) (q (q (w 0x20240dc87f1133a 0x47e00287d90f62 0x25d24cec0d904e9 0x32643f84b05885e) (w 0x9e44e54b718372 0x1ec44048b710fba 0x20224e5c0050fb2 0x143ec87b1135a)) (q (w 0x272c4d6c42b0fda 0x334a5b8c1b90fe2 0x2a43fa8d4d137e 0x9f43ea878f09ae) (w 0x10bc3f687e916e2 0x143ec89cb0856 0x1ec440481b90fe2 0x2a6c4dfc805023e)))) (q (q (q (w 0x20342cd873f12de 0x20224e5c7b11012 0x26fc22987b1192a 0x138c3f4876907ba) (w 0x1f644e5827d0faa 0x47c3d88809000a 0x131408fc80d100a 0x20161688cd68ed3)) (q (w 0x16724dfc1b90fe2 0x26fc3ee8279140e 0x484092878f053e 0x143ec87b11012) (w 0x47e3b48811023e 0x9d2327c64f0f1d 0x1fc469b81790836 0x26b43f847698372))) (q (q (w 0x193c406478f8372 0x1fd43b487f88c9f 0x17a440887fd17ca 0x1f7413e87d5023e) (w 0x1fa421587ed04f2 0x1ec4404878f085e 0x6e43f880050fb2 0x1fc421587ed0c9e)) (q (w 0x2f943fc464f8372 0x1fc4262880d0632 0x341a0dcc11f0372 0x245c6b0431981b2) (w 0x20240dc87dd04f2 0x33b400287d90f62 0x1f640dc87dd04f2 0x6e63d88809000a)))))) (q (q (q (q (q (w 0x13160dc89bf1021 0x6e440885e9023d 0x6e613c89ae823f 0x13143ee80050fb2) (w 0x49a3b4c7b11012 0x48426287dd04f2 0x1da400287d9024a 0x47c40687b11012)) (q (w 0x193c09180f2823f 0x19445d1805b0cfe 0x1d04308824b013a 0x47c3ea827d0b36) (w 0x1f6409287b11012 0x1222002c121000a 0xbc4344411f85e2 0x48e17886b68243))) (q (q (w 0x3572092c3ab03d9 0x2e42ec41278bce 0xbc621789e683db 0xc321d5c0090ee9) (w 0x7545e6430d8852 0xeae03783aa8913 0x402262c3811801 0x1bc444410188ba)) (q (w 0x4d44d845d9905a 0x1a262438a2c8c9f 0x258c52746b799fe 0x9f42cf87370ed3) (w 0x2345d48a188eeb 0x92c12381f5050a 0x184451582690332 0x594117867f0ca2)))) (q (q (q (w 0x75c123478f800a 0x1944308878f0332 0x6623c7c165045e 0x5945d582010bfe) (w 0x23430145ff942e 0x1264134802b1752 0x26dc48789170496 0x1dcc117864d0c96)) (q (w 0x59409a848704b2 0x7c12547b1800a 0x1dcc11786110f1e 0xfc435e47d584b2) (w 0x2e4430183070b5a 0x8c1a783970ab2 0x1c1424c84970fce 0x6740cc803f0faa))) (q (q (w 0x180435087130f62 0x2ffc12c87730cb6 0x17fc24381650952 0x285c27a8135045e) (w 0xfdc35e45ff800a 0x21ec35e43f78b6a 0x2e3434d85af060e 0x1ec600283970d76)) (q (w 0x1af42fb83ef10e5 0x17fc3d885b507ee 0xd3c1cb855903b2 0x1f543828499092e) (w 0x13d45ff82590ee6 0x67401f8199142e 0x1424381650952 0x195c566812087ef))))) (q (q (q (q (w 0x172c0ef8201050a 0x1d845c085bd1206 0x28c448d86b90cc6 0x30c04789070daa) (w 0xfb412c8773046e 0xa1432b408f800a 0x240c2e581df0402 0x246c3b08b810b7a)) (q (w 0x32c20a86d51462 0x188431185f70656 0x16d600282590ee6 0x240c0ef82851809) (w 0x246c3b08b810b7a 0x1af600286d51462 0x2efc2de81df0cad 0x1ae4395875b0e92))) (q (q (w 0x141308285057a 0x2b408386668f63 0x1ae45c0823d06f2 0x173c3ad87611236) (w 0xc8c19481230f62 0x180c30286bd0822 0x9643b980cb0bfa 0x3f22dac0050b6a)) (q (w 0x14bc330843f020e 0xaf430087130a22 0x240c2e581df050a 0x1d843168b810b7a) (w 0x28c450586bd1236 0x23c2da89070daa 0x28341f682590ee6 0x1417c82ff05fa)))) (q (q (q (w 0x1814091872a811f 0xcac19480c304c2 0x24cc20884131206 0x1412c87731226) (w 0x1704047840081fb 0xbfc07e87490d8e 0x14ea047c3ed05fa 0x197438f81230a02)) (q (w 0xa1415e81df0b02 0x1704191832904c2 0x240c2e58bbf0b7a 0x24cc3a984110826) (w 0xff436389cd1226 0x23e00283ed011e 0x3f605580a70545 0xff2083c13b0495))) (q (q (w 0xfb417e8261944e 0x16060028ccc887f 0x1ac457c818f0931 0x293c36386cd13ae) (w 0x171a0c7c48707da 0x244c18f45b5874a 0x341424c431f922e 0x15fc53d462d8496)) (q (w 0xa1c13246bd8af2 0x29e425347b1850a 0x1f760fb81f50fb3 0x1f9e1ed85011475) (w 0x121c3f4c3290949 0x1fc64668bd48fdb 0x271a3fac57b1629 0x1fe621284230786)))))))) (q (q (q (q (q (q (q (w 0x1ff600880090175 0x1252404c3290829 0x20362bd82fb0a06 0x204659a8c1904d1) (w 0x9a2439c58107f9 0xff24d6c0c3046e 0x26be48d896314ca 0x142fb86210159)) (q (w 0x271e0ea8140937f 0x6aa041c3a90105 0x117c46349cb8416 0x11743e949e788ca) (w 0x15ba4f3c9e70f86 0x2f742cc43e987d2 0x28660648950940f 0x27b2513c9e718cd))) (q (q (w 0x29e6064846f057e 0x29ee23782bf1625 0x319a511ca2315dd 0x13f455c4b1588be) (w 0xf7444f4ab9897a 0x643964b7187c2 0x2e463c18015001e 0x2e8e06180cb137d)) (q (w 0x100420382ff10f5 0x158a5e6c0050a0e 0x2c425eac1f303fa 0x243c3974bdd82f2) (w 0x2bfe57f859c8e5f 0x99c1328043019d 0x14c02b842097cb 0x12c02784209803)))) (q (q (q (w 0xe5c28289988097 0x30160028499092e 0x333615f80c904d5 0x2a2266dc6a90669) (w 0x1458f4a89800a 0x2b360028acc963f 0x17da448c0051121 0x1400345f7800a)) (q (w 0x17ee00285fa800f 0x181243dc00510f5 0x142fe4605800a 0x180e00286028bfb) (w 0x214232dc0050cb5 0x1432e4851800a 0x195e00286568cbb 0x1852300c0050c01))) (q (q (w 0x140de4615800a 0x2ece0028bb2837b 0x87a4ccc0051331 0x145c9421f800a) (w 0x2df60028b7c9727 0x33a24d5c0051355 0x1469c4cdd800a 0x33a61e48572800b)) (q (w 0x33b621a842b1185 0x22c267fc431114d 0x191c0b74d33886a 0x10408d4d378c06) (w 0x110423c411b8232 0x350e2618bc69a73 0x33fa6a3c6030cb5 0x208267fc59719da))))) (q (q (q (q (w 0x2eba6a4c8b9026a 0xf743c44baf89ca 0x33741bc4d4d9146 0x121c2948b3a9aa3) (w 0x355e2fb86169677 0x356609f86030c7d 0x356e32b864502d9 0xde26afc3db0ac5)) (q (w 0x1141d68d618c0a 0x11ec0158303011a 0x10041fe8411120e 0x1d844b18a0b12de) (w 0x11741f6875b0eba 0x9342478adc9acb 0x9f42cf448f8afa 0x9a42be84a695bb))) (q (q (w 0x1d0439a867f13ae 0x35a606d84229acf 0x92a1d1c3a30b69 0x2be434445b5826a) (w 0x35ce66982fd0d9a 0x26625a5cb4b194d 0x6b26bbc5ad0a16 0x29a26bcc1b30062)) (q (w 0x12c4ac4a698256 0x3562025c0d71802 0x256612382490052 0x14bc2e583af0ab9) (w 0x1cf439387351266 0xcac66e81229af7 0x17ec3134d7d8652 0x116c22a86ba8c4f)))) (q (q (q (w 0x26dc0548aac9aff 0x309c0074aad9236 0x360e17c8d609b03 0xc4c05b84330811) (w 0x361e09a860c9b0b 0x295a6c4c1790979 0x1d0439b861112c6 0x12f26c5c59f14af)) (q (w 0x24bc3e54d8d82b6 0xd1602783449b1f 0x6826c8c4bf096d 0x6a40d14d93826a) (w 0x15c25a41a389fa 0xcd20d4c4fd096e 0x2cb26cac6bb0d3e 0x1abc3a04d97813a))) (q (q (w 0x22ba357cd2b04f6 0x23a6cbc0b91b2e 0x309a047c5ab08ba 0x36661c5838708ee) (w 0x2d462cf8b51033d 0x36626cdc1651455 0x227445f83ed0202 0x10d421b8431115e)) (q (w 0x2b342e641018566 0x36761f08cbc9b33 0x108a6a9cd530341 0x11943e54d9f885e) (w 0x13542b583c908f6 0x217a6d0c4fb09fa 0x56c0b28da384e2 0x2274033819f1b4b)))))) (q (q (q (q (q (w 0x1cfc328896f1b42 0x177c478859b0e82 0x101a6d0c27d09fa 0x4b4122849d05ee) (w 0x258c5818da50332 0x23c43a087370ca2 0x36842f785690b36 0x211445788ed04fa)) (q (w 0x23a42c985910b16 0xe041088b910b0a 0xb7427d838b070e 0x301c2554da19052) (w 0x72c0e2822c980f 0x33826d0c8cd1b42 0x26626d2c8bf08ba 0x17b42ef4da78a12))) (q (q (w 0x13f416e85de9b53 0x5940cf4dab85ca 0x35043e54dad84f6 0x23c42cc873f12de) (w 0x77c2ff4daf9b56 0x8bc6cd8247056e 0x192c4eb8917136e 0x4d4326890f092e)) (q (w 0xa7c3d3464b890e 0x9c422682729b63 0x72c325885f089b 0x36ac478849f05ba) (w 0x9ba6d9cda11052 0x59442f8db581b2 0x4d46d9819902b6 0x20a46d082dd0422)))) (q (q (q (w 0xe041c3838b0a86 0x36bc4748589108a 0x109402b81849b67 0x217c21880d904de) (w 0x36de41481cb04ee 0x36dc6dcc5891089 0x150c6d788e91b66 0xb741c583870702)) (q (w 0x160c4764daf893e 0x19fc66687ca9b67 0x23c40b28d2b0e82 0x2c6c4748daf1b56) (w 0x1134414885f0b12 0x333624f82dd0396 0x127c16e81cb0899 0x9dc32581989b5f))) (q (q (w 0x4d46d7885f02ca 0x36841088ccd108a 0x33366d588f11052 0x368a6d0c0c90f95) (w 0x2cac2cd815b04f2 0x1c8439289d713a6 0x21143f883e10ac6 0xe1c1c0858f0b16)) (q (w 0x2e4416e82110716 0x14a41c0838b070e 0x333411588e511da 0x23a2392cdab11e2) (w 0x1c9647687250b06 0xf7c3f8850118f1 0x25742d4889d09b6 0x274e1c583870702))))) (q (q (q (q (w 0x1fc46d1c5ab14ed 0x158c391891b0b0a 0xe2c1c3838107be 0x10b46d24daf8a52) (w 0x14a44e98daf113a 0x1c9c1f0856293a7 0x23a42cc85290e7a 0x23946d588f113a6)) (q (w 0xe2c1c38b910456 0x1c941088ccd0702 0x133c116472585ca 0x1344264822c93a7) (w 0x336e3028cda999b 0x22746d2c3dd0f05 0x13ec0d1849c9b57 0x68c17b83fc8347))) (q (q (w 0x1c9446c8591115e 0x31a426389d29b5f 0x13f40e2859911d2 0x274e39288d90396) (w 0x22743f880671b25 0xe1c1c084c9097e 0x56c25b4d938716 0x844033819f1b6f)) (q (w 0x8ac414827d1722 0x1c9446c8c6911d2 0x13f41c083870716 0x36f627e84b69b77) (w 0x9ca6dfc72511b2 0x6a434c818301a2 0x4d4466849d062a 0x36fc0ad8199025a)))) (q (q (q (w 0xb7427d81cb0422 0x23a4115882904fa 0x13f439288d918d2 0x1d043288dbb113a) (w 0xfb445741a993a6 0x2f1c2c88daf117e 0x258c39288d909fa 0x12d26d7c9d30e6e)) (q (w 0x22741ef83550642 0x13f40d182f71b5e 0x1cfc524872511b2 0xe2c1c38b9113a6) (w 0x163445741a38702 0x292425a83211522 0x13f439288d90e7e 0xf7c2b2850111da))) (q (q (w 0x1c9c1088b91113a 0x68c3f889d30e7a 0xe041c581a911ca 0x368413441a3870e) (w 0x5e442f8279045e 0x2f1c45f8dbd02b6 0x274c3a0867f0346 0x1c9446c8c6911d2)) (q (w 0x7140d4822d09fa 0x364c5c841a38396 0xe2c1c383810422 0x6a6116872511b2) (w 0x114c23785e511e1 0x9f40d44d93882e 0x131c11641a991d2 0x1c9446c81cb038a))))))) (q (q (q (q (q (q (w 0x71441481a9045b 0x274c3a086510396 0x30c20941a98346 0x133c65e88e89b5f) (w 0x2e44268889d07be 0x68c0d4822b11ca 0x23641c383810716 0x11bc63b41a38e4a)) (q (w 0x15a45c885df11e2 0xe0427e889d09de 0x1cfc4b7838b070e 0x164c06c88bf13a6) (w 0x5e411682730f96 0xb740d1884504e2 0x714666872511b2 0x6a639288d90396))) (q (q (w 0x6a425a83211b25 0x2f406c88bf0f96 0x236416e84fd04e6 0x274c39a89130e4a) (w 0x23c423b85e48353 0xe2c1c384fd14f2 0x217c48989330816 0x22fc4e981a90e6a)) (q (w 0x23322b4c7cb05ba 0xd545c8c2fd0b26 0x68c42283211b56 0x22744e9873f1492) (w 0x1c9446c85690676 0x15a42ca88ae8ad3 0x21122b4c1a3108a 0x2272666c1a30b2a)))) (q (q (q (w 0x22fc2038b051722 0x72c0c180531b2e 0x69c0d4822d11d2 0x1cdc4b184bd096a) (w 0x236466688af13a6 0x2742b484fd0e4a 0x95a0e5c1a3108a 0x66409681cb05c2)) (q (w 0x69c414822d1636 0x194425e84b502b6 0x274c0d488450e82 0x236410884fd0346) (w 0x3ca0d1c5690e4a 0x1f2a0d3c0d30166 0x2a6413241a988be 0x1d0439a867f1266))) (q (q (w 0x8b612284068397 0x15a60ed81df092d 0x1c9619986050d51 0x2b3a4e9c2fd0d11) (w 0x355c0344acf8652 0x4f431e86569637 0x333602b8d169723 0x2b3e48989d7159d)) (q (w 0x17fa68bc52d1331 0xa5c09a8cd513b2 0x355e280874b053a 0x23c26c9c5ab0b7d) (w 0xfb41948da9153a 0x22bc45f889d0202 0x10d4218843711b2 0x68c2b688e518d2))))) (q (q (q (q (w 0x4062d484fb09fa 0x140449d83e10f05 0x23b42d58585119a 0x31a446c85290be2) (w 0x23c42fa88e509fa 0xdb2080c1010bda 0x4b40da4d9780ee 0x36ee30d86e89b57)) (q (w 0x31e26dec9710e1d 0x129a6dfc50107b6 0x243c3858cd5031a 0x23646df889c9b83) (w 0x275c37f8c3e9b87 0x121c3a4874f0ea2 0x20a46e2c5bd187f 0x16ac0808dc309ca))) (q (q (w 0x17d447285290a02 0x370e46c85ed11e2 0x20a444e8d8711c9 0x40426784cd098e) (w 0x1a2433a8d9a9b8f 0x2b8427082fd1052 0x11ea33ac10111ca 0xf6c6ddc2fd1b76)) (q (w 0x20a44ae889d1b93 0x217c15986751aae 0x309c33e8da908a6 0x168c2d284fd11e2) (w 0x22bc6e388d90202 0x23b42c488450b0e 0x2b5442f45a38b06 0x22fc05589d70f1e)))) (q (q (q (w 0x63c6b987050df6 0xbf44148689026a 0x13c44728ae109c2 0x2364243810110fa) (w 0x30fc272882889e3 0x14a46df85bd113a 0x168c2d584f10a02 0x21144578dc711b2)) (q (w 0x4042c485870b4a 0x2332278c58311da 0x13c627885a38b0a 0x1c2c47f857b0fd1) (w 0x11746b7875d1416 0x19d637e87ca8b4b 0xb4442f82771b71 0x1bf627e88f11b52))) (q (q (w 0x22bc2c48d871089 0x130446688290b0e 0x131c47284cd113a 0x13066d98101099e) (w 0x13ec27e85f507d1 0x137c1c083870346 0x22ba1f4c8e50202 0x30ec2c384531b76)) (q (w 0x23342aa84c1070e 0x139444e83db09b6 0xfa42c188ed0202 0x13ec6df88f089f7) (w 0x130446c858311da 0x227426d88cd07d2 0x371226dc10109ca 0x14a42d585a30a02)))))) (q (q (q (q (q (w 0xfa426088d90dfa 0x36cc27884db1052 0xe2c1c3847889b7 0x217a278c4db0bda) (w 0x22fc27886751932 0x136444e83db0b4a 0x4042d38dc3119a 0x23c429485f111da)) (q (w 0xfa426d88d90bda 0x117423d41018982 0x140c4cc43e987b6 0x24ac3ac44c18a0a) (w 0x16f45288a4e89b7 0x13ee09a824689e3 0x140e24381351a89 0x168e2ce8bdb06b5))) (q (q (w 0x36aa2d3c45d19a1 0x19d61ae849900b6 0x172a37ec231048d 0x2fd23acc4610a66) (w 0x1804389478f85fa 0x4dc18284988fd3 0x59c1988b3290fb 0x195c0b185fc82cf)) (q (w 0x16bc14b85be9417 0x2a12570c99914a3 0x251c4814bdb8b56 0x334630a8642984f) (w 0x1cdc48d85070b79 0x35ce280855c9a8b 0x2dfa6d5ccd102dd 0xfb44d74b7f89fa)))) (q (q (q (w 0x36e614982569b67 0x36ee1ad832911b1 0x1272019c0330811 0x363a1b0c36506c2) (w 0x40447482790566 0x363e0ea824686cb 0x2a146dfc575094d 0x30242b74dc38a52)) (q (w 0x371e4b7847e9b8b 0x372e0808c6711d1 0x2dfa6e6c8f108ba 0x102c1c5838708ee) (w 0x34fc55c4dcf9b9a 0x200c0e2815b04c6 0x132c0c44d3f839e 0x23626e8c1b50356))) (q (q (w 0x24ac13381651a7e 0x19fc22f80c9063e 0x1f2c39a89130e82 0x1f2c0648d4e91b3) (w 0x23a44228595115e 0x24ae6e7885f0202 0x20a269fc0cb0bf9 0x24ac678827911b2)) (q (w 0x373c42f810111d2 0x368418f48299b9a 0x2ae41f08dba91b3 0x1dc1a28783113a) (w 0x23640ad81ab00b6 0xe1c0e78803038a 0x1cd46e6840b0346 0x4b4414873f1492))))) (q (q (q (q (w 0x1d043088279048e 0x373c42f822f19e2 0x68e08088e91256 0xe1c27e84770bc5) (w 0x36c40d141c58716 0x17bc2f488e511da 0x37342058365038a 0x217c67887410cfe)) (q (w 0x404474892b1b9e 0x7e410084a68347 0x68e0d481a2838b 0x18a20d4c0b701e5) (w 0x16821a2cbe5000e 0x10bc680436598e2 0x1a640828d2888ef 0x73c079806d00e6))) (q (q (w 0xdaa0e7c42f0716 0x162c47647838792 0x1592401c7a7053e 0x1f540ce482983be) (w 0x23c23eac135090e 0xbf44b048d988ca 0x236646c87ca91cb 0x4044748da51979)) (q (w 0x114c27e85e491db 0x23b444e44fd9b96 0x23665bf88d891db 0x22bc495c42b0845) (w 0x22fc0768422915f 0x25866e584530346 0x22fc4b081cf11d9 0x114c46c41cf8346)))) (q (q (q (w 0x367c44e48d99b96 0x101c40188cd05fa 0x1cdc30889630492 0x9e41178cf10e82) (w 0x372c22981a3117e 0x2114054810111d2 0x217a080c7a7039e 0x22fc457810111b2)) (q (w 0x4066e584530346 0x23c46c082df09f9 0x34c3e5869908ca 0x372c229810101ae) (w 0xe1c1c081a3117e 0x2ac2fe41018716 0xfc023819e8347 0xebc2b141cf866a))) (q (q (w 0x32c3024381876e 0xe2e1848bf4870f 0x310a27ec6a306f2 0x16b457f4699876a) (w 0xde43c783348f4f 0xc0c1fe46a98d52 0x26b427a8d608f97 0x5c2401c165142e)) (q (w 0x21160ce81a103e6 0xb1a42fc0470339 0x6dc0b846918d22 0x21144e38141033e) (w 0x6de2ae88e282e3 0x180c321863f02e1 0x271c0cf489d8bf6 0xd3c2c048af833a)))))))))) (q (q (q (w 0x6f434648bf8046 0x1a360eb82a5854a 0x11ac2d58db306f1 0x634595446b88ce) (w 0xbfc1918d60919b 0xcbc0b0899891b3 0x370c5688cb891d3 0x23f459b886491db)) (q (w 0xb3c09581d091e3 0x40413982750596 0x271e00f8bd292c3 0x68600f80290341) (w 0x2ae627c84f70e55 0x157225dc4c90975 0x195a5bfc3ad076a 0x16cc5b74bd38426))) (q (w 0x1cdc4b1893096df 0xbf444e4c718b3e 0xca4422489d8056 0x22458d4d4f869e) (w 0x1b03 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,231979223440663917566649083371293077455485437705601028),(3,1805979735667294212),(5,117659959222405),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,80273342496796),(23,103366240837765),(25,8117540287059636330629),(26,67),(36,130868802688602808906743815),(37,8191327264457542975623),(65,14832468109),(71,4686035992510108082231),(96,11274756136),(122,1279107510351142932),(126,95508275970799701485330437),(128,235),(131,93091014604860055328292869),(137,16040517807),(138,47834258989078),(141,10551960982613777399815),(143,222108194734179),(144,218259904036963),(145,224307217989731),(146,138554573168781),(147,1148557009375518910),(158,10773132750418941878276),(159,10773348923201055662084),(160,10773348927599370608644),(170,810742502202318980),(171,1026915284316102788),(172,1026919682631049348),(179,13208332683068834127879),(182,10846928735012546469894),(183,10847144907794660253702),(184,3300910509964922148114255875295727052216385540),(191,1085495069048758447),(192,127005875159175),(193,819750800968704134),(194,1035923583082487942),(195,1035927981128999046),(196,1035927981531652230),(199,31133566489239492303028265),(208,10920724719606218006533),(209,119989023840511190087385094),(211,972895731307405448),(212,972894627567829125),(219,13577884562641187070032),(220,169882667114549),(222,1806001728584532012),(226,1612345298024652847),(228,138551150149807),(229,113945944395045975534002214),(231,6612798422124187919876296437792809),(246,99515802632276),(255,11437233557518980341775),(257,130870278536229392593764366),(271,33853833920188962826453008),(278,12544168813478311010341),(284,15089697890763104739346),(289,136904701436071),(304,3136315831685432770568),(327,126035017979635242799349786),(338,37480611392548597035008028),(340,1139539361270186146),(344,423386199433068564),(354,1432213954964668446),(356,105011816611870),(362,9408893424920318804130),(372,586853704731496090487578239174),(376,127008023060627),(377,887298196832829572),(378,896305396087570564),(387,11953868503918762827780),(388,11953940561512800755716),(389,11953940565911115702276),(390,631424382328659081766752018552),(396,118761685901495),(397,1026932878649892996),(398,1026937276696404100),(399,124825059254940277282226198),(409,12027664488512367419398),(410,12027736546106405347334),(418,421964425521710937873090705925288419704836),(419,1035941177416278150),(420,1035945575865442438),(427,25692625474663923759349768),(431,981901280825409620),(432,8707894637619850805385),(434,8120942648),(444,15053020595190753755202),(446,923326993851793540),(447,139652943691981),(448,1657386791655301168),(449,932334193106534532),(451,123615875086332472095555588),(452,986377388634980484),(453,841897153395206060936901754884),(454,119860593524899),(465,1153060606586691772),(469,8523422693281852891271),(477,124825649582289029129879566),(500,1585336895406792777),(507,487333532955966191557898434356806246760452),(511,3468379745759590383636),(540,9445818464103182475345),(541,1531276106215890964),(543,3726634162791524147208),(546,1826937),(550,1035932380182200488),(552,69827176415294),(565,8458775002182810373307018299220034),(568,2555846082063747991168796903096350),(571,968384432145875092),(580,14021128846212858257453),(583,6247291673463565619083815078502420),(598,47834460315670),(599,1153061707977646263),(600,1049457474863030440),(605,9408924972109151125670),(608,2292182188181463838263381710028846),(610,9408924972109419585698),(621,948365436718558074480762478614),(630,614090803816425121863823589542),(632,37783433354955437638303817),(637,93091014622876103306788905),(638,67797524066769465696327101235549716484),(641,107599010140683813456879657),(648,13429734148748914294828),(649,13429788193594314162220),(657,7969930299079227113605),(658,140754602672249),(668,13503584177088541540430),(669,13503521126143398363182),(670,13503584177088541343790),(671,13503584176538181550126),(673,981902380337037398),(678,1144046262788341966),(679,1080995317645164718),(680,1144046262788145326),(681,1144045712428351662),(692,1603336999258267693),(704,247610980104290664207699984388),(721,4464472393944773623816),(722,4686036005155699875913),(723,55313042283380487756636233),(730,93091014604860055328464916),(731,15053110685878018850874),(748,74960817064825511073480744),(763,1751936540138848260),(764,3481897),(765,1769950938648330244),(766,1787965337157812228),(767,7261357684282907819923501408944169),(768,1751958533056086060),(769,1823994134176776196),(770,1842008532686258180),(771,9924825742699498405954),(772,15385147540416294723604),(773,4612068857384821760020),(774,4612194980716322824228),(775,187475122028604),(776,3547445),(777,38388006918197900137250869),(778,1769972931565568044),(780,15089760920264280948740),(781,15385147569556373020740),(782,3350797),(783,3547409),(785,3252501),(786,3350805),(787,19949268407121976427069444),(789,3350807),(790,250093509127236798688449036308),(791,3350811),(792,309516142871316460355549650973),(793,3514653),(794,3547421),(795,3383583),(796,3547423),(798,3252517),(800,3350821),(802,3252519),(804,3350823),(805,735374770530772821302925762601),(807,4464566959640202780692),(808,3547433),(809,128452426897000134244352014),(810,126941269622481847775969294),(811,1783483730447679532),(812,14352044320389790793794),(813,1819512527466643500),(814,1842030525603495980),(815,14499618272979467206722),(816,14942340130748496445506),(817,15385134048311459332122),(819,15827855906080488570906),(821,38388006967749042118574128),(822,1391681010038964244),(825,1026930671908069381),(826,59157299017236131292052374475409793092),(828,3137847),(830,140754603065527),(831,3547447),(833,572023680713433119),(834,136905171460325),(835,3350841),(836,13134545706772720951337),(838,37480611392548597236351004),(839,3350845),(840,14462814841979846115358),(843,3350847),(844,14093884498192559104071),(845,3252549),(847,3252551),(848,3318085),(851,3318097),(852,555397317154980419580430296727670120529926),(855,4464359790208247709732),(856,3481929),(857,2695289),(859,4464575992129231691817),(860,1878068121400131634),(861,14610298737421724516418),(862,562996686692442132),(863,140204444623079),(864,80273342496875),(865,2271892346101135253292025345753104),(866,756685010740740136),(868,33249260510085932839911446),(869,12282355862),(871,1116992775226073129),(873,14020088513050473570349),(875,1540298698834763846),(876,31133566520765789206003734),(877,17046429783),(878,1026900988382969956),(879,900800198816596040),(880,954843394345042004),(881,136901277941812),(882,1134987379439861884),(887,23690420280),(888,1143994578694602878),(890,1080944183911415920),(891,963850593599782998),(892,819735405523927094),(894,11363464597822077575204),(895,3449189),(896,309515538334606165947242061853),(899,2941225),(901,3449191),(902,3481959),(909,1035908187637710950),(914,212949263467218831024366600196),(915,3481969),(916,810728206269186100),(917,1860053722890649650),(918,80273342496784),(919,1032535084037069089985832230932),(920,13134568224770857803817),(921,126034243243405744561102889),(924,4464621031974131597329),(925,14429905059),(929,1117012568181407864),(930,574469467639091002962252726404),(931,1116993323036344440),(933,37783101282014371540017193),(934,1044962120432017577),(939,69827377741886),(940,1720444884832018511),(948,1878056575655624777),(949,574473093641759578005508784260),(953,1491011),(954,36573732668496475066900521),(961,7969898772232433369169),(967,1531279404750774345),(972,93696437038111870624899103),(979,563016479982190648),(984,11437256077716543168550),(989,1144046262788145329),(990,80273342496798),(997,1531279404348096589),(1002,589428548463732510806666561155844920385574),(1004,886458763938100011655152197670),(1006,886458763679633921591971536934),(1008,70126220897290830721892486),(1009,544968543952085012),(1011,563012082606874684),(1012,1643872141999194156),(1014,13208364209366677250121),(1016,1026940575633997924),(1018,66527097954324),(1020,1144033067037581462),(1022,116560313360519),(1023,4464391319804625461286),(1025,267915721859054334295245677776965804546315922719162372),(1026,17114521783),(1028,12618036865013211799574),(1030,13134590742770001485897),(1032,2089338279360887753966861708214294),(1037,77380661380311127124476073),(1044,13577312588992682000429),(1051,8855473082259450224692),(1058,6004321182253668927816248772853766),(1063,1053944579265732770),(1064,389300641935232441916208542080267184160785),(1071,89463130341365147221688327),(1076,77380661380308926490812592),(1077,1914089222039158820),(1079,118761685827607),(1081,56494218272293882227500336080090087428),(1082,66526158405700),(1083,1878069771338817572),(1084,118761685311583),(1085,262468981064678267941168398340),(1086,13134536697925339521029),(1087,1477242805083996168),(1088,107606942578448361570607172),(1090,15385431333716292706372),(1092,1116972980930379896),(1094,126033652947595385855451156),(1096,2150190453584585897409895756611588),(1102,221502814161592028420331031149573253688819128303943686),(1111,6004316229889048867480635468480516),(1119,247610980067397176060280905734),(1126,108202919603131817482592293),(1132,144294679154210597108698960016868626284550),(1138,13134536690778379984932),(1140,144296839210555928168030771995941166981159),(1142,945894395627069980082441085022),(1144,1134989577926180918),(1151,12618036868861838114889),(1152,1540287703248683087),(1153,1720444885033271358),(1154,14093884498192558907423),(1155,1540282755446382614),(1156,14021056788619290386500),(1157,1148546560659128482),(1158,1720444882952806462),(1159,3416421),(1160,1148536666665377990),(1161,3383639),(1162,886458763679696972536913117206),(1163,3383607),(1164,1720444885032951839),(1165,3416445),(1166,3121505),(1167,210015244476478),(1168,68727664902238),(1169,563017030409371725),(1170,231981141728482844655400983932343267865469223761395716),(1171,945879886450947030959788580886),(1172,103670074928321627548999702),(1173,122060220833942),(1174,11437260579666835972118),(1175,93694961032856553415680031),(1176,186922815889428),(1177,3383679),(1178,3137917),(1179,4686035996356855111709),(1180,4612235519711582486576),(1181,4612235519711716933712),(1182,12147720312),(1183,1612349146651205702),(1184,136903760969800),(1185,119305065365576),(1186,3137913),(1187,25703686200),(1188,2810197),(1189,18135842874291025357209612),(1190,141303955308668),(1191,1927609368179515493),(1192,51682885648406),(1193,69827176546398),(1194,7895778489425612898359),(1195,3121461),(1196,419244492735331102007930362238493387800582),(1197,141295700902008),(1198,1153058408301666473),(1199,77379222268497217418870824),(1200,12282331286),(1201,3416405),(1202,2892117),(1203,23019110480),(1204,11363739315200122454036),(1205,51682885648454),(1206,1044962121573015718),(1207,3514721),(1208,28790472784),(1209,27918057552),(1210,1040450275608436886),(1211,3449173),(1212,115465033918161135642271766),(1213,22884892752),(1214,423385099586273300),(1215,8191327264457543041159),(1216,81919253839900),(1217,423385099720368157),(1218,977380083239551028),(1219,954868135906754644),(1220,140750106255527),(1221,900801844728102964),(1222,38387896287284599861264464),(1223,3023207),(1224,16711122996),(1225,1116974629257904180),(1226,16979525716),(1227,1080945831702069300),(1228,262470492037476332793191841836),(1229,16979525684),(1230,14429905062),(1231,109959216431156),(1232,1153054008510218409),(1233,7933005284632488460420),(1234,12282150975),(1235,819702963017842711),(1236,945888953394594153323787960340),(1237,2576128490155799620174094440783916),(1238,11437373169657520111635),(1239,15385147574503101579341),(1240,544965795038658580),(1241,15053052129185043718210),(1242,8560262140434176327816),(1243,3416373),(1244,12580949705037439189012),(1245,210474592166826171374978236436),(1246,119305065381960),(1247,19949194611137382822494212),(1248,940872212773703596302479622164),(1249,30528992889958886600376340),(1250,46734613446676),(1251,10920724715757725982725),(1252,1531270607113969684),(1253,8818336396986193051784),(1254,3514709),(1255,1085495064887853192),(1256,127554691555464),(1257,107598198429891477224464425),(1258,22885113912),(1259,3383655),(1260,2941285),(1261,1720444882952871998),(1262,1607841698397339686),(1263,17248477334),(1264,38387564232372776082063408),(1265,38388006967750141495722032),(1266,13577312605488041033805),(1267,17047404639),(1268,2793593),(1269,1044934630963486856),(1270,115465033918152339079282710),(1271,83021986971678),(1272,118209782243382),(1273,633902075796053850299794063534),(1274,1085478022457639048),(1275,118761685434463),(1276,3121529),(1277,37783433120741866386784285),(1278,64682143422757389191258162),(1279,1157562007659987028),(1280,118756382793749),(1281,954831846116925493),(1282,11363568181163262910484),(1283,544979540276445192),(1284,2271904730338006202848682145497134),(1285,17613609726801645310645872814238875652),(1286,4686035992510107934751),(1287,3449161),(1288,2892105),(1289,43985364631560),(1290,423382350337458184),(1291,13208364209366676987945),(1292,423386199232012319),(1293,68727664787516),(1294,68727664672828),(1295,11363464596172743024676),(1296,11990861078954968186946),(1297,940942028867029695485570416676),(1298,1540300897388240966),(1299,17047404665),(1300,4612235505416387600413),(1301,11437260579666835972134),(1302,13134536697924198768681),(1303,1589840495638200382),(1304,3514711),(1305,89464237146016167670128678),(1306,208915733127276),(1307,1531270608053510173),(1308,11363937474133482684436),(1309,68726725148732),(1310,2793566),(1311,8855464076159572877366),(1312,69827377856606),(1313,9445818464106941358256),(1314,1053946228801650850),(1315,1400671166997774358),(1316,3514697),(1317,193521630560273),(1318,8523364145387318870070),(1319,1531279404348096585),(1320,1711436585125765173),(1321,209462669901844),(1322,14021056788617746677780),(1323,13909227868335211053076),(1324,9445818464107210014801),(1325,5192920853161189796119410466226348),(1326,8855464086055177527368),(1327,8412616116498780954676),(1328,954810955395948567),(1329,8412616117598292582454),(1330,1711436586065436741),(1331,98961482915892),(1332,8634116660276118233255),(1333,77682671415708311308050484),(1334,1720506462113882234),(1335,1477242805084012552),(1336,1612349146651058246),(1337,23623065631),(1338,1477242805084012612),(1339,1711436586065731685),(1340,14094852773211485429791),(1341,4686036011201939824671),(1342,4612235516961259929620),(1343,14021056788619290386452),(1344,15237506057473788264470),(1345,1603349094557589572),(1346,14093884496544566927454),(1347,563017029939273757),(1348,2150128559605231334346751075393563),(1349,1878069769795043388),(1350,62129789599792),(1351,62129655382064),(1352,12101519022650443767878),(1353,3137895),(1354,126033652947593186630729748),(1355,13422698577),(1356,1720444882952634419),(1357,2883807),(1358,69824827506758),(1359,11437233557519181594646),(1360,116556756148308),(1361,900818889104564276),(1362,140754602672223),(1363,229256563998828),(1364,89464237146016167200342024),(1365,208915598377011),(1366,126035128763682476284878877),(1367,15790975910037904859156),(1368,1143983580423577623),(1369,76167012667210548487176245),(1370,9187528003976283455560),(1371,140754200363209),(1372,227056332455986),(1373,140754200363223),(1374,1157564758922084464),(1375,4612068855185597153309),(1376,3121509),(1377,886453927976544622506294968326),(1378,127006881923183),(1379,13356163207),(1380,99515734925349),(1381,1144046262788087982),(1382,314470321470415540720478142508),(1383,15237474527328594370598),(1384,100615380787239),(1385,34156213174254881468710950),(1386,1035946675980918952),(1387,3800421139085892173844),(1388,127558852092039),(1389,1612356293946564678),(1390,206716306628649),(1391,37783433323428588294578205),(1392,517249969098023311461261407400700556984364),(1393,1535786853340037188),(1394,9371765743541136334889),(1395,1121496371095347241),(1396,8412535051706494820393),(1397,202317723689008),(1398,13134644792563942072388),(1399,14020088513050473963580),(1400,31133566520765790011670601),(1401,127004733988935),(1402,128150748948012475185659933),(1403,12282282007),(1404,3481957),(1405,1153058409979633880),(1406,127006345191599),(1407,563017031751270456),(1408,68727597588540),(1409,69827377963068),(1410,127008023060630),(1411,1697908742404227094),(1412,4464575988282216226838),(1413,3137657),(1414,544987237797478422),(1415,544987237797502998),(1416,17114259622),(1417,572025880273731646),(1418,8120885279),(1419,3407993),(1420,8855473099851636269140),(1421,21763099804354644795244548),(1422,12101573059248096681992),(1423,386578382675346380550001040468561434411025),(1424,4686036006805302804528),(1425,12101424440460393652241),(1426,3121273),(1427,1080963973643952151),(1428,633902378027301561432032952454),(1429,1612349146651205670),(1430,66526292647956),(1431,70126220906302428157116551),(1432,9408893420521534013590),(1433,1612345298226036774),(1434,13208332683068834390054),(1435,17114259606),(1436,1080980464439009321),(1437,38387564200851427920691238),(1438,1116992766971650089),(1439,2150183033198643116711202311913476),(1440,1135007169977704471),(1441,1035927976699158551),(1442,9298185943824139460677),(1443,14093884498192089202719),(1444,1657386792527462417),(1445,77078356138430072729608354),(1446,15054128493345349779522),(1447,11437260579666835718163),(1448,4464364293807875080200),(1449,23623360603),(1450,572008835427319828),(1451,77078171589914098054824056),(1452,124826092371712337643085874),(1453,140204444467390),(1454,13208332681418425950249),(1455,1720444884026318879),(1456,1148536666665377993),(1457,115463853326510728799461423),(1458,122060287959063),(1459,93693817303195486557224967),(1460,140204712902846),(1461,13208440776058035019846),(1462,23623245901),(1463,1720444882952609823),(1464,131954817769489),(1465,126035018141778573951123477),(1466,1035925232349929606),(1467,23623032863),(1468,208924121587772),(1469,1878069771674361892),(1470,38085074311364760144543774),(1471,1657386792527716423),(1472,25502392427),(1473,208915598377019),(1474,208915598368797),(1475,138553432187084),(1476,1720444884831576111),(1477,972895729294057607),(1478,307042983687519092713074475052),(1479,1040453574210543817),(1480,262460819671553603842240454660),(1481,25390246441303524251942918),(1482,999917329072070806),(1483,1148557009375576286),(1484,195720251220004),(1485,1148557009375445182),(1486,140754602934455),(1487,140203907596471),(1488,93693817303195487094300710),(1489,215421516141055859897210675204),(1490,208915598286893),(1491,1878069770868924493),(1492,1612345298024325127),(1493,1612345298225864751),(1494,9408974517205159870566),(1495,1121506819946389668),(1496,4464598511229094789156),(1497,841831266974903526344485814276),(1498,11437841544018766741542),(1499,76774722393147462594117704),(1500,11732696752056516853790),(1501,77380661380308928101482672),(1502,1603340847884836932),(1503,210015244607582),(1504,12147720299),(1505,141295700902000),(1506,9445881516150925017278),(1507,1071984270166909129),(1508,1148550411634532553),(1509,1612345298225651719),(1510,462804790492092637801577076499600344514566),(1511,114861087508179586625601596),(1512,108312969494662),(1513,119687567112827634096349201),(1514,1657386790648406055),(1515,1040449725718405270),(1516,572025880273469471),(1517,14093884498193834369118),(1518,140203236188329),(1519,1878056575655616589),(1520,195720251220036),(1521,1720444884026376251),(1522,6288235297788053273067978110517266),(1523,24093073464),(1524,14021056788617746849869),(1525,2271899778577775274351287710793772),(1526,12064648055249806393410),(1527,9445818460806795624557),(1528,1040453574143320214),(1529,1148550411701772486),(1530,186923084324932),(1531,9408924973759827640482),(1532,9408924975959656243362),(1533,12101519016052702380037),(1534,1715930838434857028),(1535,13208332683068297371689),(1536,999917878961823879),(1537,1040453574143418569),(1538,484580867991042345405566264820243863289892),(1539,886432171481282684980134993958),(1540,23624032350),(1541,72846304000439192561197192),(1542,139652204585044),(1543,139654889177183),(1544,69827377741884),(1545,69827377463327),(1546,1153061708514517214),(1547,1148554810352263390),(1548,2941239),(1549,14942434715137905098818),(1550,14610393321811133169730),(1551,7464832944337904382840132078010414),(1552,13577366650332836921392),(1553,23622950929),(1554,1085496165540438178),(1555,4686036011202409644088),(1556,15385399777732575535172),(1557,1878060425020194884),(1558,208915598770267),(1559,574473094970082794893887996036),(1560,8560329690579020873862),(1561,8560262142083443769477),(1562,574473094970082798742581878982),(1563,208919893876844),(1564,51682751430676),(1565,9445881515601102094542),(1566,1612420065151197222),(1567,115154353777909426801123369),(1568,8191327264457543311495),(1569,1720444885033402462),(1570,1153061708514181295),(1571,1144046262788169902),(1572,1616862093402554430),(1573,13134644785966536564809),(1574,122060287959111),(1575,12027664488512367419431),(1576,277331515718200808123054522372),(1577,196268530483268),(1578,93695551301644764265496583),(1579,1612345298024800335),(1580,14462814868921438027822),(1581,193519415844895),(1582,208923115102268),(1583,1148538315999994054),(1584,1148550411634417862),(1585,631416522428858316608166658086),(1586,2891897),(1587,991326),(1588,136905171468519),(1589,1076486768202145926),(1590,1076488417469587590),(1591,3088737),(1592,544983389372350484),(1593,136905372795096),(1594,136905372664009),(1595,193520355319825),(1596,4686036006805302992976),(1597,1914091971422060592),(1598,1932090974889607188),(1599,140204713033911),(1600,9408924973760431661218),(1601,12101519022649973981192),(1602,1044961020786016365),(1603,77380144830940816776732848),(1604,1540278907021025302),(1605,15975623494759893843988),(1606,92364413149224),(1607,572025878461456413),(1608,25569247312),(1609,563017029939494972),(1610,8120942672),(1611,66526762311697),(1612,122060287959223),(1613,1035950523265114246),(1614,25300811856),(1615,572025875709812765),(1616,69521204589664904475230342),(1617,563001636172505117),(1618,68725785649212),(1619,140204713033918),(1620,66528037552201),(1621,9408960992659094560936),(1622,51682885672982),(1623,136900472963112),(1624,4685896379820604301341),(1625,118761685827767),(1626,1148554810352271576),(1627,13208377720165357969481),(1628,14093884491596093440062),(1629,3375225),(1630,991312),(1631,12617996332616766644255),(1632,8120770577),(1633,8523816991),(1634,92367500550184),(1635,4686036006805302992913),(1636,8121098313),(1637,563001636306780182),(1638,118761685573767),(1639,1720444882952634427),(1640,1328620168083259436),(1641,1531279404348022804),(1642,1603340847884836900),(1643,14429962423),(1644,4686036011203483385912),(1645,252563344724350999821138575364),(1646,15089819494550180372486),(1647,9187528000683587739782),(1648,69827377872990),(1649,16712081609),(1650,136904701681775),(1651,23624147024),(1652,9445818463007429492817),(1653,47834259185695),(1654,119311306784854),(1655,8560329682331811217544),(1656,206716306645045),(1657,9187518998432269648040),(1658,127005875314838),(1659,93091900048575593386844180),(1660,93090424327065744601137181),(1661,193528543764630),(1662,27918278712),(1663,136903760986196),(1664,972888031773245588),(1665,9150634525732254580777),(1666,2924853),(1667,118761685901462),(1668,1148544913069760719),(1669,846844682090599974905636642838),(1670,13503584177088541343783),(1671,9482747982151360766126),(1672,122060287959175),(1673,1026923530653311108),(1674,132504641413286),(1675,18777597050402363529304283675741339692),(1676,136905372786904),(1677,118761685434489),(1678,9445881516150320914622),(1679,4464607518428148318264),(1680,15385134050509878386741),(1681,11363464596172743024660),(1682,93091900341310668878880788),(1683,9445818463007429755049),(1684,118209647952019),(1685,206716306645033),(1686,8892303535410215682217),(1687,1711437685778194461),(1688,140200014823574),(1689,1121528263174127700),(1690,1711436586065240109),(1691,252559716987521837668862312452),(1692,139652943814862),(1693,15385147538217070116909),(1694,113944468601473584639393799),(1695,119989097627488584571437060),(1696,23623360543),(1697,1071983720276877513),(1698,1697925787183620173),(1699,262463237744553761983627837444),(1700,8412679160296561352741),(1701,13134536697925339783204),(1702,138551887888465),(1703,402943173327986632623374943585333466660870),(1704,2150158272886700134584118252052486),(1705,4464364293807875063816),(1706,4464607518428148203558),(1707,309519165776233355535515557929),(1708,247607956756593339174915981316),(1709,262460819745340580137078677510),(1710,1153061708514517182),(1711,1657386792661884976),(1712,262470492037476332790507159556),(1713,1153061705090981983),(1714,948300457398538711721677856834),(1715,113945317246276567453450262),(1716,999917878961954963),(1717,118761685827705),(1718,1720444884832075863),(1719,1720444885033402455),(1720,6678284371163511169097),(1721,13577366650333441073232),(1722,5172638443557390542735124527972524),(1723,20771682440423528494610438377968091180),(1724,1044931881915957381),(1725,13909417055807471452239),(1726,2028486098790218399601680219283477),(1727,14610298740171107565634),(1728,370240508950435811462760532896051491815428),(1729,17614096571487847391846150224063021060),(1730,120960574890117),(1731,37783101282028116576215081),(1732,1071983718196240553),(1733,4464494902595920625684),(1734,130857387474983),(1735,93089501971846011145297965),(1736,1085498367584018598),(1737,1711437685778645052),(1738,2150187984958800258232302042628102),(1739,8560262138234951729321),(1740,63473212966837899439544735333379162156),(1741,93695551328666912121331753),(1742,8121098257),(1743,122060220735638),(1745,1711437685778686053),(1747,20771479616327491572077834781940203566),(1748,140204444598462),(1749,262474118076930293647676858374),(1750,89464975227449398050234376),(1751,12617996332616565317651),(1754,118210252169382),(1755,130857454854183),(1756,99516809379901),(1758,24092852304),(1759,1612356293946564646),(1760,8539926918379562255679575762018345),(1761,115465624213973144219402278),(1762,106394917944551474583699550),(1763,3514462),(1764,4612194980716926902345),(1768,596742111554383391329491157126)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2492667c2b7199d 0x368609a822f025e 0x2fca6d2c1d70331 0x85432b4bf3897e) (w 0x85c5e94db18432 0x145426a849c97a7 0x7cc58d819c9b67 0xd42fe865717a6)) (q (w 0x1bf614b86fc97a7 0x2276194834f1139 0x36ee2d782990b85 0x6626c0cd81033d) (w 0x372e01a889117a6 0x6626c0c0351b01 0x25a26e6c7b11b62 0x17126e7c0ab0266))) (q (q (w 0x7d432b4dd3872e 0x994146872a9bab 0x2f065e088429baf 0x9946ecc5790b79) (w 0x36ce6d9879a9bb7 0x21326eec39108f5 0x23626efc8fd0b1e 0x337246cc2f90656)) (q (w 0x23641bc8415018e 0x11a405183ed05f2 0xfc42f4de188da 0x3374063841510bf) (w 0xfb4236846906f2 0x10c01e819c818f 0x1e3242fc85f082a 0x117c3e84de38152)))) (q (q (q (w 0x379e1688b689bcb 0x4ac1384de990b2 0x279c1648b689bd7 0x117c51b87ad08a6) (w 0x258c63383ed0816 0x37b613e859f0e6e 0x37be097829b049d 0x37b46f8c45d18cd)) (q (w 0x37ce1188dca9bdb 0x336a638c27d18e1 0x14f26fac26902ca 0x5946cd84ab0402) (w 0x13f43958d7d023e 0x275c1bb8375087a 0x1c7c1f6822f1572 0xdd62078df4823f))) (q (q (w 0x2d043e28db3164d 0x28ac096818d0ac2 0xa24146853f048e 0x48c39585b70376) (w 0x6ee38f822f04b2 0x12ac1008b6d0a79 0x10540dd81651b36 0xbe41c8839706ea)) (q (w 0x11546bf83fd05ee 0x1c7c22f845b08ba 0x2a40518cdd0bfa 0x19fc633803518e2) (w 0x275c489873712c6 0x1cf4393873f12de 0x2ae43a086111b9e 0x167c1178d3d0e6a))))) (q (q (q (q (w 0x6ee6f6827d07da 0x28c2fe87cb1afd 0x34f40dd813512d2 0x37b41178dcf1572) (w 0x1cd4633803507da 0x1cdc4b187410c22 0x14420ddc27d0b3e 0x353c20a42898702)) (q (w 0xe5c06385810c4e 0x8f42bc85c309e6 0x8fc42f85fb0c86 0xd405180ab07da) (w 0x246c3a0865107fa 0x1cdc4b187351226 0x31c41f6827d0b3e 0x35f421e872a847f))) (q (q (w 0x3784313841511b2 0x28c0558913006a 0x3642146c3ed1572 0x9142e243758a82) (w 0x1a40fd808889fb 0x372c5e988450332 0x91c14b829d0cb6 0x185c301827d09fa)) (q (w 0xd42fd86430bee 0xc241c883970732 0xd466e86a3051a 0x1d0430f86110ca2) (w 0x28c05587371236 0x167c39a823f1572 0x22663883ed04fa 0x18438a8a6f0a21)))) (q (q (q (w 0xe5c59f86610656 0x91422d84550b8a 0xd4044885f025e 0x1cdc48d87410ca2) (w 0x2ac39f8a491226 0x6ec11f8ab918e2 0x9f42cf873518ce 0x33420a408987da)) (q (w 0xde431483b308da 0xd41f68cdd000e 0xff2066c0a30156 0x167c39b89630112) (w 0x37ca044c3ed04fa 0x121c5d8872b0a1a 0xddc21e841519b6 0x31c0668627149e))) (q (q (w 0x217c49880ab0146 0x22409a8ba71732 0x1944633803507da 0x1cdc48789630e82) (w 0x9f42cf87351226 0x59425540898376 0x5941228dcc818f 0x47c39581230f4e)) (q (w 0x258c328867f087a 0x373c05185fd0c06 0x337423587410c22 0x8bc55c8d3d18e2) (w 0x167c39b83ed0e6a 0xe4424240cd84fa 0x7ee01a8379023f 0x4bc0ca82890b89)))))) (q (q (q (q (q (w 0x8bc308827d048e 0x7d40cc423f86e6 0xa7432d815d1456 0x1cac2d7823f048a) (w 0xc241ad80c70246 0xdcc1d983af076e 0x1c5c1fe80cd03f6 0x28c66e86030d46)) (q (w 0x19fc633803518e2 0x29244eb891b0ca2 0x1cf4393873f12de 0x373c39b89630376) (w 0x1cd455c87410c22 0xfb42cf822f1a7a 0x28aa066c08904fa 0x196c0ae8a3303ea))) (q (q (w 0x28c14b829d0c06 0x33409a8969048e 0x8bc6e78ab91a7a 0x194430881bb0112) (w 0x167c3a087350cfe 0x22601a83ed04fa 0x1054404834f02e1 0x5c6350863e819b)) (q (w 0x10c1ad88af0612 0xecc1d78415007a 0x10c20a41bb8002 0x18fc1958061115e) (w 0x40dd8661167e 0x18fc32380cc8003 0x227420a40cd811a 0xac01a83ed0c4e)))) (q (q (q (w 0xbe40008661019a 0x2cfc01a83ed0056 0x1eda066c02b006a 0x1f442c781bb88be) (w 0x7ee0448c6708be 0x67211fc0c3169d 0x26b4302802d0046 0xa36080890a8513)) (q (w 0x296a0e8c10103a1 0x40452243738202 0xb5608082d486ef 0x2cc2154c1010551) (w 0x404007446d8202 0x560808014801f 0x2fe200cc1010031 0x4045fb44fd8202))) (q (q (w 0x15860808c248a7f 0x213a2dbc1011901 0x4046ba45fb8202 0x190e0808a688c4f) (w 0x1caa080c1011695 0x8d46eb4647846a 0x21162dc81fa8f97 0x1e82427cbb90e55)) (q (w 0x213c11f489d8b16 0xa24302815d0122 0x4144c6970056 0x117c1bc8d7f0242) (w 0x244c22a845d08b6 0x1cfc4b7811e8003 0x23aa46cc59f109f 0x2364000490b9702))))) (q (q (q (q (w 0xd40448c6707da 0x1d04328867f0e6a 0x246c485873f1492 0x6422859f0e6e) (w 0x242c000811f0199 0x246c4898a4912de 0x1cdc39a873f0ca2 0x2114044859f0e82)) (q (w 0x319c22a845b08be 0x33642785988003 0x1212427c1dd0281 0x18140468415069a) (w 0x25bc39a891307da 0xde40158b3f0e7e 0x1cdc48d890b019a 0x116c22a88450b32))) (q (q (w 0x1dc246cc03518ce 0x2f41ee82c904e6 0xcac030841506b6 0x242c0668b3f11b2) (w 0x1cfc48d89131492 0x9ec2cc87370e6a 0xd41f6802b0002 0x117422d845f108a)) (q (w 0xfb443a8c6708aa 0x33619a84148003 0x204c40383750ff5 0x95a19ac12b0fee) (w 0x164c465484586ee 0x16bc32348d99086 0x170415085108c8f 0x2ea453785750b7a)))) (q (q (q (w 0x202419480610e26 0xde459f86590c0a 0x116c01a80a1023e 0x21d40158c6708aa) (w 0x244c39b891b07da 0x25bc524873513ae 0x2b2522c5990e7e 0x2cfc3128809011a)) (q (w 0x47c015803506f2 0x2364489896f148a 0x21d42cc87350e7e 0x404483ed03f6) (w 0x2cb4633845508b6 0x47e00787288003 0x7ee10a82130d85 0x66c09682570f6d))) (q (q (w 0x2366328803d0c4b 0x236420a803f0c49 0x2664242815f03f6 0x27401a82930542) (w 0x7ec24246258ca2 0xb14020820303f7 0x1c7429c83790d2e 0x1060af80350cc2)) (q (w 0x66a101cb110df1 0x10420a803f03f6 0x1434280899902be 0xd431285c50926) (w 0x17f40b38b850ca2 0x117c22d84551afe 0x275c4898741006a 0x246c39f896f0e6a))))))) (q (q (q (q (q (q (w 0x1712020c5990e6e 0x7ee43b819b9592 0x28463380890081 0x45278ba7014e) (w 0x1cdc1f6896307fa 0x8e45ac40418b32 0x1042d5846b146a 0x258c48d83fd170a)) (q (w 0xfb42cc87370e6a 0x401a808918ce 0x15a415140418142 0x178c2f787cc8473) (w 0x149c22982c90f5e 0x143428088e91656 0x1cac2d782390b8a 0x24420a8d95090e))) (q (q (w 0x1a3c0568003011a 0x246c48989d70c46 0x1cd46bf8379121e 0xc1417e83030e6e) (w 0x117422a88750b32 0x2241f6845f08b6 0x1040008c67006a 0xf40cf4041965a)) (q (w 0x8e622f87c88123 0x170a020cc670082 0xa24163848d050a 0x11a421e84670d2e) (w 0x5740b28d950d52 0xd400189ad047e 0x194433f873504f6 0x10045d3891b0e82)))) (q (q (q (w 0x1cdc4b183fd149e 0xfb400080411a56 0x67a144cc670766 0x8d413581311baa) (w 0x34f40b1885f007e 0xa2405689bf0c46 0xff41828ba3082a 0xd404483ed0802)) (q (w 0x1d04328867f04f6 0x1cd4489873712c6 0x2b600080411a56 0x2f4c32b815d0d5d) (w 0x123428686470513 0x1d04328873504f6 0xb1601a85fd1a56 0x1d04328827b0511))) (q (q (w 0xa2601a85fd1a56 0xa242ba82a10b85 0x217c1628dbb092e 0x243c3a0865104f6) (w 0x1cd448987371236 0x30b435d42899a56 0x17f45d3891b0926 0x2840538289006a)) (q (w 0x258c52783fd0802 0xfb40568d2b0e6e 0x376a162c0410002 0x17140848d8103ea) (w 0x57416283af0772 0x319c01a85fd0cae 0x187c328867f04f6 0x124432381310e82))))) (q (q (q (q (w 0x29c14484930e6a 0xff452784010142 0x246c05683ed12c6 0x40208d2b0e6e) (w 0xb146ec8d3c858b 0x28405382890926 0x2b42008a4f07fa 0x246c4b1827b07da)) (q (w 0x40208d2b0e6e 0x170c04e8db8814f 0x210c5cc812d0802 0xfb405384f309f2) (w 0x246c48789630112 0x40208d2b0e6e 0xb245b487d08083 0x22422f845d1bbe))) (q (q (w 0x1060208c6708a6 0xc06188030199 0x73c0fa865a8113 0x105411a826b0262) (w 0x34f40b1885f02ce 0x1a7c04485fd0196 0x116c22a8d7f0cc2 0x1d04328867f04f6)) (q (w 0x34ac39a89d71226 0xff41818035060a 0xfb439b8963149e 0x319c02080011a56) (w 0x10600c86e48003 0x6000823918cd 0xda2044c1491089 0x76c09e40a789a2)))) (q (q (q (w 0x246c2808b7b0b8a 0x3362a38376815b 0x1ed209ec91b03f5 0x30f43e341678002) (w 0x27ac313815b06e6 0x1efc03b84e313ea 0x275c3e685ef0456 0x122c2cc8d710e6a)) (q (w 0x2b43e841cf8fa2 0xc141818d7f0c7a 0x166439b896307fa 0x8ec01a83ed039e) (w 0x1cda056c00102ce 0x4f62808599027a 0x2b40b3cde30f6d 0xebc1aa40ad965a))) (q (q (w 0x2b43e941cf8766 0x33606682e6815b 0x2b20fdc9491011 0x5408f40ad88be) (w 0xb8c2f0411f8032 0x117c2c987c48513 0xb262c987f6858b 0x59a1b4c0a90f51)) (q (w 0x2b605682c508be 0x59e3a0867f125d 0x34009812b0405 0x2b45964203802e) (w 0x1e340548b2c815b 0x2b422f858f0f6e 0xb165d48ac2815b 0x1021dcc579048d)))))) (q (q (q (q (q (w 0x1702020c00f002a 0xcac20a43b98772 0x119e2438498887b 0x126a21ec0cb0879) (w 0x50c4b044698a02 0x3ec1bc446b84ae 0x12461e285dc891b 0x6a056c0ad18cd)) (q (w 0x14e60078019002a 0x742312c5ad0cc5 0x7e40b746638596 0x2b211fc9ad047e) (w 0xb3c33140ad88ba 0x2b60568c668cc7 0x157a34bc2ff1b05 0x2ac6a346a98a62))) (q (q (w 0x5640d646af8146 0x191435d471d9af2 0x21d61f285529007 0x363a46cc0a90f2d) (w 0x129c46b48e983ae 0x13dc27a815b02f2 0x1cd405e89d704ea 0x2b44138599161e)) (q (w 0x2e045e040018002 0x2b42cc87371236 0x411c80ac937f 0x1cdc35c822f10ba) (w 0x13dc1f684f90b32 0x202a000c0ad137e 0x8e63ed80ad8b12 0x1f8626787e10971)))) (q (q (q (w 0x49624e81250071 0xdaa4dfc45f0f9d 0x2f44a84a458622 0x1b2c0a1884494b7) (w 0x2741f68a5b12c2 0x2d4a422c23908ba 0x240c3b08d6512de 0x2644139883f0566)) (q (w 0x117452d88350b0a 0x21161f688451092 0x2c443a381730111 0x162404e88fb166e) (w 0x6ec52d8b368113 0x8e44228089109a 0x23ea044c00107da 0x17040b985ab1622))) (q (q (w 0x2116405829306ee 0x2224148809908d5 0x9c40b9817703a2 0x95c0a181490cc6) (w 0x10044e68753108a 0x266405858f11f2 0x25406a80b51111 0x2561f680010132)) (q (w 0x1b1c3e78933168d 0x24f413984010566 0x25459b88fb07da 0x25604485890002) (w 0x13841738a6d0ad9 0x170442382930456 0x1d4c27f8a6b0a02 0x1b1c4e68a7d1266))))) (q (q (q (q (w 0x264441f84010b56 0x442483ed0b0a 0x114c05e82b08133 0x21341688b5b04e6) (w 0x22404a88490132 0x339442040898002 0x2caa04aca850b96 0x32464440999526)) (q (w 0x8ac06685e288d7 0x33ac3e740cd8bde 0x4422c86307da 0x293a52dc0891207) (w 0x2b6a0fdc3ed03f6 0x30c34b4a698a52 0x2a0e5418a7694db 0x29b2549c2e50365))) (q (q (w 0x2404404835508aa 0xfb421e832911fe 0x1c0c4e68a4e94db 0xbf41f684870932) (w 0x2ae662984988e07 0x293a561cceb0f7d 0x33ac3e2496592ca 0x296e2c48a5a9593)) (q (w 0x1fb41aa852714b1 0x2e243544a598652 0x2b6e0ea855e8d53 0x2382587c9ab1b31) (w 0x5a42534b2d8bda 0x141c6d34b318a5a 0x21041ed8a6c9697 0x212427084cf108e)))) (q (q (q (w 0x357c4234a6d8002 0x62463486bf0a4e 0x6c40da8211040a 0x210435f8846969f) (w 0x442487030c1a 0x5ec59a88408e07 0x2d3e0d88b4f02b6 0x10fe02d8a67087d)) (q (w 0x2124381812d169d 0x275c047884d0002 0x1b343588a6d0e4e 0xfb452786c71226) (w 0x10fc04487731066 0x296c41f883914b6 0x1f840048158887f 0x1c0e0d881b303c6))) (q (q (w 0x161452d843f1095 0x10fe0008a5b1092 0xff2536ca0d0f6d 0x1dac0d94ae395c6) (w 0xd2400480570ed7 0xbdc1b8836d077a 0x102c420848715c6 0x442484e507da)) (q (w 0x15d44a74b4f907e 0x14041fe8ae3139a 0x1c8c0968b7a929f 0xf24121855d0362) (w 0x253c17b837106da 0x14045a78c690a4e 0x17ac42383ed107e 0x212427285a9109a)))))))) (q (q (q (q (q (q (q (w 0x1dc53685850002 0x20cc0008849130a 0xd2c52d884b0112 0x15d46024089887e) (w 0x21242c18088887f 0x14ea044ca5b0002 0x252421e453b83fa 0x1e1a21ec3ed149e)) (q (w 0x13fc571494987c2 0x275c17e848714b2 0x293c36686b10d8e 0xc3c24e4a5987da) (w 0x11042254a5b8a2e 0x29b617e8ae28883 0xd22571c43712b9 0x2d3e1b68371077a))) (q (q (w 0x22325acc1790fc1 0x1ab4548488d805a 0x2b1e56382f496b7 0x622578c3ed15e1) (w 0x6d40d88205840a 0x253e17e894e9747 0x9a45dcc1f916f9 0x2f4e4c187aa9783)) (q (w 0x2fde1f687cf08be 0x23fa5fcc0010112 0x1ea24b3c3db12ce 0x301647b87cd193e) (w 0x102c05e89e712a1 0x17b436d4c2587da 0x35bc2ab8a7c8db7 0x277a2abc3ed0b56)))) (q (q (q (w 0x30965fc85ed184a 0x218447b8a0d0f99 0x24cc2938d6e941b 0x1ba42ab847a987b) (w 0x100436389631266 0x269c3c6455787da 0x269e65685570152 0x32b44d38ab110cd)) (q (w 0x2fe42f680890db6 0x17d42f68c25141a 0x260c3d646db97f2 0xfb436d895b08ba) (w 0x155a36dc0890002 0x2a43d5455788ba 0x11ec29384389307 0x16ac22e8d6f0b7a))) (q (q (w 0x269e1f385728873 0x1c0a506c4cf0b51 0x133c0bc8b5915b2 0x312c40147038b0a) (w 0xb1622d8455058a 0x2b8c401c585112d 0x35fc09d85fc9563 0x2bc46258ab90186)) (q (w 0x10f417e848703f6 0xfb452786cd15f2 0x2ae60738b36887b 0x8ac21c85a911c2) (w 0x102c38188db09c2 0x138426788da984b 0x216c35f886698a7 0x1f1c5a18c8898e3))))) (q (q (q (q (w 0x19d427f8ce89687 0x2a414f848f1382 0x10e45a186bf0f5e 0x1b4430882fd0456) (w 0x1b3457c86b11226 0x1ba44e68753184a 0x293c363893312c6 0x253c629823b0696)) (q (w 0x33ac3e6443987da 0x309421c8861091f 0x2fe436d80890476 0x1ba436389330696) (w 0x293c4e6875312c6 0x2bc221cc3ed129e 0x10f419481fb058a 0x275c044818b090e))) (q (q (w 0x293c3668af90d8e 0xb1601a843907da 0x1e6c51b829f0c1d 0x327c3cd443994ba) (w 0x10f455c88a4887b 0x13842d48ae30f7e 0x19d6054879a8c1f 0x1efc22f80c90562)) (q (w 0x10e4571860f10a6 0xb1424583ed15c6 0xb165fc86db0112 0x183e094812b0359) (w 0x5e43a683630365 0x258c51b87a094bb 0x232422f88ff0daa 0x2b8c44b87030f8a)))) (q (q (q (w 0x8ec1f6840b0b0a 0x309605487a09687 0x1e82629c58511a9 0x2b2442c4c818b0a) (w 0xb1404483ed1686 0x2fe42c286db17f2 0x237c1948ab2858b 0x228c11d840b0e06)) (q (w 0x2d041584ab395c6 0x11745a1c7ad0152 0x2fe436d80891566 0x296446f4ab3858a) (w 0x11f252cc4e10d7e 0x296447a83db1bca 0x258c3748ae31146 0x234c1f687ad146e))) (q (q (w 0xb1455988fd0b0a 0xb165fc86db0112 0xcc6198832f1ac1 0x351a36dc93514ed) (w 0x76c1524a5982d6 0xb142f88bf89567 0x32265718898858b 0xfda656c0a90f5d)) (q (w 0x19a41828ce593ae 0x121c325824b0c5a 0x33a613b822f026a 0x23b26a7c1331b41) (w 0x275c4998413017a 0x259423d4d659226 0x35d60338b1c92cb 0x21826bec3dd1645)))))) (q (q (q (q (q (w 0x33926bfc85909a6 0x125c38286fb0ca2 0x33961178487026a 0x1f2a6c0c06714dd) (w 0xf1c2f047cb922e 0x13642d44d838bbe 0x15f44e144d9886e 0x5bc09c8cd09b1f)) (q (w 0x1a5e175869682df 0x113613889890899 0xa32668c52718d1 0x10dc40e4d918a3a) (w 0x160c0008bf69b33 0x23424cdc0011336 0x14bc21f4bf78b16 0x2dbc2e885cf0a62))) (q (q (w 0x49c6c8856c887f 0x25ca093c5b70a82 0x364622f896307c2 0x3024f5c07713d5) (w 0x17ec0d94da184fa 0x152c6534da793a2 0x1fac03b89d09b67 0x1f4c4f38cbe93a3)) (q (w 0x190c6d34cbf8816 0x21f41fb464380ee 0x19ec48785f90e1a 0x8bc09a84870cee) (w 0x81e103854e9b73 0x36ee4eb89331b85 0x370e087807f163d 0x36ca158cb270561)))) (q (q (q (w 0x2c9e15482af051a 0x6400780150dbd 0x372e13c8d229b67 0x1626e6cdb91b35) (w 0x153c2ef405980da 0x37561e884829b9f 0x217e32686d510bd 0x19e66cd86791971)) (q (w 0x29ba6e7cd831b9d 0x14ac68b4dd780c2 0x376e09782469a2f 0x109a6efc061033d) (w 0x10ac64c4de188e6 0x296e26a8a5a9bc7 0x69a025c42f0095 0xbbc43d41a78856))) (q (q (w 0x1606175858090f7 0x336a58dc0351635 0xbb445f4cdb85da 0x49e2f78126917f) (w 0x292a321c4d10c85 0x9dc2ff4de588ca 0xbae1758b3e8bff 0x192a59fc2771aad)) (q (w 0xbb46ca464b84ee 0x29762688a5c9aaf 0x13025a5c4f31695 0xbb419844c189e6) (w 0x365613b8db88663 0x1f7268bc4f51a2d 0xc11f47dd82d2 0x8fe09a83f68007))))) (q (q (q (q (w 0x21ca1fbc2771a9d 0x9dc6cd487390f6 0x22fe01f88be9a9f 0x2ab20c7c2fd031d) (w 0x9dc11f4aad853e 0x19e613b8678847f 0x100a5e6c4f31799 0x137c55b4d9b85fa)) (q (w 0xf540328d609b73 0x275c2fc823e9bdb 0x14bc2948cda9be7 0xd546f6835899b7) (w 0x37d646c88329bdb 0x37de3cd80a91071 0x1e8a6fcccad1099 0x150425b4dfb8152))) (q (q (w 0x9c26fec12b1026 0x38060bc8dff85aa 0x1cba701c077113d 0xb446c1472f936e) (w 0x2d6402a874c9b07 0x7ac0ac4055899e 0x1d0a5acc1ad1af2 0x196a223c4470892)) (q (w 0x922224c2950536 0x2bcc4bc42318462 0x2bce4898933082e 0x32c1348047082d) (w 0xbb417784109af3 0x381634e830a85db 0x3272568c0bd15a1 0x12703c5a107b6)))) (q (q (q (w 0x1dcc1178135025e 0xfcc209400584b2 0x17dc31080ae9c13 0xa41234621806a) (w 0xfd46d74e0b8c42 0xaf40ae8a2a9b5f 0x2d9e0658b669c1b 0x9ca707c135092d)) (q (w 0x2943014e118cc6 0x13ea224c449013e 0x27642ff4e13845e 0x385e05281069c2b) (w 0x8ce12782331725 0x1bd2583cb0719e1 0x59418f4b938166 0x16d4052823e9c33))) (q (q (w 0x19ec4db85f90e1a 0x19ee13b822f0cee 0x1f126d5c2bb1b55 0xbdc5de4e1b8b16) (w 0x9e40b38cf09c3b 0x38660648e1882cf 0x387e3bf83dd1131 0x24ba583c0c9160d)) (q (w 0x291e15f80c9148e 0x342a710c58b11a9 0x1d0439a867f1226 0x388e13d8d0b8b3e) (w 0xde26b3cd670b3d 0x70c16c4e2587e6 0xa3408042d9837e 0xf843be4101855e))))))) (q (q (q (q (q (q (w 0x38a613b80c09c4f 0x194430889c70b69 0x4d46728cd50e0a 0x1b62672c165045e) (w 0x9c4139815b017a 0x2cd43838aa89c57 0x38b60b28b348e0f 0x11bc06482bf1a15)) (q (w 0x4dc18084989a17 0x291e2378a469c5f 0x15ba6b1cd631501 0x24bc3e045538aa6) (w 0x19440b287d49c63 0x38ce09a8b990fab 0x1a36310868d0341 0x27b271ac3d30909))) (q (q (w 0xafc064892909b6 0x23364668cd489b7 0xb9c23f82b3145d 0x28be1f0876e9253) (w 0x359271bcdaf0c41 0x1a526b2ca850aee 0x11bc26d41bd837a 0x13ec119873289b7)) (q (w 0x36bc1c34233826a 0xf5c23d42ed85da 0x1a565df88ee870f 0x104420980451aad) (w 0x38e648688fe9aaf 0x38ee0958d150fd5 0x201c71ec3e10e59 0x38fe00b800d0026)))) (q (q (q (w 0x1742720c1731a29 0x2dc5c94e438582 0x382e70587e29727 0x349a722c4e30369) (w 0x4c3964d278be6 0x38e2723c017001a 0x340271cc9131266 0x30c69f4d018866)) (q (w 0x13d43f688d69a7f 0x13cc27a81b69c93 0x197c0fe8c58836f 0x316672487ed166a) (w 0xd6c1aa80230615 0x392e04f87e29c93 0x382a726c4c10ac9 0x24cc6b24e0b845e))) (q (q (w 0xb2c1384d658e6a 0x72c2cd4da79b4e 0x9ec5f380c69c9f 0xf941f3800e9ca3) (w 0x178c2298b0687cb 0x1662729c5270946 0x2343104d659aca 0x16d422484fa9cab)) (q (w 0x199630086649caf 0x186a21fc9db087d 0x364582461b85fa 0xb442f78d5c93b7) (w 0x22f440288ee9cb3 0x383c4654e5b90ba 0x238c1ed81b69c1f 0x18b42bf89c2836f))))) (q (q (q (q (w 0x6a24e1c13505fa 0x27e42cd4e5d80e6 0x397e23287c893f3 0x172472f8b0b0d29) (w 0xacc22985d09cbf 0x29da730c26f0846 0x17d44714e6389f2 0x246c2c288cb1cc6)) (q (w 0xacc27a85d10eb6 0x27dc2c188eb19ae 0x337a4fbc43101b2 0x108c2128ccd0786) (w 0x3644fb85a90962 0x2a9c3ad43c38862 0x23ac1e18e6113ef 0x13e427984310b06))) (q (q (w 0x35521e1c0d909ea 0x239a66fc4f709ea 0xf0e42e83c31cbe 0x396a42ec2fd17c1) (w 0x12921e1c8bd0786 0x10025f0c4f709ea 0x133425a4a05940a 0xb9c14885609aab)) (q (w 0x282e0ae8a0a9cb7 0x202147c0f9051d 0xe5c28840818736 0x32d62708cb48737) (w 0x12dc25a80570305 0x2a44dc8a369cbf 0x398e68883469373 0x1474732c2af0b8d)))) (q (q (q (w 0x20ec4cd883c9ccf 0x16344cd86e09cd3 0x39b617e8bbc9cd7 0x13b6190852709d9) (w 0xd7e2a1899b06bd 0x15262a483410969 0x39be284850112b1 0x19ac3ad8dc10eb9)) (q (w 0x14042438bdb0a52 0x2fcc02b83748cd7 0x376e14e8dda9b83 0x2152738c2f5083d) (w 0x2792739c8571336 0x160c45a49e587ae 0x1d2a73bcc9f1ceb 0x27fc2574e79853e))) (q (q (w 0x27fc2d44e7b916e 0x39ee45b8ab91cf6 0x39ec3e08e770f39 0x323a73bc5891076) (w 0x229c2c4883b08de 0x39ee3ce87c101b2 0xb44454845f1c55 0x22ac73d88b70b0a)) (q (w 0x1f0406c88a71cee 0x9cc73a8ce31126 0x1f0464f88b69c57 0x20ec71582d10f3a) (w 0x31ca715ce750b12 0x24d45424c7389c2 0x22d42d584651a5e 0x1e7459b8583116e)))))) (q (q (q (q (q (w 0x39dc45585891076 0x2d2a73ace2b1162 0x2e142e08e7b8b5a 0x39ee2d78e7a9cfb) (w 0x22a273ace750f81 0x22ac36c8e7f8b0a 0x117c0ad80bd1cee 0x39d43e080d9114e)) (q (w 0x19f408981849d03 0x39dc45b89ff15c6 0x3a0e4498e7501aa 0x3a0c58c80991add) (w 0x16142c188a9116a 0x3644538e2b1d02 0x56c73b88ab1cea 0x22dc49b879c8133))) (q (q (w 0x20ec1388b110566 0x229c22f80990b12 0x22d473a87c101b2 0x162438140998b06) (w 0x33be2678cee8e07 0x139a715c4e1139d 0x6ac0d8822b0b26 0xcec09584b89ceb)) (q (w 0x11cc08f4e778fe6 0x16347344e8188ea 0x183e115860e9cd3 0x21ec35287cb0c29) (w 0x7640cc4e838666 0x1d04328813119aa 0x1852742c737121e 0x2ea438c8269046a)))) (q (q (q (w 0x1cd40008e830a7a 0x1c9211ac7410cfe 0x9ac132803f0126 0x9ec3ee81c51b5a) (w 0x1c96328867f02ca 0xacc6538a77101d 0x2ea4134826b0af2 0x246c3928e83046a)) (q (w 0x1d0439b87350cfe 0x440087e50b36 0x3400980170de2 0x2ccc5ff827b090e) (w 0x3a1e50b852702ca 0x190c40385290e35 0x3400b81c11c76 0x3a261a581cd0026))) (q (q (w 0x36e225ec12b0979 0x27c437c45eb8bd6 0x14042ad8e4893e3 0x3a3600087ee9d17) (w 0x3646f18c9b0849 0x124c2e24c9b8856 0x315c19283549d1f 0x11cc23a838c9d23)) (q (w 0x28c05583449d27 0x2f2c1344345845e 0x18f42fe813f02d6 0x4fe40087e50cae) (w 0x108c6f0842f068d 0xe367498013071a 0x12aa0d1c0a30345 0x10025e5c16b065a))))) (q (q (q (q (w 0x3a5e0518e9587e2 0x15ec1f781c51331 0x100474cc8010fca 0x372c125828503b6) (w 0x258c3a08611045e 0x167c39a89d70e6e 0x33de67b801a9d37 0x34ec5c2809f027d)) (q (w 0x385c14f8dcb143e 0x6a74ec91b045e 0x27467b4e9f853e 0x33de009800d002e) (w 0x3654750c5850fed 0x36560b2822f04d2 0x27461a584e513a1 0x5c3628e291b29))) (q (q (w 0x6a6cac013001a 0x36544e886df0c62 0x5c064899b101e 0x1b72318c013001a) (w 0x32d42c288070fce 0x6c64f829f0de2 0x274436f8583101e 0x1f9e00b8013001a)) (q (w 0x5c02d8b1d0e59 0x1f9a6cac013001a 0x1ecc31886f70862 0x18c60098017001a) (w 0x37344e982b51c29 0x17d46dc87ea8fcf 0x140428686f50fce 0x38a42c286dd19ca)))) (q (q (q (w 0x160c40786310d8a 0x1ecc009800d002e 0x1f9e2c386e08c63 0x4c00680170c62) (w 0xca468087ea8c63 0x394c67b87d71502 0x9a4159880f02ca 0x3240b3858d0de2)) (q (w 0x9643f980df1a16 0x184433f8735045e 0x34370859f0e82 0x37e13c8013002e) (w 0x201c5988e9d0035 0x121c71987d71c76 0x3400b85910dba 0x184433f82790026))) (q (q (w 0xf6c2424cf7921e 0x6ac11588071c2b 0x31da729c12b0252 0x168c190841f08a6) (w 0x1cfc4b783df1d3b 0x1cb402d842b0b3e 0x3a8e009800d002e 0x3a72752c4531899)) (q (w 0x394c02d872d07ba 0x25bc009800d002e 0x3a76215859f0e7e 0x1b1471985910fed) (w 0x4c00680171d3a 0x16344078cf7121e 0x1d0439b873513ae 0x1b8406f82790b3e))))))))) (q (q (q (q (q (q (q (q (w 0x37e0098017001a 0x391e2328c771c8d 0x6aa74ece8916bd 0x353c3eb807705ca) (w 0x203a753c12b0252 0x34370858d19ee 0x394a67bc013002e 0x167c39f896f1d46)) (q (w 0x353c08b8e069ca7 0x394c362816504d2 0x19fc11785ef100e 0x1cd44eb80df19ee) (w 0x1b842cf87410e6e 0x9e40098017001a 0x381c72388129c0f 0x275c3a0873719ee))) (q (q (w 0x167c39f896f0e6a 0x2d2c2ae4cf784f2 0x2c3425183f31c7e 0x17bc403845f160e) (w 0x9a415a82bb101e 0x3240b3858d0de2 0x37c67b87f31a16 0x1d0439e867f0e4e)) (q (w 0x8bc3f286e10b3e 0x18c444482790f66 0x37e0098017001a 0x197465e8a731365) (w 0x203c4038cf79a76 0xaec37885e90bde 0x25bc75382b5057e 0x1d0439b873f0cfe)))) (q (q (q (w 0x8bc40087e50b3a 0x18c444482790f66 0x342e0098017001a 0x8bc40087e519ed) (w 0x167c39f896f0e6e 0x33de15d82b504f2 0xacc15f8dcf0de1 0x343d9849f038e)) (q (w 0x381e6858013002e 0x1f5c05e80bb08ed 0x19fc7038d4f04ce 0x8bc11d859f0e82) (w 0x437b83f904f2 0x34318888901be 0x347205dc013002e 0x1bc452d838d1d26))) (q (q (w 0xacc15f80bd0fee 0x275c6a782691c66 0x1cdc39a867f121e 0x1b140b2859f0e82) (w 0x4a468580bb1a2a 0x1ecc117849f0256 0x37c00086f704f2 0x5c00686311112)) (q (w 0x2a43c840bb8026 0x3a4c1c78e9b071b 0x17bc15982790bc2 0x4c00b82bf0de2) (w 0x2a400d4d0b801a 0x1bdc68587b29c0f 0x18c444480df0002 0x342e0098017001a))))) (q (q (q (q (w 0x21ec38a86470a25 0x4e409d813f0c06 0x39b46a5835d0726 0x1b7402d848705fa) (w 0x183c11584d70356 0x1f5c05f80c502d2 0x342c6a782671456 0x1f9409581290aaa)) (q (w 0x37c3d9822f1002 0x1cdc48787410cfe 0x1cfc524873513ae 0x9e405d86df0b3e) (w 0x5c00686311112 0x381c200413f8026 0x365417f82f910f6 0x200409581290356))) (q (q (w 0x292439b896301be 0x31409f88070e7e 0x1f5c3d9822f04ce 0x167c3a0867f1a9e) (w 0x222413c80bb0dbe 0x4c00b800d0c62 0x149c2f485dc8c8f 0x31dc6af86f108a6)) (q (w 0x4c00680171bca 0xd545b98bcc8e2b 0x1ce425084a31cf6 0xf7c38a880f0ac6) (w 0x5a432382110e5a 0x1f941338a2b018a 0x19fc06f87b3045e 0x292439b89630e82)))) (q (q (q (w 0x1cf4393873f12de 0x9e405d86df0b3e 0x5c00686311112 0x2ee09f88070026) (w 0x201c3188cf71111 0x5c3d980bb027e 0x373a06fc00d0026 0x1bc406f880f0bd2)) (q (w 0x4fc05d82b3057e 0x4c00680170f66 0x1f5a05dc49f038e 0x11940e581651d3a) (w 0x1ecc39a8933057e 0x7ec3f740df8b36 0x5c2c285870dba 0x1cec3f98013001a))) (q (q (w 0x4fe0e08961017a 0x201c36e866b101d 0x338c2c285830d8a 0x4fc3f581fb93a2) (w 0x80c40987bd08de 0x3437c873b0fe6 0x278a09fc0170026 0x201c36e81ab0422)) (q (w 0x38ec2c880771d12 0x1ef42378c271b42 0x4ac0948deb0566 0x39ac40782031026) (w 0x4c37c873b0fe6 0x1b841a5800d002e 0x1be439d87f30002 0x5c006813f1112)))))) (q (q (q (q (q (w 0x2d1c3de44a18026 0x4c00680170566 0x2c2423787bc8947 0x24cc251826f017a) (w 0x128436f85990e6a 0x4fc4448e6b101e 0x80c409873b0fe6 0x3400b80bb0df2)) (q (w 0x1eca05dc12b0026 0x1cec37c8b0b1232 0x16543f780010dee 0x1f6c00b8013001a) (w 0x1fbc6b882c8827f 0xb2640787db0b2a 0x1f5a237cb010801 0x1bd474384a39c76))) (q (q (w 0x171409e83050a1a 0x1be414982531516 0x246c00086f70e76 0x1b745d3873513ae) (w 0x4c00680170b26 0x16543f785990e6e 0xa8474c826c84a7 0x2c045c2816b018a)) (q (w 0x100400d887b0afe 0x95c440809d060a 0x1b743de8ba704a6 0x243c48d89d70b26) (w 0x1cdc39a867f12c6 0x1be440085990e82 0x203c09f82c90e76 0x16543f780010dee)))) (q (q (q (w 0x3409480bb0fb6 0x1f6a129c013002e 0x94c05646318b1e 0x2ee05d87db0c62) (w 0x4c006801703f5 0x7ee05d84610fd6 0x37e250827901bd 0x37c318813f101d)) (q (w 0x3400b81fb1112 0x11ea06fc7eb0026 0x1ef4243846318ae 0x275c4b785930dba) (w 0x1f6c2cc87350e7e 0x3400980170176 0x1bd472884a2827f 0x11ec1e783b1075a))) (q (q (w 0x2ec009800d002e 0x9e42cd873f12de 0x7ec23187b283f7 0x1bc4101813f0176) (w 0x34009801701be 0x1b7459f8728827f 0x201c26c880f0b12 0x338c2f685830d8a)) (q (w 0x80c09f880b13a2 0x5c3f580df0de2 0x274a06fc013001a 0x2ec7508bff13b2) (w 0x161c3f7820301be 0x1bd4270860e827f 0xd5435589d7196e 0x161436e848705fa))))) (q (q (q (q (w 0x161c3f7813f0fae 0xf2c009800d002e 0x4fe05d80df064a 0x8ac403852b0ac5) (w 0x4ac09481ab0422 0x94e033872c83f7 0x16c39381fb0d8a 0x9e467885a30e7a)) (q (w 0x3400b813f1112 0x37c19283cb0026 0x2b209fc2030176 0x1f6c31880df0592) (w 0x15d43ac40ad827e 0x1cd44eb8933094a 0x14cc06f83250b32 0x4fe05d80ad1026))) (q (q (w 0x310a0fdc93f1d41 0x7ec407870d0ebe 0x118409f880b0b06 0xc9405688130a66) (w 0x310a056c0bb01be 0x1cec37b40bb9616 0x2b438d40df9cd6 0x7ee332821c827f)) (q (w 0x87665485851015 0x160c4078dc90fcd 0x32a4405821d0dba 0x876009800d002e) (w 0xb2610e845f0f65 0x5c164842b0ded 0x1f6a250c013001a 0xbec4cc8a510b2a)))) (q (q (q (w 0x1bdc20f832106aa 0xedc0fb84a10592 0x30b42b2855d0912 0x243c48d8a490e4e) (w 0x166439b873f0e7a 0x1b7428085871112 0x1f94009800d002e 0x87422983db1002)) (q (w 0x10ac20f42c9901e 0x3400b813e85f7 0x1644164413f8026 0xadc5f142c98b1a) (w 0x6540d587d68943 0x15941ae821100b6 0x183428086ad0e46 0xf6c09581290c36))) (q (q (w 0x65616487ef05fa 0x1b740ca8583101d 0x656009800d002e 0xfc4406801f1ac1) (w 0x20043f28a4f19a6 0x1cdc4b18bf5121e 0x2a4401f821d039e 0x166439f8a4906ba)) (q (w 0x1b7417e81951112 0x1fbc009800d002e 0x24b201fc3db0592 0x141c484419584f2) (w 0x32f444441cf85f2 0xf6c009800d002e 0x16a201fc03f0b0a 0x133425c84b71a1e))))))) (q (q (q (q (q (q (w 0x71c09580ad0ff6 0x87614f8790838f 0x1292164cbed0665 0x193a199c4a7189e) (w 0x32cc37c8631071a 0x130c36286dd085e 0x1fec73b833b09a2 0x1bdc2c687ef015a)) (q (w 0x222401f87eb1cd6 0xe360098017001a 0x130c2c88e8d1ced 0x95c10e87288947) (w 0xe3440781290526 0x4c0068017013a 0x168e6d0874a843b 0x8742d1813d0fb5))) (q (q (w 0x190c36284a30dba 0x7340e080ad0ff6 0x34444803f0fd6 0xe344078013002e) (w 0x246c53f421d813a 0x168e2ce873712c6 0x1fdc05684a30ff5 0x34444803f0fd6)) (q (w 0x33f2251c013002e 0x27c2318cda10e5e 0x42d186f704f6 0x18c43ed85950fde) (w 0x2b43fd86430d8a 0x4c00680170382 0x8742518501039a 0x5c444838d101e)))) (q (q (q (w 0xfc3f58013001a 0x7362ba886a8383 0x8bc3348df30cdd 0x70421b81c6843b) (w 0xfe2aa803f0fd6 0x30220e0c2bf0cf1 0x71e20f836b08a6 0x12521c6ca731699)) (q (w 0x149c6c444a3869a 0xbd465c85d10e36 0x11944f74631807e 0x190e20582f5084e) (w 0xfc1c4838308f1 0xafc37c46478b92 0x193e20580d913de 0xbd43278647084d))) (q (q (w 0x82c2a8464f807e 0x39c2332c4b9096a 0x191e01f86470862 0x2c4c321c4530c85) (w 0x2224327803f0dca 0x109a33cc58f0c8e 0x172417a80d908f2 0x11e601f83890706)) (q (w 0x32e42e88ac50e35 0x56c05e842708a6 0x1be41178a2b04ce 0x24cc33c872908f2) (w 0x166c3a087350cfe 0x2224327803f05ea 0x251431844798c8e 0x36421384530b32))))) (q (q (q (q (w 0x1ca46d082790df2 0x191c44484790cf2 0x11e601f82f50c9e 0x1b7c318c3db08f5) (w 0x114c17a8425085e 0x114c6544647807e 0x36cc03b81c68c9f 0x1be413d86c50c9e)) (q (w 0xbcc323841901b2 0xdf41c4838305ea 0x1b7a0e3cc65007e 0x1be47148ae31b92) (w 0x109439486dd01b2 0x162437286e10b0a 0x17b42c185870862 0xbd422981c70e86))) (q (q (w 0xfc1be83890706 0x1b7a0e3c4790de2 0x10c421788891992 0xfc17a81c7083e) (w 0x1c6c59f86c4838f 0x1be46d984cd15c6 0x1b7422980d91b92 0x10942d487290dc2)) (q (w 0x161c37285851ce2 0x17b42c184310b12 0xdf41c4838305ea 0x106623c86f1007e) (w 0x167471e84531939 0x71e20c8889038e 0x106621380e7083d 0x71e01f82f5038e)))) (q (q (q (w 0x21da23cc5910dc1 0x1b74323c501026a 0x166c000873708f2 0xdf41c181c70a86) (w 0x1b3223cc03f0712 0x7362008a7d039a 0x193e1f0821b0ac9 0x4d40e680a90a71)) (q (w 0x1b942c286dd0a02 0x150c370835f07da 0xe241be8383038e 0x11e229cc587007e) (w 0x222473586e504fa 0xe0c0e385430a72 0x11e601f838906fa 0x14e639b891b0b89))) (q (q (w 0x6c2cc829f0a02 0x161c2c688890dca 0x2fe200dc5910dba 0x71c37085430d82) (w 0xfc1c1837d0712 0x11e43628db3086e 0xe0c1be83890036 0x42a14679807e)) (q (w 0xdf41c18389038e 0x6e00d86e1007e 0x6c3a184e51b2d 0xbcc23c86c50cf2) (w 0xe0c1c48db305ea 0x1b8223cc03f06fa 0x1aae44486798002 0x71c2a185890b2a)))))) (q (q (q (q (q (w 0xfc1c4837d0706 0x1ef223cc4790e52 0x1fc238ac96708be 0x1c5423c472f8b0a) (w 0xe0c0e3854307da 0x1c5601f838906fa 0x1e461ed861b16b5 0x366c24d8245179d)) (q (w 0xbf44b1890f1236 0x1be406487bc8f67 0xd2c6c386c50e06 0x1c6c23c85890e52) (w 0x150c4cd86e50e2a 0xe241c1837d038e 0xdf41c1872f007e 0x1b7238ac03f0712))) (q (q (w 0x266c37285851b0e 0xdf41c181c70a86 0x1624394803f0712 0xacc552472f88f2) (w 0x1994117826d0826 0x1f8426786f902b6 0x1cbc36282c50e06 0x19dc36a88090e36)) (q (w 0x161436e85010f66 0x266c1f686e50e2a 0x150c17a86c10aaa 0xe241be8383038e) (w 0x1ca423c834b007e 0x1b9223cc7e70b12 0x115423d46c58b1a 0x6c444471587b6)))) (q (q (q (w 0x1654394401b88f2 0x222400086e10036 0xe0c0e3854308f2 0x6e01f838906fa) (w 0x71e2bb857514d9 0x14e59b80531621 0x11e639b891b1b45 0x1bda2a1c1c70b79)) (q (w 0x21ea397c0d101aa 0xd741ac8bdf065a 0x1c2c32a47b385fa 0xce461a4655894e) (w 0x1af41264339899a 0x2aac27d466d8cda 0xee23f2c9b71236 0x26e21dcc9b71236))) (q (q (w 0xfb447e87e7853e 0x102c51347f19336 0x243c47283fc8fef 0x161c45b480192c6) (w 0xc8e19186609013 0x6fc0f181eb13e5 0x21ae40488fa901b 0xfaa440c165153d)) (q (w 0xa7c3d743eb873e 0x24b64b886709213 0x91c4a2c57915dd 0x1c1457c86110ea2) (w 0x107a4b3c50119aa 0xee24b8c4b5078e 0x121c31649b99212 0x16544dc884c93a3))))) (q (q (q (q (w 0x21ac096859b0e6e 0x163447e49b9916e 0x21324dcc8b71372 0x378a4ecc2790b2a) (w 0x26e44ec8867088a 0x282a4dcc86b116e 0x14242e249d9852e 0xebc1f149e38542)) (q (w 0x21aa1f1c48508fe 0x1fde4dc88c70fee 0xc2a435cbc104cd 0x4d44e8430b8722) (w 0x1d444a2824c9373 0x33543828af90c22 0x33345d149458a02 0x5944ee49d18362))) (q (q (w 0x8724eec4870d12 0x8bc27d89dd0602 0x27762c18bf68603 0x2fa44f7c6ef0909) (w 0x27ce60d865a93e3 0x10924d3c51f134d 0xe142274a6d81a6 0x1174608444f86f6)) (q (w 0xdec1e0833894fb 0x210219ccd550cca 0x285a53fc83f031e 0x1b6c4824a919892) (w 0x63c41c46db8b56 0x137e26384df1082 0x2a7e06b80d30e51 0x24ec39185751855)))) (q (q (q (w 0x1b6a555c5010aba 0x16c454246db88ca 0x1a9434f865f183a 0x1a9623287b68d3f) (w 0x2b1633f870b0fb1 0x24fa577c0671b59 0x1d3c4eb86ff0946 0x20f2251c4870e92)) (q (w 0x2c2e41d80890862 0x16a44218b478b0e 0x2525a6c5f509c2 0x11ec41f86e71266) (w 0xf6c4c885ab1b92 0x29dc04a883e96b7 0x1ba4373891b1266 0x26442d583e9012b))) (q (q (w 0x2d6e5ad86e287d3 0x21245a688470d4a 0x20fc6e486e2969b 0x32d25b9c9910b0a) (w 0x210c5b98847168e 0x17746888c6c968f 0x20f421885a9083e 0x114c1a588430112)) (q (w 0x2aaa5a3c5ed168e 0x2d1c41d4b738a4e 0x21245a6884d0b0e 0x1dbc5248b22968f) (w 0x2d362938a170e1e 0x1dbc23e8a111645 0x20cc5a685dd08a6 0x63c41e843115aa)))))))) (q (q (q (q (q (q (w 0x299c2c3883b14be 0x161435f883f1082 0x28462f688150696 0x20fc41d84531b91) (w 0x26442c285870bba 0x71c0c9893894cf 0x71e28083db0c1a 0x71c49cc585107d)) (q (w 0x2e725e0c5871076 0x2f044234bdf8bda 0x284640a89911422 0x1edc5e0c46519c1) (w 0x149c508884d1322 0x2fb61ed8d7297c7 0x21f40cb87590f65 0x200435c8a490ebe))) (q (q (w 0x1c3c386825b121e 0x121c50b8a910e12 0x21f40cb87b284b7 0x243c4008a0f149e) (w 0x24643ad875d12c6 0x20cc12d85330f6e 0x16ac421843115aa 0x20544c88a11109a)) (q (w 0xd2c2c3883b14be 0x1614420883f090e 0x96e2638c68832f 0x1a1441f81c7108e) (w 0x26442c3883b032e 0x1b8a0cbcbe3102a 0x11742c2883f15e2 0x65c41e8a11109a)))) (q (q (q (w 0x1a165f1825b1082 0x117434283e9108d 0x28444268197107a 0xfa63358938832f) (w 0x65e4248b47032d 0x3643db86db1065 0x2104663876e8cd7 0x20fc280866b12ea)) (q (w 0x211c21b89910b0a 0x1202342c83919c6 0x16ac3b783e1012a 0x20f422e80959322) (w 0x20e467188470d0a 0x1ece1f68c388d0b 0x24e642481970d09 0xc8419d8b6b1081))) (q (q (w 0x1d244eb841f1423 0x161441f8847085a 0x2d1e51785649523 0x1bfc3938cd50326) (w 0x2054280874f0ea2 0x177c0e9828c97c7 0xb9a608c5271a2e 0x2dea103c5df040e)) (q (w 0x5943848ad30326 0x81c1688833142e 0x16b42d782931822 0xe3c5f18a770b8a) (w 0x210461d84871d02 0x140440a84cd16c2 0x10b441f895d0b52 0x17b43ed88350b0a))))) (q (q (q (q (w 0x64e4c888390aaa 0xb443db8a191065 0x30fc61b82069433 0x177c2f08527078e) (w 0xfb404488151432 0x6ec41f883b0a02 0x17b442185850b0e 0x6ee42089910aaa)) (q (w 0x24e44268193107a 0x2ada0c9c849032e 0x65c41c8193099a 0x212449c884d0bda) (w 0x64c2f588468327 0x65c41c8939109a 0x290c74041939092 0x150460b85b7098e))) (q (q (w 0x25720cbc5ed0fb6 0x149c5334939885a 0x20fc4c883db1556 0x161449c8a5f1072) (w 0x211c2188cb49273 0x161c41d85ed1272 0x19fc5da49399092 0x98435a85df0afe)) (q (w 0xf740338d7d169a 0x2b5441981650ede 0x210441f8a5f0862 0x17b40c981970b0a) (w 0x20ec1a58939102a 0x2dca0cbc8490b0e 0x1614533883f14be 0x9861ed89910696)))) (q (q (q (w 0x17b40cb86b5908e 0x65e42485871076 0x25bc4cc83cf0901 0x2b4c38789e3042a) (w 0x16bc6088a17187e 0x59424385010b5a 0x3a0c159811a9433 0x12a443e85df1512)) (q (w 0x1bfc293852b0a5a 0x1d3c61f863913ae 0x29dc56f87550e92 0x12c441981651432) (w 0x114c74087b7071e 0x14044208c3b090e 0x20fc42384cd16c2 0x10b42c28c750b52))) (q (q (w 0x24e440a81971072 0x210c41a85871076 0x102c2f681930fb6 0x46e42489910f2a) (w 0x29fa0cbc8430111 0x205435a85850d7e 0x21242f68839032e 0x10dc08d883d1076)) (q (w 0x65e42485871092 0x161c40a84df1075 0x16142d48cb5107e 0x20f442481970bda) (w 0x98441c44b18236 0x161c0dd883b099a 0x12c442385ed0b52 0x212408d883d032e)))))) (q (q (q (q (q (w 0x65e28689aa8237 0x143428587b1161d 0x246c3af85bd0b82 0x1c44384870d0cfe) (w 0x2b143ae41bb8b56 0x2a8a130c5cd0ec6 0x2d2c2de8c791522 0x20d4229845708c2)) (q (w 0x16ac13082bd056e 0x26441f488471322 0x1a12130c84702ca 0x64c130883d0b4a) (w 0x46c42688491322 0x1e3c3ac81ba84c3 0x1c3441d89630ebe 0x20fc59585870e12))) (q (q (w 0x31d42d4883909a6 0x210c41a82610bea 0x21244c885ab0326 0x9860b2811b109a) (w 0x1c240dd89630f1d 0x8dc7178d468377 0x1cac3e58af90a1a 0xfbc36386cd09e2)) (q (w 0x65c73643e98f1e 0x19fc57c826b1896 0x65e24386d10d9a 0x243c5d38e2f10f5) (w 0x293c2bf82690cee 0x109405e83e9032e 0x6ec2548321065a 0x210c41a85871076)))) (q (q (q (w 0x264441c81650b56 0xbb47124197890e 0x28c47178c4b11fe 0x2b3c36c870f0df6) (w 0x65c41e845d1c5a 0x20e4269883f090e 0x14d42fa8c750b52 0x59413088370a66)) (q (w 0x26444218835093e 0x46c42681931092 0x213435280948327 0x149c12d88470236) (w 0x25642481931082 0x14045358afb108d 0x65e2c2883f1322 0x46c42685ab13ed))) (q (q (w 0x65e42481971322 0x2540cb86a51885 0x46c42681931082 0x212204ac8491322) (w 0x2d6c08d884d0d0a 0x46c42688490d4a 0x63c56a883c8327 0x21042c3883f1076)) (q (w 0x31d468c85851072 0x2544198193108e 0x1c7204ac18b1092 0x284419c4197837e) (w 0x1d241ed89d71072 0x22453b893b107a 0x31a42c385271076 0x21342d58843099e))))) (q (q (w 0x264441f85010aaa 0x24cc34f83328377 0xf5c1e7826193ae 0x29dc49d87490946) (w 0x16ac42188350112 0x20dc37184870a02 0x20fc0dd88410aaa 0x46c4268095102a)) (q (w 0x21242c288491322 0x6ec63988468377 0x2564248095102a 0x2c2c0ddc849086a) (w 0xbb642480951086 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8120885333),(1,767611684168205080676144578579),(2,3456759799952352037430425803351889702669139972),(3,1805979735667294212),(5,117659959222405),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,80273342496881),(23,103366240837765),(25,8117540287059636330629),(26,67),(31,1335409),(32,1135026966690889852),(36,130868802688602808906743815),(37,999917328266281095),(41,17114259591),(42,75264155630653003640676503),(44,7416482921626991706247),(64,9887945740058032709636),(65,14832468109),(68,761166616981053492),(71,4686035992510108082231),(72,89462576903014139050516487),(74,118759336378420),(76,136903426236500),(83,69823436013043914066395305),(86,1335399),(93,572025880273862750),(96,11274756136),(99,13208364209364596613161),(102,77077913330979720920375458),(111,9334876749648838574212),(122,1279107510351142932),(126,95508275970799701485330437),(128,1148557009375174818),(131,93091014604860055328292869),(137,16040517807),(138,47834258989078),(141,140199813120052),(143,981897982156111924),(144,218259904036963),(145,224307217989731),(146,5111761501465224958596606862622853),(147,9408979020804318355618),(158,6678387956155306352741),(159,1884323),(160,10773348927599370608644),(170,810742502202318980),(171,1026915284316102788),(172,1026919682631049348),(179,4464503913093844607007),(182,10846928735012546469894),(183,17614340000011127101951973209923690502),(184,2662693),(191,1085495069048758447),(192,127005875159175),(193,819750800968704134),(194,1035923583082487942),(195,1035927981128999046),(196,1035927981531652230),(199,3800484190580992712745),(201,98964100489268),(202,11437526295343385714710),(203,70126110063690805383864486),(205,14020340728924063236133),(208,10920724719606218006533),(209,14647097636781151133702),(211,118211795378312),(212,972894627567829125),(219,202326246514761),(220,169882667114549),(221,117110068936756),(222,1436706559140151340),(224,314470925933343350887830331423),(226,1612345298024652847),(227,37783101282028116576247849),(228,138551150149807),(229,113945944395045975534002214),(230,37782916814587380084539412),(231,114860497212371975625351241),(232,102266259734690),(246,99515802632276),(253,32038674262801896899411984),(255,11437233557518980341775),(257,17114095670),(258,1035927981732978822),(259,77380661375804227284615356),(270,93393320049403090404974596),(271,33853833920188962826453008),(278,12544168813478311010341),(280,11363464597822077575188),(281,567642165350694443185681472544201622495238),(282,85270855683383260441160416269662521953833503706935407706760133682467615064068),(284,10939727924),(287,7261835529744121302002566739337220),(289,136904701436071),(297,5387052824445923434505),(301,136905372844263),(304,4605276765716546283459325390420256794281050178),(324,140202632265917),(326,140200551743650),(327,1032478867289171909012273487901),(338,37480611392548597035008028),(340,139100905914530),(344,72542264296175421910327316),(354,1157518020081016917),(356,2150158273188931589491075288940550),(362,1148522920622260386),(364,139650796011693),(372,586853704731496090487578239174),(373,262473514794756239832910438404),(374,98967388880948),(376,127008023060627),(377,887298196832829572),(378,896305396087570564),(381,122060220833990),(384,2089338275129536722866165940396073),(387,11953868503918762827780),(388,11953940561512800755716),(389,11953940565911451246596),(390,631424382328659081766752018552),(396,118761685901495),(397,1026932878649892996),(398,1026937276696404100),(399,124825059254940277282226198),(401,1002763471676183598563062243394),(408,262474421489161483201370275844),(410,734156016010969188),(412,42208039780443733308574319003521589446),(418,421964425907086625676212372463219894296582),(419,1035941177416278150),(420,1035945575865442438),(427,25692625474663923759349768),(431,9335034403677772824780),(432,8707894637619850805385),(434,8120942648),(436,1080925488924762133),(441,633901471333153050184327233708),(442,1148550411634647206),(443,103915996954786),(444,15053020595190753755202),(446,923326993851793540),(447,139652943691981),(448,1657386791655301168),(449,932334193106534532),(451,193521630560333),(452,986377388634980484),(453,841897153395206060936901754884),(454,15054128493345349582879),(461,13429734148748914237484),(465,1153060606586691772),(469,8523422693281852891271),(476,15385147540416294723620),(477,124825649582289029129879566),(481,7181353014),(497,12988021098944072843280),(498,1085487370991116421),(501,131956228104398),(507,421971238626495623837783361260723659489286),(511,3468379745759590383636),(524,14899929286),(540,594280135007961191986527535157),(541,1531276106215890964),(542,7379269655360805707807),(543,520010609877152227081282144818567894564895),(544,122610379292876),(546,1826937),(547,9335169515514951745656),(548,262463237855265752723526688774),(550,9445768898119808245928),(551,16913244367),(552,69827176415294),(563,1603338098971279396),(564,13134644792563807584292),(565,1540278907021221919),(566,1148518521837469846),(567,12544348986602074636308),(568,2555846082063747991168796903096350),(571,968384432145875092),(572,1697926886896574565),(580,14021128846212858257453),(582,1010191111469124477347149619227),(583,1080925489059217463),(584,1153061707239252167),(592,1720444884026351671),(598,47834460315670),(599,1153061707977646263),(605,9408924972109151125670),(606,130857387475107),(608,279807395833728110513388732462),(610,9408924972109419585698),(620,140754200338633),(621,572004985190408223),(630,614090803631809044744690851911),(632,37783433354955437638303817),(637,93091014622876103306788905),(638,1148550412103983266),(641,107599010140683813456879657),(648,13429734148748914294828),(649,13429788193594314162220),(657,7969930299079227113605),(658,140754602672249),(668,207266331328572),(669,13503521126143398363175),(670,13503584177088541343790),(671,1148550411030200482),(673,14020088505353087131721),(676,1148545463832207567),(678,1144046262788341966),(679,1080995317645164718),(680,1144046262788145326),(681,5192925804921273132636621099106478),(683,4686036006803893559316),(688,132503634845858),(692,1603336999258267693),(704,30225949719762040749342724),(721,4612231013361632346132),(723,55313042283380487756636233),(730,93091014604860055328464916),(731,1148550411634221218),(748,74960817064825511073480744),(757,140204444623049),(763,1751936540138848260),(764,3481897),(765,102266461036706),(766,1787965337157812228),(767,886396201694690895436865437737),(768,1751958533056086060),(769,1823994134176776196),(770,1842008532686258180),(771,9924825742699498405954),(772,15385147540416294723604),(773,4612068857384821760020),(774,4612194980716322824228),(775,132506721788067),(776,3547445),(777,38388006918197900137250869),(778,1769972931565568044),(780,15089760920264280948740),(781,15385147569556373020745),(782,3350797),(783,3547409),(784,3099179116718851145732),(785,3252501),(786,15385147559110341443610),(787,631425591254555267487008948396),(789,3350807),(790,250093509127236798688449036308),(791,3350811),(792,193521630560329),(793,3514653),(794,3547421),(795,3383583),(796,3547423),(798,3252517),(800,3350821),(801,64985740206965421769744479),(802,3252519),(803,15385147569556372758569),(804,3350823),(805,89767428043307229095829545),(807,1657386792527405073),(808,3547433),(809,128452426897000134244352014),(810,272377942098479825194458595342),(811,1783483730447679532),(812,14352044320389790793794),(813,1819512527466643500),(814,1842030525603495980),(815,14499618272979467206722),(816,14942340130748496445506),(817,105015642783906),(818,9372026980913873797318),(819,15827855906080488570906),(821,532368624126084912659506700340),(822,4612068857384620294164),(825,1026930671908069381),(826,900766659550552085),(828,7822077086474584399959),(829,93997782959210404992327709),(830,140754603065527),(831,3547447),(833,572023680713433119),(835,3350841),(836,13134545706772720951337),(838,27039163081117694591207198538888223282490434011142),(839,3350845),(840,14462814841979846115358),(842,210023767433310),(843,262470492295739760873408970758),(844,14093884498192559104071),(845,3252549),(848,3318085),(850,98964570103860),(851,3318097),(852,115465993148859566883962927),(853,9150539903954282643543),(855,2150145887743171664255145149112326),(856,3481929),(857,2695289),(859,4464575992129231691817),(860,1878068121400131634),(861,14610298737421724516418),(862,562996686692442132),(863,140204444623079),(864,80273342496875),(865,2271892346101135253292025345753104),(866,959346993972412540),(868,33249260510085932839911446),(869,12282355862),(871,1116992775226073129),(873,14020088513050473570349),(875,1540298698834763846),(876,31133566520765789206003734),(877,4686036006804832837663),(878,1026900988382969956),(879,900800198816596040),(880,954843394345042004),(882,1134987379439861884),(887,23690420280),(888,1143994578694602878),(890,1080944183911415920),(891,963850593599782998),(892,819735405523927094),(894,11363757331797856657444),(895,3449189),(896,309515538334606165947242061853),(897,9187518997882446733481),(899,2089338279360887753965761592606728),(901,3449191),(906,1585329197349003337),(909,1035908187637710950),(914,324041769438182429437940475563401872727102625493098500),(915,3481969),(916,810728206269186100),(918,80273342496784),(919,963870935705747542),(920,13134568224770857803817),(921,126034243243405744561102889),(924,4464621031974131597329),(925,14429905059),(929,1117012568181407864),(930,574469467639091002962252726404),(931,1116993323036344440),(933,37783101282014371540017193),(934,1044962120432017577),(939,69827377741886),(940,1720444884832018511),(948,1878056575655624777),(949,70126110063686956488917124),(953,1491011),(954,36573732668496475066900521),(961,7969898772232433369169),(968,4612194980716322824262),(972,93696437038111870624899103),(979,563016479982190648),(985,51682885672980),(989,1144046262788145329),(990,80273342496798),(1002,8783169755489636329807197258555433),(1004,886458763938100011655152197670),(1006,108210298300736562694332463),(1008,75264155630653002701127814),(1009,544968543952085012),(1010,126035128835740070322806825),(1011,37782068178775651660480541),(1012,1643872141999194156),(1014,13208364209366677250121),(1016,628911624330407346051429580829),(1018,66527097954324),(1019,139649050722388),(1020,1144033067037581462),(1022,116560313360519),(1023,4464391319804625461286),(1024,15385039467770274152484),(1025,136902620250184),(1026,17114521783),(1028,139654687866964),(1030,77380624486820780614983845),(1032,2089338279360887753966861708214294),(1037,77380661380311127124476073),(1044,13577312588992682000429),(1051,8855473082259450224692),(1058,1116992771199787093),(1063,10773389486384832880644),(1064,389300641935232441916208542080267184160785),(1070,1603340297994674249),(1071,125731495342716218153140231),(1076,77380661380308926490812592),(1077,51510140682737276699028744038772883478),(1079,118761685827607),(1081,462801633311871894194208710472142482882564),(1082,76775681952659249403863214),(1083,1878069771338817572),(1084,118761685311583),(1085,32039670540121858879045636),(1086,13134536697925339521029),(1087,1477242805083996168),(1088,93695551301644764466978838),(1090,15385431333716292706372),(1092,1116972980930379896),(1094,1032467684651535479699652378629),(1096,2150190453584585897409895756611588),(1102,16979361820),(1111,6004316229889048867480635468480516),(1119,3689691127350883926025),(1126,886472666585048120431806390313),(1132,819701865049923605),(1138,13134536690778379984932),(1140,11363446580124630523949),(1142,945894395627069980082441085022),(1144,1134989577926180918),(1151,12618036868861838114889),(1152,1540287703248683087),(1153,136351656370261),(1154,14093884498192558907423),(1155,1540282755446382614),(1156,1143983582973763637),(1157,25503432811),(1158,1720444882952806462),(1159,3416421),(1160,1148536666665377990),(1161,3383639),(1162,886458763679696972536913117206),(1163,3383607),(1164,1720444885032951839),(1165,3416445),(1166,3121505),(1167,210015244476478),(1168,68727664902238),(1169,563017030409371725),(1170,231981141728482844655400983932343267865469223761395716),(1171,945879886450947030959788580886),(1172,9445579739234783150174),(1173,122060220833942),(1174,20737409104),(1175,93694961032856553415680031),(1176,186922815889428),(1177,3383679),(1178,3137917),(1179,4686035996356855111709),(1181,4612235519711716933712),(1182,12147720312),(1183,1612349146651205702),(1184,136903760969800),(1185,119305065365576),(1186,309519165776233357734404456468),(1187,25703686200),(1188,136347495833681),(1189,18135842874291025357209612),(1190,141303955308668),(1191,4612194980716322897993),(1192,51682885648406),(1193,69827176546398),(1194,7895778489425612898359),(1195,3121461),(1196,419244492735331102007930362238493387800582),(1197,141295700902008),(1198,1153058408301666473),(1199,77379222268497217418870824),(1200,12282331286),(1201,3416405),(1202,3726665687989050015817),(1203,309519165776233357734605922340),(1204,11363739315200122454036),(1205,51682885648454),(1206,1044962121573015718),(1207,3514721),(1208,8560329700476840435910),(1209,27918057552),(1210,1040450275608436886),(1211,3449173),(1212,115465033918161135642271766),(1213,22884892752),(1214,423385099586273300),(1215,8191327264457543041159),(1216,81919253839900),(1217,1116958683990237205),(1218,977380083239551028),(1219,954868135906754644),(1220,140750106255527),(1221,900801844728102964),(1222,38387896287284599861264464),(1223,3023207),(1224,16711122996),(1225,1116974629257904180),(1226,16979525716),(1227,1080945831702069300),(1228,262470492037476332793191841836),(1229,16979255381),(1230,14429905062),(1231,109959216431156),(1232,1153054008510218409),(1233,7933005284632488460420),(1234,12282150975),(1235,77380144830927622167199917),(1236,945888953394594153323787960340),(1237,2576128490155799620174094440783916),(1238,11437373169657520111635),(1239,15385147574503101579341),(1240,544965795038658580),(1241,15053052129185043718210),(1242,8560262140434176327816),(1243,3416373),(1244,255046175978743030759926603796),(1245,210474592166826171374978236436),(1246,119305065381960),(1247,136347495686231),(1248,940872212773703596302479622164),(1249,250093509754502660037707898900),(1250,46734613446676),(1251,10920724715757725982725),(1252,1531270607113969684),(1253,8818336396986193051784),(1254,3514709),(1255,1085495064887853192),(1256,574473699433006102560051069064),(1257,107598198429891477224464425),(1258,22885113912),(1259,3383655),(1260,170158797070203461017491916287379673071620),(1261,127008023060663),(1262,16979525732),(1263,17248477334),(1264,38387564232372776082063408),(1265,1711436585461194781),(1266,1657386792662114381),(1267,17047404639),(1268,2793593),(1269,1044945626616668329),(1270,115465033918152339079282710),(1271,8120827960),(1272,114860497212376373671862328),(1273,314468810017930061361778638892),(1274,1085478022457639048),(1276,25569468472),(1277,37783433120741866386784285),(1278,64682143422757389191258162),(1279,1157562007659987028),(1280,118756382793749),(1281,954831846116925493),(1282,102770058244431842367676436),(1283,544979540276445192),(1284,2271904730338006202848682145497134),(1285,2150098843603716459575852614696964),(1286,1153058409308422313),(1287,3449161),(1288,7261635013080055775785534513520692),(1289,43985364631560),(1290,423382350337458184),(1291,13208364209366676987945),(1293,68727664787516),(1294,68727664672828),(1295,11363464596172743024676),(1296,11990861078954968186946),(1297,940942028867029695485570416676),(1298,1540300897388240966),(1299,17047404665),(1300,4612235505416387600413),(1301,11437260579666835972134),(1302,13134536697924198768681),(1303,98963630465076),(1305,89464237146016167670128678),(1306,208915733127276),(1307,1531270608053510173),(1308,11363937474133482684436),(1309,68726725148732),(1310,2793566),(1311,8855464076159572877366),(1312,69827377856606),(1313,9445818464106941358256),(1314,65289669028073076425818245),(1315,38386604821516065691836447),(1316,3514697),(1317,193521630560273),(1318,8523364145387318870070),(1319,1531279404348096585),(1320,1711436585125765173),(1321,209462669901844),(1322,14021056788617746677780),(1323,13909227868335211053076),(1324,17614360195764928077432756408097587204),(1325,1085493418036633764),(1326,8523373153686153199785),(1327,8412616116498780954676),(1328,954810955395948567),(1329,8412616117598292582454),(1330,1711436586065436741),(1332,13208440781556264263750),(1334,118761685827731),(1335,1477242805084012552),(1336,1612349146651058246),(1337,23623065631),(1338,1477242805084012612),(1339,1711436586065731685),(1340,14094852773211485429791),(1341,4686036011201939824671),(1342,69827377684540),(1344,15237506057473788264470),(1345,114861087508182335874703428),(1346,14093884496544566927454),(1347,563017029939273757),(1348,2150128559605231334346751075393563),(1349,1878069769795043388),(1350,62129789599792),(1351,62129655382064),(1353,1157552658925797512),(1354,126033652947593186630729748),(1355,13422698577),(1356,1720444882952634419),(1357,2883807),(1358,69824827506758),(1359,968372886065676340),(1360,116556756148308),(1362,140754602672223),(1363,229256563998828),(1364,89464237146016167200342024),(1365,4612194985665198948420),(1366,15385147554160190070813),(1367,15790975910037904859156),(1368,1153058405146722376),(1369,37480611392548597034950684),(1370,9187528003976283455560),(1371,140754200363209),(1372,17114538167),(1373,140754200363223),(1374,1157564758922084464),(1375,4612068855185597153309),(1376,3121509),(1377,900767759733424183),(1379,896316942033502340),(1380,1026875696461004855),(1381,1144046262788087982),(1382,314470321470415540720478142508),(1383,15237474527328594370598),(1384,100609542119447),(1386,1035946675980918952),(1387,3800421139085892173844),(1388,127558852092039),(1389,13577312605488510509093),(1390,206716306628649),(1392,517249969098023311461261407400700556984364),(1393,140754200109225),(1394,9371765743541136334889),(1395,1121496371095347241),(1396,8412535051706494820393),(1397,202317723689008),(1398,13134644792563942072388),(1399,732897077063346537469573406737),(1400,3800484194429417726025),(1401,124830114018639879542071318),(1402,128150748948012475185659933),(1403,12282282007),(1404,3481957),(1405,1153058409979633880),(1406,127006345191599),(1407,563017031751270456),(1408,68727597588540),(1409,69827377963068),(1410,127008023060630),(1411,36573474423080044110192671),(1412,4464575988282216226838),(1414,544987237797478422),(1416,17114259622),(1417,572025880273731646),(1418,8120885279),(1419,3407993),(1420,8855473099851636269140),(1421,2656412220204165152772),(1422,12101573059248096681992),(1423,386578382675346380550001040468561434411025),(1424,4686036006805302804528),(1425,12101424440460393652241),(1426,3121273),(1427,1148557008704086178),(1428,633902378027301561432032952454),(1429,1612349146651205670),(1430,1157562008867946598),(1431,70126220906302428157116551),(1432,13208377720165357772847),(1433,1612345298226036774),(1434,13208332683068834390054),(1435,17114259606),(1436,1080980464439009321),(1437,38387564200851427920691238),(1438,1116992766971650089),(1439,37783101291044110716018729),(1440,1135007169977704471),(1441,76169041809062504962891829),(1442,9298185943824139460677),(1443,13577614348312811831344),(1444,1657386792527462417),(1447,574473699433001609407595872390),(1448,4464364293807875080200),(1449,23623360603),(1450,572008835427319828),(1451,77078171589914098054824056),(1452,71637415128336662732808358),(1454,13208332681418425950249),(1455,1720444884026318879),(1456,1148536666665377993),(1457,115463853326510728799461423),(1458,122060287959063),(1459,93694961005834405560000519),(1460,140204712902846),(1461,13208440776058035019846),(1462,23623245901),(1463,1720444882952609823),(1464,131954817769489),(1466,1035925232349929606),(1467,23623032863),(1468,208924121587772),(1469,1878069771674361892),(1470,38085074311364760144543774),(1471,1657386792527716423),(1472,25502392427),(1473,208915598377019),(1474,208915598368797),(1475,138553432187084),(1476,1720444884831576111),(1477,972895729294057607),(1478,307042983687519092713074475052),(1479,1040453574210543817),(1480,262460819671553603842240454660),(1481,1080981018557595760),(1482,999917329072070806),(1483,1148557009375576286),(1484,195720251220004),(1485,1148557009375445182),(1486,140754602934455),(1487,140203907596471),(1488,93693817303195487094300710),(1489,70126183859670450447646854),(1490,208915598286893),(1491,1878069770868924493),(1492,1612345298024325127),(1493,1612345298225864751),(1494,9408974517205159870566),(1495,1121506819946389668),(1496,4464598511229094789156),(1497,841831266974903526344485814276),(1499,76774722393147462594117704),(1500,38085074311364760010285086),(1501,77380661380308928101482672),(1502,1603340847884836932),(1503,210015244607582),(1504,69827377872927),(1505,141295700902000),(1506,9445881516150925017278),(1507,1071984270166909129),(1508,1148550411634532553),(1509,13208364209364797939719),(1510,56494725401866776300593047678700650502),(1511,114861087508179586625601596),(1512,108312969494662),(1513,9150125544197973491765),(1514,1657386790648406055),(1515,1040449725718405270),(1516,572025880273469471),(1517,14093884498193834369118),(1518,140203236188329),(1519,140204444467383),(1520,196819762864198),(1522,6288235297788053273067978110517266),(1523,24093073464),(1524,14021056788617746849869),(1525,2271899778577775274351287710793772),(1526,13577366650333441073225),(1527,9445818460806795624557),(1528,1040453574143320214),(1529,1148550411634647238),(1530,186923084324932),(1531,139104864895076),(1532,1116985623434682453),(1533,12101519016052702380037),(1534,1715930838434857028),(1535,13208332683068297371689),(1536,999917878961823879),(1537,1040453574143418569),(1538,1144046255136964661),(1539,886432171481282684980134993958),(1540,23624032350),(1541,72846304000439192561197192),(1542,139652204585044),(1543,139654889177183),(1545,69827377463327),(1546,1153061708514517214),(1548,2941239),(1549,14942434715137905098818),(1551,7464832944337904382840132078010414),(1552,13577366650332836921392),(1553,23622950929),(1554,1026875696326549525),(1555,4686036011202409644088),(1556,15385399777732575535172),(1558,208915598770267),(1559,574473094970082794893887996036),(1560,8560329690579020873862),(1561,8560262142083443769477),(1562,574473094970082798742581878982),(1564,51682751430676),(1565,9445881515601102094542),(1566,1860118046267383895),(1568,8191327264457543311495),(1569,1720444885033402462),(1570,1153061708514181295),(1571,1144046262788169902),(1573,13134644785966536564809),(1574,122060287959111),(1576,277331515718200808123054522372),(1577,139654687866980),(1578,93695551301644764265496583),(1580,3992146471252161624255490651304732565120294978),(1581,193519415844895),(1582,208923115102268),(1583,1148538315999994054),(1584,1148550411634417862),(1585,631416522428858316608166658086),(1586,2891897),(1587,991326),(1588,136905171468519),(1589,1076486768202145926),(1591,3088737),(1592,9187564016281567674422),(1593,136905372663977),(1594,136905372664009),(1595,193520355319825),(1596,4686036006805302992976),(1597,1914091971422060592),(1598,1932090974889607188),(1599,140204713033911),(1600,16710926364),(1601,12101519022649973981192),(1602,1044961020786016365),(1603,77380144830940816776732848),(1604,9445854488501685108808),(1605,15975623494759893843988),(1606,92364413149224),(1607,572025878461456413),(1608,25569247312),(1609,563017029939494972),(1610,8120942672),(1611,66526762311697),(1612,122060287959223),(1613,8486470664937690030214),(1615,572025875709812765),(1616,69521204589664904475230342),(1617,563001636172505117),(1618,68725785649212),(1619,140204713033918),(1620,66528037552201),(1621,9408960992659094560936),(1622,1143983580289343509),(1623,136900472963112),(1624,4685896379820604301341),(1625,118761685827767),(1626,1148554810352140457),(1627,13208377720165357969481),(1628,14093884491596093440062),(1629,3375225),(1630,991312),(1631,12618716929997757128759),(1632,8120770577),(1633,8523816991),(1634,92367500550184),(1636,8121098313),(1637,563001636306780182),(1638,118761685573767),(1639,1720444882952609847),(1640,136904768807023),(1641,1531279404348022804),(1642,1603340847884836900),(1643,14429962423),(1644,4686036011203483385912),(1645,314470926228392185669124931588),(1646,15089819494550180372486),(1647,544994385696587814),(1648,69827377872990),(1649,16712081609),(1650,32644797613768524266119209),(1651,23624147024),(1652,314467903544966805623409025044),(1653,47834259185695),(1654,119311306784854),(1655,9187518980837935972488),(1656,206716306645045),(1657,9187518998432269648040),(1658,127005875314838),(1660,93090424327065744601137181),(1661,193528543764630),(1662,27918278712),(1663,136903760986196),(1664,959377232891134100),(1665,9150634525732254580777),(1666,2924853),(1667,118761685901462),(1668,1148544913069760719),(1670,13503584177088541343783),(1672,122060287959175),(1673,1026923530653311108),(1674,132504641413286),(1675,279808000370424893023302664236),(1676,136905372786904),(1677,118761685434489),(1678,9445881516150320914622),(1679,4464607518428148318264),(1680,15385134050509878386741),(1681,11363464596172743024660),(1682,93091900341310668878880788),(1683,9335137998565172445353),(1684,118209647952019),(1685,206716306645033),(1686,8892303535410215682217),(1687,1711437685778194461),(1688,140200014823574),(1689,1121528263174127700),(1690,1711436586065240109),(1691,252559716987521837668862312452),(1692,139652943814862),(1693,15385147538217070116909),(1694,113944468601473584639393799),(1695,14647106643980540108804),(1696,23623360543),(1697,1071983720276877513),(1698,1697925787183620173),(1699,262463237744553761983627837444),(1700,8412679160296561352741),(1701,13134536697925339783204),(1702,138551887888465),(1703,11437445230550093045801),(1704,2150158272886700134584118252052486),(1705,4464364293807875063816),(1707,56826647007791321735487001621160362056),(1708,247607956756593339174915981316),(1709,262460819745340580137078677510),(1710,1153061708514517182),(1711,1657386792661884976),(1713,8377269068684285226894576910385174),(1714,55313042265361691200700503),(1715,36574064790940300272254998),(1716,999917878961954963),(1717,118761685827705),(1718,1720444884832075863),(1719,1720444885033402455),(1720,6678284371163511169097),(1722,12101573059248096878609),(1723,20771682440423528494610438377968091180),(1724,846844682090599971607034609671),(1725,13909417055807471452239),(1726,1477220814515675153),(1727,9187527987483609169974),(1728,12101573059248231096337),(1729,140754602811575),(1730,120960574890117),(1731,37783101282028116576215081),(1733,4464494902595920625684),(1734,130857387474983),(1735,30528513261094473547677716),(1736,1535789601179033617),(1737,1711437685778645052),(1740,1121515615501746216),(1742,8121098257),(1743,122060220735638),(1744,92367097372725),(1745,1711437685778686053),(1746,89462761406485872389701668),(1747,1044935730206654600),(1748,140204444598462),(1749,17614339905927684190041041413173665798),(1750,89464975227449398050234376),(1751,1540282755446136851),(1752,14610330271413866733609),(1754,118210252169382),(1755,130857454854183),(1756,140754200436937),(1757,15237582624166085640230),(1758,24092852304),(1759,1612356293946564646),(1760,1148550411634647175),(1761,47189743978921096183509524786616369169),(1762,106394917944551474583699550),(1763,3514462),(1764,4612194980716926902345),(1765,11363739317949035880468),(1766,255046176605959352513418666025),(1768,596742111554383391329491157126),(1769,1711436583045472316),(1770,193520355368977),(1771,12101573059248231096327),(1772,208915598770227),(1773,93091900048575593386975273),(1774,193520355352645),(1775,89463204128345290686382087),(1776,1148538315932745878),(1777,122060220833975),(1779,140204712902839),(1780,9408979013656820613174),(1781,12752183459),(1782,3657476037802967013552518815928230494878187526),(1783,93089354384378223936118804),(1784,8523817047),(1786,819754093932625941),(1787,900818887225442325),(1788,1144013269855019029),(1789,1035883995092918293),(1790,1085495069048594558),(1791,1148518521837502626),(1792,9408879909722651959458),(1793,1080956828496298056),(1794,14315123807345938309124),(1796,1540282755714834454),(1797,51177732217273365512439038432784826374),(1798,93696436745360302525505577),(1799,107602810147447198309589033),(1800,100616857993366),(1801,93091014622876103441031209),(1802,23623245897),(1803,93091014604860055328366597),(1804,1022569605757958913582919131167),(1805,16979361822),(1806,1603389776487833701),(1807,126457259802705),(1808,139654956302436),(1809,36573474423075646063583254),(1811,125351909687377),(1812,92362802389045),(1813,1121528809709142152),(1814,108202661339699891323461673),(1815,13134536697924534214661),(1816,767586900635487151066496557109),(1817,8783169831047500055721520677691433),(1818,23622950985),(1819,6936816843473492813817582807203844),(1820,124826276812127629019258942),(1821,132502493880392),(1824,1085478023397236905),(1825,14093884489946221633567),(1826,8892235963821471334536),(1828,812186592452325406393152118854),(1829,4464382312055480492051),(1830,61146779968482434510751544350584733742),(1831,38387859308202767600246822),(1832,4464607518426269147177),(1834,3099179117818564100100),(1835,419245490366227132103114929496340761387014),(1836,140203907670199),(1837,9445818437715709149338),(1838,972894630990495877),(1839,8781695141205104771240),(1840,945851479941213921694813511790),(1841,69521425955105635424600263),(1842,1153060608667254957),(1843,1153060609002799277),(1844,139102583685172),(1846,13134568225872584286281),(1847,3434484920534732819563188177372518783377358854),(1848,67103352950414751847989380),(1849,1139528367697477686),(1850,614087780099689331463759888520),(1851,1044962120633180246),(1852,37783101282012172315336733),(1853,37783470270965980770877486),(1854,7707625168553632251807081982967837),(1855,136903425556564),(1856,9408843898519966613556),(1858,113945058982852335593922598),(1861,54504919637412299927791182603600052273),(1863,14020088501502648746021),(1864,108210962383546307593183300),(1866,186922681139219),(1867,186922681409555),(1871,5387052824449413259317),(1874,118761684983879)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21043638c3d04b5 0x20f41f6818f149e 0x20ec2c2883f0862 0x213442489910376) (w 0xbb440a80950236 0x159204ac095130a 0x15ec5fe411b8432 0x2540c988468433)) (q (w 0x347a0c9c001012b 0xba441f8321090e 0x290c2b985270a2e 0x2542cb86cf07f2) (w 0x64c41e8bc91082 0x1c9411a425b87ce 0x21f450b84a917fe 0x1cd4742890f13ae))) (q (q (w 0x121c2cf87410e6e 0xe3c12d84d5107e 0x1b3c2aa8843106a 0x594217834b0b2e) (w 0x21345e488411066 0x8d604a8193107a 0x96e0b28c4d1665 0x149c62f83211ca1)) (q (w 0x1464434856d023e 0x275c12d883f09aa 0x165c367859f0e6a 0x2545e488411066) (w 0x64c41e8e810a7e 0x8a429f425b8fb6 0x20f43ed8e8104b6 0x296c41f425b8326)))) (q (q (q (w 0x664293812d1656 0x96c11a821109fa 0x1d0439a865113ae 0x2f2442081650b3e) (w 0x20f442687db085e 0x20cc2cb86cf0326 0x2bbc3b74235812a 0x1f6c10885b71082)) (q (w 0xf24242425b812a 0x199c046843a85d3 0x180432c85f70516 0x67431d87dd03aa) (w 0xbfc1a788af1b5a 0x19fc39f8843106a 0x1cdc4b187410ca2 0x5942cf873513ae))) (q (q (w 0x2342fe428b864a 0x2fd420186bb138e 0x15ec19282650516 0x12ac5e5857d0aea) (w 0x21040b284a71ace 0x145c2b785270a82 0x19fc4218835107e 0x1cdc4b187410ca2)) (q (w 0xe3c2cf873513ae 0x15cc2a084ea8517 0xbf46be876e85db 0x2924174828b0667) (w 0x194412d873f12de 0x165c367859f0e82 0x20cc11a8839012a 0xccc41c428b909a))))) (q (q (q (q (w 0x150425f856c85d3 0x2f41908de08667 0x15146b384ab023e 0x21040b285dd0a4e) (w 0xcce74085190666 0x14fc19982e9107d 0x292412d828b1d02 0x1cd439f865113ae)) (q (w 0x8d441c859f0e82 0x165c3ed88330d9e 0x64c41e884d012a 0x64c41e884d100a) (w 0x8d61f38c868327 0xc6a12dccc10edd 0xf2465e428b8b22 0xc6e2178c9885d3))) (q (q (w 0x15fc1f88a0b04d1 0xd3e1de89108667 0x2520f1c1e31c01 0xa2c20443bd85d2) (w 0xfa64f4846e8517 0x10ee36781651c9d 0x1fa2237c58d1095 0x128e5c685130a6e)) (q (w 0x29a183c3db060d 0xc1c52f8a11085e 0x75440a85650792 0x19644cc869d0262) (w 0x125417b802d1bba 0x14c429788370982 0x210c41a8555087e 0x16c42ba85d1199e)))) (q (q (q (w 0x212c73482bf0b9e 0x1cd44eb8737121e 0x1cf4393873f12de 0x24144c888490b32) (w 0x14ec0e540a78916 0x34b440a86cf0876 0xf241d8865f0e32 0x212412c8843106a)) (q (w 0x17442178483108e 0x39a415f85cf0b62 0x166439f896f1096 0x297c48289911092) (w 0x75617b80a70916 0x20ea183c90508dd 0x128a0eac30703aa 0x75424a849903ba))) (q (q (w 0x17446678843106a 0xafc2e785b10aea 0x21242cc8737121e 0x29e05389051322) (w 0x377424a839308f5 0xafc2e78575014e 0x1cfc4b78737121e 0x24144c888490b32)) (q (w 0x7565d48c54814f 0x20da183c02b05d5 0x1292237c5271a86 0x15ec20f84958642) (w 0x130c10584b88947 0x12c62a685510676 0xdb2260c06d06d5 0x36743b744df97a2)))))) (q (q (q (q (q (w 0x24cc05387b689d7 0x162c41f85990e6a 0x47c5b0884d0d4a 0x16e44c888491cd2) (w 0x144c18c88328a27 0x213208fce69023e 0x213218ccc5f0d4a 0xc6419d8a111876)) (q (w 0x162c41f8e6908a6 0x275c63383850aaa 0x212408f85990e6a 0x30ea08fc5b91322) (w 0x25bc508884d1536 0x166439a873f13ae 0x15542c5883f0676 0x26444248e6906f6))) (q (q (w 0x35ac73443198b72 0xc642dc89911092 0x32cc419411f823e 0x24cc50880a7814e) (w 0x39a42cc873513ae 0x2644424858b107e 0x17a442684650b72 0x39a421787b7023e)) (q (w 0xc661bd837e823f 0x16e44c884451091 0x144e2718d2686ff 0x149c5cb8d411099) (w 0x1cfc4eb896f127e 0x162c41f85990e6a 0x2104190811f108e 0x2124734837f0676)))) (q (q (q (w 0xdfe3db85b91322 0x107a289c5131029 0x39a42178e6906fe 0x14ce217841e8a2f) (w 0x21342f381930a25 0x163441d811f108e 0x145c74083e70a36 0x47c4238e69109a)) (q (w 0x20fc0538e68823f 0x166439a893306fe 0x2644424811f0b16 0x39a421787b70b72) (w 0x100a053c11f0d4a 0x47e0a082ff0052 0x11841bfc3cb08f5 0x12e222804a8807))) (q (q (w 0x1dbc0258cc11071 0x20f2025c09500a2 0x1edc04a804b162a 0x32f41f088468097) (w 0x254660883913ea 0x12e3b7804b00d6 0x9d2028c3430849 0x35c212451381b6)) (q (w 0x20e4214833d0a2f 0x361418c8b868a37 0x205403b81a70e52 0x17242298c270d9e) (w 0x14de053884b0b2e 0x34b441f866b108d 0xc4c174859101e6 0x20540d38729016e))))) (q (q (q (q (w 0x9642cb842b0876 0x300c42080a71096 0x96415f853708ca 0x2054232843a8a77) (w 0x300c420853b00ee 0xafc12c85970a6e 0xce05b80328877 0x212436783dd13dd)) (q (w 0x161c40a876f1072 0x2a7c06c807100e6 0x14dc2158d1a8a6f 0x14ee02784248a6f) (w 0x108c19084531429 0x14dc0dd454d884a 0x14de22c89988377 0x12a22d2c25b0129))) (q (q (w 0x165c367816517ce 0x24fc4c7855c8ba3 0x1dbc2f283e10a4e 0x14045b08c3b05be) (w 0x174440a8d2d108e 0x107419d8841090e 0x21340dd836b0642 0x2543db80d70876)) (q (w 0x10ac1de80d91066 0x20fc053884b0626 0x2a7c2d288390b22 0x10ee2c8883e877b) (w 0x2dc17a825b0a35 0x6ec3ed81a701e6 0x2541de842b084a 0x96e0ed849a8377)))) (q (q (q (w 0x316a1dec5ef1789 0x246c5e7449b8796 0x1574391851b921e 0x8342a845d18a02) (w 0xcec2688c2e841b 0xcec26f455180ee 0x39ba26fc42f05e2 0x17042e2857503aa)) (q (w 0x19fc308891b13ae 0x1d0439b8735013e 0x9e4117859b0fc6 0x34437045e7853e) (w 0x127c62c466781aa 0x24035876a8cd7 0x10dc21885890fc2 0x162c4074685899e))) (q (q (w 0x1a9600d86f48d3f 0x60235ac03f100d 0x266c41046e381aa 0x2a435e46f5903e) (w 0x27f446246bd957e 0x1e6a386c8a7107a 0x224c451871d957e 0x2124000883c8e4b)) (q (w 0xfbc31247299076 0x1cae2198e5c8c4b 0xbcc35284c906d9 0xf9c1b8478f85ea) (w 0x14862908e648f2b 0x15ec48785690b7d 0x15dc28687371236 0x29241298c828b7f))))))) (q (q (q (q (q (q (w 0x1fac3eb8d2b0e7e 0x12f45e484cb0642 0x1fec19a8dfd0a82 0x3400b85c9015a) (w 0x1f7c01f88070026 0x3a7c407425385a2 0x4d4308858d143e 0x132c2cf87d70e82)) (q (w 0xcd43ed8dfd04f2 0x261c05685950ff6 0x4c00680170b92 0xa343ef803f100e) (w 0x43f944bd85a2 0x94e14684bd04a6 0x12f65998d0d127d 0xcd23d8c3470849))) (q (q (w 0x17a46c1403f807e 0x1f2e71d86b4866b 0x1ad2040c1e10101 0x364397460f8c1e) (w 0x1f8613b8ce48e5f 0x383211ac4d50469 0xd044b847e984ee 0x1af614f86bc8683)) (q (w 0xc0211fc22f047d 0xbf4400430184ee 0x1613b80049003 0xd12119c9b70465) (w 0xbbc1994345806a 0xcce5cc843e85df 0xff42008b81060d 0x10fe4ea83fc860f)))) (q (q (q (w 0x287a403c00f0d49 0x184414e8d9303ba 0x203e39b891b0e82 0x20de17a8cb30df1) (w 0x22a2457c5ad0b81 0x198c13849059336 0x24e65d081989223 0x22544b8ccc10ef5)) (q (w 0x33042c9877c930b 0x21e423f498f9ae2 0x1b7c2cc873f12de 0x261405880b5131e) (w 0x99a43cc0ed0002 0x25b2143c287050a 0x2d412b496d8986 0x8c00f862c930b))) (q (q (w 0x192c50f819d043a 0x4d4243822f02ca 0x20ac6e688da931f 0x22aa4c8c861119e) (w 0x1a624eac99b0b1a 0xebc62146998766 0x203c2ce49f78762 0x117c64a480f84f2)) (q (w 0x398c20f49fd87c2 0x28562bd8c7c9423 0x24524ddcd8f1375 0x1d0439a867f13ae) (w 0x285e0b2859f122b 0x2cda50cc0a90f59 0x447c4a3181a2 0x299e182821c94bf))))) (q (q (q (q (w 0x6740cc821b1635 0x1e246c88a3694d7 0x29fe1f687ad0fa2 0x23d452f85891096) (w 0x1ac46be87889523 0x228c5a28a4f0d9a 0x234c41783ed19c6 0x2a4652f8a910b0a)) (q (w 0x237a551c3e10f11 0x161438188d315e2 0x228c52f8a910816 0x2d040548ad68e07) (w 0x39c46f8b370f5a 0x17ac65a86bf1146 0x29fc47a8a5f1522 0x36e43818b428bd7))) (q (q (w 0x297c54888eb058a 0x23f422e8a7f11ea 0x23ac54880890bd6 0x1c0e6a689ee8bd7) (w 0x9e450f844912d1 0x29fe2f78bba94bf 0x2a4606b80d30dc9 0x38e45678ad1082d)) (q (w 0x2b16194845d1226 0x2b3e05a80b1158d 0xcf4568c4450841 0x10bc05886e515a7) (w 0x22d42f588c51522 0x2f1a56fc0b50b2a 0x2e8c61981b50ace 0x2a8c65e456789c6)))) (q (q (q (w 0xcec5d14aa391ea 0x2a8c2b3c4e30ace 0x36406b8a910292 0x17ac462842f08ee) (w 0x2a8e03b8595116a 0x2a8c2c48adf11f1 0x412551c58911f2 0x32f256fc4230886)) (q (w 0x2a8e5518aef9a9a 0x24f2585c80112e5 0xfc434b4aa39546 0x2c3e203840107de) (w 0x2312493c2bf124d 0x1cfc4b785eb19f6 0x1724478827b0b3e 0x165445a8aa3105e))) (q (q (w 0x29146a648f1927a 0x11d423e80410792 0x2916229841d08e6 0x285c46f833b0e05) (w 0x291413d841f0642 0x9ec2cf873f12de 0x36454880e510ca 0x17ac46288f1017a)) (q (w 0x22d449e8aa3105e 0x10bc57747038b2a 0x24f42f588c50e06 0x319a381c595116a) (w 0x1c0e49e8703181e 0x56c0b2837511bd 0x23c64f3847e86eb 0x3042d481c71379)))))) (q (q (q (q (q (w 0xf1c2a78bdd095e 0x19f45ce88c50226 0x161445c85970b06 0x17b42c388a70aaa) (w 0x8bc71489b8895f 0x21f443d467d8152 0x293a43ec57b1896 0x18ac5f24a178af6)) (q (w 0xfbc1f883791356 0x5e46d3462b8afe 0x230c64b8894948b 0x1212548c4e109c6) (w 0x165c04a4aa387c2 0x2bbe10d876e812b 0x166439e8727168e 0x2cce28080951092))) (q (q (w 0x29c41c86b31ae9 0x20e441d82fd0ede 0x212c73480a70376 0x1ace04a88491666) (w 0x129a599c1bb1cd1 0x26ca0b0c52d02c2 0x29da5a1c501185a 0x140461689990b5e)) (q (w 0x15043f68840968f 0x36340ce47ed8a4e 0x118c4cc4137826e 0x150c5608e6c9697) (w 0x37247528790969b 0x2d6e2a785e48f23 0x1c5c1bc85111859 0x2e1e0328bfa96e7)))) (q (q (q (w 0x2e1c0328321026d 0x17242f78192826f 0x7cc0fb84aa8327 0x11ec1c985bc8957) (w 0x2542cc8848970f 0x211c5cf884c972f 0x11fc551845308ca 0x1dbc5cb873f12de)) (q (w 0x119463b4b978f6e 0x1cfc4b787b70ede 0x2e5c367859d0edf 0x29c41c80951092) (w 0x205441d8193109a 0x2e7e48c87b69733 0x24cc4198b991096 0x64c426859d0e6a))) (q (q (w 0x2e5c40a86cf1076 0x38520c9c0951092 0x2e662d0873f12de 0x20543678193108e) (w 0x2e8604a8849172e 0x310c15e8d4513e5 0x12842d58a350a12 0x29c237884b19b2)) (q (w 0x20d44218ba11072 0x1acc41f87291066 0x1cd449987371236 0x1b3c0c988470b42) (w 0x2544248b97102a 0x2df432e838c88df 0x5c442744a1850a 0x6645fa80210612))))) (q (q (q (q (w 0x5741c08471033e 0x77c25082150576 0x20d442185c10b7a 0x194400086b31066) (w 0x1cdc48d89630e82 0x1cf4393873f12de 0x21245cb86cf0b42 0x20e4053884b012a)) (q (w 0xc2434d8db082e3 0xff4183802b0702 0x15dc2d685af0802 0x128657788148703) (w 0x27ce011802d1aa5 0x1c9c2508a2f0ac5 0x1b3c42385a10e7a 0x2544248b97102a))) (q (q (w 0x5944b688408943 0x28be5cb883302b6 0x12842c085590121 0x8dc20083fd0056) (w 0x5c4132826b0afe 0x20cc42183810b7a 0x258c3a086510cfe 0x1cf439387371236)) (q (w 0x21245cb86cf0b42 0x28bc053884b012a 0x211c359883f1072 0x258c4f84091902a) (w 0x5c62d087371236 0x30b42de8577060d 0x1964350838a846f 0x84427863b0c7e)))) (q (q (q (w 0x8dc2ad819f0332 0x5c4048847b079e 0x20e4053884b145e 0x1acc41f88351086) (w 0x246c4b187410ca2 0x168439f896f0e6e 0x2e5c40a86cf108e 0x2e62048c0951092)) (q (w 0x2544248b970d9e 0x46e284811a82e3 0x1ca423781710121 0x205441d8193108e) (w 0x56c25d4091812a 0x386418f83211082 0x20cc064845f082e 0x244c5cb80950d9e))) (q (q (w 0x211c0dd883d0f6e 0x16fc50541718d66 0xc7c5868daf056a 0x1edc064845f1c46) (w 0x1fb47168841026e 0x1acc42381711072 0x210c0dd883d0876 0x1d043288091106a)) (q (w 0x292439a89d71226 0x20cc424859d0e7e 0x2e5c04a88150d9e 0x24cc5cf4137909a) (w 0x20cc2ce873502e3 0x2544248b970d9e 0x2ccc4258137102a 0x5c441940918122)))))))) (q (q (q (q (q (q (q (w 0x1cd4053884b172e 0x29e04a88490b32 0x4de15f846508a1 0x29c41c876f0b31) (w 0x1eda053c0951092 0x166439f896f16ee 0x21220b8c0951092 0x20f20c9c09518ce)) (q (w 0x64c22981711b3e 0x8ac2658a7e8377 0x6ec2d28838846f 0x1c40a28dd08377) (w 0x14fc0df81bb153e 0x2e5c3ed804b0456 0x20f4053884d0122 0x12e0c9845302e2))) (q (q (w 0x212402584eb108d 0x1340c4404b812a 0x51c048c1ad036a 0x102204ac22709ae) (w 0xe1461d40a7873a 0x158c0ec81fa82e3 0xec44d541938aba 0x372c48685cb0536)) (q (w 0x1d0439a86111266 0x15dc1f7859d0722 0x2a451b8279080e 0x6ee4b7847b139a) (w 0x76646389e70ead 0x95c0758e4510f1 0x1fcc0ec828d0286 0x163c38182b30456)))) (q (q (q (w 0x230a0ecc595114e 0x7664d081d90b12 0x371c2b6875318b9 0x3342a384531522) (w 0x1f0c3bd8c13118e 0xddc149822b05b6 0x163c38181d90fe6 0x1854340827e83b3)) (q (w 0x77c14c8201057e 0x33843778a1b08a2 0x16ac45e88f11482 0x1e7c4f387c3118e) (w 0x230c2f7818b0476 0x7642c787030bea 0x7ee2d589fa83b3 0x57433f86511271))) (q (q (w 0x150425f8e5e844f 0xa661bb804a84ff 0x12a1c0c1650ffd 0xab4025438b8b1e) (w 0xec62c68904873b 0x2a1221dc47516ad 0x35c028446f94d2 0x3242bb811480a3)) (q (w 0x1e7422f8855150e 0x1e32250c7c10132 0x8bc71487e719d6 0x161445c44bb87da) (w 0x13ae46088211b0e 0xa7c51b85771439 0x142624286e912c6 0x1ba430d85599902))))) (q (q (q (q (w 0x2cdc60283db090a 0x2292275c4eb01b2 0x1efa2adc8f719c6 0x32aa2d2c7cd19c6) (w 0x117c3df45bf85a2 0x1a062c48df68c37 0x25041f689630802 0x1a862cb89bd086e)) (q (w 0x1a0621b86811281 0x241c359c0bd166d 0x12c697855b0c36 0x273448987530b12) (w 0x1e6c34084010d8e 0x266c2f5843707da 0x186e4a08597137a 0x32420986a10da9))) (q (q (w 0x25041f685a508be 0x214a340c597137a 0x186e21b86810c36 0x228c4cf8c9f0b49) (w 0x16fc2c1855b0f36 0x17d42d484e10b2e 0x872340c89f0c36 0xa7c33e824d0ce6)) (q (w 0x8bc09a879b1bee 0x161c4cf88a31126 0x1a0442985830b12 0x1384269881d112e) (w 0x17d468c85a91132 0x1a0630d8597113e 0xf1c10381c90a9d 0x26441598da90bc2)))) (q (q (q (w 0x16fc02588611c52 0x2b8c2c48ab5099a 0x160c2c385850b52 0x1a04671861b0bda) (w 0xb9412181b2840f 0x139467185870672 0xf1e2c4804a85cb 0x12c3d48c9f11e9)) (q (w 0x81c2ad85a50b12 0x81e3408ce30b06 0x156e46285eb1169 0x26e20b8c47302e1) (w 0x169611785b514ce 0x34d230dc39b080d 0x622340cddb12ae 0x11743d946a18412))) (q (q (w 0x15cc43a856c8d9f 0x8040228d468ae7 0x2ac228829d052e 0x29f467089510146) (w 0x11743678a9d0b56 0x2e1c4d546ef87da 0x246c2d5880f184e 0x167439f896f0e6e)) (q (w 0x1f74329472984f2 0xaf40ff853502d2 0x5a45b186528eaf 0xaf615e81ff0a6a) (w 0x14d62c6899b1161 0x1dbe14b85af15fd 0x99c14381f91565 0x340441547b784d2)))))) (q (q (q (q (q (w 0x233c2cd87370fca 0x109419e8b930b22 0x79404147db885e 0x4b40ad80390356) (w 0x1cdc33f83b904d2 0x20aa01cc22f0e82 0x166c39b80390fca 0x1a9446783131b0a)) (q (w 0x38406980d70b22 0x9e43ed80bd01ca 0xe5c628403991ea 0xee42e284930107) (w 0x2ac21f891b1a76 0x167430585770e6e 0x796117827915fe 0x340405e81150f99))) (q (q (w 0x2bfc2bb87e51056 0x233c47a859d0e6e 0x1844124809d0b22 0xe4460859d0e82) (w 0x9e444f81e51162 0x81c47988f5045e 0xb42498c508073 0x258c4d885a3080e)) (q (w 0x79613c859d0e6e 0x23d401c829f0f51 0xcec26086a48073 0x107a260c42f05e2) (w 0x182e217833b1536 0x65413481f914b1 0x33ea3edc22f04f2 0x182c46d87db017a)))) (q (q (q (w 0x28dc20383f1005a 0x372c0ed87a9052a 0x220c47183691362 0x19fc29a88c1085e) (w 0x1cdc4b187410c22 0x9e42ce873f12de 0xda42c688b086d3 0x182e239842286d3)) (q (w 0x81c47983690071 0xfb42474039913e 0x165402543699182 0xe41b488b1091f) (w 0x2c4069847686d3 0xcf406b8ad08fb7 0x177c47b47ed885e 0xb6c47a820b1826))) (q (q (w 0xa4c15682e306ee 0x2d40a482570356 0x1ad43ed87ed0d4a 0x380c02587cd11e6) (w 0xda401c8207113e 0x3842218422901f 0xa4404b8103085e 0x1fb4352409784ae)) (q (w 0x25c0a488f30fb6 0x203c16e82e10bf6 0x12c103889f0d6a 0x12a04bc3690072) (w 0x12f446d42918b26 0x107c38c83210676 0x27c422984630cbe 0x23d44588c6714e6))))) (q (q (q (q (w 0x238c2e4858f0b2a 0x258c217804b1106 0x1cd44eb87371236 0x9ec2cd873f12de) (w 0x23da221c8f3119e 0x1cfc4b784431a82 0x20ac13d82910b36 0xe41b487cd012e)) (q (w 0xe644f820711e6 0x36459b8cc311ed 0x2c54460409791e6 0x218410388f3012e) (w 0x111418d40398072 0xda62328364812f 0x28d201cc0390f99 0x8a44d3444393f2))) (q (q (w 0x164e2648e76897b 0xb3c2b0851f0aa5 0x154e1bd82cb0cc6 0x37dc2d5858f0e05) (w 0x22942328b5508a2 0xb9c3df82b305a2 0x228c6fb83e88bf7 0x17ec14982af0556)) (q (w 0x268422645fb8452 0x225425687be889b 0x1efa256c0bd01b2 0x229413982b317b2) (w 0x17ec2f985ef1146 0xfa22fdc7eb1c22 0x12b42fd47eb853e 0x327c45144ad8072)))) (q (q (q (w 0x17ee3cd87bf0b1a 0x229416884450779 0xe42ca804b0bf6 0x228a3f6c4ad1126) (w 0x2c5444a480f8b1a 0x326c6668d30902b 0x229440a842b01b2 0x224c24787bf0bf6)) (q (w 0x20561fa83308bf7 0x12b625687ed0bf5 0x6122fdc45906f1 0x53c4c247ed85e2) (w 0x35a46208e70829f 0xacc0a7845108a6 0x1b2c139896106ee 0x16ac06c842f0e76))) (q (q (w 0x12b42e4804b144e 0x27aa419c04b0e06 0x1fb441b483589c6 0x26842db8b748fdb) (w 0x17bc594483985ce 0x5f40b982ab0cc6 0x18520bec12b06ee 0x14f438c865f0a1e)) (q (w 0x16b425384a9076a 0x17142e08b850aea 0x1cdc39a891b13ae 0x23f43d788e10b32) (w 0x2bf40be88ef111e 0x4ac1bb866303e2 0x5f6155829302b6 0x24421bbcca50229))))))) (q (q (q (q (q (q (w 0xaac0be8b111026 0x143e2ca88b682fb 0x364463453d8002 0x310229ec2750a7a) (w 0x96421787ed1536 0x1cfc4b78813059e 0x198c41a814f0b32 0x44638cd71026)) (q (w 0x12b40be853d0a1e 0x37ac41c450f8072 0xb442f780531622 0xe4419817d0a1e) (w 0x13242a9417d8096 0xf9e16883e7134e 0x5f6025858f02f9 0x143e2ce8c6f11e1))) (q (q (w 0x198c1f384410636 0x12b42f982cb0ac2 0x16340be8da10072 0x17cc331851d0b8e) (w 0x1dc52243e78072 0x14741f384e30ae6 0x17cc25686630ac2 0xb2e16782cb0072)) (q (w 0x5c006801301bd 0x37c15482ca81bf 0x275445d42cb859e 0x9cc06c850e87cf) (w 0x5f42f989a11b42 0x5fa287c0390596 0x88c173417f8992 0x22e46a48cd48a7b)))) (q (q (q (w 0x2ec409a86f48aa7 0x243c2a9858d0762 0x36841f3859b0e6e 0x5fe154817f19ae) (w 0x13ea1d8c3b11171 0x231c41085cb0af2 0x266c4bc88b689f7 0xec405e84fb0b1a)) (q (w 0x3714293820b04de 0x1844489893312de 0x166c3a087350e7e 0x5fc27f8cd713ce) (w 0xa4c16585f3095a 0xe428782a90446 0x39042c5817d1b42 0xe4256850f0552))) (q (q (w 0x10dc42940df81be 0x88e218885682ff 0xd8c3dd81e319dd 0x1d3425b8a5d078a) (w 0x78e0bc84cf0d6a 0xf144ae85d70419 0x9c43a684b703c6 0x16a20f1c179099e)) (q (w 0x154106841b0bae 0x1d3425b8cf5078a 0x78c0bc84cf04e2 0xfb44a7817e80ab) (w 0x21520bfc43110ae 0x21640bf81e38b0e 0x15443088650b0a 0x2934332417f8b06))))) (q (q (q (q (w 0x35bc42b83410f22 0x149c6d187491266 0x161c4338c6910aa 0x160c50688650bda) (w 0x21842c28859099e 0x248202ac17f00aa 0x7320bfc5ad08aa 0x162402581351bea)) (q (w 0x266c2f5850107da 0x15440b858510b2 0x160c432420d90c2 0x10c442987910597) (w 0x154106885719e6 0x78c2c2885910c2 0x83622f87b883c7 0x2c439781810035))) (q (q (w 0x266c3cf4181816a 0x304c38143638f3a 0x1ea2156c293055a 0x117c3e6441b8e02) (w 0x23dc64787a8895b 0xfe42568d330b7e 0xe227dc53511ea 0x13ec45883ed0836)) (q (w 0x20ac467853511ea 0x1540f185890096 0x285c6a5441b8b0a 0x19c44e6866f15f2) (w 0x160c27588f489f7 0x106c01c85871162 0x1540f185890096 0x10b419d83388837)))) (q (q (q (w 0x107c2d485d5099a 0x1334216833b18d2 0x9d4121842489d7 0x78c06c843103c6) (w 0x22943c888fc8487 0x14d62c384ea8a1f 0x336a2a9c5870131 0x28946b78907008a)) (q (w 0x37dc0e6456188ba 0xfb44cd855b0a02 0x225411d855307f2 0x163404c4573826a) (w 0x15cc44b45d59336 0x270c2bd89ba8ae7 0x266c3cf80a90baf 0xfe46c382fd0ab6))) (q (q (w 0x197e2b98553026a 0x90c38cc5870ab5 0x154a3a6c1e30baa 0x15cc32f874d038e) (w 0x78c2c2841b0486 0x154e2808b20838f 0x154c3a6c5831189 0x12bc463877b0436)) (q (w 0x15cc1ed865f038e 0x106c2c281e30486 0x117464787a0838f 0x2ae42df44af9172) (w 0x175446984af11aa 0x1542c281c71172 0x16fa0e3c24303c6 0x10dc19c44af886e)))))) (q (q (q (q (q (w 0x12bc46a86130642 0x22e4454899b11a6 0x12be2c384cd093e 0x172a2a9c5830ab5) (w 0x1d6c634852713ce 0x160c2ad85ab16f6 0x4d42c384cd0b92 0x106c12181c7095e)) (q (w 0x15ce2c2805503c6 0x231c2e5c5ed156d 0x15cc12181c7099a 0x1ebc26685ca8bab) (w 0x4d41f681cd0152 0x12bc28085d50ae6 0x78c20d8243038e 0x161c04c858500aa))) (q (q (w 0x90c2c3855303c6 0x12be2c686f4838f 0x17b42668acb0671 0x36642d48c690226) (w 0xfb44a7881d099a 0x12bc4178587103e 0x16140e388231042 0x90c20d81e300aa)) (q (w 0x246c5114055878e 0x1c020e3c501121e 0x285451641e387da 0x2bd41278af90ce2) (w 0x90e09a829f0152 0x35b220dcafb00a9 0x13fc499856b0a4e 0xfb41fe84f10d8e)))) (q (q (q (w 0x12be2d5885505fa 0x117425783c912c9 0x131c20d822307da 0x21542c2885900aa) (w 0xd74030887c8447 0x106e17e86b115f2 0x31c402a85f50445 0x81c2c38055093e)) (q (w 0x88e16580550aaa 0x16140bc86850b51 0xb2e02a84c70446 0xfb43d087690eb5) (w 0x12be2d58a291ade 0x13c63e18c9f0f3d 0x78c41844af895e 0x12bc46a87af118e))) (q (q (w 0x15542c28099040e 0xb2c11185890096 0x131c63485270d7e 0x160c2c3855b00aa) (w 0x1542638aba83c7 0x4d42eb41e383c6 0x17d40f1422385fa 0x3d404d405580aa)) (q (w 0x3a403880ef0de2 0xa7c126812d1c56 0x18d402587af1bf2 0x293c47b86d10c22) (w 0x1a1446a817b129e 0x266c2f583ed0b0a 0x10dc452804b045e 0x26e463858900aa))))) (q (q (q (q (w 0x16a446a894f1579 0xfb44cd85eb0b0a 0xb92077c8a5099e 0x2b8c07ac0770b0a) (w 0x26e04d88c701de 0x3be46387f10f5d 0x96404d883115ca 0x1542c4804b045e)) (q (w 0x26c2878c528137 0x78e04d85830862 0x26c165c4311a31 0x159a0f1c1e311ee) (w 0x15441d584eb09be 0xfe402a825900ee 0x78c2168589099a 0x15412c8cf30136))) (q (q (w 0x20242c2809b03c6 0x78e22a8e088137 0x4d42da8d0508d1 0x243c48d8a8285cb) (w 0x24742e243ab8a02 0x22a45f68942885b 0x12be4a787a088d3 0x246c263c29f0b89)) (q (w 0x11a428087230f3a 0x14043e244699152 0x33ac4e687530b8a 0x161402a829f146e) (w 0x13ae1f685890096 0x2b8c27584af0f35 0x11a41f685ed0b0a 0x12c2c285870b2e)))) (q (q (q (w 0x149c2f68a0d0b12 0xac2234c4cf18d2 0x12b445887a90152 0x161c02586bf08d2) (w 0xac602a82590b12 0x105a234c5871161 0x2ba195c0cb0656 0xac2b040038006)) (q (w 0x24cc4bb8daf07fa 0x2be3a4874f1226 0x35ba256c6d315c1 0x34bc3a4893319a2) (w 0xac404d85890096 0x160c45a879d114e 0xf6c49d44af899e 0x11a42d585011126))) (q (q (w 0x27fc45485350a4e 0x16a42c28c691a32 0x160c45a84af0862 0x2ba234c587099e) (w 0x23c22e855707da 0x29dc1628ab0815f 0x16ac04780af1702 0x11a402a82b10136)) (q (w 0x225407a85a8815f 0x3d62678597137a 0x26c07a83db12a9 0xfe42c1855b00aa) (w 0xf6c14f85d081eb 0x26f43cf852705fa 0x28340258c691172 0x3d42f685890b0a))))))))) (q (q (q (q (q (q (q (q (w 0x160c2ad8597015e 0x2be267846907f2 0x156c15886bf1181 0x2bc23483f90b06) (w 0x2a45298d2e81eb 0x12c45c879f05fa 0x26c04785890b0a 0x154057820701ea)) (q (w 0x11a41fc85830ab6 0x9940218344815f 0x65a07ac22f04ce 0x65e56587bb0966) (w 0x1992158c2cb015d 0x31a415885ed032e 0xd042c285a90b12 0x2be05784cf0862))) (q (q (w 0x1a920cbc0d30845 0x1bf435742b181ae 0x18441138b671bb6 0x1cc417287050cfe) (w 0x8bc28082590ee6 0x2be419942cb826a 0x89c5b38e5685cb 0x9643b9867f0c22)) (q (w 0x29aa1a0c135045e 0x217c18280a31416 0x73414e82970c9a 0x4d43a58b7b0596) (w 0xfb412c87730a02 0x1dcc14e89d8839b 0xd1612382cb84b2 0x11a66be88010d59)))) (q (q (q (w 0x12be3a5829f0f19 0x22c417e82430f51 0x90e103882b119e 0x90c3c886bd0f41) (w 0x162402580551c52 0x10c468c85850b0e 0xa7c3cd44b3815e 0x133e44b881d0e96)) (q (w 0x22a440f8a030e95 0x96467984cf0966 0x12c02a8e290486 0x34642c285870b12) (w 0x88a121c0af0862 0x12ce46988a31432 0x12cc267c5871169 0x20bc49e804b1c52))) (q (q (w 0x160c67985850486 0x2bc02a82590b2e 0x90c2c187188487 0xedc20d87508967) (w 0x37244a78aab0a86 0xede1ed850105fa 0x10d412185b90e19 0x16240258e29045e)) (q (w 0x1f0220dc055015e 0x26c714808f09b6 0x1542c486bf0096 0x23e20d8435015e) (w 0x1b343588d7d0f09 0x233c1f682fd07fa 0x106c0578d331056 0x253c56444eb811e))))) (q (q (q (q (w 0x2a3a287c05507da 0x207c45485011672 0x10d420d80af0a1e 0x12cc27583db011e) (w 0xfb4561408f8b0a 0x10dc0478941137a 0x732047c0550b2e 0x165c4cf81cd9c52)) (q (w 0x207444d820700aa 0x106e2c28897015e 0x225420d85871125 0x291c257441b8486) (w 0x38a440f88a71152 0x22e436d84ae886b 0xc8421a86131042 0x12c04d83391c52))) (q (q (w 0x161c2d485890bda 0x127c103841b099a 0x346412180af00aa 0xedc45c409b8b0a) (w 0xce641088bd1182 0xce42c484bb0095 0x161412180af00aa 0x229a02ac09b1a32)) (q (w 0x16242c3804b0942 0x12cc04780550486 0x23e2c388a680ab 0x1fa46be821f1465) (w 0x19dc32686ad0596 0x1a044008e130dfa 0x4d411785ab09f6 0x88c05580a305fa)))) (q (q (q (w 0x28c05582ca8137 0x146c74781c6815f 0x2cba0e3c91b0a02 0x66c5bd424395b2) (w 0xdb20cdc5011236 0x201a19cc33f15b2 0x253a19fc019002a 0xbf42808da30432)) (q (w 0xede5b887848433 0x19fc308834504d1 0x19647024345845e 0x107c2488a108837) (w 0x1d241eb8260886b 0x14a42808a771276 0x16ac3ac85ab090e 0x2dfc5d584ac84c3))) (q (q (w 0x30b45b589e50abe 0x1d7c48d870b0e4e 0x12c130875b0eba 0x22ac456886d0b12) (w 0x124628085ab00aa 0x17c44698bc10f89 0x154464852912ba 0x12ce06c89de895f)) (q (w 0x33543e386db10b5 0x1dc25989d1025a 0x16f43a786ff00aa 0x13942d5895d0a02) (w 0x22f413088ba8977 0x24cc01a80550976 0x81c28085bd0e92 0x2efc16244bb8b56)))))) (q (q (q (q (q (w 0x1d2449984bb08ba 0x81c2d585010b7a 0x56c54942c592ba 0x1f4443282bf1676) (w 0x156c03b84b3181e 0x15425782c511be 0x81c2c285c909ca 0xdc2162c95d0be2)) (q (w 0x1d6c1e4890f1c3a 0x14042d58bdb131a 0x12ce1088bae895f 0x1dc248845d095d) (w 0x22ac58c88a9116a 0x31d44ae85f1058a 0x139402a8585040e 0x12461898b4e858b))) (q (q (w 0x161c40f86bd078d 0x12be65787930182 0x392225dcacd0ba5 0x368a266c5010a0e) (w 0x18b2130c261126a 0x254a275c3050276 0x114c1b244fb8aee 0x65228dc0c10a1f)) (q (w 0x166c15987410cfe 0x3042ca804b0bc2 0x12bc4168423017a 0x140429c859a8a6b) (w 0x12c411829f0a73 0x17bc41585950b22 0x20b4060851b0a6a 0x20c42c6882f095e)))) (q (q (q (w 0x14d615981948a37 0x17f44ac850b0d75 0x16b404f80a51a7a 0x2bfc6e585c50aee) (w 0x1844117829f1a76 0x150e39b891b0e82 0x154e1e7845b08f5 0x1b5a2afc45f06c9)) (q (w 0xa7c2a18aff075a 0x1ed21d6c7351226 0x146c2b0c8210abe 0x146e257882d0182) (w 0x159e25780011059 0x15ae4158aa30ed9 0x2bfc20080fd0bf9 0x15e42bf8093018a))) (q (q (w 0x20940b4826504d6 0x1a3c32e8bc90576 0x1aec1bc881d03a6 0x116423183dd0a7e) (w 0x27c43da876d08a6 0x2e142b5847f090a 0x19fc4b1891b12de 0x16743a087370e7e)) (q (w 0x1f5c41380c11032 0x159c41084af105a 0xacc5b281948127 0x114c33f8b6901fb) (w 0x9ae2ce83650e82 0x12a2b5c1d510f5 0x24c417858f04d6 0x146c40f85671042))))) (q (q (q (q (w 0x12bc41688310182 0x20b400088208127 0x3234242426b895e 0x207228dc73f12de) (w 0x1674135851b085e 0x9ae257882d0182 0x12bc41680c10ac1 0x9ac40f842b0183)) (q (w 0x354458740938126 0x24e049879284d7 0x24c0608805102d 0x18944cc40939062) (w 0x27dc230847a8183 0x141456d849688c3 0xdfe22d837e8a0b 0x146e475858d1159))) (q (q (w 0x31da2b0ca790f81 0x16343e0877908be 0x42cc873f12de 0x15ce2f98e668acf) (w 0x198c4f68a6110a9 0x24cc48987ef0566 0x244c49985608b13 0x15864cd85990e6a)) (q (w 0xd7653283d506b9 0x194a1eac0d717ad 0x50c025458f83fe 0xa9e153804a8287) (w 0x12a155c2ab0095 0x95c02540b98172 0x2c6058804a84af 0x12a05ac0b50095)))) (q (q (q (w 0x524025425584aa 0x52e0a5804a8293 0x12a0a8c1510095 0x8ec0aa415382a6) (w 0x56611d815882ab 0x12a128c2510095 0x8ec5744595927a 0xbe017804a8b97)) (q (w 0x12a0e4c23b0391 0x34a402545d1910a 0x7b60f6804a8ba7 0x1ff22eacd710095) (w 0x4f402545d78476 0x336066804a827b 0x12a2f8c23b16b1 0x8ec3b546139cea))) (q (q (w 0x8ee11d870c8c4b 0x12a316c7030095 0x2b3c025464d930a 0x6060c0804a8ca7) (w 0x12a0ecc1d90095 0x1f6c025414f829e 0x197e41a804a8cb3 0x12a156c2ad0095)) (q (w 0x30a4025419b8336 0xc144e481068097 0x22cc02a88aa820f 0x19962d58afe860b) (w 0x354a340c22f19f1 0x1aa425646858436 0x16ac2808d7b185a 0x1cd449987371236))))))) (q (q (q (q (q (q (w 0x12b65d3873d0e4e 0x1a3e4d880af0339 0x33c15a82bb0cb5 0x1aa600386030c52) (w 0x1abe05581331361 0x1cdc055888d049d 0x1272127c7410c22 0x158c1ad815b09da)) (q (w 0x67c17b812d09fe 0x2c74342873907be 0x15542cb821b00ce 0x29243a086510696) (w 0x168439e87270e7e 0x150c67843df8316 0xeb423d44ed84f2 0x13e44b784ed08b6))) (q (q (w 0x1dcc2ce8aff0e7e 0xeb614f827904b2 0x13b63e0899b0f85 0x130619d85230981) (w 0x23e44ad8b270b8d 0x180a27cc5c91016 0x34ba291ca0b1bbe 0x2b044e045439922)) (q (w 0x10a45b04685977a 0x166c30487368d7f 0x1b5e4a38cb88da7 0x167439a89331add) (w 0x261c2f482e68db7 0x117c64b46f5916e 0x1c064fe88b08dff 0xb9c39a85890de9)))) (q (q (q (w 0x1c042f985990cbe 0x1de422f86ff1126 0x160c459839d0f82 0x197e38087788b13) (w 0x22cc37ac7c1114e 0x8ac2c446ff878e 0x22ca2c4c8a70dfe 0x15862b086ff8b06)) (q (w 0x10bc2a881490c99 0x333c48f8e4c8aa3 0x14bc29889330e4e 0x166c4f087350e7a) (w 0x154440f827b1672 0x1de41f0886d1152 0x1bfc1ce82911162 0x229c3e08465057e))) (q (q (w 0x25bc525452f8ac2 0x14bc4558cb90ec2 0x1f0415f84650ef2 0xb45c8452f9162) (w 0x246c43b83ab170a 0xb7c2f243ab8a02 0xcf461745518bba 0x33046ce817c8ac3)) (q (w 0x1c0613d83648dff 0x22c43f7853f08a6 0x11cc2ee4703916e 0x149c2f8856c8e17) (w 0x117c36c86c902b6 0x121c67f80c90652 0xf1c2c28cb51152 0x1554103822b09c2))))) (q (q (q (q (w 0x1f0418285ef1166 0x22cc45b809910aa 0x87457c8e2e8d93 0x1e7414f8e130cde) (w 0xf1c2c18e29116a 0x22ac2438555040e 0x16a210ec18b00aa 0x102c2fa84e119fe)) (q (w 0x207c10e8e7e89c3 0x9e4134421d89c2 0xd9c20f44e1845e 0x266c2f5436186c2) (w 0x101c53281e486cf 0x246c5a341e58b56 0x9940ea86a88bd7 0x15fe2bf83f104d2))) (q (q (w 0x23020ddc1bb06c5 0x31dc3bd43639952 0x1c364738bf88db3 0x37244688bd30521) (w 0x117c1b383ed11e6 0x396437788fa8e33 0x221c47383670522 0x28f452746ef91ba)) (q (w 0x117c37788d107da 0x260c14846ef8e32 0x234436a89631262 0x20b4377818f11fe) (w 0x218c1f6845f0e1a 0x1ba46a0418f8002 0xa4446882fd0ba2 0x23ec40586cb0532)))) (q (q (q (w 0x63c46180d9166e 0x17cc47c46d590c6 0x119465887aa8ddf 0x2cdc13988fb0566) (w 0x258c502470d81b2 0x1c344614719936e 0x28aa0c7c18f10c6 0x282c177870d8222)) (q (w 0x42c0f0802701f2 0x19c431980a9021e 0x9a2013c3f10d02 0x101a0f0c163018a) (w 0x1f9c2bb85c3004e 0x8bc05487190cee 0x18443aa8671139a 0x1c3413440278d02))) (q (q (w 0x17bc29e45c3845e 0xf4c22c86608a7b 0x1dea386c48508fe 0x2d32398c48507ba) (w 0x4b433647398a02 0x1d7e39c88a68ebb 0x982233caf908cd 0x4b471547698e72)) (q (w 0x2be457684991182 0x121c17e8cd30d9a 0x230a24cc0551176 0x3c424c476b8b0a) (w 0x23040ec879f0152 0x22e467f89bd0e72 0x126646180551176 0x2b8c2c3875f1129)))))) (q (q (q (q (q (w 0x230445c80551176 0x230c3b5849918e6 0x231c3b4808e8e73 0x31cc46087390bda) (w 0x22f43b588b90932 0x230c02a88bb10e2 0x230a047c8c30e9a 0xf1a24cc8c50b06)) (q (w 0x2c8c356890f13a6 0x81c45c83dd05fa 0x15445d85550b0a 0x22c0848bcc8d5b) (w 0x258c48d8e7d065a 0x14b42958a130c3e 0x2a3c03386f30dd2 0xf844de8485151a))) (q (q (w 0x2cfc45c408b8436 0x16fc1e388570b0a 0x229c35688c10116 0x21c42c3879f0ef6) (w 0x23c41080551176 0x345c6df408b9186 0x22e0458498811f 0x150c1f083dd040d)) (q (w 0x1264461879f0ef6 0xf1c04589e7118e 0x258c669408b9186 0x12662bd857e8213) (w 0x9e40fe82010ffd 0x187e10a85630a5b 0x2faa356c5990115 0x15dc2e085bd0542)))) (q (q (q (w 0xf642c588c5060e 0x12145398aa308c6 0x246c4b78dc70e62 0x1ab439b873f12c6) (w 0x229c3bd879f0f86 0x122c43888bd0b22 0x2e74222808a860f 0x297a356c8c10bde)) (q (w 0x99413f815d1a92 0x21c445e82b305a6 0x215c117882104f6 0x19fc30881e10bbe) (w 0x17bc117859b0e82 0x150442b882104f6 0xdcc0df8e5e84ff 0xc1c66088950992))) (q (q (w 0x16dc2a0827f0716 0x22c3e185ef0fe6 0x15ba13fc77b0f3e 0x9946ec84ff05d2) (w 0xe2c46282e70566 0x1cdc48d87410cfe 0x1fcc27e808b0b36 0x22c410827b0bde)) (q (w 0x17140f88d7686e7 0xdcc14982990b82 0x2e145958bff0a4e 0x1cdc39a891b13ae) (w 0x231445c859b1d0a 0x1fcc45e838b060e 0x594045827b10e2 0x4cc35443079042))))) (q (q (q (q (w 0xaec05f8a5f025e 0x18446a784e103c2 0x8bc2cd87410cfe 0x9fc45d8165060e) (w 0x1e7c3e18871117a 0x22c42b882104f6 0x231414f8a3a84ff 0xf2427f8127060f)) (q (w 0x1fcc11b881b0996 0x8de0ec822b0bde 0x28ac27080bf0d51 0x17c424b815b0272) (w 0xdce13c856d09fe 0x138c2f8c7311129 0x25bc70b81d506e6 0x19fc308890f13ae))) (q (q (w 0x1d0439b87350e7e 0x22f445c84870b36 0x8ac3e185ef10e2 0x22c0ec8279045e) (w 0xdce3cf82371176 0x13fc28a83c9060d 0xdcc26b856d0ae2 0x764115879f0bde)) (q (w 0x6e60dc8a1e860f 0x94c09689a10526 0x17bc26b80950122 0x22c0ec82790456) (w 0x2463cf823710ae 0x2cac0ad8d150be1 0x1cd439f89d712de 0x151c04888b90b36)))) (q (q (q (w 0x8dc45d83070a4e 0x1e7c13f81d904f2 0x230404586ad10ae 0x1e5c14f88648123) (w 0x1e244fe87d0812b 0x18220ecc8c511ea 0x17bc6224237853e 0xb5616a85de84ff)) (q (w 0xc1e22e852919c1 0x244c4eb8a710821 0xdce22d852b065e 0x356a208c46516dd) (w 0x3314416445b808e 0x1e9c4cc44af895e 0x24e25780928a2b 0xd520a9c1530c99))) (q (q (w 0x652257c2f907a6 0x41a021ca2b0086 0x77c12d41078156 0x258c116880084b7) (w 0xb6616c82e6845b 0x17c644d885d1195 0x196a304c14904ad 0x1ab612c87730a46)) (q (w 0x1b3239cc2b5125d 0x119e66982fd08ce 0x102c45089bd12fd 0x126c386474d81ae) (w 0x11fc24d85368e1b 0x199614f86648a6f 0x231a3afca510cb5 0x101a3b5c8b71336)))))))) (q (q (q (q (q (q (w 0x1cda3b6c7a90152 0x10fc2ce8577154e 0x1de44cd877a8f27 0xdec1c2844a8f4f) (w 0x112e27d8c38870b 0x62c52b858b1a91 0x9f42c685a1114e 0x13ec054879e89f7)) (q (w 0x1cda27dc58d114e 0x36743bd47b58e32 0x22c46380910f77 0x1f5c2e48a268faf) (w 0x14ec07947d78116 0xf961f2836a8a77 0xdaa0dac1b50125 0x22da1d2c3a50742))) (q (q (w 0x1e2a3edc7c11232 0x1efa3f8c8a51982 0x1fc448c87671982 0x9ec2cd87351266) (w 0x15043bf47f38126 0x114c32d85dd0fba 0x1c345d2847f170a 0x1e043b387650bde)) (q (w 0x153454b83dd0f0a 0x1cdc48d87410cfe 0x1cfc4b7873513ae 0xf442fd454d8b36) (w 0x197461189ef08fe 0x1e6c10b8213170a 0x153444d87bf0eee 0x16c01a80e501e2)))) (q (q (q (w 0x1cfc4b787371236 0x24c3f9827b0b36 0x25bc0728cfa842f 0x24c13d859b0e7e) (w 0x1d9a10bc217085e 0x1f5a2a6c78b1232 0x24643de4217842e 0x24643e345fb8de2)) (q (w 0x1e062fd82f111c2 0xa9c38d81050ba5 0x3ac305825712ea 0x10bc036878101ca) (w 0xe4c28a478180e6 0x27bc2d781dd075e 0x2de42e085c518ce 0x16e401a802f0526))) (q (q (w 0x9ec2cd87371236 0x36b4096878100f2 0x67c0ae87351266 0x354c2cd87410ca2) (w 0x16e049805b04f6 0x35c23f8453084d 0x1cfc4b7805b009e 0x85c049827b0b36)) (q (w 0x33043b8404f8fae 0xbc03c405b90a6 0x36413986630556 0x16a10bc05b0e76) (w 0x85c06b804d04ea 0x1be40698d1a809b 0x85e0368073085e 0x9d413982cf0fd9))))) (q (q (q (q (w 0x1b410b873b01b2 0x13c0268073085e 0x13a4617404d8fae 0x2d405c86530302) (w 0x5f407982910aaa 0xd2c2cb873b01b2 0x20da027c7d7085e 0x3cc05a80b115a6)) (q (w 0x53a0c0c7df085e 0x114c29f814f8556 0x3674430821798ce 0x20dc661877110ce) (w 0x1ee40c080d301ae 0x2eda0c0c42f0fbe 0x14ca167c7c706d2 0xb3c0b289150642))) (q (q (w 0x2f41a585550a7e 0x24c13d859b027e 0x389c4f742cf829e 0x166c39b80390336) (w 0x14ce58188d48337 0x66c06b8187059d 0x24c13d80b50522 0x1f5c026804f0302)) (q (w 0x60413d850f0696 0x24c3eb804d009e 0xdac1e489ee830f 0x4fc0c382f505e6) (w 0x13c0c0827b085e 0x35c0698093009a 0x164c35241878fae 0xcec61842cf8f1e)))) (q (q (q (w 0x1e04264819a8f03 0x61c16780b50522 0x10bc1a580d301ae 0x134027818104f6) (w 0x10820c3c0930fae 0x10bc19d819b8a1e 0x66a3c0c09304f6 0x2c43c0813f1346)) (q (w 0x9ec0c380f3016a 0x1f5c217804f0302 0x2faa026c04d0126 0xe4c3188cd30796) (w 0x2014378404f88f6 0x2c405a81818df2 0x4c3298426830f 0xf2c65e419b81ae))) (q (q (w 0x166439b8963161e 0xf2e04e83c30076 0x2d40c38cc30f79 0xf2c42941878162) (w 0x61e3eb81870336 0xd466184610c55 0x1cd449987410cfe 0x2d7444c419b8b3a)) (q (w 0xf2e21383210686 0x18a4067828705dd 0x13c587800708c6 0xec06b83cb05fe) (w 0x15ec20384f3006a 0x77c20083f107de 0x1b7c660872c800f 0x31943eb8007009f)))))) (q (q (q (q (w 0x1cd44eb87410cfe 0x258c20085770b82 0x168c2ce87371236 0x2d404e818704f6) (w 0x33043bc40078162 0x2e40c3c893019f 0x1340498445000e 0xacc5ec88b6800f)) (q (w 0x36413982d10f82 0x123c0c3428790aa 0xede54b83b68797 0xf743df83691149) (w 0x167439a89330a9a 0x5440f582ec87e3 0xaac11482570bba 0xef43fd42ed8bde))) (q (q (w 0xbb429f8253015a 0x114c1e483b707e2 0x165c13d836513de 0xbb429f43f18126) (w 0x11fc24284530792 0x1212176c73f12de 0x1cfc4b782ed076e 0xfc42cb85990406)) (q (w 0x330c2ea87c48407 0x330c45242ed8fe2 0xa4417683f18f7e 0x13400383cb0406) (w 0x23546a087c4800f 0x80e1c5862c809b 0x35043df4007800e 0xf2e1db8cbc85db)))) (q (q (w 0x118635a89a315a1 0x196423b80b50d49 0x38607084608a9b 0xb6c0a1814f04ae) (w 0xf2c217865904a6 0x196405a80e088c3 0x272c2ef40e1885e 0x182414c82e305c2)) (q (w 0x11dc06b86a50292 0x196403b846101c2 0x30ba230c6b50796 0x273c14881491346) (w 0x10bc03b84e30f96 0x314c34b0cb2 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8120885333),(1,3457015723696180486357195690514553264350076932),(2,421967749017621098016838501415330152333316),(3,92367097610292),(5,117659959222405),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,80273342496881),(19,170158797455581624398534512674048269606941),(23,103363288014900),(25,990910679572619397),(26,67),(28,16107044936),(31,89618654216292),(32,1135026966690889852),(33,93696215411453565665189895),(36,130868802688602808906743815),(37,15385147562958229372980),(38,193531094007908),(39,900800198816596089),(40,127008090284167),(41,17114259591),(42,2040039),(44,7416482921626991706247),(45,109963377582134),(64,1207024624592855044),(65,33853944789817235360546820),(68,761166616981053492),(69,14362280022),(71,59485447827561816507014773415080198182),(72,140202094755926),(73,1376296),(74,1135007165749575733),(75,118210990366841),(76,136903426236500),(77,172884213855163228175737231216505990324265),(83,8117540287063730528404),(86,1335399),(87,2535563669436711720926666868187157),(88,10000425012),(90,10000310324),(92,14295408692),(93,572025880273862750),(96,4649875532691273095368191056345694518378856474),(99,13208364209364596613161),(102,77077913330979720115011636),(103,116556353405001),(111,9372085500763611988040),(112,72543482182145889423794228),(119,76774685319492786333327410),(122,6287759928510736232138759754465301),(126,767589927709886201130545242165),(128,1148557009375174818),(131,102770058316503180300951557),(132,1878056575655550996),(137,16040517807),(138,47834258989078),(141,13577366650331427348521),(143,6896742252450792412416171626037285),(144,218259904036963),(145,224307217989731),(146,5111761501465224958596606862622853),(147,9408979020804318355618),(155,69827176095775),(158,5460799262299486199860),(159,1884323),(160,10773348927599370608644),(161,95119098552372),(164,92919806599220),(165,125905424130100),(167,11610923060),(168,125905692565556),(169,125906698936372),(170,774711505958502453),(171,1026915284316102788),(172,1026915284114505781),(176,13208377720165357707305),(179,4464503913093844607007),(182,10846928735012546469894),(183,17614340000011127101951973209923690502),(184,9445881515601102069975),(190,824225259779063860),(191,68726725238871),(192,7932757550916841750582),(193,819750800968704134),(194,1035923583082487942),(195,116561655308372),(196,1035927981531652230),(199,74957828417530803249389599),(201,7464206541842064321420503518871568),(202,11437526295343385714710),(203,122060287959187),(205,3925104039155427377820361546472635788356411436),(208,10920724719606218006533),(209,14647097636781151133702),(211,118211795378312),(212,972894627567829125),(218,1044931881580167208),(219,202326246514761),(220,4464382312605370720292),(221,4783854246401291726140254154555571254218645557),(222,1436706559140151340),(224,314470925933343350887830331423),(226,1612345298024652847),(227,1878069771674361916),(228,138551150108725),(229,113945944395045975534002214),(230,228690522050479545787456178287549687963689),(231,114860497212371975625351241),(232,102266259734690),(234,886458763679823073326479589383),(236,1135039061855010937),(240,93693817303195486557298695),(241,188022595969046),(242,4237604392843860907103435168702244465666261012),(246,81922609545268),(253,38388006711013623231447069),(255,11437233557518980341775),(257,1015860),(258,1035927981732978822),(259,16711024712),(262,100061934182454),(267,9408924934171435933748),(268,4686036006804833083465),(270,9187564034429280747575),(271,33853833920188962826453008),(273,30528513220555479965835284),(275,130868286256345334082248740),(278,126034243319974085857353781),(280,11363464597822077575188),(281,69288058011655607540941719208565481478),(282,9445818459157327061168),(283,15385147538217069944852),(284,10939727924),(285,76170222796995589455650866),(287,886454532439467932373360123908),(289,8560329700476370624647),(295,13909227870534435774469),(296,12684927028),(297,140200551743609),(298,11074183220),(299,103365100077108),(301,1603336997245001773),(304,2576175538829649066693219033088066),(309,56494339979131811298546388029330071558),(319,140203907334319),(323,7933054783543707336758),(324,140202632265917),(325,66498890031623331374071940),(326,140200551743650),(327,1032478867289171909012273487901),(328,1876020),(332,103915527094324),(338,37480611392548597035008028),(339,12685107252),(340,139100905914530),(341,12684992564),(342,103912372076575),(344,1080982118203539588),(350,8620969961438410917737639629439023),(354,75263602219324141915332680),(356,2150158273188931589491075288940550),(357,2535563662182935433296210846433284),(359,571993587560353594931449725014),(362,9445881514498435940514),(364,9445876983410950799533),(370,70622985471013176545673078568294580255),(372,1712249),(373,262473514794756239832910438404),(374,193527469301832),(375,421967748977118176718304515290640926556164),(376,127008023060627),(377,887298196832829572),(378,896305396087570564),(381,122060220833990),(384,255046176163273525740431646761),(386,116556286443604),(387,572025879736934487),(388,11953940561512800755716),(389,11953940565911451246596),(390,631424382328659081766752018552),(396,17047478477),(397,122060220735671),(398,1026937276696404100),(399,124825059254940277282226198),(401,1002763471676183598563062243394),(405,12617996332615961337863),(408,262474421489161483201370275844),(409,63477857651019558785384092990754291743),(410,140204712779959),(412,8560329700475900821639),(415,131956026753228),(416,8782545832198088725157469804109853),(418,589389830844573641925241528826678533570564),(419,1035941177416278150),(420,1035945575865442438),(423,1148536666665394383),(427,25692625474663923759349768),(430,940933566386332928225162371080),(431,9335034403677772824780),(432,584376917737195180433704517769),(433,8855400992227604480073),(434,8120942648),(435,8322211925),(436,69827108995103),(441,1860048775423909967),(442,631425591254541697852643811367),(443,4612109404625143324694),(444,15053020595190753755202),(446,923326993851793540),(447,193519885606985),(448,36573806351875683616464937),(449,932334193106534532),(450,14832795855),(451,193521630560333),(452,986377388634980484),(453,2072628),(454,15054128493345349582879),(461,13429734148748914237484),(462,16980090932),(465,1153060606586691772),(466,8744729581171271843976),(469,69288544861295685473106181585528750109),(470,37783396366866407129153565),(472,139103523487844),(475,16107765841),(476,15385147540416294723620),(477,124825649582289029129879566),(478,1148550411634589886),(481,7181353014),(483,2039860),(485,16107765881),(490,1040449725718405255),(495,69215467793950251789131793),(497,12988021098944072843280),(498,596752993362621062023832731781),(499,139103657705574),(500,563016479579537428),(501,131956228104398),(504,139651399491656),(507,421971238626495623837783361260723659489286),(511,3468379745759590383636),(513,193522569961545),(520,210015244214303),(524,14899929286),(525,2150183033198864486649485104529412),(534,194072191795260),(538,77380661330763833635692744),(540,594280135007961191986527535157),(541,9408956492909435781240),(542,7379269655360805707807),(543,544982289659494456),(544,122610379292876),(545,572025880273846328),(546,1826937),(547,9335169515514951745656),(548,262463237855265752723526688774),(549,572017632124510228),(550,9445818459706076135607),(551,16913244367),(552,69827176415294),(557,262464748901864310168371920935),(560,9408920459711282618420),(563,3800484189480675475476),(564,30528513220562076230254609),(565,1540278907021221919),(566,1148518521837469846),(567,115465624213973144219402310),(568,2555846082063747991168796903096350),(571,968384432145875092),(572,1697926886896574565),(580,14021128846212858257453),(582,1010191111469124477347149619227),(583,1744948),(584,4706088545755149238312969694134405),(586,1612398075388420194),(588,32704555895081564170815726277061713687105902002180),(589,193519348686879),(592,9187433380553675145269),(593,108207052182773762571952211),(597,1612345296145489967),(598,69293656063183869634651915866836844597),(599,1477227412189683782),(600,76775645059170552631640265),(601,1121506819476586545),(605,519972560624336073418192845337930704044076),(606,9445818460806594502829),(608,72544072545535535267520708),(610,9408924972109419585698),(611,1711436585125715997),(614,6653432572926306143529197363601478),(615,138555176222804),(620,140754200338633),(621,572004985190408223),(623,70126220901794977823129734),(624,11437526291494960676886),(629,250093509754426097194573660165),(630,139102583947294),(632,963840147634962485),(636,77078171648469690242531448),(637,9335016338143515680809),(638,1148550412103983266),(641,107599010140683813456879657),(642,111234309995293603084910637),(644,562996688034635805),(647,14966267960),(648,13429734148748914294828),(649,118209782268051),(650,170161290184034038189496371202514963775532),(651,118761685827719),(653,8322375764),(656,1153060607593390253),(657,36997560849519716767977817292804531425335958454276),(658,140754602672249),(662,544996581498593327),(663,626470203249904077452016541748),(665,9371972878887090421820),(666,11437841579752894668822),(667,7139670646746000584429891311992863),(668,4612231016111485190200),(669,972895727079555207),(670,1148550408882847919),(671,1148550411030200482),(673,4686035996358063071261),(676,1148545463832207567),(678,72543482182145889491009588),(679,1080995317645164718),(680,17114710238),(681,193521630502991),(683,4686036006803893559316),(684,9187041553642064314421),(685,138552828133500),(687,66526292410399),(688,4706083593995028985776417889378436),(691,139096341798985),(692,1603336999258267693),(693,32704555895081564414204641521324570704784988192772),(697,139104395952301),(703,267915721892508175681184710705565480365180481997946884),(704,30225949719762040749342724),(708,9335016388176865034292),(711,70621525095416336825116922681294708774),(713,1085494517279514710),(714,8322482228),(721,4612231013361632346132),(722,255046176605932330365764313108),(723,55313042283380487756636233),(730,93091014604860055328464916),(731,1148550411634221218),(735,1148554808674148520),(737,93693817303197135623413787),(741,8412535007723143995433),(744,15385431289734753714228),(745,118207835955252),(746,4612231009513341788212),(747,116558232870965),(748,74960817064825511073480744),(755,2535600816101920595680205885210653),(757,69288544861295685473223291669991243820),(760,1603406825092112469),(763,1751936540138848260),(764,3481897),(765,115461787376785752371208247),(766,1787965337157812228),(767,886396201694690895436865437737),(768,1751958533056086060),(769,1823994134176776196),(770,1842008532686258180),(771,9924825742699498405954),(772,846769648611401780),(773,1148538315999994006),(774,4612194980716322824228),(775,15570641059),(776,3547445),(777,614087780099635286618829553716),(778,1769972931565568044),(780,15089760920264280948740),(781,901323111426985703458021408788),(782,3350797),(783,911160443089407703726965514281),(784,3099179116718851145732),(785,3252501),(786,70126110014145709307101237),(787,631425591254555267487008948396),(788,8892299034009611345972),(789,28318010464900365234408815439863890167744854065182),(790,16912449588),(791,3350811),(792,193521630560329),(793,3514653),(794,3547421),(795,3383583),(796,3547423),(798,3252517),(800,3350821),(801,64985740206965421769744479),(802,3252519),(803,15385147569556372758569),(804,3350823),(805,89767428043307229095829545),(806,103365099954228),(807,1657386792527405073),(808,3547433),(810,272377942098479825194458595342),(811,1783483730447679532),(812,968384432145850420),(813,1819512527466643500),(814,1842030525603495980),(815,8855391985027879960607),(816,14942340130748496445506),(817,105015642783906),(818,4686036011199859433501),(819,954863736451006548),(821,487305287043602413890328299680920874065986),(822,4612068857384620294164),(825,1026930671908069381),(826,900766659550552085),(828,7822077086474584399959),(829,93997782959210404992327709),(830,3407699859590086617596699508809757),(831,3547447),(832,93090424327065744735379485),(833,572023680713433119),(834,309517654618958853192838250516),(835,3350841),(836,13134545706772720951337),(838,27039163081117694591207198538888223282490434011142),(839,3300680450672716276312102509937526784917798920),(840,14462814841979846115358),(842,210023767433310),(843,262470492295739760873408970758),(844,1720444885033148487),(845,3252549),(847,15369265276),(848,1035932929870848134),(850,131951194325124),(851,3318097),(852,17614015394803177156301048845757890564),(853,9150539903954282643543),(854,3300654581236488682816072813394249729077035012),(855,4464494902046164852741),(856,3481929),(857,17114259479),(858,1966243),(859,4464575992129231691817),(860,1878068121400131634),(861,14610298737421724516418),(862,562996686424023069),(863,1148536116775346377),(864,80273342496875),(865,2271892346101135253292025345753104),(866,959346993972412540),(868,8892285499566195671124),(869,12282355862),(871,69824827531284),(873,4612230986971407097876),(874,74957828417530803249381407),(875,38387859393793703058849848),(876,1585384722887524425),(877,4686036011203483590712),(878,1026900988382969956),(879,900800198816596040),(880,954843394345042004),(881,15503646855),(882,1134987379439861884),(887,1157561459850313848),(888,1143994578694602878),(890,1080981572541161556),(891,963850593599782998),(892,819735405523927094),(894,11363757331797856657444),(895,100613434540049),(896,66526762164265),(897,524938565116369169319748624425),(899,2089338279360887753965761592606728),(901,1153061708313092311),(902,14943448025052586983455),(906,1585329197349003337),(908,15384967396431199903764),(909,1035908187637710950),(910,60450903049595440626835506),(914,76170148955968402507604018),(915,3481969),(916,21104030033899525450825997396321165365),(917,117111478468741),(918,80273342496784),(919,100615448461398),(920,193528408490057),(921,126034243243405744561102889),(924,93694961019345754533568543),(925,14429905059),(929,1117012568181407864),(930,574469467639091002962252726404),(931,1116993323036344440),(933,37783101282014371540017193),(934,9150584977883774517320),(939,8620910540316525219484444471476271),(940,1720444884832018511),(942,6087988541010844491796),(943,1000370404307623117354906796076),(948,2576175538829649066693219033194562),(949,1144053407936053374),(950,12544866895611419983925),(951,563016477834674229),(953,1491011),(954,36573732668496475066900521),(961,7969898772232433369169),(968,65289926922153753148301385),(969,4612231013361632444472),(970,72846340893921841952358536),(972,93696437038111870624899103),(979,139102583947280),(984,69521204589668203077222534),(985,51682885672980),(986,13909227870534435774484),(987,51510100117918069395687896143800533014),(989,117655865270358),(990,80273342496798),(1002,8783169755489636329807197258555433),(1003,1753174),(1004,886458763938100011655152197670),(1005,14094456503176071381047),(1008,3984960646211910934569),(1009,544968543952085012),(1010,126035128835740070322806825),(1011,37782068178775651660480541),(1012,11437553313092724973609),(1013,4612231000715100921876),(1016,139651399532665),(1018,66527097954324),(1019,139649050722388),(1020,1144033067037581462),(1023,4464391319804625461286),(1024,1878056575655551012),(1025,136902620250184),(1026,17114521783),(1030,77380624486820780614983845),(1031,117111411146824),(1032,2089338279360887753966861708214294),(1034,262474421489161487049996951556),(1044,13577312588992682000429),(1051,65289927088805083517845558),(1058,1116992771199787093),(1064,389300641935232441916208542080267184160785),(1076,77380661380308926490812592),(1077,51510140682737276699028744038772883478),(1079,118761685827607),(1081,462801633311871894194208710472142482882564),(1083,1878069771338817572),(1085,32039670540121858879045636),(1087,1477242805083996168),(1088,93695551301644764466978838),(1092,1116972980930379896),(1096,2150190453584585897409895756611588),(1102,16979361820),(1111,208915598630972),(1119,3689691127350883926025),(1126,886472666585048120431806390313),(1132,819701865049923605),(1138,13134536690778379984932),(1140,11363446580124630523949),(1142,945894395627069980082441085022),(1151,12618036868861838114889),(1152,1540287703248683087),(1153,136351656370261),(1156,1143983582973763637),(1157,25503432811),(1158,1720444882952806462),(1159,3416421),(1161,3383639),(1162,113945058843240747816501270),(1163,3383607),(1164,1720444885032951839),(1165,3416445),(1166,3121505),(1167,210015244476478),(1169,563017030409371725),(1170,231981141728482844655400983932343267865469223761395716),(1171,945879886450947027661186392086),(1172,9445579739234783150174),(1173,122060220833942),(1174,20737409104),(1175,93694961032856553415680031),(1176,186922815889428),(1177,3383679),(1179,4686035996356855111709),(1183,1612349146651205702),(1186,309519165776233357734404456468),(1188,136347495833681),(1189,18135842874291025357209612),(1190,141303955308668),(1192,51682885648406),(1193,69827176546398),(1197,141295700902008),(1199,77379222268497217418870824),(1200,12282331286),(1201,3416405),(1202,3726665687989050015817),(1203,309519165776233357734605922340),(1204,11363739315200122454036),(1205,51682885648454),(1206,1040457422434017446),(1207,3514721),(1208,117655865049161),(1209,27918057552),(1211,3449173),(1213,22884892752),(1214,423385099586273300),(1216,81919253839900),(1220,140750106255527),(1221,900801844728102964),(1222,38387896287284599861264464),(1223,314467903544854216182614892585),(1225,1116974629257904180),(1226,16979525716),(1227,1080945831702069300),(1228,262470492037476332793191841836),(1229,16979255381),(1230,14429905062),(1232,1153054008510218409),(1233,7933005284632488460420),(1234,12282150975),(1235,77380144830927622167199917),(1236,945888953394594153323787960340),(1238,11437373169657520111635),(1239,15385147574503101579341),(1240,544965795038658580),(1241,15053052129185043718210),(1242,8560262140434176327816),(1246,119305065381960),(1247,136347495686231),(1250,46734613446676),(1251,10920724715757725982725),(1254,3514709),(1255,1085495064887853192),(1256,574473699433006102560051069064),(1257,107598198429891477224464425),(1259,3383655),(1261,127008023060663),(1262,16979525732),(1265,1711436585461194781),(1267,17047404639),(1268,2793593),(1271,8120827960),(1272,114860497212376373671862328),(1273,4464422845001547194373),(1274,1085478022457639048),(1279,1157562007659987028),(1280,118756382793749),(1283,544979540276445192),(1284,2271904730338006202848682145497134),(1285,2150098843603716459575852614696964),(1287,3449161),(1295,11363464596172743024676),(1296,11990861078954968186946),(1299,17047404665),(1301,11437260579666835972134),(1304,17114259603),(1305,89464237146016167670128678),(1306,208915733127276),(1307,1531270608053510173),(1308,11363937474133482684436),(1311,8855464076159572877366),(1312,69827377856606),(1313,9445818464106941358256),(1316,3514697),(1317,193521630560273),(1319,1531279404348096585),(1322,14021056788617746677780),(1323,13909227868335211053076),(1325,1085493418036633764),(1327,51177732271744540592822693277680771078),(1328,954810955395948567),(1329,8412616117598292582454),(1330,1711436586065436741),(1334,118761685827731),(1335,1477242805084012552),(1337,23623065631),(1338,1477242805084012612),(1339,1711436586065731685),(1341,4686036011201939824671),(1342,69827377684540),(1343,9408924972660920287408),(1344,15237506057473788264470),(1346,14093884496544566927454),(1347,563017029939273757),(1348,2150128559605231334346751075393563),(1349,1878069769795043388),(1354,126033652947593186630729748),(1356,1720444882952634419),(1357,2883807),(1360,116556756148308),(1361,23623245841),(1362,140754602672223),(1364,89464237146016167200342024),(1366,15385147554160190070813),(1367,15790975910037904859156),(1369,37480611392548597034950684),(1375,4612068855185597153309),(1376,3121509),(1378,15237834833441799725129),(1379,896316942033502340),(1382,314470321470415540720478142508),(1386,1035946675980918952),(1387,3800421139085892173844),(1390,206716306628649),(1391,972895729495531670),(1393,140754200109225),(1395,1121496371095347241),(1397,202317723689008),(1400,3800484194429417726025),(1401,124830114018639879542071318),(1403,12282282007),(1404,3481957),(1407,563017031751270456),(1408,68727597588540),(1409,69827377963068),(1410,127008023060630),(1411,36573474423080044110192671),(1412,4464575988282216226838),(1413,3726665687988915740708),(1414,544987237797478422),(1415,102762605759835960454053894),(1416,17114259622),(1417,572025880273731646),(1418,8120885279),(1419,3407993),(1421,2656412220204165152772),(1423,386578382675346380550001040468561434411025),(1425,12101424440460393652241),(1426,3121273),(1427,1148557008704086178),(1429,1612349146651205670),(1430,1157562008867946598),(1432,13208377720165357772847),(1434,13208332683068834390054),(1435,17114259606),(1438,1116992766971650089),(1439,37783101291044110716018729),(1440,1135007169977704471),(1441,1010273924621928677555458154562),(1442,9298185943824139460677),(1444,1657386792527462417),(1445,2150170653798176430888464083681311),(1447,574473699433001609407595872390),(1448,4464364293807875080200),(1449,23623360603),(1453,77077876473537964384174254),(1455,1720444884026318879),(1456,1148536666665377993),(1458,122060287959063),(1459,93694961005834405560000519),(1460,140204712902846),(1462,23623245901),(1465,67798335410198960808309684846675378220),(1467,23623032863),(1468,208924121587772),(1469,1878069771674361892),(1472,25502392427),(1473,208915598377019),(1474,208915598368797),(1475,14021110831815758430285),(1476,1720444884831576111),(1477,972895729294057607),(1478,307042983687519092713074475052),(1479,1040453574210543817),(1482,999917329072070806),(1485,1148557009375445182),(1490,208915598286893),(1491,1878069770868924493),(1493,1612345298225864751),(1494,9408974517205159870566),(1497,841831266974903526344485814276),(1500,38085074311364760010285086),(1505,141295700902000),(1507,1071984270166909129),(1512,108312969494662),(1514,1657386790648406055),(1517,14093884498193834369118),(1519,140204444467383),(1520,196819762864198),(1524,14021056788617746849869),(1525,2271899778577775274351287710793772),(1527,9445818460806795624557),(1528,1040453574143320214),(1529,1148550411634647238),(1530,186923084324932),(1531,139104864895076),(1536,999917878961823879),(1537,1040453574143418569),(1539,886432171481282684980134993958),(1540,23624032350),(1541,72846304000439192561197192),(1542,139652204585044),(1543,139654889177183),(1546,1153061708514517214),(1548,2941239),(1549,14942434715137905098818),(1551,7464832944337904382840132078010414),(1552,13577366650332836921392),(1553,23622950929),(1554,1026875696326549525),(1558,208915598770267),(1559,574473094970082794893887996036),(1561,8560262142083443769477),(1562,574473094970082798742581878982),(1565,9445881515601102094542),(1568,8191327264457543311495),(1571,1144046262788169902),(1577,139654687866980),(1581,193519415844895),(1583,1148538315999994054),(1584,1148550411634417862),(1585,631416522428858316608166658086),(1587,991326),(1589,1076486768202145926),(1593,136905372663977),(1595,193520355319825),(1596,4686036006805302992976),(1597,1914091971422060592),(1599,140204713033911),(1600,16710926364),(1602,1044961020786016365),(1603,77380144830940816776732848),(1604,9445854488501685108808),(1605,15975623494759893843988),(1607,572025878461456413),(1609,563017029939494972),(1611,66526762311697),(1613,8486470664937690030214),(1615,572025875709812765),(1616,69521204589664904475230342),(1617,563001636172505117),(1619,140204713033918),(1620,66528037552201),(1622,1143983580289343509),(1627,13208377720165357969481),(1629,3375225),(1630,991312),(1631,12618716929997757128759),(1632,8120770577),(1633,8523816991),(1636,8121098313),(1637,563001636306780182),(1638,118761685573767),(1639,1720444882952609847),(1641,1531279404348022804),(1642,1603340847884836900),(1643,14429962423),(1646,15089819494550180372486),(1647,544994385696587814),(1651,23624147024),(1652,314467903544966805623409025044),(1653,47834259185695),(1654,119311306784854),(1656,206716306645045),(1662,27918278712),(1663,136903760986196),(1665,9150634525732254580777),(1667,118761685901462),(1668,1148544913069760719),(1672,122060287959175),(1673,1026923530653311108),(1674,132504641413286),(1675,279808000370424893023302664236),(1678,9445881516150320914622),(1680,15385134050509878386741),(1681,11363464596172743024660),(1682,93091900341310668878880788),(1687,1711437685778194461),(1688,140200014823574),(1691,252559716987521837668862312452),(1692,139652943814862),(1693,15385147538217070116909),(1695,14647106643980540108804),(1696,23623360543),(1697,1071983720276877513),(1702,138551887888465),(1703,11437445230550093045801),(1705,4464364293807875063816),(1707,56826647007791321735487001621160362056),(1708,247607956756593339174915981316),(1710,1153061708514517182),(1711,1657386792661884976),(1713,8377269068684285226894576910385174),(1714,55313042265361691200700503),(1719,1720444885033402455),(1724,846844682090599971607034609671),(1727,9187527987483609169974),(1728,12101573059248231096337),(1730,120960574890117),(1733,4464494902595920625684),(1742,8121098257),(1743,122060220735638),(1744,92367097372725),(1745,1711437685778686053),(1746,89462761406485872389701668),(1749,17614339905927684190041041413173665798),(1751,1540282755446136851),(1754,118210252169382),(1755,130857454854183),(1757,15237582624166085640230),(1758,24092852304),(1759,1612356293946564646),(1760,1148550411634647175),(1761,47189743978921096183509524786616369169),(1762,106394917944551474583699550),(1763,3514462),(1764,4612194980716926902345),(1765,11363739317949035880468),(1769,1711436583045472316),(1770,193520355368977),(1771,12101573059248231096327),(1773,93091900048575593386975273),(1775,89463204128345290686382087),(1776,1148538315932745878),(1777,122060220833975),(1779,140204712902839),(1780,9408979013656820613174),(1782,3657476037802967013552518815928230494878187526),(1783,93089354384378223936118804),(1784,8523817047),(1789,1035883995092918293),(1791,1148518521837502626),(1797,51177732217273365512439038432784826374),(1799,107602810147447198309589033),(1800,100616857993366),(1801,93091014622876103441031209),(1803,93091014604860055328366597),(1805,16979361822),(1807,126457259802705),(1808,139654956302436),(1812,92362802389045),(1814,108202661339699891323461673),(1816,767586900635487151066496557109),(1817,8783169831047500055721520677691433),(1818,23622950985),(1819,6936816843473492813817582807203844),(1825,14093884489946221633567),(1829,4464382312055480492051),(1834,3099179117818564100100),(1836,140203907670199),(1837,9445818437715709149338),(1840,945851479941213921694813511790),(1846,13134568225872584286281),(1849,1139528367697477686),(1852,37783101282012172315336733),(1853,37783470270965980770877486),(1854,7707625168553632251807081982967837),(1855,136903425556564),(1861,54504919637412299927791182603600052273),(1864,108210962383546307593183300),(1866,186922681139219),(1867,186922681409555),(1871,5387052824449413259317)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570404 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4a40a184450a7d 0x3b4600465388c2 0x33416d86a104ae 0x1cfc4b7847f08a6) (w 0x6ac265812b0b32 0x8ac4028653139e 0x33600387d708c2 0x4141a382cd1ab9)) (q (w 0x3c4536860b1a0e 0x1ac02780d30ba6 0x118431485ef019a 0x3363eb8007091e) (w 0x1184066800d042d 0x2292066c0070fae 0x2c0446a88b7149e 0x135c58189e90257))) (q (q (w 0x52430489cf0526 0x4aa0a4c48f016a 0xa84566412b9606 0xfbc17c84a7170a) (w 0x1fd43d088d51192 0x258c2ea8401080e 0x1cd44eb87371236 0x85e01a80cf0b32)) (q (w 0x1d6401d867310f5 0x100420385ab174e 0x229444b88990dbe 0x27405882171316) (w 0x242c095829304ae 0x1cd44b1891b1266 0x135c0ad85990e6e 0x8ac4e781ab0996)))) (q (q (q (w 0x1f5c31481490b72 0x4ae003848f019a 0x1320a4c2ed1149 0x1f6c143404d8baa) (w 0x24cc4b78149009a 0x52c2cc87350e7e 0x1f5c24786290256 0x1361018007019a)) (q (w 0x4ae15684651251 0x3c402787f90ba5 0x1ac247862901ca 0x33400387d700e2) (w 0xac423b404d809a 0x4f429940f18c12 0x38401c80f10526 0xf2c1a586590522))) (q (q (w 0x334026838b0c5a 0x292a003c7d7000e 0x1e1c2328da3123a 0x23ec3e788d10c5a) (w 0xf1c148838b0072 0x98444c404d8696 0x226c452889700aa 0x86446840e19142)) (q (w 0x3841e388b311f6 0x1c026848f006a 0x1ba46a087cc809b 0x233c47b82fd0096) (w 0x13447982071162 0x1654148848f000e 0x4dc36a404d800e 0x123c45985ab0f9e))))) (q (q (q (q (w 0x15dc1ee896481e3 0x1f3c095878708ca 0xa44468862d0be6 0x3c424788b30456) (w 0x18a41e388fb1142 0x123c00387d7009a 0xbf42e88972809b 0xa4446840f187ba)) (q (w 0x218a09bc0070257 0x3cc3e780d91232 0x1b2a09ec42f00e6 0x2464431814981b2) (w 0x17043a489330f9e 0x16ac40582930532 0x12c3ad89188297 0x2142025c2fd0daa))) (q (q (w 0x17041ec82bf0542 0x25bc240878710c6 0x2f406c86391236 0x1d8c3ad87610f56) (w 0x22844de813d01e6 0x22cc3e784650096 0x16ac0a5848f005e 0x1c47387d7006a)) (q (w 0x3064136404b816a 0x1c0258594827b 0x26f44d184248097 0x222406b880b1142) (w 0xbf41ee89c48297 0x85e04e80b10296 0x1f5c24788b304ae 0x85c4594219800e)))) (q (q (q (w 0x12c3c387d7091e 0x85e09b800711f6 0x98606980d71111 0x119407980f11379) (w 0x123c45982170f9e 0x12c3c387d704c2 0x3c609b800711f6 0x174a10bc2fd08d1)) (q (w 0x26f4036888915be 0x70c07882171142 0x24c10c812d02ae 0x12c24788b304c2) (w 0x4dc24587d711f6 0x1360038787009a 0x1d2449989190f9d 0x16ac2e0886301e3))) (q (q (w 0xe74155862d1c22 0x984405804d0526 0x4dc3eb88fb0096 0x1792025c3c7000e) (w 0xa34144404d98d6 0x4de1e382ab1016 0x228210cc2610845 0xeec65b832100b2)) (q (w 0x17142ba8e7d010e 0x1b9c48d89d70b82 0xd41f08a4b0dd2 0x1642a388f280b3) (w 0x149c105820f0f0e 0xdf417185df03e2 0x18b414c829304c2 0xaac14687ab073a)))))) (q (q (q (q (q (w 0x10ec22988dd1016 0x4142e983c70f9e 0x16609b8473054e 0x2407980730f61) (w 0x86c63d420f816a 0xf8452580930dda 0x151c10588f30356 0x1e1c12885df0a4e)) (q (w 0x83c07282e305c2 0x4dc229847500b2 0x202c155828d0532 0xb8c2ef4059878e) (w 0x1642a582ab051a 0x1661e3880b0532 0x24a072cdc90255 0x23ca107c8d1042e))) (q (q (w 0x4dc22980e504fe 0x16421589bd1166 0xaac14c862d051a 0x12c1e3880b073a) (w 0x83a02cc0070fae 0x95c09681530c12 0xb344d0815681cb 0x174c08282910386)) (q (w 0x200409541378bde 0xf74229847d0dd2 0x3b43c38257025a 0x55e1e3848f1166) (w 0x14fc0a18151041d 0x1e1c12b812d02ae 0x123c459880b01da 0x18342ca4143878e)))) (q (q (q (w 0x3b412b4157825a 0xa4447988d102ae 0x50c1e3848f1166 0x1c0258059137a) (w 0x1c8c327878681db 0x4b4049850116f6 0x54c326860911a2 0x344c0824143816a)) (q (w 0x153405885d304ae 0x1e44450814b067a 0x182c148842511a2 0x1654479814304c2) (w 0xf1c24788b301da 0x1f5c003804b00b2 0x22243058136820b 0xf9209bc3c704c2))) (q (q (w 0x3cc4508473083a 0xbc01b80e50a7e 0x22cc12b8137029e 0xf1c4058787091e) (w 0x2d40588888805f 0x52a017c3c7005e 0x396a072c0090022 0x119c4688151051a)) (q (w 0x394212834311ba 0x182c08185ef025a 0x3b4017801101ae 0x27402c848f1166) (w 0x12c1e3880b020a 0x4aa072c0070fae 0x24c033835705fa 0xc841a180570c26))))) (q (q (q (q (w 0x35c1a583dd084a 0x3ac072814b013a 0xbc00880090f0e 0x16424788b301da) (w 0x1f5c02583c7020a 0xbc06b853b000e 0x12c02c80ed020a 0x26fc003c7d7000e)) (q (w 0xed410080c08023 0x1ba40ef82b90222 0x25ac53e89230f9e 0x2904228895312a2) (w 0xfb444388e708fe 0xbe47d845d0b56 0x1f02025c45d1625 0x1c0008059962a))) (q (q (w 0x2f408a40c1891e 0xfb46758863166e 0x3961e380070f9e 0x3941e3848f1165) (w 0x3b613d855e81cb 0x1dc2060c0c101c9 0x117c3e040e59546 0x215453d87c08207)) (q (w 0x2342082c0010fee 0x1de2017c8b3005e 0xbc08280010dfe 0xe2c247862d0522) (w 0xf1c00380c104ae 0x211400080068183 0x1fba082c3c7000e 0x3246654111891e)))) (q (q (q (w 0x1c42a81030f82 0x123c1ce862d0526 0x39f208ac0c1020a 0x222095c5c50aa6) (w 0x4aa044c00111ce 0x1cdc39f891b12de 0x44c16a41378b32 0x1c1e382e3005e)) (q (w 0xa64155839d0c5a 0xa4408a80c10472 0x4dc067817c805f 0x4443ce829903e2) (w 0x1c08a8293006a 0x4060839d0c5a 0xbe2478007005e 0x240c4c980ed10a9))) (q (q (w 0x445b40c18172 0x412088c8fb01db 0x2d4058801b00a6 0x2e406087c1005e) (w 0x6c02983c7000e 0x24c01780b50162 0x9ec36d862c8183 0x1c4c988550a5e)) (q (w 0x4162aa802f0172 0x3592089c55706cd 0x44c4c9810508ba 0xf1c06081110a52) (w 0x1c01780b9013a 0x1b3c47d40c18126 0x5f43a38993166e 0xbc05a809d000e))))))) (q (q (q (q (q (q (w 0x11ac3e74105840e 0x218c49886c71226 0x414103802f013a 0x1c00080070696) (w 0x157c3e041118182 0x264c42a811384f6 0x30410381050222 0xbc05c80070126)) (q (w 0x1644c940c18696 0xbc10380b9000e 0x1c10380890696 0x222082c0c10696) (w 0x2260608007078e 0x14c1d58b3110a9 0x246c4eb88b713c6 0x166439b873508f2))) (q (q (w 0x18b424383c71326 0x260445685891152 0xa44082801b0112 0x2d420580c10316) (w 0x1c01780b10172 0x1ac12a86128113 0x38b459a809302b6 0x127c2cc873513ae)) (q (w 0x2244c58993000e 0x2e40f6805310aa 0xa444544053805e 0x14e029802f0172) (w 0x264c0298df1116d 0xf1c003802f0172 0x1c00088a080a7 0x2261e380530112)))) (q (q (q (w 0x23fc22f80010f9d 0x27449886c71226 0x1c02983ed005e 0x3452029c089078e) (w 0x1ac049408982f6 0x27400887b280d7 0x46003802f0002 0xc14003865f0f81)) (q (w 0xbc05c801100a6 0x33c4c540b18aaa 0xbc05c8053060a 0x44c04940b58022) (w 0x2c44cb80b50112 0xc1445586e310aa 0x2e4003801103da 0x1e1e38053005e))) (q (q (w 0x1f1c22f8e1f07fd 0x1542c288c905fa 0x1e8c00380a90696 0x73442d401180aa) (w 0x136404985bf1192 0x81c44c8c89086e 0x15400388d70022 0x2b8c21c40118bda)) (q (w 0x15542f680070b0a 0x4d4401402f840e 0x19d43cd829f0cda 0xfb40178093000e) (w 0x1c59f8c2480a7 0x2b0428140898126 0x22451f88590b8a 0x1c04982070aaa))))) (q (q (q (q (w 0x1c2dc80948163 0x136400880b10112 0x14c21b85bf0bda 0x2261f68207005e) (w 0x11ac058c6bd0f19 0x140c42c85cb016b 0x1b1c366891315f2 0x13642df80890802)) (q (w 0xbc0498053086e 0x17b41f68007040e 0x2cd43e240538022 0x1b1c12f89d70b0a) (w 0x2a420087e715ae 0x8bc029801107da 0x3202044c78d000e 0x3245788ad70152))) (q (q (w 0x44003808908be 0x2f7c3cb408980a6 0x16143d08af108a6 0x114c5ef820c8173) (w 0x1004363891311fe 0x1c04480b90152 0x46029801107da 0x1ebc22e8af11901)) (q (w 0x4402a87a30f36 0x1e8c18387ae80a7 0x154029834b040e 0x142c73640538022) (w 0x161422a88d50cd6 0x275c01a820711fe 0x238448086cd15f2 0x1544e687531a5e)))) (q (q (q (w 0x28dc36389130022 0x2261f6800700a6 0x2242e2850118a5 0x28dc4e687531a5e) (w 0xfb40038053053e 0xb1407040118022 0x14e1fc85970b92 0x2be43a889090b89)) (q (w 0x2744280812d19aa 0x1dc2f68b2d11aa 0x1c02a84e515c6 0x4404585850862) (w 0x114c54340898b2e 0xbc21a85770f36 0x14c04488a50bda 0x1c01a8e290b0a))) (q (q (w 0x44045843100aa 0xbe12c82070b2e 0xbc003822f0e39 0x4b448489668113) (w 0x17b459688d513a2 0x2242728ae300ee 0x1c01a858500a6 0x44045843100aa)) (q (w 0xbc12c82070b2e 0x18cc2e1810a80a7 0xa7c5568aaf0cee 0x2cfc3e287a1184a) (w 0x39e4464408982ca 0x1c2c280890f46 0x24c017820700aa 0x2a44a2402f80a6)))))) (q (q (q (q (q (w 0x11942a14053853e 0xedc59b88a50113 0x214c3cd87bf01b2 0x2e61038555000e) (w 0xfe402a82c515a9 0x22c01780b90862 0x2d22060c5970022 0x4d439380930966)) (q (w 0x17140298751025a 0x1e2c3d78501053e 0x2cdc06088e111aa 0x81c02a800701b2) (w 0x22c01780b90b0a 0x257a029c5970022 0x251443381350bda 0x216404a88d90ed2))) (q (q (w 0xf0c2c2805310b6 0x1c01a8207005e 0x22c21885b900aa 0x1562017c5970022) (w 0x10c4003879107b6 0xbc2cb80110116 0x235409a821680a7 0x23dc63985850126)) (q (w 0x440458431000e 0x9a05cc02f0b2e 0x1f143d085cb053e 0x17c459182fd14c6) (w 0x1ba4375890f141e 0x31cc04985bf08fa 0x16141ee8007006a 0x1542f6843508a6)))) (q (q (q (w 0x165c008808b0862 0x422013c02f0696 0x11f43d486e90152 0x10d42298027119e) (w 0xf7405c85ed0b0a 0x22c2188055000e 0xbc1a585970022 0x19f43b2402780a6)) (q (w 0x24c2df82fd0ee2 0x1e2c2c28c730efa 0x14c013877f0f0a 0x22c2188055000e) (w 0x9e01785970022 0x1bec05589d7047d 0x2e64e98ce90c96 0x172c1178abf0f41))) (q (q (w 0x26a060c5551afe 0x24c71480b911ae 0x30409a82170ee2 0x16142d4809315aa) (w 0x1542aa85f518e6 0x440458431000e 0x26e013802f0b2e 0x4404584310f21)) (q (w 0x324a008c02f0b2e 0xedc4be8b0b048a 0xbf42d5834b08ca 0xbc00380110f9a) (w 0x233a008c09b004e 0x14c04d80110b0a 0x303c054844a8023 0x1c2e485290f5a))))) (q (q (q (q (w 0x442c1805511be 0x219457385a4804f 0x237c00380930b7e 0x10c42c288d300aa) (w 0x165c1b3808b0b06 0x114c4bd402f8022 0x1394451843519a6 0x1e2405483e1005e)) (q (w 0x16a402a80070f5a 0x23f42c288d3129a 0x22c2c18431004e 0x9e008859706ce) (w 0x1c1437d89d70fa9 0x234c3448ae710ca 0x16145a2809315aa 0x81c47a834b18e6))) (q (q (w 0x160c46f88eb004e 0x441b3808b0862 0x462cb8055000e 0x323a013c583099e) (w 0x31cc67f879d08ba 0x22c401380070d92 0x1ab2017c5970022 0xa5c3288227043e)) (q (w 0x1c44061806500ce 0x38b440887070602 0x4d40b2822f0652 0x22a029c7e10a1a) (w 0x26442a8597043a 0x38a4029409b8022 0x9c003802f0126 0x21542cb8305115a)))) (q (q (q (w 0x22c404d82070132 0xbe0088e7f0022 0x4400384a1004d 0xa7c216848080a7) (w 0x15421a879d08a6 0xf6c029808b19fe 0x1f840498ae31126 0x26442a80270a02)) (q (w 0xc142c288a9000e 0x14e01780110b2e 0x22dc2d584651319 0x1f0444983db00a6) (w 0x14043f0809315c6 0x26442a8027005e 0xc142c288a9000e 0x2632029c0110b2e))) (q (q (w 0x140444983db1542 0xc142c288a9005e 0x14c4ff85ab0b2e 0xb12045c0270022) (w 0x27fc045834b086e 0x14043f0809300a6 0x215401785851152 0x165c00383050132)) (q (w 0x1e32008c0270022 0x161c00840279a5e 0xbe64b88528023 0x14e37c873b106d) (w 0x268c431802f0ee1 0x34442128ac708a6 0x44029801301ae 0x8ac0d5402f834e)))))))) (q (q (q (q (q (q (q (w 0x23d409681350126 0x228c4698ca91362 0x26663b87648117 0x1cfc14f896f0f36) (w 0x9e4045859b0fc6 0x24b4126408b800e 0x139c11581ab025a 0xf7418080930c4a)) (q (w 0x1e1c46888f9053e 0x22c3d588dd0296 0x109422983211346 0x16342c88d11199a) (w 0x8bc0d3840b0022 0x1440098007005e 0x14606b80f3013a 0x24a045c1b10125))) (q (q (w 0x18444b4409b93ea 0x102c17882ce8173 0x10346f640c1885e 0x1a7427083cd0616) (w 0x142fb82cb0c3e 0x1cfc5248133026a 0x19fc5b3873d0e4e 0x9e41178add0e82)) (q (w 0x33e14b83f307ea 0xac1ae832306b1 0x89c310865b00ca 0x382c14b80cf12d2) (w 0xd42bb83f507e6 0x1cfc52487371236 0x18446ed867f16ce 0x9e41178add0e82)))) (q (q (q (w 0x16ac73d8c1e80cb 0x48438f818d0d72 0x1432b865d135a 0x33e09a8133045e) (w 0x2d4206bc2790edd 0x187c0ae821506a2 0xd419480d7019e 0x1cf4393867f0e6e)) (q (w 0x2b743a086111bb6 0x33e0328279045e 0x147c2b7839f014d 0x35e064831e814f) (w 0xbf439b822d0e65 0x3860498da10b3e 0x1eaa082c22903dd 0x119400882bf126e))) (q (q (w 0x4d41404111800e 0x934202868705d6 0x2a6448683790492 0x42c160807b01f6) (w 0x24cc4bb8b1f021e 0xf641e886110c6a 0x150c3aa87490e9e 0x1e1c3d58d2f053e)) (q (w 0x239c01a8111031e 0x1c04e84650022 0x44e2838c788223 0x39ca08ac0291ca9) (w 0x38436f41218b1a 0x1a942c9813e81c3 0x15409f413785e6 0x6c103405585e6))))) (q (q (q (q (w 0xc7200dc31d0696 0x6c3554137826e 0x132c307401b826e 0x3a7c3994137827e) (w 0x24c13e859f0e6e 0xbdc36e86a5026e 0x22242c686e5091e 0x6e179801b0022)) (q (w 0x6a0a1c1370125 0x2a2a0a5c2f30d3e 0x166414887371d3e 0x222417b86e10296) (w 0x6c2c8801b00aa 0x1b942c687ee8037 0x22242c980e080ab 0x1c008813f026e))) (q (q (w 0xd9c352858b0dba 0x26c202ac6e500aa 0x138c04940e1825a 0xbd42228418826f) (w 0x1b941c486c506be 0x52e02a838306fa 0xe240a585830e85 0x1541c1837d0dca)) (q (w 0x53e1b3851a8297 0x384a02ac01700a9 0x11d45c7415184ee 0x55e169853c82a7) (w 0x13020bec2770b49 0x13d4504418d885e 0x70e2798bea8363 0x1f520e6c0ab09d5)))) (q (q (q (w 0x4cc00241ed84ee 0x7be2838e8a800b 0xd12100c0350d51 0x894049420784ee) (w 0x5160a28092841b 0x24a107c2210125 0x135c04942178456 0x88626e8092843b)) (q (w 0x24a112c4cb0125 0x1dc049422b89a2 0x1c6038809280ef 0x24a037c06f0125) (w 0x5d4049417382e6 0x5ee0bd809282eb 0x24a0bcc1790125 0x5340494147828e))) (q (q (w 0x1d603a8092829b 0x24a0d2c1a50125 0x6b4049417782ee 0x6ae0d58092835b) (w 0x24a0d9c1b30125 0x62c0c14093835e 0x6160c581848307 0x13ba0aac18b02a9)) (q (w 0x62c27441af8316 0x1e60c58078845b 0xbd4397850f084d 0x1a9426988890816) (w 0x62c13e82908317 0x1a942698889043a 0x8e608b847e8317 0x8fe0b28d4f09c2)))))) (q (q (q (q (q (w 0x24cc4b785fb019a 0x1d0439a873f0cfe 0x62c37c827b0b3e 0x1c6c0a5840b0f7a) (w 0x87425f84d31112 0x161444440cd8d4a 0x8fc1b481808317 0x1d0439f867f12de)) (q (w 0x161444487bd0b3e 0x190c05d4181800e 0x2fcc25a86f10a4e 0x161444481810e36) (w 0x33417a814b0d4a 0x60610b81b28177 0x2f407484e102b6 0xbd4352841f084e))) (q (q (w 0x1cb2074c0cd0522 0x1be4074845318ee 0x1cfc4b787410cfe 0x1bc440280bb0b3e) (w 0x1ef42c2888906d2 0x364222842681d3 0xbd414882790df2 0x9f4003418b8316)) (q (w 0x2ee0c580ba847f 0xdb2074c18b01d1 0x1b7c0c5c42f00ee 0x6c06680bb01d2) (w 0x4dc0c540bb85ea 0xbd4352801b0dbe 0x1dc09b836c819b 0x3ae07581b481d3)))) (q (q (q (w 0x3a2128c2d10899 0x50c17a804f0866 0x52a027c01b0d4a 0x15ec24b42558fca) (w 0x1cdc74f825484af 0x1b7413e814b0b3a 0x13e003804f0b22 0xfc25f8c850885)) (q (w 0x2ec09480ad027e 0x6c35280010dee 0x9f402786e10296 0x80200dc6dd000e) (w 0x81c3ff803f807a 0x10bc029868f015e 0x21dc1dc86df03be 0x2ac05186511002))) (q (q (w 0x168452b87410e6e 0x6c09a86790dee 0x1b840a586c104fa 0x334a00dc007009e) (w 0x258c4008a8b048a 0x1b7458b805385fa 0x28e0a580cd0176 0x1b8405180010ded)) (q (w 0x6c0a18007009e 0x44444401b8d4a 0x28d4238401b8036 0x56c06b404f985a) (w 0x1c4289801a8147 0x9c40a28662815b 0x5dc00d40af8116 0x243c12b84008177))))) (q (q (q (q (w 0xfec52b40cd92c6 0x4a609a859f0d6e 0x4fe3b0870f08dd 0x4920a5c3cf18b5) (w 0x1242092c14d062a 0x2c42103c0090866 0x2bdc579425582f2 0x108212bccbb02f2)) (q (w 0x2f42298575092a 0xafc0ca86d70b9a 0x24cc4eb87410cfe 0x9b6294859b0e6a) (w 0x9ba138c06b00a1 0x6a06ec17701ba 0x12c41e082431866 0x90e19d8d430986))) (q (q (w 0x9f4137c64719f9 0x9cc16b818484ff 0x1b400d82f10a26 0x364079807300ee) (w 0x6a603881a880db 0x35606a81771a61 0x622140c2790a71 0x32842124287999a)) (q (w 0x114c0ad8c068513 0x275c49988ed1cc2 0x2e2c02842918a52 0x2413840518012) (w 0x834057815884e3 0x8ac0bc81b30116 0xc3c26a8794815f 0x90e17882428533)))) (q (q (q (w 0x2b209ec13d1655 0x8240c240ad82f2 0x36e06d851304e6 0x8160da82050115) (w 0x6c068807901e5 0x8260bb818080f3 0xa860bc82250365 0xae016802b12d1)) (q (w 0x12016c6150d21 0x19fc4d88d23052e 0xa9e67887410c22 0x104a118c2970461) (w 0x125a155c4150766 0x2032156c50d0272 0xd1c21341a5834a 0x5e464d83850882))) (q (q (w 0x4141d4827502ee 0xb9c33185730a3a 0x87a0bbc0d9042e 0x282c519819d00ba) (w 0xa6c14a8a5f013e 0x54409a85b5044e 0x8bc3088e170ca2 0xae63da859e8563)) (q (w 0x4c02a42c584fa 0x2a44be4055801a 0x9f40548d8a8597 0x51404942cd826a) (w 0x1d409b853f042e 0x3641a38de08127 0x942167c4730636 0x4b40d542d38202))))))) (q (q (q (q (q (q (w 0x23241c08de885ab 0x275c0f642d784fa 0x19520f6c7410e6a 0x14b45d58169038a) (w 0xa542fe865703fe 0x258c38c89d71d2a 0x1cdc39a81390cfe 0x33c44d881cd0e82)) (q (w 0x2a4243822f04f2 0x37616880dc839b 0x3a5414d82ff1ab1 0x1cdc4b18719080e) (w 0x73467882791362 0x222c46f862d0152 0x228c3d6803b11d6 0xfe42ad80dd10ca))) (q (q (w 0x8940bd84b68077 0x18b201dc03b0a82 0x15fa06ec8d3059a 0x3a54432857b1416) (w 0x275c0998251146e 0xa6c14a867f12c6 0x1cdc39a8a570526 0x9f456e82c50e82)) (q (w 0x370446f80070152 0x23ac445803b01ba 0x82201dc7ad06ce 0x102037c06f026e) (w 0x1542a084c50e16 0x376402886480ab 0x7fe2a2834f0ae1 0x11b20abc1c902ad)))) (q (q (q (w 0x9e40dc40e781ce 0x219413c82b88373 0x94c173829319ae 0x72610b87ad0152) (w 0x6cc02082cf0311 0x1dc4348055134e 0x6aa020c217026e 0xb44350886501c2)) (q (w 0x178422982ca80ab 0x6d46a6821d168a 0x2a402a82e703d2 0x85c0ab80410f5a) (w 0x87466988d280ab 0x4b439b81ad12c6 0x21940c489b119e2 0x154038801b1462))) (q (q (w 0x10445187ad0152 0xb62020c21702ae 0x9e43ff4055855e 0x6b403881588413) (w 0x826104815b0366 0xacc17382930571 0x894656858b0412 0x154003886704f2)) (q (w 0x163445b4209842e 0xa8403580ac855f 0x82610b82af0412 0xaa44b081a502ed) (w 0xd2c13a80d902e6 0x38820b9c0df01b2 0x33c439b896319a6 0x3840da4177914a))))) (q (q (q (q (w 0x32b40bb813700ee 0x1382070c217000e 0x6c0ad81a9017a 0x5de21581a70356) (w 0x5cc43380e1055d 0x23943ba40e18412 0xb347104173826a 0x258c3b68006834b)) (q (w 0xbf40038cf10e6e 0x82440288608413 0x5943ec4209919e 0x1cd44eb87410cfe) (w 0x5400c801a8543 0x181c040400f801e 0x42c08780fb004a 0x34009801a802b))) (q (q (w 0xafc6a7400d802e 0x23f446f88650fa2 0x5e14f86808027 0x6603580710035) (w 0x960f381eb0369 0x2ee13a81450175 0x215a0dbc1b71135 0x20a20f3c8550002)) (q (w 0xaec15241eb83ae 0x6f416142af856a 0xae66648860837b 0xb442a7820b1b69) (w 0xb1619a82c398fe 0x214a165c0dd0572 0xb2c162c8a3058a 0xb3e66487a88597)))) (q (q (q (w 0x1ffc106815b0359 0x162c159825309ce 0x1c13c859716d2 0x2a44d8812d0a1e) (w 0xb660038279059e 0xa5414d8b310cb9 0x28dc340838d0af6 0x226c01c87bf0f36)) (q (w 0x184413c803505b2 0x275c39b89630e82 0x33c439f896f0e6a 0x2262165c0070596) (w 0xb2e16588db1992 0xb6647a8cc91145 0x2a8c3b242cb8596 0x2a43f542db8f52))) (q (q (w 0x25bc00382db05c3 0x245216dc5990e7e 0xb8e19680c502d6 0x2162165c2db0595) (w 0x219446c858b19a6 0xb6e2f7800704a2 0x40401d80410391 0x17bc0a1800705b6)) (q (w 0xb4c429403b8596 0xea020c5ef1146 0xb2c0a1804113d2 0x10644e87ac8077) (w 0x1214587834d17c1 0x39b402080a9080e 0x29cc71a849b171a 0x1554173825303a6)))))) (q (q (q (q (q (w 0x1a043d641c98bde 0x1f12169c2930202 0x1f243c6858b039a 0x243c4b181c90fa2) (w 0x25bc39a89d70e6e 0xb9c15980430e7e 0x9e42f7861105a6 0x72667887410cfe)) (q (w 0x2d2a0e6ce1f0909 0x11fc14a88970606 0x162c5398dcb080e 0x228c3df86750f36) (w 0x7340b481c91136 0x1cfc4b7873712c6 0x74c33f82b31456 0x184416982e704a6))) (q (q (w 0x17bc13c8cf10e82 0x50c01a80070076 0x6d201dc2cb042e 0x640e4c46d0176) (w 0x1e8451880d9043a 0x1cdc17080530f2e 0x85c0a180070b32 0xb445528ca28287)) (q (w 0x1c0a188530f36 0x27c45b941438bde 0x14c1718b0f19ba 0x1e8c3c687a50936) (w 0x258c48d8d3b12de 0x1cdc39f86bd0e4a 0x50c1178cf104f2 0xb2c01a80070aaa)))) (q (q (q (w 0x1f4201dc03b0b72 0x7c4d840539c36 0x7e015887f0042 0x22d443685e70f39) (w 0xee01d81868043 0x1cfc44a896f0e61 0x50e01d85990002 0x15540c3c0010121)) (q (w 0x50c02c88a6839b 0x56c0d5403b8076 0x33545958211025a 0x13cc27a8aeb1196) (w 0x258c48d8a5480b3 0x22c02b82048287 0xb842c5886480af 0x65c4d142118f2e))) (q (q (w 0x114c1b8836f062a 0x1ad44f7847f0792 0xec03b8221085e 0x1cfc4b7821104f2) (w 0x2a8c3bd41978b32 0x166439f896f032e 0xec1a580390002 0x846235878c832f)) (q (w 0x17a45b084531875 0x1e5c170886508fe 0x1eda165c73f12de 0x17f43f18969017e) (w 0xde435d81d519ba 0x29cc0a58107090e 0x184433f878d0f42 0x275c39b89630e82))))) (q (q (q (q (w 0x2db411782790e6a 0x41e2cc873f12de 0xfbc2298d170945 0x28dc63382950536) (w 0x18445b681070d02 0x275c39b89630e82 0x166439f896f0e6a 0x2cc42f5410784f2)) (q (w 0x34ec1e787a1090e 0x2db408389ef155a 0x25bc39a89d70e6e 0x8bc13c85990e7e) (w 0x1cd44eb8059085e 0xec03b873d0e4e 0xb2c2cc8737121e 0x1dcc1a580390b32))) (q (q (w 0x16601d842f032e 0x2da45d982b30085 0x4ec46f867f12c6 0x1d0439b845308c6) (w 0x33c41b289b105c2 0x1f1c6fd87a304f2 0x16446b885b1192 0x25bc5514059832e)) (q (w 0x1eea083c73f0ef6 0xd2c01c800100b2 0x83407540598076 0x364036846d0176) (w 0x2ee35a8a31085e 0x12740ad81471bfd 0x16f468b84ff094e 0x15dc2bd83ef14ca)))) (q (q (q (w 0x100414b829d05ee 0x246c4b18143080e 0x166439a89d70e6e 0x16404b803a81d7) (w 0x49404e80ea812f 0x3542c5801b0ab6 0x16435a80771462 0x22ec1a58039006a)) (q (w 0xec11080970002 0x65e54d8de681d7 0x15dc169c2450801 0x29dc2808b7b0b8a) (w 0x156a16dc91b12c6 0x3ac45c82db032e 0x166439b873f12de 0xe404b80590002))) (q (q (w 0x11b202cc03b0696 0x6d45a780e3041a 0x25e0a68315024a 0x8202cc059000d) (w 0x16445588550b16 0x8601d834b0072 0x2ec2c580970035 0x1ad403b8a3101aa)) (q (w 0xec01080978442 0xa5472585fc8043 0x2db453989990d76 0x297c09c87c10296) (w 0x2cc40ea879d1c2e 0x19fc30889d712de 0x166c3a087350e7e 0x21b44568279045e))))))))) (q (q (q (q (q (q (q (q (w 0x121c01d834b0072 0x16445580211152 0x114c52587788177 0x2052075c31b01c7) (w 0xe1c20b841303c6 0x379c59b8453017a 0x65e28084c6824b 0x3ac4538125116a)) (q (w 0x1cfc48d891312de 0x22b42cc87370e6a 0x35400d801d0f3a 0xe405d88551462) (w 0x22a4455803b0696 0x8600380590042 0x51c00784730a7d 0x4dc10b88690532))) (q (q (w 0x2fbc06640598bde 0x166465e87370792 0x2364096805910b2 0x4dc03b842f036a) (w 0x842f782170076 0xd8424e4059801a 0x14fc0a38519036a 0x21a411a800f08e6)) (q (w 0x2ee2f78137042e 0x56c4b48a0104d1 0x10bc0da81b3025a 0x336117827900ee) (w 0x184433f8217026e 0xec02c8cf10e82 0x2543ae40598042 0x3ae03b81b511b2)))) (q (q (q (w 0x2441b382790169 0x3ac67887351226 0x16404883671336 0x85c01d81370aaa) (w 0x3640e440598042 0x4dc05ac0771462 0x3a2075c00d042e 0x6d45e881e901ce)) (q (w 0x1bc09b80771462 0x3ac073c349042e 0xec037813710d2 0x85c2f7800d04a2) (w 0x33202cc0590042 0x166c3a0867f0c22 0x8410b803b026e 0x33602c885504f2))) (q (q (w 0x6cc3e081030145 0x33c439a80a380ee 0xec09b80cd114e 0x215413c8021042e) (w 0x2d4073405980b2 0x3402c806f04a2 0xec09b821710d2 0x8600380210bde)) (q (w 0x30201dc1791339 0x8ac03b818b062a 0x1664b6817b0676 0x317c0a989b5067d) (w 0xcec1158077085e 0xf6c46c89c4819b 0x162c430885314c6 0x5e46da40e790ca))))) (q (q (q (q (w 0x8407380e985a2 0x39c170879681cf 0x1dda073c02101d2 0x822074c89f1546) (w 0x332447a80eb8b16 0x33c439f896f01d2 0x1af416740e981ce 0x1c9407480e704f2)) (q (w 0x8bc13c80e90b72 0x45c1b240e781ce 0x8406680e681d3 0x215c0838cf081cf) (w 0x841b388c104aa 0x1ba4072410781ce 0x218446c80950286 0x41c2dc802104aa))) (q (q (w 0x844117823a812b 0x244c13c86bd0b72 0x41c04a8cf10e6a 0x1524007409581ce) (w 0x3962a085ef0e16 0x15042f78a43039a 0x8404a8217044a 0x89452180e4812b)) (q (w 0x39610b85ef0a82 0x224a04ac095000d 0x22c406680e79992 0x2da2083c0950042) (w 0x1de412983e119ce 0x224c11580a3041a 0x25bc08388a70ace 0x9e467887350e7e)))) (q (q (q (w 0x22c4010825510aa 0x36bc69b40a3812a 0x117c06b82bb0656 0x292a06bc913125e) (w 0xeb43ce411788be 0x215408388a7024b 0x8405188b504aa 0x8407280a3812a)) (q (w 0x8472c80a2820f 0x49c09288b48393 0x840518225001a 0x72442a8107114e) (w 0x178204ac007012a 0x1d0433f8d4f0566 0x41e1598b688147 0x375a092c27d0a1e))) (q (q (w 0x5cc16b4127865a 0x243c2dc82c50b16 0x25413e85a10e6e 0x9f42878095024a) (w 0x10bc61a4125812a 0x8b41bd83370782 0x165c2c58c3b0bba 0x1dc20e4c5e9012a)) (q (w 0x114c23a8a4b0586 0x1cfc4b781250392 0x49604a827d0b42 0x33240a58a730591) (w 0x1142bd8a370f1a 0x149c1c780c7094e 0xacc23a8ca7001e 0x353c44080a319be)))))) (q (q (q (q (q (w 0x275c3a0867f02ca 0xd439f896f0e6a 0x9f42d0873712c6 0x266c27d85e902e2) (w 0xcdc1e08c348147 0x30ec2ee822d06f6 0x10bc28785e90b16 0x4940518cc91132)) (q (w 0x266c27d827d0b2e 0x162c46740a3812a 0x167c39b890f13a6 0x9f405188db0072) (w 0x116413540a3812a 0x18c40e781270936 0xf7c3c440c7806a 0x243c4e980c711a6))) (q (q (w 0x1cfc4b78a491236 0x9f42d0873712c6 0x31e04a80010786 0x31c45186bd0f35) (w 0x31e04a827d0146 0x25413e82cb0b41 0x31c18d80c7085e 0x31e04a827d0a1e)) (q (w 0x31c058c0b10fa1 0x31e04a827d0146 0x156c092c6bd0f3d 0x413e80a3018e) (w 0x1af43d140c7812a 0x28c063812791be 0x2202063c09504fa 0x1cfc4b78d4f0472)))) (q (q (q (w 0x9f42d087410cfe 0x25413e80a3024e 0x9f405840c7818e 0x2c606380950146) (w 0x23d4063c6bd0f51 0x25413e80a30162 0x2c65b288808147 0x162c42c82cd0f2d)) (q (w 0x1af43cb4127812a 0x25413e812710ca 0xc9c1ad4127900a 0x1e820b8c3cd00c2) (w 0x1cdc487858b02e6 0x72604a827d0b42 0x2fc405e81070329 0x19fc05181c90f36))) (q (q (w 0x25413e85a10e82 0xf6c2c040a3824e 0x3a5c65e8b6d0266 0x2a416689b1080e) (w 0x1cfc4b7873712c6 0x16843a0867f03c2 0x1eb2083c22f04fa 0x49c04a81070146)) (q (w 0x1e341668e1a8147 0x28c3e880950393 0xf5c5a188728147 0x332465e8605079e) (w 0xd43a0867f03c2 0x246c5c086af045e 0x168439b89631d2e 0xf45a841cd84fa))))) (q (q (q (q (w 0x13840168201042a 0x7343b78a0b0ffe 0x28c6ed8b811d2e 0x184433f840b0b92) (w 0x258c01a891b0e82 0x8bc13e85a10e6e 0x28e04a81270d5e 0x14b410a82bb0b1d)) (q (w 0x1d0433f873d02ba 0x73e117827d0b42 0x3a5c2fe876f0cad 0x292c3b241e9806a) (w 0x168439f896f020e 0x114c093809504fa 0x7243e840a38146 0x1e32051c0950146))) (q (q (w 0x9f405186bd039a 0xe2051c095024e 0x31c05188f501d6 0x28e051809504fa) (w 0x31e04a800109f6 0x254000827d0249 0x1c05180c70ab6 0x23e0b2808e8147)) (q (w 0x2152063ce350a6d 0x297a075c0a3100a 0x1d04308822f044e 0x22c2092c27b0b36) (w 0x2e3c45540e781ce 0x39c071842f0162 0x1cfc4b787410cfe 0x25413d88b10b36)))) (q (q (q (w 0x2c6051800701d6 0x80409989c712d1 0x353c4408165017e 0x9ec0f086110ca2) (w 0x60a071c67f045e 0x25b426183390a96 0x632073c30f1a86 0x2e1c19840eb85ee)) (q (w 0x105c00e857707ea 0x2f433381e30826 0x28c37a4127915a 0x26cc65e40a38162) (w 0x73c39c81e30cba 0x19fc39a89130192 0x16743a086111bb6 0xa9a058c22f04fa))) (q (q (w 0x19fc1178b670c42 0x60e13e859d0e82 0x2d420e4c1331635 0x27cc54a41cd9636) (w 0x167439b81330156 0x28c2878b9a839f 0x24406e809504fa 0x3761b380a30aaa)) (q (w 0x6f2100c2030566 0xee42ba812f038a 0xb4a104c91b0b82 0x22440e281990af6) (w 0x1dbc104829d037a 0x275c3a08651039e 0x1cdc4b18e970e6a 0x70a0e2c27d0b42))))))) (q (q (q (q (q (q (w 0xe5c09780830936 0x2a2c45785c50772 0x25bc39b891b049e 0x377c34b41c38e7e) (w 0x101c04183ef0936 0x4cc12285a30802 0xa5c0de81f90332 0x1d0432881c3053a)) (q (w 0x3a5c01a873f12de 0x9f42d0873712c6 0x7e414e81bc8387 0x4d451987e50dfa) (w 0x1cdc32886110386 0x172413e85a10e82 0xf0c0518555012a 0x1ee20dec0070816))) (q (q (w 0xd40e287a31cb2 0x6f420583c30146 0x25413e86bd0b92 0x15540c380070402) (w 0xe6c2e241bd8146 0x232a0e1c91b1516 0x1020e2c8eb0b16 0x16743a086110d02)) (q (w 0x180a020c09504f6 0xabc32d80a91d2a 0x9643b982bb03c2 0x1cdc4b187410cfe) (w 0x8bc357827b0b3a 0x7140208053050a 0x2a6c2f04041812a 0x9ec2ce873f12de)))) (q (q (q (w 0x17245e181bd012a 0x14e15980a30aaa 0x258c74b86af007d 0x18441178ddb0e6e) (w 0x67c13d859d0e82 0x3a5c6ed8a0b09c2 0x1dcc357822f0ede 0x1844328867f04b2)) (q (w 0x16e448589630e82 0x9ec2ce87371236 0x190408f8226807f 0x1c4c38b80830c02) (w 0x2c040d085790b5e 0x170454581c30b8a 0x258c3a0865107d2 0x1cdc48d85b91216))) (q (q (w 0xc22041c27b0b3a 0x2fa434e843f0e1a 0x32f4300865b05de 0x9643b982bb01d2) (w 0x25bc4b187410cfe 0x246c2dc890b0e7e 0xa1413d859d0e6e 0x71630d85a2823f)) (q (w 0x148c4f8805d07c5 0xa8c0e280a10bee 0x18f435387170d16 0x50431d863f0c82) (w 0x47c5dc819916a2 0x1d0432882590ee6 0x242c39f896f12c6 0x167439b891b0b72))))) (q (q (q (q (w 0x20e041828504f6 0x19444f981a1080d 0x167439b89630e82 0x185c1e880688143) (w 0x180428a8163197a 0x124c11381991aa6 0x17142bc85af05fa 0x9643b985c11516)) (q (w 0x16e448587410ca2 0x1cdc5d380a11236 0x319a034c27b0b3a 0x1dcc15d8a731696) (w 0x2fd208fc28504b2 0xebc02784710926 0x2ee40cc8c6713de 0x20c5d38069023e))) (q (q (w 0x1d0432882590ee6 0x242c39f896f12c6 0x167439b891b0b72 0xfe13d80a1007e) (w 0xbac35183d10c31 0x242c65e83530612 0x167439b891b0b72 0x6646a98163009f)) (q (w 0x22bc2e2839703ba 0x246c3a086511516 0x9ec050859d0e6e 0x32f45f4804e80d3) (w 0x167439b891b12c6 0x354c616879302c6 0x1a40ed81df0332 0x1cdc48d87410ca2)))) (q (q (q (w 0x13e13d80a10b3a 0x13c098850d10ed 0x9ec2ce8737007e 0x28c2aa85c90816) (w 0x61c02981bd012a 0x80a01fc0a30aaa 0x22fc254404f81ba 0x101c2bb857b14ca)) (q (w 0x67c63182450802 0x1dbc4488a330332 0x194413e8e97039e 0x1cdc48d89630e82) (w 0x1e8c2cc873513ae 0x25413e86bd006a 0x28c1de80010786 0xd92029c04f000e))) (q (q (w 0x114c04a806984fa 0x1792029c053000e 0x28615080838a4e 0x2e6c0508bad0bc5) (w 0x114c38080948143 0x15542e48bc30142 0x166404a827b0146 0x1dbc74b8a0a8143)) (q (w 0x9643b9827b0ffe 0x246c2dc890b12c6 0x1abc06ec5990e6e 0x14c050811f800e) (w 0x1e5a029c03f012a 0xb5c166813185a2 0x2f0c04a858b182a 0x80c05185550b92)))))) (q (q (q (q (q (w 0x61e16888648283 0x80c13e850f0281 0xfc0a0c187012a 0x1af4098419980a6) (w 0x664003809504fa 0x367c44c413180a6 0x237c2c582d702e6 0x2546a78737121e)) (q (w 0x1d0433f8195017a 0x17245e18c150b32 0x5ce00380a30aaa 0x94c27e851f1b89) (w 0x166439f896f001a 0x28c2aa85c91786 0x11d423985db001e 0x47c0b9c17308a6))) (q (q (w 0x4c404a8053007e 0x405185550122 0x47e0a0804e80a7 0x4bc08f829d0771) (w 0x25413e85a10e6e 0x47e029803f000e 0x155404881730141 0x376a050c0010146)) (q (w 0x3429f4131845e 0x284098800682e7 0x25413d8053007e 0x47c2cc87410c22) (w 0x14e14b8b82807f 0x1e8c448805d0339 0x70c05582450346 0x180410f8713038a)))) (q (q (q (w 0xb8405185550cae 0x3a5c01a87410ca2 0x14c01f8ba512c6 0x9f42d087371236) (w 0x36fc3d1405d812a 0x22fc0ce40ab8b82 0x10044d783fd048a 0x129c6df84ab0af6)) (q (w 0x1cd44eb87410ca2 0x168439b89631d2e 0x1dfc0fb81f304fa 0x7cc0fb82130156) (w 0x41e1803f00ba 0x275c39b891b05c2 0x25413e85a10e6a 0x13c159814080bb))) (q (q (w 0x121c09486b8809f 0x295c2dd823d0f46 0x4d439b88770772 0x9f4170805d0b42) (w 0x1760278007012a 0x13d446588cd11ad 0x23a402040ab89e6 0x16743a08611007e)) (q (w 0x18b4020c09504f6 0x177c29384a70afa 0x122c2c588df06ea 0x9ec2ce873513ae) (w 0x15542e48bc3012a 0x17405082b30146 0x1f1c0eb82ae823f 0x1040f68151059a))))) (q (q (q (q (w 0x1d04308803f045e 0x25402e827b0b3a 0x28408f80ab0406 0x275c39b890f007e) (w 0x17413d859d0e6a 0x3a40164041812a 0x37450581f509c2 0x1dcc357876f1d2e)) (q (w 0x258c3a0867f04b2 0x246c5d285b91216 0x1c13d859d0e6e 0x25401f85c90157) (w 0x3572020c05d0082 0x17245e180a10566 0x13c05180410aaa 0x10472c8796809f))) (q (q (w 0x1c02782e10146 0xfc04a85c90156 0x49c59b403f809e 0x1cd448987371236) (w 0x8fc2d0873f12de 0x28c08088b5012a 0x944081803f001a 0x229c45580a30bde)) (q (w 0x1f02020c03f100a 0x1d04456800701c6 0x172438181d30816 0x28c2aa803f012a) (w 0x13e04a823f0b42 0x8fc0038a611101 0x2543a0867f007e 0x10442a804f114e)))) (q (q (q (w 0x25411f88ab0b42 0x17bc60a4041807e 0x31dc3bc404f8146 0x3c262889300bb) (w 0x1c2c006845308ea 0x25bc02785ef0a82 0x10442a8cf10e7e 0x201401f80070146)) (q (w 0x177c1598e30809f 0x1c67887410cfe 0x150404a823f0bde 0x13c45380a30082) (w 0x396401f8855007e 0x13201fc0a30082 0x10621582fb1a22 0x268a026c0fd0bc1))) (q (q (w 0x1dc3958425034e 0xd1a027c42901b2 0xfc21582fb04e2 0xbec1e28550812b) (w 0x2d6a04ac03f012a 0x286106820f04a6 0x5dc3d6812d14bd 0x184433f803f00ee)) (q (w 0x5ac0fc877311d6 0x2f433f819509c2 0x34442c688df10ca 0x2e5435f80a10852) (w 0x16643a0803f012a 0x28fc26387968147 0x1d92055c03f0b22 0x4b40dc8aa3053e)))))))) (q (q (q (q (w 0xd2c01c807702ee 0x1d0433f80ab007e 0x1cfc4b787371236 0x1afc05080a30b32) (w 0x25401f84291a22 0xfc247803f1bc6 0x25460183ca812b 0x10ac0264095807e)) (q (w 0x9e42cd87410cfe 0x2542f7803f00b6 0x16e14f8afe809b 0xa1c04980d31345) (w 0x1342148b95083e 0xfc04a853f037e 0x36dc270404d801a 0xfc2158423017a))) (q (q (w 0x254072804c8127 0xfc6f1803f091e 0x214c6c08770809b 0x104159819510c2) (w 0x19fc21180bd0642 0x166c39f8a490e82 0xbec026827d0856 0xfac1b84041807e)) (q (w 0x36141898073045a 0x6c02086bf0b22 0x10ac2118d1101a6 0x106026803f0b2e) (w 0x9f4430826f10b1 0x357c0c88a6e812b 0x31a050c27f112e 0x28444f87cd056a)))) (q (q (q (w 0x4c40db815d0a4e 0x1c9c0ca84e10126 0x19fc3088a4912de 0x166c3a0873f0e7a) (w 0x1dcc13e82d9012a 0x2f417d83210b1a 0x10ac2c881af0846 0x104601804d0b2e)) (q (w 0x5c43014041807e 0x2e1473e809f0cb6 0x246c14f8237098e 0xfc6f180408127) (w 0xd1c68181fe8083 0x17bc29f8229182a 0x10ac17d8d110b22 0x104026803f0b2e))) (q (q (w 0x24fc42c4095801a 0x149c159819510b6 0x275c2f785dd0bc2 0x166c3a087350cfe) (w 0x2e5420f80bd0642 0x2542148c030b22 0xfc020804d04fa 0x106003803f1bc6)) (q (w 0x102026c0b70035 0x8746434041888a 0x26c455987e2812b 0x342f980e08143) (w 0x1043d782e111fa 0xa38aaa 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,8120885333),(1,3457015723696180486357195690514553264350076932),(2,51509734987502575441508606129801043986),(3,52),(5,117659959222405),(6,163),(7,14631420108),(8,249),(9,767599600444676240517840150569),(10,3166854198917179175554197633490801260889276432),(11,93091900179181632183771165),(12,9799016488),(13,9798992004),(15,812181757523940799511748059141),(16,1148544363044741160),(18,1067480666646577192),(19,1711437685778194462),(21,11363739322896838205445),(22,38085074311363110877102110),(23,7969961830869527199798),(25,990910679572619397),(26,67),(28,16107044936),(29,127008022913064),(31,17114497145),(32,17114521721),(33,93696215411453565665189895),(36,130868802688602808906743815),(37,572025880273674302),(38,117107988775046),(39,7933059328928937951272),(40,972895731307700359),(41,208915598368821),(42,9445877019145078702253),(43,70126183936238790938525736),(44,1040457422434017320),(45,4612235524106139115549),(46,1585383623375880265),(50,1393961290351249271869179787538116998861234204),(52,66526762147881),(53,9195020328),(54,9408812373322373718164),(55,1085478023396909096),(56,9195003944),(58,110510113595432),(59,13490004008),(60,65289373781059563917705257),(64,1207024624592855044),(65,140202632265839),(68,4686035988659669557277),(69,1044926384022028328),(71,487304788603386400825465023816337721753641),(72,140202094755926),(73,312066407754212780309746636071009801616859302895788036),(74,77380144817418472820965416),(75,77077876473541812339269672),(76,193520355319836),(77,1085478022256066600),(80,2515318404380988484423327835979796),(81,72845713299253182090092584),(83,5192893617572819401712708512751764),(86,8523364136588206456872),(87,571997214337979086298971283496),(88,20771641885507840988989749375613083679),(90,631419545666086864528021405736),(92,15975425333627510358036),(93,77077913362518663549435944),(96,8523364146483743998084),(102,9408920468510463303720),(103,93547158655446499615967799774044585943688127980019740),(106,140200014569512),(107,4605525850580977339074210560637750364376129540),(109,8486470648441458442281),(111,9372085500763611988040),(113,71946919705895034814483257532501794847),(114,1148550411634532392),(115,5172586446448298938557548568428585),(117,8855477605105967636549),(118,1144030862041358423),(119,76774685319492786333327410),(120,14057535946701644169271),(122,6287759928510736232138759754465301),(128,1148557009375174818),(130,8892393596405767504012),(131,299615644797660359449712517149),(132,1878056575655550996),(136,5497701759845652930591),(137,4686036006804967260237),(138,3099219652964123844614),(139,1585329197080109073),(141,13577366650331427348521),(144,139102583701558),(145,224307217989731),(146,2454434025279486026118708108435462),(149,7708187196958392887780760032231453),(152,93091900048576693099929641),(155,132506789158952),(158,272377942209160293485207928854),(159,15790984946377372188742),(161,1878069769794977812),(162,95118829854760),(163,125905692565544),(164,14429905071),(165,193521630437407),(166,125905155432488),(167,8322375767),(168,11363649245956488470569),(169,9408879927867479810249),(170,774709854475821097),(171,1148556459619246133),(172,1026915284114505781),(176,13208377720165357707305),(179,4464503913093844607007),(182,10846928735012546469894),(183,17614340000011127101951973209923690502),(185,140203907596460),(186,127005338427432),(188,127005875298344),(189,127004801294376),(190,31133566480215799031472148),(191,68726725238871),(192,1085495064686297128),(193,1393961289187789402338502962178493801658728452),(194,1035923583015108649),(195,1148556456263385142),(196,1035927981531652230),(197,8560257634635324358696),(198,8855477605105967636676),(199,74957828417530803249389599),(201,7464206541842064321420503518871568),(202,11437526295343385714710),(203,14020088508101865938973),(205,3925104039155427377820361546472635788356411436),(208,10920724719606218006533),(210,628950009164188293806575394845),(212,972894627567804456),(213,792724804889280552),(214,1044931881714614312),(216,277332120254960645426268094510),(217,1044931881714384936),(218,1044931881580167208),(219,202326247276651),(220,544968543952085028),(221,4783854246401291726140254154555571254218645557),(224,314470925933343350887830331423),(227,1878069771674361916),(228,178279385437004310549113151494),(229,113945944395045975534002214),(230,20106033908402108520542733054332944388),(232,102266259734690),(234,886458763679823073326479589383),(236,1135039061855010937),(240,93693817303195486557298695),(241,188022595969046),(242,4237604392843860907103435168702244465666261012),(243,963886880704634934),(244,462804790654344480642624150871615071109124),(245,1657386790648520749),(247,6653432572926306143529196893814833),(253,38388006711013623231447069),(258,70126183859667699789512744),(259,70126184003809830262341765),(263,11879702568),(267,16174686248),(268,9150584978438899138680),(270,132506789388328),(271,33853833920188962826453008),(272,128108474212392),(273,30528513220555479965835284),(274,132506789404712),(275,130868286256345334082248740),(277,128108608430120),(280,11363757331797856657428),(281,69288058011655607540941719208565481478),(283,15385147538217069944852),(289,76775645023141755679858889),(298,140203236188200),(299,69822218163099491973652520),(301,1603336997245001773),(304,1117010915222388856),(310,35893516918730857831501933853503037471),(312,972895731307307048),(319,4612231016111485132841),(320,37783396483985286678110261),(323,8486475169635620995239),(324,8486475169636828758150),(325,66498890031623331374071940),(326,140200551743650),(327,1032478867289171909012273487901),(328,1022603762376907489940922572903),(332,8892362086603686486152),(338,37480611392548597035008028),(339,170161290184056315065168550072900196139026),(340,139100905914530),(341,1540278906820091926),(342,13134644785966536368173),(344,589389166352394014996270245972915622584349),(348,1080963974247817270),(350,8620969961438410917737639629439023),(358,4464566976132877197341),(362,792724803009445925),(368,563016479579480093),(370,70622985471013176545673078568294580255),(372,1712249),(376,127008023060627),(384,255046176163273525740431646761),(390,631424382328659081766752018552),(396,17047478477),(409,63477857651019558785384092990754291743),(410,140204712779959),(416,8782545832198088725157469804109853),(420,1035945575865442438),(433,8855400992227604480073),(434,8120942648),(435,8322211925),(436,69827108995103),(441,1860048775423909967),(443,4612109404625143324694),(444,15053020595190753755202),(447,193519885606985),(450,14832795855),(465,1153060606586691772),(466,8744729581171271843976),(470,37783396366866407129153565),(472,139103523487844),(481,7181353014),(485,16107765881),(490,1040449725718405255),(499,139103657705574),(501,131956228104398),(504,139651399491656),(507,421971238626495623837783361260723659489286),(513,193522569961545),(520,210015244214303),(524,14899929286),(525,2150183033198864486649485104529412),(538,77380661330763833635692744),(541,9408956492909435781240),(542,7379269655360805707807),(545,572025880273846328),(547,9335169515514951745656),(548,262463237855265752723526688774),(551,16913244367),(557,262464748901864310168371920935),(563,3800484189480675475476),(567,115465624213973144219402310),(572,1697926886896574565),(580,14021128846212858257453),(582,1010191111469124477347149619227),(588,32704555895081564170815726277061713687105902002180),(589,193519348686879),(598,69293656063183869634651915866836844597),(599,1477227412189683782),(605,519972560624336073418192845337930704044076),(606,9445818460806594502829),(611,1711436585125715997),(614,6653432572926306143529197363601478),(621,572004985190408223),(623,70126220901794977823129734),(624,11437526291494960676886),(630,139102583947294),(632,963840147634962485),(636,77078171648469690242531448),(637,9335016338143515680809),(642,111234309995293603084910637),(644,562996688034635805),(648,13429734148748914294828),(649,118209782268051),(651,118761685827719),(656,1153060607593390253),(658,140754602672249),(666,11437841579752894668822),(673,4686035996358063071261),(680,17114710238),(681,193521630502991),(685,138552828133500),(688,4706083593995028985776417889378436),(692,1603336999258267693),(693,32704555895081564414204641521324570704784988192772),(697,139104395952301),(723,55313042283380487756636233),(730,93091014604860055328464916),(731,1148550411634221218),(747,116558232870965),(748,74960817064825511073480744),(760,1603406825092112469),(764,3481897),(766,1787965337157812228),(767,886396201694690895436865437737),(769,1823994134176776196),(770,1842008532686258180),(773,1148538315999994006),(776,3547445),(782,3350797),(783,911160443089407703726965514281),(785,3252501),(787,631425591254555267487008948396),(789,28318010464900365234408815439863890167744854065182),(791,3350811),(793,3514653),(794,3547421),(795,3383583),(796,3547423),(802,3252519),(804,3350823),(808,3547433),(811,1783483730447679532),(813,1819512527466643500),(814,1842030525603495980),(816,14942340130748496445506),(818,4686036011199859433501),(829,93997782959210404992327709),(831,3547447),(832,93090424327065744735379485),(833,572023680713433119),(834,309517654618958853192838250516),(838,27039163081117694591207198538888223282490434011142),(839,3300680450672716276312102509937526784917798920),(842,210023767433310),(844,1720444885033148487),(845,3252549),(848,1035932929870848134),(855,4464494902046164852741),(856,3481929),(857,17114259479),(861,14610298737421724516418),(862,562996686424023069),(865,2271892346101135253292025345753104),(873,4612230986971407097876),(876,1585384722887524425),(887,1157561459850313848),(891,963850593599782998),(894,11363757331797856657444),(901,1153061708313092311),(906,1585329197349003337),(908,15384967396431199903764),(914,76170148955968402507604018),(915,3481969),(916,21104030033899525450825997396321165365),(917,117111478468741),(919,100615448461398),(924,93694961019345754533568543),(929,1117012568181407864),(930,574469467639091002962252726404),(933,37783101282014371540017193),(934,9150584977883774517320),(939,8620910540316525219484444471476271),(940,1720444884832018511),(943,1000370404307623117354906796076),(949,1144053407936053374),(951,563016477834674229),(961,7969898772232433369169),(972,93696437038111870624899103),(979,139102583947280),(1008,3984960646211910934569),(1009,544968543952085012),(1010,126035128835740070322806825),(1012,11437553313092724973609),(1016,139651399532665),(1019,139649050722388),(1023,4464391319804625461286),(1026,17114521783),(1030,77380624486820780614983845),(1031,117111411146824),(1064,389300641935232441916208542080267184160785),(1077,51510140682737276699028744038772883478),(1079,118761685827607),(1085,32039670540121858879045636),(1088,93695551301644764466978838),(1092,1116972980930379896),(1111,208915598630972),(1132,819701865049923605),(1157,25503432811),(1159,3416421),(1161,3383639),(1163,3383607),(1164,1720444885032951839),(1165,3416445),(1167,210015244476478),(1170,231981141728482844655400983932343267865469223761395716),(1171,945879886450947027661186392086),(1173,122060220833942),(1174,20737409104),(1175,93694961032856553415680031),(1177,3383679),(1179,4686035996356855111709),(1186,309519165776233357734404456468),(1188,136347495833681),(1189,18135842874291025357209612),(1197,141295700902008),(1200,12282331286),(1201,3416405),(1204,11363739315200122454036),(1207,3514721),(1208,117655865049161),(1211,3449173),(1214,423385099586273300),(1220,140750106255527),(1223,314467903544854216182614892585),(1226,16979525716),(1228,262470492037476332793191841836),(1230,14429905062),(1234,12282150975),(1236,945888953394594153323787960340),(1238,11437373169657520111635),(1241,15053052129185043718210),(1242,8560262140434176327816),(1251,10920724715757725982725),(1254,3514709),(1259,3383655),(1261,127008023060663),(1262,16979525732),(1265,1711436585461194781),(1267,17047404639),(1271,8120827960),(1283,544979540276445192),(1285,2150098843603716459575852614696964),(1295,11363464596172743024676),(1296,11990861078954968186946),(1299,17047404665),(1301,11437260579666835972134),(1304,17114259603),(1307,1531270608053510173),(1308,11363937474133482684436),(1311,8855464076159572877366),(1316,3514697),(1317,193521630560273),(1325,1085493418036633764),(1327,51177732271744540592822693277680771078),(1338,1477242805084012612),(1342,69827377684540),(1343,9408924972660920287408),(1344,15237506057473788264470),(1346,14093884496544566927454),(1348,2150128559605231334346751075393563),(1356,1720444882952634419),(1361,23623245841),(1364,89464237146016167200342024),(1366,15385147554160190070813),(1378,15237834833441799725129),(1408,68727597588540),(1409,69827377963068),(1410,127008023060630),(1411,36573474423080044110192671),(1412,4464575988282216226838),(1414,544987237797478422),(1415,102762605759835960454053894),(1418,8120885279),(1426,3121273),(1427,1148557008704086178),(1429,1612349146651205670),(1432,13208377720165357772847),(1435,17114259606),(1438,1116992766971650089),(1440,1135007169977704471),(1448,4464364293807875080200),(1449,23623360603),(1455,1720444884026318879),(1456,1148536666665377993),(1459,93694961005834405560000519),(1467,23623032863),(1468,208924121587772),(1475,14021110831815758430285),(1476,1720444884831576111),(1479,1040453574210543817),(1493,1612345298225864751),(1505,141295700902000),(1507,1071984270166909129),(1514,1657386790648406055),(1517,14093884498193834369118),(1531,139104864895076),(1537,1040453574143418569),(1540,23624032350),(1541,72846304000439192561197192),(1542,139652204585044),(1549,14942434715137905098818),(1552,13577366650332836921392),(1553,23622950929),(1559,574473094970082794893887996036),(1562,574473094970082798742581878982),(1565,9445881515601102094542),(1568,8191327264457543311495),(1571,1144046262788169902),(1583,1148538315999994054),(1584,1148550411634417862),(1595,193520355319825),(1605,15975623494759893843988),(1607,572025878461456413),(1613,8486470664937690030214),(1615,572025875709812765),(1619,140204713033918),(1630,991312),(1631,12618716929997757128759),(1632,8120770577),(1633,8523816991),(1639,1720444882952609847),(1641,1531279404348022804),(1646,15089819494550180372486),(1647,544994385696587814),(1652,314467903544966805623409025044),(1654,119311306784854),(1656,206716306645045),(1667,118761685901462),(1668,1148544913069760719),(1678,9445881516150320914622),(1680,15385134050509878386741),(1682,93091900341310668878880788),(1687,1711437685778194461),(1692,139652943814862),(1695,14647106643980540108804),(1696,23623360543),(1703,11437445230550093045801),(1707,56826647007791321735487001621160362056),(1710,1153061708514517182),(1713,8377269068684285226894576910385174),(1714,55313042265361691200700503),(1719,1720444885033402455),(1724,846844682090599971607034609671),(1730,120960574890117),(1742,8121098257),(1746,89462761406485872389701668),(1749,17614339905927684190041041413173665798),(1751,1540282755446136851),(1757,15237582624166085640230),(1758,24092852304),(1761,47189743978921096183509524786616369169),(1763,3514462),(1769,1711436583045472316),(1770,193520355368977),(1777,122060220833975),(1783,93089354384378223936118804),(1799,107602810147447198309589033),(1803,93091014604860055328366597),(1817,8783169831047500055721520677691433),(1818,23622950985),(1819,6936816843473492813817582807203844),(1825,14093884489946221633567),(1836,140203907670199),(1852,37783101282012172315336733),(1864,108210962383546307593183300),(1867,186922681409555)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2570404 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1d9a013c0270fa1 0x28c65e83dd08ca 0x1cfc4b7847f0796 0x10460640a38b32) (w 0x166439f896f00ba 0x28e02083f10146 0x1e32055c2f90c55 0x37669780c79232)) (q (w 0x23f2070cb89033d 0x3a63d782e1034a 0x1844cc815f01c1 0x2c3c2bb82f9052a) (w 0x37bc51b84070e32 0x115c232878d0152 0x1944201847f12c6 0x1cd449987410c22))) (q (q (w 0x102c1e1873f12de 0xd413e85a10e6e 0x18602080a301d2 0xb8444b858b1145) (w 0x28c030879b059a 0x28dc055840680c3 0x19fc13e80a91bde 0x1cdc4b187410c22)) (q (w 0x1e3439f896f0806 0x168439f896f1a82 0x162c48540ab84fa 0x102c07480ab0be2) (w 0x246c48780350082 0x18413e85a10e6e 0x162c44b40ab8146 0x2ac3cd8725059a)))) (q (q (q (w 0x28c13e8061045e 0x14145ea845a80c3 0x121c6dd813f0822 0x2ae49984650a52) (w 0x2bc28980750bb1 0x234203ac00d02f2 0x11940e040e18e96 0xe546e186c281d3)) (q (w 0x42c087875901f6 0x24dc31a89330582 0x11943aa87490a86 0x3f614f8d2f0b56) (w 0x40e14b829d0cad 0xa3208fc4751a39 0x340e84127801a 0x4fe00682a88253))) (q (q (w 0x16da0a0c00d0e89 0x34593415f801a 0x2d600680b482e3 0x2ba05dc00d0175) (w 0x3408040af801a 0x36006804e8203 0x1e1a027c18f0f9d 0x334c4b186e91546)) (q (w 0x228447988d10152 0x5de3d589950b16 0x2fda074c0e90f9d 0x114c2a8418f8446) (w 0x6462ae84810a4e 0x1d443a9872712de 0x16444688501098e 0x1eac3e7808911f6))))) (q (q (q (q (w 0x23cc47c88a107b6 0x66428488b28333 0x23e43d588a107b6 0x1f3a0bbc8f302ee) (w 0x2d7c05541998112 0x26a20cec9330a52 0x62c43182f7057e 0x237419d822b00ea)) (q (w 0x1c9c2c588d1033a 0x25bc4b1890f1266 0x120437486e70dda 0x1f3c232899511ce) (w 0x6765b08c3a80eb 0x21440d5825f1471 0x370c15982dd0536 0x149c295815b194e))) (q (q (w 0x1e1c19084a50952 0x1f3c44388e7084a 0x2654054842f00ee 0x1bcc31a86110c72) (w 0x1b9c4eb8b31045e 0x83c10582d4833f 0xa4c09f85df049a 0xe7c29085c7024e)) (q (w 0x107418883a506d6 0x10ec03b842f04c2 0x2654054822f033e 0x162c468848711e6) (w 0xe3c22980cd11ba 0x120437986110876 0x674229880510c6 0x1d447d895b019a)))) (q (q (q (w 0x1eac4ca80a91292 0x16e40bb842f11e6 0x3a6074886280eb 0x86c2b187210522) (w 0x4fe294842f0f0e 0x252409f80d901d1 0x218c0be8bf681d3 0x237407488fb100a)) (q (w 0x1d44ca80a911e6 0x1f3a074c7ab02ee 0x9dc2da413f88ca 0x24cc172419d845e) (w 0xafc0ce86690cde 0x4fc3e789db10c6 0x172412188d1026a 0x2a421788f3110e))) (q (q (w 0x3a43d58075132a 0xe7c27c407582ee 0x1d0c1d1818d0742 0x256c0a9817118be) (w 0x3a419d807511f6 0x1d60bb842f0b72 0x71c37487230321 0x25242c888d10a02)) (q (w 0x8140a6821881d3 0x1dc217834b0e9a 0x322c02b414d8442 0x10ec24089b50de6) (w 0x218c117814d08a6 0x1dc21780970442 0x2a2202bc8f31292 0x30842ae814b03ee)))))) (q (q (q (q (q (w 0x18d4393896f0216 0x1d543a887530606 0x251426386850272 0x2a402b88d10a02) (w 0x22447d80e91166 0x221c47389490f9e 0x15e46e88f3053e 0x1d24499813f17b5)) (q (w 0x27403640899a5e 0x4d473c8945167a 0x23a036c29f085e 0x17042e288af0a0e) (w 0x1c243aa89e300a6 0x2cf43408aad0c22 0x201414f888710c6 0x1b446885911166))) (q (q (w 0x237402b808911f6 0x23ea02bc8f30f56 0x23cc06689490332 0x39e44ed8b3c80db) (w 0x23cc217824311a2 0x2cf407380e08113 0x54c62f874313b6 0x15c19d806d0112)) (q (w 0x10bc03a88f9053e 0x15e47987ab02ee 0x34ba036c3c901d5 0x265403ac8f901e2) (w 0x12ea044c8630f56 0x3e41cc807d0aee 0x43c2038a3701f6 0x18d44b189330216)))) (q (q (q (w 0x11f437986e90dce 0x23e23280a907ba 0x2a4120846713b9 0xbfc49240978f56) (w 0x101c669816b017e 0x258c13282670496 0x1bcc374867f0c22 0x11f414d8295012e)) (q (w 0xafc3c383dd011e 0x221c47387cf08ca 0x23e3d580a9045e 0x15ec0b5832d0951) (w 0x25dc2018a37161e 0x50c3a786e90e12 0x23c47c829f1a5e 0x23e3d580a911ce))) (q (q (w 0x754254832510f5 0x28dc17f82f90af6 0x1c2433889cd080e 0x8bc38c86810cee) (w 0xa7c47c40978152 0x25e0b2809713ba 0x218c450808f0111 0x21c246408991ba)) (q (w 0x1c1431c811d0232 0x180c302865b055a 0x8bc09e816b02d2 0x36f45954087890e) (w 0x287c04f808704ba 0xa0c293892d049a 0xe7c1d381290ade 0x1024096814507ba))))) (q (q (q (q (w 0xe3c18b81ab0f0e 0x10ec00c801d016e 0x2f4069826108a6 0xa244688189086a) (w 0x85c138859102ae 0x8bc450888711ce 0x33b42f7886311ba 0x163447c829f0816)) (q (w 0x22447d87cf00ae 0x21bc440401d8f56 0x2344180867b0642 0xa7c00e8b3d0b22) (w 0x102c676858d11f2 0x218c46e88a10f56 0x10ec1908418803b 0x41435883a906aa))) (q (q (w 0x15cc28e812d0d9a 0xf742338cd305fa 0xb9c3c388d1024e 0x85c2f781010b16) (w 0x6d40358188810f 0x302404a406b835a 0x19c4229843b12de 0x4b40a3824d02e6)) (q (w 0x218c117821d00d6 0x122035c2170bde 0x5a4062832d00be 0x2a2400a8605010a) (w 0x3a4407d80f706f2 0x275c358850b0216 0x1b1c36686850c6a 0xbf409d81390da2)))) (q (q (q (w 0x2344233848719a6 0x23e40ab829f00d6 0x221c47387cf010e 0x2a402b886311ba) (w 0x5f404b40158f56 0x22cc0548015167a 0x237404488fb003a 0x218c45087ab11ce)) (q (w 0x234408486e8802b 0x2654054858b08fa 0x1f3c3c3846507ba 0x15c07288fb0f56) (w 0x1eac07288fb00ea 0x2a40c7401d80ae 0x12645087ab132a 0x2aa403e807b1415))) (q (q (w 0x3dc07c878700ce 0x221c473810f0216 0x19c4319866f0bf2 0x49a02fc29f02a2) (w 0x17c04e8d5d014e 0x342438587cf001e 0x23ec2f7854102be 0x1644468813503f6)) (q (w 0x15c3d5840b19da 0x22ca007c8f9045e 0x12447c800f0d7a 0x218c00a801d167a) (w 0x326a007c8a10f56 0x562058ced00a2 0x5400ec04f1165 0x15ca00ac2591142))))))) (q (q (q (q (q (q (w 0x269454c4049888e 0x3cc69c8032809f 0x13c126809d00f2 0x1d543a486111266) (w 0x341c02888fb1a5e 0x114c06c840b19da 0x23e4402829f1bc6 0x341c46881350092)) (q (w 0x1eac2058ced0b22 0x544b080570076 0x3c12c801d01b2 0x7c40c4400f9142) (w 0x3cc30185d70cb6 0x2f406280bf01f2 0x18dc31988510216 0x19c403e807f00f6))) (q (q (w 0x8bc126894b0cd2 0x56400486a0802b 0x54149858b05ce 0x1541fc80a90f0e) (w 0x24dc47c85f3132a 0x239c4438863057e 0x85c0da812d0366 0x11943d58057026e)) (q (w 0x10bc03b87cf11f6 0x1bbc4064015801e 0x3cc45989610222 0x23ec00a80d9001a) (w 0x15c09b8217036a 0x3c21780770f9e 0x4044c48286801b 0xc342b040158bde)))) (q (q (q (w 0x540ab81890012 0x6cc00680bb016a 0x15c09b821700ee 0x1f3a004c00f085e) (w 0x234433d8d4f057e 0x3643187ab0b22 0x22cc0548ce917ed 0x237447d87ab001a)) (q (w 0x22ca006c00910c6 0x234430885910d02 0xa7c697898f0eaa 0x218c59e800d11f2) (w 0x23ec00488dd0f56 0x1cac06d8888801b 0x5606c842f00a2 0x15cc62083851a71))) (q (q (w 0x10bc0a48961030a 0x5402b899d01b2 0x760078009001a 0x7447c80fd0f9d) (w 0x3400a88b30152 0x1eac473888711f6 0x3c1a580570aaa 0x17fa006c00911ba)) (q (w 0x78411982b50e12 0xa7c285850d1a9e 0x1f3c47c87e10cf6 0xfe42c8858d11a2) (w 0x8bc007834b0f56 0xa640188154802b 0x182c3a184bd14b6 0x220415980bd023e))))) (q (q (q (q (w 0x5c33489171a9e 0x234426a858b11f2 0x5445980a902fa 0x20142f78863167a) (w 0x15c3d58009001a 0x2646e800f085e 0x6d40d9817b09bd 0x36264821700ee)) (q (w 0x19a448b886f04cd 0x162c05488d1033a 0x24dc47c858d1166 0x218c59e822f057e) (w 0x4fc3e7842f0f56 0x24006833b11f6 0x244ed8057001e 0x2419d8c61001e))) (q (q (w 0x17f2004c00f00ae 0x22006c0c5017e 0x26cc08940098022 0x6a2007c4571836) (w 0x2e02a81590016 0x5647c83671329 0x288200bc0091186 0x15942b184cd0a56)) (q (w 0x189c012856c803b 0x962f782170a82 0x230c3e7845f06ed 0x9d2018c0170012) (w 0x29f447d404982f2 0x5e00b80091186 0x1f3c0648b3710c5 0x230c01880bd002e)))) (q (q (q (w 0x7ac15240178012 0x5414f87aa8063 0x2600488c3002e 0x92a00ac0b30099) (w 0x2200bc2470892 0x164446a40098022 0x1f4426d88648023 0x3e0078bda809b)) (q (w 0x13e0048061116d 0x2c2202ac3e711bd 0x15e19480091ac6 0x105443580cf143d) (w 0x60c03280c30556 0x2c400f861f0126 0x19fc39b8035045e 0x1cd448987410c22))) (q (q (w 0x46c13e873f1492 0x166439e872707b6 0x12243af405f8012 0x106c34d8bab03de) (w 0x8c35d8661003a 0x244463401d86b6 0x215c02088668047 0x23f402088c480cb)) (q (w 0x13cc27b8e0e80cf 0x1d6030885480d7 0x1f4a03cc4f51add 0x231a03dc7c30082) (w 0x484432403b8076 0x1d040ed80b880fb 0x1fe004859b0fc6 0x1bf413380430229)))))) (q (q (q (q (q (w 0x2413c822f056e 0xf4c6e98354810b 0x2262328e42810f 0x23e46a80411171) (w 0x23da048c0df10ad 0x224a049c8c10082 0x22f204ac00900c2 0x1044524097829e)) (q (w 0x1043cf409d912a 0x12b439b40a78f5e 0x16743f287368167 0x306c23f40b58012) (w 0x195a05bc65b006a 0x64045400d801a 0x396402487f701a2 0x30205cc22502f2))) (q (q (w 0xcec1ea818b0626 0x3ca05dc22b00ee 0x922056c0d9015a 0x1fc2060c247022a) (w 0x140401180c58082 0x246c2638591011e 0x16340338cf10e6e 0xa7c14040cd8012)) (q (w 0x23c011858d00ce 0x29c06685910176 0x35c3e840cd8012 0x91c1248029019f) (w 0x1cd41178279006a 0x33c43a086110cfe 0x3464518009093e 0x9e401a801f019d)))) (q (q (q (w 0x1d04308867f0e6a 0x24678873f1492 0xb9c5a08534803f 0x7c47a8bc302be) (w 0x19fc12c80d10526 0x2424f8cf10e82 0x3342c688a311fa 0x188c3228002803f)) (q (w 0x9e406580c08007 0x38da065c22f0012 0x1cd4489867f1af2 0x8bc12482470052) (w 0x33c43a0861104f2 0x14c16340cf8012 0x13840fc80cf08be 0xc34980cb032a))) (q (q (w 0x9e412382490052 0x1d04308867f045e 0xeb467887371236 0x18c50340038012) (w 0x1382014c00907ba 0x9e4064892f1b56 0x2467887410cfe 0x1e3422f809880c7)) (q (w 0x117c6bc80628133 0x1d0433f822f04f2 0x2467887351226 0xa741d680638f1a) (w 0x3340048003052e 0x1e9400f849f07f2 0x24066801f075a 0x943fb81b4803f))))) (q (q (q (q (w 0x1e940314025842e 0xeb4001829d052e 0x762001c00907f2 0x1dc1158003004a) (w 0x102c2c6801f0b22 0xfe424f8009019a 0x219c1748a7e803f 0x2405c8225042e)) (q (w 0x2415c885280c7 0x2e412a8a268173 0x102c00f83f900c6 0x2c9426340638012) (w 0x2bc0128797147e 0x18c2c880770456 0x242c6801f07f2 0x23f412a8864804b))) (q (q (w 0x9600f858d004a 0x9403282550075 0x1e3200fc009003e 0x2413c84db075a) (w 0x96413c804d004b 0xee004858d003e 0x117400482570f2d 0x1174647803b003e)) (q (w 0x95c432404d803e 0x163422e803b009a 0x31a01dc009003e 0x2467887351266) (w 0x2413c805b003e 0x6c2026c01f0b56 0x25bc6a0406383fa 0x24678873f0f86)))) (q (q (q (w 0x2d7c0318a2a8173 0x1f4424d8e35057e 0x25bc5a9858d1146 0x1cd439f867f1266) (w 0x9e401a8cf10e82 0x7c02685550012 0x1a0c3e84063893e 0x203c2c6800911ea)) (q (w 0x18e026801f00c6 0x85c2f9800b0369 0x72c298816e8017 0x2d7c20883330086) (w 0x24cc3e189e7057e 0x1cdc39a867f121e 0x2c01c859b0e82 0x8ac45c88bd118a))) (q (q (w 0x10cc2c880bb00ee 0x9e402680630696 0x172424f803504b2 0x2e01d8009003e) (w 0x13601d84f1003d 0x18e3dc8c9f0f2d 0x10ac1388015015a 0x136005801f009a)) (q (w 0x1240c080710e5d 0xd8c0bc803b044a 0x172442b889513ce 0xec0058009003e) (w 0x2b42c68864803f 0x7c2158271002a 0x215a00fc00b009a 0x164405d8077015e)))))))) (q (q (q (q (q (q (q (w 0x2e01d800b003e 0x9e401f80ef116d 0x7e0058009045e 0x24cc39b891b01b9) (w 0x24678803b8e6a 0x1e6405c4049803e 0x19fc024855b09da 0x240058cf10e82)) (q (w 0x311c5e3401f803e 0x22c0da8175042e 0x30d40c58c2f006e 0x1dc115833b136a) (w 0x7c051842f00b2 0x7e004800b007e 0x24005803f144d 0x119446c897c806f))) (q (q (w 0xdbc17b83c90f72 0xcec42a80650316 0x10bc03b822b13b6 0x7c01b840b0146) (w 0x2c1a005c0090016 0x237a00fc00908be 0xe2c6800b0006 0xab42bb8b871331)) (q (w 0x2c340f182b5065e 0x243c48d891312de 0x3240b3801f0576 0x1cd439f848708be) (w 0x1e843c687a50e6e 0x9e401a83ad0b3a 0x117c6e3401f8012 0x7c67887d10e7e)))) (q (q (q (w 0x1644004858d0006 0x65c2c688c48007 0x1cdc48d80230f3e 0x1644001808f0b36) (w 0x3ca001c00904f2 0x2ddc3dc401f802a 0x29d471a801c806f 0x7638a83db06e6)) (q (w 0x166439f896f006d 0x12600180378012 0x13644c8cc10efd 0x2f402b8b150f7d) (w 0xb442f7804d166e 0x242cc87350016 0x15c3f8800880af 0x2c02640578092))) (q (q (w 0x114c041404d8012 0x1cd41948b091502 0x1dda02cc0090b32 0x1643df889f022e) (w 0x166439f896f017a 0x2cdc02682d10012 0x23dc194801c809b 0x6dc02688e1114a)) (q (w 0x29244b7872700ae 0x1cf4487891b13ae 0x166439b87350e7e 0x1241fc800b006a) (w 0x1acc02c401d8012 0x1f447e88a3030e 0xc005801d00aa 0x2c54004401d8b1a))))) (q (q (q (q (w 0x12141a487828093 0x6c1898d85089e 0x1dc00580d51462 0x1cfc4b78a270866) (w 0x7401b858d0b32 0x27200ec0090006 0xde004801d12e2 0x1361a483eb06d5)) (q (w 0x36140268335089d 0x155401b84330626 0x28c401186f70032 0x74463885701aa) (w 0x18a001c00b0006 0x1f4200cc003004a 0x166c3a0867f0f32 0xc00c807d04f2))) (q (q (w 0x26200cc0090b1a 0x1cfc48d896f1a5e 0x226400485990e6e 0x10f43df401d8016) (w 0x76004801d0b4e 0x1bc1038141003d 0x359401c801f826e 0x10cc03b8c8f0f46)) (q (w 0x2c22e801d0696 0x7600c80030012 0x228c2198077003d 0x359439a88f5158a) (w 0x7402a845d0b32 0x24005858d0032 0x13c400140198006 0x279c36c401d8032)))) (q (q (q (w 0x3200fc73f12de 0x385c20889270272 0x1e7c3e189e714be 0x275c49982bd03aa) (w 0x1cd439e867f0c22 0x22e4243859b0e82 0xd413c822f0b22 0x22f400185c90012)) (q (w 0x3600c800b1176 0x172444a801f0b31 0x7e00480190006 0x25bc48787270155) (w 0x120437486e70dda 0x1f0c4f3877b07c2 0xd2c2c888b90122 0x74462800d003e))) (q (q (w 0x172400c88bd1176 0xe00580090006 0x33c439a8913197d 0xc01088b710ce) (w 0x79a006c0090016 0x340018009004a 0x9e426d84ec8033 0x3400c855b00fa)) (q (w 0x3b2006c0030012 0x2400580030042 0xc647879c8033 0x24000801908ba) (w 0x16645628734803b 0x15422e8d6501be 0x3400c801d0ab6 0x2400580030042)))))) (q (q (q (q (q (w 0x229c170879e801b 0x660048003001a 0x6400ec4ed0ab5 0x11940dd401f8006) (w 0x844638035003e 0x156c00588bd114e 0x34678873f0032 0x1e9a00fc0090006)) (q (w 0x96004809118ee 0x11c0b686491365 0x36ec04481930b62 0x14a45258a8508de) (w 0x1f0c4f38411004a 0x275c499896f0e4e 0x166439a873f0e7a 0x22f401088c7006a))) (q (q (w 0x342ad800b1176 0x2400c801f0006 0xe40ad809a8007 0x19fc15f826d1456) (w 0x2413c859b0e82 0x1dc001842f0696 0x75401585fc801b 0x3a5c2bd84070cae)) (q (w 0x28dc054807f052a 0x1e342c687c10d02 0x1d5c00687d10f92 0x19fc39e822f006a) (w 0x1cdc4b187410c22 0x9e42cd873513ae 0xda43e3400d8012 0x2c13c800d0033)))) (q (q (q (w 0x2f4144400d8012 0x9e400582bf04ce 0x28c2158271045e 0x1f4200fc0090006) (w 0x28c00f80218b1a 0x166c3a0867f001a 0x3600482790006 0x9e4006803b0b39)) (q (w 0xe442b5400d8012 0x118c203857b0056 0xd940548a3713de 0x23bc470822f116e) (w 0x258c3a086110cfe 0x166c39a89d70e6e 0x29c005804104f2 0x7e00480030816))) (q (q (w 0x19c09b81970125 0x16343fb8205011e 0x7c1fc82710b22 0x10bc03b80a700f6) (w 0x1cdc48d800d0816 0xc02082790b36 0x1043f880090016 0x3600680090006)) (q (w 0x1ee200fc58d10a9 0x10400688671986 0x2032006c0090006 0x6d44b0827305be) (w 0x36403b8217026e 0xde6618008804b 0xe401b8d9d0ecd 0x2c020834b004a))))) (q (q (q (q (w 0xee001800d0012 0x11e05182711935 0xc00580090076 0x3674049403b801a) (w 0x3400580250f16 0xc020803b0816 0xc00580470012 0x28a005c00d0012)) (q (w 0x2c004842b085e 0xefc69c40038006 0x300c1898d8506d6 0xa54147400b8676) (w 0x49405f83f70b66 0x8bc15f81e104ce 0x1d0433f8737006a 0x24001827d0b36))) (q (q (w 0x6c17880da801b 0x6a012c00300e6 0x1e8a01dc07305e2 0x37bc24c4047801a) (w 0x1e343578a370152 0x353c66f82bf0f82 0x184433f803502ca 0x275c39b89630e82)) (q (w 0xc13e859b0e6a 0xda43dc404d8012 0x9f42c8804d00ab 0x136004840b0006) (w 0x353c71982bf0f89 0x19fc004800304fa 0x275c39b890f0e82 0x7c00940578e6a)))) (q (q (q (w 0x21643cb8d2f059a 0x1d0433f804d00ae 0x1042cd87371236 0x4e004800304fa) (w 0x5940978da5143d 0x23bc03d806501c6 0x1844328840b0026 0x9f4020859b0e82)) (q (w 0x11a009c0090006 0x1f1c470885b11ae 0x4e00480410026 0x7e19d842f0a2d) (w 0x2f4270815b0971 0x1d0433f84c9084a 0x11e004842f0676 0x119449380bd1609))) (q (q (w 0x136004800304fa 0xa94018806d04b5 0x11e416680f5056e 0x1f143e08151033a) (w 0x24cc308840b009a 0x1fa439e87270e6a 0xd2c01c87410cfe 0x104217824300d6)) (q (w 0x9f42cd8737121e 0x166c02380030012 0x6c005800304fa 0x10bc00f803b05e2) (w 0x9f402a80090082 0xc600480130006 0xf242418453171d 0x41c05340479816))))))) (q (q (q (q (q (q (w 0x1ec03280470072 0x6c0058031116e 0x4c178801f0076 0x25bc217834b0816) (w 0x9f4020859b0e7e 0xba005c0090006 0x10bc028872b004a 0x9a009c0d904b2)) (q (w 0x6e39b891b006e 0x6c06f82910031 0x2c06c842f0696 0x9f4020859b0e6a) (w 0x19a00cc0090006 0x2a411b8aa301be 0x6445b80a70f16 0x166c39b873f12de))) (q (q (w 0x104205800304fa 0x2c009834b0012 0x22005c00b13b6 0x21942c6800b00ea) (w 0x246c69787968027 0x1e3200cc59b0e6e 0x16443e487c50562 0xd405e8195057e)) (q (w 0x9f42cd87410cfe 0x1eb200dc0090006 0x1a542c687d1001a 0x1cd4499892b08a6) (w 0xc13e80410b36 0x4943c6401f8012 0x16440db87c5026a 0x13842aa82bf02c6)))) (q (q (q (w 0x7c05e801b032a 0x1d0433f800b006a 0x9f42cd873d0e4e 0x19a00dc0090006) (w 0x24205801b0b1a 0x2c06280088037 0x24cc39b891b01ba 0x9f42cd801b0e6a)) (q (w 0x30200dc0090006 0x2840ca80bf0d1a 0xafc0f089190822 0x24cc3088651001a) (w 0x19fc3f4822f0e6a 0xc13e859b0e82 0x22b43e0801f8012 0x2c0308041009e))) (q (q (w 0x4c00dc01b0012 0xc13e80188027 0x4c004804110ce 0xcc07940138036) (w 0xc6469c80150516 0x10ac6f180511a0e 0x25bc02e401581b2 0x16843e0873f08ca)) (q (w 0x54027809500c2 0x24020800304fa 0x1a32005c0130016 0x140dc8969002e) (w 0x117c15d80139b5e 0x9f401a892f0e72 0x1844328867f0006 0x25c39a89130e82))))) (q (q (q (q (w 0x5611780090016 0x78400a84fb1189 0x166c3a0867f0016 0xfe4004800304fa) (w 0x333c0094015845e 0x9f401a8b6708ba 0x24cc48986110ca2 0x2400580970e6a)) (q (w 0x19fc00187e9045e 0x5401040138e82 0x22e200ac00b00fa 0x6600580178b22) (w 0x64004827f0005 0x24cc00589190046 0xc13e859b0e6a 0x21411840198012))) (q (q (w 0x6e004800304fa 0x9f40ca80430181 0x184433f80090006 0x643e14025845e) (w 0x1a6439440198016 0x271c13181e3082e 0x36bc32b82a70bfa 0x12c22e80790036)) (q (w 0x194401a87e91a5e 0x24cc48987371236 0x2d9c30881310e6a 0x166c3a0867f045e) (w 0x6e004800304fa 0x2e1c10f8dd51331 0x282c2bb82a70342 0x13840f184131b5e)))) (q (q (q (w 0x1ce422f80b10576 0x19fc01a892f0192 0x244c39b891b0ca2 0x4c439f896f0e6a) (w 0x9f42cd87410c22 0x1e34013c0090006 0x308c0e6402f8032 0x1c5c3ff851103ea)) (q (w 0x14c00286051416 0x131c092809f014a 0xd401783411a4a 0x1cfc4b787371236) (w 0x645b386110262 0x166c3a0867f045e 0x16004800304fa 0xac0d08029043d))) (q (q (w 0x21ac0618d3f054e 0x19fc01a82970206 0x1844098822f0ca2 0xc13e859b0e82) (w 0x14c01640298012 0x1cdc48d8029004a 0x166c3a086110262 0x6c004800304fa)) (q (w 0x5fc1bc4025804e 0x1c5c71a837f0a22 0x89c4d681330c0a 0x25bc01a802502ba) (w 0x2d9c30881310e7e 0x166c3a0867f045e 0x96004800304fa 0x4d40a882270051)))))) (q (q (q (q (q (w 0x9f42cd87410c22 0xa611780090006 0xe4c043840f08f5 0x282c38b84e10a22) (w 0x27c05280530c0a 0x94692829f098e 0x246c01a80050052 0x1cfc4b78a490e6e)) (q (w 0x8bc5b386110262 0x9f42cd87410cfe 0x9c00d80090006 0x722002c3f90032) (w 0x89c5a883e1135a 0x1c9c10a861f02ba 0x19fc1178b670e7a 0xc13e859b0e82))) (q (q (w 0xa7c09540258012 0x25bc39b891b006a 0x9401780278e7e 0x9f42cd800500be) (w 0x6400d80090006 0x1644035400587f2 0x166c39b890f000a 0x54004800304fa)) (q (w 0x140248856800b 0x1600287b90016 0x282c1d885690371 0x2fc2ba858b07ee) (w 0x1abc3ff81950b9e 0x7c15f841108ca 0x1d0433f803503c2 0x1cd44998737121e)))) (q (q (q (w 0x8bc001827d0b36 0x156c3b5809703ce 0x24002803f0016 0x14005801c802b) (w 0x79200ac0150033 0x1a3c05b8245095e 0x7a4270803d008a 0x1fa45818e971416)) (q (w 0x229c463876f0d5e 0x194433f8035117a 0x292439b891b12c6 0x4c401f873f12de) (w 0x79c00a87410c22 0x9f4005859b000a 0x22da00ec0090006 0x5400e80010036))) (q (q (w 0x2c00281e7007e 0x7ac0dc40158012 0x33741fb8a0b1366 0x65448f80a1011a) (w 0xafc00684110ffe 0x1cd4499803503c2 0x54117873d0e4e 0x1fa445386af117a)) (q (w 0x140f3803f118e 0x2c2cd87410cfe 0x64004800304fa 0x141c0cd8d20801b) (w 0x1974221800f0246 0x16ac3b780b30cb6 0x231c3f4800d0262 0x1cdc01a88bd114e))))) (q (q (q (q (w 0x24cc3a086110cfe 0x166c39f896f0e6a 0x79c01f800304fa 0x240058005002a) (w 0x22dc00d8012801b 0x9f42cd800d0002 0x140f3803f0006 0xa002c0090016)) (q (w 0x2c462800909f6 0x3e005879e801b 0xc13e86650045 0x2c007800d0012) (w 0x4c3a580168027 0x2c004800304fa 0x4e006800f053e 0x4c45380a90da5))) (q (q (w 0x9f4006800f053e 0x3600580090006 0x1cfc4b78b770f19 0x34001827d0b36) (w 0x2ddc010400f8012 0x9f42cd873f12de 0x4e004800d0006 0x442f782d10a49)) (q (w 0x4c14f8d2f016a 0x1cdc48d80050072 0x3c001827d0b36 0x16340ec40058012) (w 0x2c00285550012 0x3fc040810c8017 0x355c317861d08be 0x15d42d6816106f2)))) (q (q (w 0x2c04052809f0a0e 0x2de42a980531546 0x8dc263805b004e 0xd4002800b053e) (w 0x1cdc48d87410c6a 0x25bc39a89d71226 0xc13e859b0e7e 0x24006800f0b1a)) (q (w 0x240348002800b 0x33042c8877c8017 0x1cdc14f87e5000a 0xc009827d0b36) (w 0x2a001c009001e 0xc01f88b708ba 0x1c00680090002 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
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
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h46 h48 h52 h58 h59 h64 h76 h80 h92 h96 h122
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u79 := (R u96 (R u80 (R u76 Z809 76) 80) 96)
  have u78 := (R u96 (R u80 (R u76 Z815 76) 80) 96)
  have u72 := (R u96 (R u80 (R u76 Z820 76) 80) 96)
  have u112 := (R u96 (R u80 (R u76 Z822 76) 80) 96)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4007,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1144 21),(R (R (R Z2140 u44 44) u46 46) u58 58),Z3323⟩,⟨⟨(R Z270 u5 5),Z4094,(R Z270 u5 5),(R Z270 u5 5)⟩,(R (R Z1419 u12 12) u32 32),(R (R u48 (R (R Z2459 u16 16) u46 46) 48) u64 64),Z3582⟩,⟨(R (R (R Z665 u69 69) u78 78) u79 79),Z1728,Z2764,Z3780⟩,⟨Z982,(R u101 Z1892 101),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3912 u72 72)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4024,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u96 Z1213 96),(R Z2218 u105 105),Z3412⟩,⟨⟨Z466,Z4111,Z466,Z466⟩,Z1520,Z2607,Z3639⟩,⟨(R u21 (R u1 Z836 1) 21),Z1765,Z2799,Z3826⟩,⟨(R Z1015 u52 52),(R u101 Z1934 101),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),(R Z3953 u78 78)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4043,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1299,(R u101 Z2304 101),Z3496⟩,⟨⟨Z525,Z4129,Z525,Z525⟩,Z1573,Z2675,Z3680⟩,⟨Z908,Z1808,Z2837,Z3864⟩,⟨(R u85 Z1061 85),(R u101 Z1987 101),(R (R (R Z3181 u46 46) u58 58) u64 64),(R Z3970 u79 79)⟩⟩,⟨⟨⟨Z151,Z4061,Z151,Z151⟩,Z1353,(R u48 Z2390 48),Z3540⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4153,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,(R u96 (R u80 Z1646 80) 96),Z2691,Z3739⟩,⟨Z943,Z1848,(R Z2882 u52 52),Z3885⟩,⟨(R u21 Z1086 21),(R u48 Z2031 48),(R (R Z3260 u123 123) u125 125),Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4011,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1166 85),(R Z2165 u105 105),Z3331⟩,⟨⟨(R Z377 u16 16),Z4098,(R Z377 u16 16),(R Z377 u16 16)⟩,(R u21 Z1456 21),Z2511,Z3591⟩,⟨Z688,Z1735,Z2768,Z3786⟩,⟨Z988,(R u101 Z1898 101),(R u122 (R u121 Z2976 121) 122),(R Z3916 u72 72)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4029,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u96 Z1223 96),Z2251,Z3427⟩,⟨⟨Z478,Z4116,Z478,Z478⟩,(R u96 Z1530 96),(R (R Z2618 u52 52) u59 59),Z3651⟩,⟨(R u85 (R u65 Z862 65) 85),Z1773,Z2811,Z3830⟩,⟨Z1028,(R u101 Z1940 101),(R (R Z3103 u92 92) u123 123),(R Z3957 u78 78)⟩⟩,⟨⟨⟨Z113,Z4047,Z113,Z113⟩,(R Z1311 u58 58),Z2372,Z3506⟩,⟨⟨Z531,Z4141,Z531,Z531⟩,(R Z1578 u32 32),Z2679,Z3708⟩,⟨Z923,Z1817,Z2849,Z3873⟩,⟨(R u85 Z1066 85),Z2011,Z3211,(R Z3975 u79 79)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4079,(R Z163 u12 12),(R Z163 u12 12)⟩,(R Z1365 u59 59),Z2395,Z3563⟩,⟨⟨(R u76 Z600 76),Z4157,(R u76 Z600 76),(R u76 Z600 76)⟩,Z1659,Z2695,Z3759⟩,⟨Z954,Z1865,Z2903,(R Z3898 u72 72)⟩,⟨(R u85 Z1107 85),(R (R Z2059 u72 72) u112 112),(R u96 Z3294 96),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4015,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1182,(R (R Z2191 u44 44) u59 59),Z3339⟩,⟨⟨(R u1 Z414 1),Z4102,(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R Z1496 u89 89) u125 125),Z2551,Z3608⟩,⟨Z736,Z1751,Z2776,Z3792⟩,⟨Z995,(R u37 Z1906 37),(R u122 (R u121 Z2980 121) 122),(R Z3942 u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4033,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u57 Z1242 57),(R u76 Z2259 76),Z3454⟩,⟨⟨(R u76 Z488 76),Z4120,(R u76 Z488 76),(R u76 Z488 76)⟩,(R Z1551 u78 78),Z2630,Z3656⟩,⟨Z896,Z1785,Z2815,Z3841⟩,⟨(R Z1039 u92 92),(R u37 Z1961 37),(R u57 Z3117 57),(R Z3961 u79 79)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4052,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u122 Z1332 122),(R (R Z2381 u78 78) u112 112),Z3515⟩,⟨⟨(R u76 Z541 76),Z4145,(R u76 Z541 76),(R u76 Z541 76)⟩,(R u96 Z1586 96),Z2683,Z3715⟩,⟨Z927,Z1825,Z2856,Z3877⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u48 Z2020 48),(R (R Z3236 u59 59) u64 64),(R Z3979 u79 79)⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4083,(R u76 Z181 76),(R u76 Z181 76)⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2408,Z3569⟩,⟨⟨(R u80 (R u76 Z609 76) 80),Z4161,(R u80 (R u76 Z609 76) 80),(R u80 (R u76 Z609 76) 80)⟩,(R u37 (R u1 Z1678 1) 37),Z2700,Z3763⟩,⟨Z962,Z1870,Z2910,(R Z3902 u72 72)⟩,⟨Z1129,(R u57 Z2074 57),(R u96 Z3303 96),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4020,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1195,Z2203,Z3359⟩,⟨⟨(R u65 Z443 65),Z4107,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1510,(R (R Z2565 u52 52) u58 58),Z3613⟩,⟨(R Z747 u16 16),Z1758,Z2792,Z3820⟩,⟨(R Z1011 u52 52),(R u37 Z1912 37),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R Z3948 u78 78)⟩⟩,⟨⟨⟨Z87,Z4038,Z87,Z87⟩,Z1256,(R Z2270 u112 112),Z3467⟩,⟨⟨(R u76 Z501 76),Z4125,(R u76 Z501 76),(R u76 Z501 76)⟩,Z1569,(R (R Z2644 u113 113) u123 123),Z3663⟩,⟨Z901,Z1797,Z2827,Z3860⟩,⟨(R u21 Z1049 21),(R u37 Z1973 37),Z3158,(R Z3965 u79 79)⟩⟩,⟨⟨⟨Z139,Z4057,Z139,Z139⟩,Z1341,(R u48 Z2386 48),Z3522⟩,⟨⟨(R u76 Z548 76),Z4149,(R u76 Z548 76),(R u76 Z548 76)⟩,(R Z1605 u79 79),Z2687,Z3721⟩,⟨Z934,(R (R Z1842 u44 44) u52 52),Z2863,Z3881⟩,⟨(R u21 Z1080 21),(R u48 Z2026 48),Z3247,Z3983⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4089,(R Z190 u72 72),(R Z190 u72 72)⟩,Z1398,(R (R Z2432 u79 79) u112 112),Z3575⟩,⟨⟨Z621,Z4165,Z621,Z621⟩,Z1723,(R u37 (R u21 Z2720 21) 37),Z3774⟩,⟨Z971,(R u37 (R Z1888 u5 5) 37),(R u57 Z2925 57),(R Z3907 u72 72)⟩,⟨(R u21 Z1140 21),Z2117,Z3318,Z4003⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4008,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1154,(R (R Z2141 u44 44) u58 58),Z3325⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u78 78),Z4095,(R (R (R Z297 u69 69) u72 72) u78 78),(R (R (R Z297 u69 69) u72 72) u78 78)⟩,Z1447,(R (R u48 (R (R Z2460 u16 16) u44 44) 48) u64 64),Z3583⟩,⟨(R (R (R Z666 u69 69) u78 78) u79 79),Z1729,Z2765,Z3782⟩,⟨Z983,(R u101 Z1894 101),(R u122 (R u121 Z2973 121) 122),(R Z3913 u72 72)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4026,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u96 Z1217 96),(R (R Z2219 u105 105) u123 123),Z3415⟩,⟨⟨Z469,Z4112,Z469,Z469⟩,(R Z1521 u32 32),Z2613,Z3641⟩,⟨(R u21 (R u1 Z842 1) 21),Z1770,Z2803,Z3827⟩,⟨Z1016,(R u101 Z1936 101),(R u122 Z3089 122),(R Z3954 u78 78)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4044,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1300,(R u101 Z2317 101),Z3500⟩,⟨⟨Z528,Z4130,Z528,Z528⟩,(R Z1575 u32 32),Z2676,Z3689⟩,⟨Z920,Z1811,Z2839,Z3866⟩,⟨(R u85 Z1062 85),(R u101 Z1995 101),(R (R Z3183 u46 46) u58 58),(R Z3971 u79 79)⟩⟩,⟨⟨⟨Z154,Z4062,Z154,Z154⟩,Z1358,(R u48 Z2391 48),Z3543⟩,⟨⟨(R u76 Z595 76),Z4154,(R u76 Z595 76),(R u76 Z595 76)⟩,(R u96 (R u80 Z1648 80) 96),Z2692,Z3752⟩,⟨Z944,Z1853,(R (R Z2884 u52 52) u64 64),Z3886⟩,⟨(R u85 Z1103 85),Z2034,(R Z3261 u125 125),Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4012,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1168 85),Z2170,Z3333⟩,⟨⟨(R Z379 u16 16),Z4099,(R Z379 u16 16),(R Z379 u16 16)⟩,(R u21 Z1461 21),Z2541,Z3601⟩,⟨(R (R Z694 u16 16) u46 46),Z1737,Z2770,Z3787⟩,⟨Z989,(R u101 Z1901 101),(R u122 (R u121 Z2977 121) 122),(R Z3917 u72 72)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4030,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u96 Z1226 96),(R u76 Z2253 76),Z3430⟩,⟨⟨Z479,Z4117,Z479,Z479⟩,(R u96 Z1537 96),(R (R Z2619 u52 52) u59 59),Z3652⟩,⟨(R u85 (R u65 Z868 65) 85),Z1774,Z2812,Z3833⟩,⟨(R Z1036 u92 92),(R u101 Z1941 101),(R u57 Z3106 57),(R Z3958 u78 78)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4048,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1312 u58 58),(R (R Z2377 u78 78) u112 112),Z3508⟩,⟨⟨Z532,Z4142,Z532,Z532⟩,(R u96 Z1580 96),Z2680,Z3710⟩,⟨Z924,Z1818,Z2850,Z3874⟩,⟨(R u85 Z1068 85),(R u48 Z2016 48),(R (R Z3232 u59 59) u64 64),(R Z3976 u79 79)⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4080,(R u76 Z175 76),(R u76 Z175 76)⟩,(R Z1366 u59 59),Z2399,Z3564⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4158,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,(R u37 (R u1 Z1666 1) 37),Z2697,Z3760⟩,⟨Z956,Z1866,Z2906,(R Z3899 u72 72)⟩,⟨(R u85 Z1109 85),(R (R Z2061 u72 72) u112 112),Z3295,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4016,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1188,(R (R Z2193 u44 44) u59 59),Z3341⟩,⟨⟨(R u1 Z420 1),Z4103,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1500,Z2560,Z3609⟩,⟨Z737,Z1753,Z2777,Z3810⟩,⟨Z1000,(R u37 Z1908 37),(R u122 (R u121 Z2981 121) 122),(R Z3943 u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4034,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u57 Z1245 57),(R u76 Z2264 76),Z3456⟩,⟨⟨(R u76 Z489 76),Z4121,(R u76 Z489 76),(R u76 Z489 76)⟩,Z1553,Z2639,Z3658⟩,⟨Z897,Z1787,Z2823,Z3854⟩,⟨(R Z1040 u92 92),(R u37 Z1969 37),(R u57 Z3118 57),(R Z3962 u79 79)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4053,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u122 Z1333 122),Z2382,Z3517⟩,⟨⟨(R u76 Z542 76),Z4146,(R u76 Z542 76),(R u76 Z542 76)⟩,(R u96 Z1588 96),Z2684,Z3716⟩,⟨Z929,Z1831,Z2858,Z3878⟩,⟨Z1076,(R u48 Z2022 48),(R Z3237 u59 59),(R Z3980 u79 79)⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4084,(R u76 Z182 76),(R u76 Z182 76)⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2420,Z3570⟩,⟨⟨(R (R u76 Z615 76) u92 92),Z4162,(R (R u76 Z615 76) u92 92),(R (R u76 Z615 76) u92 92)⟩,(R u101 (R u65 Z1692 65) 101),(R u37 (R u21 Z2710 21) 37),Z3764⟩,⟨Z967,(R u37 Z1873 37),Z2911,(R Z3904 u72 72)⟩,⟨(R u21 Z1130 21),(R u57 Z2076 57),(R u96 Z3305 96),Z3998⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4021,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1201,Z2205,Z3372⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4108,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,Z1517,(R (R Z2567 u52 52) u58 58),Z3620⟩,⟨(R Z748 u16 16),Z1761,Z2793,Z3823⟩,⟨(R Z1012 u52 52),(R u37 Z1915 37),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R Z3949 u78 78)⟩⟩,⟨⟨⟨Z88,Z4039,Z88,Z88⟩,Z1288,(R u37 Z2287 37),Z3488⟩,⟨⟨(R Z510 u78 78),Z4126,(R Z510 u78 78),(R Z510 u78 78)⟩,Z1570,(R Z2645 u123 123),Z3665⟩,⟨Z903,Z1799,Z2829,Z3861⟩,⟨(R u21 Z1050 21),Z1983,Z3167,(R Z3967 u79 79)⟩⟩,⟨⟨⟨Z141,Z4058,Z141,Z141⟩,Z1342,(R u48 Z2387 48),Z3524⟩,⟨⟨Z554,Z4150,Z554,Z554⟩,(R u96 (R u80 Z1635 80) 96),Z2688,Z3722⟩,⟨Z936,(R (R Z1843 u44 44) u52 52),Z2875,Z3882⟩,⟨(R u21 Z1081 21),(R u48 Z2028 48),Z3257,Z3984⟩⟩,⟨⟨⟨Z258,Z4090,Z258,Z258⟩,Z1403,(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64),Z3577⟩,⟨⟨Z622,Z4166,Z622,Z622⟩,Z1724,(R u101 (R u85 Z2736 85) 101),Z3775⟩,⟨Z972,(R u101 Z1889 101),(R u57 Z2926 57),(R Z3908 u72 72)⟩,⟨(R u21 Z1141 21),Z2126,Z3319,Z4004⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4009,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 Z1156 85),(R (R Z2142 u46 46) u58 58),Z3327⟩,⟨⟨Z308,Z4096,Z308,Z308⟩,(R u21 Z1449 21),(R (R u48 (R (R (R Z2461 u16 16) u44 44) u46 46) 48) u64 64),Z3586⟩,⟨(R (R (R Z668 u69 69) u78 78) u79 79),Z1732,Z2766,Z3783⟩,⟨Z985,(R u101 Z1895 101),(R u122 (R u121 Z2974 121) 122),(R Z3914 u72 72)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4027,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u96 Z1219 96),(R (R Z2220 u105 105) u123 123),Z3420⟩,⟨⟨Z476,Z4113,Z476,Z476⟩,(R Z1524 u32 32),(R (R Z2615 u52 52) u59 59),Z3644⟩,⟨(R u21 (R u1 Z847 1) 21),Z1771,Z2804,Z3828⟩,⟨Z1019,(R u101 Z1937 101),(R u122 Z3092 122),(R Z3955 u78 78)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4045,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1305,(R (R Z2325 u105 105) u125 125),Z3501⟩,⟨⟨Z529,Z4131,Z529,Z529⟩,(R Z1576 u32 32),Z2677,Z3694⟩,⟨Z921,Z1813,Z2840,Z3868⟩,⟨(R u85 Z1064 85),(R u101 Z1996 101),(R (R (R Z3184 u46 46) u58 58) u64 64),(R Z3973 u79 79)⟩⟩,⟨⟨⟨Z157,Z4063,Z157,Z157⟩,(R Z1363 u59 59),(R u48 Z2392 48),Z3545⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4155,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,(R u96 (R u80 Z1652 80) 96),Z2693,Z3756⟩,⟨Z945,Z1854,(R (R Z2885 u52 52) u64 64),(R (R Z3896 u72 72) u78 78)⟩,⟨(R u85 Z1105 85),Z2043,(R (R Z3263 u123 123) u125 125),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4013,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1170 85),Z2185,Z3335⟩,⟨⟨(R u1 Z408 1),Z4100,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1462 21),Z2547,Z3602⟩,⟨(R (R Z695 u16 16) u46 46),Z1749,Z2771,Z3789⟩,⟨Z990,(R u101 (R Z1904 u69 69) 101),(R u122 (R u121 Z2978 121) 122),(R (R Z3940 u78 78) u79 79)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4031,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1231 u72 72),Z2257,Z3447⟩,⟨⟨(R Z480 u12 12),Z4118,(R Z480 u12 12),(R Z480 u12 12)⟩,(R u96 Z1539 96),Z2626,Z3653⟩,⟨Z883,Z1775,Z2813,Z3835⟩,⟨(R Z1037 u92 92),(R u37 Z1959 37),(R u57 Z3111 57),(R Z3959 u78 78)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4049,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1313 u58 58),(R (R Z2378 u78 78) u112 112),Z3509⟩,⟨⟨(R Z533 u12 12),Z4143,(R Z533 u12 12),(R Z533 u12 12)⟩,(R u96 Z1583 96),Z2681,Z3712⟩,⟨Z925,Z1819,Z2853,Z3875⟩,⟨(R u85 Z1069 85),Z2017,(R (R Z3233 u59 59) u64 64),(R Z3977 u79 79)⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4081,(R u76 Z176 76),(R u76 Z176 76)⟩,(R Z1367 u59 59),Z2400,Z3566⟩,⟨⟨(R u80 (R u76 Z604 76) 80),Z4159,(R u80 (R u76 Z604 76) 80),(R u80 (R u76 Z604 76) 80)⟩,(R u37 (R u1 Z1672 1) 37),Z2698,Z3761⟩,⟨Z957,Z1868,Z2907,(R Z3900 u72 72)⟩,⟨(R u85 Z1112 85),(R u57 Z2067 57),(R u96 Z3297 96),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4017,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1189,(R (R Z2194 u44 44) u59 59),Z3349⟩,⟨⟨(R u65 Z434 65),Z4104,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1506,(R (R Z2562 u52 52) u58 58),Z3610⟩,⟨Z740,Z1754,Z2790,Z3816⟩,⟨Z1001,(R u37 Z1909 37),(R u122 (R u121 Z2982 121) 122),(R Z3944 u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4036,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u57 Z1248 57),(R u76 Z2265 76),Z3458⟩,⟨⟨(R u76 Z499 76),Z4122,(R u76 Z499 76),(R u76 Z499 76)⟩,Z1565,(R (R Z2641 u113 113) u123 123),Z3660⟩,⟨Z898,Z1788,Z2824,Z3858⟩,⟨(R Z1041 u92 92),(R u37 Z1970 37),(R u57 Z3124 57),(R Z3963 u79 79)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4054,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u122 Z1334 122),(R u48 Z2383 48),Z3519⟩,⟨⟨(R u76 Z546 76),Z4147,(R u76 Z546 76),(R u76 Z546 76)⟩,Z1592,Z2685,Z3718⟩,⟨Z930,(R (R Z1839 u44 44) u52 52),Z2859,Z3879⟩,⟨(R u21 Z1077 21),Z2023,Z3245,Z3981⟩⟩,⟨⟨⟨Z183,Z4087,Z183,Z183⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2425,Z3572⟩,⟨⟨Z618,Z4163,Z618,Z618⟩,(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2716 21) 37),Z3769⟩,⟨Z969,(R u37 Z1875 37),(R u57 Z2923 57),(R Z3905 u72 72)⟩,⟨(R u21 Z1131 21),(R u57 Z2080 57),(R u96 Z3308 96),Z4001⟩⟩⟩,⟨⟨⟨⟨Z35,Z4022,Z35,Z35⟩,(R Z1203 u32 32),Z2214,Z3380⟩,⟨⟨Z459,Z4109,Z459,Z459⟩,Z1518,(R Z2590 u113 113),Z3632⟩,⟨(R Z749 u16 16),Z1762,Z2794,Z3824⟩,⟨(R Z1013 u52 52),(R u101 Z1932 101),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R Z3950 u78 78)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4040,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1294,(R u37 Z2290 37),Z3491⟩,⟨⟨Z512,Z4127,Z512,Z512⟩,Z1571,(R (R Z2646 u113 113) u123 123),Z3668⟩,⟨Z904,Z1800,Z2830,Z3862⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1985 101),(R (R (R Z3179 u46 46) u58 58) u64 64),(R Z3968 u79 79)⟩⟩,⟨⟨⟨Z147,Z4059,Z147,Z147⟩,Z1346,(R u48 Z2388 48),Z3525⟩,⟨⟨Z558,Z4151,Z558,Z558⟩,(R u96 (R u80 Z1640 80) 96),Z2689,Z3735⟩,⟨Z941,(R (R Z1844 u44 44) u52 52),(R (R Z2880 u52 52) u64 64),Z3883⟩,⟨(R u21 Z1083 21),(R u48 Z2029 48),(R (R Z3258 u123 123) u125 125),Z3985⟩⟩,⟨⟨⟨Z261,Z4092,Z261,Z261⟩,Z1409,(R u48 (R (R (R Z2457 u16 16) u44 44) u46 46) 48),Z3578⟩,⟨⟨(R Z639 u5 5),Z4167,(R Z639 u5 5),(R Z639 u5 5)⟩,Z1726,(R u101 (R u85 Z2742 85) 101),Z3776⟩,⟨Z979,(R u101 Z1890 101),(R u57 Z2927 57),(R Z3910 u72 72)⟩,⟨(R u21 Z1142 21),(R (R (R Z2138 u44 44) u46 46) u58 58),Z3321,Z4005⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4010,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1159 85),(R (R (R Z2143 u44 44) u46 46) u58 58),Z3328⟩,⟨⟨Z309,Z4097,Z309,Z309⟩,(R u21 Z1452 21),(R u57 Z2490 57),Z3587⟩,⟨Z677,Z1734,Z2767,Z3784⟩,⟨Z986,(R u101 Z1896 101),(R u122 (R u121 Z2975 121) 122),(R Z3915 u72 72)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4028,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1221,(R (R Z2222 u105 105) u123 123),Z3424⟩,⟨⟨Z477,Z4114,Z477,Z477⟩,(R u96 Z1527 96),(R (R Z2616 u52 52) u59 59),Z3645⟩,⟨(R u21 (R u1 Z849 1) 21),Z1772,Z2806,Z3829⟩,⟨Z1022,(R u101 Z1939 101),Z3095,(R Z3956 u78 78)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4046,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1310 u58 58),Z2361,Z3505⟩,⟨⟨Z530,Z4132,Z530,Z530⟩,(R Z1577 u32 32),Z2678,Z3707⟩,⟨Z922,Z1814,Z2841,Z3872⟩,⟨(R u85 Z1065 85),(R u101 Z1998 101),(R Z3208 u125 125),(R Z3974 u79 79)⟩⟩,⟨⟨⟨Z160,Z4064,Z160,Z160⟩,(R Z1364 u59 59),Z2394,Z3561⟩,⟨⟨(R u80 (R u76 Z598 76) 80),Z4156,(R u80 (R u76 Z598 76) 80),(R u80 (R u76 Z598 76) 80)⟩,(R u96 (R Z1654 u92 92) 96),Z2694,Z3758⟩,⟨Z946,Z1859,Z2895,(R (R Z3897 u72 72) u79 79)⟩,⟨(R u85 Z1106 85),Z2049,Z3292,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4014,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1171 85),Z2188,Z3337⟩,⟨⟨(R u1 Z411 1),Z4101,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1470,Z2548,Z3604⟩,⟨(R (R Z697 u16 16) u46 46),Z1750,Z2773,Z3791⟩,⟨Z992,Z1905,(R u122 (R u121 Z2979 121) 122),(R Z3941 u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4032,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u57 Z1239 57),(R u76 Z2258 76),Z3449⟩,⟨⟨(R Z481 u12 12),Z4119,(R Z481 u12 12),(R Z481 u12 12)⟩,(R u96 Z1541 96),Z2627,Z3654⟩,⟨Z894,Z1782,Z2814,Z3840⟩,⟨Z1038,(R u37 Z1960 37),(R u57 Z3112 57),(R Z3960 u78 78)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4051,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1314 u58 58),(R (R Z2379 u78 78) u112 112),Z3512⟩,⟨⟨(R Z534 u12 12),Z4144,(R Z534 u12 12),(R Z534 u12 12)⟩,(R u96 Z1584 96),Z2682,Z3713⟩,⟨Z926,Z1822,Z2855,Z3876⟩,⟨(R u85 Z1073 85),(R u48 Z2019 48),(R (R Z3234 u59 59) u64 64),(R Z3978 u79 79)⟩⟩,⟨⟨⟨Z177,Z4082,Z177,Z177⟩,(R (R Z1388 u89 89) u92 92),Z2401,Z3568⟩,⟨⟨(R u76 Z606 76),Z4160,(R u76 Z606 76),(R u76 Z606 76)⟩,(R u37 (R u1 Z1677 1) 37),Z2699,Z3762⟩,⟨Z959,Z1869,Z2909,(R Z3901 u72 72)⟩,⟨Z1128,(R u57 Z2070 57),(R u96 Z3299 96),Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4018,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1194,(R (R Z2195 u44 44) u59 59),Z3351⟩,⟨⟨(R u65 Z437 65),Z4106,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1507,(R (R Z2563 u52 52) u58 58),Z3612⟩,⟨Z743,Z1756,Z2791,Z3817⟩,⟨Z1003,(R u37 Z1911 37),Z3052,(R Z3945 u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4037,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u57 Z1251 57),(R u76 Z2269 76),Z3460⟩,⟨⟨(R u76 Z500 76),Z4123,(R u76 Z500 76),(R u76 Z500 76)⟩,Z1566,(R (R Z2642 u113 113) u123 123),Z3661⟩,⟨Z899,Z1796,Z2826,Z3859⟩,⟨(R u21 Z1044 21),(R u37 Z1972 37),Z3129,(R Z3964 u79 79)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4055,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1335 u89 89) u92 92),(R u48 Z2385 48),Z3521⟩,⟨⟨(R u76 Z547 76),Z4148,(R u76 Z547 76),(R u76 Z547 76)⟩,Z1597,Z2686,Z3719⟩,⟨Z932,(R Z1840 u44 44),Z2862,Z3880⟩,⟨(R u21 Z1078 21),(R u48 Z2025 48),Z3246,Z3982⟩⟩,⟨⟨⟨(R u76 Z187 76),Z4088,(R u76 Z187 76),(R u76 Z187 76)⟩,Z1396,(R (R Z2430 u79 79) u112 112),Z3574⟩,⟨⟨Z619,Z4164,Z619,Z619⟩,Z1712,(R u37 (R u21 Z2719 21) 37),Z3773⟩,⟨Z970,(R u37 Z1879 37),(R u57 Z2924 57),(R Z3906 u72 72)⟩,⟨(R u21 Z1133 21),(R u57 Z2083 57),Z3317,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4023,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1206 u32 32),(R (R Z2217 u105 105) u123 123),Z3399⟩,⟨⟨Z465,Z4110,Z465,Z465⟩,Z1519,Z2594,Z3635⟩,⟨Z830,Z1763,Z2795,Z3825⟩,⟨(R Z1014 u52 52),(R u101 Z1933 101),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),(R Z3951 u78 78)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4042,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1296,(R Z2299 u46 46),Z3495⟩,⟨⟨Z524,Z4128,Z524,Z524⟩,Z1572,Z2674,Z3670⟩,⟨Z906,Z1801,Z2832,Z3863⟩,⟨(R u85 Z1060 85),(R u101 Z1986 101),(R (R Z3180 u58 58) u64 64),(R Z3969 u79 79)⟩⟩,⟨⟨⟨Z148,Z4060,Z148,Z148⟩,Z1349,(R u48 Z2389 48),Z3539⟩,⟨⟨(R Z564 u79 79),Z4152,(R Z564 u79 79),(R Z564 u79 79)⟩,(R u96 (R u80 Z1642 80) 96),Z2690,Z3737⟩,⟨Z942,Z1847,(R (R Z2881 u52 52) u64 64),Z3884⟩,⟨(R u21 Z1085 21),Z2030,(R (R Z3259 u123 123) u125 125),Z3986⟩⟩,⟨⟨⟨Z262,Z4093,Z262,Z262⟩,(R (R Z1415 u12 12) u32 32),(R (R u48 (R (R (R Z2458 u16 16) u44 44) u46 46) 48) u64 64),Z3579⟩,⟨(R Z644 u5 5),Z1727,Z2753,Z3778⟩,⟨Z980,(R u101 Z1891 101),(R u57 Z2928 57),(R Z3911 u72 72)⟩,⟨(R u21 Z1143 21),(R (R Z2139 u44 44) u46 46),Z3322,Z4006⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

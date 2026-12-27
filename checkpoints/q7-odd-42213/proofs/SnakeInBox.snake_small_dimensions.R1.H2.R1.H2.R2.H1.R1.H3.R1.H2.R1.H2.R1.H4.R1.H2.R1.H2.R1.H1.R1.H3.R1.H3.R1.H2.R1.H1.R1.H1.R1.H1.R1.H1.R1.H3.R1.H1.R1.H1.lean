import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2598599 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162443) (lf 57349) (lf 57349)) (lf 101716168335525) (lf 119310502125705) (lf 15839297700)) (node (node (lf 15944059559941) (lf 3473791) (lf 15944059559941) (lf 15944059559941)) (lf 91882494582086001678942224) (lf 123709085573321) (lf 13577312605488510992464)) (node (node (lf 7822230220957885309060) (lf 1884262) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 12550824091) (lf 123709622509781) (lf 1711436586065559612)) (node (lf 10551960982613844508686) (lf 141300197695665) (lf 139103053717661) (lf 3547567))) (node (node (node (lf 11074117765) (lf 3473751) (lf 11074117765) (lf 11074117765)) (lf 1532079) (lf 14631420108) (lf 57731273269289)) (node (node (lf 1812127763) (lf 92369177608216) (lf 1812127763) (lf 1812127763)) (lf 132504104607889) (lf 8855378520966094717072) (lf 1153054011597390000)) (node (node (lf 18143619751945) (lf 131954818023496) (lf 18143619751945) (lf 18143619751945)) (lf 68723570810909) (lf 15101272265) (lf 1720444884832075838)) (node (lf 53328528777233) (lf 14295834821) (lf 69825364451415) (lf 3359007))) (node (node (node (lf 13355835527) (lf 3424615) (lf 13355835527) (lf 13355835527)) (lf 15906218149) (lf 14832738445) (lf 139104127393965)) (node (node (lf 15944596496389) (lf 109961632350236) (lf 15944596496389) (lf 15944596496389)) (lf 11363464594523139899412) (lf 1531274456545771588) (lf 1728691)) (node (node (lf 6789122479188201341064) (lf 138553498501216) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103915996946589) (lf 16846119067) (lf 141304359002353)) (node (lf 1351717) (lf 12027736546106405347334) (lf 1843297) (lf 3260715))) (node (node (node (lf 110510650499207) (lf 3506545) (lf 110510650499207) (lf 110510650499207)) (lf 12819226791) (lf 14966972615) (lf 140203907735727)) (node (node (lf 117110136283283) (lf 138549740404776) (lf 117110136283283) (lf 117110136283283)) (lf 101716973658265) (lf 1761367) (lf 8523849851)) (node (lf 51129237069845) (lf 140200686117039) (lf 105181121531399715726917660) (lf 17248952513)) (node (lf 1324083581899038726) (lf 40136939708425) (lf 141302345474209) (lf 3440961)))) (node (node (node (node (lf 1204359) (lf 3293515) (lf 1204359) (lf 1204359)) (lf 101716168319113) (lf 972891882211819716) (lf 13208364209916567371814)) (node (node (lf 9887797121271134814221) (lf 85771570872336) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 106114751783057) (lf 123709085573265) (lf 13577312605488242360368)) (node (node (lf 1677910023) (lf 109964048269376) (lf 1677910023) (lf 1677910023)) (lf 35738222026781) (lf 123709622509769) (lf 141304224768221)) (node (lf 2214830097) (lf 9445602264933595545776) (lf 9298167940976811278492) (lf 3326221))) (node (node (node (lf 13221798021) (lf 3277149) (lf 13221798021) (lf 13221798021)) (lf 4094042157) (lf 7315529805) (lf 68727060930605)) (node (node (lf 12013707411) (lf 109961363914776) (lf 12013707411) (lf 12013707411)) (lf 1466419) (lf 5704933395) (lf 811091)) (node (node (lf 1261021641035644936) (lf 123159530176596) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 106115557187765) (lf 8265118743802991411352) (lf 141304358985967)) (node (lf 53330676293657) (lf 117111747289221) (lf 6376054863) (lf 3211559))) (node (node (node (lf 1122313) (lf 3178861) (lf 1122313) (lf 1122313)) (lf 3288719399) (lf 6376005711) (lf 62129856897103)) (node (node (lf 46730922074117) (lf 126454307012636) (lf 46730922074117) (lf 46730922074117)) (lf 103915996995749) (lf 1531274456545656852) (lf 2023639)) (node (node (lf 7969822190145161576584) (lf 139653412798566) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 7084401006900703232156) (lf 68725987057755) (lf 17249067233)) (node (lf 99517413531813) (lf 127008023060679) (lf 12986944728738600452128) (lf 3375413))) (node (node (node (lf 84122371432581) (lf 3187075) (lf 84122371432581) (lf 84122371432581)) (lf 16040452239) (lf 16040714383) (lf 131407143362735)) (node (node (lf 99516071190661) (lf 109963242962996) (lf 99516071190661) (lf 99516071190661)) (lf 12953526425) (lf 1540278906820018198) (lf 8523833403)) (node (lf 103914654638235) (lf 35738356162593) (lf 123709890977949) (lf 3187075)) (node (lf 127004935774343) (lf 57729259970569) (lf 8302034753247350751392) (lf 3547567)))) (node (node (node (node (lf 2483134469) (lf 3391829) (lf 2483134469) (lf 2483134469)) (lf 792726454291169416) (lf 972891882211819656) (lf 131407143297191)) (node (node (lf 44533509398537) (lf 105562780467216) (lf 44533509398537) (lf 44533509398537)) (lf 97318390276241) (lf 132506252353741) (lf 141303419347153)) (node (node (lf 5838659591) (lf 126456722931776) (lf 5838659591) (lf 5838659591)) (lf 35738221977645) (lf 119311441666201) (lf 141304224522429)) (node (lf 4362346521) (lf 9445602263833815416992) (lf 69825498701915) (lf 3424537))) (node (node (node (lf 1543626759) (lf 3408225) (lf 1543626759) (lf 1543626759)) (lf 7315234853) (lf 7315628109) (lf 16175177933)) (node (node (lf 14161240211) (lf 126454038577176) (lf 14161240211) (lf 14161240211)) (lf 12148170899) (lf 14698586323) (lf 2023651)) (node (node (lf 101715631349911) (lf 139652204838996) (lf 101715631349911) (lf 101715631349911)) (lf 139100906021045) (lf 6376087635) (lf 141304358887615)) (node (lf 123705863938201) (lf 1630279) (lf 140202833862875) (lf 3375401))) (node (node (node (lf 22541666164741) (lf 3211631) (lf 22541666164741) (lf 22541666164741)) (lf 4228243495) (lf 7449731143) (lf 69826438291535)) (node (node (lf 46732801187861) (lf 98967321215016) (lf 46732801187861) (lf 46732801187861)) (lf 846777897163571364) (lf 117112149942421) (lf 16577667257)) (node (lf 6107144219) (lf 4362592315) (lf 68725987057749) (lf 141304358772929)) (node (lf 11342749829) (lf 127007486173319) (lf 1585320401323032608) (lf 3506485))) (node (node (node (lf 110512261111941) (lf 3416479) (lf 110512261111941) (lf 110512261111941)) (lf 62126769446959) (lf 62128917192783) (lf 1144045712428351662)) (node (node (lf 117108525670533) (lf 131953475846196) (lf 117108525670533) (lf 117108525670533)) (lf 94905178124558541550665754) (lf 122610110881991) (lf 17114816731)) (node (lf 6936696433977169445004) (lf 11806208975238779502624) (lf 123709890928845) (lf 3260675)) (node (lf 126455515504774) (lf 12101532526851584983048) (lf 9445746396616225063072) (lf 3293511)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3539285) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 385069) (lf 181425459019852) (lf 1108012517094375590)) (node (node (lf 7674638256168252850312) (lf 123154966773776) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 132503030833297) (lf 132505178546321) (lf 1153054011731837104)) (node (node (lf 117657878806662) (lf 116561655005256) (lf 117657878806662) (lf 117657878806662)) (lf 68723839311917) (lf 123709622493337) (lf 1139548160517701820)) (node (lf 6510092321) (lf 1459208065542299652) (lf 6510338135) (lf 3277083))) (node (node (node (lf 79187223900077411688054791) (lf 3514795) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 11879686285) (lf 14832738501) (lf 132507057627309)) (node (node (lf 29138736029715) (lf 92369446043676) (lf 29138736029715) (lf 29138736029715)) (lf 29140480991253) (lf 14698569875) (lf 2056403)) (node (node (lf 119307280490633) (lf 138552827412566) (lf 119307280490633) (lf 119307280490633)) (lf 139101174472885) (lf 14967070931) (lf 9445881521099197104318)) (node (lf 106113677861009) (lf 47833655336967) (lf 140202699612375) (lf 3506473))) (node (node (node (lf 40133852274697) (lf 3408241) (lf 40133852274697) (lf 40133852274697)) (lf 7449468943) (lf 100949364644900102929432590) (lf 140203907735783)) (node (node (lf 99516071190675) (lf 117659019165736) (lf 99516071190675) (lf 99516071190675)) (lf 846777897163456660) (lf 990910679573217428) (lf 140753998905528)) (node (lf 120409073885339) (lf 8523358271) (lf 68725987057693) (lf 141304224686305)) (node (lf 810742502202318980) (lf 1035945575865442438) (lf 141302345490593) (lf 3277117))) (node (node (node (lf 110512261243017) (lf 3359103) (lf 110512261243017) (lf 110512261243017)) (lf 35737416572945) (lf 62128917192777) (lf 62129856716849)) (node (node (lf 7822122132367603810436) (lf 1638472) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 16845873339) (lf 8191327264458147414166) (lf 2072701)) (node (lf 8117414155484147122316) (lf 106115691389089) (lf 123709890863261) (lf 3375365)) (node (lf 10920940888539839889416) (lf 119310502125765) (lf 15839543492) (lf 3424585))))) (node (node (node (node (node (lf 141838207991812) (lf 3195211) (lf 141838207991812) (lf 141838207991812)) (lf 101716705222823) (lf 119311039013061) (lf 1892455)) (node (node (lf 42333143965709) (lf 3506559) (lf 42333143965709) (lf 42333143965709)) (lf 106114751783081) (lf 132505178595529) (lf 13577312605488510992432)) (node (node (lf 1237015) (lf 1966192) (lf 1237015) (lf 1237015)) (lf 16845856923) (lf 119311441764553) (lf 14020088513050138345532)) (node (lf 10551960982613844475918) (lf 141300197695649) (lf 139103053652125) (lf 3358983))) (node (node (node (lf 13221601413) (lf 3490135) (lf 13221601413) (lf 13221601413)) (lf 12483674284) (lf 1679437) (lf 62129453998121)) (node (node (lf 5570224147) (lf 98966247473176) (lf 5570224147) (lf 5570224147)) (lf 7084346957107568115856) (lf 1728595) (lf 1007715)) (node (node (lf 10330320810210796666888) (lf 138551887888456) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 68723570745373) (lf 123709622395033) (lf 1720444884831944766)) (node (lf 53330676293661) (lf 117111478853765) (lf 6376087639) (lf 3522847))) (node (node (node (lf 11208417415) (lf 3457383) (lf 11208417415) (lf 11208417415)) (lf 15906349229) (lf 15906480269) (lf 1135039063399170220)) (node (node (lf 29139004497941) (lf 116558702215196) (lf 29139004497941) (lf 29139004497941)) (lf 1387141674136010772) (lf 1531274456545771540) (lf 1126035161941164210)) (node (node (lf 7969714099905612644488) (lf 139653010145376) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 139100905971885) (lf 9224371956933029675162) (lf 141304359002337)) (node (lf 29140078370853) (lf 118211393167559) (lf 53332690051153) (lf 3309867))) (node (node (node (lf 92919001325703) (lf 3539313) (lf 92919001325703) (lf 92919001325703)) (lf 11745419407) (lf 16040714439) (lf 132507191861423)) (node (node (lf 86321931657349) (lf 139649252048936) (lf 86321931657349) (lf 86321931657349)) (lf 12416622761) (lf 52232641372183) (lf 8389615707)) (node (lf 85837127663781805736280084) (lf 105565935583406) (lf 105181121517887267174711324) (lf 17248821441)) (node (lf 1324114368627269638) (lf 44535120453641) (lf 123709622460577) (lf 3473729)))) (node (node (node (node (lf 9798992004) (lf 3342667) (lf 9798992004) (lf 9798992004)) (lf 101716705222793) (lf 7969930299079227113608) (lf 13208337187768711561254)) (node (node (lf 95118293082253) (lf 92368640737296) (lf 95118293082253) (lf 95118293082253)) (lf 132504104607919) (lf 123709085556937) (lf 13577312604388730732592)) (node (node (lf 5838675991) (lf 116561118134336) (lf 5838675991) (lf 5838675991)) (lf 68723839311931) (lf 15101272279) (lf 141304224768189)) (node (lf 4362346525) (lf 9445602264933595545760) (lf 9298154428528259072156) (lf 3277077))) (node (node (node (lf 1105927) (lf 3293533) (lf 1105927) (lf 1105927)) (lf 7315267629) (lf 6241755205) (lf 1639371844329504812)) (node (node (lf 10403111059) (lf 116558433779736) (lf 10403111059) (lf 10403111059)) (lf 3959857203) (lf 6107619411) (lf 811059)) (node (node (lf 1261025489527685128) (lf 126458065109076) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 106115557187741) (lf 6376104027) (lf 141304358985951)) (node (lf 53330676293649) (lf 13758931077) (lf 8523604055) (lf 3227943))) (node (node (node (lf 22541666164743) (lf 3244397) (lf 22541666164743) (lf 22541666164743)) (lf 4228259887) (lf 7449747535) (lf 62129856897071)) (node (node (lf 46732801155093) (lf 131951865233436) (lf 46732801155093) (lf 46732801155093)) (lf 103916265447589) (lf 119311307530437) (lf 17114783975)) (node (node (lf 7969822190145161560200) (lf 138554572243056) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 9298023808194401697964) (lf 53332555816989) (lf 17249067201)) (node (lf 11611218085) (lf 118210990497927) (lf 1585320401457348640) (lf 3391797))) (node (node (node (lf 92918464454789) (lf 3219847) (lf 92918464454789) (lf 92918464454789)) (lf 1450033) (lf 1712209) (lf 1144046262788341966)) (node (node (lf 117108257235077) (lf 116560312827956) (lf 117108257235077) (lf 117108257235077)) (lf 12416524441) (lf 1540282755446259734) (lf 17114833147)) (node (lf 88521223348365) (lf 11806208975238779502624) (lf 139103053766869) (lf 3195139)) (node (lf 127005338427527) (lf 12101532530700077023300) (lf 9445746397716005191840) (lf 3178821)))) (node (node (node (node (lf 2483200005) (lf 3424597) (lf 2483200005) (lf 2483200005)) (lf 828755251310133384) (lf 972891882211803272) (lf 1108016365720846534)) (node (node (lf 7674566190327676371080) (lf 109960827043856) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 132503030833321) (lf 123709085556881) (lf 141303419347121)) (node (node (lf 118207768879251) (lf 131954281152576) (lf 118207768879251) (lf 118207768879251)) (lf 35738221977629) (lf 14564384921) (lf 1153060609606910172)) (node (lf 6509830169) (lf 1613893) (lf 6510338139) (lf 3473689))) (node (node (node (lf 2617434119) (lf 3440993) (lf 2617434119) (lf 2617434119)) (lf 7315365933) (lf 14027432133) (lf 16175177901)) (node (node (lf 7748434236364146507923) (lf 131951596797976) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12550824083) (lf 14295916691) (lf 2023635)) (node (node (lf 101715631349909) (lf 123159664394326) (lf 101715631349909) (lf 101715631349909)) (lf 139100906021021) (lf 14967087323) (lf 9445881521099734106334)) (node (lf 106113677893777) (lf 47834058006599) (lf 123710025162959) (lf 3408169))) (node (node (node (lf 40133852209157) (lf 3285391) (lf 40133852209157) (lf 40133852209157)) (lf 7449468967) (lf 5302181903) (lf 69826438291503)) (node (node (lf 46732801122309) (lf 1376296) (lf 46732801122309) (lf 46732801122309)) (lf 846777897163571348) (lf 121510599237829) (lf 17248755897)) (node (lf 10404369013426366930962) (lf 69823350956091) (lf 53332555767837) (lf 17249050865)) (node (lf 12148121765) (lf 127008023044231) (lf 123710025212121) (lf 3522869))) (node (node (node (lf 92919001391241) (lf 3441021) (lf 92919001391241) (lf 92919001391241)) (lf 35737416605737) (lf 53331750395977) (lf 1974385)) (node (node (lf 117110136348821) (lf 138550545711156) (lf 117110136348821) (lf 117110136348821)) (lf 12819341499) (lf 119311441649815) (lf 17114816699)) (node (lf 8117288054694580748428) (lf 1441187619047604256) (lf 139103322218709) (lf 3293443)) (node (lf 1384489) (lf 12101532530700077023240) (lf 1859683) (lf 3342663)))) (node (node (node (node (lf 10000343173) (lf 3359063) (lf 10000343173) (lf 10000343173)) (lf 163831125229612) (lf 1695949) (lf 1108016365720617126)) (node (node (lf 7674638256168252833928) (lf 131951059927056) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751733905) (lf 132506252353681) (lf 1085498367919390896)) (node (node (lf 1253401) (lf 117661166649416) (lf 1253401) (lf 1253401)) (lf 68723839311901) (lf 14564368585) (lf 1153060608667254972)) (node (lf 35736342732825) (lf 1459212463857246212) (lf 69825498701903) (lf 3326235))) (node (node (node (lf 10134560903) (lf 3539297) (lf 10134560903) (lf 10134560903)) (lf 15906250925) (lf 15906480325) (lf 16980484301)) (node (node (lf 46730922074131) (lf 98966515908636) (lf 46730922074131) (lf 46730922074131)) (lf 1387141674136125476) (lf 981902380739747986) (lf 2056371)) (node (node (lf 119309428007061) (lf 139652339056726) (lf 119309428007061) (lf 119309428007061)) (lf 106115557073053) (lf 16846151899) (lf 9445881518900173848766)) (node (lf 123705863905425) (lf 56629748359175) (lf 140202699579599) (lf 3522857))) (node (node (node (lf 40134926016521) (lf 3441009) (lf 40134926016521) (lf 40134926016521)) (lf 11879702695) (lf 14027448519) (lf 132507192058063)) (node (node (lf 117108257235091) (lf 123156577386536) (lf 117108257235091) (lf 117108257235091)) (lf 106115288703145) (lf 972894631594852500) (lf 16510550200)) (node (lf 102265051635858) (lf 8523341883) (lf 68725718556749) (lf 141304224686273)) (node (lf 1368103) (lf 1646665) (lf 123709890961617) (lf 3350935))) (node (node (node (lf 6198790635083801870468) (lf 3383707) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 62126769446953) (lf 53331750363153) (lf 62129722695729)) (node (node (lf 7822230220957885309074) (lf 1736788) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 12819325107) (lf 9076798002144061571222) (lf 68726792364093)) (node (lf 8117414157133615890572) (lf 106115557171361) (lf 139103322218653) (lf 3416479)) (node (lf 10920940892388331929608) (lf 110514274869385) (lf 15839543460) (lf 3457353))))) (node (node (node (node (node (lf 1106053) (lf 3244363) (lf 1106053) (lf 1106053)) (lf 101716168335497) (lf 119310502109321) (lf 61029808136231)) (node (node (lf 42333143932933) (lf 3539327) (lf 42333143932933) (lf 42333143932933)) (lf 97318524493969) (lf 114912858284177) (lf 111225344864161882050265136)) (node (node (lf 1677910035) (lf 2064508) (lf 1677910035) (lf 1677910035)) (lf 1548349) (lf 14564384981) (lf 1711436585126035516)) (node (lf 1318945) (lf 141300197630113) (lf 9298167940976811344076) (lf 3383707))) (node (node (node (lf 11074183301) (lf 3539287) (lf 11074183301) (lf 11074183301)) (lf 1417261) (lf 5436448837) (lf 1941613)) (node (node (lf 10134659219) (lf 1245208) (lf 10134659219) (lf 10134659219)) (lf 8855234388183685070992) (lf 5839167571) (lf 1007699)) (node (node (lf 10330320810210796666888) (lf 139651399532616) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 95507501207548606221221916) (lf 15101272217) (lf 1720444884026638398)) (node (lf 35736342700049) (lf 13490495621) (lf 8523604059) (lf 3227941))) (node (node (node (lf 13355901063) (lf 3506535) (lf 13355901063) (lf 13355901063)) (lf 15906218125) (lf 1695823) (lf 1957999)) (node (node (lf 46731190542357) (lf 117658213859356) (lf 46731190542357) (lf 46731190542357)) (lf 101716973740197) (lf 1531270608053633044) (lf 2089207)) (node (node (lf 7969822190145161576596) (lf 131956831289446) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 139100905971869) (lf 1810525) (lf 141304359002305)) (node (lf 29139809902597) (lf 127007486189767) (lf 53332555735073) (lf 3326251))) (node (node (node (lf 110511187370119) (lf 3252619) (lf 110511187370119) (lf 110511187370119)) (lf 16040452263) (lf 13893165199) (lf 140203773452495)) (node (node (lf 99516339658901) (lf 1474612) (lf 99516339658901) (lf 99516339658901)) (lf 12416622745) (lf 1540282755446358086) (lf 8389615675)) (node (lf 85837127663781805736230924) (lf 1581121) (lf 123709890978005) (lf 9482770506746634698944)) (node (lf 96218610196615) (lf 57729796874309) (lf 141302345441441) (lf 3506497)))) (node (node (node (node (lf 1409359877) (lf 3359055) (lf 1409359877) (lf 1409359877)) (lf 6789194545579406164104) (lf 936859236700815496) (lf 13208364209916567142438)) (node (node (lf 918828892453707908) (lf 98965710602256) (lf 918828892453707908) (lf 918828892453707908)) (lf 132503030849681) (lf 132505178579145) (lf 141303419363565)) (node (node (lf 47830433718279) (lf 117660629778496) (lf 47830433718279) (lf 47830433718279)) (lf 68723570860085) (lf 123709622509721) (lf 141304224653533)) (node (lf 6509830173) (lf 9445602264933595480224) (lf 1826911) (lf 3375385))) (node (node (node (lf 1543577607) (lf 3318163) (lf 1543577607) (lf 1543577607)) (lf 4094009381) (lf 7315497029) (lf 1639378441399271468)) (node (node (lf 12013723795) (lf 117657945423896) (lf 12013723795) (lf 12013723795)) (lf 3557187603) (lf 5839151123) (lf 679987)) (node (node (lf 1261025489527668744) (lf 131955623329876) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 139101174472891) (lf 6241869907) (lf 141304358953199)) (node (lf 88521223381137) (lf 14295801989) (lf 8523604047) (lf 3309863))) (node (node (node (lf 40133852209159) (lf 3309933) (lf 40133852209159) (lf 40133852209159)) (lf 3288719375) (lf 5436465167) (lf 69826572574799)) (node (node (lf 29139004465157) (lf 138548935098396) (lf 29139004465157) (lf 29139004465157)) (lf 103916265447573) (lf 119311307530389) (lf 17114783959)) (node (node (lf 1946378259) (lf 139654083887216) (lf 1946378259) (lf 1946378259)) (lf 9298023808194401632412) (lf 68725718605909) (lf 141304358904033)) (node (lf 99517145063557) (lf 127007083520135) (lf 12986944728738600452128) (lf 3424565))) (node (node (node (lf 92919001325701) (lf 3375485) (lf 92919001325701) (lf 92919001325701)) (lf 35737416622121) (lf 53331750412361) (lf 1080995317645164718)) (node (node (lf 117110136316053) (lf 117659824472116) (lf 117110136316053) (lf 117110136316053)) (lf 864792845361676440) (lf 122610110882003) (lf 16980599003)) (node (lf 103914654638229) (lf 1441187619047702576) (lf 121510733455517) (lf 3227907)) (node (lf 95668787273862) (lf 12101424440460528091144) (lf 9445746397716005126304) (lf 3227973)))) (node (node (node (node (lf 4630683653) (lf 3473749) (lf 4630683653) (lf 4630683653)) (lf 828759099802173576) (lf 647245) (lf 1108016365720846502)) (node (node (lf 7674638247921714299016) (lf 116557896908816) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 106114751766673) (lf 132506252353737) (lf 141303419117745)) (node (node (lf 118207768879239) (lf 138551351017536) (lf 118207768879239) (lf 118207768879239)) (lf 68723839311925) (lf 123709622493385) (lf 1153060609606910140)) (node (lf 4362346513) (lf 46734412161093) (lf 53332690001999) (lf 3490073))) (node (node (node (lf 4764917767) (lf 3473761) (lf 4764917767) (lf 4764917767)) (lf 11879686309) (lf 14832771277) (lf 139104396091597)) (node (node (lf 1220629) (lf 138548666662936) (lf 1220629) (lf 1220629)) (lf 102266662445202) (lf 14698602707) (lf 2023603)) (node (node (lf 119307817394325) (lf 126458199326806) (lf 119307817394325) (lf 119307817394325)) (lf 106115557138605) (lf 14832853203) (lf 9445881521099734106302)) (node (lf 123705863938193) (lf 56630151028807) (lf 140202833862871) (lf 3424553))) (node (node (node (lf 40134925950981) (lf 3342703) (lf 40134925950981) (lf 40134925950981)) (lf 4228243471) (lf 7449862223) (lf 13503521126143398363182)) (node (node (lf 83418980840616371454885892) (lf 105564391079976) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 828761849185206420) (lf 119311307415701) (lf 17181884632)) (node (lf 102814874558611) (lf 4362592303) (lf 68725987057741) (lf 17249050849)) (node (lf 11611185285) (lf 963883583378350214) (lf 123710025212065) (lf 3391803))) (node (node (node (lf 110511187435657) (lf 3506557) (lf 110511187435657) (lf 110511187435657)) (lf 62125695672361) (lf 62127843418185) (lf 62129856946257)) (node (node (lf 117110136283269) (lf 139650057355316) (lf 117110136283269) (lf 117110136283269)) (lf 12685107379) (lf 135804653068487) (lf 16846119099)) (node (lf 8117414157133615939732) (lf 1441187618913386528) (lf 123709890928797) (lf 3326211)) (node (lf 10920688686960707141640) (lf 12101532530700077006856) (lf 1892579) (lf 3375433)))) (node (node (node (node (lf 11074084997) (lf 3408215) (lf 11074084997) (lf 11074084997)) (lf 1433773) (lf 1794253) (lf 62129454243913)) (node (node (lf 1204243) (lf 139647641436176) (lf 1204243) (lf 1204243)) (lf 132504104607913) (lf 8855446076609906966728) (lf 9445818464107209818288)) (node (node (lf 18143619768341) (lf 123158724870216) (lf 18143619768341) (lf 18143619768341)) (lf 33538661785629) (lf 119311307448473) (lf 2089087)) (node (lf 53328528777241) (lf 117111747322053) (lf 6510338127) (lf 3490077))) (node (node (node (lf 11208302727) (lf 3359079) (lf 11208302727) (lf 11208302727)) (lf 12684992677) (lf 13758931085) (lf 16980484269)) (node (node (lf 29139004465171) (lf 1277980) (lf 29139004465171) (lf 29139004465171)) (lf 1387141674136125460) (lf 1744981) (lf 1859795)) (node (node (lf 119309428072601) (lf 126458870415456) (lf 119309428072601) (lf 119309428072601)) (lf 139101174472877) (lf 14967070875) (lf 9408965512754617893054)) (node (lf 123708011454617) (lf 56630687948871) (lf 1008928926708973774) (lf 3162411))) (node (node (node (lf 40134926082057) (lf 3457393) (lf 40134926082057) (lf 40134926082057)) (lf 12819243183) (lf 14966989007) (lf 132507192058031)) (node (node (lf 99516339626131) (lf 126455112319016) (lf 99516339626131) (lf 99516339626131)) (lf 106115288703129) (lf 990909030104334484) (lf 17181638840)) (node (lf 119859250946194) (lf 8523341871) (lf 68725718556701) (lf 141304224555201)) (node (lf 56628003282983) (lf 44535120453701) (lf 141302345474265) (lf 3375425))) (node (node (node (lf 7379454317793297612932) (lf 3408255) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 62125695639569) (lf 62127843385361) (lf 62129722499121)) (node (node (lf 7822230218758660702340) (lf 1753174) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12819325083) (lf 9076770979996205891734) (lf 1711436586065690716)) (node (lf 6375858203) (lf 106115557105825) (lf 139103053717709) (lf 3449251)) (node (lf 10920940892388331913224) (lf 119311039013063) (lf 15168209060) (lf 3490121))))) (node (node (node (node (node (lf 1204357) (lf 3260747) (lf 1204357) (lf 1204357)) (lf 101716705222821) (lf 119311039013001) (lf 13208364209916567371846)) (node (node (lf 9887797121270329483268) (lf 83572547584016) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 132503030849705) (lf 132506252353743) (lf 13577312605488510795824)) (node (node (lf 47830433718291) (lf 2080894) (lf 47830433718291) (lf 47830433718291)) (lf 35738222026805) (lf 119311441764505) (lf 141304224768237)) (node (lf 2214830105) (lf 7121298999747529801888) (lf 8265136760400524181660) (lf 3293453))) (node (node (node (lf 13221666949) (lf 3178845) (lf 13221666949) (lf 13221666949)) (lf 3288703013) (lf 6241787981) (lf 68727060930637)) (node (node (lf 10403094675) (lf 105563317338136) (lf 10403094675) (lf 10403094675)) (lf 8855301943827497320592) (lf 6107603027) (lf 1007667)) (node (node (lf 1261025489527685140) (lf 117661971955796) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 95509714816837451367415836) (lf 14564270233) (lf 14093884496544365527102)) (node (lf 53328528744465) (lf 14295867589) (lf 69825364418639) (lf 3309861))) (node (node (node (lf 13356032135) (lf 3539303) (lf 13356032135) (lf 13356032135)) (lf 1433647) (lf 5436465223) (lf 69826572574823)) (node (node (lf 29138736029701) (lf 123155772080156) (lf 29138736029701) (lf 29138736029701)) (lf 101716973740181) (lf 12544200348022960848916) (lf 2023655)) (node (node (lf 7969822186296669536392) (lf 138553901154406) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 139100905906333) (lf 53332555817045) (lf 17249067249)) (node (lf 1315075283132653572) (lf 113812943986823) (lf 1585320401457348688) (lf 3244337))) (node (node (node (lf 110512261111943) (lf 3449251) (lf 110512261111943) (lf 110512261111943)) (lf 16040583343) (lf 16040845519) (lf 140203773452463)) (node (node (lf 117108525703317) (lf 105565196386356) (lf 117108525703317) (lf 117108525703317)) (lf 12953526441) (lf 1540282755446358038) (lf 8523833435)) (node (lf 88521223397525) (lf 35738356260897) (lf 139103322218715) (lf 3162371)) (node (lf 127005338443943) (lf 44535120437257) (lf 9445746397716005191888) (lf 3522881)))) (node (node (node (node (lf 4630585349) (lf 3375445) (lf 4630585349) (lf 4630585349)) (lf 828759099802173604) (lf 972888033719779464) (lf 127008828350631)) (node (node (lf 113261375774854) (lf 1179664) (lf 113261375774854) (lf 113261375774854)) (lf 106114751766697) (lf 114912724066449) (lf 132507192107185)) (node (node (lf 5838659603) (lf 123158187999296) (lf 5838659603) (lf 5838659603)) (lf 68723570860061) (lf 14564384969) (lf 141304224653501)) (node (lf 2214797329) (lf 9445602264933327044768) (lf 53332690034775) (lf 3408153))) (node (node (node (lf 4764803079) (lf 3375457) (lf 4764803079) (lf 4764803079)) (lf 3020201997) (lf 5167947789) (lf 16980517101)) (node (node (lf 12013756563) (lf 123155503644696) (lf 12013756563) (lf 12013756563)) (lf 12550840499) (lf 14430150867) (lf 2056439)) (node (node (lf 101715094462613) (lf 138552693194836) (lf 101715094462613) (lf 101715094462613)) (lf 103916399665309) (lf 6241869851) (lf 141304358887647)) (node (lf 106113677893785) (lf 954875284611965060) (lf 123710025195735) (lf 3326247))) (node (node (node (lf 40134925950983) (lf 3342701) (lf 40134925950983) (lf 40134925950983)) (lf 7449485359) (lf 6375989319) (lf 69826572574767)) (node (node (lf 46731190509573) (lf 139648446742556) (lf 46731190509573) (lf 46731190509573)) (lf 101716973625493) (lf 121510330785989) (lf 16577781975)) (node (node (lf 3959660571) (lf 139654889193596) (lf 3959660571) (lf 3959660571)) (lf 1564735) (lf 53332555767885) (lf 141304358904001)) (node (lf 12148088997) (lf 127008023109831) (lf 1585320401457250336) (lf 3473717))) (node (node (node (lf 110511187370117) (lf 3391869) (lf 110511187370117) (lf 110511187370117)) (lf 62125695688745) (lf 62127843434569) (lf 1144046262788145326)) (node (node (lf 99516339626117) (lf 123157382692916) (lf 99516339626117) (lf 99516339626117)) (lf 4228358203) (lf 119311441748167) (lf 16980598971)) (node (lf 121506840682637) (lf 1441187619047702560) (lf 139103053766813) (lf 3252619)) (node (lf 1035923583082487942) (lf 99135754491495030974873608) (lf 9445746397715736690848) (lf 3342661)))) (node (node (node (node (lf 4630814725) (lf 3490133) (lf 4630814725) (lf 4630814725)) (lf 828759099802157192) (lf 745549) (lf 1071983720075411622)) (node (node (lf 7674638256168252850316) (lf 117657408552976) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132504104607917) (lf 123709085524113) (lf 1153054011731837136)) (node (node (lf 83573018345606) (lf 139650862661696) (lf 83573018345606) (lf 83573018345606)) (lf 35738221912093) (lf 15101272277) (lf 1153060609606779068)) (node (lf 6509830161) (lf 46734143692805) (lf 69825498701911) (lf 3522841))) (node (node (node (lf 4765048839) (lf 3490145) (lf 4765048839) (lf 4765048839)) (lf 12685025453) (lf 15906513101) (lf 139104396091565)) (node (node (lf 15944596496403) (lf 139648178307096) (lf 15944596496403) (lf 15944596496403)) (lf 1482805) (lf 14430134419) (lf 2056419)) (node (node (lf 101715094446217) (lf 131955757547606) (lf 101715094446217) (lf 101715094446217)) (lf 106115557138589) (lf 16846135515) (lf 9445881521099733975230)) (node (lf 123708011454621) (lf 56630687899719) (lf 140202833862863) (lf 3457321))) (node (node (node (lf 22541666230281) (lf 3375473) (lf 22541666230281) (lf 22541666230281)) (lf 7449600047) (lf 7449731087) (lf 13503584176538181550126)) (node (node (lf 86321931657363) (lf 109962437656616) (lf 86321931657363) (lf 86321931657363)) (lf 846776247694688404) (lf 990910679573217476) (lf 17181884600)) (node (lf 120407060603027) (lf 69823350956079) (lf 53332555702301) (lf 17249050817)) (node (lf 12148056197) (lf 1035941177416278150) (lf 141302345490641) (lf 3178813))) (node (node (node (lf 110512261177481) (lf 3539325) (lf 110512261177481) (lf 110512261177481)) (lf 62126769446957) (lf 62128917192781) (lf 62129856946225)) (node (node (lf 6641530511650192507012) (lf 1572928) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12685107355) (lf 9076798002144061571270) (lf 1144052860663316666)) (node (lf 8117414157133615939724) (lf 106115691421881) (lf 139103322218701) (lf 3350935)) (node (lf 10920940892388331929636) (lf 114912455614661) (lf 15906414757) (lf 3408201)))) (node (node (node (node (lf 13221568645) (lf 3424599) (lf 13221568645) (lf 13221568645)) (lf 1532077) (lf 1794255) (lf 62129454243881)) (node (node (lf 1543675923) (lf 85772107743256) (lf 1543675923) (lf 1543675923)) (lf 132503030800529) (lf 8265082710607389065360) (lf 1153054011731607728)) (node (node (lf 13745439023113) (lf 126457259802696) (lf 13745439023113) (lf 13745439023113)) (lf 68723570810925) (lf 14564368537) (lf 1720444884832075870)) (node (lf 35736342732817) (lf 13758963909) (lf 8523620447) (lf 3522845))) (node (node (node (lf 13355786375) (lf 3408231) (lf 13355786375) (lf 13355786375)) (lf 11611185293) (lf 15906611405) (lf 15906480301)) (node (node (lf 46732801122323) (lf 105563585773596) (lf 46732801122323) (lf 46732801122323)) (lf 1387137825643986964) (lf 51132995510293) (lf 1859763)) (node (node (lf 119309428007049) (lf 131956428636256) (lf 119309428007049) (lf 119309428007049)) (lf 139101174472861) (lf 14698569883) (lf 17249067261)) (node (lf 123708011454609) (lf 56630687883271) (lf 1144036915530088654) (lf 3244331))) (node (node (node (lf 92918464454791) (lf 3482023) (lf 92918464454791) (lf 92918464454791)) (lf 16040468655) (lf 16040730831) (lf 140203907735759)) (node (node (lf 117108525670547) (lf 131952670539816) (lf 117108525670547) (lf 117108525670547)) (lf 12953526453) (lf 990910679573102740) (lf 2056315)) (node (lf 1286173) (lf 140200686117051) (lf 105180088500219139439820828) (lf 17248952545)) (node (lf 56627600613383) (lf 57729259987013) (lf 123709890961569) (lf 3408193))) (node (node (node (lf 1155085) (lf 3441023) (lf 1155085) (lf 1155085)) (lf 62126769446929) (lf 62128917192721) (lf 62129454063665)) (node (node (lf 7822230220957683957892) (lf 1835104) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 16845889723) (lf 9076798002144061472918) (lf 1711436586065690684)) (node (lf 10551960982613844508694) (lf 141300197728417) (lf 121510330736797) (lf 3514795)) (node (lf 97318121824421) (lf 114912455614601) (lf 129757540286628) (lf 3539273))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13924a8c3b709c9 0x20ca4a9c3bd0b2a 0x255e3c8895590ce 0x73416c49598b96) (w 0x1b84391495b81de 0x257e25284e692bb 0x258611e823f02e1 0x258e37e86a50981)) (q (w 0x25961af83610445 0x2a4b3c6a50e45 0x13aa4b4c06500de 0x25ae3c687851036) (w 0x25be2cc896d8256 0xaf24b8c59909d5 0x16ec27b49738196 0x21ec40d49758d9a))) (q (q (w 0x21ba4bcc7f512ef 0x25f6418897b90e2 0x26062e5897f8dfa 0x1cca4c1c6470e41) (w 0x1c4a4c2c6b30d72 0x262637689878c5e 0x59e0b380a702b5 0x139c4c5c9770f19)) (q (w 0x263e35684e6931b 0x9c4c8c0df0015 0x13624c9c4d709b2 0x1bac38949958d72) (w 0x266625284c2932f 0x2a4cdc6cd09f5 0xf5a4cec0d901d2 0x267e27c84fb0d9e)))) (q (q (q (w 0x21b44d0c87b10f1 0x16ac38087231347 0x1acc27f49a58dc2 0x16cc1e184f989f2) (w 0x3d41d184da89ff 0x26a64bd8858934f 0xc4c4d5c0c30579 0x42c4b849ad8d5a)) (q (w 0x26be17588d492e3 0x243a4d8c73f132d 0x24524d9c7570eaa 0x26d64d989410ec6) (w 0x24624dbc6af0e25 0x22aa4dcc51f0a4e 0x26ee4dc88a90a36 0x26f629385251239))) (q (q (w 0x26f44548521115d 0x1bac3a28716937b 0x206c43d880e937f 0x270e43887de9383) (w 0x24524d7c2e9135d 0x245a4e2c74b0e7e 0x271e4e2894f0eae 0x1c5a401c86b1005)) (q (w 0x21ec41749c98dd6 0x173c4e6c8791397 0x274639f86d4939f 0x20824e9c8670f99) (w 0x20424eac84310be 0x276641889d790e2 0x13944e5c9cb1035 0x27761e4861893b7))))) (q (q (q (q (w 0x1f944efc839106d 0xdc44f1c5cf13c3 0x279e4e187ca93cb 0x27a644189df0b99) (w 0x26bc45082e7114d 0x27ae4338812935f 0x13944f6c6a50e3d 0x27c61ce84d693df)) (q (w 0x1b724f9c6eb0e29 0x21ec3ee49f585c6 0x27e63a189c893ef 0x230a4fdc1c90445) (w 0xb4a4fec8bb01da 0xa3c11149ff8d6a 0x280e1ce84de9403 0x215a502c4950be1))) (q (q (w 0x3b447d4a0790f6 0x18bc38d4a0991ca 0x28363bf879c9417 0x2022507c1cf05a1) (w 0x86c20c87c3105a 0x284e36486d89423 0x2a50ac2b105a5 0x115c4f74a1781c2)) (q (w 0xf2c005445388a6 0x27be182871688af 0x1f1610d87770f89 0x1c5a50cc4af09b1) (w 0x1bbc1114a1b868a 0x287e1a78372943b 0x27f407280e711d5 0x28862c084d893fb)))) (q (q (q (w 0x288e2b6857f0841 0x289620784330821 0x1c6a513c8710f95 0x28ae2c18a298c6a) (w 0x205c516c8390fa1 0x149c289891a945f 0x28ce4ec85d09463 0xe742bf80df09bd)) (q (w 0x20444b384c4946b 0x20c43c2877b10f2 0x27dc43c4a37905e 0xdd251cc37313ef) (w 0x28cc2644a3b93ce 0x28fe41c8816947b 0x2906362873f0dad 0x1b5a521c5511169))) (q (q (w 0xa7410b4a4585c6 0x2926312871a948f 0x1c8a41ec87b1079 0x1bb42a14a4b8dce) (w 0x293e3178698949b 0x1312528c56f0841 0x1f0c10d4a538d5a 0x295636286d88f87)) (q (w 0x852503ca0710f1 0x15ec50d4a5783d2 0x14cc21c842094b3 0x17bc2f8846114b7) (w 0x12e40ab854294bb 0x12e64fb898282af 0x206c43c896709cd 0x2a52fc82f0f0a)))))) (q (q (q (q (q (w 0x592530c1150226 0x28dc2e74a638ab2 0xa7410a4a378b3e 0x6bc19f839094cb) (w 0xf3c1e2891a94cf 0x29ae11082b494d3 0x29b617382df03da 0x21ca537c3ad0015)) (q (w 0x1c0415e8a7193a6 0x29ce06185590642 0x1c0253aca231325 0x285a53bc2c314e2) (w 0xe9c2104a1781ea 0x29ee2ac870094f3 0xd34209801d05ad 0xe7426f857d086a))) (q (q (w 0x12c425984210016 0x14dc3614a7d8d82 0xe7400584210562 0x29f426d84d90746) (w 0x3c426f4a7d942e 0x1084005857f073a 0x29fe53a84b10966 0x12c4210857f1405)) (q (w 0x104c21a84de9407 0x12cc2108969073a 0xe8426d4a818962 0x2a540ca811507) (w 0x2a04542c0eb01b6 0x2a1e31285fa9503 0x2a26135818506e9 0x1622545c1a10b99)))) (q (q (q (w 0x136453a83a90a6e 0xad436183a989b6 0x2a36097811314c2 0x296e26d8a5b09b1) (w 0x1cac37b4a8f950a 0x13ea395c2210a76 0x17e2548c4af151e 0x2a562198a93886e)) (q (w 0xea45304a97893a 0x23921d4c4af025e 0x2a664528a6185ca 0x7b454882211519) (w 0x1c243614a8d895e 0x4bc08984d9056a 0xe1a384c4af1522 0x2a54dc26104b6))) (q (q (w 0x24c254ec0e301ae 0x267a54fc90b0e96 0x270c437499f94b6 0x1eca550c36f1387) (w 0x52a551c7cb10e2 0x219c3f04aa581c6 0x10ec3214aa78f6a 0x11c1e28a809553)) (q (w 0x2aae1d085fc9503 0x280a556c6f50d85 0x88453e8a7501e6 0xb7c17181ed043a) (w 0xaf2501c51b0db6 0x2940054a7d8d5a 0x136427d8027155f 0x12bc29b853b09ae))))) (q (q (q (q (w 0x2b4054899e9563 0x267e25782ed14da 0x1d2c559c2210ded 0x172a55ac2ed03da) (w 0x200c4284ab78332 0x200e1ab86550832 0x11c1ea84af14e9 0x2ae6433881e90a3)) (q (w 0x2af62728abb90fe 0x66455fc35906e5 0x2b0e43387f89583 0x2b1e1f98ac59066) (w 0x1bac3994ac98b9e 0x2b3602d88869597 0x1efc567c8650ed9 0x1fac1cd4ad18006))) (q (q (w 0x17f4120864295a7 0x90410b4ad58bf2 0x88a56bc6430476 0x219c3da43438686) (w 0xd0a56dc85b15b3 0x2b3c40243438662 0x171a567c4190006 0x21bc380497f92fe)) (q (w 0x25f43804add8ef6 0xb52570c5d115bf 0x165c2724ae393f6 0x2b9e31285f895cb) (w 0x2ba640888710fed 0x88a575c59f0b9d 0x18ec2fd4aed855e 0xacc37786c295df)))) (q (q (q (w 0x72c005822315e3 0x18ec2fc85fb0756 0xccc1a382228757 0x29462c18a50868f) (w 0x1c8a579c263011d 0x167c2e78af5939a 0x1dd257bc3590332 0x1a4c55447758eee)) (q (w 0x17ec10b85fd0476 0x1b0a3bbc2e3039e 0x87c3b282b50de2 0x1c56b864305ce) (w 0x108456a84b5075e 0x61451e4aa98eee 0x1d940598387016a 0x1bcc17f830305f2))) (q (q (w 0x13bc27982b30d86 0x7fc0e886db0016 0x10ec11185fd0402 0x11c2e08aa90c7e) (w 0x2be602381ec870f 0x2bee44189df0b8d 0x1dec57ec8310b95 0x1bf433a871e95ff)) (q (w 0x20bc436887f0b8e 0x206c40f87850efa 0x20e44114b0189ca 0x1da43f583989607) (w 0x2c1e20c8801160b 0x2852584c2c505d9 0x256c0058a1581ba 0x1c041b3895c9617))))))) (q (q (q (q (q (q (w 0x20bc436887f0b96 0x206c40f87850efa 0x154437084a509ca 0x2c3e37686c2961b) (w 0x2c462a980d10985 0x1bbc21086410445 0xd1c38d87170dda 0x2b9c37e4b1394a2)) (q (w 0x2c5e1c985fc962b 0x1c0258cc63b0841 0x25f42e84b1b8dc2 0x172c4f0836e963b) (w 0x276e4ed85ca963f 0x239c47681a9094a 0x1b5c27882e305ce 0x16342a883b10daa))) (q (q (w 0x9840f686c71643 0x27642e54b23808e 0x206c4b888fc964b 0x23f2593c80f0f0a) (w 0x2c9c2618b29894a 0x2c9e06585510762 0x2c9c595c4f10da9 0x2bfa591c6c71646)) (q (w 0xafc44b87cb034e 0x32c2a886ad094a 0x1df443986fc95ff 0x2bfc593c4c31026) (w 0x7b4131825b012a 0x70410086250886 0x32c2a885fd0bf2 0x614182838c95ff)))) (q (q (q (w 0x20bc43685cb0e02 0x1294272881b0f0a 0x2cb62a882df11da 0x69c597c0991121) (w 0x1e1441785cb030a 0x243425284e51036 0x12942724b318aa2 0x1dec4378b149667)) (q (w 0x2cc40d485cb1062 0x7b4131825b165a 0xfe41fe8aff1642 0x1b5c27885290802) (w 0x1b7c37884210daa 0x16342308b230e6a 0x11c2e086c70762 0x12f4452860f0c22))) (q (q (w 0x2a843804aff8aa2 0x2c860d48315162b 0x279e15e89e706dd 0x23da591c4790ba1) (w 0xb9c2a888e51642 0x98436b81ed05c6 0x1ccc39d86df069e 0x184402386c715fe)) (q (w 0x2b7c2e54aff914a 0x2cb64e585ca9643 0xd8a59ac19312e2 0x1bcc13081ed05ce) (w 0xf5423087330e76 0x249c36a86d70a36 0x2cac39d4b37808e 0x2cae59587329673))))) (q (q (q (q (w 0x7b4173836305fe 0x2cdc36b8b3904c2 0x141436a4b37808e 0x21bc54386fe9677) (w 0xc541b787df0ef6 0x1bc42de4a8791ca 0x2cf639d873508c2 0x1b0c23085390b79)) (q (w 0xd8c17f82fb0e66 0x2cf413081ed05ce 0x1b1c59b84e10dae 0x183c30880470b82) (w 0xff434f892c85ff 0x80c0f645398a36 0x2bfc17f45bd84b6 0x2bfe379822285ff))) (q (q (w 0xdd459bc9c30dfd 0x206c4b84b3d862a 0x1fd45a0c785167f 0x11e402e862307e6) (w 0x146c47c4b438762 0x2d164698b4311f6 0xf5422d869f1205 0x96c5a28b478a72)) (q (w 0x173a5a4c04703da 0x20dc38f86ff0cea 0x1dec3bf887910de 0x1f743ef87e50f0a) (w 0x18a437f4b4b8dc2 0x25be085896e969b 0x2d2447e4b4f8326 0x2d4630886c70daa)))) (q (q (q (w 0x1ff63dc88390ff9 0x188c23c81fb07e6 0x19dc37f4b5384f6 0x1dec43c886f0e3e) (w 0xdd441788310f0a 0xc5423c8b4b0b9e 0x1b840d488e511f2 0x146c47d4b4b8b2e)) (q (w 0x241c47b8b4b16ab 0xb8c1738203168e 0x184402388fd16a2 0x1e5a5a5c6c70daa) (w 0x21dc09687978f02 0x2d5e59d88fa96a3 0xbfc45286c71696 0x2d6623f85ce9697))) (q (q (w 0x2d2c5adc6c70dad 0x2d7606288ba9697 0x13245afc9eb10e5 0x17f431283930dfa) (w 0x2d8e3708b618bf6 0x2d9638086a50985 0x1df43bf8873102e 0x241a5b3c7cd0fa2)) (q (w 0x183c36b820116c6 0x291447280cb0aa2 0x1db40014b638d8e 0x7045b0476d8ede) (w 0xaf416186a70edf 0x2da62a8831516ce 0x1ab43be88130985 0x2d9c38082bd10e6)))))) (q (q (q (q (q (w 0x2db61c985f896d7 0x2ba41f64b6f8c4a 0xbfc4834b718992 0x206c57288fc96e7) (w 0x1ab4261880f0f0a 0xafa5bac5510762 0x21cc3be87cd0ede 0x1b842a88ae70dfa)) (q (w 0x130c4e08ae48f9b 0xe4c3e64ae7894a 0x1f443bf88170992 0xf245ba876f057e) (w 0x1f362a886e10c1e 0x170436385290da9 0x32c5b987cd097a 0x2d425bacb4b114a))) (q (q (w 0x18941c686fd030a 0x98412d869905da 0xe340d988c096a3 0xbb402e8437093e) (w 0x96c5a8869f0d32 0x1b1c36b81ed04c2 0x127e1e78611008e 0x2d461c6826103d9)) (q (w 0xc1415b85c1093d 0x15443708b6b0642 0x2d8c0658b730f9a 0x2dd45a588a505fe) (w 0xafc35684c2893f 0x24225bac7cb1022 0x614135862316a2 0x76c09681f503f2)))) (q (q (q (w 0x98412d838c96a3 0x224c0d981ed16ef 0x15c02e89091182 0x1dec3c787b316a2) (w 0x11c24f890316ea 0x2dac1908315060a 0x2dcc3e685510dc2 0x229417f8b630196)) (q (w 0x2564096449f9696 0x183c3b7849e8f9b 0x2d2c45280cb0aa2 0x174224fcb730dc2) (w 0x127c4694959834e 0x229417f8b4b16c6 0x1bdc2a080b2893f 0xb3c0eb86c30016))) (q (q (w 0x23945a8c221058a 0x2dce36b86f903da 0x1b8437e86250bf6 0x18941c9896296f3) (w 0x7b45a885fb0bfa 0x20444378b7911ea 0x1a7a5a8c5510df2 0xfb43218b7988d6)) (q (w 0x17ec2fe83930876 0x7b45b9821d04b6 0x2dce37c80470762 0x2dca5bdc59f0b95) (w 0x2d443bd87f700ba 0x1b5429484ef09e6 0x127c1ed85c1097a 0xbfc5a588a516c6))))) (q (q (q (q (w 0x1b1c02386110c1e 0xbfc5a58b6311a6 0x13ce36386d7114a 0xf2447685971669) (w 0x2d462a883b111d2 0x2cc648685971661 0x21bc3bd883116f5 0x2cc437e81a916e7)) (q (w 0x10041fe85f90c4a 0x17041d8852907f2 0x10063708551097a 0x96c20083c911f1) (w 0x2d4416f81ed04c6 0x13cc36a86d7120e 0xbfc5a58b63093e 0x229430780470d8e))) (q (q (w 0xa421983ae85ff 0x2ab2200c5fb0d36 0x18c41118421096a 0xa40ec449f8c66) (w 0x32c18a8b6a89e7 0x21563e28854955b 0x2cc623586250d35 0x21cc5a5c5d10dfa)) (q (w 0x204c3bd877d1062 0x49a5a8c5511022 0xb8c4724b638206 0x2df621686fc96f7) (w 0x20043b488490c55 0x20dc5a54b7f8832 0x1f943bd877f10de 0x234a5a5c5510fbe)))) (q (q (q (w 0x73c1f283e703f2 0x20c42e888e511f2 0x1bf4437877b0f66 0x17e42fe86250382) (w 0x15441e4860f03b6 0x15443708aad0726 0x32c47243e58352 0x88c26482af1703)) (q (w 0x1a4c319849f16a2 0x7fc200449f8aa2 0x79c24f85f90bf6 0x17e20ffc4bd0d8e) (w 0x2dcc37e44018802 0x7b412d84010c4a 0x183c308804703fe 0x12f41e783c90dc2))) (q (q (w 0xd943b281a90aa2 0xf942e0871d0df2 0x17444aa87b483ff 0x10063c087ba87cb) (w 0x127e2e88ac507d9 0x256c3dac2b10015 0x79c11147bb85a6 0xbfc0ff88a492ab)) (q (w 0x11e431183f283ff 0x17425b9c05d16a3 0x1d8448184790326 0x1dec41888f711f2) (w 0x17e431286fd10de 0x1f4a5c1c5510dc2 0xa6c04d47d38f02 0x10cc21e888f11a6)))))))) (q (q (q (q (q (q (q (w 0x6140d3804900ba 0xa451e8b71075e 0x32c4818b6108f2 0x23dc47288f90ec2) (w 0x1b841d88b830726 0x2dc25c1c551097a 0x2b4410d4b8588f2 0xf243078b8295a3)) (q (w 0x2e0e0ff82ff114a 0x11ec21e80951135 0xebc03e846b08f2 0x17ec0c280290ba2) (w 0xc143128a9b0bf2 0x20cc43987010dfa 0x1ed254dc25b04c6 0x2e1e16c82d303ae))) (q (q (w 0xec402e8b511205 0x1df43fc88d30ec2 0x154425e86e11536 0x11c0f682df0ec2) (w 0x2e2621d83ae9537 0x17ec2fe8b8b803e 0x7b25c6c1cf0eee 0x107436186f70442)) (q (w 0x2c1d784b70562 0x11c2fc85fb0052 0x98c12d8094971f 0x8c54d81ed1122) (w 0xebc235847b003e 0xec41c9843b07da 0x1740f984bd008e 0x1bf4437877b0fee)))) (q (q (q (w 0x2a6e37085510c4a 0x2b545c8c76111ed 0x7b411086f7083a 0xac4361871d0df2) (w 0x17f40eb800b096e 0x2a6c46a4b938d8e 0x87432187611212 0x2e345c9843b03da)) (q (w 0x12f4452860f008e 0x7fc17f86f90792 0x73c5c741ff9706 0x1c745c181ff0bf6) (w 0xf2425e860f0d8e 0x2b142e841ff8df2 0x11e40d3849e9537 0x2354489889100ba))) (q (q (w 0xf940fa4b839212 0x226c13c847b07cb 0x2e4e0d4805d16a6 0x9ec02b847f07c9) (w 0x6a45c989211126 0x11e402c849e87cb 0xf9446b88df1116 0x96c04a8b830352)) (q (w 0x1d2c3a3822304c6 0x10f43618b8f0de6 0x1f425b82b10866 0x73c0e9800b075e) (w 0x17ec1c980290382 0x11c0ed83b10bf2 0x235c23c88de9117 0x2e0e0d483e50ba2))))) (q (q (q (q (w 0x244c448847912b1 0x96c04a8b831212 0x88c221843704c6 0x1d2c3a386f30c86) (w 0x40c059495983b6 0x1504096812b016a 0x18c448b84210352 0x1745a8894d0ec2)) (q (w 0x20c44ac892511c6 0x21bc3bd878f0fee 0xac436186df0dfa 0x75c005807d096e) (w 0x11c1d881c103a6 0x127a059c6250df2 0x6a402e889d08f6 0x245c49288e3012a))) (q (q (w 0x190c3b087470d22 0x7b410e826304b6 0x10ec1d7801f0046 0x2e3405985fd0726) (w 0x1be402383b11116 0x17f40e08b748167 0x2e143fb83930ef6 0x245c3b0894d16a2)) (q (w 0x23d402e80cb16d2 0x127e2a8892511c6 0x23c2445c0cb16e9 0x256602e88e716a6) (w 0x222c26481c1162d 0x244a445c0cb1022 0x1fdc0968b510352 0x32c445877b0f1e)))) (q (q (q (w 0x222e2a8805d12b2 0x1a9c5b4cb670579 0x2ab418a80cb16eb 0x2e1646a88d11707) (w 0x23a45c7cb831211 0x1d2c3a38b851116 0xe1a24fc551093e 0x17f41c98b710092)) (q (w 0xe1e25e83b10bf6 0x222e37982b30d85 0x72c0058223096e 0x244c23c838703a2) (w 0xe1e02385c10eca 0x2e0c1c38747122d 0x154437c80cb171e 0xec40ed849f11ca))) (q (q (w 0xe1c3a58906870f 0x7fc059849f03ce 0x183c0ed86c70762 0xf3c1e484bd114a) (w 0xfaa059c2ff0aa2 0x1efc10d41ff88f2 0x1a9c3568b26870f 0x1efe02e83f0893f)) (q (w 0x88a402c8050831 0xcbc1114b858652 0xb8c3dd83418682 0xb4c0e687b48f77) (w 0x270c38247b585b2 0x1aec17c8ae2971f 0x2b8e23d889c85f3 0x13045c9c6a50e01)))))) (q (q (q (q (q (w 0x2e563bd881110de 0x20d442ec85f10b9 0x2e662e8868b172f 0xfaa5cdc58d0e79) (w 0x1d1c4a54b9d958a 0x1d4c4a64b9f8e7e 0x2caa5cfcb9f129e 0xa441114b2b8dd6)) (q (w 0x2e8602e8b528523 0x32c47a82e30f69 0x18fc2fd4ba3816a 0x1bcc10084210446) (w 0x98439981ed0de2 0x1b5436b8b3909e2 0x10ec5544ba5808e 0x80410285fb0bfa))) (q (q (w 0xebc00f8aa8974f 0x2aa62fd85fd0876 0x72c005888b0445 0x1b6c2778aa903a2) (w 0x2e8447081e7174e 0x2e944e38b9f0e8e 0x1b1c1d88923129e 0x184402381db0b82)) (q (w 0x222e1e783c90c1e 0x2c11184b715e1 0x28f2470c1d10396 0xc040bc88cf0aa6) (w 0x12d401380230d86 0x2e8c1118421075e 0x1c1c31e863b0726 0x17ec2fe870f0e1a)))) (q (q (q (w 0x2e8447181e711c2 0x1cfc0d4892508f2 0x1b1c1d889c7173e 0xf24307804703b6) (w 0x2aa625e888b079e 0x2bc63e588710f1d 0x222c5548b2b120d 0x222e25e86110d8e)) (q (w 0xb2c554c23d03b1 0xa41d784390e36 0x8045844b2b8bf2 0x80425e8b2a9613) (w 0x7640038a6c9657 0x1bb436182c51612 0x2cac120863b0842 0x13bc36b8201008e))) (q (q (w 0xf2430786c70daa 0x10040fc4a6d879e 0x1743118b510ffe 0x2c2648488d51226) (w 0x1f2c4088a53057d 0x4b43c78b2b8ef6 0x256602e89590196 0x10cc21e807d0129)) (q (w 0x2e844814ba38052 0xec40e08b0911f2 0x1d5c3a9820111a6 0x22940ed83c914da) (w 0x1a2c3c08862974f 0x7403e47818fce 0x2ea65d088d280fb 0x7040ed83b11612))))) (q (q (q (q (w 0x29b447c87530eae 0x1b0a5d5c8a50792 0x75c38381ed14d6 0x1b1c00380290bf2) (w 0x25641208b6c94d7 0xf924acc1c103b2 0x3745d188cb0aa6 0xb4c210826304b6)) (q (w 0x1c2c37681ed0bf2 0x256415886c30e0e 0x237c0d48a6b0016 0xec45d589211226) (w 0x2294307804703b6 0x1d5c0e083cf0792 0x1b6c2778a6d0ea6 0x2382385c6c7174e))) (q (q (w 0x79c30780470d8e 0x32c15f470b8e16 0x1b5c1018a4e91c3 0x1b1c30889030ea6) (w 0x29ae17386d692b3 0x1d4c4814a6d8eae 0x1fee42f87fa9747 0x32c5ae4ba78f26)) (q (w 0x2be05782b496bb 0x88a51bc359146d 0x18f42a186c30602 0x17ec210870d0e0e) (w 0x79c02383ab8756 0x2e9c0964bab8c1e 0x13c42778baa975b 0x13be36383cf0db6)))) (q (q (q (w 0x13125d5caef0841 0x12d45d54baf95d2 0xf3c30780470756 0x6a451b43ab83ce) (w 0x11fc4494a3791ee 0x25451b8bab88f2 0x14f40bc808f16ba 0x8c24e8421004e)) (q (w 0x1c3c3868393075e 0xeac2fd85fd15de 0x13bc101820505c6 0x12f430780470b82) (w 0x79c38583cf0792 0x256433986c714da 0x23e45280b31116 0x22f42a98b171479))) (q (q (w 0x23e4589847916ba 0x25640478a450326 0xf2430786c703ce 0x23e38588a5079e) (w 0xdca1d5cba911ed 0x76c1d5449d8fc2 0x13be04788a50762 0x20cc29ec19315d5)) (q (w 0x1745a887f90efa 0x2d42385c47911a2 0x234c3bec05d175a 0xb7c38581930196) (w 0xec427787570dae 0x2294059888b0d8e 0x255c2e844ef811e 0x18f42fd470b825a))))))) (q (q (q (q (q (q (w 0x17f41c984c48ff3 0xf2427788f89117 0x1b1c5d186d689df 0x6a40ce88be92b3) (w 0x1b4c5278902946f 0x11c0f6825b0c22 0x23e04784ef12b2 0x1b524acc6a70e45)) (q (w 0x13bc363808f1746 0x13be4eb878e811f 0x7b2527c54f0981 0x1d9c0014aeb971a) (w 0xb8c58547698ed2 0x2e360c9812c9617 0x23e059808f1209 0x2ce3bd88110985))) (q (q (w 0x1e4c3dbc85f0f6d 0xc58287669023 0x2c161d889708ecf 0x2c325d1c5530b95) (w 0x1f4c4704b0d8b2e 0x127e37e849f10ee 0x2e6a59ac5991669 0x20dc38085cb0dbe)) (q (w 0x1f943bd877f10de 0x276a5cdc3750fbe 0x49a5d4c4a50aa2 0x2cd25d6c4c309de) (w 0x23f42a88bb18762 0x1dec2c68afc9767 0x23c5d9890495fb 0x1eec0f64bb3914a)))) (q (q (q (w 0x17e41c984c08f77 0x2ede3ab88f6976b 0x2b9c47e4bb99766 0x24ea5ddc0cb0762) (w 0x1cfc1d88bbb166a 0x2ef639f89069777 0x49c083810d0ecd 0x1e34096800f0a9e)) (q (w 0x32c40784c50352 0x13142e783e7094a 0x1e34407882f025a 0x165c572881b0f0a) (w 0x6a41d884a5177a 0x1e425ddcbbb0196 0x2efe3f0879190ce 0x2eec47e4bc1824e))) (q (q (w 0x234c13d8abe9777 0x1e143ee89071206 0x2f0e0d489711036 0xec445e83451616) (w 0x2ee45dd88e5008e 0x23c5d9873f0ea6 0x2cb45724b0b914a 0x154c59a4b2d8b2e)) (q (w 0x23f445283b11616 0x1bac39a4b0b811e 0x154c5928b10966b 0x2c4c17188bd11ca) (w 0x1ccc130858d03da 0x2b9448386eb0e6a 0x11c1d888fd094a 0x14a41e286d70c22))))) (q (q (q (q (w 0x1b1c5d98b0b0daa 0x6a42e084bd011e 0x2b925dcc81b114a 0x154c45e4bbb894a) (w 0x163458985cb178b 0x241c59a8acb04c2 0x79c5e14bc78d8e 0x2cb42a988bd1626)) (q (w 0x16f447e869f094a 0x6a430880470762 0x1b5c3088bc70e3a 0x1b5429483c507fa) (w 0x23c3638bb31616 0x22940d485c1097a 0xff65dc8785105e 0x7b448382611669))) (q (q (w 0x49a589c8f714da 0xcfc5bb81850216 0x23940658b11117a 0x23dc53682df03da) (w 0x206c3c2878d101e 0x1b5c47e84a51776 0x1b1c02386111626 0x2ecc58583fd0762)) (q (w 0x2432047c8a5011e 0xff648585051692 0x2c2e493851b07a9 0x1a7c46c8ba1126d) (w 0xec422d83cf14d2 0x29a45ab8b0a94d3 0x23c308804703b6 0x2c2e45286c70daa)))) (q (q (q (w 0x2c2c589c4e11691 0x184412d81e707fa 0x1b1c36a808f114a 0x2d26029812c9617) (w 0x2c2e0238b0b03d9 0x1a7c29c845b07a9 0x13845a345398ce6 0x2d044174b478daa)) (q (w 0x2dde23c8b578b9e 0x165c47b81a911f2 0xf542308acb120e 0x2d1c5aa84e10762) (w 0x18440238b0b0406 0x1b5c36a808f114a 0x23c47d4b0b8d8e 0x2d5428288fc96ab))) (q (q (w 0x2c2e36386d51616 0x1b545a38539126d 0x14e45a288fc8a73 0x16f447d86d50a0a) (w 0x1b1c36b8b0b14da 0x23c4528611008e 0x23645d0891a8a73 0x25ba536c90d126e)) (q (w 0x16044c9496f8352 0xdd433c85ce9617 0x1f2c3bd87df1062 0x2b9435289ad0e3e) (w 0x21e6189881b10f2 0xdba5a2c60f1555 0x1dfc3f28b4786b2 0xc4c23c85cf106e)))))) (q (q (q (q (q (w 0x28dc47288f91206 0x1d5c3a9859f117a 0x23f25d0c75711ee 0x2e842c08993095e) (w 0x1b6c1008b45008e 0x128c58549938d8e 0x206c43c8ae5117a 0x11e42e7882f0f0a)) (q (w 0x6a447288f91206 0x8045a2899311ee 0x1b1c1d886db05da 0x2d542cf8753008e) (w 0x21e645285390eae 0x23f447c8b771205 0x146c47b81a90762 0x22942cf88790a0a))) (q (q (w 0x2d5429c87530eae 0x264e2cc893a90f3 0x21e629c88791779 0x79c17183430f69) (w 0x1b1c1e28a029617 0x1082501c60f008e 0x136421c8b458ad6 0xf5428284af09b6)) (q (w 0x23e45a1890296ef 0x76c1d881f314da 0x1d5c5018b77079e 0x21e40238a170ea6) (w 0x29b6452853916aa 0x235a5bbc51b0db5 0xec446f8a030756 0x285c5368b0b03b6)))) (q (q (q (w 0x1d5c3a98b5510f2 0xeae45280470a72 0xac426e801f0015 0x8dc16a82170d82) (w 0x14e650b87b50392 0x73443cc4b30015 0x2bb450b82d50d86 0x107c3dd85890a72)) (q (w 0x141428d83d50836 0xb8c3da86db05f2 0x285c30786c703ce 0x75c00542f9808e) (w 0x170417c88d28a73 0xeb42fe47b58756 0xac4536c00b0f77 0x2d0e5a188fc95db))) (q (q (w 0x240c3b0896f11ed 0x23f417f805d1686 0x22941d8890511f2 0x25be50187b50756) (w 0x29d436d82df0699 0x25bc1e78505095e 0x8741d580470d8e 0xac408b496f8442)) (q (w 0x10e421085370d86 0x296c26c84db09f6 0x1b1c1e78505095e 0x296e0238a170c1e) (w 0x1b4c1fe8b1314d1 0xf54047861103b6 0x2a1fec8a5008e 0x12cc16b8a698052))))) (q (q (q (q (w 0x285c26c84df0d82 0xac453484dc9627 0xff416982d90d82 0xbe40238a171626) (w 0x280c12d85c10756 0x2bb2589ca5b12de 0x5bc04a42c5858a 0x1a6c58483e50132)) (q (w 0x2c25984db0bee 0xb5c0e0807d03ae 0x16245c383fd058a 0x76c1d88b130a8a) (w 0x285c452860f0c22 0x1ed42e083ab05f2 0x106c4b7825b04c6 0x296c1ea845b083e))) (q (q (w 0x23f203ec0471406 0xa426e85451762 0xb6436082b10016 0x296c03e82df05a6) (w 0x11c50b88a512de 0x5be5df812a80fb 0x170417c807d03d9 0x23c47d83ab008e)) (q (w 0x23e063812c80fb 0x173c37f826b1661 0x1f74417886d06ea 0x1b0c5588ab4858b) (w 0x11c47b82e7133e 0x13ea17cc4af0a0a 0x49c2e581030b1a 0x21bc3bd878f1062)))) (q (q (q (w 0x22f406185590e02 0x12bc482831514ea 0x141402382f90352 0xbe4370890485f3) (w 0xf241e785050db6 0xeac452860f0d8e 0x26217ccb5500fa 0x614469888f0536)) (q (w 0x173c311804900b2 0xe4c23c83eb07da 0x116c1e28ad511f2 0x19cc1d8841b08ca) (w 0x1bfa1f2c82f0fea 0x17e445e86250642 0xf5428d83a114fe 0x183c023886d07ca))) (q (q (w 0xf965aa83ab114a 0xfb647e83b1167d 0x11c1ea851b14fd 0xfb43c283e487fb) (w 0x1c742e086730eca 0x22941d589050dc2 0xf9617c88fd0b2e 0x6a418a8b410589)) (q (w 0xf94481876111ee 0x241437088fd0b2e 0x229430883b105f2 0x2c1447e42f98756) (w 0x25e045809687cb 0x20bc1f6c5990b9d 0x6a41f2881b0f0a 0xf96481847911fa))))))))) (q (q (q (q (q (q (q (q (w 0x1e1615e86a70e01 0x1ed63bd87cb10de 0xf3c1e283e511f1 0x1f7c1b743e591ee) (w 0x1cf43bd834f12df 0x29cc15e86df0f96 0x267e06183150352 0x11ac03f8095111d)) (q (w 0x298c024809104d6 0x1e7409683750ba2 0x1dfc3c787df1062 0x6a443788750ef6) (w 0x2bf43e5407f8ab2 0xc540d482bd133e 0x1fa048c5590186 0x244353870115e6))) (q (q (w 0x1fe18a80c30ab2 0xff41e4850510a1 0x23dc1f2807f117a 0x2414483874b0e8e) (w 0x229430880470d8e 0x1fe17c8b550756 0x2463ca8a2d0579 0x13ac17cc9cb0b9d)) (q (w 0xff65d3812a87cb 0x104a3bdc3ad09bd 0xe8426b477f8742 0x1f403f88e48f3b) (w 0x1fe1c98ad480fb 0xeac03e82ff1209 0x21d43e8878480fb 0x147c54c86da85ff)))) (q (q (q (w 0xeae03e811b0d8e 0x173a3c2ca6100f9 0x223c4178099030a 0x206c024805b10f6) (w 0x234c5dd847916a6 0x165c47d88f91206 0x149c28988fd120e 0x2cba3e5c73f0ea6)) (q (w 0x173c024805b030a 0x21ec3fa882f16a2 0x2eec2cb84791036 0x235448689091226) (w 0x96c3e5890b138e 0x1d4c3ab8b0b03da 0x119422d83b103b6 0x1b6c293851307aa))) (q (q (w 0x1f4023899d0d8e 0xeac3c288e5120a 0xeac54c86d68757 0xeae03e811b0d8e) (w 0xbe23e5c47907c9 0x23e44818bbb08f2 0x2b9a17cc59711f6 0x2d4a428c0d10aa6)) (q (w 0x243444b886f80b6 0x235646c8a31126e 0x17e246cc51f0db5 0x18ec577899f89e6) (w 0x7641d785fc9407 0x1bb436182b5000e 0x1082516ca030842 0x280c5168a31896a))))) (q (q (q (q (w 0x7b410e82210e12 0xf3c36d86d505d6 0x183c02386c70a26 0x1c261d582b700fa) (w 0x23f41d8819905f1 0xbac36b875311b2 0xbe6384807d0d8e 0x22f4189835913c9)) (q (w 0x223c04c8185035a 0x2d4c23c804900b6 0x23f413d859711f2 0x119422d83b11206) (w 0x28b63a9869e9407 0x7b4469825b1406 0x1f430881db05f2 0x1c241ea845b0756))) (q (q (w 0xba447b42f9808e 0x1b1c17c8bb70dae 0x21bc44e42f980fa 0x238c5168099129a) (w 0x249448b813d027e 0x1b5417582e90b7a 0xbe45de86d71596 0xf54230845b08ca)) (q (w 0xec436381db0e12 0xbe603e8611008e 0x2b021d5c3c911f9 0x2eec40d887b0fba) (w 0x240c13d83ab11f6 0x241c3a983b111a6 0x1b6c175873f1502 0xbe436385270daa)))) (q (q (q (w 0x1b6c17488f700fa 0x1f436382f90a4e 0x154c5198b1085f3 0xbe448243ab894a) (w 0x245c3b0894c85f3 0xc840688b688e13 0x95c42a8654913b 0x8cc33a830d0896)) (q (w 0x1c042e3871f12ba 0x21b4417887f0dfa 0x206c40f887b10ce 0x19562a886e11776) (w 0x13ea40fc52707a9 0xf3c5484a03895e 0xc0c18086c29467 0x296e2cb86548607))) (q (q (w 0xb1253ac5270db5 0xd640cc87231342 0xba43b288f7062a 0x167c37086f90b82) (w 0x23f432a88fa858b 0x1b1c30182c511b2 0xbe403e86110762 0xc7c37f42c58b3e)) (q (w 0x2d2c1b746558c52 0xc541ac819911f6 0x16f43b288f7151a 0xf3c36d82eb05d2) (w 0x1b1c37082c50a26 0x1704308860f008e 0xadc17c86f900fa 0x272c2e342c5920e)))))) (q (q (q (q (q (w 0x205c41c82fe94ff 0x2a3655c84e4902f 0x2a462cc819913b5 0x1d2c1d884a511ee) (w 0x23f417c8551058a 0x2ad617b834a9563 0x149c17580790295 0x2bce5b784c095db)) (q (w 0x20dc41c87e506e9 0xc8445f48378ba2 0x21ec40d8b3295fb 0x2c2e2c484d89613) (w 0xb14589c74b11ed 0x2c2e0998b0a965f 0x1b1c598c8d911f5 0x6b45854b3380fa))) (q (q (w 0x2d4c44780490132 0x23e420d845b10de 0x2a0435c86f107aa 0x234c13182610e7a) (w 0x1b4c47d890303da 0x76c59982eb0b7a 0x184402383b10d8e 0xbe437c807d0b82)) (q (w 0x2cbc55882c50e8e 0x2c2e0cc8b9a90df 0x149c5588a8111f5 0x11c437846107aa) (w 0x984585486f80fa 0xbac46981ed04f6 0x240c2a885130db6 0xea439e4a81862a)))) (q (q (q (w 0x7b41308a33151e 0x1b1c46c84af05d6 0x1be42e08611008e 0xf3c03e851305f2) (w 0x1d1c54088f68753 0x21bc1d488fb0e96 0x184402386c7058a 0x1b6a162c2f900fa)) (q (w 0x298436d43a985ca 0x1f4363851310df 0x16645d44a33858a 0x1e1616287849503) (w 0xbe41d881991501 0x1f43c288d911d6 0xb1451988ed0d8e 0x1b842cb8b009503))) (q (q (w 0x1d2c3b088f511e2 0x15442528a8111ce 0xbe41d888ed11d6 0x1e1446c8a33058a) (w 0x1302162c6c700fa 0x154437c880f00fe 0x16642528b090ce6 0x149c1ea841b0762)) (q (w 0x1bf203fc0470752 0x21ec436880f15e6 0x1c243708ae51036 0x15441d884a500fe) (w 0x1c2619a8b8480ff 0xb14307807f11f9 0xbe4519807d0d8e 0x206e0eb82d480ff))))) (q (q (q (q (w 0x236447d8b1300fd 0x1fe03e86c70f0a 0x1b1c03e87851661 0x204c59484c091db) (w 0x17f4439839310ce 0x1d9434d86250e0a 0x1be435d82c90e7a 0xb52164c30506ca)) (q (w 0x241a409c99d0a72 0x2b543a388fd161a 0xb244098007075e 0x183c1d8825b04c2) (w 0x2e1c476855111b2 0x106c230845b00fe 0x28cc1d4852707aa 0x1e14162807d133a))) (q (q (w 0x11c30885c10df2 0x149c57582f90d8e 0x1e1446c82c50752 0x1f430780470d8e) (w 0x1b5a03fc2f90df2 0x1b1c162c1ed05d6 0xb2603f807d008e 0x9bc38f8a070d05)) (q (w 0x147c36a47858c9e 0x1b52476c8fb1027 0x2ce439d8461103e 0x296c58688e6903f) (w 0x4f409f809911aa 0x1b5c28982e505d2 0x149c1ea845b0d3e 0xec436386030a26)))) (q (q (q (w 0x23b413181db0daa 0xb2412d81e7008e 0x1b1c308807d00fe 0x98440f890705f2) (w 0x1b1c03e807f0592 0x1b5203ec611008e 0xb1203fc9430a4a 0x11c03f881f04c2)) (q (w 0x4f629088fe80ff 0x1cec23086d507aa 0x11c0f682611672 0x2254556888c827f) (w 0x6942f680990a8a 0x23dc4528a87030a 0x116c232873b069e 0x145c29083d508c2))) (q (q (w 0x1bac48286d511fe 0x1b52131c0470dbe 0x11841ea82c58a42 0x81410082630e66) (w 0x16f409f8a4505ce 0x1844363860f00fa 0x4fe03e88ff008e 0x1b1c09f83cf1749)) (q (w 0x1b1c36b86110c1e 0x184403e807f120e 0x14941d4407f8d8e 0x1c145af84c0827f) (w 0x1d2403e88fe84c7 0x4aa03fc07f120e 0x2f041ba42c98322 0x183e25784da85f3))))))) (q (q (q (q (q (q (w 0x207e18d819b06e9 0x1c8a446c55d1139 0x1c0244ec5ab06b2 0x15744cc88d596be) (w 0x1b6a473c32101a2 0x204409648ed8a0a 0x267602e862303f6 0xf161e783c50a51)) (q (w 0x188c519c05d03f5 0x181c351872694b7 0xedc2d584ea8e4f 0x2a1e35486069503) (w 0xa243844a8f89d2 0x22f2556c38f0716 0x15744cc4ab1818a 0xe4414a896495d7))) (q (q (w 0x142c5094af38716 0x2c0623e83f29427 0x157446ac8d50985 0x191c38f4b098dc2) (w 0x2c362ae84c29617 0x2c4e0a781511421 0x1c7c503ca070d11 0x2cbe433887e9653)) (q (w 0x1b1c598c75f0dad 0x1b1c2fa86189667 0x97c11b82a49673 0xfd2152c38f0716) (w 0x1d8c5094b3f95d2 0x12d42d784f69687 0x257c4e084c29697 0x17402b889296ab)))) (q (q (q (w 0x183441c884496d3 0xcec11148239046 0x2754274433b8656 0x6dc1c84b6f8c1a) (w 0xfcc5d38124970b 0x162e2c585e69737 0x5ea5d0c4630cdd 0x194c5084ba5847e)) (q (w 0x25e41f84ba78ca2 0x2ec642b86889753 0xedc4cc89c109d1 0xa2c1c749c1894a) (w 0x191c41184e49767 0x2ee635186069047 0x2102381cb5f0e05 0x1b845944b2f965e))) (q (q (w 0x210e42f88429653 0x217e2d785690bd5 0x512037c06f1549 0x1b6a552c1490036) (w 0x125434f4bc18d8e 0x280e2808a029787 0x1c525e3c6250bfd 0x191c4954bc98c5e)) (q (w 0x129449a4bcb925a 0xfc30c4bcd9256 0x2f4607684da979f 0x1a2a5e9c6471651) (w 0xb424d4c6fd1352 0x11f41fa4bd58d7e 0x2f6635f82d497af 0xa5edc25f0e69))))) (q (q (q (q (w 0x16d427c47758eea 0x26961ac89a497bb 0x1c925efc2210699 0x191c1b88be193ee) (w 0x2f961e6841097c7 0x4624cdc5b51335 0x2f8a5f3c007000a 0x2ebc1f84be984f6)) (q (w 0x9ec13c889a975f 0xc6c2ae89a497d7 0x1f9e3f487e697db 0x139a1b8c88506e2) (w 0x1b842d5889d1576 0x221c13e88b29577 0x191c1db8b6e97df 0x2fc657f873496df))) (q (q (w 0x2fce44a827d1259 0x2c225fac4950821 0x3e25fbc0c5094a 0x1c925fcc009000a) (w 0xedc323860d165e 0x21064338840965f 0x88a433c57309b1 0x2c325fdc33d065a)) (q (w 0x17d43094bfd81a2 0x2d562528b5497ff 0x2a32580c05b1601 0x244a546c87f0b56) (w 0x1e8a600c89104fa 0x1b8439047a38fd2 0x301629086dc9807 0x22f2603c6e11139)))) (q (q (q (w 0x2c1a604c9050636 0xd6451c4c0b8c4e 0xa5c1c84a39980e 0x1adc2ff4c0d866a) (w 0x1abc39d4c0f8e26 0xac408c47398e72 0x1cee2d5895c8233 0x2cea27fc50909fd)) (q (w 0xc040574b3b8d92 0xc0636488ec815f 0x2a02476c75f1809 0x169c2294a818216) (w 0x2cbe30e8b2e88a7 0xa5b7c61d16dd 0x1dac00147738ee6 0xe3b880028ed7))) (q (q (w 0xe200cc7790031 0x1ef410d40398f06 0x86e3e0821a8ee3 0x1062178c7d505e1) (w 0x201c20c47799002 0x1ef640484188f07 0x116220cc80b0831 0x21ec3d04459901a)) (q (w 0xe643d80388f43 0xbc222cc87b08b1 0x20e43ca42f190e2 0x1e7e3f4879e8f2b) (w 0x1de23b8c8690ee1 0x21ac3b5477990d2 0x1e9643287a48ed7 0x1fb23d5c8650f55)))))) (q (q (q (q (q (w 0x214c00147c190ca 0x86e429821a8007 0x1e1a3c1c8530f05 0x20b43f84787905a) (w 0x1fa6416882a8fab 0x1ef23b9c82d0ee5 0x1f6c3cd47bd905a 0x1ebe3ed87ae8f37)) (q (w 0x1c123c4c7db0f11 0x136c2a286bd178e 0x16dc21047db89be 0x1fc61d1800a8fdb) (w 0x3442ae881717f9 0xc4c18a88cc9003 0xab41558ad0900f 0xb0c15e81c51013))) (q (q (w 0x1dfe24a877e9017 0xdd4406c7b50fbd 0x205e06883130aba 0xb52415c5b10fd9) (w 0x20e60e7882d8562 0x2b2c39b826706c5 0xd6448348538dd6 0x21a60e682d490cb)) (q (w 0x21ae18a831b1175 0x2b3a438c1a91645 0xfd243dc4a9094e 0x31451e48bb88f2) (w 0x13bc2644bc78aa6 0x2a6c1fa44ef825a 0x304620081fc9537 0x289c4eb8a530579)))) (q (q (q (w 0x1c5c11d8a1c94a7 0x2dd45b54a1d8e36 0x1b2428286d896d7 0x7740ef8ad096eb) (w 0x305637587369827 0xa2614a82890445 0x106214ac5911495 0x4b2525c47108ee)) (q (w 0x164c2e54c178182 0x306e01380f89833 0x3076322858d0e65 0x106260fc27b06e9) (w 0xac0054c218a8e 0x223c0d988bc9847 0x1ef4426862c984b 0x30a64e685ca984f))) (q (q (w 0x30ae2a38591052a 0x151c616c5910b95 0x30c63668c14985f 0x49a619c5471831) (w 0x130a61ac0bb020a 0x20bc4eb89a112ce 0x108261bc5cb1062 0x86c3ec4c398b72)) (q (w 0xc3c5421b864e 0x1e2e2a58c2c864f 0x13623ecc3c70815 0x1c5a616c58101e6) (w 0xf0c4ba4c3b887e 0x30fe2be89f0987b 0x1a02620c0b70ee5 0x1742621c9f30c4a))))) (q (q (q (q (w 0xd6c3914c4588ee 0x12c084812a86b7 0x312602e812a988f 0x312e44287a302fd) (w 0xc92626c5510ba1 0x1c02192c7710fae 0x313e18787d78dca 0x3146125824f0e41)) (q (w 0x30c2629c7411595 0x8a43824c558e82 0x316618587d698af 0x182a06ac32701a9) (w 0x3240964327806a 0xe43c64c5b80a2 0x113c22a86068073 0xce419b88cc98bb))) (q (q (w 0xc9e019832698bf 0x20123e3c76d0f8d 0x1d6c4814c6188da 0x158a631c90511ee) (w 0x1db441480bb016e 0x1c5a05bc8050f06 0x1c8a632c2d70d76 0x184a633c3530dd2)) (q (w 0x1741f94c698792 0x173c225871e98d7 0xd4c1b74c6d8b36 0xc2c1a8836e98df) (w 0x2ec05184c298e3 0x315e1158c568147 0x2046096881103f9 0x13e2639c6a318d9)))) (q (q (q (w 0x163427c4c758206 0xa844474c778762 0xd541b94c799206 0x31f632f8aca98f7) (w 0x31ba568c31915a1 0x9cc3e14c6f8616 0x2b141fa4c7f84da 0x7ea640c5cf158b)) (q (w 0x2a0a641c373154e 0x1f9c1b74c8581c2 0x2b1e56385d0990f 0x2842644c1df0c15) (w 0x1f841b74c6798ce 0x2efc0964c8b8f22 0x323e4d08724991b 0x316a5f0cbe106e5))) (q (q (w 0x1bbc38c4c918f2e 0xa2c4b28bf09927 0x1c8a5f8c74f052e 0x191438f4c959342) (w 0xc141a78388992f 0x120c24684209933 0x2a865508b1a9937 0x257264ec6ef0e29)) (q (w 0x167c4a74c299852 0xd0c31b8714993f 0x316c3b64ca18446 0xfc2623cc47186a) (w 0x1b845904ca38726 0x2c52653c59f194b 0xdba58ac5590636 0x16443de4b37966e)))))))) (q (q (q (q (q (q (q (w 0x16444024ca98b36 0x323c4174cab8b36 0x12bc28284d8991f 0x32be3a38b3a995b) (w 0x28aa658c9e10b95 0x27ca515c753068a 0x118c39e4cb38e7e 0x32d62a885ca8e7b)) (q (w 0x32de14b828b0445 0x4b465cc9570b9d 0x32f62a889049977 0xb62562cac50b8d) (w 0xf0c2104cbf866e 0x330e25789a69983 0xc643148b8f06e9 0x184c13281ec971f))) (q (q (w 0x1e4424e4cc58c32 0x331e4ec84c8893b 0x1022664c45d0821 0x136a665c411003e) (w 0x27642614ccd81c2 0x19b2668c5cb199f 0x30c45658cd384ce 0x30ee61d8cb29863)) (q (w 0x12e637084b906e5 0x1c7a66ac4b70015 0x1c7a4e6c5cb139a 0x15f44cb4cd78dc2) (w 0xd645f049978c6a 0x1d1c36a4cd98b3e 0x14d43614cdb8d8a 0x337e22f866e99bb)))) (q (q (q (w 0x173a670c3b109ed 0x111c3034c5d98ba 0x173a62ecc5d0896 0x16e427b4ce38b3a) (w 0x184c03f861499cb 0x339e362871d00ff 0xf5a674c3150dfd 0x144c36c4ceb88c6)) (q (w 0x11e42e34ced8d92 0x33c63b086dc99df 0x173a679c51b0db9 0x2e8a67ac1a708f6) (w 0x12042f74ba38346 0x33e63aa86d899ef 0xf6267dc74914a9 0x1940054cfd88c2))) (q (q (w 0x34063ac871299ff 0x2f3a681c85d0d11 0x149467d4bcf807a 0x29563a58a549a0b) (w 0x139a683c6a509cd 0x342e2e58d099396 0x25743708add10f9 0x343e3528b209a1b)) (q (w 0x20c44eb8bfd0642 0x7ba688c5510b96 0x7be02382650c22 0x52a308c7451669) (w 0x1d5c36c406980d2 0x21e3c480869a27 0x1e2627d846107ad 0x345636484b709fa))))) (q (q (q (q (w 0x345e32483b50c0d 0x167c68cc6470e49 0x2e5c2e84d1b86b2 0x25941c54d1d8d12) (w 0x4540a44d1f981a 0x348e3ab86dc9a43 0x34960a2803b0295 0x349e59086a51a15)) (q (w 0x1c12694cbd90bf9 0x1ac42fe4b1d963a 0x193c3748a109a57 0x1394392872308a2) (w 0x17ea696c9771342 0x1372697c63303a6 0x1b0438c8d318bee 0xeaa699c2d30d76))) (q (q (w 0x38c0054d358346 0x184c03e86149a6f 0xfb60cc83ec80fb 0x139a69cc5f50bf5) (w 0x1d1c36b4d3b92ee 0x34fe2fa85f89a7b 0x13f26a0c3930c4a 0x3740054d43895e)) (q (w 0x351e1d084de9a8b 0x1d4c36b4d498a36 0x20bc3528d3a9a97 0x1a7257bc5cf15ee) (w 0x26fa69dc62508d6 0x172a6a6c33f0b02 0x17d403e4af595ea 0x1d5c5ba4d4f8d8e)))) (q (q (q (w 0x3546326871e96eb 0x354e083810d0ee9 0x19341d9845308b1 0x181a229c9a112ee) (w 0x26dc6a5445993aa 0xe4c26b49d58c5e 0x355e25784d69aab 0x30526acc50f0db5)) (q (w 0x3bc40d4d5b8d8a 0x357628a879c9037 0x28626a3c5151a8d 0x20f45474d5f8a02) (w 0x12543504a8f92ee 0x3be0778d449ac3 0x15242c784ab1a15 0x2c8c4be87049a8b))) (q (q (w 0xdd26b1c5550c4e 0x17ba62bc31918ae 0x14c42614d65892a 0x17d436145318a56) (w 0x35a63b185ea9acf 0x35ae26b802709b1 0x29a26b6c19d0ba1 0x29a616c82d30562)) (q (w 0x35be06285530991 0x2e8a6b8c6451a9d 0x28bc15e4ba38b2e 0x125428485e69ae7) (w 0x3c41d184de9aeb 0x35e60e782d89aef 0x34415e4d7b85c2 0x35fe2cc89da9afb)))))) (q (q (q (q (q (w 0x7626c0c6cf09f9 0xa745334d838482 0x361619f871694cf 0x361e0e782db05b1) (w 0x1c526c4c5810e31 0x362e31e86eb067a 0x1b6a6c6c3a10c01 0x1f9c1ba4d8f85d6)) (q (w 0x29663aa8a589b23 0x49a6c9c4890bdd 0x118427e4d959316 0x141427d4d9789f6) (w 0x36542744d998d92 0x35be4ec8d6e9b2b 0xb4a6cdc18502f5 0xba46764d9d85be))) (q (q (w 0x356e39f8d5a9b3f 0x219a6d0c6c70da9 0x64c2e54da38a2e 0xba43b186dc9b4b) (w 0x15c426f4da78a4a 0x13dc02284fa9b53 0x1b2425785051b57 0x7ac233866e9b5b)) (q (w 0x28c26d7c6190c26 0x289427e84f908ba 0x10c364850f0822 0x1d7c36a4a25807a) (w 0x36bc518c6c90a16 0x10c2858bdd09f2 0x2f7636483d30c32 0x7626d7c62f0bf5)))) (q (q (q (w 0xb2c2fd4db18c7e 0x36d635986d49b67 0x1640954da39b46 0x1ccc66987369b6f) (w 0x363a6dcc6c519a7 0x140c61f4d8f8a4e 0x69c5ac4dbb895e 0x36fe0738a209b7b)) (q (w 0x104a6e0c4af0a0e 0x1ae438b4dc38906 0x1abc35c8daa9b8b 0x1d740de85ea9b8f) (w 0x37260c8836e8ebb 0x372e31785450e25 0x13626e6c5b50bcd 0x18bc64e4dcf8966))) (q (q (w 0x37461228642993b 0x17f26e9c4b31505 0x16bc5264dd58bea 0x37666b984c49baf) (w 0x1c4a6edc3a10811 0x10dc26b8ddd8d72 0xc645a64ddf8866 0x9fc23e8688969b)) (q (w 0x378e12186429bc3 0x359a6f2c4b51b55 0x2b0c3f04de78d8e 0x1b2428786d89bd3) (w 0x37b613d86889bd7 0x1a1a6f7c2e90db9 0xc5415d4df190ba 0x2ce45128cc49be7))))) (q (q (q (q (w 0x28962fa83c90d92 0xebc387802705b1 0xc042fe85fb15de 0x1c926fac2e3039e) (w 0x1b441694df7939e 0x39c65646d18d6a 0x37ee16f86d69bf3 0x1a626fec3451415)) (q (w 0x173a6ffc6a108be 0x120c6ed4e018b1a 0x198c34c4e038786 0x381e0d1836e9c0b) (w 0x5d2704c5990b95 0x84a705c1af01ca 0x141c50c4e0d83d2 0xe846ab4a1981da))) (q (q (w 0x383e0ed81fa9aaf 0x17e2708c4b509f5 0x360c2fc4e138d7a 0x385635e8d838bfa) (w 0x374a70bc4950825 0x1940a44e1981b6 0x364613d8d909c37 0x282a70ec5ab09c9)) (q (w 0x1d043894e1f8eb2 0x1b62710c6eb0c5e 0x147c36c4e238e7e 0x389e2b984d69c4b) (w 0x2272714c0ed05a9 0x36416a4e2b9342 0x16dc63e4e2d839e 0x38be11f81d898fb)))) (q (q (q (w 0xdba718c4d50bf9 0xf4c66a4e33862a 0x335636784f909f6 0xb4271ac25f0cdd) (w 0x280271bc1cf055e 0xa1c34c4a018506 0x38e638d83470cba 0x184a71dc6c714e9)) (q (w 0x145c36a4e3d8d96 0x154437089809c7f 0x17e411e84f29c83 0x1adc722c5fb1c87) (w 0x1d4c3178a0b0e26 0x182c12981e09c8f 0x1b844e641e18c0e 0x345a724c55104a7))) (q (q (w 0x1d6c38d4d178c3a 0xd1c6494e4b867e 0x34c3ba4c938446 0x15445ca4e4d817e) (w 0x159c25a8dd69c9f 0x394624584209baf 0xbcc1114e538902 0x395638b87130486)) (q (w 0x32c46585811259 0xb1c15a4e578186 0x202415e42c78152 0x1b3425a8ce49013) (w 0x1b841908a7a99cb 0x396618f870094f7 0xd2a4f8c57113e1 0xf021a5c21d0442))))))) (q (q (q (q (q (q (w 0x6140a14e5b888e 0x156418d8b208287 0x322e64581269cbb 0x2d3e02e83b7169d) (w 0x25272fc479158d 0x21a20b5c09902d6 0x140c661486981ea 0x39860c5836e9987)) (q (w 0x4b24f6c9ed09cd 0x75c1d74e6380ae 0x283e19c8a0e9ccb 0x1742733c1d30ff1) (w 0x140c5414e69830a 0x1b2c59a4e6b895e 0x3b46c34e6d8cb2 0x31a62fa8c689b0f))) (q (q (w 0x2d82737c2e519d9 0x1d2436b4e71816a 0x1ad47144e738d8a 0x165c38f48d991b2) (w 0x37ea73ac6e11c53 0x15642e84e778e96 0x39ee2a889989cf3 0x38da642c4b31909)) (q (w 0x2eca73ec2db0652 0x347c606870912ca 0x303628e8a829767 0x185468fc46307a9) (w 0x38260c98e089cff 0x1d2c36a4e8193be 0x146c742c6c51d07 0x3a2632c8ce69d0f)))) (q (q (q (w 0x2812745c5250db9 0x1d644c34a058a46 0x29261828a489d1b 0x2f22747c54f1889) (w 0x15ec38b4e918e82 0x3a562698d3e9d27 0x158a74bc45d0be1 0x2a242f84e99884e)) (q (w 0xba46894a899ac2 0x3a6e2a88b6a9a27 0xeba74ec5b50bd5 0x15cc6ae4e9f8052) (w 0x12bc28088669d43 0x37462218dd09d47 0x362a6ccc4af1b31 0x1d047364d8b8e8a))) (q (q (w 0x388e3628e229cdb 0x38626abc5031aad 0x1b1473b4e198a3a 0x3a963658d3c9cef) (w 0x1f23bfc5150efd 0x10d46ef407d8d8e 0x27563a989d49bbf 0x380a705c3371c15)) (q (w 0xb847164e038a06 0x236617288d89c5b 0x30ea68ac0091a29 0x68c58a4c3b8dd6) (w 0x30c63668c30962b 0x2eca66cc19919b1 0x6745e3474f8e9e 0x2e3e13b8b8e9767))))) (q (q (q (q (w 0x2bda229c5a708a5 0x1c0804af78b2e 0x1ac430d40fb81f6 0x1b1469e41018c2e) (w 0x186e1588e2c8c2f 0x114a5e3c73f1875 0x19c005445388de 0x10e421e81769877)) (q (w 0x393461084c082ef 0x11cc236804f10f6 0x308606983eb07e2 0x34f62a3854f0831) (w 0x37f2060c0c11881 0x1ae46984c418af6 0x160438b871b18ca 0x22a2698c0f3068a))) (q (q (w 0x2b2a566cb69159a 0x28bc1614b698e86 0x151418284c31bfb 0x286a38ac7130e2a) (w 0x1a5a716c6ed0ade 0x10ec38d4ea78806 0x3aae21c8e9e9d53 0x27542fc8ead8bf6)) (q (w 0x41c2744eaf8c5e 0x257a758c3b7095a 0x2c32759c1271316 0x1a9c356870116be) (w 0x85c12d829096bf 0xa460e78e370426 0x179a303c3b70c0d 0x139a75ac4950a2a)))) (q (q (q (w 0xef45674eb7820e 0x257c27281071d73 0x3af61db84e89d77 0x275c2ad8b7d0981) (w 0x545684ebf92f6 0x275c26184c10e02 0x3a40344ad192f6 0x44c06c814480d3)) (q (w 0x3b0e5ec87ba9d83 0x73616e80ed039a 0x4024c9c59f1325 0x1ca436141018cce) (w 0x73c106472d8e5a 0x3b1630d800a841b 0xb741064ec780c6 0x8340f28ec4841b))) (q (q (w 0x280438481cd1d8e 0x22220e6cd870652 0x2482106c18d032e 0x17aa6c3c47f08f6) (w 0x1cfc5654e979d2e 0x171c4e5895e9d8b 0x1a946a849cb8aa2 0x1a241158c269aa3)) (q (w 0x273c5854ec78d02 0x3b2e18c87009d93 0x3b3601d803f09f1 0x1c7a503ca070e49) (w 0x139a767c6e70b42 0xf02768c10b0b46 0x169c50843c18fe6 0xaac4b947f38b42)))))) (q (q (q (q (q (w 0x124c24484209da7 0x3b5631e87128913 0x172a164c10b0591 0x1b5276bc5cf084e) (w 0x284276cc6c90ea6 0xd646e44edb88da 0x141428f88ac9b93 0x3b7e36389009dbb)) (q (w 0x1d4c4964ee18db6 0x19444a24ee3925e 0x6644f34ee58c9a 0x3b9e1ac859f12b2) (w 0x3a64774c7831051 0x60401887749dd7 0x3340b080bd02fe 0x5fc0188180819b))) (q (q (w 0x3a6405f8e4d02a6 0x1de43cd8827019a 0x173c76b844b0832 0x277c3ee87a10b96) (w 0xeec30540318fca 0x58608884e6819b 0x1ba4773803106dd 0x6644ae82950e46)) (q (w 0xc62cf83590e4a 0x22120bfc6b30f39 0xd64018844b990e 0x8d434d40318332) (w 0x1dcc3d3469b8482 0x1b14483479d838e 0x3b1274cc6d7190f 0x241c4828ee78d8a)))) (q (q (q (w 0x3bbe2858cf89ddb 0x3342778c4790d11 0x522779c58f0a8e 0x1b1c4a44ef580c6) (w 0xecc1f54ef78d8a 0xcec5c24ef988da 0x3bee2998420970b 0x25921c6c1b30719)) (q (w 0x18bc3504efd9b16 0x3aa621c8ea89dff 0x3c0606580c31185 0x3c0e47386a71119) (w 0x3c16122824302f5 0x157e3bc88270abd 0x4c3ce47798a5e 0x3aca3cec2bb057a))) (q (q (w 0x3c1e0c888278216 0x3c2610e82210691 0x1862785c1090ed9 0x7a636781e907a6) (w 0x3c362ca858f1009 0x3c3e21f84370bd1 0x2b3a6bec3131af9 0x154455b4f11872a)) (q (w 0x16ac08584e69e27 0x2b6e56d81fc9e2b 0x52a78bc03f07a9 0x260a78cc149014a) (w 0x16945d34f1b8dc2 0x4aa78ec72112ba 0x32c0944f1f831e 0x3c8e3cb81289e43))))) (q (q (q (q (w 0x28426acc6c91ab1 0x1aac3034f258c52 0x3ca61db83ea9e4f 0x17ea1e0c7750781) (w 0x1b2c308499f933e 0x3cae3f38ac08c23 0x3cb6285852107a9 0x3cbe2b984af1ad5)) (q (w 0xb42798c2070bf5 0x32c7834f338562 0xc1c18887c49e6b 0x26844b389509e6f) (w 0x191c66c4f3992ee 0x3cf62a88b829e77 0x2842655c76d1955 0x6a41b94f3f8632))) (q (q (w 0x1b8c2a686fc9e83 0x3d1602e82c89e87 0x3d1e0c8810b12d9 0x7f27a4c6b505a1) (w 0x192c5084f4b80ba 0x2ed64eb8bb49e9b 0x28427a7ce7510fa 0xc540184f5184ee)) (q (w 0x3d564bb8ebc9ea7 0x3d5e0f087730f59 0x181a7acc1c10585 0x21047adc9510d52) (w 0x165c73a887f1572 0x3d7e13e8b289ebb 0x3d862cf81931d91 0x11e47b1c5970b8d)))) (q (q (q (w 0x3d9e0658a529ecb 0xdd27b4c0e70289 0xd6425c4cb19962 0x3db664683749ed7) (w 0x181a55ecabd1615 0x2af443f86a91082 0x3dbe1db86471616 0x2a9e1ba8aa703f9)) (q (w 0x3dc678d89f706d9 0x12410a4f7386b2 0x2e45674f7583b6 0x3de65d3871e9eef) (w 0x3dee2cd86510e3d 0x182a7bec7711091 0x1343e34f7f9826 0x2012140c28100a6))) (q (q (w 0x1741fa47c7988e 0x31a63678c689f03 0x292a7c1c27b06d9 0x3e162e585cf0a92) (w 0x3e1e372830d0dfd 0x173a7c4c6e11615 0x6a47194f8b9496 0xd5c1a987c29c67)) (q (w 0x2ee65dc89829f1b 0x18223bdc0f10ef5 0x11c469e4f8f8d46 0xe4c235840a9f23) (w 0x3e56119868a9f27 0x2c427b4c1af1ed1 0x1f4c4eb8d7d0d5a 0x3e66069876c9f2f)))))))))) (q (q (q (w 0x15863c188290ac1 0x7e40fe824903c5 0x15a42bc84208f07 0xde01b81f89053) (w 0x1c6638c86df0e3d 0x2c1a620c7591881 0x4a4227800f07c2 0x10ac4af853109d2)) (q (w 0xf8625284c3098a 0x2b3a227c5b10841 0x22f2298c3970766 0x4c0fe4acf835e) (w 0xc441614f9b801a 0x1ba41ad4f9d8386 0x1ba4177872286b7 0x3e8622385ce9f3f))) (q (q (w 0x38f632c85f51c79 0x23da502c1b11409 0xe1a7d1c8bd067e 0x18b27d2c27504de) (w 0x15344024fa78862 0x15ec45e4fa98ab6 0xe1a7d6c8ff1f57 0x1d9a7d7c35106aa)) (w 0x3ec626184c50856 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220453289377796),(12,124521868339641412000743429),(24,572010483352567861),(27,89464347894028006462652423),(28,84929621543246900267909127),(52,65288783476248604302254213),(55,65289410679057909577621637),(62,130857387704417),(63,1108016365720846462),(67,15089778950056423038980),(71,10330415389651463372805),(72,1265544484197122068),(75,62870636653085369849487502),(81,12544200348019135275027),(87,12081062043),(89,1878051627853299732),(91,2515249074903823188992562502352900),(96,1823973793681547270),(102,108202698242201285311119367),(106,25389360799403214108672004),(119,99516339626118),(125,954862087519273109),(128,1148544911861473446),(140,963869838073323654),(158,14564270176),(159,135255031193753),(161,7969682573058819293217),(171,9224371956933029240979),(176,1540282755446358023),(179,102265387180181),(181,62870636581021727692275848),(183,1445673074249875464),(187,7564052382712339865754),(191,1112510068736827593),(230,959372835650085017),(240,886453928013460644046087454726),(244,1040455773166313607),(247,131404995559591),(255,99136086640987943144570948),(262,85771571437601),(269,37478951172067865758367772),(297,38388006954232195318513696),(305,37782916774054983438467132),(320,18610672678221916912980718385530798089),(324,106115355779217),(328,6936804533563372478600),(330,1720444883154198590),(338,5192891141994123632034088530215056),(354,140753998979273),(355,102266997989525),(356,1261055728781828104),(376,126035017979635242799349786),(380,19647258394216945212899348),(383,15790975927630359339028),(384,14430150840),(385,1108009767241474203),(402,19345063877848428137775132),(403,13208337187768711176199),(413,106115557081245),(416,103915996954781),(417,139100905971886),(419,139100905914525),(421,1135012671898681519),(429,210015244501051),(440,14130498728526183006240),(451,217707194990636),(454,77378373754336014173970577),(468,135254427213977),(469,29319661241973535297241117),(480,30830486416546749686530052),(482,69823731201487537983512728),(496,846853755896435892686703214612),(498,29319919505397767626555414),(502,1585320400987488321),(510,1481701871268839432),(512,3547433),(524,224306412503116),(549,1724914395572043808),(551,1148541615004565708),(553,15237582624165011775561),(555,968384434159108228),(556,12654961887705280823366),(580,123709689569425),(590,1265547233580154912),(591,2535603290470436149120139872378900),(604,314474553079777614144353992736),(631,27808430103891370167140360),(633,887308094182588581),(636,999917878962077846),(639,1013428127551529110),(664,1825632291587963895034968969199622),(668,99516876472454),(670,1585336894332993561),(687,29017651170518961356374044),(688,37480242601799905253621788),(709,42540407589477549259031706479166587036),(734,101716705206406),(771,108202919607636519910301769),(775,972895731307806868),(776,9408979019154983493822),(779,17114734776),(781,99517144965267),(810,14020088513050473570349),(845,1085498366040055973),(872,1112508417590075540),(897,12581242475300793319484),(900,106115557138606),(901,29319845686869884097691656),(906,5192923331761277002917761473871892),(908,945862663279975253389777682526),(915,7748766872050519959116362566647870),(917,1157563659545469103),(918,9482775003198496850098),(924,1153061708313116862),(925,1720444885033214014),(926,77078245480477032680317118),(935,9408924951217289207968),(942,76472860125378542650794137),(947,2804229396311381688324),(948,213856219611140),(949,216055242866692),(950,218254266122244),(951,68308921043734713537437716),(952,213858904293420),(953,222652312633348),(954,224851335888900),(955,9482761485249768923272),(956,29017651143494064922656795),(957,990910679572783237),(958,279803768023161506162335227924),(959,1085491219550249096),(960,11843318661460032880688),(961,732949363142068955020605325318),(962,314473646385435442613234032681),(963,3318029),(964,4990042280206309504225034221305990),(965,12987079838376621506589),(968,3449113),(970,3514649),(971,3547417),(973,3350811),(974,762589200042668544762002423814),(975,3547421),(976,3383583),(977,3547423),(978,3252517),(981,3252519),(983,3350823),(986,15385147558008749203476),(987,3481897),(989,124259109470341),(990,222657145061452),(991,99135754459968184181399577),(992,3252549),(993,222105241501740),(994,224854020571180),(995,693273625967052098185692708889),(997,279803768798001336046537932822),(998,29319919527889374464344072),(1001,3547445),(1002,3318087),(1003,1711436584052031547),(1004,65289669037080275546341511),(1005,940899719710343969995888762940),(1011,3547457),(1012,3318109),(1014,1148541615004664012),(1016,959377234770149510),(1017,38386900045993434027507756),(1020,139103388934308),(1021,3481929),(1022,2695465),(1024,4612068869479718101021),(1025,2576143351784017104486727181410367),(1026,217709342736460),(1027,1134992872366907445),(1028,762589200042650530362150666244),(1029,762589200042650530363560067078),(1030,11843372695856515293204),(1032,257506036793989633953746812936),(1033,140753998880921),(1035,37782068102212808392048669),(1037,828761849185149061),(1039,11806479192864883712025),(1041,2576145825548512402429170057527334),(1043,3468379745756368805908),(1044,123709890871453),(1045,140202833862860),(1046,828761848245551251),(1051,29319845686888028388589600),(1052,828761848581095571),(1054,3383655),(1056,3449191),(1057,3481959),(1064,38386973832974677473402909),(1065,77380661434359819607212218),(1066,201764276387884),(1070,3481969),(1071,77379554476576516559077533),(1074,17046183999),(1075,9335065929974743187604),(1076,7859141737249454235781),(1077,810733703222796349),(1079,135254426984500),(1080,106389641527147772022104089),(1084,117112149426308),(1085,3136320334185749331972),(1093,12544803873803939233812),(1094,562996686222671901),(1102,1720444884831887425),(1117,99136086640987943144554504),(1130,37783433282889047305846804),(1132,117110136406169),(1136,11363577184513824161817),(1139,4612235505416387600413),(1142,132506252288184),(1192,12618036868861838114889),(1193,12618036870511105556559),(1194,1040433780048076967),(1195,2892057),(1196,1720444882952634419),(1197,6936804533563372576901),(1198,1720444885033271358),(1199,1540282755446382614),(1200,6383316631413488566420),(1201,114860497212369227316109380),(1202,140200686117036),(1203,1720444882952806462),(1204,110511187443849),(1205,1265563178176659478),(1206,28412966809682178847457288),(1207,1873533183275270176),(1208,1540284404713701401),(1209,11363577188362316300313),(1210,9408812373322977894598),(1211,3383639),(1212,2810185),(1213,3416445),(1214,3121505),(1215,37783433354953239219109968),(1216,37783433354953239219109920),(1217,14093884496544566927422),(1218,1153061708313116883),(1219,1153060609606951132),(1220,1153060609002799323),(1221,2810137),(1222,1265563178176757782),(1223,1540282755446104086),(1224,959353042293014660),(1225,139652338819167),(1226,1130524467246309524),(1227,9445881522748665798861),(1228,1531274456680013844),(1229,9408852906269715611798),(1230,279796513545776008663348224020),(1231,1062973768954380456),(1232,3383679),(1233,3137917),(1234,4686035995259021303868),(1235,7969952822025367494789),(1236,309521886228293921513503588400),(1237,11363464594523139842073),(1238,11363568183911840456729),(1239,101709120864280),(1240,140204713017564),(1241,141304223498304),(1242,141295566454848),(1243,1153060609405583580),(1244,119307279958088),(1245,119302649348120),(1246,119303454654488),(1247,1148557007965921468),(1248,31133234447846165530722324),(1249,3121473),(1250,141304357945408),(1251,141295700901952),(1252,1153061709319733436),(1253,37782510954693660796125206),(1254,38387896273767753061204000),(1255,1724931989905735712),(1256,140204713099480),(1257,3449141),(1258,139104395952312),(1259,3416405),(1260,2892117),(1261,29319919527919614859722784),(1262,9076838540038265970854),(1263,3514721),(1264,2892097),(1265,1445708813008764960),(1266,240188780329896536974230421536),(1267,19647332235247982129446932),(1268,14130642861308592652320),(1269,3449173),(1270,115465033918161135642271766),(1271,1153060609606778941),(1272,8302007727800893153481),(1273,1153061709319864508),(1274,140751985352873),(1275,3137857),(1276,1148557008301686972),(1277,837769048171552933),(1278,689132662241525788),(1279,1112492474403037332),(1280,106115355779241),(1281,9076811516241478590614),(1282,77380144799410671112659097),(1283,314470926191642825358326612016),(1284,84122639433780),(1285,1153060609002799292),(1286,3514653),(1287,9334921797192333541545),(1288,3320765255823988736044),(1289,140752589611192),(1290,846777897163399315),(1291,117110136283270),(1292,990910129817165977),(1293,9445872513898734067869),(1294,9445872497403912134830),(1295,1441256888481480736),(1296,9335025395928627650708),(1297,121510330744989),(1298,127008023060648),(1299,3416373),(1300,9445872508950931939516),(1301,1139543210634682525),(1302,1139543212849496240),(1303,2793781),(1304,16175079639),(1305,89464347903039054343880729),(1306,7969952819276588228755),(1307,864776896871931929),(1308,4686035992508765700128),(1309,1391648023012311072),(1310,29319845709414273399390228),(1311,3514709),(1312,17114833080),(1313,9297843613625530097688),(1314,140753998618793),(1315,8892199939422498881672),(1316,1153060607592603709),(1317,1837530776884428881),(1318,9335052421375286984858),(1319,12544222866021097775172),(1320,139103053660317),(1321,15384967400829514850324),(1322,140202229637304),(1323,8523224521153614774407),(1324,1139548159779184797),(1325,89464679944432381115809817),(1326,77379554463061318557016224),(1327,13023973324874504978454),(1328,12416393268),(1329,703187724824897537175839735820),(1330,8892199939422498898056),(1331,633901773564405265466150592665),(1332,7268863942938726662278),(1333,140753998717097),(1334,1017930624781140102),(1335,117111210000518),(1336,3121461),(1337,37783433305389451108917273),(1338,135253420605593),(1339,37783433282875301464145940),(1340,119861063303365),(1341,14020097521897922011165),(1342,1387154318989631508),(1343,1544788004811014224),(1344,12618144960200697258009),(1345,972894631594893460),(1346,117108257235078),(1347,13208364209916567248966),(1348,435603969843311440729842584606837718917180),(1349,106389051217826614903808017),(1350,1724948482110406726),(1351,124825649627337670324174870),(1352,3579082729299630407745),(1353,124258841370820),(1354,15168315597),(1355,8855455092055700259016),(1356,12415565848),(1357,257520848017045989605989679112),(1358,86321931657350),(1359,1157541660923166784),(1360,38388006873149807692054560),(1361,2531625),(1362,7969822190145161576581),(1363,257511175429753319072771342344),(1364,851279296895164548),(1365,124259109773476),(1366,77378373754333815486283921),(1367,83023128215684),(1368,85767611424789),(1369,1144052860663316655),(1370,9298023808193998979227),(1371,1585320401457348673),(1372,3449175),(1373,4686035992509906690070),(1374,314473646385412919117069566022),(1375,1441221704109391904),(1376,1441221706257014832),(1377,3449161),(1378,257520848090887012944982867976),(1379,257520848017045989606123896840),(1380,257520848090832965900962103304),(1381,9445881522749001547998),(1382,900803498021822473),(1383,106113677860892),(1384,567611759686241274672854494478475385257990),(1385,1747442840008957956),(1386,1135039062660972740),(1387,76171182140342292813521032),(1388,3449129),(1389,13614165527149926449160),(1390,1878069772278267964),(1391,1589839396126556220),(1392,37783433305410893599178784),(1393,9371594577066536345673),(1394,12618144956902162448454),(1395,38386973855493776128655380),(1396,2793801),(1397,12544348967910376710164),(1398,905316444572688532),(1399,139103389196452),(1400,2531609),(1401,77380661164111953577377937),(1402,38387896215219308503482400),(1403,38386973832971928358617110),(1404,109413085282471),(1405,1724931989905834064),(1406,7084252354570109820981),(1407,140204578291884),(1408,99136086640974748803473425),(1409,3514711),(1410,1540340480477945881),(1411,3320765255824928448516),(1412,38388006841633956014825492),(1413,14093884496544566927454),(1414,12544348966810663755796),(1415,9335160511064878760114),(1416,12544222866021097578525),(1417,2878034374362090676251),(1418,4612235510912603635741),(1419,15167946821),(1420,139104127500494),(1421,1711437685778513980),(1422,37782916796576829731733536),(1423,29319919527907518889558048),(1424,37783433305411993916112928),(1425,12987016787981905764384),(1426,1535780805556273184),(1427,37783433354950489835978772),(1428,314474553079809160784370073648),(1429,15384967400829044949012),(1430,38386973855493775927328800),(1431,314470925933343368481358725158),(1432,135256105296056),(1433,132506655137976),(1434,9445881522749001547966),(1435,37783433354935644885319712),(1436,15503769766),(1437,17181630677),(1438,37783433354935644281241632),(1439,12581147876616525348872),(1440,1860039978257006617),(1441,123709488111800),(1442,1139532216055480524),(1443,1441221704109490208),(1444,10330505461644010881029),(1445,9076811514592278274246),(1446,14020088513050473668653),(1447,3800466176181677662233),(1448,99136086609449551411879944),(1449,279803768023161519357078847496),(1450,3468402264857574031380),(1451,29319919505397767626555417),(1452,12987016787982039646225),(1453,17181761720),(1454,810733700538114069),(1455,37782326446705681365180436),(1456,68310359903299754909147156),(1457,1261090910939324436),(1458,114860497212360430753120276),(1459,11400650838089163833364),(1460,9408979023553500029150),(1461,4612100396326377136148),(1462,15839543365),(1463,314470925933311840535187865622),(1464,227806659853984634505198206984),(1465,99136086609449551411879961),(1466,1139528917520490680),(1467,135254226051256),(1468,1153054011731345489),(1469,12416524340),(1470,14020088513049064480837),(1471,4132561614353581309996),(1472,98961750958101),(1473,4612100396326712680473),(1474,77379554359465331444269213),(1475,846777897163325574),(1476,1067469673342738564),(1477,1067469673342738569),(1478,1261061223655571464),(1479,4612194975767178092576),(1480,17248952384),(1481,1711436584052219964),(1482,15385147558010427047996),(1483,3023201),(1484,279807093712985204193264795680),(1485,2109568691251538281200733216997384),(1486,13023869734385554604100),(1487,141295700902000),(1488,1144046262788087982),(1489,106390158035979087915786269),(1490,66497856833789775383339156),(1491,38387490413869084560539692),(1492,12654934849062871531528),(1493,900799097895395409),(1494,27808430166941764950343700),(1495,257517220870620737397615394824),(1496,15200626083974682902576),(1497,3579051200253008257049),(1498,15385647531236814135378),(1499,17249050688),(1500,7748766872050630666602952947974206),(1501,12618144956902162473030),(1502,17249050750),(1503,2629913),(1504,15503917240),(1505,9445818464106471563440),(1506,85768417288277),(1507,140204712763580),(1508,1153060609606951100),(1509,8855473099851636269140),(1510,1035945576267300947),(1511,1108012517093875847),(1512,7969952822025031950489),(1513,314474553079782138636850036784),(1514,1022420481855627428),(1515,99136086640974748669059080),(1516,1022418282630906004),(1517,77380661420849018577494191),(1518,1040455773837779079),(1519,9298023808193663434908),(1520,38387453479834795660148768),(1521,2576145825245948775514051426254880),(1522,8523368653936024158343),(1523,14362534021),(1524,2576145825245948775514051426197536),(1525,1080943079768596521),(1526,4686035992510108016669),(1527,8855121781692070961176),(1528,9408947495607329104049),(1529,8855391997672062066729),(1530,8892344072204908544136),(1531,38388006850642804537008153),(1532,954848893111279751),(1533,139101174472878),(1534,12544348966810663952413),(1535,135255904018630),(1536,8855301925678172479529),(1537,1720444885033402430),(1538,140752589496504),(1539,1720444885033214017),(1540,138548934615101),(1541,309519165997544756919897989124),(1542,959382182840967316),(1543,9445872506202152796324),(1544,15975348768584749056008),(1545,31131979875570177766735876),(1546,9445881522749001416894),(1547,10330320812410021150725),(1548,1585320401323122720),(1549,7822306782151550607506),(1550,9445881521099733065823),(1551,11806425149670160670752),(1552,462838519469914276700740816795513250979861),(1553,9798975495),(1554,106113676836880),(1555,4575283472122610548780),(1556,38388006895683750760792096),(1557,4685909893919564873760),(1558,9335025395928627847325),(1559,12987079838376621940768),(1560,633902378470248625024578281678),(1561,1585320401255964704),(1562,1261054627055607827),(1563,314466089898014508338383159316),(1564,1148540514956067020),(1565,905316443633033348),(1566,9408812373322977894601),(1567,9335025395928628043977),(1568,1139543211976859805),(1569,7464560636522284730386103480942672),(1570,12987016787981905797152),(1571,14647975849153043628057),(1572,10330505466592283009046),(1573,14130629332913497522198),(1574,12987070831176964505632),(1575,1711436584052023325),(1576,1720444884831576111),(1577,9408979023553701462238),(1578,9408979020803647135934),(1579,114859759342597481028755488),(1580,1711436584052072507),(1581,10330559509787811454981),(1582,886471457437845056170932953120),(1583,869298644079050780),(1584,14610258205025279508553),(1585,141295566585920),(1586,77380587498732848476881044),(1587,7748194933777994114737284432904236),(1588,130857387614409),(1589,99135754491495030974652441),(1590,115465402853049207104331808),(1591,11806488233050628382752),(1592,1441220604597854240),(1593,115465402853036562720612384),(1594,999917878962077719),(1595,972895727079120967),(1596,106114751266832),(1597,1441187618108071968),(1598,77380661434359820882550991),(1599,1819489987478298665),(1600,257520848090832965900827885576),(1601,257511175503540295367743766536),(1602,972894630990749843),(1603,2023550),(1604,108202698242201285109817351),(1605,19647332235236435579551764),(1606,1445673074249859080),(1607,1589840494832894014),(1608,15975263196342934249477),(1609,9335115471767049961629),(1610,1860056473280430142),(1611,1720506457818873950),(1612,9445602261634254364733),(1613,132505782591689),(1614,1153060609002537147),(1615,1144052852139499615),(1616,77380587633869974691815598),(1617,12101951378659562012680),(1618,38388006895683750760775712),(1619,4686035998008135876640),(1620,1824027674583752780),(1621,38386973868998523199995908),(1622,120960709206164),(1623,140203907539157),(1624,29319919527907518755242016),(1625,140204713017532),(1626,12987070831177568526368),(1627,132504104681649),(1628,1265564827913945120),(1629,29319919473846178935898120),(1630,138544975421525),(1631,7121271974300132548756),(1632,981902929958609095),(1633,968391031363379333),(1634,9076838540037124849798),(1635,1589821251701473300),(1636,8228220748206916026504),(1637,972891882211819653),(1638,7969952822025031950483),(1639,1589821251701587988),(1640,29319919527918515347783700),(1641,633902378359595187678180262094),(1642,8523395679932774531204),(1643,1720444885033402462),(1644,572017632325673008),(1645,17114734808),(1646,9224480046622755741874),(1647,1144046262788169902),(1648,9076798002144061571143),(1649,1585320400517718048),(1650,1148538315999994054),(1651,140203706343650),(1652,14020088513050138124341),(1653,1076486768202145926),(1654,140751918268569),(1655,12987016787982040137801),(1656,132505648242872),(1657,140751784190136),(1658,12986944728737324933137),(1659,77379554490087314904653984),(1660,1139545960756215992),(1661,140202833805496),(1662,1035950524204638342),(1663,905307647540011140),(1664,9335178533710866424028),(1665,15680241429891131244592),(1666,140202833543321),(1667,1540298698834763798),(1668,1589822351347433494),(1669,29319919527919614859411478),(1670,4686035996358868451388),(1671,37782510954696409440813088),(1672,37782510954692559136620573),(1673,1139545960152047769),(1674,8486475169636828758163),(1675,13208377720165357969481),(1676,14093884491596093440062),(1677,14093884491596093464641),(1678,279807698175895011507852148768),(1679,1076477972109123718),(1680,65289927187891973176492167),(1681,139102718009528),(1682,7969822190145161560199),(1683,309514329740872988338164072470),(1684,882806694182420628),(1685,16577495204),(1686,68623971428218807656865558221071826988),(1687,132506319233197),(1688,1153060607123431581),(1689,626464158657640977000998150292),(1690,29319661241973536102719517),(1691,707149264137109638),(1692,15839584420),(1693,9445818464103182475345),(1694,1837521980522930254),(1695,15839584452),(1696,15503040581),(1697,9076770979996407218326),(1698,4612122917624860639254),(1699,1013430876733251732),(1700,120960574890132),(1701,139104731668664),(1702,1148557007496159389),(1703,15973802081),(1704,14093884491595489370191),(1705,1842020078028251140),(1706,990910679573217349),(1707,120960709206217),(1708,14430052536),(1709,140204712902846),(1710,1013430876733325513),(1711,1013430876867567764),(1712,9445818463006959935664),(1713,37783101264009320020279328),(1714,77380144799411771631280288),(1715,1126035162276708530),(1716,8302034753247350628512),(1717,990910679573217413),(1718,12986944727638283100185),(1719,13023838211936606199833),(1720,15503056993),(1721,1535760461839351828),(1722,77380144799411771899830473),(1723,8117540287063193264261),(1724,846777897163497620),(1725,846776247090618516),(1726,11363577191111095369757),(1727,3579082729299630407712),(1728,8523368657784919343254),(1729,1017921280006226052),(1730,9445872513898734166173),(1731,1080973868241920017),(1732,9335178530960543547549),(1733,140204712665261),(1734,129756667912356),(1735,135253420482713),(1736,15975389310328519335968),(1737,77379554490087314904318097),(1738,26297162157915840696205332),(1739,9076770979996205965462),(1740,122060220833942),(1741,8117414155483744403489),(1742,869298094323679380),(1743,140751918342297),(1744,17181761752),(1745,9445872500154570547348),(1746,1585320401457348633),(1747,15101075609),(1748,8302007727800557535380),(1749,9076798002144061571207),(1750,122060220833927),(1751,139104396001444),(1752,8744680027829260558468),(1753,1062973769558466741),(1754,17181638867),(1755,10330505461644010897425),(1756,77380661420845722727334094),(1757,1139528917520589001),(1758,12987016787982039588881),(1759,9335025395928627650713),(1760,1139528917520195737),(1761,8892303534860459868296),(1762,1153060607593439420),(1763,1130525566757953671),(1764,1441221704109490201),(1765,1153060609606951005),(1766,77380661308244735987212496),(1767,990910679572709523),(1768,138554573168781),(1769,972894630990479507),(1770,15503753380),(1771,1139534415481462938),(1772,25692699239116721896177684),(1773,972894631460675782),(1774,1153060608667254995),(1775,9445872495206566863053),(1776,111225344864159680946511889),(1777,1135039063399170237),(1778,9076798003793396162695),(1779,137454457340082),(1780,2695489),(1781,140751918407864),(1782,111225344864159681416273961),(1783,140751985451161),(1784,15680241429891399680048),(1785,11363757335096190189604),(1786,77682818980672948216963241),(1787,38387453493361538668937248),(1788,990910129816969369),(1789,140753998717109),(1790,1535760461839237140),(1791,1153054011597381808),(1792,1585389670891126816),(1793,1085485721992159433),(1794,9445818463005751771311),(1795,11806353092076257116189),(1796,1585320401323089945),(1797,8117436686676624883865),(1798,8523224517304988532871),(1799,10921224649951651635208),(1800,9076798003793396162710),(1801,15839420612),(1802,950367285595668612),(1803,8892344072204908527752),(1804,117111478493331),(1805,65289410679057909309161607),(1806,1540300897388216390),(1807,1139543211977179324),(1808,140204713058524),(1809,140204712853688),(1810,1153056758832758937),(1811,9335065929974743187652),(1812,14093884496544365551703),(1813,1860056473280372801),(1814,1153060607526084765),(1815,810740302977540228),(1816,1017932827092877461),(1817,96718677692073663508422681),(1818,1144046262788145329),(1819,846779546632364201),(1820,633901773564598946092073427101),(1821,127007083397273),(1822,140203907670214),(1823,140753998979285),(1824,38388006945224996063715360),(1825,8707881120222623891621),(1826,1062973769558425768),(1827,1139543211641307304),(1828,38388006954232195318456352),(1829,9335137998564367016093),(1830,1842018980395655174),(1831,15385147560759206117436),(1832,1013429776953229513),(1833,123709689569481),(1834,9445872513898734149806),(1835,76473413523137769741950997),(1836,14020088513049064284205),(1837,12027736547755672788998),(1838,37783433305411992103944221),(1839,279805884528888644087987830792),(1840,1441187619047702557),(1841,10330361346455935025169),(1842,7822338331541218173093),(1843,139103388999853),(1844,1585355586030764112),(1845,118211795820692),(1846,1148557009375518910),(1847,140751918243993),(1848,68310360011387797246804053),(1849,17114603704),(1850,14093884498193632993367),(1851,17114341557),(1852,12987070831176628568093),(1853,12544348973408069525524),(1854,106115422920873),(1855,609136323133382041686701817990),(1856,1932097572630618137),(1857,140204243091649),(1858,17114529985),(1859,140202028376257),(1860,140203907670242),(1861,140752589357209),(1862,1139548160853287132),(1863,12987016787981436035104),(1864,1148557009979580604),(1865,9445872513899069669533),(1866,1062976520485282005),(1867,9445746396616225054880),(1868,17181376638),(1869,4612122914324513988628),(1870,77380661308244735987212448),(1871,954875284611965093),(1872,1139534415078768841),(1873,1139534415213011092),(1874,140203907670200),(1875,77380144857966263435600069),(1876,1153060606586691772),(1877,995412079304810661),(1878,8707881137816957681861),(1879,9335137993066272063672),(1880,12618036865012607426579),(1881,28412966877236173258014740),(1882,77380144799411771899814089),(1883,12617996332616565071891),(1884,255042852133805447216663412740),(1885,465523393665058907057361380230751223595012),(1886,12618036865013211799574),(1887,15385147574503101579341),(1888,65289927187903518518485139),(1889,7859141737248514539653),(1890,1148557009711120606),(1891,7464233777429770646554098381996108),(1892,314473646385412920766806753312),(1893,14020088513049064382509),(1894,999917878961578119),(1895,1720444884026613847),(1896,1540281106178916377),(1897,11363577188362718978073),(1898,1153060609606779053),(1899,1585320401457225760),(1900,139104395919575),(1901,240187571441019956135555612716),(1902,119311306506264),(1903,2023526),(1904,14497022054),(1905,1157541660789178452),(1906,1080990362929848399),(1907,140204713033950),(1908,191870819483724),(1909,307037240588872628475169177628),(1910,130856782905468),(1911,1139545960756207800),(1912,111225344864159682557190192),(1913,29319808824936074953621524),(1914,65288783422205408773849223),(1915,16576921702),(1916,99135754568063921825587268),(1917,122610379243724),(1918,140204712665279),(1919,1153060609002700976),(1920,954848886466486293),(1921,562997787881807901),(1922,8744747577974843482260),(1923,3468379745758583398420),(1924,864795044384989340),(1925,1787942797505085444),(1926,1783478785128718412),(1927,8744770122914773704864),(1928,222854899623056136557652131844),(1929,12987070831177568526401),(1930,1540300897388216345),(1931,963883583378350217),(1932,7969822190145161552008),(1933,14093884498193834369086),(1934,7748194943148349920961368431214636),(1935,1261021641035620360),(1936,10330559516384411435016),(1937,1950072384023330824),(1938,309519165997544756920166334510),(1939,108202919607636519171989555),(1940,99135754595085519656919108),(1941,1950128464149880880),(1942,1013429226996031622),(1943,9335065929974877429893),(1944,1062973769289965737),(1945,846777897163456659),(1946,3468379745758583627801),(1947,1842007985816510510),(1948,124826276812127629019258942),(1949,4685981958111477899312),(1950,4612122914324849532953),(1951,309512213530320782689804173358),(1952,11806353092076257017881),(1953,1711436585126027349),(1954,10330568534581466963993),(1955,3468379737512246190088),(1956,1112492474403037348),(1957,89464347903039054343864345),(1958,279808000370424894123485380652),(1959,39216810014699996497248263306478264402),(1960,279801652587471656092023791662),(1961,572025878662881333),(1962,15237474523479968129046),(1963,7261360160768925103059408655532036),(1964,1387199398966370324),(1965,886468435344661454830715985993),(1966,314474552969101674194794111049),(1967,2576175538829796645145559643267089),(1968,38387896287281850679427097),(1969,12987079838376689066064),(1970,106390158108042179981795401),(1971,15384967400829514850329),(1972,65289853441461269392728214),(1973,38388006967746290788991008),(1974,19647258394216945212882952),(1975,314473646385417427664969064521),(1976,314474553079777614144354091056),(1977,38388006967746290789089328),(1978,828759099801133065),(1979,222852783928994738480156295172),(1980,7748194942240954539450896461807660),(1981,14093884496543895789647),(1982,200664764760108),(1983,59485062437019034444343754795411193860),(1984,99135754491495030840434713),(1985,11806425149670295044137),(1986,123323420671532149682978848),(1987,1711436585125765173),(1988,14093884498193834369118),(1989,123323420617480157860151328),(1990,1819524072808636460),(1991,13208422760010325221414),(1992,15053052124237442752593),(1993,7969898772228406386757),(1994,111225344837124888237309997),(1995,130881604994736979389620253),(1996,14647097629632178044934),(1997,10920940892388331790341),(1998,11363487112520941248532),(1999,1720444882952626235),(2000,12986944728737727963168),(2001,139100905013276),(2002,1783487578738401321),(2003,1639378441399410732),(2004,1783494178157273166),(2005,139103322218524),(2006,139103052759068),(2007,217707664891948),(2008,841824919413315696059228405764)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2598599,get4 s2598599 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2598599 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xce47d9cbc91205 0x3ede16e82d89f6b 0x1d641828f59181d 0x14c2607c62f1c3e) (w 0x1082298c3950772 0xbc01b4e1f8dda 0x38ba01bc11109d2 0x304c3044e2f8042)) (q (w 0x1aac15682ab1eb3 0x70c18e82c29f73 0xee402783f0863b 0x3ef635b85f89f77) (w 0x3efe365866716d1 0x17427e0c63d03b1 0x15dc21041a18342 0x25927e2c5671f87))) (q (q (w 0x2e044524fc7866a 0x72c31985fa9703 0x3f2e27089929f93 0x7827e6c0cb1149) (w 0xc543824327864e 0x3f4601784e89f9f 0x224a7e9c6a70575 0xc443e14fd580e6)) (q (w 0x3f4c3804fd7860e 0x19947e18e549fa7 0x1b2c5b48c150cce 0x23c27e1c7430dd6) (w 0x228a7ecc8b30196 0x228e5ae889f01a2 0x37525aec59911fd 0xa4c1114fdb839e)))) (q (q (q (w 0xd146bc4293850e 0x3f760858b549af3 0x6b42e7847f1121 0x5c7d84fdf830a) (w 0x3f8e23f888e9fc3 0x1c6a5acc1ab16b1 0x2ac44524fe5847a 0x34a60e78d289fcf)) (q (w 0x22227f4c4370819 0xb0a444c1b10376 0x154c4674fe19fc2 0x3fb632586889fd7) (w 0x106271cc62f1c71 0x30bc76b8d53088e 0x165c08e80c90b9e 0x3fbe08588a8888f))) (q (q (w 0x73c73e8a01042d 0x3c461cb8f109cfb 0x3fc605d80c90ee9 0x3f9a7f9c64f0e41) (w 0x193c3414d799af2 0x34c3b68fa89feb 0x3fde26284c1017e 0x2ea61db8ba909c9)) (q (w 0x240a77acef50015 0x23dc4828c6314ce 0x318e241867094cf 0x2ff42ae83210e05) (w 0x39fe73f86188e07 0x5127fcc5210db5 0x1a227fdc1b10a4a 0x40c55d4ffd972e))))) (q (q (q (q (w 0x4343b94fff894a 0x257c22384e4a003 0x111e2528b0313be 0x2aea192c2330649) (w 0x10ac2b050038216 0x2e8c2a98ccea00b 0x3c442624ccf894a 0x272639f89c8a00f)) (q (w 0x301a749c7551d25 0x17cc5b04a8d951a 0x402e30590098d46 0x38264eb88311c11) (w 0x1fe2806c5510986 0x197430a500f8396 0x404e2498420a023 0x40562cc81991a15))) (q (q (w 0x17c27c9c3b11f25 0x18c00550178936 0x406e0c98d0aa033 0xb442ff82b11835) (w 0x189418282d917aa 0x17fe25e8b270e02 0x88a60dc63d0445 0xd0c71b8bd50ff2)) (q (w 0x38de109821704b6 0x46280ec1cf00f2 0x6c47fd82d51a4a 0x1b7280fc52501ca) (w 0x199c67350218ebe 0x40660369018a047 0x15441c9862504c5 0xc1447f85fd0bf6)))) (q (q (q (w 0x73c6bd901f17b2 0x98e07284a509c2 0x1b5c1a687610c85 0x1ad415782430876) (w 0x2f6416a85fd0bf6 0x402a6bdc1cf1af6 0x84c48081db076e 0x203c031883d1c1a)) (q (w 0x2d40748b0d0016 0x73c30d855d1af6 0x402e25288f9117a 0x402a80fcb890bf5) (w 0xd0416c426384c6 0x1ac43bb500b81ca 0x149409f90258dba 0x182c2f98776827f))) (q (q (w 0x203c362883d0dae 0x154c57384c3129e 0x251c1db813f1282 0x2d4074800b1c1a) (w 0x96c80588cd1af6 0x406410b821303b6 0x98c49181cf0c36 0x149c812413f894a)) (q (w 0x4fe09f8d8f00f2 0x218a131c52519f1 0x27647b2460b8fce 0x2f6438785fa9af7) (w 0x73c71b4e0d85b2 0x4fc30d90191c6f 0x24043238f5c827f 0x241447c88ff1206)))))) (q (q (q (q (q (w 0x3c8e79188248c37 0x17ea7aec7530db9 0x3f6c5ad87771716 0x190a5c5c1cf0bea) (w 0x1ad4121843b1662 0xb5416c85fd0bf6 0x2e22805c1cf17b2 0x2e262fe85fb004e)) (q (w 0xac2628eb11e21 0x211400589d71606 0x168440d80dd107e 0x3dbc45e86070b4e) (w 0x240c3708b090c8e 0x2d42528905120e 0xc1447c88a51202 0x1afc2f98bd51662))) (q (q (w 0x39cc8058b890d62 0x206e25e8b8b039e 0x1ac435a8b8905a9 0x14a43aa881a908b) (w 0x73c42286db148a 0x206e09f84e1097a 0x2cc6362873f1489 0x2684568835712b9)) (q (w 0x20bc08681070616 0x32d46858b211062 0x1b842a884a50352 0xabc4fd4ad18b2e) (w 0xf924fdc2d305b2 0x2e2e2ca8471077a 0x2522805c5511759 0x378a80cc9110e96)))) (q (q (q (w 0x17f4812c5fb073e 0x3fe447686b11e92 0x10143bb4ff9839e 0x73c6948bd90eef) (w 0x3f6a694ca450db6 0x3c92813c5f50eee 0x1ad46944f258c4e 0x1822694c1cf05aa)) (q (w 0xc140ed87050cea 0x223c03b82910426 0x409c2e8890108fe 0x240c41e883110ea) (w 0x203c4eb8a3f0db6 0x402426186c50c2e 0x2b442a889071d32 0x6a405a84a5120a))) (q (q (w 0x73c7fc8d2911fe 0x3742ff4291914a 0x28fc00586e110ea 0x130c0338071116e) (w 0x229c2a88e7d1cee 0x3fe40e788b5115e 0x30ea2ffcd29016a 0x233473e895b142a)) (q (w 0x15442a9891518be 0x20c40d38cb492b7 0x241c4eb888f0b2e 0x39f473b84c300ee) (w 0x2d4252890511ee 0x3fe469488ff12b6 0x4fc25282910bfe 0x1d5460242919036))))) (q (q (q (q (w 0x20e641c800a8bff 0x37600580dd1179 0x132404180810ecd 0x4343cf89d702ca) (w 0x2e8c685883b1062 0x1294483888f0b2e 0xb4418285530352 0x57c07c809d0562)) (q (w 0x20605a84bd01ba 0x23dc00583391e65 0x229447f88390102 0x19c03880770bfe) (w 0x73c1488e371662 0x20609f881b07b6 0xdca041c5ff1ff1 0x166480d409d8c16))) (q (q (w 0x3e63aa8e8a81bb 0x4fe22987f51df1 0x2a040c08111c9 0x202148c06f1e32) (w 0x1d2436a408185c6 0x2b5240dc6c50bff 0x1fec1f94839875e 0x20604088e492b7)) (q (w 0x1e32568c5252041 0x21145224b319eaa 0x1abc5e44ba3839e 0x18c41cf86009877) (w 0x34a6299858698bf 0x39f649f8d051299 0x1b725d1c2e31745 0x25548084f338a4e)))) (q (q (q (w 0x1adc3778f558446 0x40261e384209ff3 0x404635084030bf1 0x3fd280dc191024d) (w 0xec42724ff584e2 0x104c22d83d8a04f 0x354c20c5029881e 0x116022800aa057)) (q (w 0x40b60e883a50c01 0x216a817c98f0579 0x28fc1f049d393a6 0x1f243e889770f2a) (w 0x40c67ff890687c3 0x6c406b80e31de9 0x1b8447388bd1ff6 0x35e040852505d6))) (q (q (w 0x129406b90031149 0x24143a49031120e 0x38e2cc8ab681af 0x333a473caf1024d) (w 0x25e44af4ab781a2 0x1db469e8f0d1df2 0x153c05f80d31c9a 0xedc2528a8c999f)) (q (w 0x25e64bc83ea951b 0x7c206bc0d711fd 0x3d4c4834ef584b6 0x40c61db8a909ff7) (w 0x43c37185311c9d 0x405459089db1062 0x23e42cc81991e26 0x363c2a88315094a))))))) (q (q (q (q (q (q (w 0x22940408ffb0d8a 0x35e04080d71e7a 0x24126c7c5991e0d 0x1d8c47b40d781ae) (w 0x2842819c0d711fe 0xd6c1ae90358c9a 0x220c32a873b0e3e 0x2c0c2ad854d12f6)) (q (w 0x16ac4af8b55103a 0x284281bc6e10196 0x40da81cc55b0a9a 0x3df431550378216) (w 0x35e06b88f69efb 0x29fe23c8a7f12a1 0x1b8473a86750df9 0x5045768fd4a077))) (q (q (w 0xf0632683c08283 0x4445968e491d92 0x2bb40a08d87032e 0x65e3708551094a) (w 0x1b8473a8675164d 0x249233ac551094a 0x2bb44bd88832076 0x2074581818508f2)) (q (w 0x257c68589cb016a 0x15442528fcb16aa 0x240c4528fd58206 0x40cc06b874b0ec2) (w 0x40f63a58fcaa077 0x61423c847f0281 0x2d5468589cb016a 0x39d20a0c551094a)))) (q (q (q (w 0x20bc6a789a10c8a 0x17041ed8f650c36 0x19d42e349cb8aa2 0x203c4eb89a11062) (w 0x19d62a884a50986 0x3440698acf032d 0x272c33a80b5017e 0x1a020a0c2e70282)) (q (w 0x50448341979a82 0x1d843a58081207a 0x40ec452903301ae 0x241406b87611206) (w 0x2544351845881af 0x165c22ccf6f076e 0x165c33a49cb8c8e 0x69c23f85d08ceb))) (q (q (w 0x32c252900c959f 0x154c0ce8b249a83 0x35044824b119622 0x35e819808101ae) (w 0x13941d985311fed 0x21fc2a689d71572 0x2694087811110fa 0x2aee55d8c070b56)) (q (w 0x3eba592c491075d 0x9fc7b64ff78eda 0x263a806c1a500b2 0x25dc50882bd0b52) (w 0xd441aa8277144e 0x322c17c878f0f1a 0x40ce0858191024e 0x40ee5c1855b0a9a))))) (q (q (q (q (w 0x276626189d90b8d 0x1bf42e386451a75 0x34ee37085971cea 0x400a81ec2eb15a1) (w 0x229447b903f894a 0x38f2820d03d120e 0x3af427489010762 0x35962908d649c7b)) (q (w 0x38f2821d03d1149 0x644093878d12ee 0x38f606584a50216 0x23e4783858d1ac9) (w 0x410c47b8e3d0196 0x411606b80812082 0x179c15e858d131d 0x1e342a28a2712ee))) (q (q (w 0x411e0938bad0f1e 0x23e40858521092a 0xc5471e80cb094a 0x410c47b80d70102) (w 0x241482281852082 0x41061758e8a9c7b 0x240a822c8a501ae 0x20418a80cb2076)) (q (w 0x24148228e3d11ee 0x40ee1758f329c7b 0x411617586c50dad 0x35c47f88a51ff6) (w 0x3cf447f50498102 0x38f404090492097 0x241a71ec90511ee 0x1b72824c9011d4a)))) (q (q (q (w 0x1b1c73f504d8a52 0x124235895a9cff 0x256e10a869f1042 0x250a821d04311fd) (w 0x34ea827c8b71b4e 0x2c0c4bd882f1106 0x240269dc81d12ee 0x165c252905192a2)) (q (w 0x23e481d88a4a0a7 0x2d6c69d905320ab 0x34ee14e82e70aa2 0x38f4829c2e71d31) (w 0x40ec45b505781ae 0x34ec82b5059924a 0x34ee71e80d72086 0x22941ed8da70c35))) (q (q (w 0x38f469d82e716b6 0x26f436e461b81ae 0x1b5c362904ea087 0xb9c06b90430c36) (w 0x3f540a0461b9c7a 0x240c45285970e3a 0x186c69d8e3d0102 0x3f562cc8a7e8283)) (q (w 0x1b5c3628ef7129a 0x38f417380d7094a 0x50430d85511a76 0x1b5c36290588c37) (w 0xb9c06b81410c36 0x256c54041419c7a 0x2e141c7826104ce 0x186e1db829d036e)))))) (q (q (q (q (q (w 0x22f42ae810b1381 0x20406589010c36 0x186c81b89028c37 0xf6c36e8b5b0a52) (w 0xb9c06b84e1097a 0x2040a0811b1c7a 0x23fc60288f88c37 0xb9c06b861b12b7)) (q (w 0x38f406b90531c7a 0x241404081411a82 0x5061df8eb881af 0x1c94226825918cd) (w 0x2c0c3d188830306 0x40544af8427104a 0x30ac2cb84a515ee 0xdb2226c3590332))) (q (q (w 0xc440e3461b8f02 0x3e2a540c2bd057e 0xc441b387c51de6 0x3f440944d3b894a) (w 0x3506086878f103a 0x38f626290050985 0xfc423a80532055 0x131440a87fb07d6)) (q (w 0x3ae608384a51e22 0x113601883110899 0x333c1fa802f07d5 0x1f743d08180805f) (w 0xd1c4fc47a182a6 0xd6468c4ccf8af6 0x2f8e13f8be29fa3 0xccc1a382931c09)))) (q (q (q (w 0x32741498dfe9c0b 0x3c1a149c62f1c0a 0x12442104dff8b56 0x275c7f08a529c0b) (w 0xdd43ef8fe1944e 0xe7c7de8712a02b 0x15146684fbd8c76 0x35c3aa88fea057)) (q (w 0x40dc39f8fcaa06f 0x113481b4fcb81ae 0x12fc017504f8102 0x2bb448484791eca) (w 0x229c48988bf1fbe 0x25dc3fd882f209e 0x1d4c3ab895f1042 0x2d47e5903701ae))) (q (q (w 0x1c9a017c08101a2 0xd6c76b8311174e 0x66401883591866 0x2c0c421882f1106) (w 0x3362393c82112ee 0x1dcc3e1864f04e2 0xc40888311060e 0x35c3a989031fbf)) (q (w 0x20406980bf206e 0x35c3ab88f7005e 0x1f146138ff4805f 0x215c2e78a4b08e2) (w 0xc1c2a78d2d105e 0xd647798c370622 0x20425281990062 0x3f2c81b80d70df2))))) (q (q (q (q (w 0x9fc7fe8b589feb 0x3fd44814b5988fe 0x23dc01780d70ea6 0x1cfc48380d70eae) (w 0x114c803402f81ae 0x173c418882f13ae 0x3fd62528ef308f2 0xbc06581a9104d)) (q (w 0x23dc04090371f96 0x240a017c0d70eae 0x23fc4528fcba07a 0x130423a8560a00f) (w 0x158640787f507d6 0x401a81bc5250bdd 0x116281ec0810196 0x2d6c48044598c8e))) (q (q (w 0x2e0482bc2eb209f 0xbc15b84a508b2 0x40f681e85ab0102 0x40f445282eb2085) (w 0x40f604080cb005e 0x24041db872712a1 0xbc1758b5b094a 0x229481e85ab0102)) (q (w 0x23e2393c0810196 0x1c9c017903da076 0x1c9e04080cb114a 0x272c2948da11161) (w 0x410e2e084e107b6 0x130c1c98545181d 0x303e51389d7098a 0x49c262819b2009)))) (q (q (q (w 0x209440e879713ae 0x41662528ebd1382 0x1eb40f086ab1501 0xfc402987730f4e) (w 0x20543e9883d0ff6 0x3c442628819101e 0x1c9c6ff900683c3 0x2fd41048dae9503)) (q (w 0xedc6e58ae6a00f 0x2d6c36b89010d5e 0x70438a4dcb9206 0x1abc358862f1b5e) (w 0x372c17585290daa 0x129427084bd1206 0x35c393802f0102 0x1c561ed8a810b82))) (q (q (w 0xa4c7de8e1f130d 0x151455b88f9117a 0x1c5482a81a919a2 0x2a042cb80d7005e) (w 0x240c25280810e4e 0x1c5682b88a48527 0x22941758e8b11fd 0x337c04c888e9503)) (q (w 0x19bc2348059030a 0x49c102820303ce 0x138c59c86130252 0x80e2fa86c70762) (w 0x35041018eb909d1 0x203c4eb879712ee 0x2d6c33984a51032 0xf841614203805e)))))))) (q (q (q (q (q (q (q (w 0x106418981c11aa6 0xe541cb90050bfa 0x80c26284c30726 0x1be425289010bea) (w 0x2a042d085a70e3a 0x35c01787270526 0x4340f042038102 0x80c1db9059020e)) (q (w 0x12942d385a11502 0x35c37c808103e6 0x1c520f0c727005e 0x12940f084591bfe) (w 0x7861498727005e 0xbc25e90572085 0x129414981e11396 0x41c0868ff48407))) (q (q (w 0x165c10181a91d66 0x786149872703c2 0x78482a87271bfd 0xbc82a41e1805e) (w 0x22941758d048407 0x3952149c90711fe 0x30543328fbf1f8a 0x23fc77689010dd6)) (q (w 0x163477b86f9120e 0x168c2d4905887c3 0x1be41f080cb0216 0x35c01781e10526) (w 0x42c80d40d78102 0xa4c06b8f3489c7 0x229206bc1e10102 0x1b52149c907208a)))) (q (q (q (w 0x14a4274c9070d8a 0x35c2e082930236 0xbc27084bd07b6 0x80e10180d783c2) (w 0xa4e47c86c50589 0x1c5a38ac90711fe 0x363c38a4727868e 0x20406b82030196)) (q (w 0x395206bc1e1005e 0x30547e18fbf0ace 0x2e5c2e741e18dd6 0x369c47f42038d02) (w 0x2e5e45288f71503 0x214445e89cb14cd 0x240437c84a5076e 0x26bc4528e9916b6))) (q (q (w 0x2040178b9703e6 0x2c42533c02f20aa 0x1b5a588c597094a 0x15145cbc7170d5e) (w 0x22f419f810b16aa 0x23dc2cb80cb1622 0x350671189069623 0x1f26e5cb111d31)) (q (w 0xb9c47b4c97992e 0x256a6e5cdcb1c3f 0x3dd45b74e8b805e 0x27540c38903024a) (w 0x20943cb8a011f46 0x20744eb84c30a8a 0x32c25283b709ca 0x15145cb810b065a))))) (q (q (q (q (w 0x139440e89d70986 0x16ac1db80cb094a 0x299c0408dcb1d16 0x413c74c88f7005e) (w 0x7044454125805e 0x49670f8124865b 0xe441c5825d1439 0x118422d85ec9117)) (q (w 0x1b1c29386d48bdb 0xf02533c90111f2 0xba482743c1806a 0x35ec2614b6f914a) (w 0x149c47c4b97894a 0x372e17486dd1af7 0x1b5c3578fa31f65 0x22f47d18e929c3f))) (q (q (w 0x387a745c6af11fe 0x372c1db89cb10a2 0x2dbc45282e9094a 0x214647b88a51502) (w 0x1b5a5b7c33f137d 0x16644a84e1f85d2 0x130c75cc80f12ee 0x22946438e1e9eeb)) (q (w 0x119c60a485190a2 0x1b0a7d9c6eb0e6a 0x14cc29a873705f6 0x1c5c31e84210446) (w 0x1b1437589f3178e 0x14d642888f685f7 0x2392428cdcb1149 0xce447249f393fe)))) (q (q (q (w 0x240c4e588fe9f7f 0x1b7429289071202 0x1abc17484a51792 0x22947df8e1f0d8e) (w 0x290229ac53510a2 0x23dc29a88a505d2 0x214668f8cc48a6b 0x3bc229acbb70a69)) (q (w 0x64c7594bb790ba 0xa5c3504d1f8216 0x17e42fd840309e6 0xa5e3ab862f0bea) (w 0x165c70fc0cb1a3d 0x69c7314fc38a6a 0x1d5c6fd88e49cc7 0xa5a80dcfc3200b))) (q (q (w 0x15dc74f4297856e 0x18bc7238d3f0bf6 0xa5c29485f52087 0xadc08d84e1097a) (w 0x257a14bc7570daa 0x76c59c50459e46 0x13940fc90578762 0x1f243e789770f6e)) (q (w 0x7f43d58fa483f3 0x191434247838f06 0x1db430986251f4a 0xe5c1d883dd0e36) (w 0x266426284e50a8a 0x10044eb897710c6 0xc143c187b30f62 0x7e447082c30556)))))) (q (q (q (q (q (w 0x4342fa8603094a 0x32c02e9045020e 0x33144bb90268d0b 0xebc2628005101e) (w 0x7042fe8aef0726 0x148447c89030d0a 0x129425e85f511fe 0x1d5c36a82970196)) (q (w 0x223a14bc8d30b56 0xaac7d24685892e 0x10043e981fd11c2 0x23fc3ab82c48f9f) (w 0x181c2f985fca04f 0x240c3e786470382 0x41c60788430eda 0x20841c98397021a))) (q (q (w 0x2ea48228825103a 0xedc06584a509ca 0x3af23e7c8f900ba 0x16847884ba99e46) (w 0x41c5d787cf0b4e 0xedc02e8ba9021a 0x23fc813890111f2 0x234c14b80cb094a)) (q (w 0x14d4092901b200a 0x17ec19e84f2824b 0xa5e3178bc90bf2 0xce46ce80b51a3d) (w 0x14d42cb86b511ca 0x3aca3e7cfc3024a 0x42c2d58c0f830e 0x3f0e0c285ee9e47)))) (q (q (q (w 0x3a2c791c0c51e45 0x4963e781250a6a 0x32c3e7c5991a3d 0x3a2e18e880a9a3f) (w 0x108280dcd1f0a69 0x1d5c6fd50279f66 0x30547d98efaa0b3 0x2f1c4df8d8b12ca)) (q (w 0x3efc3ab905911ea 0x1f3a77dd01b024a 0x23d419c8d9d016a 0x3bec35a86c51a3e) (w 0x2ea247ac1250a6a 0x159c8134ba98216 0x2f1c4df88ff12ca 0x42c6074efb8eae))) (q (q (w 0xddc7d18c150b1a 0x1745d443778eae 0x3bec1bb86d69753 0x14d406589071b16) (w 0xdde47a81250eae 0x401229ac2df11c9 0x4960928c8706ee 0xbea1bbc63b0e25)) (q (w 0x353c3328667068e 0x49447b42fb8bea 0x12c23880b6824b 0x342c2e78e8f185e) (w 0x1e5c06484a50256 0x257c4bb882f104a 0xba445240b78b2e 0x88a47ac7570dae))))) (q (q (q (q (w 0x347c47a4c0f8cd2 0x23e247ac8f7200a 0x240a617c8ff0a42 0x17d447c86232086) (w 0x12f447f89010a42 0xb9c6fd86d511a6 0x49447a89b30dae 0x234c3108c2e990f)) (q (w 0x1b5c17386d5190e 0x23dc09288f51366 0x228429388d691eb 0x187c14b88b2990f) (w 0xb7c17382e9135e 0x26be3ab86b10d5e 0x17ec19e833909e5 0x22cc3178bc90bf2))) (q (q (w 0x13ce3ab86b10d5e 0x13cc2938eaf1241 0x1ac40f9861f0c42 0x237a279c7570dba) (w 0x321c293861d1d5e 0xa748084d1f9142 0x240a6c5c7570c5e 0x3abc82a8efb8c3a)) (q (w 0x13cc68f88a50a4e 0x12f476f89af0dba 0x1d5c47a86b1024a 0x1b14588890689e7) (w 0xa5e14b8902935f 0xb7c3ab86b10d5e 0x234c76f861f05ce 0xadc14b4b1185ce)))) (q (q (q (w 0x239214bc1f30eae 0x1abc30f82971f6a 0xa5e76f87570d62 0x1d5c36e8d8b1d5d) (w 0x18744d78c2e9a3f 0x12f44698d1f1206 0x2c4436e8edf0d62 0x23d427982970eae)) (q (w 0x283c47244f3824a 0x2c4414b84f311a6 0x23dc47a86b5024a 0xa5e3278a10824b) (w 0x13ce2fc8fc10bf9 0x23d61d281d70bf9 0x1a82021c0430c31 0x32dc1cf84210906))) (q (q (w 0x32da4d7c5f90dda 0x280410a4a0f993a 0x327435b89ae9403 0x18424d7c62f1792) (w 0x184677e8bfb0cce 0x3752588c6670c29 0x331265bc3a503a2 0x154c6684d1f8012)) (q (w 0x2bc657882c29b17 0x1b2c11189551621 0x2c461768b5a8d97 0x1bbc03e865d0445) (w 0x88a76fc6370d6e 0xa345164fb58c6e 0x2b0412c87a0945b 0x31fc3e1879919b2))))))) (q (q (q (q (q (q (w 0x30ac08887730006 0x6642268311060e 0x2adc2cb83590062 0x1a62001c0bf01a6) (w 0x256415f425984b6 0x32c0d48cd08f33 0x96613282588f43 0x1a827e0c9f712b1)) (q (w 0x17ec2019011846a 0x3ab42fa8d3f133e 0x100e2fa8d3f1b42 0x1abc3588e451791) (w 0x231a722c7530c5e 0x35ec1764ead8336 0x1b546a5812506ca 0x17ea80dc7531c8a))) (q (q (w 0xc2808c99f2022 0x8d42fd5027860a 0x6646685043933e 0xaac7bf505b8a8a) (w 0x2e9a7bfc6ab055a 0x4176391871f06a6 0x1a8c3748ba70c0d 0x210c4418f9d20ba)) (q (w 0x2c0c2a785470fa6 0x417e57388251042 0x17e42fd8ea91d3d 0x18bc3a98bc90d6e) (w 0x3aa62528f749d3f 0x1984210845d0d2d 0xccc2c1856f10a6 0x18bc48388bd068e)))) (q (q (q (w 0x3443a9812506ca 0x4944808ea90062 0xf6c74f83050a8a 0x149447f4ea9897a) (w 0x4941b28ea905da 0x1b543178e470806 0x12f43a98e450dae 0x294a754d01b11ca)) (q (w 0x1fec40e89d71842 0x151c6334c219042 0x165c5738f9d0a9e 0xaf43538f7a9eeb) (w 0x3e744054f759eea 0x41861db8e1ca037 0x3ec2122c24502e1 0x21f43cb89d718b6))) (q (q (w 0x1b7c64b4fb1910a 0x25dc01b4c978d6e 0x2cd2831ce4d0802 0x1b1c162466d8cda) (w 0xc4469687dca0cb 0x165c0188ac106b2 0x1ecc40e80369a5b 0x40d63279034806f)) (q (w 0x149c49f87cf1165 0x253436286d5058a 0x91c50847cf9242 0x18f42108223088a) (w 0x1c5c38d86ed0dde 0x40541828311060e 0x494252810d020e 0x3ef67de8eb320cf))))) (q (q (q (q (w 0xc1431d906705f1 0x249437587170e26 0x1e842a2854f1f7a 0x129409281a91de6) (w 0x306e3778c1a9f7b 0x49413d85991f79 0x289c0b0901a9f7b 0x91c3ee87df12ee)) (q (w 0x227c182834706ea 0x33442a285530e2e 0x1b1436a85270332 0x9ec25289070dd6) (w 0x23e43e78fbd024a 0x29044a141618b32 0x4941b282ed180a 0x13a23e7c8f90236))) (q (q (w 0x3aa40b087cf137a 0x434083901482c3 0x5823e7c4a505f2 0x149c5c04161977a) (w 0x3ef647c86c50daa 0x405631d85830e25 0x17aa7decfbd120d 0x58280dce97089e)) (q (w 0x40ca0b0cbbd1f7a 0x15142a78717060a 0x6a4779873f0dd6 0x32c46f8125094a) (w 0x2ef42cc87a0977b 0x1b541628c8711b6 0x235c471873f0d8a 0x49475484a502c2)))) (q (q (q (w 0x325c82e894482c3 0xc1418887170dbe 0x319c7d08ae491af 0x9b4139881d1062) (w 0x3ec446b87cf1fc2 0x1e842a785451de6 0x3acc083810d094a 0x235e2cb81250352)) (q (w 0x1c8c77287bd1f19 0x6a47d88c970e3e 0xc1418887170dbe 0x434083827b0f9e) (w 0x235c77985450a9e 0x12940d487a11d66 0x22c23d0c1250b2e 0x1f3e32286471a9e))) (q (q (w 0x1294182905b0e2d 0x49401881250b2e 0x229429386d50d5e 0x1e8647c88d30f42) (w 0x235e086804b2089 0x2ef63578fad0e2d 0x2ef2633cdff0249 0x2ef609283050626)) (q (w 0x3f843ef886506d9 0x321e38e8125094a 0x187c0ef83bf1045 0x50a7d0c9011047) (w 0xdd400e80250206 0x1f7c69584f312be 0x1f24513839312ee 0x321c15682bd1bb2)))))) (q (q (q (q (q (w 0x1ac4481827b1f42 0x4941b282ed094a 0x1b546d08bbd0dba 0x319c4de85ab0f42) (w 0x234c75481610f42 0x1e863e78cd88287 0x1f3e46980030249 0x17c42358865140d)) (q (w 0x187c323857b0362 0x1c7447f8a67117a 0xd9436e82ed04f6 0x34448185ab024a) (w 0x1f3c4de88d30f9e 0x58475481430196 0x20d47d38df08287 0x3bcc66888491496))) (q (q (w 0xd9c3b887c51a76 0x165c37c84a506ae 0x1f3e09283070622 0x2f8443e85c50165) (w 0x187c3238d19140e 0x191466c40b384f6 0x2cc2e2c9011a9e 0x49413d8597094a)) (q (w 0x193469e8cd08167 0xd5c3e783670f8a 0x129418883070166 0xc4092827b0b2e) (w 0x3e2a059c1251206 0x2cc46943678f8a 0x1a0c2148c268167 0x2cc47f47cf9bda)))) (q (q (q (w 0xc46f40b38eaa 0x3f5c3278cd8977b 0x9ec05f80d30ee6 0x165c41185c4990f) (w 0x4942528c8704f6 0x1c9468c83c08b8b 0x25dc4d08ae512be 0x12942e2836d0fba)) (q (w 0x9ec2cb80bf01a6 0x353c48043c1824a 0xf022e2c6450c8e 0x234c092871d10ca) (w 0x23fc0598125177a 0x3aa40b081430eaa 0x173c6a98f908167 0x277c0938c5b0b96))) (q (q (w 0x50e3f087e50f22 0x78a0b0c04b0255 0x8b40fa81fd0c3e 0x1dcc1ab87ad1f1a) (w 0x43408f837306ea 0x32405b87e50f72 0x1be40d484470176 0x2de2cb812504f6)) (q (w 0x32ea059c0b311c9 0x21421e0c1a900ba 0x13141c984f3000a 0x19146f6885913ae) (w 0x138436385f51a9e 0x11e431183db094a 0x277c1f647b9824a 0x2146092882390c2))))) (q (q (q (q (w 0x209461387d31f39 0x2544324854f0a8e 0x49425286f914fe 0xd3c0cc89e492bf) (w 0x25246598b35060a 0x1894322895f1dee 0x1ee4428868b0d12 0x240c311847904f6)) (q (w 0x393469e47b9824a 0x214625f8fbb1df2 0x218456189df0b8e 0x353c3228ded10b6) (w 0x279609284790c46 0xedc4a884bf12f1 0x25e623c84a514fe 0x240c31189e51202))) (q (q (w 0x6a43be47b98f72 0x1ee62cc87b88efb 0x11e469a82fb1171 0xaac50842fb824a) (w 0xaf412382770c92 0xc141a3868b0d02 0x1c5c3e9885d0c4a 0x151c41288210e26)) (q (w 0x18744bc85450a9e 0xbec46e8a7f12a2 0x34d445c86eb094a 0x238c2cc812508f2) (w 0x3d9a17dc7b911be 0x20443c781c1162e 0x188c189819b025a 0x2c423dcc05d04f6)))) (q (q (q (w 0x4941b28da10a4a 0x237617d89431173 0x16c42e983770841 0x339c33288ff03c2) (w 0x1bac3638da10bea 0x14940d885f083c3 0x237417d81e086ef 0x1c5c60d871a83c3)) (q (w 0x77c0fd45d3868e 0x91c182880b009e 0x26642a285d30e2e 0x10043e989d71f3a) (w 0xedc2728825103a 0x188c2528f071162 0x202e375812504f6 0x6c474b844f10a5))) (q (q (w 0xccc2bd86c50a4a 0xcce37590151d26 0x3b146ad8267199d 0x23fc199880b0b1a) (w 0x49436283651206 0x35f41cb8f7e889f 0x1f4c52988431f3a 0xc4c412881d1042)) (q (w 0x107c2c38e549017 0x356c6dc82670836 0x202c272858d1d8a 0x231c49e8623076e) (w 0x49425284bd127e 0x19b2405c6c50dd6 0x151472a466d9f66 0x139440e89d71332))))))))) (q (q (q (q (q (q (q (q (w 0x12943368901076e 0x4142429c6c50dd6 0x15144cc880f12ee 0x12944298f0913f2) (w 0x214e405812506ca 0x66c0968bbf06d5 0x2324458831300ba 0x7140838c1291bb)) (q (w 0xaf415f889f060e 0x181c30686ab1afa 0x203c3e9883d1f3a 0xedc4cc89c11032) (w 0x2c46179834893cb 0x27e637589f91daa 0xdaa46ec9e511b9 0x40dc0c288bd0626))) (q (q (w 0x266440c87e711ba 0xd3c22f89f90a8a 0x3b146ad8db90c8a 0x188c13d88530b1a) (w 0xd94227880b1206 0xdae36286eb024a 0xd9447f83331701 0x34445e836b024a)) (q (w 0xbec0f0890706d6 0x9ec66c41e191a6 0x353c322890305f7 0x27ba1b5c1250667) (w 0x91c82e8f750dbe 0x1f4c44185d31f3a 0x2c0c2a2854f0a8e 0xedc4a88ae7104a)))) (q (q (q (w 0x113e2cb84a5128a 0x9ec2a785471a59 0x494227880b972e 0x188c4e5444f894a) (w 0xdac22788cb1192 0xdae09284a5156e 0x1f4c42e8f9d0f9d 0x113e13d8819102a)) (q (w 0x24f43e7c5ab08b1 0x7841b588fe90a7 0x23761d784f286d7 0x296a1b5c8b906d5) (w 0xec42008b3903b6 0x188c2628baf1032 0x3f943fc49e580ba 0x1164480463d8c7a))) (q (q (w 0x188c3e789008ff3 0x784252836b1206 0x3d94795883a86d7 0x49419988fe93df) (w 0xc49f433383c2 0xee46108ae493f3 0x1ef41238e4d1fae 0x151c2e9813f0832)) (q (w 0x23242a284bf0a9e 0x34425289cb13de 0x214c311812504f6 0x129419989f90c46) (w 0x4fe1b581e1024a 0x188c3e743339172 0x32c2528fd91162 0x17ac2c687f8897f))))) (q (q (q (q (w 0x1494252857b0362 0x12fc48188bd0c46 0xdac068813f0666 0x37b209fc8d303c2) (w 0x4946a786451046 0x1d544a186f9173e 0x257c34541e18e7e 0x2544410885d1de2)) (q (w 0x49413d8623094a 0x7844a4899308f2 0x2e7c23c862309c2 0x1cfc3aa89430df2) (w 0x14c40278b5083c3 0x171c2ca858f1e22 0x2b0c4ef88510982 0x216442d886113ae))) (q (q (w 0x2fc23c8623094a 0x25242cc89788667 0xccc77886451a9e 0x250c311827b03c2) (w 0x1d5409286f9173e 0xe5c00c41e18e7e 0x1dcc0448055038a 0x1f0c2a789a10f0e)) (q (w 0x334413c826d0e4a 0x4440878311060e 0x6642268cd906b2 0x165c6a786450062) (w 0x49449f84a5156e 0xedc82f89508033 0x129400c89450c42 0xc49f8597024a)))) (q (q (q (w 0x7843aa8125127e 0x202c0924003827e 0x366c4084019894a 0x1c340e08021004a) (w 0x34fc2fe84f30e1e 0x27943dc8393118e 0x17d413d862300ba 0x3b3c71e40558eaa)) (q (w 0x215c4eb89a108a6 0x2062044c4a510b2 0x26c26280491822 0x6b404583930382) (w 0x34fc2fd899f2086 0x378423586251132 0x57c0448ded0d06 0x9ec31186f9094a))) (q (q (w 0x2842044c5f5024a 0x114c7ce83951d9e 0xd5c3e98a531342 0x218c42c885706a6) (w 0x9ec3118689140e 0x7040fc82c286d7 0x17d41c983e70bfa 0x113c43e8ece83f3)) (q (w 0x11bc0fc84c514a6 0x188c09286f906d6 0x274c16141f9894a 0x17f431281c10d06) (w 0x113c26283931a7e 0xc4c0fc85a70b42 0x188c37c8089118e 0x49400c85f504f6)))))) (q (q (q (q (q (w 0xcb40fb4089894a 0x209440e840113ae 0x18541d881db1c3a 0x22bc04486450c26) (w 0x188c36385f500aa 0x1d540f0801904f6 0x6442984a5024a 0x188c0f08755094a)) (q (w 0x1fd40e190628033 0x193461384190ffe 0x1a2c2a7854710a2 0x129419989ef1bda) (w 0x11e413d86230df2 0x19345d84055824a 0x267a044c46f08a6 0x11d43128c27044a))) (q (q (w 0x9ec3118ded0d06 0x26841ac872483f3 0x22437c81f910ae 0x7e6311812504f6) (w 0x15840fd804f1e21 0x139441289770802 0x184c30a83b103b6 0x1be425281f90c8a)) (q (w 0x22402a80bf01a2 0x17d4311812504f6 0xf8c7078b38809f 0x21742728ded0762) (w 0x21fc44084011572 0x9ec3118ecf110a 0x2c0c441889c8113 0x191430983b109ca)))) (q (q (q (w 0x17d402786e70112 0x129422c893d0d8e 0x16ac09280550c46 0x1d540f080030032) (w 0xe4c2794003827e 0x13e1388fd68033 0x2bdc08781111fe9 0x238c09285970332)) (q (w 0x1d5446d84790e7e 0x15600188df027e 0x2260cc8fdf15ed 0x11e402a80d3017e) (w 0xc46f88e311b6 0x49409f87550e7e 0xe0598ea911ca 0x15656089e107d9))) (q (q (w 0x347cd87fd1175 0x4fe2bd85d2821f 0x37b20f0c6491e99 0x278c1ba41f98c0a) (w 0xcb67e089e6844b 0x2c6058853f0975 0x268451389590579 0xcce1b687dd0fbe)) (q (w 0x3cba1b5c6c91ddd 0x1d0c63e43e78a02 0x113e3af8d64889b 0x4072229c4ab1da1) (w 0x15745af42e185c2 0x12fe2558ef28977 0x116229fc61d1edd 0x160469944598c3a))))) (q (q (q (q (w 0x15861a280f305b2 0x1e1e3aa85170db9 0x372041c2e30105 0x129475d40dd8216) (w 0x1f3e3aa90648f73 0xbe23fcc2e51c75 0x337421047fd8216 0x88c5e38717055e)) (q (w 0x1cfc37586c70686 0x202e80a84208687 0x339c33286670685 0xc2fa8e67120e) (w 0xd1407289fe8687 0x352c3588eae90a3 0x21866c7812490a7 0x218445cc2c511fd))) (q (q (w 0x1b1415b8a9911f2 0x129466848df8e7e 0x22944308c2e91c7 0xc48388df1c46) (w 0xb946bd8e2290c3 0x2186001890710c2 0x290246fc4a51751 0xadc48088df1532)) (q (w 0xd0c43088d3120e 0x363c45243438006 0x1f3c3fc886191fe 0x282a46fc8f9024a) (w 0x25661a287532056 0x215c02889770f71 0x8cc11686831022 0x151c1a983570436)))) (q (q (q (w 0x33445f083750a9e 0x187c13d86470286 0x1be40af89591206 0x165c0d488d7094a) (w 0x22f20a1c2b7024a 0x12940d481431b16 0x4942cb88df1202 0x22f40d18d8a8287)) (q (w 0x2a6429383a910a2 0x12942cb8143114a 0x50e47c82b7024a 0x319c4528a991e65) (w 0x23e40a188ff0eaa 0x97c1114143856e 0x3cca10dc6a10d2e 0x399c10d47b985ca))) (q (q (w 0xd0a10dc6b70906 0x214a0a1c0030286 0x235e1728851897a 0x234a46fc7530f71) (w 0xf6c42841438286 0x25662d5845890a3 0x240c23c827b00a9 0x2a64092885111fe)) (q (w 0x240a02acc67056e 0x1b1c480885112b2 0x2a6402a88a504c6 0x15663382b7094a) (w 0x98e31186211289 0xd0c0a1805511a5 0xbac43040558006 0x29044834143824a))))))) (q (q (q (q (q (q (w 0x1c520a1c1430687 0x1540a187550b82 0x1c6c3778fb48287 0x229238ac3470e2e) (w 0x214609282eb1bfe 0x21862e0875512b5 0x13145728f9307d9 0x220c4eb8ab913be)) (q (w 0x240c68d887d10fe 0x149c03c87531202 0x23e445290551c76 0x319c4288125094a) (w 0x154428886111fe 0x3f1471041438286 0xf8479a444d889a 0x170422689030c3a))) (q (q (w 0x1cfc06b86d50a52 0x12f447289070d8a 0x46c1ed812509c2 0x113617588a487c3) (w 0x1540a183e10686 0x21463aa852887c3 0x21867ae8efb1dc1 0xfb24acc8531205)) (q (w 0x23fc23c89d71062 0xda439243ed9206 0x20bc44186870b9e 0x20844bb8b0310ba) (w 0xf7c69f8bbb0c4a 0x24041f684c50726 0x18742e2859708f2 0x12f4429890311fe)))) (q (q (q (w 0x113409283db094a 0x1494452436998ce 0x1134430836907bf 0xf8409280d718ce) (w 0x21421b4c0550286 0x211470686db0272 0xb8c71b81cf1746 0x50c1ed83690273)) (q (w 0x15627084bd00aa 0x3cca0a1c81b116d 0x194208436985d2 0xfb60cd812687c3) (w 0x1e6232bc8550cad 0x71415f4799944e 0x1f7c4d0879890a3 0xcb41b747998fba))) (q (q (w 0x68c0d4889e865b 0x18bc64e821a90ab 0x28ac71684211792 0x2a643a98ab1068a) (w 0xd147f3421b856e 0x86c05a8d4b0da2 0x234c05b89028437 0x229410d80b7920e)) (q (w 0xf6c02a80b3027a 0x1d4c61d86d4827b 0x229405b8ab1068a 0xf6c09e80b311fe) (w 0x12f474f40b380aa 0x229405b8ab1068a 0x154059800311fe 0x264c68485ce8167))))) (q (q (q (q (w 0x342a05bc4a509c2 0x40c0c281ad178a 0x223c03a81470296 0x240c30f864716b2) (w 0x165c25288d31202 0xb9429380b5120e 0x23fc09288df0ff2 0x1d605980550006)) (q (w 0x49448185c505f5 0x23fc48388d711a6 0x1d605980750006 0x3a9a059cc7f03e9) (w 0x328430085290cc2 0x185c19882cb0daa 0x1bac25e862f1792 0x1f9209ec73f0d8a))) (q (q (w 0x3ecc1a783731d02 0x1b14481842104f6 0x286c2a290151c5a 0x22940d4873f0dd6) (w 0xc09280551fce 0x1d400184e1027a 0x4f417286d6827b 0x1d439f86c50006)) (q (w 0x1994673407591a6 0x1d447f413d8bea 0x7f471587b080eb 0x240c02e827b0c46) (w 0x2a6447c890711a6 0x1b7c16981c1058a 0xd1463286af0d76 0x1d542bd8a591882)))) (q (q (q (w 0x49405a8fe7056e 0x7d6001807500aa 0x1d40fa82e501f1 0x29647f341f58006) (w 0xb94682421b8dd6 0x15400181f50436 0x34445e400380ea 0x2f820fac8e500eb)) (q (w 0x1fec580421b8c9e 0x1fe63a98da08da3 0x152430c6c513a1 0xbac1a148d79702) (w 0x2da46fc00311ae 0x7d448181ad1fc6 0x40ec3a9873f11fe 0x51c0818aed030a))) (q (q (w 0x2d400182eb00f2 0x2de46b852700aa 0x23fc2cb845912b1 0x40f425284bd209e) (w 0x2dc46b800305d6 0x11dc69641f591be 0xd640448c2b0cfe 0x247449080d70332)) (q (w 0x2dc0928003094a 0x237c02a80d3017e 0x22205bc1f50ea6 0x49448188ff08f2) (w 0x237c02a80d3017e 0x239405b81f50ea6 0xc46b82eb01f2 0x15405a8d788113)))))) (q (q (q (q (q (w 0x156001808905c6 0x12f427082e10271 0xe02a80890006 0x15613b82710f89) (w 0x2262fa8e431a71 0x1b5205bc10b1759 0x31b440140d78a36 0x221476b89670e3e)) (q (w 0x247207cc6a51076 0x49a092c9191c7e 0x1e647a04139931a 0x41c47382be83eb) (w 0x28ec7ce42e1855a 0x1dcc1ab8f8d1fae 0x165c0d482e103ea 0x1f0a0fac0510096))) (q (q (w 0x4e210dcf8d0436 0xcca09cc4ad020e 0x1dcc7c6821b060e 0x12c02881f50386) (w 0x6a42cb813904f6 0xc1c188821a8273 0xb864b5812683eb 0x1ef472d852d09c9)) (q (w 0x13c0fa43338faa 0x14b408684e683eb 0x2302199c7bd0666 0x24a2296c7170b02) (w 0x1d5471f47998f9e 0x1f56496893f0f9f 0x49648e87550249 0x13cc38680251a91)))) (q (q (q (w 0xe8455580d70bf2 0x3e74767836689e7 0x1e5c51389a11076 0xd4c1ab878f0f1a) (w 0x165c09c8be1025a 0xc27988fa8273 0x14a21b3c6c70bea 0x1fe43178e471d2a)) (q (w 0x1df482b899c9007 0x4e246bc27b0352 0x14b209cc27b0352 0x1cfc3fe83050626) (w 0x246409c89250dd6 0x200c481827b11ae 0x6a46a7864506ce 0x4e600184e10b82))) (q (q (w 0x1b1c2fa84f30f31 0x200c71f840286cf 0x1b1c3a9862f1c8e 0x14b61d88ca28807) (w 0x7043fd8b390bfa 0x2674408879303b6 0x188c02e85f5025a 0x100c3ea827b0322)) (q (w 0x138409c8367024a 0x49209cc6c70006 0x15f4210412586ce 0x4e446943678ad6) (w 0x23bc46b88f08273 0x13cc3e788e90806 0x4e447588d10d8e 0x4e62fa800309c2))))) (q (q (q (q (w 0x11e432288230d11 0x22cc6a7827b0c46 0x1f3c4548403115e 0x228445586c709e6) (w 0xc27085f50272 0x15f67fe85ce8273 0x1e6606f84b31441 0x23fa3fec5451645)) (q (w 0x26d436388fb1c7e 0x255c09348038df2 0x166408585cf1023 0x11e4450c1931047) (w 0x200c489890911a3 0x17d447d84f30006 0x2c6246bc0030d8e 0x1c5c38d86690dda))) (q (q (w 0x22f47d185810ba6 0x23e423c8823033a 0x100c46b87571206 0x23ec40184f31a9e) (w 0x4e400184e10bea 0x18444df41398d8e 0x4e609c88a489e7 0x208e02e84791975)) (q (w 0xeb43dd802509bd 0x1e0c15582be875b 0xdbc02783728f07 0x10043c1404f9f1a) (w 0x17d455547838fa6 0x22742d58d0691af 0x97612e8222913b 0x305433283671ca9)))) (q (q (q (w 0x1bac36386f91dda 0x3b7c38b4665920e 0x240c72a8e6c91bf 0x173c2e584790a8a) (w 0x241c33286eb0b1a 0x12ac23c80f88ccb 0x20ec2cb84e70b9e 0x79c582810081f3)) (q (w 0x20ec07c89070cca 0x49c3c6879712ee 0x180c06b88f90216 0x6a4363800311f6) (w 0x8b410d410191ee 0x19e419982bd05de 0x172c2288967057e 0x263c2758ed70b9e))) (q (q (w 0x20ec07c89ed09ce 0x1e5c51389771342 0x42c093878f0f1a 0x1d4c48389030b2e) (w 0x23dc0d481010e7e 0x4e430188e511fe 0x4061ac832c81f3 0x23ec10dc6c70f9d)) (q (w 0x2d6a07cc00301f2 0x3e4116c2e70eae 0x9dc7c640f98272 0x17d40e887ba8273) (w 0x114611e82228667 0xc2618483170f85 0x4e61b7813906e9 0x13c09c82191fad)))))))) (q (q (q (q (q (q (w 0x227209cc773009f 0xaf2332c9771342 0x3e445246798556 0x1f0e24b841281f3) (w 0xc44161822706e9 0x239e4ab8b22844f 0x188c1f880050031 0x18541d8846307aa)) (q (w 0x17d42018b390faa 0x35a00cc3db0d8e 0x160439347d58d8e 0x23ae13c81fc8e4f) (w 0x31c090804b0271 0x400409541218172 0x1f743c68121009e 0x4e2477c0b9018e))) (q (q (w 0x2e4063810d023a 0x1341dc896c8273 0x1da42158ad291e3 0x586086816092bf) (w 0x200a478c10d11e1 0x26844bb8003113a 0x259e2e28902913b 0x25dc44e859713da)) (q (w 0x23fa44ec10b1342 0x1fc426f496b8436 0x23e4015851b0f32 0x173c02784790ee6) (w 0x22f447b89030352 0x1f74417896b0b2e 0x31c06180b5113a 0x1fc611680f90172)))) (q (q (q (w 0x22f244ec5811179 0x22743f887531c72 0xc47d80f90186 0x296c0ed80188fe3) (w 0x2b6400cc12511b6 0x47c09c87e11586 0x1b1c07c800309c2 0x6208fc8db04f6)) (q (w 0x1f743d887f50242 0x236c13d811f0cca 0x138410d893f121e 0x1fc436380f90006) (w 0x1fe428d84028033 0x1fc42708019023f 0x165c6b889ec8033 0x4e2090c9a112ee))) (q (q (w 0x11e42e7883b0fce 0x257a092c11d0b2e 0x2dcc45d8f650772 0x20bc3fa805d0c46) (w 0x4945bb88f88273 0xbb40d488ef0242 0x3e447b890311a6 0x47c00c87f10d8e)) (q (w 0x1c5a00cc7f109c2 0x22f47d18581192e 0x26842cb875706ca 0x234a08fc0c312d6) (w 0x23e448180030272 0x2e4063896b023e 0x392a08fc7570faa 0x22f47d1858111be))))) (q (q (q (q (w 0xd943ab811f1006 0x3e406180030032 0x6600188fb0fe2 0x239208fc6231f01) (w 0xd4c63f40198032 0x404a090c37506de 0x49674b85f10b62 0x241a09cc1570841)) (q (w 0x32e409540198032 0x166402e84790773 0x1c9a201c10b0326 0x1bac39f8d4f0cce) (w 0x86c00c88bd11fe 0xc47d80f90186 0x318200cc8a511ca 0x3e676b85cf0f16))) (q (q (w 0x43e3118015021d 0x86e23c827b0449 0x8960fe8aa30585 0x2a0a332c2eb1781) (w 0x1ec631783a11c26 0x135a3eac2e50db9 0x3eca3f8c56b0962 0x128c51048039dfa)) (q (w 0x24409344a3816a 0x289c4bb902e8123 0x2276093878f0f1a 0x2272044c62f0111) (w 0x147c68948db8186 0x23be25886c291bf 0x257e31b82370d39 0x25ae47b83131179)))) (q (q (q (w 0xd8e10e821f06c5 0x4b24bcc6ad15c9 0x16046c2498d95e2 0x275426985f8931f) (w 0xff41f949bf8c5e 0x134c4c48a7887fb 0x18bc6a78d3f0cb6 0x147c3ea47f98ff2)) (q (w 0x2626085889c8fab 0x179a4e5c6451eb5 0x3da4e9c5150902 0x122c2f349e1814a) (w 0x147c6f749e58a2a 0x391c35b8db293df 0x18bc4c389d51416 0x27e61db82e093ab))) (q (q (w 0x261c3e7c6af0f9d 0x145c6d149ff8ae6 0x2c646ee8e26940f 0x1c5a50dc57314f2) (w 0x247a3e7c5730f9e 0x98e13189210c3e 0x244c484861d1221 0x28ee3568ebc9457)) (q (w 0x28b252cc5ab1e8d 0x16dc2f74a2d8cc2 0x11cc23684188b6f 0x23240ce88b09547) (w 0x11cc2ab85d09563 0x9b61368372956f 0x9b2475c05b11d5 0x63445f426d86ae)))))) (q (q (q (q (q (w 0xa36146822295a7 0x116629f86a508b1 0x14fe1d0851d09ad 0x158a578d0090815) (w 0x1446a94af79dd2 0x2c160288c169603 0xdd258bc051011d 0x1faa18bc31704e6)) (q (w 0x12142104b518ed2 0xd74392448f891e 0xe8428e841296b3 0xfac007839a96bf) (w 0x2e43ba43eb87e6 0xe842064b97818e 0x96612c8a64881b 0x22c25d4c7f10841))) (q (q (w 0xd3c52f4baf8032 0x1efe1db87be94bf 0x241c5d8c5ab08b1 0x104c01f84089777) (w 0x274e4e98420977b 0x13aa5dfc3131cc1 0x3ada5e4c10d077e 0x3ac47ab4c11895a)) (q (w 0x2ec449f4c17876e 0x308610484129837 0x1eb43b580c11691 0x394c20947ad8f52) (w 0x3045a487729877 0x13761d384dc8183 0x305a16bc5f705ad 0x28425a4c977107a)))) (q (q (q (w 0x142c40d4c1786a6 0x318628788609883 0x1406257850109ed 0x2ffa632c5131c45) (w 0x1f9c6e44c678cb6 0xc5463ec87718db 0x6dc6b44c8799d2 0x32864d18ce8992f)) (q (w 0x130a651cccb0015 0x1d4c3fc4a7d94fa 0x15641908b208ff3 0x1a6a65cc19d1967) (w 0x87420d848d0ce2 0xdd413d88d28d37 0x16742e64ccb8332 0x36c5ee800a999f))) (q (q (w 0x151465685f501d6 0x2a8447e88fb1202 0x219451c88171ee2 0x241c481827b0316) (w 0x241447f87490ebe 0x201c17588d3117a 0x7847ac4bdd94c2 0x17d41d0890104c6)) (q (w 0x71405e85fb0c02 0x1b8c15d82bd0382 0x189431386a70d46 0x25ec382870118b2) (w 0x1f7c47d883d144e 0x332c5c788170fba 0x241c3a3890304f6 0x24140d185590062))))) (q (q (q (q (w 0x2f640388d3117a 0x2f2665c6231de1 0x2f65ee8a6105d6 0x2be630a8af90c25) (w 0x2ff60688d7317f9 0x30c266ec6b115a9 0x5a40ad4c318e86 0x1c5c055c0ab05ee)) (q (w 0x344e74684a09a13 0x1bb42b3841d083e 0x182e30586869a37 0xb14343c6c911f9) (w 0x51a68dcd1b1a5b 0x17f40b383490596 0xffc38b8ed505ee 0x13ec27c86b107ee))) (q (q (w 0x1bb425a8dd71a12 0x159c2f581b10bce 0xd2400188fc8693 0x13e400483d68693) (w 0x1c5c17b80ab02b6 0x375c0b487168157 0x56e2b386ed0bd6 0x2ac3678d091c21)) (q (w 0x159c2f586ed083e 0x346a055c15b1bae 0x31b4431415b8936 0x24ec30e86470d02) (w 0x36844868db9126a 0x56c2508937037e 0x1c5c38983050c4a 0x107c05588ad1236)))) (q (q (q (w 0x11ac2f586ed083a 0x34b400185670bce 0x1d741a440ab8006 0x6ec68985670156) (w 0x1bb420e841f0156 0x2ae2b385e70bd6 0x219c2a182f702cd 0x23ec2b386ed0962)) (q (w 0x159c2f586ed0e2e 0x63c44840ab8156 0xcf438d415b8322 0xf0c27b41678c6e) (w 0x17ec11f899e82d3 0xbde02b8128847f 0x5a62d9850902d1 0xcf628485b319ed))) (q (q (w 0x2da202bc0571e3d 0x116c21043498d9a 0xfde2d98d928787 0x3ca224dc5af0155) (w 0x3409345678c3a 0xc64553400d8256 0x2ffa3aec1a904e6 0x75c76148638d8e)) (w 0x2da62a48418954f 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,16979255381),(6,1261025489527685125),(12,1139537711398584407),(23,1157518019946799189),(24,572010483352567861),(27,125732122554547016065908743),(28,84929621543246900267909127),(33,9076838540037124710535),(34,109411541598340),(39,122113314269304000203890720),(42,1842034374364053553),(43,1261030437330010129),(52,65288783476248604302254213),(55,65289410679057909577621637),(58,85767611654165),(62,130857387704417),(63,1108016365720846462),(64,761165517469425716),(65,123708548489385),(67,15089778950056423038980),(68,9335137995813507465384),(71,10330415389651463372805),(72,18135842874288826065534996),(75,62870636653085369849487502),(78,1661864000788758560),(81,12544200348019135275027),(85,9445872500154973249752),(87,12081062043),(88,117661972979867),(89,1000345014651576705580588630024),(91,27808503967456346931142676),(94,9482761462708102701121),(96,1002816059321899812604786917382),(102,108202698242201285311119367),(106,25389360799403214108672004),(107,140753998880969),(110,436899747228958745),(113,1585320401323089985),(119,99516339626118),(124,980554901272057160655507292189),(125,954862087519273109),(128,38386863053417298377572372),(135,34155733401252737667211269),(140,963869838073323654),(143,99136086532888357612363801),(144,122113314269277611589181472),(146,633902377437154390205216850065),(156,75566055071188231870718099),(158,17114652879),(159,1153060607928680605),(160,31133160660864922755940356),(161,1013428673615740952),(171,9224371956933029240979),(173,105562780213273),(176,10330568516987066195975),(179,9445872508950931841197),(180,9076811512392852299977),(181,62870636581021727692275848),(183,1445673074249875464),(187,7564052382712339865754),(191,1112510068736827593),(203,111229698309275175898185797),(208,12986944727638283100177),(230,959372835650085017),(240,34156250045217882449068076),(244,1040455773166313607),(247,131404995559591),(250,1000293939306747561356342763552),(252,7464206540028564911541265600159783),(255,99136086640987943144570948),(257,279807698323500492044639010848),(262,85771571437601),(269,279803768797938281253037219872),(274,257509664014224383754369138696),(275,96725429056282854917668884),(278,139103724642473),(287,1062973768954347661),(290,71635791567149200395419796),(297,38388006954232195318513696),(300,633898146602478980841933709448),(302,105015844151468),(305,1080990367828746281),(310,11806488200064071442464),(320,18610672678221916912980718385530798089),(324,106115355779217),(326,1085469776657350801),(328,534850852282842395259876475014),(329,140754602958920),(330,1720444883154198590),(331,314470926228473254314601037868),(338,5192891141994123632034088530215056),(354,140753998979273),(355,102266997989525),(356,1261055728781828104),(363,8744644003431160627348),(368,28412966809682178847457300),(376,126035017979635242799349786),(379,10330361342607443001361),(380,19647258394216945212899348),(381,4685981961959768596521),(383,15790975927630359339028),(384,14430150840),(385,1108009767241474203),(388,1819489987679600669),(395,11806208965891655467037),(398,11363433064927097757716),(402,32945590042491546430193692),(403,886453928013460644046087454743),(406,314465182133603519358027694100),(409,127007888580741),(413,106115557081245),(414,9445746393866841956512),(416,103915996954781),(417,16980050046),(419,139100905914525),(420,9408979019154581078231),(421,1135012671898681519),(429,210015244501051),(433,12886466733),(435,139103053717710),(436,140750978818201),(437,139103322169528),(440,14130498728526183006240),(443,9445746396615687774361),(451,217707194990636),(454,77378373754336014173970577),(468,135254427213977),(469,29319661241973535297241117),(470,1017934476562047109),(476,29319919473846178935914504),(480,240188780329932567419241570324),(481,119860794851527),(482,69823731201487537983512728),(495,15101272088),(496,7969930299079226761351),(498,29319919505397767626555414),(499,1139534415213011077),(501,812186592599899358982828531782),(502,10330469431197724491796),(507,77379554463065167384281233),(510,257515709381291294091886379016),(512,3547433),(513,4169401057655868694553),(518,959381083329708168),(524,224306412503116),(547,1062190940680720776838831611925),(549,1724914395572043808),(550,12416524312),(551,1085491220154228896),(552,103916332499109),(553,188022595969049),(555,968384434159108228),(556,4685981958111276752969),(580,123709689569425),(583,119860794826897),(589,9445872500154771898583),(590,1265547233580154912),(591,2535603290470436149120139872378900),(593,9335025395925070274581),(604,314474553079777614144353992736),(605,4612068857384486019092),(607,3579078225700204052500),(622,990909030104408212),(625,1261055728781828116),(628,17181638782),(631,27808430103891370167140360),(633,1148557008704340161),(636,999917878962077846),(639,1013428127551529110),(640,9076811516241478590662),(662,12101960436988187844616),(664,27204041057644087159070738),(666,12953526324),(668,99516876472454),(670,1585336894332993561),(671,990909030104375449),(687,29017651170518961356374044),(688,1139527816062607517),(691,99136086636478846428848196),(702,279807698175895012607363776544),(709,42540407589477549259031706479166587036),(731,77380661308242536427020448),(734,101716705206406),(738,69826572574817),(745,1153060607593136285),(758,9445746396615621009568),(767,140204243165400),(771,108202919607636519910301769),(773,11843318662559812943920),(775,972895731307806868),(776,1148557008704118973),(779,17114734776),(781,279807093712908628154984661040),(798,1153060607996166317),(810,14020088513050473570349),(811,38085258954455229361668140),(818,127008089907353),(822,633902378470275652120437309614),(826,38388006967742993730805780),(828,1387141674538803220),(834,123709085523984),(835,2023510),(845,76775681912113108325081253),(869,9408879933363091505321),(872,128452537766629506290098193),(897,37783433354946641343717405),(900,106115557138606),(901,29319845686869884097691656),(906,9445872508950931685533),(908,945862663279975253389777682526),(915,9445872513898264248477),(917,1157563659545469103),(918,9482775003198496850098),(924,1153061708313116862),(925,1720444885033214014),(926,77078245480477032680317118),(935,9408924951217289207968),(942,2535558721303479567159450793091080),(947,2804229396311381688324),(948,213856219611140),(949,216055242866692),(950,218254266122244),(951,68308921043734713537437716),(952,213858904293420),(953,222652312633348),(954,224851335888900),(955,636377350858226895886153588905),(956,29017651143494064922656795),(957,990910679572783237),(958,279803768023161519357078741012),(959,1085491219550249096),(960,11843318661460032880688),(961,71946757441666141994975272590528020486),(962,314473646385435442613234032681),(963,139103322153144),(964,4990042280206309504225034221305990),(965,12987079838376621506589),(968,3449113),(970,3514649),(971,3547417),(972,1139529467276009619),(973,3350811),(974,762589200042668544762002423814),(975,3547421),(976,45943867127310719434227736),(977,3547423),(978,3252517),(981,3252519),(982,730469250679116152126979588102),(983,3350823),(984,9335137987568781041812),(986,15385147558008749203476),(987,3481897),(988,140750978719897),(989,124259109470341),(990,222657145061452),(991,812120101642940573180854870041),(992,3252549),(993,8302007721202883371144),(994,224854020571180),(995,693273625967052098185692708889),(997,279803768798001336046537932822),(998,29319919527889374464344072),(999,1153060607929000124),(1001,3547445),(1002,140751784026265),(1003,1711436584052031547),(1004,65289669037080275546341511),(1005,940899719710343969995888762940),(1011,3547457),(1012,3318109),(1014,1148541615004664012),(1016,1139531116745236676),(1017,38386900045993434027507756),(1020,1139543212379775073),(1021,3481929),(1022,12987503185538090344480),(1024,4612068869479718101021),(1025,9445881522749001294017),(1026,217709342736460),(1027,1134992872366907445),(1028,762589200042650530362150666244),(1029,9445872513898600054941),(1030,11843372695856515293204),(1032,1589788262325731348),(1033,140753998880921),(1035,37782068102212808392048669),(1037,17114603736),(1039,11806479192864883712025),(1041,279803768797938268057018507284),(1043,3468379745756368805908),(1044,123709890871453),(1045,140202833862860),(1046,828761848245551251),(1051,29319845686888028388589600),(1052,76171182090807096301387908),(1054,3383655),(1056,3449191),(1057,3481959),(1058,9113646445497033334948),(1064,11363433067675876753413),(1065,1139543211104600248),(1066,702645111263600673),(1070,3481969),(1071,77379554476576516559077533),(1072,17114833112),(1073,15973802182),(1074,17046183999),(1075,9335065929974743187604),(1076,7859141737249454235781),(1077,810733703222796349),(1079,135254426984500),(1080,106389641527147772022104089),(1084,117112149426308),(1085,3136320334185749331972),(1092,1013398437112283152),(1093,77380587498735597725876384),(1094,562996686222671901),(1102,232759023736076107084845989908),(1104,436896997979660308),(1105,810733705034899477),(1116,140753998782560),(1117,99136086640987943144554504),(1128,4169401057655868563476),(1130,37783433282889047305846804),(1131,127007888842916),(1132,117110136406169),(1133,232759023736076107085114449942),(1134,626465972009548977187404972164),(1135,1139545959950721177),(1136,11363577184513824161817),(1137,29319919527919615060738068),(1139,10367579129515149434912),(1141,89464347903048400192700433),(1142,132506252288184),(1143,9224480046622621474994),(1144,3468379739159299039239),(1146,124258304303237),(1192,12618036868861838114889),(1193,12618036870511105556559),(1194,1040433780048076967),(1195,2892057),(1196,1139527267380559984),(1197,140749837172808),(1198,1720444885033271358),(1199,77380587593335930254500013),(1200,6383316631413488566420),(1201,114860497212369227316109380),(1202,140200686117036),(1203,131949919068257),(1204,110511187443849),(1205,105563585749045),(1206,28412966809682178847457288),(1207,1873533183275270176),(1208,1540284404713701401),(1209,11363577188362316300313),(1210,9408812373322977894598),(1211,3383639),(1212,12618144956902162350131),(1213,3416445),(1214,3121505),(1215,37783433354953239219109968),(1216,37783433354953239219109920),(1217,14093884496544566927422),(1218,1153061708313116883),(1219,1153060609606951132),(1220,28412966764657727915630612),(1221,2810137),(1222,18135842811238431282331656),(1223,9445872513898264404125),(1224,959353042293014660),(1225,139652338819167),(1226,1130524467246309524),(1227,9445881522748665798861),(1228,1531274456680013844),(1229,9408852906269715611798),(1230,279796513545776008663348224020),(1231,1062973768954380456),(1232,3383679),(1233,3137917),(1234,4686035995259021303868),(1235,7969952822025367494789),(1236,309521886228293921513503588400),(1237,11363464594523139842073),(1238,11363568183911840456729),(1239,9445872508949656772796),(1240,140204713017564),(1241,141304223498304),(1242,141295566454848),(1243,1153060609405583580),(1244,119307279958088),(1245,119302649348120),(1246,119303454654488),(1247,9335137993066607714488),(1248,31133234447846165530722324),(1249,3121473),(1250,141304357945408),(1251,141295700901952),(1252,140204712886460),(1253,886468440103921425847780302921),(1254,38387896273767753061204000),(1255,1724931989905735712),(1256,140204713099480),(1257,633893310382813304145554538697),(1258,1153060609002799272),(1259,3416405),(1260,29319919527918515348176916),(1261,29319919527919614859722784),(1262,9076838540038265970854),(1263,3514721),(1264,6641530511650326749316),(1265,1445708813008764960),(1266,77379554490089514330595529),(1267,19647332235247982129446932),(1268,14130642861308592652320),(1269,3449173),(1270,115465033918161135642271766),(1271,140751784124569),(1272,8302007727800893153481),(1273,1112492474402766900),(1274,140751985352873),(1275,3137857),(1276,255044061059611529606949158932),(1277,6936804533563708219540),(1278,689132662241525788),(1279,1153060609002840277),(1280,7121280983148990349448),(1281,9076811516241478590614),(1282,77380144799410671112659097),(1283,1153060607929000084),(1284,84122639433780),(1285,1153060609002799292),(1286,3514653),(1287,9445872508949119860913),(1288,3320765255823988736044),(1289,140752589611192),(1290,846777897163399315),(1291,117110136283270),(1292,990910129817165977),(1293,77380587521267341637361870),(1294,9445872497403912134830),(1295,1441256888481480736),(1296,9335025395928627650708),(1297,121510330744989),(1298,127008023060648),(1299,3416373),(1300,9445872508950931939516),(1301,8855473093258928529472),(1302,9408979020802707284113),(1303,2793781),(1304,16175079639),(1305,89464347903039054343880729),(1306,7969952819276588228755),(1307,864776896871931929),(1308,4686035992508765700128),(1309,12618036865012607639574),(1310,29319845709414273399390228),(1311,3514709),(1312,17114833080),(1313,9297843613625530097688),(1314,140753998618793),(1315,8892199939422498881672),(1316,1153060607592603709),(1317,1837530776884428881),(1318,9335052421375286984858),(1319,12544222866021097775172),(1320,139103053660317),(1321,15384967400829514850324),(1322,140202229637304),(1323,8523224521153614774407),(1324,4685864846377076596744),(1325,89464679944432381115809817),(1326,77379554463061318557016224),(1327,13024261573393068515350),(1328,12416393268),(1329,703187724824897537175839735820),(1330,8892199939422498898056),(1331,140747756847176),(1332,7268863942938726662278),(1333,140753998717097),(1334,1017930624781140102),(1335,117111210000518),(1336,3121461),(1337,37783433305389451108917273),(1338,135253420605593),(1339,37783433282875301464145940),(1340,119861063303365),(1341,14020097521897922011165),(1342,102770058275970783923052564),(1343,279805582297442758076450619465),(1344,12953264224),(1345,972894631594893460),(1346,117108257235078),(1347,13208364209916567248966),(1348,435603969843311440729842584606837718917180),(1349,106389051217826614903808017),(1350,38388006922701499764645953),(1351,124825649627337670324174870),(1352,3579082729299630407745),(1353,124258841370820),(1354,15168315597),(1355,8855455092055700259016),(1356,12415565848),(1357,257520848017045989605989679112),(1358,86321931657350),(1359,1157541660923166784),(1360,38388006873149807692054560),(1361,1837521980321570889),(1362,7969822190145161576581),(1363,959367887847587973),(1364,851279296895164548),(1365,124259109773476),(1366,77378373754333815486283921),(1367,83023128215684),(1368,8486204919017993150497),(1369,1144052860663316655),(1370,9298023808193998979227),(1371,12986944719391476154397),(1372,3449175),(1373,2576175530970856381356046849376309),(1374,314473646385412919117069566022),(1375,1441221704109391904),(1376,1441221706257014832),(1377,3449161),(1378,257520848090887012944982867976),(1379,257520848017045989606123896840),(1380,257520848090832965900962103304),(1381,9445881522749001547998),(1382,900803498021822473),(1383,12987016787981905371153),(1384,132506252148889),(1385,864776896872185889),(1386,1135039062660972740),(1387,76171182140342292813521032),(1388,3449129),(1389,13614165527149926449160),(1390,1878069772278267964),(1391,1589839396126556220),(1392,37783433305410893599178784),(1393,9371594577066536345673),(1394,12618144956902162448454),(1395,38386973855493776128655380),(1396,2793801),(1397,12544348967910376710164),(1398,905316444572688532),(1399,139103389196452),(1400,539807146797449369332682391687),(1401,77380661164111953577377937),(1402,38387896215219308503482400),(1403,37480131907821365579317276),(1404,9076870067985174610088),(1405,1724931989905834064),(1406,7084252354570109820981),(1407,140204578291884),(1408,15089828488003660734473),(1409,3514711),(1410,10330361346456203501573),(1411,3320765255824928448516),(1412,38388006841633956014825492),(1413,14093884496544566927454),(1414,12544348966810663755796),(1415,9335160511064878760114),(1416,7084410015749225414812),(1417,2878034374362090676251),(1418,4612235510912603635741),(1419,10330415394599735599109),(1420,139104127500494),(1421,1711437685778513980),(1422,37782916796576829731733536),(1423,29319919527907518889558048),(1424,37783433305411993916112928),(1425,12987016787981905764384),(1426,72846082621492610465308804),(1427,37783433354950489835978772),(1428,314474553079809160784370073648),(1429,15384967400829044949012),(1430,38386973855493775927328800),(1431,314470925933343368481358725158),(1432,10367534088020646502422),(1433,132506655137976),(1434,9445881522749001547966),(1435,37783433354935644885319712),(1436,15503769766),(1437,17181630677),(1438,37783433354935644281241632),(1439,12581147876616525348872),(1440,1860039978257006617),(1441,123709488111800),(1442,1139532216055480524),(1443,1441221704109490208),(1444,68623504908040331697814278635276779524),(1445,9076811514592278274246),(1446,14020088513050473668653),(1447,3800466176181677662233),(1448,178671847522308),(1449,279803768023161519357078847496),(1450,3468402264857574031380),(1451,29319919505397767626555417),(1452,1720444884026638383),(1453,17181761720),(1454,15033163863),(1455,959381083329339528),(1456,68310359903299754909147156),(1457,1261090910939324436),(1458,114860497212360430753120276),(1459,11400650838089163833364),(1460,15053106167432971141196),(1461,4612100396326377136148),(1462,15839543365),(1463,1148557007965921437),(1464,227806659853984634505198206984),(1465,99136086609449551411879961),(1466,1139528917520490680),(1467,135254226051256),(1468,1153054011731345489),(1469,12416524340),(1470,14020088513049064480837),(1471,4132561614353581309996),(1472,98966247743509),(1473,4612100396326712680473),(1474,77379554359465331444269213),(1475,846777897163325574),(1476,1017930077441392789),(1477,34155954870289456265691158),(1478,1261061223655571464),(1479,4612194975767178092576),(1480,17248952384),(1481,1711436584052219964),(1482,15385147558010427047996),(1483,1842001386330562566),(1484,279807093712985204193264795680),(1485,2109568691251538281200733216997384),(1486,13023869734385554604100),(1487,141295700902000),(1488,1144046262788087982),(1489,1153038066262646953),(1490,66497856833789775383339156),(1491,38387490413869084560539692),(1492,9335025395928359600324),(1493,900799097895395409),(1494,27808430166941764950343700),(1495,9334863232799689334808),(1496,572019281995948105),(1497,3579051200253008257049),(1498,15385647531236814135378),(1499,128452537793668148296753200),(1500,7748766872050630666602952947974206),(1501,1143976434672001097),(1502,972891882211803271),(1503,1441187619047645213),(1504,15503917240),(1505,9445818464106471563440),(1506,85768417288277),(1507,140204712763580),(1508,12618036868861837647879),(1509,8855473099851636269140),(1510,1035945576267300947),(1511,1108012517093875847),(1512,7969952822025031950489),(1513,314474553079782138636850036784),(1514,1022420481855627428),(1515,99136086640974748669059080),(1516,1022418282630906004),(1517,77380661420849018577494191),(1518,77682781902504777327837249),(1519,9298023808193663434908),(1520,38387453479834795660148768),(1521,2576145825245948775514051426123793),(1522,8523368653936024158343),(1523,14362534021),(1524,2576145825245948775514051426197536),(1525,1080943079768596521),(1526,4686035992510108016669),(1527,8855121781692070961176),(1528,9408947495607329104049),(1529,8855391997672062066729),(1530,8892344072204908544136),(1531,38388006850642804537008153),(1532,954848893111279751),(1533,139101174472878),(1534,37782068178777850683736093),(1536,8855301925678172479529),(1537,1720444885033402430),(1538,140752589496504),(1539,1720444885033214017),(1540,138548934615101),(1541,309519165997544756919897989124),(1542,959382182840967316),(1543,1076487318427615404),(1544,1540282755445891091),(1545,31131979875570177766735876),(1546,9445881522749001416894),(1547,314463973687462303789534789676),(1548,1585320401323122720),(1549,72543813890236556329541705),(1550,9445881521099733065823),(1551,11806425149670160670752),(1552,65289669010055928265121957),(1553,9798975495),(1554,106113676836880),(1555,4575283472122610548780),(1556,38388006895683750760792096),(1557,4685909893919564873760),(1558,9335025395928627847325),(1559,14563409992),(1560,631425893449107672498691563726),(1561,1585320401255964704),(1562,1261054627055607827),(1563,314466089898014508338383159316),(1564,1148540514956067020),(1565,8302016736648811282568),(1566,9408812373322977894601),(1567,9335025395928628043977),(1568,17114603735),(1569,7464560636522284730386103480942672),(1570,12987016787981905797152),(1571,14647975849153043628057),(1572,10330505466592283009046),(1573,14130629332913497522198),(1574,12987070831176964505632),(1575,1711436584052023325),(1576,1720444884831576111),(1577,9408979023553701462238),(1578,9408979020803647135934),(1579,114859759342597481028755488),(1580,1711436584052072507),(1581,10330559509787811454981),(1582,886471457437845056170932953120),(1583,132504910110884),(1584,140204712845513),(1585,76775681952659249403863214),(1586,1148557007630303385),(1587,1108018014988132550),(1588,130857387614409),(1589,99135754491495030974652441),(1591,11806488233050628382752),(1592,1441220604597854240),(1593,115465402853036562720612384),(1594,999917878962077719),(1595,972895727079120967),(1596,106114751266832),(1597,1441187618108071968),(1598,1715941281379090457),(1599,1819489987478298665),(1600,257520848090832965900827885576),(1601,257511175503540295367743766536),(1602,972894630990749843),(1603,38388007008281436214435865),(1604,108202698242201285109817351),(1605,19647332235236435579551764),(1606,1445673074249859080),(1607,1589840494832894014),(1608,15975263196342934249477),(1609,9335115471767049961629),(1610,1860056473280430142),(1611,8302034753247350628509),(1612,9445602261634254364733),(1613,132505782591689),(1614,1153060609002537147),(1615,1144052852139499615),(1616,14130768977492395434037),(1617,7969930299079226704006),(1618,38388006895683750760775712),(1619,4686035998008135876640),(1620,1824027674583752780),(1621,38386973868998523199995908),(1622,120960709206164),(1623,140203907539157),(1624,29319919527907518755242016),(1625,37783433305411991298637853),(1626,12987070831177568526368),(1627,127007083274373),(1628,37783433305411991298613273),(1629,29319919473846178935898120),(1630,138544975421525),(1631,7121271974300132548756),(1632,981902929958609095),(1633,968391031363379333),(1634,9076838540037124849798),(1635,1589821251701473300),(1636,8228220748206916026504),(1637,111225344864155832655675433),(1638,7969952822025031950483),(1639,12986944727638283509792),(1640,29319919527918515347783700),(1641,633902378359595187678180262094),(1642,8523395679932774531204),(1643,1720444885033402462),(1644,572017632325673008),(1645,17114734808),(1646,1135042911891194052),(1647,1144046262788169902),(1648,9076798002144061571143),(1649,1585320400517718048),(1650,1148538315999994054),(1651,140203706343650),(1652,14020088513050138124341),(1653,1076486768202145926),(1654,140751918268569),(1655,12987016787982040137801),(1656,132505648242872),(1657,140751784190136),(1658,12986944728737324933137),(1659,77379554490087314904653984),(1660,1139545960756215992),(1661,140202833805496),(1662,1035950524204638342),(1663,905307647540011140),(1664,9335178533710866424028),(1665,15680241429891131244592),(1666,140202833543321),(1667,1540298698834763798),(1669,29319919527919614859411478),(1670,4686035996358868451388),(1671,37782510954696409440813088),(1672,37782510954692559136620573),(1674,8486475169636828758163),(1675,13208377720165357969481),(1676,14093884491596093440062),(1678,279807698175895011507852148768),(1679,9076838540037124849811),(1680,65289927187891973176492167),(1681,139102718009528),(1682,7969822190145161560199),(1683,309514329740872988338164072470),(1684,8265145769249046364316),(1685,16577495204),(1687,132506319233197),(1688,1153060607123431581),(1690,29319661241973536102719517),(1691,707149264137109638),(1692,15839584420),(1694,1837521980522930254),(1695,15839584452),(1696,139102717935742),(1697,9076770979996407218326),(1698,4612122917624860639254),(1699,1013430876733251732),(1701,139104731668664),(1702,1148557007496159389),(1703,15973802081),(1704,14093884491595489370191),(1705,1842020078028251140),(1706,990910679573217349),(1707,120960709206217),(1708,14430052536),(1709,140204712902846),(1710,1013430876733325513),(1711,1013430876867567764),(1712,9445818463006959935664),(1713,37783101264009320020279328),(1715,1126035162276708530),(1717,990910679573217413),(1718,12986944727638283100185),(1719,13023838211936606199833),(1722,77380144799411771899830473),(1723,8117540287063193264261),(1725,14563876936),(1727,3579082729299630407712),(1728,8523368657784919343254),(1729,1017921280006226052),(1731,1080973868241920017),(1732,9335178530960543547549),(1734,129756667912356),(1736,15975389310328519335968),(1738,26297162157915840696205332),(1739,9076770979996205965462),(1740,122060220833942),(1741,8117414155483744403489),(1742,869298094323679380),(1743,140751918342297),(1744,17181761752),(1746,1585320401457348633),(1747,15101075609),(1748,8302007727800557535380),(1749,9076798002144061571207),(1750,122060220833927),(1751,139104396001444),(1752,8744680027829260558468),(1754,17181638867),(1755,10330505461644010897425),(1756,77380661420845722727334094),(1757,1139528917520589001),(1758,12987016787982039588881),(1759,9335025395928627650713),(1760,1139528917520195737),(1761,8892303534860459868296),(1762,1153060607593439420),(1763,1130525566757953671),(1764,1441221704109490201),(1765,140750441619528),(1766,77380661308244735987212496),(1767,990910679572709523),(1768,138554573168781),(1769,972894630990479507),(1770,15503753380),(1773,972894631460675782),(1775,9445872495206566863053),(1776,111225344864159680946511889),(1777,1135039063399170237),(1778,9076798003793396162695),(1779,137454457340082),(1780,2695489),(1781,140751918407864),(1782,111225344864159681416273961),(1784,15680241429891399680048),(1785,11363757335096190189604),(1786,77682818980672948216963241),(1787,38387453493361538668937248),(1788,990910129816969369),(1789,140753998717109),(1790,1535760461839237140),(1792,1585389670891126816),(1793,1085485721992159433),(1794,1085491219885859022),(1795,11806353092076257116189),(1796,1535780805422014489),(1797,8117436686676624883865),(1801,15839420612),(1802,950367285595668612),(1803,8892344072204908527752),(1804,117111478493331),(1805,65289410679057909309161607),(1807,3579091736499086336025),(1808,140204713058524),(1810,1153056758832758937),(1812,14093884496544365551703),(1815,98967322140813),(1816,1017932827092877461),(1817,96718677692073663508422681),(1818,1144046262788145329),(1821,127007083397273),(1823,140753998979285),(1824,38388006945224996063715360),(1826,1139546511585476776),(1827,1139543211641307304),(1828,38388006954232195318456352),(1830,1842018980395655174),(1831,15385147560759206117436),(1832,1013429776953229513),(1833,123709689569481),(1834,9445872513898734149806),(1835,76473413523137769741950997),(1836,14020088513049064284205),(1838,37783433305411992103944221),(1839,279805884528888644087987830792),(1841,10330613552982870097937),(1842,7822338331541218173093),(1844,1585355586030764112),(1845,118211795820692),(1847,140751918243993),(1848,68310360011387797246804053),(1849,17114603704),(1850,14093884498193632993367),(1851,17114341557),(1852,12987070831176628568093),(1853,12544348973408069525524),(1854,8855265901833117106272),(1855,8523413693230765883526),(1857,140204243091649),(1858,17114529985),(1859,140202028376257),(1860,140203907670242),(1861,762589200042650528713487319046),(1863,12987016787981436035104),(1864,1148557009979580604),(1867,9445746396616225054880),(1868,17181376638),(1869,4612122914324513988628),(1870,77380661308244735987212448),(1871,1139543211104600252),(1872,1139534415078768841),(1873,1139534415213011092),(1874,140203907670200),(1877,995412079304810661),(1878,8264843959344669401113),(1880,12618036865012607426579),(1881,28412966877236173258014740),(1882,77380144799411771899814089),(1884,12581143382363686453321),(1886,12618036865013211799574),(1887,15385147574503101579341),(1888,65289927187903518518485139),(1891,7464233777429770646554098381996108),(1892,314473646385412920766806753312),(1893,14020088513049064382509),(1894,999917878961578119),(1895,1720444884026613847),(1897,11363577188362718978073),(1899,1585320401457225760),(1900,139104395919575),(1901,240187571441019956135555612716),(1902,119311306506264),(1905,1157541660789178452),(1906,1080990362929848399),(1907,140204713033950),(1909,307037240588872628475169177628),(1912,111225344864159682557190192),(1914,126455716831366),(1915,16576921702),(1918,140204712665279),(1919,1153060609002700976),(1920,954848886466486293),(1921,562997787881807901),(1922,8744747577974843482260),(1924,864795044384989340),(1925,1787942797505085444),(1926,1783478785128718412),(1927,8744770122914773704864),(1928,27203967239142594794635270),(1929,12987070831177568526401),(1930,1540300897388216345),(1931,963883583378350217),(1932,7969822190145161552008),(1933,14093884498193834369086),(1934,7748194943148349920961368431214636),(1936,10330559516384411435016),(1937,572004987136352281),(1938,37783101318059662709833774),(1939,108202919607636519171989555),(1942,1013429226996031622),(1944,1062973769289965737),(1945,140750978744473),(1947,1842007985816510510),(1948,124826276812127629019258942),(1949,4685981958111477899312),(1950,4612122914324849532953),(1951,309512213530320782689804173358),(1952,11806353092076257017881),(1953,1711436585126027349),(1954,10330568534581466963993),(1956,1112492474403037348),(1957,89464347903039054343864345),(1959,39216810014699996497248263306478264402),(1960,279801652587471656092023791662),(1961,572025878662881333),(1962,74357830277398993468489897),(1964,59485184133954048623229245442920431620),(1967,2576175538829796645145559643267089),(1968,38387896287281850679427097),(1969,12987079838376689066064),(1970,106390158108042179981795401),(1972,65289853441461269392728214),(1973,38388006967746290788991008),(1974,19647258394216945212882952),(1976,314474553079777614144354091056),(1977,38388006967746290789089328),(1979,222852783928994738480156295172),(1980,7748194942240954539450896461807660),(1981,14093884496543895789647),(1982,4132561606655657492524),(1985,11806425149670295044137),(1986,123323420671532149682978848),(1987,1711436585125765173),(1988,14093884498193834369118),(1990,1819524072808636460),(1991,13208422760010325221414),(1994,111225344837124888237309997),(1995,130881604994736979389620253),(1996,14647097629632178044934),(1998,11363487112520941248532),(1999,1720444882952626235),(2001,139100905013276),(2002,1783487578738401321),(2004,1783494178157273166),(2005,139103322218524),(2007,217707664891948),(2009,9445881522749001294014),(2011,7121289988698641997972),(2012,7261375016351812373411957227986948),(2015,139101174472756),(2017,9445746397715736690721),(2018,139103322218702),(2019,1148524020670898357),(2020,132506319167657),(2021,123706400776304),(2022,83568588398613),(2023,14020088505352482988085),(2024,14093884491596093440065),(2025,114859316620739711664037924),(2026,34155954870292205582041161),(2027,1819489987679658030),(2028,8855247886883912065045),(2029,127006747828393),(2030,3468402264857574055956),(2033,79172421296209),(2035,85772108210197),(2036,8744680039376146169992),(2037,9371648620262064889941),(2038,111225344837137533896097839),(2039,900803494196871191),(2040,1842018978516606982),(2041,14093884496544566591535),(2043,2398360480549229871108),(2044,76473819464168312482922665),(2045,1143983031338934325),(2047,5571488736138276544577),(2049,4686035992509906690073),(2050,139104731275316),(2051,5132046385135418986498907342053545),(2053,309514329408786528776199782420),(2054,34154847921514998585786385),(2055,139103388934313),(2056,77380144848953566018568360),(2057,1013429776953229457),(2058,1153060609606656157),(2059,77380144799410672119316625),(2060,1157551556527964224),(2061,77380661308244735987122336),(2063,8338883194402104443012),(2064,132506252411064),(2065,140203236540591),(2066,76171182090801048517583012),(2067,851250155071479861),(2068,69521204585161854402232454),(2070,129755862343813),(2072,31133418937806000879116353),(2074,38387564236874176417710124),(2075,9445746397715199426713),(2076,37782363340203724858834988),(2077,140750978621593),(2079,4686035992510108016665),(2080,140752589234329),(2081,1062973768954421416),(2082,28412966877232324765974536),(2083,23386535325167808098723730446384352687040422395924),(2084,132503500210278),(2085,8264704341708907126809),(2086,77379517560568170973429912),(2089,140750441750654),(2092,139104731275445),(2096,12618144960200697331785)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2598599 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x130c016800f10f5 0x21ee093812d0992 0x23ea5ffc0f31abd 0x18b2636c8fd0006) (w 0x1162684c7c5109e 0x32543ee4d138b2e 0x346e1898030992b 0x3c92696cf531261)) (q (w 0x313c3808d338dc6 0x1b946994d3b8ab2 0x352618a836c9a67 0x3dc23e5c3b70f95) (w 0x30742754d5f84f6 0xe2a547c977151e 0x2b5a60ec1b70676 0x26b475e4d65803e))) (q (q (w 0x1e3c3c68a2712ee 0x2eb21f6c0c307da 0x30e25d6c55d094a 0x18bc69c4c398b76) (w 0x35a64358b1a9a73 0xd2233ec67d07d5 0x1bac74843498b6a 0x35ce05f8f989ae3)) (q (w 0x29ea6bcc4a90985 0x11e473c4d7d94e2 0x33862c68ce09b0b 0x362e17487611e65) (w 0x38026c7c7610dad 0x2747784d9393be 0x331e66385c6813b 0x368e3b182e71809)))) (q (q (q (w 0x280a6d9c57509bd 0x206c5d04a038b6a 0x375e3638b390c2a 0x376613f81a506e9) (w 0x2ffa4eec6cf13b9 0x17b41ea4bff8aea 0x37762a687008bdb 0x37be05d80c90ee5)) (q (w 0x186430982650cdd 0x380628284da9bff 0x171a706c05d1e41 0x15d426b4e0f8aa2) (w 0x38762938a549c23 0x135a711c6c71989 0x15447ea4e278a36 0x8f45d24e2b894a))) (q (q (w 0x36ce28c8db2974b 0x28e26d5c5af1b55 0x64451c4e2d832a 0x130457485669473) (w 0x2a4c56a4e37894a 0x38e63268cd69527 0x3942075c0eb09b5 0x17ac74b85f10b62)) (q (w 0x262271ec5210e92 0x270c60f49898196 0x1ab446a4e438e0a 0xb065b382c10d4e) (w 0x2356513897b1fa5 0x2d9e13c819506e9 0x253a5fec32117f9 0x39460018e4b8aa2))))) (q (q (q (q (w 0x2d226dacdb509b1 0x295a5a4c053009a 0x15542e84a5780be 0xee2730c4731cb7) (w 0x1d8436a43b980ba 0x39b61d08e149ccf 0x26360d483151319 0x39e659188d51061)) (q (w 0x272736ce6d1505 0x352204ec27b0c46 0x16643e54e8184f6 0x165423683e49d1b) (w 0x3a4e2578e009d23 0x12bc01480251c01 0x27e608589f89c03 0x17bc2b285710785))) (q (q (w 0x118453c4e958bd6 0x12bc66a84fd0a66 0x119c27b4ea78d9e 0x13e2754c6cf0c26) (w 0x3312757c46308ce 0xc8416140438086 0x12cc6664eb78186 0x3aee28a85e8999b)) (q (w 0x2ad60b98ab502f5 0xdd21cdc4250735 0x179a212c31b033e 0xea2243c4870ebe) (w 0x17456443a98a26 0xe8c0754ec3833a 0xe8e07388ce81d7 0xe8454186bd0bf9)))) (q (q (q (w 0x39c6d94ec58a36 0x3aee2ba8eba9b67 0x40b4209848b15ad 0x1ab438143a5874a) (w 0x3e5c4184ed18d4e 0x10bc3b34ed59076 0x1324051804b00ba 0x49c582812d02ca)) (q (w 0x3143ca8a0d147e 0x10be2878ed88147 0x1fe2fa8ef700fd 0x52c26c801f10f1) (w 0x6c42ba8db31a4a 0x284463f8c7a90f3 0x30cc239846d0f7a 0x20ec62c8c570ba2))) (q (q (w 0x1e543cb897b0fca 0x18aa582c5510f1e 0x201437186fd1d96 0x1544239847908da) (w 0xdca239c97b1096 0x1f9c62b884b9f5e 0x31fc23985d11076 0x11ce2a8897b18b2)) (q (w 0x20c42e88c331545 0x4243b9877508e6 0x311c61a8c5b1892 0x11ce2a881a9160a) (w 0x2a8e20d841f0b11 0x2f82582c5971949 0x39aa33fcdf70cfe 0x27f426c4c7b814a)))))) (q (q (q (q (q (w 0x27f625e85450ab2 0x13e2652c3a71b51 0x3a5c2f3813108b6 0xe8456a44f98b66) (w 0x27c635986b113e2 0x1cd2550c3591541 0x9e471642a5854a 0x1b5c28982ec8e6b)) (q (w 0x99c1114da98daa 0x199628986649b67 0x2afa716c00501ed 0x90c6d94abf8322) (w 0x36ce17986a10d3e 0x3b2e34b828b0ce1 0x17ec2fe843b1ac9 0x15444714d6583a2))) (q (q (w 0x12942a880dc91c7 0x3b8656f85c69dbf 0x63c4b64ee98aa2 0x3bbe2878cda9ddb) (w 0x267a765cecb0d41 0x11e43404ef38c4a 0x188c13a868a9df3 0x1b1c3b182c49df7)) (q (w 0x185402385ec9e0f 0x1b1c16285f510c6 0x185402385bc8bdb 0x2fec50745bd8c26) (w 0xdc44ae48638516 0x13ec29d86c286e3 0x1b0a052c0a50152 0x136c29b8ea7015a)))) (q (q (q (w 0x1b3c25780a509b2 0x20442e840a58bea 0x14de0578542815b 0x20466728de507ad) (w 0x283e029804d0ed9 0x2fee1dd83b51e21 0x117c22d898512e9 0x141425784f69bcb)) (q (w 0x254c5084ea78d92 0x3c863cb8f449e3f 0x2a0c1d086bd15a9 0x3a9c2c24f298a36) (w 0x161621a841f08b6 0x191c41e89a11771 0x2a2e23f8a8a9773 0x2c1a431c75b10c5))) (q (q (w 0x1b344014015802a 0xe8466084089007 0x130a795c5031b76 0x200a00ac4c1002a) (w 0x2bc36148038e8a 0x17d413286189e5f 0x19ac33786cf0792 0x19ae2da8c3084cb)) (q (w 0xe32618c6cd18a5 0x16ec618438d8542 0xe545274c318cbe 0x166c23685c6949f) (w 0x36061e98d8098a7 0x103603383c70819 0x13ec1d8858d1591 0x164c50844fb89fa))))) (q (q (q (q (w 0x3c607889909e6b 0x2abe6d68aaf1b31 0x36926ccc5710841 0x247164da58b3e) (w 0x36de0d38db69b5b 0xe6e1f9839b07e1 0x334a1f8c5b91631 0xd5479f4e2d8de2)) (q (w 0x6a46388f4106ea 0x265e3a089969e7f 0x1cdc72a82671595 0x2abc65642678dd6) (w 0x395625785051ad6 0x32ca7a3c46d19c5 0x17d48074cb38dc2 0x8c21e83ae9e9b))) (q (q (w 0x230407288a89eaf 0xfec6ea48e991d2 0x17d410282090c32 0x10c43de42058d8e) (w 0x1bfc38085a71f1a 0x21dc7678cd70e42 0x1b843e487d31342 0xbcc11b825c8b4f)) (q (w 0x39760d18e5c84bb 0x13ac27286a9064d 0x1cf27adc83d12ee 0x3fda39ec3d508c2) (w 0x3c2a7aec1050212 0x14e45364f0b820a 0x29b625a8b0e8a73 0x5ba587c16f183d)))) (q (q (q (w 0x22b20b7cabf0322 0x30027b3c8ab0006 0x2fae56681fb17d6 0x12ea600c1951131) (w 0x17e225dc88d01a2 0x1664658488d94f2 0x135c2b68dac9edf 0x37527b8c4b109b6)) (q (w 0x17d453c888d1b62 0x110c21e8d3e9b63 0xe7c7f48d3e887b 0x17d43638bcf079a) (w 0x110e5598ba0879b 0x284213cc2790849 0xdbc382824b0852 0x109662b8c5906ea))) (q (q (w 0x34e2192c2ef0649 0x10a63178d3f1d56 0x2ace35b86f30d95 0x3b6a501c6cd1405) (w 0x3b5c2e585cf0a92 0x257412b8cd698af 0x34e66fe84c499af 0xea26cfc7571b3d)) (q (w 0x180c03f43a98d92 0x37f616f8b4280ff 0x281a4f2c57113c9 0x1d543e74a078eaa) (w 0x3d607a8aa68f9f 0x36aa523c2e7148d 0x145c7084aa7896a 0x376e28d8dda9b57))))))) (q (q (q (q (q (q (w 0x26ba6f2c5bb1bc9 0x1abc7fc49af8eb6 0x3aa61e78ea89c23 0x1efa27cc50d09f1) (w 0x9746d9450d8c42 0x161622e85848f7f 0x375a25dc3210975 0x146c4f84db38bea)) (q (w 0x375e1d98e9093e3 0x2eb2213c4271dd5 0x1c41d240c5818a 0x2d2602e8b48874b) (w 0x104233dc67b0cf9 0x2412291c0790a46 0x32c479467d8006 0x8f40bd48f3916a))) (q (q (w 0x2ad25d6ce2f156a 0x2ff2748cdd11e0a 0x275c00a4bfd9da2 0x3f6c0e7901e802b) (w 0x8745ef4eab8bea 0x3b463b08dfa97bf 0x14ae371852b0e01 0x301c76dc9f71b91)) (q (w 0x3c163af90169dd7 0x21fc08e8ab909cd 0x165c3238b0b139a 0x26ae19089aa823b) (w 0x108456a83d118cd 0x333421f84b10016 0xf462fa84df09b6 0x17c2633c0df1b9d)))) (q (q (q (w 0xfde42f83f72026 0x371c27b848b07ad 0x1ae4357841b0bce 0xd6464a8b469b9f) (w 0x94412b860c968f 0x3dd617286d8992b 0xb127bfcde50bdd 0x17ba7c0c7490d92)) (q (w 0x36c27c5c5eb086a 0x38327c8c5f5075a 0x262e2528ebd1316 0x2d441cd4f938216) (w 0x12c42b28d5c8737 0x354c648881896a3 0x106c00288389923 0x3e5e2fa8dff198a))) (q (q (w 0x209a7ccc3d51989 0x344c49148278196 0x72c55a4f9b928e 0x3a4469f85fb1eae) (w 0x1b143b24fa18bea 0x21a436089a69f4f 0x129c2548f1090d3 0x386a7d6c4c90986)) (q (w 0x1f32288c1150a22 0xe40b047cd80ba 0x3247f88d530096 0x130c648900a8073) (w 0x3d0412882550072 0x10643de8a1118fe 0x163c2ca84a50352 0x49c580812c8073))))) (q (q (q (q (w 0x10645258e5a8193 0x9467c285950b1e 0xa4212ac59719ad 0x78430342918a22) (w 0x181e0858b0e8a23 0x212a580c1a91899 0x3c64022484b988e 0x1822022c14900de)) (q (w 0x3752037c64b03ba 0x76c0e08b390a5a 0x2b0c56c81fb1e96 0x11f41fe452d80ba) (w 0x82c6b046098216 0xa3614c828c988f 0x10e421f8c471c2d 0x14b43f08abe8533))) (q (q (w 0x31360388412988f 0xd640cc859f15e9 0x5c622081709923 0x110608d8a991ab1) (w 0x1af470a801d1555 0x9b44fb82549c37 0x3d063708c909cb7 0x36462e88d911075)) (q (w 0x68c18d8559106d 0x154425284c08637 0x20c43528adc906f 0x1cf639e8cc49e97) (w 0x3cba7c2c1991a39 0x14b442d40b18162 0x353c3228ded1e5f 0x353e311827b08f2)))) (q (q (q (w 0x31bc00981e30165 0x1ebc0d480c91cb6 0xecc56440018002 0x12ac4ed401388da) (w 0x2d2441740b38b1e 0x10643158f4283c7 0x165c72443b3909e 0x1ebe2ac8d6c8c57)) (q (w 0x173a427c63f1119 0x15146b44b4988da 0x17a628a8ebb0bd2 0x31be124824f0c19) (w 0x502275c10b09d5 0x25c40858c11001a 0xeca0a0c5990326 0x18a477d43b38f8a))) (q (q (w 0x34261158d0892e3 0x2245054d698496 0x282e01e81f08113 0x3d521fac05307e9) (w 0x1bd62fa86f51f92 0x36726b6c41f1c59 0xf0a716c2b101b2 0x396e2fc840f086e)) (q (w 0x2df2384c70911c9 0x191c2be4b7d8856 0x3bee1d089229d77 0x3d0e0c985990771) (w 0x38c65ea8e3105b1 0x2dfa7d8c553125d 0x1c8422a8a111fe6 0x9c45bf445592ba)))))) (q (q (q (q (q (w 0x33c449047219422 0x240a4aecd7b05d2 0x1b5a4aec95d1b16 0x218c1c84d7b8d92) (w 0x3b7c47d43398672 0xce448288ff11fa 0x146c45282df0ec2 0x23e467885210a1e)) (q (w 0x2574472890305be 0x20ac67b84208673 0x35b2415c5790ad2 0xb9c6f548638b72) (w 0x362e2a884c299ef 0x2994523826108a1 0xe4417987bf080e 0xb9c14e86dd071e))) (q (q (w 0x31b448242618ec2 0x114670f88fa85e7 0x11423dfc0cb1d35 0x360a228c8fd0b32) (w 0xe845418aab004a 0x1ac43598a478a36 0x1d8415b845101ae 0x98619c890304c2)) (q (w 0x984364850f1ccd 0x1a3c82142619206 0x196632c807e88a3 0x399a130c26111f1) (w 0x984452468f8d92 0x10fc765426192ba 0x33f401f8e1694cb 0x22e252ec49514ba)))) (q (q (q (w 0x23e448387610d8a 0x3f7245cc2611206 0x10826c1c5f10a8a 0x1d8419e8f0714ca) (w 0xcf62278533092a 0x15e447d88a31b05 0x29962f882b70ae2 0x63c4138ddb11f5)) (q (w 0x119c230869f18f2 0xcf447e8a650842 0x113c2f8858d0a66 0x1d8447f8c2f092a) (w 0x257445288b90e3a 0x98619c890304c2 0x23e219cc0cb16a9 0x167c61b426184c2))) (q (q (w 0x26bc1bd8d4a867b 0x2da413c2b71c8a 0x6140658551094a 0x23fc3b080d711f6) (w 0x241447e8761058a 0x2de3b086d50a1e 0x32c75985ab120d 0x1a1c47d810b030a)) (q (w 0x1ac43598a470d8a 0x23e441382b7016e 0x157445e40b784c2 0x165c06588e28d0f) (w 0x61447e895b11f6 0x165c471482785ce 0x1a8463186989173 0x33dc679882692b7))))) (q (q (q (q (w 0x962413c76105ce 0xa74350895b080e 0x209c482822d0c5e 0xb9c36e82610e3a) (w 0x8b63b088f9016e 0x2dc116876120a5 0x367205bc95d114a 0x22e458280b5060a)) (q (w 0x1ad4482822d8aa2 0x22ac7b389bd116e 0x33c473b8dfb115a 0x1d844548deb19e6) (w 0x16ac759425985be 0x101e0c282d3016a 0x101c19b80c5118d 0x61412c822d0216))) (q (q (w 0x24146fd86b511da 0x33cc47d82df0ec2 0x39dc48382df0ec2 0xb7c3b08cf318da) (w 0x98447c84e111ca 0x246a062c0b712ba 0x8b616f87611af6 0x3141168deb11f9)) (q (w 0x1d8405b88e505be 0x3ada062c903016f 0x55c22b422d9afa 0x17aa0abc6f10b72) (w 0x2a12cc1b70aea 0xf1c20442619a4a 0x183e534860e880f 0x209e2f785330be1)))) (q (q (q (w 0xb0a4adc5af1ae9 0x156446142318462 0x6c00549af8aa2 0x1f42218de6937b) (w 0x14a447f8dff099a 0x29ac5e087630e96 0xc5415488f705ce 0x1b1c05a82c3057e)) (q (w 0x2b5420d841d0bea 0x23ec28f851b09aa 0x7040e788e51cf6 0x241447e85f5016a) (w 0x135473d88fa8887 0x1f4c4eb84431baa 0x1714714888510fa 0x241447f89070dc2))) (q (q (w 0x1d5c3b1874b1206 0x23f436380b51b1e 0x2b5a221cbc116b6 0x31b420282170d26) (w 0x17ec26a843b1712 0x2d6c5e085f51baa 0x135472788fa899b 0x38a42fc887d0726)) (q (w 0x1b8403e86450d1a 0x180c3af904911fe 0x291e5ad8bc10bea 0x135447d84a51a71) (w 0x299618a80b50726 0x37fc07e80091e59 0x154447f8e730a4a 0x1b1c05a88fb0582)))))))) (q (q (q (q (q (q (q (w 0x2b5e4728bc10bea 0x229447c88d111fd 0x2b5c28f851b0a2e 0x240c5328ad50836) (w 0x2d44828315148e 0x23dc5e088fd0bea 0x239401281c10886 0x62221c4cd039e)) (q (w 0x73c2218c6d0a3e 0x110e47e8bc1099a 0xec41618b410f91 0x80447b8b39062a) (w 0x940ec88e505ce 0x375412081c1059e 0x135447e88ff1a7e 0x1b4c05a8b3b0a2e))) (q (q (w 0x39fa266c13b114a 0x9410080fd0012 0x3cf447f85211712 0x22942fa82e711ee) (w 0x239426688fb0276 0x118c1fc83d4948f 0x2457c85f9198a 0x76407e821d0482)) (q (w 0x29962fa86c7004a 0x9c1fc8d1f01f9 0x291c5328dd51712 0x133409d85f50d8e) (w 0x154441880e2948f 0xf6c2628c2f13ae 0x23dc6ea8b890726 0x129452382df059e)))) (q (q (q (w 0x23ec2fa80b509c2 0x6140bb40e3899a 0x17e41c983af09de 0x764554805d0482) (w 0x29c47b82e711a6 0x239407d80fd1e7a 0x23fc16780250aa2 0x143c28588f91712)) (q (w 0x133447d80e311fa 0x17d405a813b114a 0x1d843a5866e814f 0x24142a88cc681c7) (w 0x28c447f8e4708f6 0x223c2c6872f0cde 0x4dc097809b19aa 0x10cc07182ed0266))) (q (q (w 0xe4c1d7841b0872 0x8d41208af90bf2 0x9471781d9043a 0x2d451288f91712) (w 0x23ec6d085f50d8e 0x3f63708c8681f7 0x17ec312844d120e 0x17d480789050396)) (q (w 0xb9c47b82e311ca 0x151458e412f9782 0x23e4163847909b2 0x23ec55584b11ace) (w 0x23fc21081a91e7a 0x206c09e8ce70e52 0x189421d8315025e 0x37542fd89051206))))) (q (q (q (q (w 0x87c0e5900f1f92 0x11346d085f50d8e 0xb9c47b82e311ca 0xe9c321412f9782) (w 0x4de2fa8dd50bf6 0x36b4020816b111d 0x23e405a83d5201a 0x10fc20984df1caa)) (q (w 0x240c2fb8643086e 0x241479e88fb062a 0x15142a1404191ca 0x12c447c83031cf2) (w 0x1042fc888d0742 0x80410482071672 0xc5447d81370382 0x23fc48281a91e7a))) (q (q (w 0x2acc3658ce70e5e 0x1b1c40d8861027a 0x11341758da10bea 0xb9c47b82e311ca) (w 0x106481812f1782 0x39545a685a711f9 0x359c3e9872b10ee 0x136405a82c70586)) (q (w 0x70448185650962 0x18545d082210c8a 0x80459c85f50d8e 0x239418a8da10eca) (w 0x2f0417388f705c6 0x10448389050dc2 0x33a453882c28277 0x22346528625016a)))) (q (q (q (w 0xc54370813b0842 0x23946d089050eca 0x241c17388f705c6 0x2ce423181c10082) (w 0x1b1c5e082010c2a 0x2c64446413b8bea 0x23f40f4800b014a 0x1854231813b0032)) (q (w 0x17d436382011672 0xccc5e082e305d6 0x2c05486c28277 0x23f40f484af195a) (w 0x4dc383870d0032 0x1b1c199813b0bf6 0xb8c1758da10bea 0x13da054c12f1782))) (q (q (w 0xf2413284b71992 0x1b1c1d7800b040a 0x4ee2fa81e91782 0x29b421081171d5d) (w 0x2ecc45e8179015e 0x32dc01188f908f2 0x1f409d8007004e 0x1c3c38688ff03d2)) (q (w 0x10ec321875518da 0x1b1c6ea85fb0726 0x11341758da10bea 0x23ec0208903025e) (w 0x8e5e082e30152 0xafc5268d930fa1 0x108436182a9015e 0x239431d87070e1a)))))) (q (q (q (q (q (w 0x3f5c6548cba804f 0x254447900d00b2 0x17e41d78f570846 0x2a5c25b8479004e) (w 0x27740d4800b11f2 0x1d5463688ff03d2 0xb9c47b844d1b42 0xbac5c089071206)) (q (w 0xb8c47280a911f6 0x81c10481d10382 0x2e84134824708c6 0x80430a80411672) (w 0x17d43638bc10046 0x289c3ef8dc8822f 0x45c48283150586 0x23ec5c080230382))) (q (q (w 0xbac02089070152 0x23dc17188e5089a 0x23f2011cbc105ce 0xf4c4d080419cea) (w 0xacc15d800b0f92 0x12c459c86c30552 0xccc0e082010dea 0x196c47d85fb111a)) (q (w 0x1f479e86450d1a 0x241c48288ff062a 0x1d1c3a9875f1eaa 0x239447b812f0046) (w 0x1b1c17182e7089a 0x8e5e08da10bea 0x25a054c1d9026d 0x87466f866f08d2)))) (q (q (q (w 0x15447c888fa812f 0x1bf420d841d087e 0x25c4cf86250c86 0x25ec4ef8dbd111e) (w 0x32e443e8883117a 0x241c37085971cea 0x1d2c1c083831206 0x2f0408d82ed0ec2)) (q (w 0x241447280231b42 0x45e2fa807d0c8a 0x390c21f81851569 0x267c3128dd10c86) (w 0x912097c8e5062a 0x4ee4b085fb0486 0x4bc09d81851edd 0x12ec5b588bd016a))) (q (q (w 0x23f447d80b10aa2 0x9ec48288e5062a 0x4be46988f71206 0x1cf209dc84f0841) (w 0x1cb41d082b50012 0x4ec20e84b115aa 0x1cc439485f5043e 0x190c21f83ac82d7)) (q (w 0x4bc0b5899f0152 0x1b1c3b2813d0e52 0x17d403e80231b42 0x23fc08b88a505d2) (w 0x3fea0b5cbc111fa 0xba447b816b0e8e 0x368447f8117114a 0x241447288fd1782))))) (q (q (q (q (w 0x3a445d685fa822f 0x5ae0d8857501ce 0x337c0f683e11f2d 0x1b1c57c8db31742) (w 0x36843a4875f0bea 0x10742df8f0e82ef 0x8744cf86430836 0x2f740d8816b02ee)) (q (w 0x1d8c3a482ed11ee 0x17d408b85c10ebe 0x45e0118bc11b42 0x241a0b5c2cb02f5) (w 0x24146d087491472 0xb7c47b890304f6 0xadc54c802311a6 0x5de47e8bc1022e))) (q (q (w 0x22f460f80a30fc9 0x189c00a40a39812 0x390c3ef858f0b2a 0x129413d8c1f1962) (w 0x2ec3b340158aa2 0x13040b08c5b1d1e 0x275c3c889df1cf6 0x12943ef87e10fca)) (q (w 0x55400540bb8aa2 0x10fc1e681790446 0x375456a8dd103a6 0x130405a83931a7e) (w 0x23d42a884a51cf6 0x3220aac3410bea 0x584102c2511fe2 0x20644eb87971062)))) (q (q (q (w 0x199c47c80a302aa 0x1f40d485511a9e 0x23ec0bb88ff0eca 0x8c4698da10bea) (w 0xadc54c88fd120a 0x2f0408b82df11ee 0xf4469f40a39206 0x235c1d088f5059e)) (q (w 0x5565e085f50d8e 0x1d243f08abf120d 0x36846a788ff0a5a 0x23dc13d82b71532) (w 0x234c3118bc105be 0x28c0aa88f90046 0x2232051c1171206 0x23ec16784d90962))) (q (q (w 0x273472485fb0a8a 0x6a4322868d0cb6 0x23fc370859700fa 0x28c3a3875f120e) (w 0xadc16f8a9911ee 0x2f042fa88fd022e 0x3602051c9051b42 0x36c2021c3d30086)) (q (w 0x2942108a79199a 0x12bc0218ea90016 0x10e36385f50046 0x17d40218e010f75) (w 0x23fc0f68db28087 0x240c3218d4f043a 0x17ec6ea843b11a6 0x2a6416f88f70bea))))))) (q (q (q (q (q (q (w 0x289447c8bc1056e 0x23fa052c0230146 0x17d43af868d00fa 0x19bc15a872c822f) (w 0x29410e821f15f2 0x108425a81170c86 0x36846ea85fb0876 0x1466283cf000e)) (q (w 0x28c01186c70bea 0x3bc446a8858814b 0x23fc13d83150aa2 0x24140718db311ee) (w 0x7041e7804311f6 0x45c481862311ca 0x2940eb81d5133e 0x289447c88d31b42))) (q (q (w 0x33140f786450146 0x8c36385f5000a 0x16c56d868282ab 0x9a404a888f04fa) (w 0x704322815504be 0x188c3128021003a 0x289447c88d31206 0x45c32184370146)) (q (w 0x8c0ea899f1b42 0x55605281d70bea 0x9ec59e8d9b17b9 0x1d8c47b82ed0696) (w 0x2be403f88ff0dc2 0x190c21f815500fa 0x267c31281171206 0x754012802111ca)))) (q (q (q (w 0x17d436380a503ae 0x8c4698bc11b42 0x270c6744021920a 0x64464140a59a92) (w 0x3bcc052415580ba 0x21940aa8a99056e 0x240c47b862304f6 0x76c370875f0ec6)) (q (w 0x339c03f88ff043a 0x1b1c03e8af90c2a 0x234c5e08da10bea 0x28c51288f9120a) (w 0x20a4748407f8046 0x8745ee899f0362 0x1d941e78ba10b82 0x36842fa86c71f2e))) (q (q (w 0x10c07d807f144a 0xd9401182ed0146 0x15447c240a59782 0x241440d88ff08f2) (w 0x1fc322804311f6 0x289447c88d30c46 0x2a6207dc0230146 0x241c05282b7188e)) (q (w 0x188c3398bc101f6 0x28c51288f911a6 0x3cbc77840a58046 0x1d8c17488ff114a) (w 0x2f046d080a511ee 0x234c311807f0c8a 0x8c0518a2511f2 0x2d8410e81d8814b))))) (q (q (q (q (w 0x2e042a886e11742 0xba447f89071f2e 0x23dc3b1874b05be 0x1b1c33980a504f6) (w 0x234c6d08bc10bea 0x23ec0118a25120a 0x1fc01080a30086 0x23dc23988d28043)) (q (w 0x1fc7a98a9880ff 0x1d7c47b890711fe 0x8448187610e8e 0x289447c804311f6) (w 0x2f046d089050146 0xbec46940218046 0x1d4c48185c50046 0x1d5c47b875511fe))) (q (q (w 0x8443089071b42 0x8e6a788d28043 0xd646fb404385c6 0x10c52089070b2e) (w 0x229403e86450352 0x643fc890308f2 0x8428f850511fa 0x416447b40438bea)) (q (w 0x141447e80190086 0x6601086c70a3e 0x108411082b514d9 0x1466283c51742) (w 0x31b42fa88dd000e 0x19bc10e899e800f 0x17d4003841b0c76 0x10842b78d28800f)))) (q (q (q (w 0x13cc3088c15178e 0x1d5c363813d1dfa 0x1c21480888087 0x1d5c5358dfb0086) (w 0x17d403e85c10d8e 0x23e400c8c6d0a26 0x10a44c340438042 0x2eca03fcf4d1c22)) (q (w 0x80445e8dd50726 0xf3c33486190ba6 0x23ec2fa807d0d8e 0x846368513114a) (w 0x13c459c408996b6 0xbd40578955149a 0x18ec2108a6d096a 0x17d436387170e26))) (q (q (w 0x223a051cf4d0042 0x1c6c04a8305201a 0x10f4577863b0412 0x19bc71a842104d2) (w 0x2a5c05186eb0dda 0x17d403e85c10112 0x144c45288f71702 0x11e45ad88fb0042)) (q (w 0x1b1c6d4807f1206 0x23e400c804318da 0x160c22284208113 0x275c45e887b0ade) (w 0x20c476a83950f2e 0x15145918a3d1076 0x1fc48184790112 0x2e040d486c71b52)))))) (q (q (q (q (q (w 0x144c452804311ee 0x23ec472802118da 0x28f203fc8f90032 0x2262a2870d16da) (w 0x1b0c01382b3181d 0x7040e8800b096e 0x6a469f8dd50e0e 0x229402188f71702)) (q (w 0x3d34481847911f6 0x1d4c39f800703d2 0x170403e851300fe 0x31b42fa86c70042) (w 0x3362013c8f90032 0xebc00f821704d6 0x32ea04ac63b0bee 0x97c10a80490b3e))) (q (q (w 0x22f404a8c9303ce 0x22401383931766 0x241c00384791e9a 0x1b4c3a9873f1206) (w 0x17043638b8100fe 0x23ec2fa807d0c8a 0x229402188f70352 0x23e400c8c6d0a26)) (q (w 0x8c48140078042 0x22942fa87531bea 0x23e400c8c6d0a26 0x1c02188f70042) (w 0x23dc6a789028047 0x9c21489d4804f 0x1c0118a4511a6 0x31b428988a50086)))) (q (q (q (w 0x8436388f90032 0x146c2878c6c800f 0x145c2858c6c8033 0x8400c800711fe) (w 0x241c80188f6800f 0x24142fa8e890047 0x142c47e84a5000e 0x1494452851711f6)) (q (w 0x1a7a021c02111fe 0x15a445e407f8b7a 0x10fc32d87030842 0x176c808807f0c4a) (w 0x6dc0ba40898bea 0x108445e832b02b2 0x18cc31887030446 0xa459240958c4a))) (q (q (w 0x2542fc85fb0d42 0x148432d865d08a2 0x37ec29a8089014e 0x17d474489070dc2) (w 0x23f4252875f1666 0x241428b88fb0a16 0x2563638021000e 0x2542f685e300fd)) (q (w 0x10c6fd85350112 0x2ccc74489070dc2 0x24142fa86c70ebe 0x142c47e84a5000e) (w 0x8447f851711f6 0x17ec0eb899e8087 0x106c56a8643075e 0x184c10e81eb07aa))))) (q (q (q (q (w 0x1fe2fa8af90c2a 0x17ec0da8f5702d5 0x22f4312888f0bf2 0x216c40f86831bc2) (w 0x23dc13d852d0fc2 0x149445285f51bf6 0x30bc46989030c46 0x142c021807f0c8a)) (q (w 0x1b1c47f85170a42 0x24140108b5b014e 0xdc3c14089800e 0x704262881913ae) (w 0x12942fc85fb0726 0x150433386f6806f 0x5ec058833b0656 0x2ff445e81b702e6))) (q (q (w 0xbb401b86251ba2 0x180c04488e51702 0x23ec47e84a50bea 0x188c29288a500ba) (w 0x1fc61788d31206 0x145c290850b0086 0x2d6c05386c711fe 0x22600389050042)) (q (w 0x7c5eb809b111d 0xebc3fd83930476 0x10fc40a8ad50c86 0x2e0401b89991ba2) (w 0x229402e88fb11ca 0x7e2a289030c46 0x15e42fc8e650bf5 0x207c34188bd0c4a)))) (q (q (q (w 0x9ec29687e110b6 0x176c00f8dfb11ee 0x17d430180890bbe 0x23f429288a5120a) (w 0x30bc46989030c46 0x142c021807f0c8a 0x8447f85170a42 0x8a00fc6c7000e)) (q (w 0x241400f87630e92 0x129429288a5000e 0x145c47d850b11fa 0x22f200fc02111fe) (w 0x3aac4728fa10976 0x17942ee8d650886 0x24142fa86d30ec6 0x23ec2858521000e))) (q (q (w 0x7c01088ff0a2e 0x22f40da8fa0806f 0x2dac25d888f0a8a 0x2e0447b8315201a) (w 0x291453580a711ca 0x1b1c481803716b6 0x14846178007120a 0x1494452851711f6)) (q (w 0xde00f802111fe 0x1d7c7448a6b0045 0x23f4252801f006e 0x149428588fb114a) (w 0x17d436388ff0a2e 0x7e00389050042 0x11344728f3d11ed 0x1b1c5ad8a4514d6))))))))) (q (q (q (q (q (q (q (q (w 0x8e00f8007120a 0x393c332887d0081 0x239479e8315114a 0x17e42fd8393039e) (w 0x241c3b0868d11ee 0x191400389051d12 0x8c2fa801f00fa 0x20c47348fa0806f)) (q (w 0xe4c1d78e4f0872 0x3e82020ceab0aa2 0x189421f8b1d030a 0x22f40208d3f15aa) (w 0x11e44728d35062a 0x23f422188f91d56 0x24142a886651c76 0x8c3698d65003e))) (q (q (w 0x240c2fa80070042 0x10647b88fb006e 0x17d47ed87771d55 0x268473a89068087) (w 0x39ec47b880f0e96 0x22945c088fd1e7a 0x1fe47285270a1e 0x3c5c5b885131701)) (q (w 0x79c1d88a010092 0x1d2c0718dff0442 0x23e423c85510d8e 0xebc20d83931206) (w 0x1f4322804300fe 0x1b4c6b28905003e 0x23ec01b80210046 0x2292044c5f5000e)))) (q (q (q (w 0x23dc02080959e7a 0x10c472801f120a 0x17d401b86d31aca 0x8400388fb0046) (w 0x18942cf897e8083 0x2244838d3f0dc2 0x23e423c80410e96 0x3594481804300fe)) (q (w 0x154401186d3006e 0x1c482802111f6 0x17d400f807d0c8a 0x220c4ef853c8047) (w 0x241c4818e7508f2 0x1b1c535874b0ec2 0x1f43228007120a 0x147c45285f5003e))) (q (q (w 0x141447e851b11f2 0x37ca01bc0210046 0x1bd46b388e50552 0x1f4c26581c1039e) (w 0x22142fc85fb111a 0x1d9473a865b0d1a 0x1c48286c7120e 0x7c03e86450b82)) (q (w 0x8c28288fd0bea 0x10601b88f70042 0x4e2021c60b06e9 0x295c00584b309ba) (w 0x10c135827f111e 0x2c742a28559117a 0x14dc39640438666 0x17e444684d30996))))) (q (q (q (q (w 0x239418a80430c4a 0x6a43228007120a 0x147c452803711ee 0x1cbc09e85050886) (w 0x11e42fa807d0e52 0x1b4c0208ea51206 0x8c28d88f9003e 0x90c09b40438042)) (q (w 0x10c0e789fb0bf6 0x110c0208ea52046 0x141400385f50da6 0x3dda020c0210046) (w 0x375c4788043818e 0x152408585991142 0x240c23c8d63163a 0x23dc47283150352))) (q (q (w 0x39d2044c625120a 0x3a2448386e11942 0x241447b86250112 0x25e415d408991ca) (w 0x221443f87d31572 0x16345ab409b9cea 0x240c18184790a86 0x241c32c86cb1566)) (q (w 0xec423184210136 0x7040e582011672 0x17ec26983a70996 0x239418a80890bf2) (w 0x6a40208b5b148a 0x23e447e803711ee 0x147c28d8505114a 0x241401086c70046)))) (q (q (q (w 0x7c03e8645000e 0x2b7442c40238bea 0x4bc66585510dbe 0xbb44098a6711f6) (w 0x180c1b2827b062a 0x17d403e86450d8e 0x240c472802311a6 0x1b4c0038905003e)) (q (w 0x1bc409d40378042 0xad4477404195fe 0x14054821f0276 0x146c0208f990012) (w 0x8c00380210d8e 0x199c09e871d0cb2 0x262fa801f00fa 0x15445c08e091cf5))) (q (q (w 0xba4452800911f6 0x196447e803711ee 0x1c482801f0e3a 0x13b41818178806f) (w 0x1bcc4cf8737087e 0x28f2020c21f06be 0x17e41c984391b36 0x10f402082230c7e)) (q (w 0x17d403e86670d8e 0x22657484c88083 0x10456a8393023e 0x12ec3df88bd060a) (w 0x23ec23c85511702 0x14146d488a511f2 0x29c01b85130a1e 0x842fa86c70da6)))))) (q (q (q (q (q (w 0x240c472802311a6 0x241400f871d0cb2 0x9c47c4037800e 0x84289850f114a) (w 0x10601188d3003e 0x1ca40208009025d 0x196401b8b5b0e96 0x1f400386c70e3a)) (q (w 0x2601185f5003e 0x241c4728f5311ed 0x7c00389050012 0x23e467a8c24806f) (w 0x135411e817b114a 0x267c11f851f0a36 0x189447d85f90bf6 0x1c0437f85450aa2))) (q (q (w 0x188c77c4041917a 0x1bec47d851b11f2 0x1fc47d409b8aa2 0x26c7b288f90a36) (w 0xdc3b089030082 0x1b8401188d30042 0x277c440885d0b2e 0x21f44bd8a7b1106)) (q (w 0x17d403e86451cea 0x2414004890711ca 0x25a01bc01f000e 0x223c821899f2022) (w 0x11ac0c281a70c4a 0x1b847b189cd0dfa 0x22f444189df0b2e 0x39d443e897b14f6)))) (q (q (q (w 0x1fe48388e50c8a 0x5d404582fd0445 0x223c612838d02f6 0x240c062865d19ea) (w 0xc1403f85450136 0x234c1748041114a 0x21742cb86e10046 0x22f444189df1102)) (q (w 0x39d443e897b14f6 0x23942fa807d0c8a 0x29c00f8009120e 0x2414010803716b6) (w 0x154447d4041800e 0xbb418a88130e02 0xdc5ad804111ee 0x1b1c73a887d12f6))) (q (q (w 0x8c2fa807d0c8a 0x241c370801f11ca 0xde00389050012 0x10cc07186a10cdd) (w 0xa410e83af0836 0x1062fc9043133e 0x7040208625093d 0x2e0479e8b6111ee)) (q (w 0x141445288fb0aa2 0xdc47e85130a1e 0x239400489070dc2 0x1f400389050042) (w 0x2601185f5003e 0x188c1d88193158d 0x1d844818f9708f2 0x1c3638dfb1cee))))) (q (q (q (q (w 0x1742828009003e 0x144c452850f11f2 0xde01188d30042 0x23ec01b847311ed) (w 0x143c28288a511f2 0x1c48280210a26 0xde01188d3003e 0x180c82481171e9d)) (q (w 0x17d400f807d0c8a 0x2d6c2528007120a 0x18945da88588083 0x11e431189a91996) (w 0xb94020890304f6 0x170401088f90a52 0x17d400f807d0c8a 0x2414004802311a6))) (q (q (w 0x23f447d84a5000e 0x20c41024041806e 0x20644eb802b0f2e 0xe4c1fc84c11c46) (w 0xec401c407f894a 0x108c1e68981198a 0x1fc69f8ad50c4a 0x545c780bb0616)) (q (w 0x234c2fa86c71206 0x241447d803711fa 0x6a401183db000e 0x840208527114a) (w 0x18ac4834015803e 0x22940d480151d12 0x8447d80410a4e 0x1f43228007120a)))) (q (q (q (w 0xdc47e85f5003e 0x241c2cb89cc802b 0x23e40d480271d12 0x5428f851b114a) (w 0x1f4322802111ee 0x8c46985f5003e 0x39ea00ac03711fa 0x146c45288fb088e)) (q (w 0x277c7b288f90a4e 0x165c43e888313ae 0x1d8448389031cea 0x229201ccdfb1cee) (w 0x54352852701ba 0x2401b88fd0072 0x7c2fa807d0c8a 0x1c48286c70042))) (q (q (w 0x11e43118f848083 0x240c13d804111f2 0x5437089070cb2 0xe447b802311a6) (w 0x1914004803711fa 0x241400f85f500fa 0x563638021000e 0x1c7473b8659004d)) (q (w 0x2401188d3003e 0x146c47c851f114a 0x65c45d40278042 0x1f432284790c46) (w 0x420c40378bea 0x4b423680d50f7a 0x367447b81a90b9e 0xd04111802b055e))))))) (q (q (q (q (q (q (w 0x196c32e8d2f1f32 0x277c60880371206 0x100455c8ac310ba 0x220444187e70f2e) (w 0x39d42cb888510fe 0x23f402e8027120e 0x141407988a511f2 0x23ec45e851f0a36)) (q (w 0x15442ac85490aaa 0x843638603002a 0x1f43228007120a 0x8c46985f5003e) (w 0x3b4a000c009056e 0x3f5c0904007860e 0x3d4c45b400984da 0xaf405c879c802b))) (q (q (w 0x1d54285849a803f 0x8e3538ce88043 0x3baa013c191183d 0x32a40274037862a) (w 0x1063cb8b628073 0x1f1203ec4930be1 0x8c15e407f8632 0x22e0c886068047)) (q (w 0x32b204bc77504a1 0x33841fe409b8b02 0x17427d81030772 0x2b02052c4790147) (w 0x3d0a053c59f13c6 0x66410d40a98216 0x189454440af8b32 0x21dc58d8ce90a8a)))) (q (q (q (w 0x125451387d30fbe 0x402058c3150dc2 0x3b7c48240bb8322 0x39ec48240d58006) (w 0x16bc53c40e38006 0x40616f8cbe81f7 0x45e257850509ad 0x40647280f30201)) (q (w 0x47e2a486e31dc1 0x17aa090c3112069 0x183c4724125824a 0x2bcc7e38aac825f) (w 0x4e65e78be4826f 0x3b04072806904c1 0x29a09dc51305ca 0x1cfc13340a78332))) (q (q (w 0x6b409d88e4827b 0x149c2878f668277 0x1b0426882d682ab 0x24c11c808c82b3) (w 0x6d403e408d8132 0x24e0da83f680fb 0x266487850b1219 0x3c920b5cd871135)) (q (w 0x323c2e541738c9a 0x5de18389e682eb 0x283a0bcc0c51211 0x2b3a0bdc12b0172) (w 0x406a0cbce6312ae 0x1d24149407d80fa 0x1d244158e3c834f 0x117c2c541cb8a42))))) (q (q (q (q (w 0x35b466987330836 0xe847098d5c83a3 0x18942a2855d11f6 0x21f44bd8ce90e02) (w 0x241c47b86e11616 0x240448188bd12d6 0x368c000808311ca 0x23e42c681a703ab)) (q (w 0x20c47241e7920a 0x7ae585890083d3 0x24044838edb1f11 0x69c481858d0002) (w 0x11429141ed920a 0x176445281ef80f2 0x7b42268c050bae 0x79e0f388f90a42))) (q (q (w 0xc54472808311f1 0x23da041c90503ce 0x7b647c81e79b46 0x3a8447d40838106) (w 0x1acc36488fd0006 0x1d5447c85210daa 0x17544c340838106 0x1abc358900714ba)) (q (w 0x23b40008ed90daa 0x2cf2100c75f0a42 0x9ac47b89070dc2 0x241431285f70422) (w 0x385c4fa88e50402 0x1d7c0338bf5008e 0x19cc06281a70a42 0x3cc435042058106)))) (q (q (q (w 0x1ac424a88ed040a 0x20c290875f0daa 0x87e0d38906840b 0x87c3708ca10e3d) (w 0x24144fa88e50b1a 0x1484041875f0402 0x3584322862511ee 0x33f45fa820b1786)) (q (w 0x19cc0628001040a 0x20c3af8a3111da 0x82c5e142018a42 0x816230846717ea) (w 0x17c441382990841 0x81424a8201030a 0x20c3af852111da 0x113436d408391f2))) (q (q (w 0x23e429086f913e2 0x27944e942018ce6 0x24143aa85730156 0x148404182010157) (w 0x1b247b3420191f2 0x8163aa90410daa 0x16ac447819517c5 0x3fc0f7849706b2)) (q (w 0xbac2908aed1e32 0x16ac0ea40ff80f2 0x356447e80ff0362 0x148415b8315074a) (w 0x7a417589050ce6 0x240207fc8f9034e 0x229407f81d58002 0x23e42908201040a)))))) (q (q (q (q (q (w 0x113481040ff83da 0x148407f8fcb1166 0x3fe0d3890711f2 0x69e17180e11059) (w 0x3c6a0f6c57518cd 0x7be1ac8dc913ee 0x44808201862a 0x81610f80ff1206)) (q (w 0xb0c35885450edd 0x125405882c50bce 0x1b8418a82050ebe 0x23e42908083120a) (w 0x2c607f80cb043e 0x1d5436a86c918d9 0x79c47c85210162 0x2c647c81e911f2))) (q (q (w 0x23ea0f3c7550da9 0x31f42f440b18162 0x15942108481062a 0x3fc47b88e50ae2) (w 0x23e46d1821f0106 0xa9c10a40ff8162 0x2f7c11e808d03e2 0x136c53481a707f6)) (q (w 0xb8c4348a170016 0x14846d1800101fe 0xf1c24085750df2 0x1594210846511f2) (w 0x38fa046c0b10ae2 0x1be404685e113e2 0x223a046c0b111f2 0x2a07fc9031bb2)))) (q (q (q (w 0x23425984cf189a 0x10842408ddb078e 0x2c429085710aca 0x12cc6ae408d91f2) (w 0x69e03880670016 0x7a61d08b511875 0x2c40468521034e 0x21ac550408d91f2)) (q (w 0x15142ba88f7030a 0x1d7c2278eb513ea 0x148410f8da3011a 0x2ac04188f90162) (w 0x23e429080830162 0xe7c6108c5e8107 0x47433a408d891a 0x2ae3708551094a))) (q (q (w 0x2c60018aeb1209 0x35da08ec6c91695 0xcdc47241a78b02 0x81616f874e83e3) (w 0x82e2858e951d4d 0x436285b11ad9 0x88657d8f88843f 0x1f5447242358b3e)) (q (w 0x8f653c81168473 0x1a944e6423f86ce 0x25d42318aca8487 0x3032122c6cd0b76) (w 0x2d44210426181ce 0x21ea134c48b0902 0x14ac21242938196 0xa9e1db8f5a8533))))) (q (q (q (q (w 0x2392154cbff11c9 0x1d247ba40f381e6 0xad62d984868567 0x2ca15dc6c51c7d) (w 0x283c04740b38a92 0xaac1258f1e857f 0x152471983750d5a 0x25dc3f282bd044e)) (q (w 0x1e343ca8a270f6a 0xb1e0d483150f1e 0x239216bc3b71afd 0xc545b540e581ca) (w 0xb1c2aa87b485bf 0x189c58e42c78f1e 0x16e440842e388ee 0x11e45ce42e5883e))) (q (q (w 0xac615888e485eb 0x1b6a17ecd0f13b5 0x2c82181c4d90d66 0x293a18cc6e30a92) (w 0x268c53d432b93ae 0x6547b543339f12 0x68c35389e6866f 0x59a19dc313162a)) (q (w 0xb7447241678eb6 0x206443b8b6485bb 0xd2c3cf81648697 0x72447241658aba) (w 0xb4616888e48393 0x239216ac2d511c9 0xca447242d385a6 0xcd619a88e48653)))) (q (q (q (w 0x2392076c0ed11c9 0xadc07b42d985b2 0x36606c88e481ef 0x2392070c0e111c9) (w 0xb3447240e981d2 0xb3e16788e4859b 0x239216dc2db11c9 0xcbc47242af855e)) (q (w 0xcc619888e4865f 0x23920e7c1cf11c9 0x75c47241d383a6 0xbb615b82ec83af) (w 0x23920ecc2b703b1 0xd1447242cb8596 0xd061a088e4868b 0x23921a5cbd111c9))) (q (q (w 0x2f54472435f955a 0xe0e5ec88e48703 0x23921c6cc2d11c9 0x321447241198232) (w 0xebe4d388e4874b 0x23921e2ca1711c9 0x367447240ef81de 0xf3e73788e4879b)) (q (w 0x38521e8ce0b11c9 0x330c47243d3856e 0xf8650c88e487ab 0x23921fbc8d911c9) (w 0x1a447241cd839a 0xfe669888e480d3 0x23921fdce7711c9 0xadc78444019e92)))))))) (q (q (q (q (q (q (w 0x109615b88a28847 0x2392214c2b71fb1 0x28544724437908a 0x10f65d188e48877) (w 0x239221fc56111c9 0x23d447244438f72 0x113615b8b10888f 0x2392227c2b7175d)) (q (w 0xadc4f040f581ea 0x11867db88e488a3 0x23921d4c3a911c9 0x333447244659bfa) (w 0x120615b88f288d3 0x3dc2245c53911c9 0xadc6d64493856e 0x126e5c388e4892f))) (q (q (w 0x386a24fc2b71d21 0x3b4447244b5856e 0x131671888e48983 0x39b2265ce2d11c9) (w 0x4dc47242b7856e 0x5660ac88e4826f 0x2392102c20511c9 0x449542b38566)) (q (w 0x133e0e182c2899b 0x29ca268c0c710a1 0x203460f44d38dc2 0xd6413f837089bb) (w 0x122c35e8a8289db 0x1024209803f078a 0xe0c2fe43c588d2 0x13c628c88788917)))) (q (q (q (w 0xb8a03fc30b00fd 0x140c61e42e38aaa 0x1a9472e44f3895e 0x289c4bd802289f7) (w 0x14666ab89248047 0x351c25984971379 0x3c720f4cd5d03d2 0x31ec27f45238dc2)) (q (w 0x355c2b885650842 0x102c76689bc89ff 0x16cc25783a11506 0x14242108e531982) (w 0x13fc6ab85710aca 0xb744dc8d228817 0x14b61328c6889ff 0x3dfa29bc6b505a9))) (q (q (w 0xb7409b45398b6a 0x289c4eb8a7c8a83 0xe7c31885f88a87 0x9412081d8873f) (w 0x1acc69585f909b6 0x326c20945618d62 0x15a65f38aa48acb 0x15f22c1c1c10fb5)) (q (w 0x7847c7427d84fa 0x2cd412e86988b17 0x169e8138e9e84bb 0x381c1368317182d) (w 0x1d844f743178346 0x22f419089048b5f 0x38644b48b5e8b63 0x16fe21a85888b7b))))) (q (q (q (q (w 0x714355806f1011 0x171616182bd0386 0x1ed22eac26f1fd9 0x396a2ebc3210ab2) (w 0x12c435e851d0742 0x16f62de8e1912d2 0x2d442b88e5315e1 0x2c032853f0742)) (q (w 0x14742de80eb1c32 0x121624287d88bb7 0xba42eec0bd11ed 0xd9c66e86db0daa) (w 0xe84130851d08b6 0x103c2de853f086a 0x3ac70c800b00ca 0x116e1d085bd0a3a))) (q (q (w 0x686418847f0341 0x2c032845b0825 0x147407583a11c32 0x33fc209445b8b7a) (w 0x3ac70c800a8bbf 0x8522f0c51d0b7a 0x178e81d82eb0d2a 0x158436a85dd0db5)) (q (w 0xd2c1ed80b70bc6 0x10842b5867304c2 0x3ac2ef8483086a 0x11c2de853f1c32) (w 0x116c28e8065081e 0x33ca023c5e10742 0x17e455586910412 0x1a4406b40658742)))) (q (q (q (w 0x363410486da816f 0x1ec03286b1016e 0x10842588a830036 0x102421a84990906) (w 0x19602383a1081e 0x380c1d08dbb1751 0x6c25a8a8280f7 0x2cea05bc3a100e2)) (q (w 0x9420986010d22 0x2abc73583a10036 0x2340ec401b9cd6 0x317c66d86db0d36) (w 0x16fc62f8413003a 0x6c29984f50b12 0xe8420583c900f6 0x158406b401b80ca))) (q (q (w 0xe841ed80830ebe 0x18bc3a98696803b 0xffc231801d1546 0x6c000902907b2) (w 0x162200dc3a100ca 0x1af4033839f0efe 0x124c54187b1056e 0xe8400d8005092e)) (q (w 0xeb407b4005808e 0x135c26f86bd0966 0x1602383a1000a 0xe7c0338dc30841) (w 0x1af425883d30016 0xe8426b877b18ce 0x120c206401b800a 0x12cc21083d30016)))))) (q (q (q (q (q (w 0x120c203401d8742 0x264454140258842 0x15fc2b68025003a 0x761d080050036) (w 0x15b400e80b70ac9 0x161d080050036 0xe8400284690015 0x942468bbc8037)) (q (w 0x111c35e83ae803b 0xe8400e801a804b 0x223a00dc005004a 0x42c47e401d80ae) (w 0x1a44167860080af 0x2a0c35886d50db6 0x6c0058bbd0962 0xe840028469004a))) (q (q (w 0xb3c3488cf280cb 0x2ef40328aab0bf2 0x6c258800b1506 0xe840028469004a) (w 0x6e2ac88bc800b 0x374a002c51b0009 0x184242402581be 0x25dc4d089ec80c3)) (q (w 0x1ee18a84dc80cb 0x39ac1ea80e10015 0x165c32382528107 0x77c0ee8e8a811b) (w 0x20fc43b860d0fa6 0x191c37087b50e02 0x166469340b78642 0x5845cb40df8216)))) (q (q (q (w 0x114c0a040c98192 0x1bf435280dc81d7 0x32412840dd8c4e 0x277c00680968193) (w 0x155406e400d8f2a 0x2c0c5e4800c812f 0x3b5c4be8096801b 0x3b3c57b40978b32)) (q (w 0x20bc5818ed71106 0x191c03284e71a16 0x19206ecb8b0b2e 0xd6a032c5970c8e) (w 0x16ec53c40f78b3e 0x5862828ed88283 0x8fa104c9e91fa1 0x37a41f9423f848a))) (q (q (w 0x301c1ac844a848b 0x4f6362813c84a3 0xd12129c185168d 0x1c64353830512e6) (w 0x16ec1f842618e3e 0xb3e23c8e0e856f 0xf5a1a5c46f0d01 0x1b24285811d154e)) (q (w 0x179c6e783c2823b 0x3e3a1adc6b909ee 0x19f2124cc510492 0x3c0c33e439f97da) (w 0x3e2c29c8420875b 0x420f811c875f 0x112418a8298823b 0xf4e36481e68533))))) (q (q (q (w 0x15dc51443d58a12 0x19b4211871687af 0x1dcc00443d98dd6 0x16644ec4009962e) (w 0x22ca1f8c4a50aa2 0x1b8c6ee43ff9a26 0x315c7a38f34880f 0x171460980cc8813)) (q (w 0x1aac15582ad038a 0x33631082bd0586 0x23ea206c5451349 0x3ec44664447997a) (w 0x2f1447d4449935e 0x275c4bd89628897 0x129418a8aba88a7 0x3a7c165885288b7))) (q (q (w 0x73e0e788d28597 0x106e20d841f0b0d 0x1e4a121c24319a1 0x26740968605176e) (w 0x9ec30f805d0efa 0x32c048441f8352 0x118e62587228123 0x118210bc21711a5)) (q (w 0xb4a0ebc0e903ae 0x1b0416944838d7e 0x5ae5d5816a890b 0x2302246c3811711) (w 0x23f2249c9190aa6 0x20f468b44998752 0x2c74351882f1a66 0x258cae10ba2))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,231),(1,16979255381),(2,16174981321),(3,11363577191111498047513),(4,53174799220542074362465852181838970886),(6,583945313115931872794315999952276073660434),(9,257520848090864494397089906696),(10,76772397918730644395302936),(12,16980320457),(13,85770296369245),(14,1261087063252606998),(15,762589200042668544762002481158),(16,139103322202327),(17,126035128867268016761905172),(18,972894630990553235),(19,11806425149670160670745),(23,1157518019946799189),(24,572010483352567861),(27,4686035992508765741081),(28,6490685544094246522600269032103968),(32,1950141653927010324),(33,27203708975707365537128454),(34,534850852836352805511755931784),(35,14295834777),(39,122113314269304000203890720),(42,1842034374364053553),(43,14361501719),(48,7969925795479465107591),(50,124826276857168573766492182),(52,65288783381669163299807284),(55,108203030288100962167283753),(58,85767611654165),(61,309519165370242854677112946708),(62,633902377437140877203553362065),(63,1842040971433844782),(64,761165517469425716),(65,968391031362994228),(67,15089778950056423038980),(68,1481734860644581396),(69,34155364430349063527014408),(70,314474553079777631738553622560),(71,10330415389651463372805),(72,25691887514817985297719318),(73,77379554481080116186423441),(74,5608373201693143736373),(75,37783101264014817846624281),(76,977386678698819648),(77,1139528917520195732),(78,279807697917532493240246542368),(81,334873742567327671813788356026367459196953),(82,334873742567327674534129781137508701306905),(83,572010484359241776),(84,3579060207452598640665),(85,314474553079777631738218061849),(86,29319845686869884097708052),(87,34155733464316877956677673),(88,1531271707766267924),(89,4612122917624860950560),(91,172884213875440686623952910831251076915220),(93,38386863053417298377515028),(94,9482761462708102701121),(96,1002816059321899812604786917382),(98,12952928328),(100,58491711198744486430295590488705859609),(102,59489200073338491438781840408640299028),(106,53332153114649),(107,140753998880969),(108,84122639949876),(110,172884047721938735815817093298474983850006),(111,37782510945686459863269401),(112,117107988783156),(113,1531277205459083284),(114,86321931657268),(116,84122639835188),(117,103373488217656165558485017),(118,117108257234996),(119,86321663098932),(120,117108525670534),(121,117108525670452),(122,117110337478708),(123,210015244525627),(124,980554901272057160655507292189),(125,8302039254097997709509),(126,4686036004053637832729),(127,11806997150253881720857),(128,959372834509135924),(135,34155733401252737667211269),(139,120960709206212),(140,963868736682508340),(142,123709756727496),(143,4612122919274396909628),(144,2576145827663652890331965334962229),(146,77380661308244735986761873),(151,534855084593248318369779728436),(155,77380661164109752943386676),(156,74357461319994025059098759),(157,968360241816281140),(158,140204712902876),(159,1153060607928680605),(160,9408843900169972523205),(161,1013428673615740952),(170,1139530016965074968),(171,631415919036265033522105000068),(172,8744716073670656098356),(173,105562780213273),(176,139104395911381),(178,37782068079683264107937804),(179,1139543211641413805),(180,9076811512392852299977),(181,1080973871396167761),(183,4685765755087962161160),(184,66800715545543184231907476),(185,314474553079813667132507897902),(186,38387453493361539474243616),(187,19647332230744382502076436),(188,109958679560256),(189,983009018693428305447843184661),(191,1112510068736827593),(203,34155733486817281222803473),(208,15348200029416728010769),(211,9335025395928023670917),(228,95119098552372),(229,1148541613527793821),(230,959372834844647476),(231,11073388584),(232,2854842515301932198114110859174158771685064860),(233,11611185204),(234,102),(235,869298092444262452),(236,774711505958502453),(240,34156250045217882449068076),(241,874017103607259134218628964361),(243,139104731537624),(244,557139516568452745383759773749),(245,14094348370055569219678),(246,1013428677709635731),(247,38388006967746290789089305),(248,106115556941876),(250,1000293939306747561356342763552),(252,7464206540028564911541265600159783),(255,99136086640987943144570948),(256,38388006967746290789031961),(257,279807698323500492044639010848),(258,1148550409083945012),(260,2576145825246059586599376894042144),(261,9445746397715669622944),(262,85771571437601),(267,828759099466383400),(269,279803768797938281253037219872),(271,1153061708447359195),(272,314474553079777631738687881296),(274,257509664014224383754369138696),(275,96725429056282854917668884),(278,38388006895661207014055961),(280,11363685274753373151252),(282,38388006967746292936835152),(284,140751783796788),(286,990911779219087566),(287,633902378470149538135724957906),(289,314470019017617731374547206164),(290,11843278113668143300616),(292,945894393560854487196821233711),(296,4686035992508765798432),(297,5940423615963669733436),(298,14093884498192760496175),(300,77379554490087315307241629),(302,633902378470275652670730371261),(304,520002637065065695352271441937351114924057),(305,1080990367828746281),(306,9372026984761090752713),(307,9445881522749001416924),(308,123709354025161),(310,11806488200064071442464),(316,11806479192864413949969),(318,2292184663456931943279523587686417),(320,18610672678221916912980718385530798089),(324,106115355779217),(326,132503634845841),(328,534855084150508433008705609864),(329,6896712539471997906047566522613785),(330,1720444883154198590),(331,314470926228473254314601037868),(332,7708107968795214563182757754085408),(338,348491517940618170734860895817538190180496),(339,1022627332334852472087108984872),(340,1013428127953821748),(343,12550823988),(344,12013690932),(345,9408947486809759359028),(346,8892344074404938571983),(347,1148557009107017943),(349,140754602959061),(351,983009018693428305447843151877),(352,37782326446705681499455508),(354,140753998979273),(355,46691668908190594248489443575610941460),(356,1261055728781828104),(357,9335137985368885076020),(358,103916265185332),(359,106390084321065885277790281),(360,846777896962129972),(361,846777896961998900),(362,828760198978109492),(363,31133418937806000879116320),(364,846777896022474804),(365,106115288604724),(366,106115288473652),(367,4612100396326712680468),(368,28412966809682178847457300),(369,4612194978516762591264),(370,77078097834465200302645448),(374,864792844556238901),(376,126035017979635242799349786),(377,14363033724),(378,106691873013579375486484548),(379,10330361342607443001361),(380,19647258394216945212899348),(381,4685981961959768596521),(382,309514329740872988338835390496),(383,15790975927630359339028),(384,14430150840),(385,990910679573004436),(388,1819489987679600669),(395,53171695937603870008635611007513075741),(396,4612122919274396745760),(397,4612122911576070422557),(398,11363433064927097757716),(402,32945590051500394952376348),(403,886453928013460644046087454743),(404,106115557187636),(405,15385021453372368724041),(406,314465182133603519358027694100),(407,103916399468596),(408,139100906020916),(409,314474553079777631738687561757),(410,106115557072948),(411,38388006967746290788990993),(412,28413151353713248545480726),(413,37782510824075525559132180),(414,38386973855492675073212436),(416,103915527053364),(417,16980050046),(418,139100905775156),(419,139100905914525),(420,1148557009174143191),(421,111225344864161882050256969),(429,42540387359063845367267926364443574487),(431,77378373754333814076874804),(433,12886466733),(435,139103053717710),(436,140750978818201),(437,139103322169528),(440,314474552378630200908149293088),(443,9445746396615687774361),(448,1022420481855488052),(449,1022418281489924148),(451,217707194990636),(454,9335025395928627650612),(461,6652887866916055009955721760522244),(463,572004987136647197),(465,9371905340287721914396),(466,972894630990471220),(468,14429659188),(469,29319661241973535297241117),(470,47834460495901),(471,633902377437149885506078302368),(473,7707625168250515353193384054734892),(476,240188780329932554224498057238),(480,240188780329932567419241570324),(481,119860794851527),(482,7969952820925855989812),(486,869298094122106932),(487,140751918014516),(488,8117436673482284015668),(489,139103322177751),(490,139103322169545),(491,9445872508951267483836),(492,348491518001465399547181101263222794846261),(495,15101272088),(496,990910129816936500),(498,29319919505397767626555414),(499,1139534415213011077),(501,812186592599899358982828531782),(502,255041944922882352690147565590),(504,4612122915425703559188),(506,99135754491495030840303621),(507,117108995465268),(508,1153060607123234868),(509,17114341428),(510,257515709381291294091886379016),(511,594257162724064806676216750104),(512,1112492474402897972),(513,4169401057655868694553),(515,1711436583985127484),(516,7139717694814464693846780294823968),(517,123709488275657),(518,8154032906457613606972),(524,224306412503116),(525,1008927826794635420),(527,279805582297348167637781389332),(529,864795044049289269),(530,702645110458195989),(531,37480131907821365780660252),(532,8855121764102300934165),(535,139104395911369),(539,9113646445497033195572),(541,846777895552704564),(542,1153038066262548532),(543,1139527816062410804),(544,118210990121012),(545,140750978490420),(547,138552692973661),(548,1135023664799686749),(549,116558702321757),(550,7084410015748688412725),(551,9334737104521325355032),(552,5756068781163868618805),(553,15385147566806989971524),(554,63473212974271282773939517164658049068),(555,968384434159108228),(556,4685981958111276752969),(557,38388006850642805409718325),(560,7121289979352054923316),(561,38387896201690913408499734),(562,123709488111668),(564,972894630654926900),(569,37782510914153566225899545),(576,9297843628468399939605),(577,1022420481855356980),(578,950362887817429044),(579,8892344075504718643407),(580,123709689569425),(581,882806693041438772),(582,64080447983982726102556724),(583,119860794826897),(585,7822320292946741272648),(587,702645114753835061),(588,10268360756),(589,846777894948618292),(590,1265547233580154912),(591,5111761502976050173704969630416949),(593,9335025395925070274581),(600,20771479601469491091355120411930378272),(604,314474553079777614144353992736),(605,68725181423645),(607,3579078225700204052500),(608,135256105033780),(610,8006846298077017702452),(613,869298092444377140),(614,14227914836),(615,11363464594522804396052),(616,11363433067675876794373),(617,38388006895661207953580057),(622,2535581002713029497046704324870164),(625,1261055728781828116),(628,17181638782),(629,1540282755446259737),(630,314474553079737081747573309457),(631,27808430103891370167140360),(632,8301994201055535243412),(633,1148536116775346377),(636,77379554481079565893968025),(637,4612122919273859915805),(639,9334921780143392882740),(640,9076811516241478590662),(646,99135717629532080812924953),(648,487303126885849985666127102890798314111020),(652,9371936899574268936264),(657,945824578020953225473837973548),(661,1711436584253612092),(662,9372026980363044241609),(664,27204041057644087159070738),(666,12953526324),(667,1112490274037334068),(668,77380661308242536896782496),(670,1585336894332993561),(672,77380661164096558334091316),(673,15384998935372755279892),(687,29017651170518961356374044),(691,99136086636478846428848196),(692,7969957311328592011397),(702,279807698175895012607363776544),(705,940899719710343961198251704357),(706,9298167940976609992911),(709,59485447827562119218148078881163542566),(723,626470505481354477510555344949),(727,132505446916249),(728,138548934582325),(731,77380661308242536427020448),(745,1153060607593136285),(746,111225344837137533896089641),(747,15385147560757058314260),(749,123709353959577),(767,140204243165400),(772,2292169803037640233525732337393672),(779,17114734776),(781,279807093712908628154984661040),(798,1153060607996166317),(810,14020088513050473570349),(811,38085258954455229361668140),(821,77078356133924276428005582),(826,38388006967742993730805780),(828,1387141674538803220),(829,6653432569299380998138330962509873),(830,8322211925),(831,2576145827361974932342054689685536),(834,123709085523984),(835,85770296336469),(839,132505648423105),(872,128452537766629506290098193),(900,106115557081140),(901,29319845686869884097691656),(906,9445872508950931685533),(912,269898132273188613892830797868),(915,9445872513898264248477),(922,4686035992508765642769),(924,1153061708313116862),(925,1720444885033214014),(942,2535558721303479567159450793091080),(947,2804229396311381688324),(948,213856219611140),(949,216055242866692),(950,218254266122244),(952,213858904293420),(953,222652312633348),(954,224851335888900),(956,29017651143494064922656795),(957,990910679572783237),(960,11843318661460032880688),(962,314473646385435442613234032681),(963,139103322153144),(964,4990042280206309504225034221305990),(965,12987079838376621506589),(968,3449113),(970,3514649),(971,3547417),(972,1139529467276009619),(973,3350811),(976,45943867127310719434227736),(977,3547423),(978,3252517),(981,3252519),(982,730469250679116152126979588102),(983,12987070831176628543513),(986,15385147558008749203476),(987,3481897),(990,222657145061452),(991,4612122914324513988633),(992,3252549),(993,8302007721202883371144),(994,224854020571180),(995,693273625967052098185692708889),(997,279805582297442755326731616278),(998,240188780772654411993527296020),(999,139103322153148),(1001,3547445),(1003,1711436584052031547),(1011,3547457),(1012,3318109),(1014,1148541615004664012),(1016,1139531116745236676),(1017,38386900045993434027507756),(1021,3481929),(1022,12987503185538090344480),(1024,4612068869479718101021),(1025,1148557007630491841),(1026,217709342736460),(1027,1134992872366907445),(1028,762589200042650530362150666244),(1029,9445872513898600054941),(1035,37782068102212808392048669),(1037,17114603736),(1039,11806479192864883712025),(1041,279803768797938268057018507284),(1044,123709890871453),(1051,12544348973408069525572),(1052,76171182090807096301387908),(1054,3383655),(1056,3449191),(1057,3481959),(1061,6491064345282606308354490246627353),(1065,1139543211104600248),(1066,702645111263600673),(1070,3481969),(1071,77379554476576516559077533),(1072,17114833112),(1073,77380661402831324217827543),(1074,17046183999),(1075,9335065929974743187604),(1079,135254426984500),(1080,106389641527147772022104089),(1085,6896712539471997906047565113270292),(1092,1013398437112283152),(1093,77380587498735597725876384),(1102,232759023736076107084845989908),(1116,38388006895679902000087060),(1128,4169401057655868563476),(1130,15385147558008749203492),(1133,232759023736076107085114449942),(1135,1139545959950721177),(1136,11363577184513824161817),(1137,37782510954693660795731988),(1139,10367579129515149434912),(1140,7379368705414207340568),(1141,89464347903048400192700433),(1142,132506252288184),(1144,3468379739159299039239),(1192,12618036868861838114889),(1193,12618036870511105556559),(1195,2892057),(1196,1139527267380559984),(1197,77380144799410672321093833),(1198,106113140654152),(1199,77380587593335930254500013),(1202,140200686117036),(1203,131949919068257),(1205,105563585749045),(1206,28412966809682178847457288),(1207,1873533183275270176),(1208,111225787599515054718165033),(1210,9408812373322977894598),(1211,3383639),(1213,3416445),(1214,3121505),(1217,14093884496544566927422),(1218,1153061708313116883),(1219,1153060609606951132),(1220,28412966877251568299933721),(1221,255041945365640239257001074710),(1222,309514328670786163637647212552),(1223,9445872513898264404125),(1225,139652338819167),(1226,1130524467246309524),(1227,1148557009375371469),(1229,9408852906269715611798),(1232,3383679),(1234,4686035995259021303868),(1237,11363757328498918924313),(1238,11363568183911840456729),(1239,954848891298914397),(1240,140204713017564),(1241,141304223498304),(1242,141295566454848),(1243,1153060609405583580),(1244,119307279958088),(1245,119302649348120),(1247,9335137993066607714488),(1248,31133234447846165530722324),(1249,3121473),(1250,141304357945408),(1251,141295700901952),(1252,140204712886460),(1253,886468440103921425847780302921),(1255,1724931989905735712),(1256,140204713099480),(1259,3416405),(1260,29319919527918515348176916),(1261,29319919527919614859722784),(1263,3514721),(1267,19647332235247982129446932),(1269,3449173),(1271,140751784124569),(1272,9298271534214071099593),(1273,1112492474402766900),(1275,3137857),(1276,31133308234815860547723284),(1278,534854480019500388186961190964),(1279,1153060609002840277),(1281,1148541614467752086),(1282,77380144799410671112659097),(1283,139103322153108),(1284,84122639433780),(1285,126455515504777),(1286,3514653),(1287,1787969185918369801),(1288,3320765255823988736044),(1289,140752589611192),(1293,77380587521267341637361870),(1294,9445872497403912134830),(1295,1441256888481480736),(1296,9335025395928627650708),(1297,121510330744989),(1299,3416373),(1301,8855473093258928529472),(1302,9408979020802707284113),(1303,2793781),(1304,16175079639),(1305,89464347903039054343880729),(1306,7969952819276588228755),(1307,864776896871931929),(1309,12618036865012607639574),(1310,29319845709414273399390228),(1311,3514709),(1313,9297843613625530097688),(1316,1153060607592603709),(1317,1837530776884428881),(1320,139103053660317),(1321,15384967400829514850324),(1322,140202229637304),(1324,4685864846377076596744),(1325,89464679944432381115809817),(1327,13024261573393068515350),(1328,12416393268),(1329,703187724824897537175839735820),(1333,140753998717097),(1335,117111210000518),(1336,3121461),(1338,135253420605593),(1339,37783433282875301464145940),(1340,119861063303365),(1341,14020097521897922011165),(1343,279805582297442758076450619465),(1344,12953264224),(1345,972894631594893460),(1346,117108257235078),(1347,13208364209916567248966),(1349,106389641527148872808505361),(1350,38388006922701499764645953),(1351,68626588210679803741823939762308300822),(1352,3579082729299630407745),(1353,1135039062661013700),(1354,15168315597),(1356,12415565848),(1357,257520848017045989605989679112),(1358,86321931657350),(1359,1157541660923166784),(1367,999917329071644804),(1368,8486204919017993150497),(1371,12986944719391476154397),(1372,3449175),(1374,314473646385412919117069566022),(1375,1441221704109391897),(1377,3449161),(1378,257520848090887012944982867976),(1379,257520848017045989606123896840),(1380,257520848090832965900962103304),(1381,9445881522749001547998),(1382,900803498021822473),(1383,12987016787981905371153),(1384,132506252148889),(1385,864776896872185889),(1386,1135039062660972740),(1388,3449129),(1391,1589839396126556220),(1392,37783433305410893599178784),(1393,9371594577066536345673),(1394,12618144956902162448454),(1395,38386973855493776128655380),(1402,38387896215219308503482400),(1403,37480131907821365579317276),(1406,7084252354570109820981),(1408,106390084249001693230407705),(1409,3514711),(1410,38388006895682650913603616),(1411,3320765255824928448516),(1412,38388006841633956014825492),(1413,14093884496544566927454),(1414,12544348966810663755796),(1415,279794096136858633875023380488),(1417,2878034374362090676251),(1419,10330415394599735599109),(1421,1711437685778513980),(1422,37782916796576829731733536),(1423,29319919527907518889558048),(1424,37783433305411993916112928),(1425,12987016787981905764384),(1427,37783433354950489835978772),(1428,314474553079809160784370073648),(1429,15384967400829044949012),(1430,38386973855493775927328800),(1431,314470925933343368481358725158),(1432,10367534088020646502422),(1434,9445881522749001547966),(1435,37783433354935644885319712),(1437,17181630677),(1439,12581147876616525348872),(1441,123709488111800),(1442,1139532216055480524),(1443,4686022485558174384160),(1444,12986944728737727979552),(1447,3800466176181677662233),(1449,279803768023161519357078847496),(1452,1720444884026638383),(1454,15033163863),(1459,1441187618913329169),(1460,15053106167432971141196),(1463,1148557007965921437),(1465,99136086609449551411879961),(1466,1139528917520490680),(1467,135254226051256),(1468,1153054011731345489),(1469,12416524340),(1470,1711436586065436741),(1471,4132561614353581309996),(1473,4612100396326712680473),(1474,77379554359465331444269213),(1478,1261061223655571464),(1479,4612194975767178092576),(1480,17248952384),(1481,1711436584052219964),(1482,15385147558010427047996),(1483,1842001386330562566),(1484,279807093712985204193264795680),(1485,2109568691251538281200733216997384),(1487,141295700902000),(1490,8117346605888185802900),(1491,38387490413869084560539692),(1496,572019281995948105),(1500,124826276857169123924820030),(1501,1143976434672001097),(1502,972891882211803271),(1503,1441187619047645213),(1509,8855473099851636269140),(1510,1035945576267300947),(1513,314474553079782138636850036784),(1517,77380661420849018577494191),(1519,1135012671898640540),(1520,38387453479834795660148768),(1524,2576145825245948775514051426197536),(1525,6004187514353126643102416340590630),(1527,8855121781692070961176),(1528,9408947495607329104049),(1529,8855391997672062066729),(1531,38388006850642804537008153),(1532,954848893111279751),(1533,31133160651856074234175506),(1536,1008885487811174433),(1537,1720444885033402430),(1538,140752589496504),(1540,138548934615101),(1541,309519165997544756919897989124),(1545,31131979875570177766735876),(1548,1585320401323122720),(1549,72543813890236556329541705),(1550,77379554359468630516023453),(1551,11806425149670160670752),(1553,9798975495),(1555,4575283472122610548780),(1556,38388006895683750760792096),(1557,4685909893919564873760),(1559,14563409992),(1560,1148557009375387855),(1561,1585320401255964704),(1562,1261054627055607827),(1563,314466089898014508338383159316),(1564,140202699579596),(1567,9335025395928628043977),(1568,17114603735),(1569,7464560636522284730386103480942672),(1570,12987016787981905797152),(1572,10330505466592283009046),(1575,1711436584052023325),(1577,12987079838376689000521),(1578,9408979020803647135934),(1580,1711436584052072507),(1582,886471457437845056170932953120),(1584,140204712845513),(1586,1148557007630303385),(1588,130857387614409),(1589,99135754491495030974652441),(1590,16980295892),(1591,13208337187766832341039),(1592,1441220604597854240),(1593,115465402853036562720612384),(1594,999917878962077719),(1595,972895727079120967),(1598,1715941281379090457),(1599,1819489987478298665),(1600,257520848090832965900827885576),(1604,108202698242201285109817351),(1605,19647332235236435579551764),(1606,1445673074249859080),(1608,572024229395660865),(1610,13208337187766832455727),(1611,8302034753247350628509),(1612,9445602261634254364733),(1614,1153060609002537147),(1615,1144052852139499615),(1617,7969930299079226704006),(1619,4686035998008135876640),(1620,1824027674583752780),(1621,38386973868998523199995908),(1622,120960709206164),(1623,140203907539157),(1624,29319919527907518755242016),(1625,38388006895683748143300637),(1626,12987070831177568526368),(1632,981902929958609095),(1639,12986944727638283509792),(1643,1720444885033271343),(1644,572017632325673008),(1645,17114734808),(1649,1585320400517718048),(1650,1148538315999994054),(1652,14020088513050138124341),(1653,1076486768202145926),(1654,140751918268569),(1655,12987016787982040137801),(1658,12986944728737324933137),(1660,1139545960756215992),(1661,140202833805496),(1664,9335178533710866424028),(1665,15680241429891131244592),(1666,140202833543321),(1667,1540298698834763798),(1668,4575283464424686755886),(1669,29319919527919614859411478),(1670,4686035996358868451388),(1672,37782510954692559136620573),(1673,4685981958111478079561),(1674,8486475169636828758163),(1675,13208377720165357969481),(1676,14093884491596093440062),(1677,572010483352510493),(1678,279807698175895011507852148768),(1680,65289927187891973176492167),(1681,139102718009528),(1682,7969822190145161560199),(1683,309514329740872988338164072470),(1684,8265145769249046364316),(1685,16577495204),(1686,76774611528019490816663605),(1689,4612240023311276949550),(1691,707149264137109638),(1693,7707625168553632337382071972773917),(1694,1837521980522930254),(1696,139102717935742),(1697,9076770979996407218326),(1698,4612122917624860639254),(1701,139104731668664),(1702,1148557007496159389),(1704,14093884491595489370191),(1705,1842020078028251140),(1706,990910679573217349),(1707,120960709206217),(1708,14430052536),(1709,140204712902846),(1711,314474553079777614144354091049),(1713,37783101264009320020279328),(1716,4575283464425022373937),(1717,990910679573217413),(1719,13023838211936606199833),(1720,140204713058492),(1721,1787975784867209222),(1723,8117540287063193264261),(1724,1531274456545263635),(1730,106390084321065883868069917),(1732,9335178530960543547549),(1733,12544348973407935283220),(1735,135256105033912),(1736,279803768724182830155590606880),(1738,26297162157915840696205332),(1739,9076770979996205965462),(1740,1013431426824708302),(1743,139102650900633),(1746,1585336894333091865),(1747,15101075609),(1749,1013427028241186973),(1751,139104396001444),(1754,1153042465383162004),(1755,10330613570575056158737),(1756,77380661420845722727334094),(1758,12987016787982039588881),(1759,9335025395928627650713),(1760,1139528917520195737),(1762,1153060607593439420),(1763,1130525566757953671),(1764,1441221704109490201),(1765,140750441619528),(1766,77380661308244735987212496),(1771,3579060206902842753046),(1772,11806425149670160539665),(1775,9445872495206566863053),(1777,1135039063399170237),(1778,9445881502405955821775),(1781,140751918407864),(1782,111225344864159681416273961),(1783,1824004580007124998),(1784,15680241429891399680048),(1787,38387453493361538668937248),(1788,990910129816969369),(1794,1085491219885859022),(1798,84627943648308485461057558),(1806,1148528418851586201),(1808,140204713058524),(1810,1153056758832758937),(1811,990909030104375492),(1813,37783101291041913840509001),(1817,96718677692073663508422681),(1819,279805582112943788293202976836),(1820,14093884498193834295375),(1824,38388006945224996063715360),(1825,309519165960660268824102510624),(1828,38388006954232195318456352),(1829,9372080965826292457557),(1830,1842018980395655174),(1831,15385147560759206117436),(1832,9371513496330056687701),(1833,123709689569481),(1834,122060556394709),(1835,76473413523137769741950997),(1836,14020088513049064284205),(1839,279805884528888644087987830792),(1840,12987070831176427577376),(1843,135256105222337),(1845,118211795820692),(1848,68310360011387797246804053),(1849,17114603704),(1850,14093884498193632993367),(1854,8855265901833117106272),(1856,96718677764131257546350633),(1857,140204243091649),(1858,17114529985),(1859,140202028376257),(1862,34155954870289455863037974),(1863,12987016787981436035104),(1865,118211795779732),(1867,9445746396616225054880),(1868,17181376638),(1870,77380661308244735987212448),(1871,1139543211104600252),(1873,1139534415213011092),(1875,122060220833990),(1878,8264843959344669401113),(1879,1076479072627450006),(1880,12618036865012607426579),(1884,12581143382363686453321),(1885,2576145825548512415943817095938080),(1886,12618036865013211799574),(1887,15385147574503101579341),(1889,2109610787560103656660682154418201),(1890,117111478583444),(1891,7464233777429770646554098381996108),(1892,314473646385412920766806753312),(1900,139104395919575),(1902,119311306506264),(1905,1157541660789178452),(1906,1080990362929848399),(1907,140204713033950),(1908,37783433305411993446514748),(1910,28412966809678330355392520),(1911,140203907539145),(1914,126455716831366),(1915,16576921702),(1917,1135024217307185224),(1919,1153060609002700976),(1920,954848886466486293),(1922,8892344074404938121361),(1925,218254736023556),(1926,1783478785128718412),(1928,27203967239142594794635270),(1929,12987070831177568526401),(1930,1540300897388216345),(1936,15975272221136589758489),(1937,572004987136352281),(1938,37783101318059662709833774),(1939,108202919607636519171989555),(1940,9298239994171863146644),(1941,9335034404227595763913),(1945,140750978744473),(1947,1842007985816510510),(1948,124826276812127629019258942),(1949,4685981958111477899312),(1950,4612122914324849532953),(1951,6490680587498127771642427137720345),(1952,572025878663102529),(1954,10330568534581466963993),(1955,1585320400450560032),(1957,1589839394113216572),(1960,279801652587471656092023791662),(1961,572025878662881333),(1964,59485184133954048623229245442920431620),(1965,1022627332334852472087108960296),(1966,2398360480549699772420),(1967,2576175538829796645145559643267089),(1968,38387896287281850679427097),(1971,1139528367697231896),(1972,65289853441461269392728214),(1974,19647258394216945212882952),(1977,38388006967746290789089328),(1980,7748194942240954539450896461807660),(1981,14093884496543895789647),(1982,4132561606655657492524),(1984,140202833797321),(1985,11806425149670295044137),(1987,1711436585125765173),(1988,14093884498193834369118),(1990,1819524072808636460),(1993,31133049971391630768676889),(1994,111225344837124888237309997),(1997,623991300413729154540505931863),(1998,11363487112520941248532),(1999,1720444882952626235),(2001,139100905013276),(2002,1783487578738401321),(2003,9482761496798600888512),(2004,1783494178157273166),(2005,139103322218524),(2006,102762089251001896586608646),(2007,217707664891948),(2009,9445881522749001294014),(2012,7261375016351812373411957227986948),(2015,139101174472756),(2017,9445746397715736690721),(2018,139103322218702),(2022,83568588398613),(2023,14020088505352482988085),(2026,34155954870292205582041161),(2033,79172421296209),(2035,85772108210197),(2037,9371648620262064889941),(2039,900803494196871191),(2045,1143983031338934325),(2047,5571488736138276544577),(2050,139104731275316),(2058,1153060609606656157),(2060,1157551556527964224),(2064,132506252411064),(2066,76171182090801048517583012),(2068,69521204585161854402232454),(2072,31133418937806000879116353),(2075,9445746397715199426713),(2076,37782363340203724858834988),(2079,4686035992510108016665),(2082,28412966877232324765974536),(2083,23386535325167808098723730446384352687040422395924),(2085,8264704341708907126809),(2086,77379517560568170973429912),(2096,12618144960200697331785)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2598599 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x51c01f848509f9 0x1aec169403f822a 0x12ce16e82d2890b 0x25941118bdb0711) (w 0xabc3a581d3096b 0xb7424289f30966 0x344c27f446188c2 0x237c24c84cd1252)) (q (w 0x118448382dd13e6 0x12ce48284990cfa 0x19f425988df1259 0xb744f98499120a) (w 0x126468981d48967 0x453a891e89cf 0x6342ac808c89eb 0x27cc27a8a751182))) (q (q (w 0x23fc273849905ba 0x12cc2308903120e 0x5740b883d0811b 0x149c28f8839083a) (w 0xabc0eb800b1a4a 0xb7424183cd0996 0x23ea0aec08d035e 0x2340ae8003087e)) (q (w 0xb4a046c49905ba 0xb7469281450232 0x2340de849909c2 0x2bd2046c08d0a4a) (w 0x46637089930892 0x23416e89f31b1d 0xe1c067876c811b 0x95c1778325006a)))) (q (q (q (w 0x2cb4685809f0466 0x22e47208e49160a 0xd62a884a51852 0x163447f816b1dd1) (w 0x97c15287390dbe 0xc141be828b0512 0x259438486c50652 0xb5c48040cf866a)) (q (w 0x24140f888ff135e 0x425284bd1f7e 0xe3c47c81850932 0x3efc48282dd019e) (w 0x23419a89651b4e 0x3872067c4bd087a 0x33e067815d85ba 0x33c0b8c23911f5))) (q (q (w 0x231c0c48898819f 0x2b7c5454189841a 0x22544d786e10b2e 0x126411c88c31262) (w 0x3efc48281f1060a 0x3f8c77441af91fe 0x2a0448386e10b2e 0x24141828499035e)) (q (w 0x2340678da71f7e 0x264c6868906835f 0x6f647f84e10aa2 0x230c498818d0231) (w 0xd3c0de81708233 0xb740d781b906be 0x3efc48283050932 0x5c60678da7011a))))) (q (q (q (q (w 0xd3c11c84e10231 0x126416e835f11fe 0x2347df890503e2 0x4660dc80cf1b4e) (w 0xa841c7834f0379 0x241418282dd1206 0x33c6d3808d1f7e 0x126408c81b902e2)) (q (w 0xc1400d8b048233 0x12647df890503e2 0x62406788ff120e 0x2340f88da70232) (w 0x264c01a88fa8037 0x6a01ac90709c2 0x11e456240cf8e96 0x11a4131839311f2))) (q (q (w 0x2c0248545074a 0x34940a585690606 0xb740e6851f11a6 0x1384540899306fe) (w 0x6c33980010932 0x7aa08cc08d019e 0x1b84380886d1342 0x408c89af120e)) (q (w 0x3efc48281f1060a 0x2a040678993011a 0x240a046c49909c2 0x6e00d808d0ec2) (w 0x23648382dd1a09 0xb7429290211205 0x16ac046849908b2 0x301447c8499011a)))) (q (q (q (w 0x22e2046c2dd0ec6 0x23fc45e8a09031a 0x241448380e5016a 0x12640ae85271a46) (w 0x33e00d808d05ba 0xfc208cca090035 0x22620aec67d08f2 0x150446988150da2)) (q (w 0x231c4a180810162 0x2d41db861d02ba 0x23424c811901ca 0x68444940818036) (w 0x124c586854113ae 0x2044748925123a 0x6c07680e5016a 0x464252867d0236))) (q (q (w 0x2060468499019e 0xe2c4d0834f08a9 0xc3c40785a10c4e 0x116459383050646) (w 0x24742ae8b090162 0x2043708675118e 0x6c07280b505ba 0x33c08c867d094a)) (q (w 0x1152040c08d0932 0x1fcc41e89a1192a 0xc3c40785a10c4e 0x116430e8b270646) (w 0x157458480b1076e 0x1b8433a88c7123a 0x1f120aec67d094a 0x234c4b885d5189e)))))) (q (q (q (q (q (w 0x217443a83950832 0x38dc2c78595005e 0x29fc30e8815147e 0x394449280e308f2) (w 0x1d2c0ae8943119e 0x250a017c67d094a 0x4d452a803502ba 0xd940178081030a)) (q (w 0x3b407280b505ba 0x19f4067808d0036 0x2b9a017c4990232 0x418201ac67d135e) (w 0x231c058880f12ee 0x3b407280b5006a 0x23408c84a50036 0x1264017895d076e))) (q (q (w 0x81409a8a54806b 0x6c16e8e7d1286 0x38a040c02f011a 0x2d401a80811d72) (w 0x126408c84a50036 0x234a00dc02f12ba 0x6c0ea402f80c6 0x1b143a58a6a8037)) (q (w 0x18e3a58dca806b 0x18c0ea84a51fa9 0x363c48140638aa2 0x18e03186c505d2) (w 0x2061748d0511fd 0x20201ac03511a5 0x344c483406380c6 0x20603180011202)))) (q (q (q (w 0x1bf472c82551ef9 0x25ec75f888301ee 0x24044a8881d1606 0x165c3708551094a) (w 0x400d8081120e 0xda447c8a8100c6 0x1fbc1cc88368103 0x21f423b8e4d13ae)) (q (w 0x2af45858221077e 0x1b842a884a51a26 0x240433a80d30b2e 0x18c00d89070002) (w 0x9547cf83b2811b 0x220c3808e5918a6 0x2c0c4bd8ebf105e 0x165c572881d12ee))) (q (q (w 0x25344a283b70dc2 0x42a8808d12ba 0x1d8403184a50036 0x2ec449e40638102) (w 0x23fa058c001011b 0x18e040876300c6 0x18c47e82e91ab1 0xba43a586d88103)) (q (w 0x20604088f8819f 0x1b2428980cf120d 0x399a067c06311fa 0x18c47e86c90a26) (w 0x40898d148233 0x46448141138a26 0x167c11089008233 0x204000855108f2))))) (q (q (q (q (w 0x23fa040c119019e 0x23f404080cf9686 0x2412031c2e900c6 0x18c33e88fd1b3e) (w 0x206689890080c7 0x27ba08cc90311fe 0x23ea09ac9050eae 0x4d609a806380c6)) (q (w 0x3a4a0aec0b50199 0x39c089811514de 0x29ec45e80471ed2 0x167c7c4887d12f6) (w 0x147c09a82e90036 0x23e209aca8100c6 0x23f46898171808e 0x24040318a81026a))) (q (q (w 0x16bc03141358002 0x13c209ac1351206 0x2954483418981ce 0x4d417480630a3e) (w 0xc842ac870480c7 0x68610988d2826b 0xdd41a982730f89 0x6be1368f3706de)) (q (w 0x6e62ac819d15c1 0x6f60cc8191115d 0x73642a8ead115d 0x22620ebc1991801) (w 0x22ba0f5c8870352 0xf5a0d2c1a50356 0x1cec74c41ab8eb2 0x234c58182e71106)))) (q (q (q (w 0xd3c085898b1d7a 0x129400089010ec6 0x23f463688fb120a 0x142c6178517114a) (w 0x3732102c5c10a4a 0x1d3415d420d8e9a 0x88629583188427 0x8ce46982e71a95)) (q (w 0x406200dc01b1149 0x146c0aa42558002 0x87e3a4821e82ab 0x218a0d2c1a503d5) (w 0x1b3417241eb8d9a 0x97e29282b284af 0x36e2136cbf70cf9 0x32d433e42898002))) (q (q (w 0xa8600289f08517 0x3ca2152c8e30cf9 0x187c03742b3800a 0x4e2ca801280df) (w 0xcda03ec1b500f9 0x93c124427f84fe 0x5ce32781728493 0x25a011c3150045)) (q (w 0x1d0412e40978326 0x6560ca84ec84bb 0x1c8215dc6270cf5 0x14540f4422b8456) (w 0xb5e357835a83d3 0x1b7416ec2eb11a5 0xa3e14788d285cb 0x234a0e4c1c911a5))))))) (q (q (q (q (q (q (w 0xa6c46942838506 0xa7614e88d28537 0x234a173c2e711a5 0xa7c46942db85b6) (w 0xa1e14388d2853f 0x234a142c28511a5 0x1dc469407380e6 0x1e603c88d280ef)) (q (w 0x234a036c06d11a5 0x17c469406b80d6 0x19e03388d280bf 0x234a0f2c1e511a5) (w 0x81c469407180e2 0xba65bd88d2840f 0x234a107c20f11a5 0x8444694215842a))) (q (q (w 0x7660f981d88423 0xbb2151c1f30545 0xc5416341f383e6 0x2de30f80b6858f) (w 0x306206ec67d01b9 0x73c2fe42eb8a92 0x17e412081d885db 0xb7436d42ef8bfa)) (q (w 0xc3e36485130607 0xc8e48480471215 0x1b5a192c2dd15a1 0xcd63b0832985ce) (w 0xcde6f78d790ee5 0x445880631221 0xd6e2a88fce86a7 0xe621afc471199d)))) (q (q (q (w 0x142c15a43698c4e 0x77c00b839a856b 0x2b647588a3303fa 0x143402e83b71572) (w 0x19241a541df9586 0x1fbc23783ea8697 0x1345078775100a 0x4e4651437f80a6)) (q (w 0x31a42fa826508be 0x35da09cc3c90d9e 0x15b40ab42659446 0x55e279826519ca) (w 0x35621c5c03f0935 0xe4c2c1439983e6 0x2b0c56c83ef11d6 0x12bc11f439b80b6))) (q (q (w 0x62c5898162847f 0xece3628302874b 0x350a1dfc7891a85 0x295201dc3cb0076) (w 0xb9c6ac43c98a6a 0xf143588a9287a3 0x1b6a1ebc3a10db6 0x31dc5dc43eb85ce)) (q (w 0x8521f7c9a11a32 0xfda0edc1db04d6 0xfbc3ee4215839e 0xbbe35e82ee87df) (w 0x2a721dfc4af077d 0xfc60a28149005e 0xfde10b8ef50341 0x19e220ecc1b1279))))) (q (q (q (q (w 0xd547a8443d861a 0xaac64582f90ab6 0x32c16f85a90b46 0xc5408589890122) (w 0x1440e282248123 0xe841778e2680a3 0x16e42b78266844b 0x72410b42ef8d9a)) (q (w 0x7260f2803d0446 0x36ba21fc0051249 0xa8c34e445f8d6e 0x762151c67112be) (w 0x6fc09b40298052 0x6fe0e4820e826f 0x72624886390d39 0xbe017806d0015))) (q (q (w 0x1b611d8241042d 0x3e5202ac0550831 0x33ac27b42298452 0x1cdc39c86b91b8e) (w 0x6a4452423b8d9a 0x11863548d168483 0x11a613b80531eb9 0xbbc237c6350841)) (q (w 0x67e0cf89e685df 0x3c42241cfc504cd 0x11c467144999a2e 0x201431387048967) (w 0x362a265cfa9080e 0x15444eb897b1726 0x200c0f5880a89cf 0x85a0f5c7450dd6)))) (q (q (q (w 0x307214dc29b00ee 0xe3e0db838f0506 0x23f204ac09511fd 0xabc16844ed8cfa) (w 0x19c038800a89e3 0x18941c9845280e3 0x16d43a1848288a7 0x13d60de884a8907)) (q (w 0x13de3a185390cd5 0x9ec7c18a490d05 0x12cc61987c689fb 0x14564ef84ff9d1e) (w 0x126e0f880ef0935 0x120a28ec5551889 0xd2636683491d5e 0x23da241c4150c59))) (q (q (w 0x10b47be401b8036 0x15441ad8e4f18b2 0x1f5a216c31512f6 0x1d0477f452b861a) (w 0x10261a884088a67 0x3b4388803f025d 0xa0201fc50707c2 0x1ac005405980b2)) (q (w 0x31c402a405f80be 0x115c51a8cc080d7 0x13cc281826502ae 0x14742598f3e825f) (w 0x231a0abc2eb04f6 0xc5418989411b82 0x28341af83a484cb 0x1ed417f83551062)))))) (q (q (q (q (q (w 0xa062ac83150676 0x2b4a175c31515f9 0x2840a943a58332 0x24c2050c1830302) (w 0x6bc69e41539fd6 0x2e9c5ac8a108303 0x3dc71c8a108307 0x319445241af8b3e)) (q (w 0xaac0bb43e1920e 0x1bac80a8c3882ef 0x12ce09e873f08af 0x15444828545120e) (w 0x4b41f18c6e8a07 0x21fc50887971082 0x2f84392846d110a 0xcb41888ba71bee))) (q (q (w 0x1521f1c1a902ee 0x141e6fb8be108e2 0xe402a8d030fc5 0x141a28ec59b0b86) (w 0x4860bb832d0242 0x191c2cf81991bed 0xd6423c80011202 0x141e4818503065b)) (q (w 0x14fe47c8c61120d 0x147409045418a0e 0x4862a7854702ee 0x18943e989a104c1) (w 0x173c101883b105e 0x986323859b08e2 0x294c1618017160d 0x13c3ef8017944e)))) (q (q (q (w 0x98469e87bd1e6e 0x2404323812106ae 0x32c2a785470a8a 0xc0a090c0010352) (w 0x98647c88a50032 0x141c2a081210d92 0xbbc4d841219206 0xf8a161c7531862)) (q (w 0x1f4c11342ef8b3e 0xd6417742278fce 0x23e44528fcd120e 0x10bc28982c31202) (w 0x153c09080011db2 0x282090c5450a8e 0x2f84442824d0f46 0x28610c86530306))) (q (q (w 0x166c23686511bed 0x22146398c5c8307 0x25ba126c83b108e 0x151c69e8f37002e) (w 0xb0c48340178a9e 0xbbe25e85a68587 0x1adc3318a950841 0xb0a181c6a10d32)) (q (w 0x2402161c42f05de 0x240c177c8f90c3a 0x151409082c30002 0x8643168df086af) (w 0x5c02a884d0fc6 0x166c2e18ca90072 0x153c2a381770cfe 0x24047e6864706b2))))) (q (q (q (q (w 0x1b6c16e8903120e 0xd5c1ed850f10c2 0xb0c36480010df2 0x5e0cc85450242) (w 0x5c3a98b3b11f5 0x26c415b813c8243 0x23ea15bc9310433 0x2e7c22b42c3802e)) (q (w 0xd5e72a86f9129a 0xbd623c82f50b9d 0xec441d80411a85 0x10623c82f50b9e) (w 0x163428286c911f2 0x6a46e088a50726 0x240c6ab8dc1114a 0x395408b8cad016a))) (q (q (w 0xb0e2a281210586 0x146217acd571241 0x22a21f1c9490c3a 0xbba22bc8b10c3a) (w 0xb0c47d89031aae 0x151400b80010242 0x283c02a8f6c802f 0x48640282ad0556)) (q (w 0x322c17c835100a9 0x4f42dc846e8587 0x1132177cc311362 0x1cfc61c83d90c82) (w 0x44d8813d1392 0x5c22542f98d92 0xbe617782f887b3 0x114424b8d57077d)))) (q (q (q (w 0x32b46b5830f08df 0x1b241ec84af0a0a 0x5e2a280170002 0x3c2a0bdc17b1915) (w 0x20140bd8105057e 0x1f943c889df1e8e 0x6a418a8e330fc2 0xd2c3e082ba82f7)) (q (w 0x9dc02a8faf076a 0x1f9c561885d06ea 0xd4441d8833106a 0xafe12b81408577) (w 0x24921ecc5050002 0xf644a683e30082 0x163428286c90002 0x2d408b83931caa))) (q (q (w 0x32b407388a5195a 0x39c2e081bd1ea6 0x1d921ecc8bd195a 0x1b2406b839d1872) (w 0xe742ac83d8873b 0x17042a28e55022e 0x6a402043d986ca 0xf8c18788b487c7)) (q (w 0x248c4a3894b0c3a 0xe4c05a839d07b2 0x45c2828cad0b1a 0x42e085451caa) (w 0x173a1ecc3650d92 0x11e418a817b0576 0x1e0479f42bb8c3a 0xd541a880551e4a)))))))) (q (q (q (q (q (q (q (w 0x11e415d817b0b3a 0xf6422340558c3a 0x32bc48342bb802e 0xaec00b844707b3) (w 0x5e00b89051ea6 0x1e5c1dc8b171eb9 0x284441d846d0b3a 0xd441aa81a90812)) (q (w 0x70c3ae417b82f6 0x26340e1817a8577 0xafc49243b980ba 0x14140008f530772) (w 0x395408b8cad016a 0x17415d817a857f 0xafc26689190c42 0xaee0f9861682f7))) (q (q (w 0x15442aa854902f5 0x23ea0bdc545002e 0x5ec2a885451aae 0x232407388b082f7) (w 0xe8e1d188b6857f 0x32b41d38c391ea6 0x5ec2238e55022e 0x5ee2a286f90ab2)) (q (w 0x11b43f48c7f014d 0x29a1dccaf70ac6 0x3202053c27b08f2 0xee61dc84270856) (w 0x4143f387970011 0xa5423188850212 0x60c1dc86e70a5e 0x6a40188359060e)))) (q (q (q (w 0x262cf862100ba 0x188413d84791d75 0x37b43248c26852b 0x289c42e831d0d16) (w 0x11e460f87df0fc6 0x18840d1831304f6 0xbe468d8948863b 0xf0445882bf1b82)) (q (w 0x3954656858d016a 0xafe23c800106ca 0x232425980a71291 0x247c15f84cd0aa6) (w 0x5ec4a380170a8a 0xa5a15fc001128a 0x336418883071dca 0x12cc4a489450062))) (q (q (w 0x151c2a9854f1192 0x9ec15f8d57099a 0x251c00b8545128a 0x17e214bc00102f6) (w 0x261c35b8daf0052 0x1c5410e80298c5e 0x13342a988c9043b 0x251c14b875302c2)) (q (w 0x40bd80170a8a 0xafe2598930852f 0x151405a8cad11f5 0x107c6ab89228773) (w 0x24bc65680e7116a 0x107c28c43c19296 0x32b41ab84b30746 0x3cea15fc15f057e))))) (q (q (q (q (w 0x2417a435784f6 0x57c6e083571166 0xbd62a283c1057e 0xbd44968bcb05f5) (w 0x42a283c1057e 0x152c18e8efa857f 0x24bc46681170aae 0xbd615f85451296)) (q (w 0x45c18e83a11249 0x54c4a685570a96 0x232a17dc545119e 0xbe417d83571a36) (w 0xafc17a854506ca 0xa5c0bd80170772 0x240c1ab8502857f 0x1f94126818085eb))) (q (q (w 0x6060d487950f2e 0xafc25e82f50895 0x24c215fc297002e 0x2e7c59d892f05de) (w 0x2449142f58ce6 0x2649788b5000a 0x2421781610b4d 0xa5c15f82f502be)) (q (w 0x262a2801702f6 0x144c6fc8ed9125d 0xafc0bd85450012 0x32b46b5846e8013) (w 0x1b2400084af0a0a 0x1bbc31e822282c3 0x3a7c4c384230d6e 0xbd63a9842f02c2)))) (q (q (q (w 0x1424b8451077d 0x12bc2828cad1ad6 0x1b2400082f5125e 0xbee2898ed885eb) (w 0x2f618080bd1675 0xd9417a82fb125e 0xafc0bd85450012 0xa63a980288013)) (q (w 0x8762a287530439 0x188402e81810259 0x87448241818352 0x10940c0889e843b) (w 0x54c24982fb0aa6 0x87422482f9085e 0xa5c15f8009097a 0xd942a2801702f6))) (q (q (w 0x5e6fc88fa8013 0x54e36481e711fd 0x142c0f3417b8a0a 0x1b240bd89290303) (w 0x2ec457421d8012 0x2ee518858d062a 0x2ec5188cdb1285 0x395465680b50a0a)) (q (w 0x1d7c4ad811c8177 0x2ec5188928852f 0xafe14b8e048177 0xbd615a875f06ee) (w 0x2ee05d8df91252 0x23fc07dc5b301f5 0xa2218ec1171caa 0x16d42f38de505ae)))))) (q (q (q (q (q (w 0x24c416bc749043e 0x24a4455850b0402 0x418e84cd125a 0x3a7205dc9050176) (w 0x5c05d431d8e92 0x5e0048545043a 0x23fa05dca3111fd 0xd940f9421d8012)) (q (w 0x1b240c0821c86ef 0xe8e1ac8d5e8303 0x17464643b99166 0x7bc49081911b92) (w 0xd941dc80cb0732 0x268422a43bf862a 0xf060bb87dd0c52 0x6441ac8abf01fa))) (q (q (w 0x22c44a280cb04f6 0xefe3708001077e 0x3e7415e81e11f71 0x1f7c41e8a27000e) (w 0x9ec1ba80510fba 0x32c4a681910c3e 0x142c00082d6800f 0x14400388b680a3)) (q (w 0x1444a44007862a 0x151451883bf000e 0x24142ad854d0002 0x1e10e80170302) (w 0x240418a83a31205 0xb5e2a282f50002 0xb5c483850b0639 0x24142a280070362)))) (q (q (q (w 0x2d1a003c21d0302 0x61448383150dc2 0x8342f385f10b1a 0x1d7c14b84210922) (w 0x148a106c50b056a 0x1f7c4d08a270462 0x3f46e481770fba 0x10a4459819106b2)) (q (w 0x7bc4524177862a 0x5de18a81770463 0xd6407e83c11b91 0x22c44a280cb0322) (w 0xc5400086e102ee 0x14448340fd841a 0xa4207ec20d01fa 0x45469b417780f2))) (q (q (w 0x44c01781490296 0x3f40d882dd02ee 0x156c10e850b000e 0x5c0c089050a9a) (w 0x58447d40078a8a 0x1c4c35b863c802f 0x3f63a980290c6e 0x88c338828d0391)) (q (w 0x340421182a30dde 0x108431a84910356 0x1d5417c8001056a 0x121c15f41138042) (w 0x1d242da80510bce 0x79c48240518a16 0x1a1c47f850b0d92 0x1c0048545002e))))) (q (q (q (q (w 0x24fc76c80bc802f 0x250c0c5835917d2 0x24f428983a71872 0x163413288c70002) (w 0x24a472a8117061e 0x13e4010823c817b 0x23ec010c36b0eaa 0x17c42c68252822b)) (q (w 0x108424881498bce 0x144c15a875f052e 0x3ee07d81168297 0xe8c49681779caa) (w 0x24aa0a5c6e10296 0x2414403814b02ee 0x45605e8001022a 0x14408a81771261))) (q (q (w 0xbc6904115817a 0x389406d8a850bb2 0x144c3648e55195a 0x2f408a88fb05ba) (w 0x12443708148805f 0x44c2108905100e 0x151415a875f052e 0x2f647f851306ca)) (q (w 0x232a06dc51307a5 0x2414403855d0746 0x75405e88ff01b6 0x151447f8051120e) (w 0x1c00b802f061e 0x260a003c0090a8a 0x11a409640098d4a 0x1e3c1b78375024e)))) (q (q (q (w 0x399c47b40178fbe 0x2f6003802f8d92 0x36e48785511229 0x1d84089c2e70db9) (w 0xa60b38028822b 0x151447b80fd0465 0x242a07ec6c9000e 0x141422340db81b6)) (q (w 0x2f605e80fd11fe 0x3f64c3862f0605 0x37dc37484311ad1 0x3d840c982030afa) (w 0x355c515890908f2 0x2444323858d0a8a 0x448788a71226 0x2cea0a4c5451caa))) (q (q (w 0x2f400381490eae 0x64c41141498df2 0x59e065814b8b3e 0x15f4374835d1a11) (w 0x64c7b08df70406 0x1b520bbc59f0c8e 0x23e20c0c7570d92 0x240c06581ab8296)) (q (w 0x23dc47d81810a1e 0xca400380bd0292 0x1c47b87570d92 0x2cea0a4c8ff114a) (w 0x1c7400380db0eca 0x355c0d589028303 0x151465680b50a8a 0xfac47f80bd114a))))))) (q (q (q (q (q (q (w 0x5240c086c90a0a 0x154449540bd817a 0x290c4554181928e 0x72618f84ce8357) (w 0x52405e844711fd 0x151410c8906817b 0x241c5b788bc8293 0x45c2dc81408407)) (q (w 0x245c06d81419caa 0x141434740db8a8a 0x24940c98040841b 0xe9c1318c39129a) (w 0x141436480011aae 0x45c1c98e550b1a 0x15141068cad016a 0x87672589308083))) (q (q (w 0xc02020c041088d 0x1d2c36b423d85ce 0xb9c11e821d04a7 0x10636480db0082) (w 0x1040d58141116d 0x2f400385450292 0x1bb407e404191fe 0x11b44e78f7a817b)) (q (w 0x3f61cb83f481b7 0x1bec1a587852071 0x21740e4843d019a 0x21fc44087d31082) (w 0x187c3708b0b110a 0x1b243b183288283 0x1c47b80410293 0x87628583d28357)))) (q (q (q (w 0x24140b0868711f5 0x5860208545043a 0x24b45e58bf31651 0x50447c423d9262) (w 0x241c48180cb1202 0x22cc5f78bd28283 0x8f40a088b1116e 0x394c2198263022e)) (q (w 0x217c2c6842108d6 0x325c0498e970be2 0x8744828161036e 0x14428580010ec6) (w 0x23dc02081ab0a8a 0x1060208a31000e 0x104031800711ed 0x10603188f6800f))) (q (q (w 0x45e25484a717f5 0x506186831f070d 0x32c0d483590679 0x172c14c85d082c3) (w 0x1e5c4bd87e51076 0x1620d5c78f0f2a 0x49c096824f020a 0x20ec3f3879706e6)) (q (w 0x167c6d2831102ea 0x1c0d4803106b2 0x1e3c41884fe80b3 0x11c408480ac820b) (w 0x1bf45be8c0b0ece 0x1a9425484a709a2 0x25ec26184c90d5a 0x64c0658a2713ae))))) (q (q (q (q (w 0x2dfa082c193020a 0x20ec0e486fd1cc2 0x1e3c3cb8a2712f6 0x1f3409685910b36) (w 0x50210ec6e100ba 0x26846248f0b19ae 0x329c41d882f0f2e 0x64c063859f1b4a)) (q (w 0x8f61ac8c368283 0x2261cb808901f9 0x9c44048a2f066d 0x1f7c027837504ee) (w 0x2426140fd8a86 0x1e3c3c689d71342 0x16b47888b2a8013 0x7d40e387df0b4a))) (q (q (w 0x14c3b987a7009e 0x32c0968c35009a 0x31f458d404f8622 0x167c10441f5862a) (w 0xcac50842098332 0x60c35288310ca6 0x172c0ba8311060e 0xc41ac8c911856)) (q (w 0x120a0bac1990b3e 0xc443b886571092 0x307c1a88355062a 0x2e6441d87e706e6) (w 0x11e405385d11a3a 0x29e0cc827b0c46 0xd6458d89c31d01 0x1d5c36b4183862a)))) (q (q (q (w 0x90a127c6c905ce 0x191c121c59f0326 0x32c000891104cb 0x93c453890b1226) (w 0x26cc194424f8a0a 0x142c364824f121e 0x245c4e38328849f 0x93e37c86c9049e)) (q (w 0x130c43d80391aa1 0x191c68b8ec68073 0x129c01c88b108ae 0x268442e84c30d52) (w 0x1f9c3cb89d7107a 0x20ec418882f106a 0x11e451e85d1072a 0x246423c82088073))) (q (q (w 0x4003892b125a 0x6a401c42918a0a 0x5d445840398196 0x1be400080390002) (w 0xe40b088a88073 0x25140ba89208073 0x400382910072 0x13c02680fc8073)) (q (w 0x24f41ac8009025a 0x141449480cb0002 0x142c45781bd0a16 0x14c0de84ee8013) (w 0x22bc0658009072e 0x24fc28585051252 0x142c0038039123a 0x130c23082928013)))))) (q (q (q (q (q (w 0x1e5c4eb883d072a 0x20ec418882f147a 0x21c406581a908f2 0x250c4a689251262) (w 0x93c00488b71292 0x142c2828001000e 0xe619081b88013 0x11e4027c6e11ec1)) (q (w 0x24b448c892f01fb 0x90a127c8ab1256 0x130c37e84a702e6 0x20c418689d712f6) (w 0x32c23c8b2315c2 0x44a381930dc2 0x22d20b9c0cb04ca 0x11e40b988b1046a))) (q (q (w 0x5ce0008505049e 0x22a448f80cb04c9 0x14141278173046b 0x2400389030002) (w 0x4240268b9a8013 0x2447f41098776 0x42424c40098a16 0x130c35484a70952)) (q (w 0x20c441789d7107a 0x18740658b23147a 0x2494498819308f2 0x22dc4a48943129a) (w 0x141400080070012 0x3dc7d240098a16 0x20bc1dd89a10eda 0x1745918d1d1cbe)))) (q (q (q (w 0x64c06380b908f2 0x2f2c49582630296 0x22ac49689190002 0x2294282816701ef) (w 0x141407b8001046a 0x77412481fa8213 0x12a41dd8caa8297 0x20ec2618c6b0b92)) (q (w 0x1e4c3cb89d70ff6 0x13bc09683950f1e 0x3222044c08900ba 0x59e2618fad0d52) (w 0x1e3423689d7107a 0x4b404483dd0f1e 0x2260c9805d09de 0x22cc4a289210852))) (q (q (w 0x98c28280f70212 0x2cfc26440f78002 0x5ce28588fe8213 0x275c41e8a870985) (w 0x4b41ee878f0f1a 0x3dc0b9423589de 0x130c08b8c6a81ef 0x1e3c3c989d70ff6)) (q (w 0x2e34084c05d0212 0x24c4065805d08f2 0x25244a1894d124a 0x2413180f7116e) (w 0x142c2828001000e 0x1e9c0e388e08013 0x130c19b82290d5a 0x1f4c4eb854310ba))))) (q (q (q (q (w 0x20c441a804d07d2 0x2c8c38583971076 0x23ec026c479147a 0x14140c98903000e) (w 0x45e173825281ef 0x7aa114c1930099 0xc1462141eb8002 0xd3c565836f0c8a)) (q (w 0x1f9c42e8fb30b76 0xadc41d883514a2 0x64c0f5890b10e2 0x187438e86c90e7e) (w 0x24b423c80011256 0x345c115837483d7 0x358c57082210d46 0x45c48583151f9e))) (q (q (w 0x1f9c4bd883d0a56 0x2c8c41d8831105e 0x11e406580011256 0x24b40f5892f0326) (w 0x1c07b8f010196 0x229400485050d92 0x2438e853e81ef 0x45c48441eb81ee)) (q (w 0x24640f589231e7a 0x141436480f71152 0x422004c1730012 0x287c59a40f7846a) (w 0x347441d86450fce 0x7ae0cc81738ba2 0x240a110c50511f5 0x64c02e812d11ce)))) (q (q (q (w 0x88645282210196 0x132a124c1930e15 0xed43d98d7312f6 0xc545a981fb0776) (w 0x88447c41fb84f6 0x1c285800911fe 0x2436483ea8013 0xd9c6aa81fe8443)) (q (w 0x2b0c6a18d970762 0x2c8c05688330206 0x23ec0c984af08f2 0x23ea056c6c9000e) (w 0x2b204dc8bd0136 0x30c04d40ad8c3a 0x240ea80ad016a 0x1340d488f68137))) (q (q (w 0x1c110809b0196 0x2d472b8cac809b 0x5d4496405980b2 0x1344a6891300b2) (w 0x136003822103aa 0x1b2402687650da9 0x13611085c10012 0x11e41108209114d)) (q (w 0x445888b3116e 0x2742026c04d000e 0x16602680090d92 0x20c448283150f69) (w 0xec44ba409b90e2 0x136c1c98a7903fe 0x20cc561809b016a 0x187425788f710e2))))))))) (q (q (q (q (q (q (q (q (w 0x436481171202 0x23ec06582288137 0x13412b80070136 0x240c02c80010012) (w 0x64c051404d914a 0x98c25784790d92 0x1cfc11f40598002 0x174124409b84ae)) (q (w 0x32c47d40a388f2 0x87202cc0590146 0x240a051c1410326 0x1c02688a500b2) (w 0x54c026c8f90012 0xc5411840598012 0xb9c480890711ee 0x241436480010db6))) (q (q (w 0x5240fa8912815b 0x2b4459893f129a 0x206c47f40ad920a 0x240268059015a) (w 0x2e0c48b40ad800e 0x2e0c47b41419262 0x2e0c494414991f6 0x15cc07d8aae82a7)) (q (w 0x23fc43381f587ce 0x366407d41ff895e 0x30c05b40fb8b66 0x240c48388bd1202) (w 0x395428085750762 0x241447f811d01f6 0x24364800703fe 0x22940568001009a)))) (q (q (q (w 0x11ac7e18234816f 0x17407b812c81f7 0x223c2358f5e81ef 0x17ac04985f10b1a) (w 0xf0c63a8e0c8127 0x16cc07d85ef0212 0x6dc04988290af2 0x23ec06584bb117a)) (q (w 0x241c02e82630c8e 0x47400087631202 0x16448289030292 0x134004800711fe) (w 0x23e445280b7015a 0x13602688fe80b3 0x284c0f98379075d 0x95c2da87490476))) (q (q (w 0x2b402c804d0002 0x13618780098012 0x448382091201 0x16647f804108f2) (w 0x2412010c5730041 0x8601080938306 0x4c4056c3ef06e5 0x3eac27e40b7830a)) (q (w 0x3ee3ee8857177e 0x22f403a896b033d 0x17ac244857b111e 0x3464353858d206e) (w 0x2dc07d89a11306 0x1b2467c875506b2 0x9ec08e80630a26 0x8447d80930c8e))))) (q (q (q (q (w 0x754483800104c6 0x2402680590082 0x7aa010c903000e 0x1b2439f88ff08f2) (w 0xc540cc8d9080b3 0x9ec02c8479120a 0x23fc000804104c6 0x13dc098834880b3)) (q (w 0x280c098820a80eb 0x14e2049c7490b6a 0x1b7c0e882890362 0x3a043ef897b0e02) (w 0x241404988f7062a 0x8ec676834f00ea 0x402c85b50e92 0x240c03185130d92))) (q (q (w 0x13400480070042 0xfac3b2400991f2 0x8628786c91676 0x3a9a026c3d111ed) (w 0xd9c7958cc108ba 0x30fc1d08d570fe2 0x23ea02cc50f095e 0x23fc02c807582c2)) (q (w 0x1b2400382610a7e 0x23fa049c00907b6 0x84452890700ea 0x1c004804d0126) (w 0x1d603b87c28043 0x1ab42638393111e 0x1f9c6ec80cb057a 0x21cc4f588770fa6)))) (q (q (q (w 0x79c48283151636 0x102c452890711f6 0x1b24003804d0042 0x8648180090a1e) (w 0x1364d58a710269 0x288c753839d09ad 0x1d2c6f54093825e 0x310404940b785ce)) (q (w 0x13cc05b850f10c2 0x2dc47b4093895e 0x3ee4308904816f 0x11dc2e6411d8a1e) (w 0x28340b1828102fa 0xcec2eb82ff1062 0xc5404988bd0186 0x23ec08e81a9171e))) (q (q (w 0x310447f811d1e7a 0x8400380b7114a 0x2ef2010c9030012 0x24e51180f10b0a) (w 0x356436a876303e5 0x241205bc50f0d92 0x90c485405980b2 0x1b2428786d50eae)) (q (w 0x474065890a823b 0x1b2436a89050eae 0x75432380590a1e 0x24a02cc9071206) (w 0x355c1d08e6b0a1e 0x71441f8f588127 0x1aac15582ad0386 0x22f4269822d0bae)))))) (q (q (q (q (q (w 0x170473580b50126 0x75430f86470df2 0x90a08ec9071206 0x75432388fb1f9a) (w 0x241c02c811d1206 0x2dc47f4059914a 0x84004800700b2 0x2de1b2839880b3)) (q (w 0x166004802100b2 0x48a08ec3150771 0x2143b68f0b0096 0x9bc13a8fa51422) (w 0x1a0c23b81e08097 0x70c30086250d16 0x132042c61f0382 0x7dc35381dd1e4a))) (q (q (w 0x534025808514ee 0x298c0b1814f02a2 0x20c442c8a0d06be 0x175c17f878f0f66) (w 0x24c05a88bf05d6 0x17040c98e6b0742 0x187c4e2874b18c2 0x1b2428786d504aa)) (q (w 0x2a7a025c9030e3a 0x1b544e2804b020a 0x240c38e850f0d92 0x3a0c453404b87b6) (w 0x243a026c50f0d92 0x12c2878f811d0a 0x304c2c5404b809a 0x25ec62c8701080e)))) (q (q (q (w 0x2fc0698627107a 0x12a026c7dd0fbe 0x1c0108059016e 0x3cec48340218012) (w 0x23fa02cc27b0097 0x240c02c890507aa 0xc541d1890680b3 0xc3c0ea890300b2)) (q (w 0x2e3c02640598082 0xc5472184dd06ea 0x187c47d89050332 0x16439f890104f6) (w 0x11c364850f0daa 0x240c000830f0082 0x8402c8f8111fe 0x23da004c0070012))) (q (q (w 0x30a2010c6c9066a 0x64c2cf8ca71932 0x860108008809b 0x1661078a0b042d) (w 0x23ec3108fcd0111 0x44528901120e 0x1c59d8673018a 0x21600487610042)) (q (w 0x2ea049ca31115d 0x2452042c009010a 0x1c2828ed90146 0x8448b80090ce6) (w 0x28e0428909114e 0x28c48580cb0111 0x8431088a7000e 0x21448889171212))))) (q (q (q (q (w 0x28c448740898002 0x21600480850112 0x2de2044c20d0011 0x4b4322810917e2) (w 0x64c310805d01ee 0x448088fb1f9a 0x19cc06287470d92 0x840038089114a)) (q (w 0x2405d8009010a 0x11b41ee81668113 0x1e3408489d7107a 0x64c277812d0f1e) (w 0x141404c890b0196 0x229c02e84e119b6 0x242400089110c42 0x1c01080850112))) (q (q (w 0x3d4c48240218012 0x23fc044c907010b 0x26651885051db2 0x28e4978175129d) (w 0x3a7c1828031120d 0x3d4c0a040b78132 0xd940ea80b70146 0x169c49140a38132)) (q (w 0x28c49289191e7a 0x229451888ff0132 0x23ec04a89048133 0x240038098812b) (w 0xd8c22640998042 0x14cc10386008147 0x315469484350872 0x97433083470146)))) (q (q (q (w 0x1b241778e9f0c5e 0x185c65785c106ca 0x28e65785c1012a 0x26405183650575) (w 0x2405d80090042 0x26606288f68043 0x841ed80090ce6 0x120464f823c8147)) (q (w 0x2de0d4892f129e 0x1405b8f3d1a59 0x28c40a940b7885e 0x28c05b8905000a) (w 0x24010842f000e 0x10bc00a88b4800f 0x19cc1ed80c5114e 0x2401080070126))) (q (q (w 0x24010850f19b6 0x10417d8088800f 0x1c2898cdb0176 0x2ae478a40078012) (w 0x12942d58f8910fe 0x30c09089aa8013 0x227200ac3150336 0x23c46eb8419172e)) (q (w 0x49a044c10b0043 0xc4c46d4093858e 0x10c400a40a38352 0x8c3da85a30b52) (w 0x30c00b889d144e 0x189c0114015862a 0x5e18a80170586 0x2c3c3c781c711a9))))))) (q (q (q (q (q (q (w 0x1e9c5c78a0f0592 0xc543de855f100a 0x5c05c80c7002a 0x22a00ac5a30b52) (w 0x1e041ba402380ba 0xe1c3728b368117 0x22c13b82711f5e 0x33d205bc3fd141e)) (q (w 0x3de205dcdb712ae 0x1f4c44181c9087a 0x156c2a688251606 0x1b842d583391e2a) (w 0x31e06584a50216 0x289c4bb89ad12a1 0x3ce207bc78f0f1a 0x20ec41782271f1a))) (q (q (w 0x4b40608a0f01f2 0x30c0d4859701ee 0x3061f68107021a 0x2e5c02982c7011d) (w 0x155420c80211aa6 0x165c58280db11e2 0x14e18a81a90dc2 0xaf2047c1a90125)) (q (w 0x1e3451389771476 0x2872049c1290f1e 0x3de1c2828306fa 0x156453d897d19dd) (w 0x25dc683870081f3 0x33bc418882f12f6 0x4267888e36820b 0x11e42e38f4b14fd)))) (q (q (q (w 0xedc3108ac88243 0x4a602d847b0247 0x68c2ac84fb13b5 0x92c139842c825f) (w 0xa2c58f8cb11062 0x4c633e83150aa2 0x1da41ad87eb06d1 0x34c088897b172a)) (q (w 0xa946938831017e 0xc542a881991e26 0x9145b340d38cfa 0x16e311805b08fa) (w 0x300a088c18b04a1 0x2b820a0c36d13ee 0x23020a4c3210ab2 0x232c46488cf1a26))) (q (q (w 0x231407c891a829b 0x242207cc9371276 0x53e48989111a26 0x30c00088d11289) (w 0x54e06189f902a3 0x250a0b0c10b0f95 0x23649f891d011a 0x25244a681211249)) (q (w 0x53419085591966 0x58e000800701f2 0x231448d84790291 0x3e42cb86e1126e) (w 0x252a07cc93b1272 0x42cb81631f36 0x58e483800701f2 0x113a0b3cd1b029d))))) (q (q (q (q (w 0x1c47e8d1302a2 0x5440a988b282a3 0x54600388fd0b2e 0x5440ce83ff1561) (w 0x400388fd029a 0x264c0b0415191f2 0x2534492819d02a7 0x5340a888b71292)) (q (w 0x23400388fd0002 0x236000800711fa 0x2314456819d01f1 0x397c35181e281f3) (w 0x586046816282a3 0x22cc4548d13116d 0x5340b0819d1562 0x234000800701f2))) (q (q (w 0x250c0588932811b 0x1c046893f123a 0x18c0008166811b 0x534483800711fa) (w 0x2c600388fd0002 0x23fa07cc14f122d 0x1eb2046c08d0162 0x20ec4178f5b0f2e)) (q (w 0x173c7618107021a 0x16641db861d0f96 0x11e400088a51202 0x63400388fd1206) (w 0x20bc3fe813c8163 0x1b143e58a8f0b1a 0x18741db86eb0e7e 0x227c465810b020f)))) (q (q (q (w 0x1c47e80011192 0x234058889f0326 0xb7471240b191f2 0xd3c322841b013a) (w 0x356c773813d0512 0x276375873f0d8a 0xb7404e858d0435 0x31b447b896b1c4a)) (q (w 0x1c031873f0d8a 0xe94481808d0162 0x23fc47c80b100c6 0x2c600388fc813b) (w 0x6743d781510071 0x156430e83b708f2 0x21740f086888073 0x1b9431486270456))) (q (q (w 0x17440a48b1d106a 0x229403188f70346 0x4842c785950072 0x16c423c861d0ab2) (w 0x2c44818901120a 0x1eba01cc09d0002 0x6742ac8ac703c6 0xe601c88bc821b)) (q (w 0x246c454819d01bd 0x37e2ac8321000e 0x4d469d806f0765 0x1a8c1de897b107a) (w 0x4bc4dc8831105e 0x247c68885cb1642 0xc84003891b0002 0x24240d189210ab2)))))) (q (q (q (q (q (w 0x230406f859900c6 0x1c01c891b1246 0xe647f809d011a 0x19609380650f19) (w 0x448080c30216 0x2360bf80d680df 0x22da037c06f120d 0x229204ec91700c6)) (q (w 0xf6c47d80df82e2 0xe4058806f0cfa 0x104452406f9206 0x1bc0ce81a30243) (w 0x23ec39f80d680df 0x19f4093c6c5120a 0x1be058803900de 0x15641908b05120d))) (q (q (w 0x5262cb8332826b 0x23dc3df8e8711f5 0x21a0a6c1350642 0x11dc5258011045e) (w 0x12fc0b282c108fe 0x156419080d10756 0x11c74388a68023 0x22ac031890a810f)) (q (w 0x44043c087029f 0x5364818135029a 0x138a0a8c52705c9 0x5862ac80c30356) (w 0x2ddc0b1c2dd1149 0x5941d988aa82cb 0x4436283db1376 0x460a681611206)))) (q (q (q (w 0x23540e08ec511f5 0x307c40b80b50fbe 0x240c190827b09ba 0xe40a681350022) (w 0x46058806f0ab2 0x27404384a51001 0x68c1a989030292 0x2c401c8011033a)) (q (w 0x322008c06f0642 0x4445e403993be 0xb9c47b401191fe 0x2c433e88fb0f0e) (w 0x241a037c011120a 0x163450d8459043e 0x1f3c1bd85eb1d2e 0x1bc0f988f91202))) (q (q (w 0x15cc4da811b0002 0x19f447d85170f0e 0x442e089050162 0x1d8c089406f9206) (w 0x9b474c40878a2e 0x1d8c173808711f6 0x24a064c32111ee 0x23e4480805d00ae)) (q (w 0x405880c3000e 0x2c403780c90642 0x18c452406f8022 0x1be03781208127) (w 0xfb2064c3b30139 0x240447c800700ae 0x4d603780010162 0xb920a4c1630f0d))))) (q (q (q (q (w 0x1d540a48f670a4a 0x18940c5808a8293 0x377c210853b0e26 0x17c42f58e9708d6) (w 0x1e1c50381f30266 0xc4c1b285170ae6 0x98c636827b0eaa 0x1c00089050292)) (q (w 0xdc403981da8117 0x21940c5888f165e 0x229416e85ab032a 0x1ce0ea83130e3a) (w 0x229448382dd1a09 0xe8a039c0730267 0x25c40ae41498626 0x20f43f0847d0736))) (q (q (w 0x1f7c4bd8a270fba 0x40da0a6c7e310ba 0x49424485710fda 0x4963a485170376) (w 0x494447814d04f1 0x5244528907043e 0xc4c28b81d5076e 0x1cc13183ad11f6)) (q (w 0x1bc00880010116 0x23e4003813511fa 0x20f40e480cc80df 0x1ce3ef8a270fba) (w 0x232037c06f1205 0xc29088fb0ae6 0x24143aa800711fa 0x1b52001c06f0022)))) (q (q (q (w 0x23dc3b185210542 0x18c191408b8df2 0x1d8c13684e8819b 0xc8429088f711f6) (w 0x1bc05881210116 0x3fa045c0030022 0x151403a87b50fbe 0x30c08d81e90742)) (q (w 0x176c45240758642 0x1bc008852100ea 0x23ea03ac08b0006 0x148440d8907073e) (w 0x1bc00880750162 0x7cc5bb40758116 0x1bc00885db0542 0x22c1b280030df2))) (q (q (w 0x157416f401180ea 0xc00888fb01a2 0xe22001c8bd0116 0x3dc085853d14be) (w 0xb9c4a4888b0b2e 0xcfc2c08d4d0eae 0x251c1a9891108f2 0x23f4000893d123e)) (q (w 0x1be5d888fc8023 0x6cc36f816b1d91 0x1d5c4458717030a 0x248c2cb833f0b02) (w 0x1be47e806f123a 0x1604445818502a5 0x2744e38925067e 0xb9c0378943129e)))))))) (q (q (q (q (q (q (w 0x243a008c01111fa 0x23f4000801101f2 0x4401a88f68023 0x2412008c0070006) (w 0x1be28d81130eae 0x23da03ac6b31b7d 0x19f447d801100de 0xd4a008c00711fa)) (q (w 0x449e891f0806 0x1be008800711fa 0x23e447f8d130405 0xc482815f0b02) (w 0x23dc037800711fa 0x16040d3822480df 0x1bc482851b0006 0x31b449740118022))) (q (q (w 0x1c47e867d0022 0x344c47c40119206 0x22e0ea806f91fe 0x2762e982850421) (w 0x7544838057020d 0x6a400388fd0116 0x241447f88f90022 0x19425180dc8117)) (q (w 0x6a4483810b02be 0x23f447f851b10c2 0x1af45494065800e 0x146c1d084131c4e) (w 0x22c032890481a3 0x196001801103aa 0x1daa045c1991d19 0x1ea42b384ad001e)))) (q (q (q (w 0x25dc1538ac312a2 0x173c016882f1066 0x11e430e83b71592 0x22c2cc8199001f) (w 0x229403a826081bb 0x75433e80dd1376 0x19447f800311fa 0x1d9203ac011000e)) (q (w 0x37645a815101f6 0x248c007c00f1d19 0x147c0cc859901ba 0x19447f8075116a) (w 0xd9400388fd03aa 0x35dc11240758022 0x9ec79d88fe81bb 0x3de008807503aa))) (q (q (w 0x2494073873f1b69 0x3dc06e85811152 0xc2c0867d1376 0x1c47e807500ca) (w 0x20f44e58b3480cb 0x186c42b834f12ee 0xc142c686250d16 0x1cfc4e4813d1362)) (q (w 0x344c23c89070d8a 0x16040ea861f00ca 0x1d413d88fd0006 0x2414008800711fe) (w 0x4400382f28023 0x3e8c3e740119206 0x44001815f120a 0x17dc02f809c80cb))))) (q (q (q (q (w 0x17c480a8dab0942 0x1abc35989b71d2e 0x4fc36a816d03ca 0x1d542bd808d0f9e) (w 0x281c07885170f32 0x46c1bb806480bf 0x44482805f0f0e 0x23f433e88fb0006)) (q (w 0xedc52c4065800e 0x24c07381f280eb 0x24143c38a0700be 0x19f4008806511f6) (w 0x46001800711fa 0x268432a8cd7035d 0x3514418882f12f6 0x42c0c980970a7a))) (q (q (w 0x247c23c85970dc2 0x440588001127a 0x34202fc0b100de 0x223c03b86f90a8a) (w 0x39d444189df1b7a 0x277c6d285970c8e 0x1963238e751106 0xe84713857f15a9)) (q (w 0xfac35886b30df2 0x754032890f0a36 0x2c4008800300be 0x3bdc08b894880bf) (w 0x2c2032c0011222 0x64c007406f8b32 0x17c032806f011b 0xd449240978162)))) (q (q (q (w 0x242204bc05f012e 0x1940378097011a 0x288a032c0b100be 0x3442079029078e) (w 0x41d0802500e2 0x1c03280258a36 0x19600180110df2 0x19448780351285)) (q (w 0x164c02a405f80be 0x358c0008935097a 0x4418a80071236 0x152032c05f0352) (w 0x246c6b180650632 0xc5425e8001126a 0x1c02f81a90022 0x247a032c59900ab))) (q (q (w 0xb8c02a80010112 0xc540d480650632 0x3aa038c01100be 0x20ec417879712ee) (w 0x22618a81a905c6 0x343f2806b06e9 0x11c47f7808f0172 0x1c400780890b9e)) (q (w 0x15417180650632 0x6a400883150236 0xc003802500be 0x52006c0110df2) (w 0x17c00389330216 0x560068011097a 0x42c05b80b9002d 0x105420b84750c4e)))))) (q (q (q (q (w 0x4402f8315002a 0x18740038933076e 0x6f4000800d127a 0x3448e805f0236) (w 0x2e43fd837e802b 0x13ac44e896d1042 0x4418a84bd0216 0x449e861d076e)) (q (w 0x17c00a80071266 0x7a00bc00d123a 0x33a432a86771e4e 0x1f4c4bd884306ea) (w 0x209440e88210fce 0xc5437184ab12a2 0x2da00fc8f10c3a 0x189c085889d0172))) (q (q (w 0xc5400f801708ea 0x24f400a861d076e 0x24cc008805f0002 0x6f4006891d000e) (w 0x1c012805f0236 0x240c00886f90006 0x2c420188f8801b 0x3a1c4834015801a)) (q (w 0x7e3ca8038802f 0x3c40cb80611121 0x288c2bf82b3016a 0x5c1d080dd0a8a) (w 0x1be400f88831f12 0x64c2cc81d50a36 0x4400680b1002a 0x1e4407540158006)))) (q (w 0xb8c3ee87e112ee 0x5418a81a9183e 0x3400880b103aa 0x5618a8022801b) (w 0x36481800d11fd 0x5e0038b5d11f9 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,231),(1,16107405365),(2,16174981321),(3,1761333),(4,38388006967746292265689113),(6,1080987070165852185),(7,279805582297442755326731681824),(8,16107143221),(9,31435650370187261385113608),(10,309519165185811449334911541273),(11,15033163829),(12,16980320457),(13,4295393304),(14,1261087063252606998),(16,132045178619906885453066029297402185457686),(17,34155364466380610600247321),(18,76171182036764450327076904),(19,11806425149670160670745),(20,9335137989766460907561),(23,132505648422976),(24,572010483352567861),(26,17114341416),(27,4686035992508765741081),(29,74356907868130568133746823),(31,636377653827542561888771711028),(32,1253440),(33,27203708975707365537128454),(34,534850852836352805511755931784),(35,14295834777),(37,9371454952833704009776),(38,5192774759007073313529373852925977),(39,38388006967746292936736793),(40,140202833838295),(41,21104029989330963805870708446904885273),(43,14361501719),(44,8486331033006531444776),(45,34154847944035747850690577),(48,7969925795479465107591),(49,1581209),(51,110510113611816),(52,65288783381669163299807284),(54,1067454278367510568),(55,6510338101),(57,6510963001937962313344012500934676),(58,38387195193896964582481928),(59,110510650499112),(60,110511187370024),(61,309519165370242854677112946708),(62,77380661308244735986737297),(63,1842040971433844782),(64,8486074293187987038281),(65,968391031362994228),(66,1134976931595821109),(67,123709353893928),(69,34155954870289455863308310),(72,309519165185865492530439913497),(73,1581080),(74,9298167936024578629685),(76,7516782656),(77,77078356088880582901801160),(80,25760382595489226053896558349919545527977566797852),(81,240188780588150949056281255958),(82,334873742567327674534129781137508701306905),(83,279805280065978836773065105449),(84,3579060207452598640665),(85,314474553079777631738218061849),(86,294039691064753463520160791604810519805984),(87,34155733464316877956677673),(88,704565),(89,4612122917624860950560),(93,3579091728798478155793),(94,77380587638373576600846511),(96,2576121064631516120100023564476441),(98,12952928328),(99,314474552710770686070637273113),(100,7969682559859041828888),(102,84118277259328),(103,118210453504096),(105,279803768798001342643742187573),(106,53332153114649),(107,140753998880969),(108,84122639949876),(109,314473646016451016044577366048),(110,66498890031621679220170793),(111,14294777880),(112,117107988783156),(113,1531277205459083284),(114,86321931657268),(116,84122639835188),(118,117108257234996),(119,86321663098932),(120,117108525670534),(121,117108525670452),(122,117110337478708),(126,38388006967746292936679449),(128,959372834509135924),(130,2535581004225256826855147868487702),(132,153824745524914455317606889969260517539846),(134,170158465513745290381518260859804871532569),(135,34155733401252737667211269),(136,4686035992508765798429),(138,132505648242728),(139,140204242903080),(140,8855473106448705839177),(142,4868154677036350580040312631402520),(143,4612122919274396909628),(144,524312),(145,2089328377956710272180613495914504),(147,140201222438996),(148,255044968012293730546609291281),(151,37782510954693659789369373),(152,2271870064389575328509739653210144),(153,123703514169368),(155,77380661308229890432180276),(156,76775645023134608787054738),(157,968360241816281140),(160,38388006954214600984723504),(161,1013428673615740952),(165,7748766923128263027132948168384520),(166,240220449745912047206434659275543950331629701159002129),(167,116553870213144),(170,139102785183768),(171,7140200499893631896608088694980633),(172,8744716073670656098356),(173,105562780213273),(180,9076811512392852299977),(183,4685765755087962161160),(184,14295441480),(185,2854842515468004238615651901394407917466550304),(187,2576173062949496708954174970757145),(188,109958679560256),(189,139102651064416),(192,9298194957618987671645),(196,1013427026496037017),(202,38388006967741342986764305),(208,828753601908244520),(210,1008889889078911009),(220,37783433305404295186980889),(223,56221839806623085169639464),(229,1148541613527793821),(230,1008892088639037473),(231,11073388584),(233,11611185204),(234,102),(235,123154966519841),(236,774709854475821097),(239,8539151965798574574467002615013401),(246,1013428677709635731),(247,38388006967746290789089305),(248,106115556941876),(249,864792843481686057),(250,1139534415213011093),(252,7464206540028564911541265600159783),(253,11419241675325976445834119542490908110507441561608),(256,38388006967746290789031961),(258,1013429226123550773),(263,828759099600830504),(265,140203907621077),(266,117108256440360),(267,828759099466383400),(268,140204712886487),(271,140203840512219),(281,1139545961829769256),(284,140751783796788),(285,633902377621617325143594959038),(288,83569393803297),(294,130568674459805665699946528),(300,77379554490087315307241629),(302,77078356160951922378768573),(303,1148553160010440756),(305,1080990367828746281),(307,9445881522749001416924),(308,123709354025161),(318,2292184663456931943279523587686417),(319,4686036006804967137297),(321,106114751782952),(323,132503030849576),(326,132503634845841),(327,106114751766568),(330,2576145825246059586588930526748704),(333,7416460413525399052328),(334,132504104607784),(335,132503030603816),(340,1013428127953821748),(343,12550823988),(344,12013690932),(345,1135024217777578132),(349,9408924950665384861737),(352,37782326446705681499455508),(354,140753998979273),(357,9335137985368885076020),(358,103916265185332),(359,106390084321065885277790281),(360,846777896962129972),(361,846777896961998900),(362,828760198978109492),(364,846777896022474804),(365,106115287646248),(366,12416393256),(367,4612100396326712680468),(368,28412966809682178847457300),(370,140751985123368),(371,12953526312),(372,12415565864),(374,124257967702056),(376,126035017979635242799349786),(379,10330361342607443001361),(382,309514329740872988338835390496),(384,14430150840),(388,1819489987679600669),(391,14429659176),(395,53171695937603870008635611007513075741),(396,4612122919274396745760),(397,4612122911576070422557),(402,132506251894824),(403,886453928013460644046087454743),(406,572019281593180225),(407,103916399468596),(408,139100906020916),(410,135256105033768),(412,28413151353713248545480726),(416,103915527053364),(417,16980050046),(418,139100905775156),(425,6845628440),(427,4685981958111477899305),(429,114852565035850290759737397),(435,139103053717710),(437,139103322169528),(448,1022420481855488052),(449,1022418281489924148),(453,609131789255613014816194723892),(454,9335025395928627650612),(455,77379554359468630515884072),(463,572004987136647197),(465,38388006967746290789089321),(466,105563586043937),(468,14429659188),(473,140202229309480),(482,7969952820925855989812),(484,140202229637172),(486,869298094122106932),(487,140751918014516),(490,139103322169545),(491,76171182045771649582039092),(492,132505581297790),(495,15101272088),(496,1139528915573784600),(498,29319919505397767626555414),(504,65288783381671362860073000),(507,8486331026406911295528),(508,1153060607123234868),(509,17114341428),(510,257515709381291294091886379016),(512,1112492474402897972),(513,4169401057655868694553),(518,8154032906457613606972),(524,224306412503116),(526,72544035688027798838632521),(527,279805582297348167637781389332),(535,139104395911369),(539,9113646445497033195572),(541,846777895552704564),(543,1144046810798473288),(544,118210990121012),(545,140750978490420),(547,138552692973661),(549,116558702321757),(553,15385652018895737552981),(557,38388006850642805409718325),(559,139105067212964),(562,123709488111668),(569,37782510914153566225899545),(578,1130506872912248884),(580,123709689569425),(581,882806693041438772),(582,64080447983982726102556724),(583,119860794826897),(589,869295893689450548),(590,1265547233580154912),(591,5111761502976050173704969630416949),(600,20771479601469491091355120411930378272),(602,5192928283521803565767378060378284),(604,314474553079777614144353992736),(605,68725181423645),(608,135256105033780),(610,8006846298077017702452),(627,15385147560759206051860),(630,14362312789),(631,27808430103891370167140360),(632,846779546632224820),(634,53174799460728737301105959602655404057),(646,99135717629532080812924953),(648,487303126885849985666127102890798314111020),(650,1062237182683630356459887525913),(661,1711436584052023349),(662,9372026980363044241609),(664,27204041057644087159070738),(666,12953526324),(667,1112490274037334068),(731,77380661308242536427020448),(767,140204243165400),(772,2292169803037640233525732337393672),(779,17114734776),(830,8322211925),(834,123709085523984),(835,85770296336469),(906,9445872508950931685533),(915,9445872513898264248477),(922,4686035992508765642769),(950,218254266122244),(956,29017651143494064922656795),(957,990910679572783237),(963,139103322153144),(965,12987079838376621506589),(968,3449113),(970,3514649),(971,3547417),(973,3350811),(976,45943867127310719434227736),(978,3252517),(981,3252519),(987,3481897),(990,222657145061452),(999,139103322153148),(1011,3547457),(1016,1139531116745236676),(1021,3481929),(1037,17114603736),(1039,11806479192864883712025),(1044,123709890871453),(1054,3383655),(1057,3481959),(1065,1139543211104600248),(1070,3481969),(1072,17114833112),(1079,135254426984500),(1092,1013398437112283152),(1102,232759023736076107084845989908),(1142,132506252288184),(1144,3468379739159299039239),(1193,12618036870511105556559),(1195,2892057),(1196,1139527267380559984),(1202,140200686117036),(1203,131949919068257),(1206,28412966809682178847457288),(1211,3383639),(1213,3416445),(1218,1153061708313116883),(1219,1153060609606951132),(1223,9445872513898264404125),(1226,1130524467246309524),(1227,1148557009375371469),(1229,9408852906269715611798),(1232,3383679),(1234,4686035995259021303868),(1245,119302649348120),(1247,9335137993066607714488),(1248,31133234447846165530722324),(1259,3416405),(1260,29319919527918515348176916),(1278,534854480019500388186961190964),(1279,1153060609002840277),(1282,77380144799410671112659097),(1283,139103322153108),(1296,9335025395928627650708),(1297,121510330744989),(1302,9408979020802707284113),(1304,16175079639),(1307,864776896871931929),(1311,3514709),(1322,140202229637304),(1325,89464679944432381115809817),(1328,12416393268),(1338,135253420605593),(1340,119861063303365),(1343,279805582297442758076450619465),(1345,972894631594893460),(1350,38388006922701499764645953),(1352,3579082729299630407745),(1353,1135039062661013700),(1356,12415565848),(1357,257520848017045989605989679112),(1371,12986944719391476154397),(1379,257520848017045989606123896840),(1382,900803498021822473),(1383,12987016787981905371153),(1384,132506252148889),(1388,3449129),(1392,37783433305410893599178784),(1393,9371594577066536345673),(1408,106390084249001693230407705),(1425,12987016787981905764384),(1432,10367534088020646502422),(1442,1139532216055480524),(1443,4686022485558174384160),(1444,12986944728737727979552),(1447,3800466176181677662233),(1459,1441187618913329169),(1460,15053106167432971141196),(1465,99136086609449551411879961),(1466,1139528917520490680),(1467,135254226051256),(1474,77379554359465331444269213),(1479,4612194975767178092576),(1480,17248952384),(1484,279807093712985204193264795680),(1490,8117346605888185802900),(1496,572019281995948105),(1501,1143976434672001097),(1510,1035945576267300947),(1519,1135012671898640540),(1525,6004187514353126643102416340590630),(1532,954848893111279751),(1540,138548934615101),(1545,31131979875570177766735876),(1553,9798975495),(1559,14563409992),(1572,10330505466592283009046),(1590,16980295892),(1608,572024229395660865),(1614,1153060609002537147),(1620,1824027674583752780),(1622,120960709206164),(1645,17114734808),(1661,140202833805496),(1666,140202833543321),(1673,4685981958111478079561),(1677,572010483352510493),(1678,279807698175895011507852148768),(1682,7969822190145161560199),(1685,16577495204),(1689,4612240023311276949550),(1696,139102717935742),(1698,4612122917624860639254),(1705,1842020078028251140),(1708,14430052536),(1719,13023838211936606199833),(1720,140204713058492),(1730,106390084321065883868069917),(1732,9335178530960543547549),(1738,26297162157915840696205332),(1739,9076770979996205965462),(1759,9335025395928627650713),(1762,1153060607593439420),(1771,3579060206902842753046),(1772,11806425149670160539665),(1777,1135039063399170237),(1808,140204713058524),(1813,37783101291041913840509001),(1819,279805582112943788293202976836),(1830,1842018980395655174),(1831,15385147560759206117436),(1848,68310360011387797246804053),(1849,17114603704),(1871,1139543211104600252),(1873,1139534415213011092),(1879,1076479072627450006),(1886,12618036865013211799574),(1900,139104395919575),(1902,119311306506264),(1905,1157541660789178452),(1907,140204713033950),(1910,28412966809678330355392520),(1911,140203907539145),(1915,16576921702),(1922,8892344074404938121361),(1926,1783478785128718412),(1936,15975272221136589758489),(1937,572004987136352281),(1945,140750978744473),(1950,4612122914324849532953),(1952,572025878663102529),(1954,10330568534581466963993),(1961,572025878662881333),(1977,38388006967746290789089328),(1984,140202833797321),(1987,1711436585125765173),(1993,31133049971391630768676889),(2003,9482761496798600888512),(2006,102762089251001896586608646),(2007,217707664891948),(2015,139101174472756),(2035,85772108210197),(2039,900803494196871191),(2045,1143983031338934325),(2047,5571488736138276544577),(2050,139104731275316),(2064,132506252411064),(2066,76171182090801048517583012),(2072,31133418937806000879116353),(2079,4686035992510108016665),(2082,28412966877232324765974536),(2083,23386535325167808098723730446384352687040422395924),(2085,8264704341708907126809),(2086,77379517560568170973429912)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2598599 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x22dc3628117114d 0x7e00088b11a26 0x7c007c199001d 0x5c4dd80011162) (w 0x12f400388ff11fa 0x7a01cc00d0a3e 0x7e1a98d130192 0x15645480631211)) (q (w 0x3bdc36d401f803e 0x445882dd1ea6 0x23f400f88f9001e 0x1c00688ff0022) (w 0xc0128039002e 0x3e00380110df2 0x229200bc315015d 0x23f200fc041001a))) (q (q (w 0x3c00f8011002e 0x5e47c800711fe 0xf6c25e80cd1149 0x692006c00d002e) (w 0x2d4078807b00c2 0x1514511857f0566 0x146c37c83a101ba 0x3c00b800d008e)) (q (w 0x3648180110006 0x3e3b182e7071d 0x5e006808711ed 0x7bc00fc81b120d) (w 0x145c00b831503aa 0x62200bc011001a 0xc00b88a505ba 0x2ec40ea4017801a)))) (q (q (q (w 0x42c776888e804b 0x9642c6890700fa 0xe62ba85170ec6 0x1f4448815b0c11) (w 0x9401c89170e92 0x15d428b805d076e 0x1c47e88f903aa 0x5c131800d0006)) (q (w 0x7e452d40258002 0x1f8c0a68ad910ba 0x225c23e8dd90fc2 0x80449d874900fa) (w 0x15d400389351236 0x98c00680030a2e 0x9413d83150002 0x247a01cc0170022))) (q (q (w 0x9418a80010046 0x11e01c80170022 0xbc422286270ef1 0x3ebc372852b1f0e) (w 0x137c3b68c1314f2 0x71415c80b50172 0x2fac0fe82f70386 0x1f844bd8ad90f22)) (q (w 0x224c5668dd90fbe 0x1d2410f807d1fde 0x2c0158201124a 0xe402380150ef6) (w 0x941b2831504f6 0x12f4008815f0236 0x145c0f685750b82 0x5c131800d0006))))) (q (q (q (q (w 0x2e940ec40158002 0x136435e877b0bf6 0x6c424f85170aea 0x5345b3402581ce) (w 0x22dc3a4807d110e 0xc5428b8575023a 0xedc00082630242 0x962ba80248057)) (q (w 0x754012802b1151 0x5447e812106ca 0x4437c8007002e 0x5a00ac003001a) (w 0x15d428b801501ba 0x364818003001a 0x560ea8d1311fd 0x5448e80ab1231))) (q (q (w 0xb9c52a401583aa 0x4400a88f7120e 0x34003811b0a52 0x38ac1a940158162) (w 0x23fc47e8055029e 0x440038015002f 0x100c47f4015801a 0x5c00a80b111f2)) (q (w 0x560068011000e 0x393c4bb853109c9 0x2764418882f013e 0x16641678105023e) (w 0x24ac5e6891f08f2 0x3437c80010302 0x23fc0088015062a 0xd6a00bc00711fa)))) (q (q (q (w 0x28fc0e388750c52 0x154418a80e30582 0x18a43518510804b 0x210c1ad87010a56) (w 0xc5440e882112f6 0x11e471b83950c3a 0x15442528a7f0b1e 0x1c0435183268057)) (q (w 0x1fdc3fa897b107a 0xac75e802d07e6 0x1e943d580251c9a 0x163c2ca8f0d0832) (w 0x38dc53f8395072e 0x11e447d84a50aa2 0x9618a861d076e 0x246401cc59901a5))) (q (q (w 0x540068025008f 0x1c47e88ff0022 0x29c48f4017802e 0x400686f90302) (w 0x3447d40258022 0xb401981fa80ab 0x3af405f858f0212 0xac16f8a7f12a6)) (q (w 0x11e402a84a50aa2 0x4131800711fa 0x5c02380250022 0x1c00a88ff11fa) (w 0x35447d4015801a 0x48447f80b1001a 0x960c88090802f 0x23fc47e803900a9)))))) (q (q (q (q (q (w 0x541ed8017000e 0xa3c5c240159206 0x7a00bc96506c2 0x23dc0078009040a) (w 0x2c4001801503aa 0x3e4c090801100aa 0x2c40ea88f900aa 0x24483401f8242)) (q (w 0x75447b81b70396 0x7c02a80110006 0x7e09080b1002a 0x4400f802500a9) (w 0xecc4a4402b8162 0x6c416e83f11ffe 0xb600088b10a4a 0x1540168a8d11f1))) (q (q (w 0x5400f80b10056 0x4ca016c0030022 0xb601680150056 0x1042019c02511f5) (w 0x16ac02281950d0a 0x22940d882dd00f2 0x241a01cc521062a 0x1160a181b10396)) (q (w 0xb429080330072 0x5400680030162 0x9a016c011003e 0x249c48d80cb00e6) (w 0x340008007126a 0xb4008801f062a 0x940118918804f 0x4418a800d004e)))) (q (q (q (w 0x247a011c02d003e 0x7c006892b08b6 0x1c47e80110002 0x9ec00883151ee6) (w 0x20a2006c02d003e 0x6d403e84890b6e 0x1d2410f83df111e 0xc541db805b120e)) (q (w 0x23f400681d511f2 0x5400180070046 0x3600f8011005a 0x1140ea83150745) (w 0xb400685210056 0x540088003003e 0xb9c00b800e8007 0xc481400d8ec6))) (q (q (w 0x462cd80da8007 0x22f40ce80571139 0x8cc2cb86af131e 0x1c48288ff11ee) (w 0x263a00ac0b10006 0x23dc45e82330d5e 0xc00a80c3120a 0x1d4c3b08914802b)) (q (w 0x242c2948114802f 0x166402b82e0803f 0x1c0ea83b711fe 0x263c45e40238162) (w 0x61401180c3120a 0xb9c19a83910d5e 0x5c00a8305053a 0x241a00ac8f70006))))) (q (q (q (q (w 0x23dc00182e70c2e 0xf6c00f80150047 0x5600380030236 0x31448480051215) (w 0xc3398015003f 0x24144ff88fa802b 0x560018017002a 0xb846a285550085)) (q (w 0x64c02688f11bae 0x24042cc83b70216 0x414e82e711fe 0x7c47b80030162) (w 0x8c00a80030ce6 0x23ea00ac0031722 0x23dc00181150a2e 0x3c3434015802a))) (q (q (w 0x42c2d582050672 0x46c08a85290cfa 0x3141ed8007097a 0x3e05880030ce6) (w 0x19f42ae89c11201 0x3445e40178196 0x40858017120e 0x4541ed8529001e)) (q (w 0x46c3398007018a 0x23dc05884bd0006 0x117c4c3400d802a 0xa1c05e8986801f) (w 0x30445e85810e2a 0x3400089010006 0x23e200ac0b111fe 0xc00a8017800a)))) (q (q (q (w 0x99c32f8b44802b 0x7e4cb86c51dce 0x223c2358a2d0e4d 0x28c05d83e5117a) (w 0xedc00f858d0216 0x241c09386eb11f2 0x23ec0018905002a 0x23fc0d480011202)) (q (w 0x5a00ac00d0162 0xc2cb831900a6 0x6a400089010162 0x8200bc00d062a) (w 0x1bc17e855500ae 0x35c47c83b70166 0xc5400b89070d8a 0x23ec48081a9002a))) (q (q (w 0x2c4006800711fe 0x27fc00140158002 0x8601b8904802f 0x145c66d8907002e) (w 0xc058801511f6 0x412c33e4015801a 0x365200bc0b1001a 0x129400383b700ae)) (q (w 0x5400089010196 0x42c82340238162 0x8c47c8c2f092a 0x3cf406584a50006) (w 0x5400b867d062a 0x340c880b1001a 0x543a98020802b 0x241c058800d0006))))))) (q (q (q (q (q (q (w 0x3600180150e8e 0x2c40068b4f03a9 0xc3398099002b 0x31b42b98028802f) (w 0xc00388f711fe 0x16ac4b64021801a 0x1c02b83b700ba 0x3c12011c0b1001a)) (q (w 0x63c45e888f0aea 0x960c28517030e 0x8c01280c711f5 0x8448281d511fe) (w 0x5c058800d0006 0x7cc476890e8043 0x5c01080c51212 0x3408d80030ce6))) (q (q (w 0x17403a81d4802f 0x3400b80b10043 0x23e400288fa8047 0x19cc0d485970262) (w 0x5c01180b10006 0x23b447c4025801a 0x8c01288ff004f 0xc00b836503e6)) (q (w 0x23fa00bc00d0236 0x23ea011c9070426 0x540ea80231f26 0x3400b80b10006) (w 0x5c30b8916802b 0x19cc00a80c503e6 0x8e08d800d0006 0x5c012c617087d)))) (q (q (q (w 0x19cc00a80c503e6 0x5e08d800d0006 0x46c0038c6d0129 0x7cc01380170046) (w 0xc3398015018a 0x1b72006c00d0236 0x5636b86b1137e 0x34452851f05c9)) (q (w 0x8e00688a4802f 0x37146df40278082 0xc445e83050b02 0x147c00187531a36) (w 0x9c47d8023010a 0x1d1c00b4029920e 0x185a00bc0030052 0xa400b88ab05ba))) (q (q (w 0x336a00bc003001a 0x53c011802b8a3e 0xb60148003001a 0xac1b282bb0005) (w 0x5c01680290006 0xc94452401791f6 0xa600688ff0006 0xc482875f13fd)) (q (w 0x3c14447402b91fe 0x269439a88890a8a 0xc5401189070222 0x23f4015809311ee) (w 0x23fc01485170006 0x336c003800d002e 0x5c47f85170006 0x40c40ea400d91f6))))) (q (q (q (q (w 0x19f40138551094a 0x5e006800711fa 0x3433e845b004d 0x336c483800711fa) (w 0x23fc01185250006 0x3fec33e4017802e 0xa6006800711fa 0xa447c852719b5)) (q (w 0xc47f8017004e 0x5c47c40298046 0x22f42068a04802f 0x19f401383150976) (w 0x5c00388fd001a 0x8c00180290ebe 0xa42928cdb120e 0x1ef2001c0030046))) (q (q (w 0x2adc3c58ca91692 0x365c1b340078346 0x5e2aa8b68801b 0x14b409c84b702d1) (w 0xc5a011c5090d9e 0xfa003c0070612 0xc1e78a610d92 0xd146c44027920a)) (q (w 0xc10a40298006 0xc3a982388057 0x5c40408902805b 0x3502016c02d0002) (w 0x23f4016851f14c2 0x281c47f402d8006 0x9c00180ed005a 0xb64528027920a)))) (q (q (q (w 0x1b6a018c2830445 0x103a019c00305d2 0xe8404183cb0076 0xde00186c90a0a) (w 0xe628286c90065 0xee01b80010135 0x3a8a01fc27b0f41 0x22dc01f88af03ea)) (q (w 0x229c76c88b30076 0x241427080271dba 0x2adc003403f8072 0x20ec126814b0f16) (w 0x20f44d087b70fca 0x1e343c987950f2e 0xd5c48f40078c42 0x449289091242))) (q (q (w 0x141476c803b006e 0x40c0068cac8083 0x1c0968c49016a 0x232c4a689451226) (w 0x28dc020805d014a 0xec257838d0d92 0xdc2828ed904c6 0xfc0bd80030002)) (q (w 0x2dd2003c039120a 0xc48280070a6a 0xa40ac84de800f 0x160407983451442) (w 0x160407989950006 0x1d4c00a400d8006 0x1f3a014c00305d2 0xc5038787059a)))))) (q (q (q (q (q (w 0x97423383668077 0x18bc6b88e21003e 0x2dda00fc73f0d8a 0xba40e783a11a56) (w 0x46447c403f8006 0x23f40008029007e 0xa6482803b000e 0x10600183311939)) (q (w 0x223c235828d0d41 0x240402e81290246 0x23e402088ff0b2e 0xfe429a88f7039a) (w 0x18bc0028753002a 0x56001803b0002 0x123c0ce827d111d 0x343f8846b117a))) (q (q (w 0x146c1d083c50c3e 0xc47c89671206 0x23fc00089010b2e 0x100c4a2400d8076) (w 0x3420e8001169e 0x40138029002a 0xec00388fd005a 0x7c483400d920a)) (q (w 0x146c4308906802b 0xba41a1401f91f2 0x3400f8b4f0006 0x1c47e8905005a) (w 0xa617486d6804f 0x241401d802711fd 0xa60018028804f 0x251439f84790152)))) (q (q (q (w 0x9c4a48ef7127a 0xb40068015003e 0x447e89050076 0x10048024007800e) (w 0x17ea006c0031f7e 0x38416a40158702 0x4da00fc0030562 0x2a013c0030ea2)) (q (w 0x85c10780f5007a 0x207a016c29d003e 0x73c016403b84f6 0x167c5a3402d8006) (w 0x1e6c050807e807b 0x15542a480170616 0x167c1ac8c91007a 0x2a6418040418dc2))) (q (q (w 0x102021c8fd0006 0x302401e404182be 0x23fc12080110082 0x437c890111f2) (w 0x1c37080370236 0xf660483a28023 0x28c415489011206 0x400386f90022)) (q (w 0x241a008c0030072 0x441ec404199b6 0x240c12080a4808b 0x12bc08d88f911fe) (w 0x413186c90a0a 0x1b2428285fe808f 0x440228047120e 0x162008c0370072))))) (q (q (q (q (w 0xe9c5ef8de30d26 0x14dc69585fb01e6 0xcc20086dd0d62 0x1c37c81cf05d2) (w 0x17ea01cc0030002 0x122c1c183a71bc6 0x11600180070df2 0x46021801111f9)) (q (w 0x23f40088505005d 0x33c07e8906805f 0x240c47b85350792 0x141401b890111f2) (w 0xbc0218001000e 0x12d2008c0030022 0x74c1e68485055e 0x14d4079810103e2))) (q (q (w 0x23f2017c0030e96 0xac45240118022 0xcbc14381be8057 0xc6a01bc0030682) (w 0x164135829f15c6 0x250c01b88cf17be 0x1c37c8617004a 0xe428b84c50002)) (q (w 0x73c00f800b06ca 0x9600182e901ea 0x240c09780371179 0xde1db8d130b2e) (w 0x22f417685f30219 0x3cc26a861d08f2 0xdc01280451206 0x240447c88ff076e)))) (q (q (q (w 0x3d428b800b0056 0xfc01c801f098a 0x4400381cf05d2 0x7e00183650002) (w 0xc1d082690789 0x1acc4fe8f40804b 0x104810886f11fe 0x229428f8a99000e)) (q (w 0x1664091402b8006 0x51c0a28049030a 0xdc081808a806f 0x2a64000890108f2) (w 0x229428f80ed01be 0x7c008802b1206 0xf448340378006 0xdc47f8d050312))) (q (q (w 0x229454c802b1206 0x240400f80070df2 0x23fa015c0030002 0x844838213169e) (w 0x7c008800511f2 0x8601580011202 0x1af445e80f31505 0xf142358a930636)) (q (w 0x1c37c88f90742 0x7c010890304f6 0x354c00b40378006 0x4c563810f07fa) (w 0x1741db841f08f2 0x4e0d4861f04f6 0x4c47c851b006d 0x240400f8011000e)))))))) (q (q (q (q (q (q (w 0x84481802b0002 0x143479087fe8027 0x3cc2ba84df0726 0x77c3f0803b117a) (w 0x23fc28b802511f2 0x240c13d861f0026 0x7c480802b0042 0x440008007097a)) (q (w 0x146c1eb40138006 0x5e00180070df2 0x140168b4f02f1 0x14d400089010ce6) (w 0x4c00d801111ee 0x20d46c240058006 0x2dcc45e87fb033a 0x241c3628117005e))) (q (q (w 0x5c47c83b71a26 0x4400380051206 0x14d400d80011202 0x16001801311ee) (w 0x33ec4818bbb11f1 0x23fc28b9021004a 0x240447b8535000a 0xc00080110026)) (q (w 0x3646118fac800b 0x1e00180b501d2 0x85c11b806d0029 0xc4008c003039e) (w 0xb4403382af042e 0xb6c0e781f10936 0xe0473840138006 0x17ea00ac00305b2)))) (q (q (q (w 0x145200bc5fd08a6 0x110a00fc1930f2a 0x8600188ab1dc6 0x23f476c83a91165) (w 0x140aa80210cfa 0x2562010c003120a 0x1448280211532 0x1447d40218006)) (q (w 0xae7a08906804b 0x154453086170036 0x22940018021004a 0x3494034800a8043) (w 0x2e00180e5035a 0x31b2010c0211205 0x960028905085e 0xb6001832f09e1))) (q (q (w 0x13ba017c48d05b1 0x3f9c51b805d0726 0x3efc17486010a8a 0x1d4c165800f068a) (w 0x241474f88530c5e 0x1401288fb11f2 0x3e00180210236 0x1be42238eef0055)) (q (w 0x31400788f7000a 0x35447e402587b6 0x8400288fb004a 0x1d84364904c804b) (w 0xc600185350982 0x111c17486170055 0x170401888f70df2 0x23dc2398003000a))))) (q (q (q (q (w 0x9401888fb11f2 0x46c2e08005001e 0x52007c9030042 0x2b200ac003039e) (w 0x1401740218206 0x15140b940258006 0x122a015c73f0432 0x73c033840501de)) (q (w 0x1b41a6402f8006 0x122c15785fb080a 0x73c16a82d90706 0x3e9c53a40318006) (w 0x2d41c140379e66 0x1744418801709ce 0x4ec0eb401788f2 0xc1b285c1074a))) (q (q (w 0x73c17480248073 0x31b401b40258006 0x19cc2e080050882 0xd944528a99001e) (w 0xa5201bc0030036 0x23e454c83e10b3e 0xc3c01b80011202 0xc00d800f114a)) (q (w 0x2b84182838a8077 0x192469989d7000e 0x34745cc88310c96 0xec48284470ba2) (w 0x11e40028a9911f6 0x240401b88f90c3a 0x9ec28986c90002 0x6c00788a5061e)))) (q (q (q (w 0x229400d80390006 0x111c54840078006 0x23f463684a5076e 0x240401b88f9000e) (w 0x400288fb0036 0x96c11140078006 0xbc10b80110342 0xcc00181cf005a)) (q (w 0x223a008c00305d2 0x20c41fb8acf00ee 0x302401884e717f2 0x1b1400880331fce) (w 0x13b422380ab120e 0xba46ac8c6d11fa 0x3c1b2811b039e 0x1447d80011202))) (q (q (w 0x12a008c003000e 0x9ec482801910c2 0x4480800f0022 0x1f9c3cb84f48033) (w 0x46c2e08b011076 0x6a42a88b8f04f6 0x55c4ab84f48037 0x46c2e0801f0fca)) (q (w 0x6a42a88b8f04f6 0x1447d80110032 0x35ba008c00f000e 0x112c3008b230726) (w 0x3c1a2870f117a 0x23e447d80070352 0x73c21b86d7004a 0xc17480050022)))))) (q (q (q (q (q (w 0x241422380168033 0xba401283050032 0x23ec00781a9039e 0x4447c8007000a) (w 0xcb400740178006 0xaa00cc01111f2 0x6a448284ed0d92 0x187423c800511f6)) (q (w 0x4480801111f2 0x3c00b827b000e 0x5c00d8019120e 0x23ec00888f908f2) (w 0x46003800f000a 0x231444b847f0371 0x54009829b060a 0x73c05586e1121a))) (q (q (w 0xba46ac84ed0aa2 0x11e425840138006 0xd0448482470326 0xc012830503e2) (w 0x11e40dc88bc802f 0x5447c8017060a 0x241422380130dc2 0x73c01a800d120e)) (q (w 0x23ec0008901001e 0x23dc29a8007000a 0x13b2006c0030022 0x448088fd0156) (w 0x15442a781768027 0x4480800d0c3e 0x4c6ac88f908f2 0x14d4003800511f6)))) (q (q (q (w 0xc007801111ee 0x5dc1ca8a9a802b 0x11e400089010326 0x240430f8015009e) (w 0x23e402e84790002 0x1447d80131ab2 0x4447b8535001e 0x1e0018007001a)) (q (w 0x23dc00383fb120d 0xb4a003c0030022 0xc29a400d8006 0x460018a98801f) (w 0x1002009c00307f5 0xc21b40158006 0x66001843a802f 0x130200dc00308c9))) (q (q (w 0xc09d401f8006 0xae001825e804b 0x7c2016c00314c1 0xc174402f8006) (w 0xe00181ce8063 0x34aa016c02d15a1 0x23b200ac015204a 0x5c01440358062)) (q (w 0xc002875f0062 0x142c0194017806a 0x28c448140298d92 0x229201ac00711fe) (w 0xbc0064037a07e 0x3c8c82288bd016a 0x17435a80570b56 0x23dc00780c5003e))))) (q (q (q (q (w 0xb400b88a5006e 0xd463688fd120a 0x23fc481800511f6 0x2cc47a2400d800e) (w 0x129400fc8fd00ae 0x23f44528c2f11ee 0x5c66d89010026 0x241c0008a31005a)) (q (w 0x23ec48188ff001a 0x52006c007000a 0xc01880330d62 0xa447f40038a42) (w 0x944474013800e 0x24140a0827f1812 0x44480836b0c8e 0x23fc45283590002))) (q (q (w 0x1c483812104f6 0xaa00ac013001a 0x23fc45280150d9a 0xf544824015800e) (w 0x1c47f83590972 0x644009800d04f6 0x3e044834017802a 0x2402012c00711fe)) (q (w 0x23fc38e8023002e 0x340128673000e 0x5c00d88f6802f 0x5ba00bc00711fe) (w 0x9ec0c883590042 0x23fc285801b11ee 0x1740068623000e 0x54009801711f2)))) (q (q (q (w 0x266c75789848043 0x4ac7f381031052 0x12742da811b025a 0x8ec13d8191069e) (w 0x6c3a4805111ee 0x8448385b50a16 0x1447d800711fe 0x5c47c805d001a)) (q (w 0x75430180150026 0x23e47398bba8027 0x3433980030062 0x240447e8c6d11fe) (w 0x1c00280130002 0xc1400c800a8007 0x1cd41d188bd111e 0x14946828907073e))) (q (q (w 0x3409088a50022 0x240447d84ed11fa 0xc00280130002 0x72005c00711fe) (w 0x20940078797004e 0x23e400f8ebd11ee 0x241c3a486c5058a 0x3400580570012)) (q (w 0x23ec47e84a509da 0x1400980011202 0x388ff0006 0x0) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h27 h28 h44 h58 h59 h64 h91 h114 h116 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3985 u27 27) u91 91)
  have u81 := (R (R Z3986 u27 27) u91 91)
  have u33 := (R (R Z4051 u27 27) u91 91)
  have u97 := (R (R Z4052 u27 27) u91 91)
  have u53 := (R (R Z4059 u27 27) u91 91)
  have u117 := (R (R Z4060 u27 27) u91 91)
  have u124 := (R (R (R Z4062 u27 27) u60 60) u91 91)
  have u122 := (R u124 (R u121 (R u114 Z2974 114) 121) 124)
  have good : Claims4 f s2598599 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3661,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1017,Z1853,(R (R (R u114 Z2593 114) u116 116) u122 122)⟩,⟨⟨Z258,Z3884,Z258,Z258⟩,Z1205,Z2042,(R Z2880 u64 64)⟩,⟨⟨Z511,(R (R Z4058 u27 27) u91 91),Z511,Z511⟩,(R u85 Z1490 85),Z2250,(R (R Z3181 u58 58) u64 64)⟩,⟨(R u15 Z748 15),Z1650,Z2374,Z3339⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3721,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1066 85),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2657⟩,⟨⟨(R u1 Z417 1),Z3922,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1228,Z2060,(R Z2911 u116 116)⟩,⟨⟨Z576,Z4110,Z576,Z576⟩,Z1519,(R u124 Z2266 124),(R (R Z3233 u59 59) u64 64)⟩,⟨Z792,(R u114 Z1752 114),Z2394,Z3460⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3787,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1109 85),(R u101 Z1940 101),Z2799⟩,⟨⟨Z470,Z3949,Z470,Z470⟩,(R Z1313 u58 58),(R (R Z2138 u44 44) u58 58),(R u121 Z2944 121)⟩,⟨⟨Z612,Z4139,Z612,Z612⟩,Z1543,(R u101 Z2322 101),Z3292⟩,⟨Z883,(R Z1788 u33 33),Z2435,Z3522⟩⟩,⟨⟨⟨Z174,Z3831,Z174,Z174⟩,(R u85 Z1166 85),(R u101 Z1995 101),Z2841⟩,⟨⟨Z495,Z4032,Z495,Z495⟩,Z1434,Z2170,(R u57 Z3106 57)⟩,⟨Z678,Z1588,Z2353,(R u124 Z3308 124)⟩,⟨(R (R Z957 u17 17) u27 27),Z1822,Z2477,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3668,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1029,(R Z1865 u116 116),(R Z2616 u59 59)⟩,⟨⟨(R Z271 u5 5),Z3896,(R Z271 u5 5),(R Z271 u5 5)⟩,Z1216,Z2046,(R Z2884 u64 64)⟩,⟨⟨(R u15 Z517 15),Z4067,(R u15 Z517 15),(R u15 Z517 15)⟩,Z1503,Z2254,Z3187⟩,⟨(R u15 Z779 15),Z1654,Z2379,Z3380⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3746,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1078 21),(R u37 Z1908 37),Z2768⟩,⟨⟨(R u65 Z440 65),Z3928,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1235,(R u57 Z2074 57),(R u57 Z2926 57)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4115,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1527,Z2271,Z3239⟩,⟨Z796,Z1756,(R u15 Z2400 15),Z3500⟩⟩,⟨⟨⟨Z141,Z3810,Z141,Z141⟩,(R u21 Z1130 21),(R u37 Z1960 37),Z2812⟩,⟨⟨Z474,Z3954,Z474,Z474⟩,Z1319,(R (R Z2143 u44 44) u58 58),(R u124 (R u121 Z3028 121) 124)⟩,⟨⟨Z616,Z4153,Z616,Z616⟩,Z1547,Z2332,(R u124 Z3296 124)⟩,⟨Z920,Z1799,(R Z2457 u44 44),Z3563⟩⟩,⟨⟨⟨Z178,Z3866,Z178,Z178⟩,(R u85 Z1171 85),(R u101 Z2000 101),Z2851⟩,⟨⟨Z499,Z4038,Z499,Z499⟩,(R u124 Z1439 124),(R (R Z2194 u44 44) u59 59),(R u57 Z3118 57)⟩,⟨Z700,Z1614,Z2359,Z3318⟩,⟨Z972,Z1834,Z2483,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3708,(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1038 u116 116),(R Z1869 u116 116),Z2639⟩,⟨⟨Z372,Z3903,Z372,Z372⟩,Z1220,Z2051,Z2899⟩,⟨⟨(R u15 Z530 15),Z4072,(R u15 Z530 15),(R u15 Z530 15)⟩,Z1511,Z2258,Z3200⟩,⟨(R u15 Z783 15),Z1658,Z2385,Z3434⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3759,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u21 Z1083 21),(R u37 Z1913 37),(R u114 Z2791 114)⟩,⟨⟨(R u65 Z450 65),Z3933,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u121 Z1271 121),(R u121 Z2096 121),(R u121 Z2936 121)⟩,⟨⟨Z597,Z4123,Z597,Z597⟩,Z1533,(R u37 Z2287 37),Z3246⟩,⟨Z816,Z1765,Z2411,Z3508⟩⟩,⟨⟨⟨Z155,Z3820,Z155,Z155⟩,(R u21 Z1140 21),(R u37 Z1970 37),Z2823⟩,⟨⟨Z478,Z4017,Z478,Z478⟩,(R Z1336 u122 122),Z2152,(R u124 Z3088 124)⟩,⟨(R u15 Z622 15),(R u15 Z1556 15),Z2341,Z3300⟩,⟨(R u114 Z925 114),Z1810,(R (R Z2461 u44 44) u64 64),Z3569⟩⟩,⟨⟨⟨Z183,Z3875,Z183,Z183⟩,Z1191,Z2019,(R Z2858 u117 117)⟩,⟨⟨Z503,Z4046,Z503,Z503⟩,Z1470,Z2201,(R u121 Z3143 121)⟩,⟨Z718,(R Z1630 u64 64),Z2366,Z3323⟩,⟨(R (R Z988 u81 81) u91 91),(R Z1842 u44 44),Z2487,Z3649⟩⟩⟩,⟨⟨⟨⟨Z61,Z3715,Z61,Z61⟩,(R u21 Z1044 21),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z2644 u116 116)⟩,⟨⟨Z404,Z3909,Z404,Z404⟩,Z1224,Z2056,(R Z2907 u116 116)⟩,⟨⟨(R (R Z564 u79 79) u91 91),Z4103,(R (R Z564 u79 79) u91 91),(R (R Z564 u79 79) u91 91)⟩,Z1515,Z2262,(R Z3209 u122 122)⟩,⟨(R u15 Z787 15),(R (R Z1735 u33 33) u50 50),(R u15 Z2389 15),Z3446⟩⟩,⟨⟨⟨Z113,Z3763,Z113,Z113⟩,(R u85 Z1105 85),(R u101 Z1936 101),Z2795⟩,⟨⟨Z462,Z3943,Z462,Z462⟩,Z1296,(R u121 Z2109 121),(R u121 Z2940 121)⟩,⟨⟨Z606,Z4131,Z606,Z606⟩,Z1539,(R u101 Z2313 101),Z3261⟩,⟨Z820,Z1774,Z2420,Z3514⟩⟩,⟨⟨⟨Z159,Z3827,Z159,Z159⟩,(R u21 Z1145 21),Z1983,Z2837⟩,⟨⟨Z488,Z4024,Z488,Z488⟩,(R Z1340 u122 122),(R Z2166 u122 122),(R u124 (R Z3101 u122 122) 124)⟩,⟨Z654,(R u15 Z1563 15),Z2345,Z3304⟩,⟨(R Z930 u81 81),(R Z1817 u97 97),Z2471,Z3602⟩⟩,⟨⟨⟨Z187,Z3880,Z187,Z187⟩,Z1199,Z2028,Z2869⟩,⟨⟨Z507,(R (R Z4053 u27 27) u91 91),Z507,Z507⟩,(R u85 Z1482 85),Z2218,Z3158⟩,⟨Z722,Z1638,Z2370,Z3329⟩,⟨(R Z1013 u28 28),Z1846,(R (R (R u114 Z2588 114) u116 116) u122 122),Z3654⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3663,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z1020,Z1855,Z2594⟩,⟨⟨Z262,Z3885,Z262,Z262⟩,Z1213,Z2043,(R Z2881 u64 64)⟩,⟨⟨Z512,(R (R Z4061 u27 27) u91 91),Z512,Z512⟩,(R u85 Z1493 85),Z2251,(R Z3183 u58 58)⟩,⟨(R u15 Z749 15),Z1651,Z2375,Z3340⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3722,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z1905,Z2666⟩,⟨⟨(R u1 Z421 1),Z3923,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1229,Z2064,(R u57 Z2923 57)⟩,⟨⟨(R Z586 u28 28),Z4112,(R Z586 u28 28),(R Z586 u28 28)⟩,Z1520,Z2267,(R (R Z3234 u59 59) u64 64)⟩,⟨Z793,Z1753,(R u15 Z2395 15),Z3467⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3789,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1111 85),(R u101 Z1941 101),(R Z2803 u117 117)⟩,⟨⟨Z471,Z3950,Z471,Z471⟩,(R (R Z1314 u28 28) u58 58),(R (R Z2140 u44 44) u58 58),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z613,Z4140,Z613,Z613⟩,Z1544,Z2325,Z3293⟩,⟨Z894,Z1796,Z2437,Z3524⟩⟩,⟨⟨⟨Z175,Z3832,Z175,Z175⟩,(R u85 Z1167 85),(R u101 Z1996 101),Z2842⟩,⟨⟨Z496,Z4033,Z496,Z496⟩,(R u124 Z1435 124),Z2188,(R u57 Z3111 57)⟩,⟨Z694,(R (R Z1600 u79 79) u91 91),Z2354,(R u124 Z3309 124)⟩,⟨(R (R Z962 u17 17) u27 27),Z1825,Z2479,Z3617⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3670,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z1032,Z1866,(R Z2618 u59 59)⟩,⟨⟨Z287,Z3900,Z287,Z287⟩,Z1217,Z2048,(R Z2885 u64 64)⟩,⟨⟨(R u15 Z519 15),Z4068,(R u15 Z519 15),(R u15 Z519 15)⟩,Z1504,(R u124 Z2255 124),Z3188⟩,⟨(R u15 Z780 15),Z1655,Z2380,Z3417⟩⟩,⟨⟨⟨Z88,Z3747,Z88,Z88⟩,(R u21 Z1080 21),(R u37 Z1910 37),(R (R Z2776 u50 50) u53 53)⟩,⟨⟨(R u65 Z443 65),Z3929,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u57 Z1242 57),(R u57 Z2076 57),(R u57 Z2927 57)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4117,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,Z1529,(R u37 Z2278 37),Z3240⟩,⟨Z797,(R u114 Z1757 114),(R u15 Z2401 15),Z3501⟩⟩,⟨⟨⟨Z149,Z3813,Z149,Z149⟩,(R u21 Z1131 21),(R u37 Z1961 37),Z2813⟩,⟨⟨Z475,Z3957,Z475,Z475⟩,Z1325,Z2145,(R u121 Z3036 121)⟩,⟨⟨Z617,Z4163,Z617,Z617⟩,Z1548,Z2333,(R u124 Z3297 124)⟩,⟨(R u114 Z922 114),Z1800,(R (R Z2458 u44 44) u64 64),Z3564⟩⟩,⟨⟨⟨Z179,Z3868,Z179,Z179⟩,Z1182,Z2011,(R Z2853 u117 117)⟩,⟨⟨Z500,Z4039,Z500,Z500⟩,(R u124 Z1440 124),(R (R Z2195 u44 44) u59 59),(R u121 Z3132 121)⟩,⟨Z708,(R Z1627 u28 28),Z2361,Z3319⟩,⟨Z981,(R Z1839 u44 44),Z2484,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3710,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1039 u116 116),(R Z1870 u116 116),(R Z2641 u116 116)⟩,⟨⟨Z401,Z3906,Z401,Z401⟩,Z1221,Z2052,Z2900⟩,⟨⟨Z542,Z4075,Z542,Z542⟩,Z1512,(R u124 Z2259 124),(R Z3205 u122 122)⟩,⟨(R u15 Z784 15),Z1712,(R u15 Z2386 15),Z3436⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3760,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1085 21),(R u101 Z1932 101),(R u114 Z2792 114)⟩,⟨⟨Z455,Z3936,Z455,Z455⟩,(R u121 Z1280 121),(R u121 Z2100 121),(R u121 Z2937 121)⟩,⟨⟨Z603,Z4124,Z603,Z603⟩,Z1536,(R u101 Z2304 101),Z3258⟩,⟨Z817,Z1770,Z2413,Z3509⟩⟩,⟨⟨⟨Z156,Z3823,Z156,Z156⟩,(R u21 Z1142 21),(R u37 Z1971 37),Z2824⟩,⟨⟨Z479,(R (R Z4018 u27 27) u91 91),Z479,Z479⟩,(R Z1337 u122 122),Z2154,(R u124 Z3097 124)⟩,⟨(R Z643 u5 5),Z1557,Z2342,(R u124 Z3301 124)⟩,⟨(R u114 Z927 114),Z1811,Z2462,Z3570⟩⟩,⟨⟨⟨Z184,Z3876,Z184,Z184⟩,Z1193,Z2022,Z2859⟩,⟨⟨Z504,Z4048,Z504,Z504⟩,(R u85 Z1475 85),Z2205,(R u121 Z3144 121)⟩,⟨Z719,(R (R Z1631 u28 28) u64 64),Z2367,Z3325⟩,⟨Z989,(R Z1843 u44 44),Z2488,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3716,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1889 101),(R Z2645 u116 116)⟩,⟨⟨Z405,Z3914,Z405,Z405⟩,Z1225,Z2057,(R Z2908 u116 116)⟩,⟨⟨Z565,Z4104,Z565,Z565⟩,Z1516,(R u124 Z2263 124),(R Z3210 u122 122)⟩,⟨Z789,(R (R Z1737 u33 33) u50 50),Z2390,Z3449⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3764,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1106 85),(R u101 Z1937 101),(R u114 Z2796 114)⟩,⟨⟨Z463,Z3944,Z463,Z463⟩,(R (R Z1310 u28 28) u58 58),(R Z2112 u97 97),(R u121 Z2941 121)⟩,⟨⟨Z607,Z4132,Z607,Z607⟩,Z1540,(R u101 Z2316 101),Z3262⟩,⟨Z821,Z1775,Z2425,Z3515⟩⟩,⟨⟨⟨Z160,Z3828,Z160,Z160⟩,(R u85 Z1156 85),(R u101 Z1985 101),Z2838⟩,⟨⟨Z489,Z4025,Z489,Z489⟩,Z1431,(R Z2167 u122 122),(R u124 (R (R Z3102 u116 116) u122 122) 124)⟩,⟨(R (R Z665 u69 69) u79 79),(R u15 Z1569 15),Z2346,Z3305⟩,⟨Z936,Z1818,Z2472,Z3613⟩⟩,⟨⟨⟨Z188,Z3881,Z188,Z188⟩,Z1200,Z2029,Z2872⟩,⟨⟨Z508,(R (R Z4054 u27 27) u91 91),Z508,Z508⟩,(R u85 Z1484 85),Z2219,Z3178⟩,⟨Z723,Z1644,Z2371,Z3331⟩,⟨(R Z1014 u28 28),Z1848,(R (R (R u114 Z2589 114) u116 116) u122 122),Z3656⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3665,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1023,Z1859,Z2613⟩,⟨⟨Z265,Z3886,Z265,Z265⟩,Z1214,Z2044,Z2882⟩,⟨⟨(R u15 Z513 15),(R (R Z4063 u27 27) u91 91),(R u15 Z513 15),(R u15 Z513 15)⟩,Z1500,(R u124 Z2252 124),(R (R Z3184 u58 58) u64 64)⟩,⟨Z777,Z1652,Z2376,Z3341⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3724,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1076,(R u37 Z1906 37),Z2753⟩,⟨⟨(R u65 Z434 65),(R (R Z3924 u27 27) u91 91),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1231,(R u57 Z2067 57),(R u57 Z2924 57)⟩,⟨⟨(R Z587 u44 44),Z4113,(R Z587 u44 44),(R Z587 u44 44)⟩,Z1521,(R u124 Z2268 124),(R (R Z3236 u59 59) u64 64)⟩,⟨Z794,(R u114 Z1754 114),(R u15 Z2398 15),Z3491⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3791,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1112 85),Z1958,Z2806⟩,⟨⟨Z472,Z3951,Z472,Z472⟩,Z1316,(R (R Z2141 u44 44) u58 58),(R u124 (R u121 Z3026 121) 124)⟩,⟨⟨Z614,Z4150,Z614,Z614⟩,Z1545,Z2329,Z3294⟩,⟨Z897,Z1797,Z2450,Z3525⟩⟩,⟨⟨⟨Z176,Z3854,Z176,Z176⟩,(R u85 Z1168 85),(R u101 Z1997 101),Z2849⟩,⟨⟨Z497,(R (R Z4034 u27 27) u91 91),Z497,Z497⟩,(R u124 Z1436 124),(R (R Z2191 u44 44) u59 59),(R u57 Z3112 57)⟩,⟨Z697,Z1606,Z2356,Z3314⟩,⟨Z968,Z1830,Z2480,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3680,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1036,(R Z1867 u116 116),(R Z2619 u59 59)⟩,⟨⟨(R Z298 u69 69),Z3901,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1218,Z2049,Z2887⟩,⟨⟨Z521,Z4069,Z521,Z521⟩,Z1507,Z2256,Z3198⟩,⟨(R u15 Z781 15),Z1656,Z2382,Z3432⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3756,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1081 21),(R u37 Z1911 37),(R (R Z2778 u50 50) u53 53)⟩,⟨⟨(R u65 Z446 65),Z3930,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u57 Z1245 57),(R u57 Z2080 57),(R u57 Z2928 57)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4120,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,Z1530,(R u37 Z2281 37),Z3242⟩,⟨Z814,(R u114 Z1758 114),(R u15 Z2402 15),Z3505⟩⟩,⟨⟨⟨Z150,Z3816,Z150,Z150⟩,(R u21 Z1132 21),(R u37 Z1962 37),Z2814⟩,⟨⟨Z476,Z3959,Z476,Z476⟩,Z1326,Z2147,(R u121 Z3037 121)⟩,⟨⟨(R u15 Z619 15),Z4164,(R u15 Z619 15),(R u15 Z619 15)⟩,Z1550,Z2335,Z3298⟩,⟨Z923,Z1801,(R Z2459 u64 64),Z3566⟩⟩,⟨⟨⟨Z181,Z3873,Z181,Z181⟩,Z1187,Z2016,(R Z2855 u117 117)⟩,⟨⟨Z501,Z4040,Z501,Z501⟩,(R Z1441 u91 91),Z2197,(R u121 Z3137 121)⟩,⟨Z709,(R (R Z1628 u28 28) u64 64),Z2362,Z3321⟩,⟨(R (R Z983 u81 81) u91 91),(R Z1840 u44 44),Z2485,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3712,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1040 u116 116),(R u37 Z1873 37),(R Z2642 u116 116)⟩,⟨⟨Z402,Z3907,Z402,Z402⟩,Z1222,Z2054,Z2905⟩,⟨⟨Z547,Z4077,Z547,Z547⟩,Z1513,Z2260,(R Z3206 u122 122)⟩,⟨(R u15 Z785 15),Z1723,Z2387,Z3437⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3761,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1103 85),(R u101 Z1933 101),Z2793⟩,⟨⟨Z459,Z3938,Z459,Z459⟩,(R (R Z1282 u81 81) u91 91),(R u121 Z2102 121),(R u121 Z2938 121)⟩,⟨⟨Z604,Z4126,Z604,Z604⟩,Z1537,(R u101 Z2307 101),Z3259⟩,⟨Z818,Z1771,Z2414,Z3510⟩⟩,⟨⟨⟨Z157,Z3825,Z157,Z157⟩,(R u21 Z1143 21),(R u37 Z1972 37),(R Z2829 u53 53)⟩,⟨⟨Z484,Z4019,Z484,Z484⟩,(R Z1338 u122 122),Z2158,(R u124 (R (R Z3099 u116 116) u122 122) 124)⟩,⟨Z650,(R u15 Z1561 15),Z2343,(R u124 Z3302 124)⟩,⟨(R u114 Z928 114),(R Z1813 u97 97),Z2465,Z3591⟩⟩,⟨⟨⟨Z185,Z3878,Z185,Z185⟩,Z1195,Z2023,Z2862⟩,⟨⟨Z505,Z4049,Z505,Z505⟩,(R u85 Z1478 85),Z2213,(R u121 Z3150 121)⟩,⟨Z720,(R (R Z1632 u28 28) u64 64),Z2368,Z3327⟩,⟨(R Z1010 u28 28),(R Z1844 u44 44),(R u121 (R u114 Z2516 114) 121),Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3718,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1060 85),(R u101 Z1891 101),Z2653⟩,⟨⟨Z406,Z3917,Z406,Z406⟩,Z1226,Z2058,Z2909⟩,⟨⟨Z566,Z4105,Z566,Z566⟩,Z1517,Z2264,Z3211⟩,⟨Z790,Z1749,(R u15 Z2391 15),Z3456⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3784,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1107 85),(R u101 Z1938 101),(R u114 Z2797 114)⟩,⟨⟨Z465,(R (R Z3945 u27 27) u91 91),Z465,Z465⟩,(R (R Z1311 u28 28) u58 58),Z2117,(R u121 Z2942 121)⟩,⟨⟨Z610,Z4134,Z610,Z610⟩,Z1541,(R u101 Z2317 101),Z3263⟩,⟨Z822,Z1782,(R Z2430 u79 79),Z3517⟩⟩,⟨⟨⟨Z161,Z3829,Z161,Z161⟩,(R u85 Z1157 85),(R u101 Z1986 101),Z2839⟩,⟨⟨Z491,Z4027,Z491,Z491⟩,Z1432,(R Z2168 u122 122),(R u124 (R (R Z3104 u116 116) u122 122) 124)⟩,⟨(R (R Z670 u69 69) u79 79),(R u15 Z1573 15),Z2348,Z3306⟩,⟨Z943,Z1819,Z2473,Z3614⟩⟩,⟨⟨⟨Z191,Z3882,Z191,Z191⟩,Z1201,Z2030,Z2875⟩,⟨⟨Z509,(R (R Z4055 u27 27) u91 91),Z509,Z509⟩,(R u85 Z1487 85),Z2220,(R (R Z3179 u58 58) u64 64)⟩,⟨(R u15 Z740 15),Z1646,Z2372,Z3333⟩,⟨(R Z1015 u28 28),Z1849,(R (R (R u114 Z2591 114) u116 116) u122 122),Z3658⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3666,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1026,Z1862,(R Z2615 u59 59)⟩,⟨⟨(R Z270 u5 5),Z3895,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1215,Z2045,(R Z2883 u64 64)⟩,⟨⟨Z516,(R (R Z4064 u27 27) u91 91),Z516,Z516⟩,Z1501,Z2253,Z3186⟩,⟨(R u15 Z778 15),Z1653,Z2377,Z3378⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3742,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1077 21),(R u37 Z1907 37),Z2767⟩,⟨⟨(R u65 Z437 65),Z3925,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1232,(R u57 Z2070 57),(R u57 Z2925 57)⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4114,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,Z1525,(R u124 Z2269 124),(R Z3237 u59 59)⟩,⟨Z795,(R u114 Z1755 114),Z2399,Z3495⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3792,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1129,(R u37 Z1959 37),Z2811⟩,⟨⟨Z473,Z3952,Z473,Z473⟩,Z1317,(R Z2142 u58 58),(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨Z615,Z4152,Z615,Z615⟩,Z1546,Z2330,(R u124 Z3295 124)⟩,⟨(R (R Z906 u17 17) u50 50),Z1798,(R (R Z2456 u44 44) u64 64),Z3547⟩⟩,⟨⟨⟨Z177,Z3861,Z177,Z177⟩,(R u85 Z1170 85),(R u101 Z1998 101),Z2850⟩,⟨⟨Z498,Z4035,Z498,Z498⟩,(R u124 Z1438 124),(R (R Z2193 u44 44) u59 59),(R u57 Z3117 57)⟩,⟨Z698,Z1609,Z2358,Z3317⟩,⟨Z969,Z1831,Z2482,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3707,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1037 u116 116),(R Z1868 u116 116),Z2636⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R (R Z3902 u27 27) u91 91),(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1219,Z2050,Z2889⟩,⟨⟨(R u15 Z525 15),Z4070,(R u15 Z525 15),(R u15 Z525 15)⟩,Z1510,(R u124 Z2257 124),Z3199⟩,⟨(R u15 Z782 15),Z1657,Z2383,Z3433⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3758,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1082 21),(R u37 Z1912 37),(R u114 Z2790 114)⟩,⟨⟨(R u65 Z449 65),Z3931,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u121 Z1268 121),(R u121 Z2093 121),(R u121 Z2935 121)⟩,⟨⟨Z594,Z4122,Z594,Z594⟩,Z1532,(R u37 Z2285 37),Z3245⟩,⟨Z815,(R Z1760 u97 97),Z2409,Z3506⟩⟩,⟨⟨⟨Z151,Z3817,Z151,Z151⟩,(R u21 Z1133 21),(R u37 Z1969 37),Z2815⟩,⟨⟨Z477,Z3960,Z477,Z477⟩,Z1328,Z2148,(R u121 Z3039 121)⟩,⟨⟨(R u15 Z621 15),Z4167,(R u15 Z621 15),(R u15 Z621 15)⟩,Z1553,Z2340,Z3299⟩,⟨(R u114 Z924 114),Z1808,(R (R Z2460 u44 44) u64 64),Z3568⟩⟩,⟨⟨⟨Z182,Z3874,Z182,Z182⟩,Z1189,Z2017,(R Z2856 u117 117)⟩,⟨⟨Z502,Z4041,Z502,Z502⟩,(R u21 Z1449 21),Z2198,(R u121 Z3138 121)⟩,⟨Z712,(R (R Z1629 u28 28) u64 64),Z2365,Z3322⟩,⟨(R Z985 u81 81),Z1841,Z2486,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3713,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1041 u116 116),(R u37 Z1875 37),(R Z2643 u116 116)⟩,⟨⟨Z403,Z3908,Z403,Z403⟩,Z1223,Z2055,(R Z2906 u116 116)⟩,⟨⟨(R (R Z559 u79 79) u91 91),Z4078,(R (R Z559 u79 79) u91 91),(R (R Z559 u79 79) u91 91)⟩,Z1514,(R u124 Z2261 124),(R Z3207 u122 122)⟩,⟨(R u15 Z786 15),Z1727,Z2388,Z3439⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3762,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1104 85),(R u101 Z1934 101),Z2794⟩,⟨⟨Z460,Z3939,Z460,Z460⟩,Z1288,(R u121 Z2106 121),(R u121 Z2939 121)⟩,⟨⟨Z605,Z4129,Z605,Z605⟩,Z1538,(R u101 Z2310 101),Z3260⟩,⟨Z819,Z1773,Z2416,Z3512⟩⟩,⟨⟨⟨Z158,Z3826,Z158,Z158⟩,(R u21 Z1144 21),(R u37 Z1974 37),(R Z2832 u53 53)⟩,⟨⟨Z486,Z4022,Z486,Z486⟩,(R Z1339 u122 122),(R Z2164 u122 122),(R u124 (R (R Z3100 u116 116) u122 122) 124)⟩,⟨Z651,Z1562,Z2344,(R u124 Z3303 124)⟩,⟨(R u114 Z929 114),(R Z1814 u97 97),Z2469,Z3598⟩⟩,⟨⟨⟨Z186,Z3879,Z186,Z186⟩,Z1197,Z2025,Z2863⟩,⟨⟨Z506,(R (R Z4050 u27 27) u91 91),Z506,Z506⟩,(R u85 Z1481 85),Z2217,(R Z3155 u117 117)⟩,⟨Z721,Z1633,Z2369,Z3328⟩,⟨(R Z1011 u28 28),Z1845,(R u114 Z2586 114),Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3719,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1062 85),(R u101 Z1895 101),Z2654⟩,⟨⟨(R u1 Z408 1),Z3918,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1227,Z2059,(R Z2910 u116 116)⟩,⟨⟨Z567,Z4107,Z567,Z567⟩,Z1518,(R u124 Z2265 124),(R (R Z3232 u59 59) u64 64)⟩,⟨Z791,(R u114 Z1750 114),(R u15 Z2392 15),Z3458⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3786,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1108 85),(R u101 Z1939 101),(R u114 Z2798 114)⟩,⟨⟨Z469,Z3946,Z469,Z469⟩,(R (R Z1312 u28 28) u58 58),Z2135,(R u121 Z2943 121)⟩,⟨⟨Z611,Z4137,Z611,Z611⟩,Z1542,(R u101 Z2320 101),(R u124 Z3291 124)⟩,⟨Z823,Z1785,(R Z2434 u79 79),Z3521⟩⟩,⟨⟨⟨Z173,Z3830,Z173,Z173⟩,(R u85 Z1159 85),(R u101 Z1987 101),Z2840⟩,⟨⟨Z492,Z4030,Z492,Z492⟩,(R u124 Z1433 124),(R Z2169 u122 122),Z3105⟩,⟨Z671,Z1583,Z2351,(R u124 Z3307 124)⟩,⟨Z946,Z1821,Z2474,Z3615⟩⟩,⟨⟨⟨Z247,Z3883,Z247,Z247⟩,Z1202,Z2031,Z2878⟩,⟨⟨Z510,(R (R Z4056 u27 27) u91 91),Z510,Z510⟩,(R u85 Z1488 85),Z2221,(R (R Z3180 u58 58) u64 64)⟩,⟨(R u15 Z747 15),Z1648,Z2373,Z3337⟩,⟨Z1016,Z1851,(R (R u114 Z2592 114) u122 122),Z3660⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

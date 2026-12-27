import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2355500 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 35738356211759) (lf 3408153) (lf 9518817198302440767492)) (node (lf 46732801155093) (lf 14027448463) (lf 3416479) (lf 46732801155093)) (node (lf 88521357631633) (lf 139103322218709) (lf 1032299) (lf 88521357631633)) (node (lf 12819226791) (lf 13577312605488510992432) (lf 12819226791) (lf 12819226791))) (node (node (lf 13221798021) (lf 1613893) (lf 3473717) (lf 13221798021)) (node (lf 30238247673875) (lf 8855446076609906966728) (lf 10470015004) (lf 30238247673875)) (node (lf 12148088997) (lf 1843297) (lf 12148088997) (lf 12148088997)) (node (lf 12550824083) (lf 1040471) (lf 12550824083) (lf 12550824083))) (node (node (lf 40134926016521) (lf 127008023044231) (lf 3490121) (lf 40134926016521)) (node (lf 711652314142883974) (lf 120960574963860) (lf 12080627764) (lf 711652314142883974)) (node (lf 10920688686960707141640) (lf 131407143297191) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 1396149973036613654) (lf 1711436585126035516) (lf 1396149973036613654) (lf 1396149973036613654))) (node (node (lf 10134659219) (lf 1053962173398220994) (lf 3440993) (lf 10134659219)) (node (lf 121506840682637) (lf 53332555817045) (lf 117660629778496) (lf 121506840682637)) (node (lf 1925307) (lf 16175177901) (lf 1925307) (lf 1925307)) (node (lf 35738221977629) (lf 1157563658807279808) (lf 35738221977629) (lf 35738221977629)))) (node (node (node (lf 1204359) (lf 69823350956063) (lf 3522841) (lf 1204359)) (node (lf 99516339626131) (lf 53331750412361) (lf 3383707) (lf 99516339626131)) (node (lf 123705863954585) (lf 121510330736797) (lf 16912466044) (lf 123705863954585)) (node (lf 16040452239) (lf 141303419363565) (lf 16040452239) (lf 16040452239))) (node (node (lf 11208302727) (lf 117111478853765) (lf 3359035) (lf 11208302727)) (node (lf 30238247673863) (lf 14295916691) (lf 442403) (lf 30238247673863)) (node (lf 12148056197) (lf 141302345474257) (lf 12148056197) (lf 12148056197)) (node (lf 169328817643540) (lf 2097401) (lf 169328817643540) (lf 169328817643540))) (node (node (lf 7379454317793297612932) (lf 12101532530700077023240) (lf 3293515) (lf 7379454317793297612932)) (node (lf 153933305790472) (lf 1540282755446259734) (lf 13422362678) (lf 153933305790472)) (node (lf 101716168335525) (lf 62129454243881) (lf 101716168335525) (lf 101716168335525)) (node (lf 136902151184553) (lf 141304224653533) (lf 136902151184553) (lf 136902151184553))) (node (node (lf 12013756563) (lf 14832771277) (lf 3539297) (lf 12013756563)) (node (lf 8117414157133615890572) (lf 68725987057749) (lf 1597566) (lf 8117414157133615890572)) (node (lf 7315234853) (lf 9298240007368015970476) (lf 7315234853) (lf 7315234853)) (node (lf 68723570810925) (lf 3227907) (lf 68723570810925) (lf 68723570810925)))) (node (node (node (lf 873787397950718084) (lf 175926223028284) (lf 3506473) (lf 873787397950718084)) (node (lf 117108257235077) (lf 53331750363153) (lf 109960827043856) (lf 117108257235077)) (node (lf 1351843) (lf 69825498701915) (lf 1351843) (lf 1351843)) (node (lf 35737416605737) (lf 1085498367919390896) (lf 35737416605737) (lf 35737416605737))) (node (node (lf 13356032135) (lf 13758931077) (lf 3440961) (lf 13356032135)) (node (lf 84023517438318590189256710) (lf 1744981) (lf 1032227) (lf 84023517438318590189256710)) (node (lf 30239321546759) (lf 15906414757) (lf 30239321546759) (lf 30239321546759)) (node (lf 101716973740197) (lf 16980599003) (lf 101716973740197) (lf 101716973740197))) (node (node (lf 87420906365063) (lf 110514207752328) (lf 3424597) (lf 87420906365063)) (node (lf 101715631349897) (lf 14430027926) (lf 15435874358) (lf 101715631349897)) (node (lf 101716168319113) (lf 1958123) (lf 101716168319113) (lf 101716168319113)) (node (lf 1414164371881811994) (lf 1153060608667254972) (lf 1414164371881811994) (lf 1414164371881811994))) (node (node (lf 15944596496403) (lf 13758931085) (lf 3441009) (lf 15944596496403)) (node (lf 10551960982613777399822) (lf 68725718556701) (lf 14228111444) (lf 10551960982613777399822)) (node (lf 11611185293) (lf 132507192058063) (lf 11611185293) (lf 11611185293)) (node (lf 106115557138589) (lf 3350935) (lf 106115557138589) (lf 106115557138589)))) (node (node (node (lf 11074117765) (lf 9445602264933595545776) (lf 3309867) (lf 11074117765)) (node (lf 117110136283269) (lf 123709085573265) (lf 10201579544) (lf 117110136283269)) (node (lf 29140078370853) (lf 69825498701903) (lf 29140078370853) (lf 29140078370853)) (node (lf 62125695639569) (lf 137454121795762) (lf 62125695639569) (lf 62125695639569))) (node (node (lf 22541666164741) (lf 127007486189767) (lf 3547567) (lf 22541666164741)) (node (lf 118208171548823) (lf 186922681532436) (lf 117659019165736) (lf 118208171548823)) (node (lf 127005338427527) (lf 129757540286628) (lf 127005338427527) (lf 127005338427527)) (node (lf 846777897163571348) (lf 2072701) (lf 846777897163571348) (lf 846777897163571348))) (node (node (lf 7674638247921714299016) (lf 1695949) (lf 3211615) (lf 7674638247921714299016)) (node (lf 102815008792731) (lf 14698569883) (lf 16643981366) (lf 102815008792731)) (node (lf 1433773) (lf 68727060930605) (lf 1433773) (lf 1433773)) (node (lf 35738222026805) (lf 141304224751809) (lf 35738222026805) (lf 35738222026805))) (node (node (lf 29139004497941) (lf 7449862223) (lf 3449251) (lf 29139004497941)) (node (lf 855771900802187406) (lf 123709890977949) (lf 15033417824) (lf 855771900802187406)) (node (lf 1433647) (lf 1974385) (lf 1433647) (lf 1433647)) (node (lf 9298023808194401632412) (lf 3547567) (lf 9298023808194401632412) (lf 9298023808194401632412))))) (node (node (node (node (lf 1106053) (lf 35738356211743) (lf 3424537) (lf 1106053)) (node (lf 46732801187861) (lf 16040714439) (lf 3441021) (lf 46732801187861)) (node (lf 106113677910173) (lf 123709890928797) (lf 1925246) (lf 106113677910173)) (node (lf 11745419407) (lf 111225344864161882050265136) (lf 11745419407) (lf 11745419407))) (node (node (lf 1543577607) (lf 117111747322053) (lf 3506485) (lf 1543577607)) (node (lf 17044108140551) (lf 8855378520966094717072) (lf 10603642910) (lf 17044108140551)) (node (lf 11342749829) (lf 193520556818524) (lf 11342749829) (lf 11342749829)) (node (lf 837768498751226002) (lf 1040439) (lf 837768498751226002) (lf 837768498751226002))) (node (node (lf 40134926082057) (lf 7896134315035445444742) (lf 3539273) (lf 40134926082057)) (node (lf 1253401) (lf 117112082825364) (lf 12885426230) (lf 1253401)) (node (lf 10920940888539839889416) (lf 130857387704518) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 136902151184565) (lf 1711436585126035516) (lf 136902151184565) (lf 136902151184565))) (node (node (lf 10403094675) (lf 1679437) (lf 3473761) (lf 10403094675)) (node (lf 8117288054694580748428) (lf 68725718605909) (lf 131954281152576) (lf 8117288054694580748428)) (node (lf 1053944579064430754) (lf 16980484301) (lf 1053944579064430754) (lf 1053944579064430754)) (node (lf 68723839311925) (lf 3162371) (lf 68723839311925) (lf 68723839311925)))) (node (node (node (lf 1597575) (lf 105565935583406) (lf 3359007) (lf 1597575)) (node (lf 117108525670547) (lf 62127843434569) (lf 3539327) (lf 117108525670547)) (node (lf 123705863954577) (lf 139103053717661) (lf 123705863954577) (lf 123705863954577)) (node (lf 1450033) (lf 141303419363537) (lf 1450033) (lf 1450033))) (node (node (lf 13355786375) (lf 13490495621) (lf 3391803) (lf 13355786375)) (node (lf 47832447000599) (lf 14698602707) (lf 1335350) (lf 47832447000599)) (node (lf 6641602578041397330052) (lf 123709823778976) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 169328347742228) (lf 17181909176) (lf 169328347742228) (lf 169328347742228))) (node (node (lf 95118293082253) (lf 12101532530700077006856) (lf 3342667) (lf 95118293082253)) (node (lf 153933305774088) (lf 14430126278) (lf 14227767350) (lf 153933305774088)) (node (lf 101716705222823) (lf 62129453998121) (lf 101716705222823) (lf 101716705222823)) (node (lf 136902151184537) (lf 141304224653501) (lf 136902151184537) (lf 136902151184537))) (node (node (lf 14161240211) (lf 15906513101) (lf 3244397) (lf 14161240211)) (node (lf 17044242358287) (lf 53332555767837) (lf 117661166649416) (lf 17044242358287)) (node (lf 11879686309) (lf 1957999) (lf 11879686309) (lf 11879686309)) (node (lf 68723570810909) (lf 3252619) (lf 68723570810909) (lf 68723570810909)))) (node (node (node (lf 2483200005) (lf 175926223028272) (lf 3522857) (lf 2483200005)) (node (lf 99516339626117) (lf 62127843385361) (lf 131951059927056) (lf 99516339626117)) (node (lf 1368227) (lf 53332690034719) (lf 1368227) (lf 1368227)) (node (lf 62126769446957) (lf 2056419) (lf 62126769446957) (lf 62126769446957))) (node (node (lf 1122313) (lf 14295801989) (lf 3473729) (lf 1122313)) (node (lf 87421443301523) (lf 186923151433796) (lf 1335422) (lf 87421443301523)) (node (lf 56628540153895) (lf 15839543492) (lf 56628540153895) (lf 56628540153895)) (node (lf 103915996995749) (lf 16980598971) (lf 103915996995749) (lf 103915996995749))) (node (node (lf 96217938927759) (lf 114362699792520) (lf 3490133) (lf 96217938927759)) (node (lf 720660063086346376) (lf 118211594469526) (lf 876598) (lf 720660063086346376)) (node (lf 792726454291169416) (lf 2056427) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 12685107355) (lf 1720444884026638398) (lf 12685107355) (lf 12685107355))) (node (node (lf 29138736029715) (lf 15906611405) (lf 3457393) (lf 29138736029715)) (node (lf 88521357615255) (lf 68725718491165) (lf 131955757547606) (lf 88521357615255)) (node (lf 15906218149) (lf 132507192058031) (lf 15906218149) (lf 15906218149)) (node (lf 103915996946589) (lf 3416479) (lf 103915996946589) (lf 103915996946589)))) (node (node (node (lf 13221601413) (lf 1614019) (lf 3457327) (lf 13221601413)) (node (lf 6641530511650192507012) (lf 123709085556937) (lf 10469425180) (lf 6641530511650192507012)) (node (lf 29139809902597) (lf 53332689936415) (lf 29139809902597) (lf 29139809902597)) (node (lf 62126769446929) (lf 1040505) (lf 62126769446929) (lf 62126769446929))) (node (node (lf 40133852209157) (lf 113812943986823) (lf 3408201) (lf 40133852209157)) (node (lf 118207768879239) (lf 1531274456545656852) (lf 15771959336) (lf 118207768879239)) (node (lf 783718705347707014) (lf 15839297700) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 828761849185206420) (lf 208915598770268) (lf 828761849185206420) (lf 828761849185206420))) (node (node (lf 7674638256168252850316) (lf 1794253) (lf 3318163) (lf 7674638256168252850316)) (node (lf 120407194837147) (lf 16846119067) (lf 16912449590) (lf 120407194837147)) (node (lf 1532077) (lf 13429734148749316948012) (lf 1532077) (lf 1532077)) (node (lf 68723839311931) (lf 141303956250849) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 46731190542357) (lf 100949364644900102929432590) (lf 3219847) (lf 46731190542357)) (node (lf 855771900802154638) (lf 139103053766869) (lf 15436071014) (lf 855771900802154638)) (node (lf 91277957943850287122137102) (lf 62129856946281) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1564735) (lf 3178773) (lf 1564735) (lf 1564735))))) (node (node (node (node (lf 1204357) (lf 69823350956087) (lf 3473689) (lf 1204357)) (node (lf 83418980732527781374738436) (lf 16040714383) (lf 3539325) (lf 83418980732527781374738436)) (node (lf 123705863954589) (lf 123709890863261) (lf 16107159664) (lf 123705863954589)) (node (lf 16040452263) (lf 13577312605488510795824) (lf 16040452263) (lf 16040452263))) (node (node (lf 1543626759) (lf 13758963909) (lf 3522869) (lf 1543626759)) (node (lf 30238650343447) (lf 14430150867) (lf 131951999451166) (lf 30238650343447)) (node (lf 12148121765) (lf 193520556818512) (lf 12148121765) (lf 12148121765)) (node (lf 1482805) (lf 843831) (lf 1482805) (lf 1482805))) (node (node (lf 110511187370119) (lf 12101424440460528091144) (lf 3244363) (lf 110511187370119)) (node (lf 153933305790484) (lf 990909030104334484) (lf 548918) (lf 153933305790484)) (node (lf 10920940892388331929608) (lf 130857387704486) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 136901614280873) (lf 141304224768237) (lf 136901614280873) (lf 136901614280873))) (node (node (lf 12013707411) (lf 7315628109) (lf 3490145) (lf 12013707411)) (node (lf 8117414157133615939732) (lf 68725718605853) (lf 12885934144) (lf 8117414157133615939732)) (node (lf 4094042157) (lf 16980484269) (lf 4094042157) (lf 4094042157)) (node (lf 68723839311917) (lf 3187075) (lf 68723839311917) (lf 68723839311917)))) (node (node (node (lf 1335443) (lf 1581121) (lf 3424553) (lf 1335443)) (node (lf 117110136283283) (lf 53331750395977) (lf 9664118800) (lf 117110136283283)) (node (lf 123705863938201) (lf 139103053652125) (lf 123705863938201) (lf 123705863938201)) (node (lf 35737416622121) (lf 141303419347153) (lf 35737416622121) (lf 35737416622121))) (node (node (lf 11208417415) (lf 14295867589) (lf 3375425) (lf 11208417415)) (node (lf 30238650327059) (lf 14430134419) (lf 1597603) (lf 30238650327059)) (node (lf 1368103) (lf 1892579) (lf 1368103) (lf 1368103)) (node (lf 1387141674136010772) (lf 17181909176) (lf 1387141674136010772) (lf 1387141674136010772))) (node (node (lf 918828891648401540) (lf 110514274869385) (lf 3359055) (lf 918828891648401540)) (node (lf 101715094462613) (lf 14430126230) (lf 14362001462) (lf 101715094462613)) (node (lf 101716168335497) (lf 893035) (lf 101716168335497) (lf 101716168335497)) (node (lf 136901614182553) (lf 1153060609606910172) (lf 136901614182553) (lf 136901614182553))) (node (node (lf 7748434236364146507923) (lf 14832738501) (lf 3211631) (lf 7748434236364146507923)) (node (lf 52228882915351) (lf 68725987057693) (lf 131954818023496) (lf 52228882915351)) (node (lf 15906250925) (lf 69826572574823) (lf 15906250925) (lf 15906250925)) (node (lf 103916399665309) (lf 3293443) (lf 103916399665309) (lf 103916399665309)))) (node (node (node (lf 11074084997) (lf 175926223011888) (lf 3195179) (lf 11074084997)) (node (lf 117108525670533) (lf 62128917192721) (lf 9664708624) (lf 117108525670533)) (node (lf 1466531) (lf 69825498701911) (lf 1466531) (lf 1466531)) (node (lf 35737416572945) (lf 1859795) (lf 35737416572945) (lf 35737416572945))) (node (node (lf 22541666164743) (lf 7822338331541218279556) (lf 3506497) (lf 22541666164743)) (node (lf 118207768879251) (lf 1531274456545656852) (lf 11274731560) (lf 118207768879251)) (node (lf 127005338443943) (lf 15839543460) (lf 127005338443943) (lf 127005338443943)) (node (lf 103916265447589) (lf 16846119099) (lf 103916265447589) (lf 103916265447589))) (node (node (lf 113810124972175) (lf 114362699776136) (lf 3359063) (lf 113810124972175)) (node (lf 32437673631771) (lf 6376104027) (lf 1925174) (lf 32437673631771)) (node (lf 828759099802157192) (lf 1941613) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 12819325083) (lf 141304224751857) (lf 12819325083) (lf 12819325083))) (node (node (lf 46730922074131) (lf 15906480269) (lf 3482023) (lf 46730922074131)) (node (lf 720663361889681550) (lf 105181121517887267174711324) (lf 138552827412566) (lf 720663361889681550)) (node (lf 15906349229) (lf 131407143362735) (lf 15906349229) (lf 15906349229)) (node (lf 139100905971885) (lf 3449251) (lf 139100905971885) (lf 139100905971885)))) (node (node (node (lf 11074183301) (lf 1630403) (lf 3391797) (lf 11074183301)) (node (lf 1237015) (lf 123709085556881) (lf 126454307012636) (lf 1237015)) (node (lf 11611218085) (lf 69825498701855) (lf 11611218085) (lf 11611218085)) (node (lf 12550840499) (lf 991287) (lf 12550840499) (lf 12550840499))) (node (node (lf 22541666230281) (lf 127008023060679) (lf 3424585) (lf 22541666230281)) (node (lf 118208171532435) (lf 121510330785989) (lf 11275321384) (lf 118208171532435)) (node (lf 8486285992611741450374) (lf 1892455) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 846776247694688404) (lf 208915598770236) (lf 846776247694688404) (lf 846776247694688404))) (node (node (lf 7674638256168252850312) (lf 1925325) (lf 3375457) (lf 7674638256168252850312)) (node (lf 981886983818403986) (lf 1126020867820241050) (lf 1032246) (lf 981886983818403986)) (node (lf 1532079) (lf 16980517101) (lf 1532079) (lf 1532079)) (node (lf 68723570860085) (lf 141303956250817) (lf 68723570860085) (lf 68723570860085))) (node (node (lf 29138736029701) (lf 14027448519) (lf 3375485) (lf 29138736029701)) (node (lf 855771350710796430) (lf 121510733455517) (lf 16912449643) (lf 855771350710796430)) (node (lf 11879702695) (lf 62129722695761) (lf 11879702695) (lf 11879702695)) (node (lf 35738356244535) (lf 3211543) (lf 35738356244535) (lf 35738356244535))))) (node (node (node (node (lf 1597573) (lf 35738356146207) (lf 3490073) (lf 1597573)) (node (lf 117108257235091) (lf 1712209) (lf 3359103) (lf 117108257235091)) (node (lf 88521357598865) (lf 139103053717709) (lf 16644030584) (lf 88521357598865)) (node (lf 16040583343) (lf 13577312605488242360368) (lf 16040583343) (lf 16040583343))) (node (node (lf 4764917767) (lf 14295834821) (lf 3359031) (lf 4764917767)) (node (lf 47830836387863) (lf 14698586323) (lf 10604232734) (lf 47830836387863)) (node (lf 11611185285) (lf 193520556802128) (lf 11611185285) (lf 11611185285)) (node (lf 169328817643556) (lf 712759) (lf 169328817643556) (lf 169328817643556))) (node (node (lf 110511187370117) (lf 12101532526851584983048) (lf 3260747) (lf 110511187370117)) (node (lf 1261021641035644936) (lf 120960574849172) (lf 1597494) (lf 1261021641035644936)) (node (lf 10920940892388331913224) (lf 127008761233574) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 136901614280857) (lf 141304224768221) (lf 136901614280857) (lf 136901614280857))) (node (node (lf 12013723795) (lf 14027432133) (lf 3514795) (lf 12013723795)) (node (lf 8117414155484147122316) (lf 53332555767885) (lf 1032259) (lf 8117414155484147122316)) (node (lf 7315267629) (lf 15906480301) (lf 7315267629) (lf 7315267629)) (node (lf 68723839311901) (lf 3195139) (lf 68723839311901) (lf 68723839311901)))) (node (node (node (lf 1597587) (lf 1441187619047702576) (lf 3457321) (lf 1597587)) (node (lf 117108525703317) (lf 62128917192777) (lf 105562780467216) (lf 117108525703317)) (node (lf 123705863938193) (lf 9298167940976811278492) (lf 123705863938193) (lf 123705863938193)) (node (lf 62126769446959) (lf 141303419347121) (lf 62126769446959) (lf 62126769446959))) (node (node (lf 13355901063) (lf 117111747289221) (lf 3408193) (lf 13355901063)) (node (lf 30238650327047) (lf 8043744303020015894674) (lf 1925283) (lf 30238650327047)) (node (lf 30239724216359) (lf 15235326117) (lf 30239724216359) (lf 30239724216359)) (node (lf 103916265447603) (lf 2039992) (lf 103916265447603) (lf 103916265447603))) (node (node (lf 43433863667727) (lf 114362699792580) (lf 3391829) (lf 43433863667727)) (node (lf 101715631349911) (lf 118211594469526) (lf 15033172022) (lf 101715631349911)) (node (lf 101716705222821) (lf 1941739) (lf 101716705222821) (lf 101716705222821)) (node (lf 864792845361676440) (lf 1153060609606910140) (lf 864792845361676440) (lf 864792845361676440))) (node (node (lf 1220629) (lf 15906480325) (lf 3285391) (lf 1220629)) (node (lf 52228882882575) (lf 68725718556749) (lf 13422805064) (lf 52228882882575)) (node (lf 12684992677) (lf 110621361574202983892762670) (lf 12684992677) (lf 12684992677)) (node (lf 139100906021045) (lf 3326211) (lf 139100906021045) (lf 139100906021045)))) (node (node (node (lf 13221568645) (lf 7121298999747529801888) (lf 3244331) (lf 13221568645)) (node (lf 117110136348821) (lf 123709085573321) (lf 10200989720) (lf 117110136348821)) (node (lf 1351717) (lf 53332690001951) (lf 1351717) (lf 1351717)) (node (lf 62126769446953) (lf 1728691) (lf 62126769446953) (lf 62126769446953))) (node (node (lf 40133852209159) (lf 1630279) (lf 3522881) (lf 40133852209159)) (node (lf 87421443301511) (lf 186923151433748) (lf 105564391079976) (lf 87421443301511)) (node (lf 127004935774343) (lf 15168209060) (lf 127004935774343) (lf 127004935774343)) (node (lf 101716973625493) (lf 1135045110511911098) (lf 101716973625493) (lf 101716973625493))) (node (node (lf 6493974569610265067656) (lf 12175328519692063703106) (lf 3277149) (lf 6493974569610265067656)) (node (lf 87421711769747) (lf 16846135515) (lf 16107044918) (lf 87421711769747)) (node (lf 10994736881380318609442) (lf 68727060930637) (lf 10994736881380318609442) (lf 10994736881380318609442)) (node (lf 12550824091) (lf 141304224751841) (lf 12550824091) (lf 12550824091))) (node (node (lf 29139004465171) (lf 1695823) (lf 3539313) (lf 29139004465171)) (node (lf 855771900802187414) (lf 123709890978005) (lf 14362329174) (lf 855771900802187414)) (node (lf 15906218125) (lf 1080995317913600174) (lf 15906218125) (lf 15906218125)) (node (lf 9298023808194401697964) (lf 3514795) (lf 9298023808194401697964) (lf 9298023808194401697964)))) (node (node (node (lf 13221666949) (lf 1728707) (lf 3424565) (lf 13221666949)) (node (lf 17044108140563) (lf 123709085524113) (lf 138548935098396) (lf 17044108140563)) (node (lf 99517145063557) (lf 105785658228184424664186910) (lf 99517145063557) (lf 99517145063557)) (node (lf 12148170899) (lf 1040487) (lf 12148170899) (lf 12148170899))) (node (node (lf 40133852274697) (lf 127008023109831) (lf 3457353) (lf 40133852274697)) (node (lf 118208171532423) (lf 120960574963908) (lf 12080037940) (lf 118208171532423)) (node (lf 1384489) (lf 127008828350631) (lf 1384489) (lf 1384489)) (node (lf 846777897163456660) (lf 208915598639164) (lf 846777897163456660) (lf 846777897163456660))) (node (node (lf 7674638256168252833928) (lf 1794255) (lf 3408225) (lf 7674638256168252833928)) (node (lf 51129237069845) (lf 1810525) (lf 109964048269376) (lf 51129237069845)) (node (lf 1925295) (lf 16175177933) (lf 1925295) (lf 1925295)) (node (lf 35738221977645) (lf 141303956119745) (lf 35738221977645) (lf 35738221977645))) (node (node (lf 46730922074117) (lf 16040730831) (lf 3391869) (lf 46730922074117)) (node (lf 88521357631641) (lf 123709890928845) (lf 16913358972) (lf 88521357631641)) (node (lf 16040468655) (lf 13577312605488510992464) (lf 16040468655) (lf 16040468655)) (node (lf 35738356244511) (lf 3375385) (lf 35738356244511) (lf 35738356244511))))))
set_option maxRecDepth 65536 in
private def p2355500 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1182285c2030421 0x143e201850d88f2 0x11602280470021 0xb22023c2710099) (w 0x2040d4404d862e 0x109e24484268a23 0x120423f43ff87fe 0x9c413680e68a27)) (q (w 0x145e1ae83cc8a2b 0xb0400f808b0021 0x2e41664519857e 0x2cc05b80108a37) (w 0x136053804c8a3b 0x1392053c481085d 0x117228fc50907b2 0x11e420f445d8912))) (q (q (w 0x148e15282cc8a43 0x117c292c481089d 0x117622e84548a4f 0x1192294c23d068d) (w 0x29c20e452b88ce 0xfcc20e81aa8a5b 0x14c623c84508a5f 0x2c2299c4890859)) (q (w 0x88c16340b187fa 0x14d61ae83d087fb 0x95c20c845b0891 0x234008453782ae) (w 0x14ee15282c08a73 0x98229ec30b0581 0x107229fc2fd0612 0x119c21145418902)))) (q (q (q (w 0xae40d584530a87 0x149e29383268573 0x852243c533090d 0x149c15d45338a5a) (w 0x114e23384528577 0x55a293c3b105b9 0x2d400844198832 0x5740d140bb8176)) (q (w 0x44c0e481c30276 0x148629084828a8b 0x7ac2a3c3bf0352 0x14622a4c07905da) (w 0x14841df45198a7e 0x14e22a5c1ad0a7f 0x540de45398132 0xc1c13481f904aa))) (q (q (w 0x9840088223058e 0x15361cb82a70552 0x9840cf82d70731 0xb0411482230022) (w 0x8a629c854d0586 0xc241118095058d 0xa9c15482610022 0xc241fe40958a32)) (q (w 0xb1a1fec2a704c2 0x114111825504d2 0x11615382a904c2 0x114111c2270585) (w 0x21c0084045843a 0x11610e80450122 0xcd2134c52d0351 0x153e08b854d86aa))))) (q (q (q (q (w 0xc3a2a8c2330585 0xb0428c822f05ae 0x2ec0d183990586 0x154205dc0cd016a) (w 0x87405e80110132 0x9ac1994099854a 0x12fa117c2a104ce 0x2ea150c497038e)) (q (w 0x135409d852302ba 0xe622a8c2a50226 0x2d416081a3078e 0x2d61528523019a) (w 0x154e24b83a30931 0x844053c0a708fd 0x103423c84308aab 0x156613783688aaf))) (q (q (w 0x156e1cc83c70581 0xc408982390089 0x9a61348214808b 0xe622aec227066d) (w 0x25c1fe455f876a 0x5640ae82290a32 0x14fc0d340978276 0x25a114c1eb05da)) (q (w 0xebc08981c3038a 0x7c0308010812f 0xb5c15f82c1059a 0x19c16643fd854a) (w 0x151615281cf0a8a 0x158609d815d076d 0xa9428c45638226 0xc4089821d0486)))) (q (q (q (w 0x159e0f382148acb 0x10f22b4c2090425 0x15b6230856b88f2 0xccc19b817306d1) (w 0x7d60fa81628adf 0x11c42b8c4790819 0x7be0f781f48ae7 0x7d61f9847f077d)) (q (w 0x113e22784810875 0xcd22bac3630665 0xecc1cc457786c6 0x440b185798342) (w 0xccc19a8231023a 0x754105423186c6 0xfba07ac0fb01ea 0xe3c2ac41d587e2))) (q (q (w 0xcd40aa833702da 0xf820aac1c50242 0x5241d7438f8392 0x44c09d43ef866a) (w 0xe622acc03107e3 0xe8c15042d985b2 0x15f61d883988af7 0x107419b81170355)) (q (w 0x15541df457f87e6 0x14b629682108aab 0xc9a15bc081056d 0x11741914581851e) (w 0x52c09d404d809a 0x29c1de414b82fa 0x160e0f1821508bb 0x13dc2c2c3a30999)))))) (q (q (q (q (q (w 0xfd423083248b0f 0x10c1a58249087a 0x13722c4c237051e 0x16361d0858b874e) (w 0x135a2c4c3150b11 0x5f409d458f8746 0x104423384408b23 0xa3c0a282490b27)) (q (w 0x132a2cac1970696 0xfe420445978746 0x165e2cb84f08813 0x13022ccc09d0191) (w 0x167625f859b8746 0xeec15a85310905 0xcd419b83550442 0x78c29f85108a63))) (q (q (w 0xfac1f480008a7f 0xba40f1854687d3 0xad4227824487d7 0x6040be8218889f) (w 0x167e1d184b48433 0x441db82db00d9 0x6c40db81290732 0x12fa2d0c15f02ba)) (q (w 0xe9c27b45a38746 0x13222d3c4dd0b4b 0x99c11a45a98746 0xd5419a83910252) (w 0x10042cc45ab8776 0x11fc15583f30b42 0xd541af83bb04c2 0x57c1dc8333066e)))) (q (q (q (w 0xfd422882b28b33 0x166411085ab0906 0xe8c25a84c90086 0xac4089813b039e) (w 0x157a2ccc20d05d2 0x84095455f8556 0x44c2c885988b43 0xc841dc820d07c2)) (q (w 0xa1c1aa83908b23 0x16422ccc3270776 0xcfc1a08031043a 0xea42a9823f047a) (w 0x16440e285a28b23 0x16462a982e90a7e 0xfdc23f84650b31 0xba4217843507e6))) (q (q (w 0xc9c286840c87ef 0x104e1fc84128a1b 0x15b6193856d0489 0x58a2ccc19f0021) (w 0x16441d745a3826a 0xa3c1a582488b23 0xade15b84be8b57 0xada2d6c0810355)) (q (w 0x120c1fa84510746 0xba419983550776 0xfe61fc8424856f 0x20426b828f0575) (w 0x130c25f84c907ba 0xba415b82210746 0x1096147844e856f 0x154c11e833f056d))))) (q (q (q (q (w 0x124a15bc5910752 0xa3c148827100b2 0xc9c11a8049050e 0xd5419983350042) (w 0x60c23084830776 0x4a42cc444f82fa 0x135a228c1bf0372 0x8dc02183a30b56)) (q (w 0xfd421e859f07ba 0xba4158821d089e 0xc4089813b07ba 0x5c137823487eb) (w 0x4840aa8335066e 0x96c2b0839882ab 0x4411a82ad033e 0x87419983350042))) (q (q (w 0x16221ec0310226 0x4ec247818302fa 0xa4400b801b07ea 0x9bc1228235050e) (w 0x44c11b821d0442 0x10c09f82b10062 0xeec23f83f30876 0x130a122c2e906aa)) (q (w 0x96c2b783dd0746 0x44c09d815d076e 0xab40cf83990772 0x44c19b81290022) (w 0x137c12284b684b7 0x4ec0ac836907ba 0xd3c0aa825b04de 0xcfc0188113043a)))) (q (q (q (w 0xee411e82b10aa6 0x91615b85910752 0x48411a825d0879 0x96e19983350042) (w 0xcfc10e82b7048a 0x9161dc823d0562 0xa440a0c50d0281 0x10c2ca8493032a)) (q (w 0xf414a814084bb 0x9742768491032e 0x50610e825a807b 0x324037809d00d9) (w 0xd7c13082db0196 0x12f402185ab0a0a 0xfcc200843b09de 0x67c1cc83bb08fe))) (q (q (w 0x8740948011055a 0xd3c0188113046e 0xa442b6425b86aa 0x12f402c8043092a) (w 0x5f41b4838d09de 0x6c09d81590306 0x8841378235002e 0xd3c0aa825b066e)) (q (w 0x44c11b821d0282 0x15fa0a0c3b90062 0x16ac212843b0442 0xfac27283dd0a0a) (w 0x12f426080430102 0x13920aac2e909de 0x96e26082e90a7e 0x96c12ec1c9075d))))))) (q (q (q (q (q (q (w 0x8dc122814102aa 0x8f41588553067e 0x5061d482e9047e 0x95a0aac41702ad) (w 0x7b40b14245888a 0x47c2cc41ed83e6 0x11ca08fc1bf0372 0x96e23181f388ea)) (q (w 0xa5628483d50a09 0x47a15bc0430b29 0x1bc04084c1038a 0x58c1568578871b) (w 0xfae091811d0022 0x39c25082eb0575 0x7c00d839903ae 0x58c13082350556))) (q (q (w 0xd941b18221071a 0xcdc1e583c9078a 0x12f409a83eb066a 0x140c277828f056e) (w 0x8dc10e851f052a 0xcfc018812d0226 0xac4284823f047a 0x10742408400871b)) (q (w 0xe361c683a887d7 0x16ac22184130285 0x12dc27180430696 0x14bc20043f589be) (w 0x16a415b858e8827 0x167c11b811707ea 0xf540a48141071a 0x4b411e83a907b2)))) (q (q (q (w 0x5402444178aa6 0x105e20b83ae8093 0xf64212c1c90755 0x11161ea858e887b) (w 0x101421fc475087d 0x1a603481a2889f 0xb741cc81d702c5 0x9841e483c506ca)) (q (w 0x1352118c231066a 0x113c06542dd8746 0xcd41a78230889f 0x15dc1304231843a) (w 0x8c415583a309aa 0xcfc0188113043a 0xe3420b8135047e 0x8c61d485530282))) (q (q (w 0xe8c26182b70969 0x5041c6812d046e 0xea2118c2310aa6 0xc9a118c23107b2) (w 0xcd220bc0cb0a1e 0x16a41c6446186ca 0x8c411e85530282 0xe3422283a88463)) (q (w 0x8c62a982310282 0x2222c5250801 0x136a1f1c3e507c6 0x8c41c683e58746) (w 0x103a0a0c5530282 0xc5c026423188ea 0x8540fa842e809b 0xe360e283ae862f))))) (q (q (q (q (w 0x5060a0858d0b0d 0x100a207c3a10b09 0x52a201c43108f2 0xe84266414b8226) (w 0x11ce0a0859688c7 0x5860d1816104c1 0xb04136806705f6 0xe62247c2c30ab6)) (q (w 0xf1c18382fb02c2 0x184008801f057e 0x8fc15282cd091e 0xcfc0188113043a) (w 0x12e415b84ea82c3 0xc1e1d084e109e6 0xe841d181610999 0x16921e3c3a908e6))) (q (q (w 0xf1c23984dd02c2 0x7bc08f41618752 0x47e0898135038a 0x13bc04bc239012d) (w 0x140c08f84bd056e 0x4b411b851f052a 0xc429c83b9067e 0x25a0f7c21d0226)) (q (w 0x25e19f8031043a 0xb0413682fb04c1 0x87412182a50586 0x8dc09f8306856f) (w 0x25c15b823f025a 0xc429c83d507b2 0x5840f7821d0226 0xf1e2a983a908e6)))) (q (q (q (w 0x4fc1e3815f0275 0xc1a1e3c0310226 0x12ec04b82b7047e 0xc429c812d046e) (w 0x47a15bc21d0226 0x7bc1e382b705ba 0xf5423981610a72 0x44c10e83a907b2)) (q (w 0x4208fc5530062 0x8741cc82a90252 0x7be1d184bc82c3 0xeda15bc38d096a) (w 0x874121825f023e 0x8cc19b43078062 0xaa4247c011078f 0x6bc0da83070732))) (q (q (w 0x8740ae8113067e 0x6be018815f012e 0x123a183c5a909dd 0x14e40dd848f833e) (w 0x6cc0b041bb843a 0xc419f81af0376 0x57408f83b70226 0x25c10e824304be)) (q (w 0x7e20b0c03102be 0xa9428c83af0386 0x44c10e8161047e 0x5740ac811f0062) (w 0x264060416182be 0x98416b8399033e 0xb0416182cd04da 0x14e419f823f054a)))))) (q (q (q (q (q (w 0x57c10e81130062 0x6f401080108133 0xb0416383970552 0x87408980310a72) (w 0x6c424741af82c2 0x17407080588367 0xcc41c883f5007a 0x4a400882a90586)) (q (w 0x6cc0de81170092 0x6bc16f830f08a2 0xcfc1a0812d046e 0xe3408985390aa6) (w 0x60c15b8321023e 0x97c12c816102fa 0x87404c824304fa 0xf6018815f012e))) (q (q (w 0x13425385890949 0x40c1838587046e 0x8416282df061e 0xf741cb819f0022) (w 0x85c10c81b9037e 0x96412f803d0386 0x25c0b080990486 0x154c0af818102fa)) (q (w 0x87408980310a72 0x4ec15b8321023e 0x165c0188113071a 0xff42b1403d8282) (w 0x130c0e485450732 0x44c10e83a309aa 0xb32024c2a50062 0xfcc20080c5013a)))) (q (q (q (w 0x1e417683bf08fe 0x13540f185190936 0x1241d182a509b6 0xebc0188113043a) (w 0x47c2a9833f047e 0xef2024c473007a 0x90a026c1a70a9e 0xc4089821d012a)) (q (w 0x126024840e80bb 0x1592025c04b00b5 0x137202ec05d047a 0xfbc09d40958092) (w 0x44c02e815f069e 0x13204bc33f0062 0x10bc1f9841d08fe 0x8fc2d2404d8422))) (q (q (w 0x12423980970133 0x1242504097812a 0x25e2a98549012e 0x31420385430351) (w 0x78403c82cd013a 0x8fc152805d093e 0x47c27f855308e6 0x3841d384f481c3)) (q (w 0x139404a811f012e 0x26402e40978092 0x154c2a4805d8942 0x83428f850308e6) (w 0x1260248095012e 0x167204ac227057d 0xf61d4803d0092 0xebc15081c70b35))))) (q (q (q (q (w 0x25e01e80498186 0xcca04cc2af0731 0x3861b185770b42 0x140958235066d) (w 0x9841d883990346 0xaac130410381c2 0x57c05a80e10206 0x73409d815902ba)) (q (w 0x44c11f83af0752 0xf419f8031043a 0x103c05ac097034a 0x161a05ac0b50b4e) (w 0x8f42d383a1047a 0xf9428440b5816a 0xe6205ac0b501c3 0x151a035c0dd00d6))) (q (q (w 0x69a06ec1eb0106 0x128a081c1e30a5a 0xedc035411f8746 0x1ac16d82d880d7) (w 0x3ec03480ff00d7 0x57c0c1818101fa 0x73409d811f02ba 0x6940188113075e)) (q (w 0x5060e683ae81fb 0x3f20afc15f0276 0x2d41dc803d067e 0xb1c16f83ba81fb) (w 0x1474244823308fa 0xc54164811f08aa 0x27410e82370226 0x9f41c883550b0a)))) (q (q (q (w 0xc40a5821d0486 0xa9405d4161819a 0x5740228161047e 0x7340e5813b07c2) (w 0xc410e8113075e 0xf41908341067e 0x3f40d280b50772 0x36c1db80988177)) (q (w 0x2cc07c81a300d6 0x60c0c0811f0172 0x734067813b02ba 0xebc0d283b90226) (w 0xcfc018821d0176 0x57c07e80b5007a 0x1ae01e80310226 0x82426583f70421))) (q (q (w 0xf84261855103c6 0x7340e5814b0746 0x1ac207823f075e 0xd0419f8031043a) (w 0x2d41dc803d0642 0x80c026406b834a 0x1194193404d83c6 0x10d427784670522)) (q (w 0x6542788215008a 0x128424a82ed01ba 0x78c28180ff020e 0x2e407d404589ca) (w 0x6040c184dd0b4a 0x139402684a7008a 0x72c26e813b097a 0xcfc0188113039a)))))))) (q (q (q (q (q (q (q (w 0xebc03580b5007a 0x1160e981f6807b 0xc5a026c1950429 0x71c1d7406b85be) (w 0x1304061857a8133 0xea401e8096816b 0x25e11e85a4807b 0x69405dc1cf075d)) (q (w 0xf427c83df0186 0x17427840cf8752 0x140c0d4851100f2 0x14241ef84e503c6) (w 0xea401e84f907ae 0x120c1de405d89ba 0x153402e841f08f2 0x78c19f83af0292))) (q (q (w 0xf5c28483df09ca 0x33c1d4803d09f2 0xcdc137833480bb 0x120420e81a7022e) (w 0x14240f18215085e 0x73425e819707ae 0x13941ed8505075e 0x168419a40cf87be)) (q (w 0x56406783690ade 0x44c1d781cd0276 0xf6c1eb85030062 0xcfc02e8499034a) (w 0x1761d4803d09f2 0x852067c3030941 0x51420684790862 0xd2c28281970086)))) (q (q (q (w 0x3e6282809709de 0xccc1b783550701 0x91c12482210516 0x11e423384710882) (w 0xd2c0a2840d0822 0x25c27740fd8086 0x105423d846d01fa 0x3e40ed81e502ae)) (q (w 0x4ec25e8179032e 0x4b41d781c509ba 0xc411b833d0226 0x13942588501067e) (w 0x14141eb850907be 0x26424c83a907b6 0xf427c805d0982 0x25e17880dc80bb))) (q (q (w 0xd1a06ec1cb075d 0xa0c1bb40f9865a 0x47e1aa833881fb 0xd1a09dc35d079d) (w 0x754000414b8056 0x14140cc849482bf 0x14e02980fa82c3 0xeb20bec439086d)) (q (w 0xcb41a1418187be 0x11e00d80468307 0xeda0cac1150345 0x87412141a386a6) (w 0x6ce10d8234835f 0xdda09ec1130279 0xd3c1b441bb86a2 0x446088812a837b))))) (q (q (q (q (w 0x3f2034c1d700d1 0xd341ad40fd86a2 0x74e0e181808257 0x20eac3ed0001) (w 0x10540ab400187ce 0x5ee20d817a82af 0x7420ebc42903a1 0x111c12b41d18856)) (q (w 0x7e6224825683ef 0x9ea10bc44b04ad 0x12242054219889a 0x75e24481d6846b) (w 0x74210cc4890431 0x11d40bd41d18902 0x90e233840682f7 0x55a000c47b0001))) (q (q (w 0x11bc0fb415788f6 0x75622d81d483ef 0x420fcc45b03f1 0x86c008421f843e) (w 0x87610e80108437 0x42124c4e90021 0x3c1304011898e 0x95e2568260801f)) (q (w 0x982003c00704c1 0x12bc12b400b8016 0x1a608a806884af 0x4208ac4b30491) (w 0x47c1e140118956 0xb1c16182df072a 0x7840f1849e823f 0x20c0f082688493)))) (q (q (q (w 0x82410184dc84bf 0x9a6147824a84c3 0x9ee175807b0575 0x9f606584450569) (w 0xfa2145c2eb00f6 0xc4c19142918142 0xad60cb8214855f 0x67c15680bd00d9)) (q (w 0xaba036c08901ae 0x27c06240d785c2 0xcc0a3409f80ea 0x14410d42af822e) (w 0x1c0058114856f 0x28c06442c98a06 0x2a41484035806a 0xb6602180c88523))) (q (q (w 0xb6e1a683bd09f9 0xefa0b2c1650785 0x1fc06541db83b6 0x1c417a40398072) (w 0x7dc1f4845700ea 0x59c0b24071848a 0x59e103821282cb 0x7de161826d061d)) (q (w 0x6360c681910831 0x512029c10100a5 0xb2a080c2130aae 0x5f41084191854a) (w 0xbd620180ca85db 0xc1e109848707a5 0x92e202843f0495 0xd404f803907d1)))))) (q (q (q (q (q (w 0xc3e1108246806b 0x7e2189c45d0421 0x702188c3190622 0xb2218bc0c907fe) (w 0xc92164c503001e 0xfc218cc0cb0a1e 0xc8e1a38343030a 0x68a046c08d0585)) (q (w 0xab410f41a385ae 0xc7410483068663 0x9fe13f81ba860f 0xc9219cc2370595) (w 0x1741a2431b8636 0x78c1de433d8686 0xa6014814a867f 0xc40c283410279))) (q (q (w 0xd8409283348063 0xd0c01e8344824b 0x52e1968334827b 0xd541a0c32d0665) (w 0x89c163434f8442 0xd4e1ea83aa86a3 0x8521adc32d0279 0xe620b2c1e502ca)) (q (w 0x7c1604369865a 0x3cc060436f857e 0x3ce1d184c48183 0x3ea1bbc2a50a35) (w 0x20c0d442818502 0xe460b981108107 0xb2a0fbc1f70581 0xbfc1634397847e)))) (q (q (q (w 0xec61fc81aa875b 0xa94165802f0599 0xede01682d0805f 0xd1a1e7c3db0751) (w 0x4421f2c241076e 0x6d419a436786ce 0xfb60bb81bc87cf 0x93a1f7c32d066d)) (q (w 0xa4c1c343f1844e 0x65c1c343f38336 0x3e41db832287eb 0xeaa1dbc32d047a) (w 0x3cc27343f78386 0xff615582cc81e7 0xe4619b83910665 0x90419843ff872a))) (q (q (w 0x6ea198c2d1059a 0xb5410b440382fe 0x84088426584ca 0xcd4199816f05ab) (w 0x14d41e6839302df 0x9921e6c3d506ba 0x6a41de801302be 0xf0a009c1a7077e)) (q (w 0x15040f481a702d2 0xe8c25441698a26 0xd740a541e98962 0xef6152822284cb) (w 0x6ca0a5c3550295 0x8841a0440784de 0x10361ee84248817 0x69a207c3dd0751))))) (q (q (q (q (w 0x50a208c2310842 0x840d944158066 0xfb613a83ec8837 0xf4220ec3d70751) (w 0x9b420d43d184de 0x31e05580c6883f 0xefa212c39d09b9 0x2f419841e583ca)) (q (w 0xf8a006c00d000a 0x7a400043e383d2 0x57e0f4815e8003 0x7521f4c1e907d1) (w 0x7a420c41d583d2 0x5560f481548833 0x14da0abc1e902ad 0x7a40c6442983d2))) (q (q (w 0xd60f48034831b 0xa42038c1e900e1 0x7a4009429183d2 0x7a610482108027) (w 0xdac215c35b09a1 0xc741d1839f07a6 0xe8c1cd84d90412 0xc74176848a863b)) (q (w 0xa3c1c342ed8412 0xf4613683d0863b 0x5d60bb817501d1 0xd1a089c1130b45) (w 0xcaa0bbc1370482 0x20a1e9c27304d6 0x15cc0a3408383c2 0xae01581ae886f)))) (q (q (q (w 0x51a1acc3590851 0xb5419944118822 0xba429f42d5866a 0x40602181008873) (w 0x51a000c0010161 0xb7428140b18086 0xbd617a821485bb 0x4c60aa813107d1)) (q (w 0x20a220c2e7064d 0xb8c122444587f2 0x81c0aa42e385de 0xd9408841ff83fe) (w 0x58e16e8162840f 0x15ba0f6c2dd03d9 0xb7400342ef85ba 0x2e16e800a800f))) (q (q (w 0x44a007c2dd001d 0x80420c411385ba 0x1c007801085bb 0xa6c14b82c886cb) (w 0x4741b08334852f 0x12fc04084968537 0x7640ef841886c3 0xd960058364888f)) (q (w 0x1d603a807f02bd 0x126203fc25b070d 0x118203dc4a100f6 0xdcc1a2425b823a) (w 0x112e05980108893 0x101a226c17d08ed 0x101e19b8335003e 0x3a1acc35706b1))))))) (q (q (q (q (q (q (w 0x84a17cc2f9060a 0x92c0644305889a 0x11460d982ee8497 0x44e0b181130891) (w 0x112a1d9c3930766 0x2cc08a4449816e 0x45c2d640b3816e 0xd3e1a7837e816f)) (q (w 0xbd601f819b05e9 0xb721bfc3a309b1 0xa1407a42dd83fa 0x102c15940f586ea) (w 0xccc10383368567 0xb60168346840f 0x8ae115812307dd 0x15d21f5c3eb0359))) (q (q (w 0xdc41644225844a 0xcd41e8841a8897 0xf5409d83930666 0x56c105413b86ba) (w 0xdac1b6842a8417 0xf460d9820686db 0x164c134441b8006 0xd361a683588857)) (q (w 0x125a063c043018d 0xfc0654359839a 0xdfe1bf850688ab 0x81c1e4801d06a1) (w 0x89c2ae83a90666 0xc3e11b830e840f 0x14f203fc07f0649 0x1572192c08b0552)))) (q (q (q (w 0x48c1e34457865a 0x3c10d445b865a 0x8cc11682570016 0xf8c1fd80848437) (w 0x72c272408581e6 0xa9c15f43e38932 0x26c16242fb85f6 0x3c003800b043e)) (q (w 0x1e1b1821b04ae 0x78403c83eb0195 0x3e20980c68017 0x14d41e6839307cd) (w 0x26e1ae851706a6 0x31e1468289042d 0xb7212bc3a509f5 0x111c10a82110326))) (q (q (w 0x14408a419383f2 0x84604883fe80a3 0x12d20b7c3cb02dd 0xc4a162c4bd040a) (w 0xdc40c142dd83c6 0x82610482dc8307 0x2d216ec3a309f1 0x4bc09840b5838e)) (q (w 0xdec1be8218825f 0x94013831f028a 0xd341f484590046 0x5ea013c15502ae) (w 0x8c012814506f6 0x7041d380270002 0x37c0eb812f0746 0x3cc19f83bf05ca))))) (q (q (q (q (w 0x144c21684270866 0x46c08c84310ae2 0x15040d48077034e 0x60cb820f085e) (w 0xcb419a8355067d 0xb6c08b8001093a 0x10bc2898541034e 0x9240cb820f074a)) (q (w 0x8e1d185088003 0x605a80c30002 0x9e4097817b02a9 0xfa408c801303ae) (w 0x3bc07681a70236 0x212009c0ad015e 0xfa412282e305ca 0x75c20c402581e6))) (q (q (w 0x3c2013c04f01d6 0x4c012802701be 0x75419f83bf06ae 0x10cc07980af015a) (w 0x6a4289842d046a 0x15040d3811b0232 0x4e0cb820f085e 0x70409780d503a1)) (q (w 0xe8c250801300ee 0x6a416d81190236 0x144c0008023034e 0x10b421784270a82) (w 0x30c0798197041e 0x1412000c0b50492 0x416e83db0746 0x3ea000c1cd03de)))) (q (q (q (w 0xa8c066808700a2 0x86c153832b0582 0x424113822d0466 0xccc1ca82be8027) (w 0xd3427882770026 0x3cc16f82e505e2 0x146a011c3550a0a 0xe9c19a84f7072a)) (q (w 0x12141fc81a7022e 0x7ec1aa8023077e 0x80c25381fd0402 0xddc27b4023840a) (w 0xfe404184f1074e 0x961018205094e 0x10a408f82770025 0x6a408b811900de))) (q (q (w 0x4e28080f3034e 0x9e1638211057d 0xbc427885330025 0xf0c16f82f305ca) (w 0x65c0118025090a 0x142425383db0a0a 0x7f425082c509f2 0x7ec10282030402)) (q (w 0x2d412481cd0002 0x4e140832a8003 0xb041518063056d 0xa9c19580f701f6) (w 0x8b411380130436 0x56410540138466 0xcb419f835505aa 0xe7c21784d10a26)))))) (q (q (q (q (q (w 0x65c26e81fb041e 0x4c0134023896a 0x111424240138212 0x9624d82f1077e) (w 0x9c00982330891 0x92401284cb00d6 0x136c26b81970956 0xf940084013896a)) (q (w 0x14ec1968091010e 0x133426584d105be 0xe8412f839f0aaa 0x8c00984a304c2) (w 0xf6c26e84d7032e 0x12d424d84db099e 0x71c0e681cb0002 0xd0a000c0b50492))) (q (q (w 0xe12009c3450ab2 0x142c26e4023889a 0xb2a012c4e5094e 0x452013c21d043e) (w 0x54a027c0110746 0x5e0918337002e 0xbb2031c58d0999 0x78c107406b83c6)) (q (w 0x216182831c80ef 0x2b607c80fd0689 0x6ea057c19b0429 0x2d61a38343030a) (w 0x89c12a82af0675 0x144c2b883c106aa 0xd2415a842f0862 0x12f41ed8505032e)))) (q (q (q (w 0x79c11c84fb0752 0xbfc25082970592 0x30e16f830305ee 0x3561e080a70569) (w 0x37e14c829d0591 0x1302075c0990981 0xebc28340ed8242 0x8fc0c140ef836a)) (q (w 0xf8410d84fb01e3 0xc5c2ad82d70266 0xcbc02183a90732 0xa941de82c309de) (w 0x9841d384f70a76 0x3ac24c84f1014a 0x6dc0d88321097a 0x130426e81c309ca))) (q (q (w 0x3de0178114814b 0x156c16b81f700da 0xb0c19783a90732 0x13dc29d82a50252) (w 0x6dc26e83a70642 0x130405284a70362 0x141c07683af09e2 0x29606f832a80db)) (q (w 0x93a06fc2a50b49 0xd4411383290186 0x6dc20e83a90a12 0x3ee0e984e5075e) (w 0x36c0b880a5008d 0xc0c07280e9058e 0x79c25384a1020a 0x10cc10982b504c2))))) (q (q (q (q (w 0x65c1a581470462 0xea428483db0a0a 0x10c1d781b7083a 0x74c27280fb09de) (w 0x12f4077806d09f2 0x1304075849901da 0x11e2788507022e 0x65c1a581e30821)) (q (w 0xf5c27285050a12 0x45c1d483df07b6 0x252036c4bd0086 0xd4400e822707fe) (w 0xa5c06183f0812b 0x254180850905ee 0x69424c806d09de 0x13941ef83a880db))) (q (q (w 0x7ac2a5406d80da 0x105412840a580f2 0x454210823b0462 0x22c09983490356) (w 0x88c27d806f003a 0x89c1778395065a 0xee425e811709ba 0xea41ee85050592)) (q (w 0x29425082fd0612 0x22e16f8499022e 0x1394045851f0751 0x22c10680ba8117) (w 0x274291408b834a 0xce42d540a58192 0x14240f181f48177 0xb7c00584a10616)))) (q (q (q (w 0x32405584f68017 0x2e0058401014a 0x4bc110842b0285 0x1bc039807d0586) (w 0x7d40b481ab03ba 0x1ce1a580430a82 0x10c039843b0175 0x1e420b4073854a)) (q (w 0x1cc284830b0942 0x10c16f84e70a02 0x13dc2078505051e 0x137400584e5074e) (w 0x45c04584ef0086 0x1b427c8499097a 0xec4221400b8a0e 0xafc037822104d2))) (q (q (w 0x10c08b82a50a76 0x88412540738696 0x2ac007806f058e 0x2c08b807309ee) (w 0x13e41a5828f0086 0x126425e850700da 0xf740e7400f89ba 0x14141d781a50752)) (q (w 0x2c04a84ef001e 0x69a005c507034a 0x3fc074400f8a82 0x15c043805080db) (w 0xaa028c10701a6 0x3d4191821b07fa 0x89c19680d10052 0x128411482948053))))))))) (q (q (q (q (q (q (q (w 0x34c0dd808f06f2 0x3c217402b81ea 0x3fc25081e1009a 0xa402884950056) (w 0x3e1ad84e5097a 0xa540cb834b0109 0x3a014c2610206 0x13bc01484a70166)) (q (w 0xd6c1a0836b044e 0x5c41d483a509f6 0x4440ac816b02e6 0x139425e81a5022e) (w 0x3e1d784dd01ba 0x24401080df0585 0x13e2007c4dd001e 0x1da014c00f083a))) (q (q (w 0x10bc1e78505032e 0x69c253854104c2 0x13dc0f182a50a36 0x137401483a70a12) (w 0x374272800f09f2 0x141c08b84bd0016 0x3e13081028017 0xa628381410015)) (q (w 0xae05e80bf0229 0xa94010801d0585 0xae01585a48043 0xac1d3852309ed) (w 0x11c005812309ba 0xc9407b402b89e2 0x1362c584f70042 0x142412e800f09c9)))) (q (q (q (w 0x2c2838117009a 0x7240c0400f894e 0x15042178024809b 0x45c10681e1035a) (w 0x974272402580f2 0x3c2508499004a 0x11c00580290056 0x2e21284f10a0e)) (q (w 0xc8a007c28305a1 0x16424a4025805a 0xae154808c8053 0xb6071804501d1) (w 0x59a022c32d0679 0xa240fc8429031a 0x59419380d7051a 0x144c21a846903b6))) (q (q (w 0xba420082430812 0xeec0f2812a808f 0x11ac174828d051e 0x7fc10940518a26) (w 0xc9c234817d02ca 0x144c0ed818d00a2 0x35c063405185d2 0x57c028845f064e)) (q (w 0xe416c80a303aa 0xba40238035013e 0xe611683ac806b 0xcc405f80bd004d) (w 0x11e1aa82d4804f 0xe62028c0610599 0xb0416b833100ce 0x14619682a500a2))))) (q (q (q (q (w 0xfa202bc35f0681 0x9a033c03b006e 0x2e41fe40738246 0x148c030821c80fb) (w 0xdbc29d8191005e 0xa2418d402f854a 0x2160c381ba80c3 0x6ca043c32d04b5)) (q (w 0xfba045c01b04e2 0x5340a88347049a 0xaac2be408d865a 0x224049804e811f) (w 0x15414c80588113 0x24610d833280ab 0x86c048836707dd 0x9c41a04093865a))) (q (q (w 0x107c132409584ea 0x13a052c35d0682 0x6fc09481b9033e 0x2b619680ac8167) (w 0x2ee1f681750059 0x93a05ec3dd07ed 0x4f411c837504fe 0x3240548074817f)) (q (w 0xa3422040a98196 0xa4403880c48187 0x85c054803b006e 0xb9c17082e9048a) (w 0xee1968528806f 0x1142038c06702a9 0x2d419182590006 0x47401640a9865a)))) (q (q (q (w 0x2ec1a083350116 0x45c15c402d865a 0x34601282d2818f 0x45c07c830f07dd) (w 0x15c40a280b1025a 0x11c4058c0430ad6 0xd6c1b583f501a7 0x36e1a58197051e)) (q (w 0x32c06480a300e9 0x27c10b824500ce 0x18606b80c300c2 0xcb41da829b0225) (w 0x1d612080d080cf 0xcc204fc3dd0375 0x96404f81cf019a 0x5cc00983330366))) (q (q (w 0x101c00e811102b2 0xea4255832d076e 0x25c05d849a803b 0x6bc01784cb080e) (w 0x17c05a829f0652 0x2bc246810b00aa 0x4dc0a6848502fa 0x824056833f0946)) (q (w 0xea425584dd07c2 0xa6c1f684d702b2 0x47419a816d06aa 0xcb412d84db03c6) (w 0x72426181c50b3a 0x8b40de4055875e 0x17e19683ef066a 0x12ac17b802f08c5)))))) (q (q (q (q (q (w 0xebc0e483a907c2 0x14840d6409f89ba 0xe41aa806f067e 0x78c04f83650122) (w 0x16741d484db07c2 0x45c0e484c3038a 0x5241a280f90506 0x1a01cc32d075e)) (q (w 0xc941b2809104e6 0x13340bb804f00a2 0xd1414180390b1a 0x12ac196814901f2) (w 0x116c1d781c5039a 0x13c0328398800f 0x13340bb82a50a76 0x17c1e283c90b1a))) (q (q (w 0xcb422d8007066a 0xb2a003c0550752 0x6cc027823d055a 0x3a01cc32d02ee) (w 0x1a404783650182 0x9ec24d80e701d2 0x8ac00d84c9051e 0x4f401c8005003e)) (q (w 0xf2c1e484cf02ee 0x9bc0de83d700c6 0xcb41f783350442 0x1541ac81cd0752) (w 0x71400384cb09ae 0x1a4293401b875e 0xf141e483650732 0xc4418c401f86c6)))) (q (q (q (w 0x123417a803f088e 0x6cc045826300b2 0xab4147801f0666 0x14a402784c9045e) (w 0xf5c03184cf02ee 0xd641d484d301e6 0x137426b81c90986 0x1c26581cd06c2)) (q (w 0x54409181c50b3a 0x6240bc8283029e 0x5241a280f901fa 0x7e19683af0036) (w 0x128c1d080270999 0x6b42a0842f03d2 0x48c00f84db03c6 0x132c1b0801b022e))) (q (q (w 0x73425584dd000e 0x72426181c50b3a 0x9042314007875e 0x3e41cc81a10022) (w 0x116c0a48067054e 0xdc426583350122 0x133c09e84390712 0xf6c08984dd09b6)) (q (w 0x130c02a800707aa 0x7140e483590b3a 0xebc1d484ab065a 0x6ec142804a800f) (w 0x6f200dc15904fe 0xac049401f87a6 0x4402883650436 0xa9403a83970956))))) (q (q (q (q (w 0xf1a015c32d000e 0x86196802b0042 0xf6c1c4813d099d 0x6ec009402b865a) (w 0x9bc01581bd02b2 0x8fc1d483ef066a 0x1c19680030646 0xac056403980c6)) (q (w 0xe4094812705aa 0xc19180310752 0xe02018c007065a 0x12340cc8041086e) (w 0xc40bf818900b2 0x6400a811706d6 0x12d426b834b06aa 0x9ac03183b70992))) (q (q (w 0xb541d4802b037a 0x4a41968007024e 0x65c2c140198072 0x4f426783df0986) (w 0xd5401584d70032 0x4a4093859d05aa 0x12d41d4832d0072 0xcfa00cc4db000e)) (q (w 0x6940238077014e 0x128c13081010542 0x130c006834b032e 0xf6c1ef801109ae) (w 0x133c0ac812d0272 0xcb409e8013068a 0x136c25a83af0752 0x1c03183b70992)))) (q (q (q (w 0xbe405d40138032 0x56400082d5021a 0x90407e83210022 0xcb405483e1047e) (w 0x4c00c83b70752 0x73c0318021003a 0x61d7820d000e 0x2c425184310ad1)) (q (w 0x69402782a1001a 0x137405480010482 0xde400c8021075e 0xedc26484b50696) (w 0xc72000c00700c6 0x72c267849701a6 0xea400084c307be 0xd2c009836b075e))) (q (q (w 0x18c1db84c9096a 0x5640884001800e 0xd8417480fd0a62 0x70c0e584cf0152) (w 0x40cb84c307be 0xea41d7832d06f2 0x1c1db84db096a 0x6403180210996)) (q (w 0x9c25140018026 0x12ac0798035001b 0x4626184b509a6 0x44150806b0019) (w 0xf6c26184dd099e 0x6400084d707ba 0xedc26480210996 0xea425584db00c6))))))) (q (q (q (q (q (q (w 0x1b2000c007075e 0xd9424d8095061a 0x20c00e816f001e 0xfe40d280b900fa) (w 0x36c23b82a1092e 0xedc264834b063a 0xcb409e82b100c6 0x12d40cb83070946)) (q (w 0xf5426b836d000e 0x130c1d783d7099e 0x426e83a907b2 0xd2c147807e801b) (w 0xa840d282070992 0x1c25a8197065a 0xebc1ea84d706da 0x133418a83d90986))) (q (q (w 0x133c00684cb0042 0x426e83a907ae 0x2fc17d8364801f 0xf541968227044a) (w 0xea400083d7099e 0x3a006c00d0996 0x133c00684c901b6 0xf641eb84d70986)) (q (w 0x1c25a800107aa 0x65404740018752 0xecc0528516800f 0x29404d400d810e) (w 0xcd411080c6801f 0x4e01182148023 0x9a200cc0d90a29 0xdac147834b069e)))) (q (q (q (w 0xb5200ec32d027a 0x56407e4021837a 0xb441ca80248047 0xb3a012c23f072e) (w 0xe9c0004027807a 0xe2c13f402b89ee 0x112c022403184a6 0xe4201cc22100ae)) (q (w 0x113c123403d8366 0xf40018323046e 0xfbc19a822104de 0x20402185ad022e) (w 0x4fc0d284ef0562 0x8c0de4003865a 0xcd413783890152 0x78c0d3811707de))) (q (q (w 0xac41d483af07c6 0x11419683b9027e 0x13e4174827c8047 0xfbc2828221079e) (w 0x16b400181170696 0x13bc01180810086 0xea41c482b28007 0xf3c27c82e9008a)) (q (w 0x8e001842308a6 0x58424a82930705 0xfbc088801500b2 0x2541aa826f04d6) (w 0x5fc0c4802105aa 0x2a407e834b02b2 0x10840f980230a0a 0xcb4022836b0006))))) (q (q (q (q (w 0x69427782b10772 0x140034003827e 0xb541b183d10592 0xcb40ac815d06ea) (w 0xc8c12c841a800b 0x1e19680fd0376 0x1400383d5001d 0x142401582b1008a)) (q (w 0xe0d2813f0006 0x1600181410979 0xb42538073080d 0xcb4217810f0a16) (w 0xb7c2508541092a 0x14fc04b81a905ea 0x20420e80e103c6 0x13427280050932))) (q (q (w 0x13bc01582b10966 0xc25e8001034a 0xe3c1d7400586f2 0x12f4003c3790752) (w 0x1252007c0050006 0x441a0401585ea 0xcb40a084990102 0x1c2008c003097a)) (q (w 0x31406582010142 0x77c0be84090426 0xe14009847703b2 0x42009c28f01e6) (w 0x1141b5801306aa 0x20400084ef0a02 0x1427c81410932 0x12f4007843d09ca)))) (q (q (q (w 0x115401440058006 0x99c07e82430312 0x16b40d980f90846 0x48c0a7814902a2) (w 0xd0419a808b022e 0x20427782b1065a 0xc25e81410932 0x21402981ba801f)) (q (w 0x18404e8277094e 0x90c29580c5006e 0xbac250850101e6 0x17400b81b28023) (w 0x45c05a83ef0aee 0x108c0c985ad04ee 0xb9c1708011086a 0xc25e82b101e6))) (q (q (w 0x12540c7818b06f2 0x10e428480050336 0x13bc040835b065a 0xfba008c0010a02) (w 0x11a411083f9016e 0xa3c00885810576 0x1262008c08109de 0x12f400880138282)) (q (w 0x7c00740118006 0x1141d7810f0036 0x107407080970942 0x66c24a801109f2) (w 0x16002818b06f2 0x139421e804d000d 0x1600184bd000a 0x10e428482950019)))))) (q (q (q (q (q (w 0x103427282b10966 0xc25e80050a0a 0xe00184bd0026 0x141400183cf09f1) (w 0x22c02d4003800a 0xd5424a810f0682 0xfcc0c484a1050e 0x3f42b383870702)) (q (w 0xdac201843108e2 0x11405880a9004a 0xd2c0cb82b10a12 0xf3c282838d097a) (w 0xc2ce81d309ca 0x1620e84ef0056 0x167400280990931 0xc02440058006))) (q (q (w 0x13e406d8504800f 0x129c0378018801b 0xba401a805704fa 0x157c28482c90072) (w 0x7b40b1813b033a 0x3409280f106e6 0xac428084b301e6 0x11419684ef0086)) (q (w 0x167401580070932 0x3e00284f90006 0x2a412080890165 0x2f41fb81f107b2) (w 0x4fc00784e50386 0xc2ce802b0562 0xc1c6859c801f 0x1412007c00f097a)))) (q (q (q (w 0x460228389003a 0xdcc01c855f02c5 0xeac27281b1001a 0x10fc0f9801107ee) (w 0x102c20283ef02e6 0x10c14580cb0442 0xcb4022838d097a 0xc2ce802b0966)) (q (w 0x3c250807b09de 0x1c24c800509f2 0x23409a80308007 0xea41d783b70076) (w 0xac001823d008a 0x13c400584568007 0x9c0a940058006 0x274055818b09ee))) (q (q (w 0x32c06282150066 0x108c2a08243085e 0x400581e30352 0x50424c838d0b3a) (w 0xbc2d240078006 0x400184f10966 0xf840f380ce801b 0x354007c50909ca)) (q (w 0x240ca81c309ca 0xc27884bd0646 0x26284850505be 0x139400780590029) (w 0x50412e814d0932 0x3e414283690012 0x9fc07e81bb0346 0x6f40ac815b02da))))) (q (q (q (w 0xcd41aa83c907da 0x2c1968045075e 0x13c415e800509de 0x1414006826d0006) (w 0x52c1e0400f8752 0x78c0d483f9090a 0xcb400883348027 0x32c202843f03e6)) (q (w 0x16740e384990086 0x139400384bd0026 0x103c1d784f9052a 0x3c1bc83cf0752) (w 0xb7c00284ef0016 0xc278800d057a 0x1141c48334800b 0xea4001800b065a))) (q (q (w 0xf8403c80ce800f 0xe3412e84990b3a 0x68c1b480090282 0x6f40ac815b01fa) (w 0xebc19a83550792 0xaf4005832d008a 0x34136800309e2 0xfbc1d48007000a)) (q (w 0x41d180030016 0x13441cf84dc8003 0x161d185068007 0x1400083a309f5) (w 0x95a002c39d074a 0xdfc00080030746 0x1426e40018736 0x2))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2355500 : (runProg 5 (evenMask 217) (s2355500,get4 s2355500 0) p2355500).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h28 h44 h59 h64 h91 h108 h111 h114 h116 h122 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2355500 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1558,Z3433,(R (R u1 Z18 1) u5 5)⟩,⟨Z475,(R u101 Z1988 101),Z3875,Z475⟩,⟨Z805,Z2367,(R Z4160 u127 127),Z805⟩,⟨(R u85 Z1166 85),(R Z2881 u64 64),(R u85 Z1166 85),(R u85 Z1166 85)⟩⟩,⟨⟨(R u65 Z71 65),Z1712,Z3568,(R u65 Z71 65)⟩,⟨Z515,Z2058,(R Z3960 u127 127),Z515⟩,⟨(R u114 Z924 114),Z2435,(R u114 Z924 114),(R u114 Z924 114)⟩,⟨(R u121 Z1280 121),(R u59 (R u57 Z3011 57) 59),(R u121 Z1280 121),(R u121 Z1280 121)⟩⟩,⟨⟨Z160,Z1811,Z3658,Z160⟩,⟨(R Z559 u91 91),(R (R Z2166 u108 108) u122 122),(R Z4049 u127 127),(R Z559 u91 91)⟩,⟨(R Z1010 u28 28),Z2639,(R Z1010 u28 28),(R Z1010 u28 28)⟩,⟨(R (R Z1362 u25 25) u28 28),(R (R Z3182 u61 61) u64 64),(R (R Z1362 u25 25) u28 28),(R (R Z1362 u25 25) u28 28)⟩⟩,⟨⟨(R u65 Z434 65),(R u101 (R Z1904 u69 69) 101),Z3760,(R u65 Z434 65)⟩,⟨Z712,Z2330,Z4069,Z712⟩,⟨(R u85 Z1073 85),(R u114 Z2792 114),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨Z1512,(R Z3314 u127 127),Z1512,Z1512⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1563,Z3439,(R u65 Z25 65)⟩,⟨Z491,Z2016,Z3881,Z491⟩,⟨Z810,Z2373,(R Z4167 u127 127),Z810⟩,⟨(R u85 Z1171 85),Z2887,(R u85 Z1171 85),(R u85 Z1171 85)⟩⟩,⟨⟨(R u65 Z117 65),Z1753,Z3589,(R u65 Z117 65)⟩,⟨Z520,(R u121 Z2100 121),(R Z3985 u91 91),Z520⟩,⟨(R u114 Z929 114),Z2475,(R u114 Z929 114),(R u114 Z929 114)⟩,⟨(R (R (R Z1311 u25 25) u28 28) u58 58),(R (R (R (R Z3099 u108 108) u116 116) u122 122) u123 123),(R (R (R Z1311 u25 25) u28 28) u58 58),(R (R (R Z1311 u25 25) u28 28) u58 58)⟩⟩,⟨⟨Z191,(R Z1843 u44 44),Z3668,Z191⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R (R Z2192 u41 41) u44 44),(R Z4053 u91 91),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,⟨Z1017,Z2654,Z1017,Z1017⟩,⟨Z1438,Z3198,Z1438,Z1438⟩⟩,⟨⟨(R u65 Z449 65),(R u101 Z1933 101),Z3764,(R u65 Z449 65)⟩,⟨Z723,Z2341,(R Z4102 u127 127),Z723⟩,⟨(R u21 Z1083 21),Z2803,(R u21 Z1083 21),(R u21 Z1083 21)⟩,⟨Z1518,Z3321,Z1518,Z1518⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R Z1629 u16 16) u28 28) u64 64),Z3514,(R (R u65 Z34 65) u69 69)⟩,⟨Z500,Z2029,Z3906,Z500⟩,⟨(R u85 (R u65 Z862 65) 85),Z2385,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1193,(R Z2908 u116 116),Z1193,Z1193⟩⟩,⟨⟨(R u65 Z130 65),(R u114 Z1757 114),Z3616,(R u65 Z130 65)⟩,⟨Z534,Z2117,(R Z4015 u127 127),Z534⟩,⟨Z944,(R u114 Z2586 114),Z944,Z944⟩,⟨Z1316,(R u121 Z3137 121),Z1316,Z1316⟩⟩,⟨⟨Z331,(R (R Z1868 u108 108) u116 116),Z3710,Z331⟩,⟨Z608,(R (R (R Z2221 u108 108) u111 111) u123 123),(R Z4058 u91 91),Z608⟩,⟨Z1029,(R u101 (R u85 Z2742 85) 101),Z1029,Z1029⟩,⟨(R (R Z1470 u25 25) u61 61),(R Z3210 u122 122),(R (R Z1470 u25 25) u61 61),(R (R Z1470 u25 25) u61 61)⟩⟩,⟨⟨Z460,(R u101 Z1938 101),Z3828,Z460⟩,⟨(R Z748 u16 16),Z2348,(R Z4123 u127 127),(R Z748 u16 16)⟩,⟨(R u85 Z1108 85),Z2838,(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨Z1538,Z3328,Z1538,Z1538⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1654,Z3524,(R u65 Z67 65)⟩,⟨Z505,Z2046,(R Z3939 u127 127),Z505⟩,⟨Z894,Z2390,Z894,Z894⟩,⟨Z1201,(R (R (R u121 Z2945 121) u122 122) u123 123),Z1201,Z1201⟩⟩,⟨⟨Z155,Z1797,Z3620,Z155⟩,⟨Z545,(R (R (R Z2141 u41 41) u44 44) u58 58),Z4024,Z545⟩,⟨Z981,(R (R u114 Z2592 114) u122 122),Z981,Z981⟩,⟨(R Z1337 u122 122),Z3158,(R Z1337 u122 122),(R Z1337 u122 122)⟩⟩,⟨⟨Z402,(R u101 Z1889 101),Z3752,Z402⟩,⟨Z647,(R u101 Z2320 101),(R Z4062 u91 91),Z647⟩,⟨(R u85 Z1060 85),Z2768,(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨Z1501,Z3303,Z1501,Z1501⟩⟩,⟨⟨Z471,(R u37 Z1972 37),Z3861,Z471⟩,⟨(R Z774 u111 111),Z2359,(R Z4140 u127 127),(R Z774 u111 111)⟩,⟨Z1129,Z2859,Z1129,Z1129⟩,⟨Z1550,Z3339,Z1550,Z1550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1559,Z3434,(R u65 Z19 65)⟩,⟨Z478,(R u101 Z1996 101),Z3876,Z478⟩,⟨Z806,Z2368,(R Z4161 u127 127),Z806⟩,⟨(R u85 Z1167 85),Z2882,(R u85 Z1167 85),(R u85 Z1167 85)⟩⟩,⟨⟨(R u1 Z90 1),Z1749,Z3569,(R u1 Z90 1)⟩,⟨Z517,Z2060,(R Z3965 u91 91),Z517⟩,⟨(R u114 Z925 114),(R (R (R Z2458 u16 16) u44 44) u64 64),(R u114 Z925 114),(R u114 Z925 114)⟩,⟨(R Z1282 u91 91),(R u59 (R u57 Z3012 57) 59),(R Z1282 u91 91),(R Z1282 u91 91)⟩⟩,⟨⟨Z161,Z1813,Z3660,Z161⟩,⟨Z565,(R (R Z2167 u108 108) u122 122),(R Z4050 u91 91),Z565⟩,⟨(R Z1013 u28 28),(R (R Z2641 u116 116) u123 123),(R Z1013 u28 28),(R Z1013 u28 28)⟩,⟨Z1433,(R (R Z3184 u58 58) u64 64),Z1433,Z1433⟩⟩,⟨⟨(R u65 Z437 65),Z1905,Z3761,(R u65 Z437 65)⟩,⟨Z719,Z2335,Z4075,Z719⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u114 Z2796 114),(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1513,Z3317,Z1513,Z1513⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z1601 u91 91) u127 127),Z3460,(R u65 Z27 65)⟩,⟨Z492,Z2017,Z3886,Z492⟩,⟨Z812,Z2374,Z812,Z812⟩,⟨Z1182,Z2893,Z1182,Z1182⟩⟩,⟨⟨(R u65 Z118 65),(R u114 Z1754 114),Z3591,(R u65 Z118 65)⟩,⟨Z522,(R u121 Z2102 121),(R Z3986 u91 91),Z522⟩,⟨Z930,(R (R Z2483 u108 108) u111 111),Z930,Z930⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z3100 u116 116) u122 122) u123 123),(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩⟩,⟨⟨Z287,(R Z1844 u44 44),Z3670,Z287⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R (R (R Z2217 u108 108) u111 111) u123 123),(R Z4054 u91 91),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,⟨Z1020,Z2666,Z1020,Z1020⟩,⟨Z1439,Z3199,Z1439,Z1439⟩⟩,⟨⟨(R u65 Z450 65),(R u101 Z1934 101),Z3813,(R u65 Z450 65)⟩,⟨Z735,Z2342,Z4104,Z735⟩,⟨(R u85 Z1103 85),Z2806,(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨Z1519,Z3322,Z1519,Z1519⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z1631 u16 16) u28 28) u64 64),Z3515,(R u1 Z43 1)⟩,⟨Z502,Z2030,Z3914,Z502⟩,⟨(R u85 (R u65 Z868 65) 85),Z2386,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1197,(R u121 Z2939 121),Z1197,Z1197⟩⟩,⟨⟨Z141,(R u114 Z1758 114),Z3617,Z141⟩,⟨Z539,(R (R (R Z2138 u41 41) u44 44) u58 58),(R Z4016 u127 127),Z539⟩,⟨Z945,(R (R (R u114 Z2588 114) u116 116) u122 122),Z945,Z945⟩,⟨Z1319,(R u121 Z3138 121),Z1319,Z1319⟩⟩,⟨⟨Z334,(R (R Z1869 u108 108) u116 116),Z3713,Z334⟩,⟨(R Z613 u108 108),(R (R Z2222 u111 111) u123 123),(R Z4059 u91 91),(R Z613 u108 108)⟩,⟨(R Z1038 u116 116),(R u101 (R u85 Z2746 85) 101),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u85 Z1481 85),(R (R Z3235 u61 61) u64 64),(R u85 Z1481 85),(R u85 Z1481 85)⟩⟩,⟨⟨Z462,(R u101 Z1939 101),Z3829,Z462⟩,⟨Z751,Z2349,Z4129,Z751⟩,⟨(R u85 Z1109 85),Z2839,(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨Z1543,Z3331,Z1543,Z1543⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u101 (R u65 Z1692 65) 101),Z3540,(R u65 Z68 65)⟩,⟨Z506,Z2048,(R Z3945 u91 91),Z506⟩,⟨Z897,Z2391,Z897,Z897⟩,⟨Z1202,(R u59 (R u57 Z3000 57) 59),Z1202,Z1202⟩⟩,⟨⟨Z156,Z1798,Z3653,Z156⟩,⟨Z547,(R (R Z2143 u44 44) u58 58),Z4029,Z547⟩,⟨(R Z983 u91 91),(R (R (R u114 Z2593 114) u116 116) u122 122),(R Z983 u91 91),(R Z983 u91 91)⟩,⟨(R Z1338 u122 122),(R (R (R Z3179 u58 58) u61 61) u64 64),(R Z1338 u122 122),(R Z1338 u122 122)⟩⟩,⟨⟨Z403,(R u101 Z1891 101),Z3756,Z403⟩,⟨Z648,(R u101 Z2322 101),(R Z4063 u91 91),Z648⟩,⟨(R u85 Z1062 85),(R Z2776 u50 50),(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨Z1504,Z3307,Z1504,Z1504⟩⟩,⟨⟨Z472,Z1983,Z3868,Z472⟩,⟨(R Z775 u111 111),Z2361,(R Z4153 u127 127),(R Z775 u111 111)⟩,⟨Z1154,Z2860,Z1154,Z1154⟩,⟨Z1553,Z3412,Z1553,Z1553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1560,Z3436,(R u65 Z21 65)⟩,⟨Z481,(R u101 Z2000 101),Z3879,Z481⟩,⟨Z807,Z2370,(R Z4164 u127 127),Z807⟩,⟨(R u85 Z1168 85),(R Z2883 u64 64),(R u85 Z1168 85),(R u85 Z1168 85)⟩⟩,⟨⟨(R u1 Z99 1),(R u114 Z1750 114),Z3570,(R u1 Z99 1)⟩,⟨Z518,(R u121 Z2093 121),Z3977,Z518⟩,⟨(R u114 Z927 114),(R (R (R Z2460 u16 16) u44 44) u64 64),(R u114 Z927 114),(R u114 Z927 114)⟩,⟨Z1288,(R u59 (R u57 Z3014 57) 59),Z1288,Z1288⟩⟩,⟨⟨Z176,(R Z1840 u44 44),Z3665,Z176⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R Z2168 u122 122),(R Z4051 u91 91),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,⟨(R Z1014 u28 28),(R (R Z2642 u116 116) u123 123),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1435,Z3186,Z1435,Z1435⟩⟩,⟨⟨(R u65 Z440 65),(R u37 Z1913 37),Z3762,(R u65 Z440 65)⟩,⟨Z720,Z2339,(R Z4078 u127 127),Z720⟩,⟨(R u21 Z1078 21),(R u114 Z2797 114),(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨Z1515,Z3318,Z1515,Z1515⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1606,Z3510,(R u65 Z31 65)⟩,⟨Z495,Z2022,(R Z3902 u91 91),Z495⟩,⟨Z816,Z2375,Z816,Z816⟩,⟨Z1187,Z2899,Z1187,Z1187⟩⟩,⟨⟨(R u65 Z128 65),(R u114 Z1755 114),Z3614,(R u65 Z128 65)⟩,⟨Z524,(R u121 Z2106 121),Z3992,Z524⟩,⟨Z936,(R u121 (R u114 Z2516 114) 121),Z936,Z936⟩,⟨(R (R Z1314 u28 28) u58 58),(R (R (R Z3101 u108 108) u122 122) u123 123),(R (R Z1314 u28 28) u58 58),(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨(R Z296 u69 69),Z1848,Z3680,(R Z296 u69 69)⟩,⟨Z594,(R (R (R Z2219 u108 108) u111 111) u123 123),(R Z4055 u91 91),Z594⟩,⟨Z1023,(R u37 (R u21 Z2710 21) 37),Z1023,Z1023⟩,⟨Z1440,(R Z3205 u122 122),Z1440,Z1440⟩⟩,⟨⟨Z455,(R u101 Z1936 101),Z3820,Z455⟩,⟨Z737,Z2345,Z4110,Z737⟩,⟨(R u85 Z1106 85),Z2811,(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨Z1532,Z3325,Z1532,Z1532⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z1632 u16 16) u28 28) u64 64),Z3519,(R u65 Z64 65)⟩,⟨Z503,Z2031,(R Z3917 u127 127),Z503⟩,⟨(R u85 (R u65 Z873 65) 85),Z2388,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,⟨Z1199,(R u121 Z2942 121),Z1199,Z1199⟩⟩,⟨⟨Z149,Z1760,Z3618,Z149⟩,⟨Z542,(R (R Z2139 u41 41) u44 44),(R Z4018 u91 91),Z542⟩,⟨Z969,(R (R (R u114 Z2589 114) u116 116) u122 122),Z969,Z969⟩,⟨Z1325,(R u121 Z3150 121),Z1325,Z1325⟩⟩,⟨⟨Z335,(R (R Z1870 u108 108) u116 116),Z3716,Z335⟩,⟨Z621,(R u37 Z2278 37),(R Z4060 u91 91),Z621⟩,⟨(R Z1041 u116 116),Z2753,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u85 Z1487 85),Z3301,(R u85 Z1487 85),(R u85 Z1487 85)⟩⟩,⟨⟨Z463,(R u101 Z1941 101),Z3830,Z463⟩,⟨(R Z772 u111 111),Z2354,Z4131,(R Z772 u111 111)⟩,⟨(R u85 Z1111 85),Z2851,(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨Z1544,Z3333,Z1544,Z1544⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u101 (R u65 Z1698 65) 101),Z3564,(R u65 Z69 65)⟩,⟨Z512,Z2052,Z3954,Z512⟩,⟨(R u114 Z922 114),Z2392,(R u114 Z922 114),(R u114 Z922 114)⟩,⟨(R u121 Z1268 121),(R u59 (R u57 Z3003 57) 59),(R u121 Z1268 121),(R u121 Z1268 121)⟩⟩,⟨⟨Z158,Z1799,Z3654,Z158⟩,⟨Z551,Z2148,(R Z4033 u127 127),Z551⟩,⟨Z985,Z2594,Z985,Z985⟩,⟨(R Z1339 u122 122),(R (R (R Z3180 u58 58) u61 61) u64 64),(R Z1339 u122 122),(R Z1339 u122 122)⟩⟩,⟨⟨Z404,(R u101 Z1892 101),Z3758,Z404⟩,⟨(R Z669 u69 69),(R Z2325 u111 111),(R (R Z4064 u91 91) u127 127),(R Z669 u69 69)⟩,⟨(R u85 Z1066 85),(R u114 Z2790 114),(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨Z1507,Z3308,Z1507,Z1507⟩⟩,⟨⟨Z473,(R u101 Z1985 101),Z3873,Z473⟩,⟨(R Z776 u111 111),Z2362,Z4158,(R Z776 u111 111)⟩,⟨(R u85 Z1156 85),Z2871,(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨Z1554,Z3424,Z1554,Z1554⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1561,Z3437,(R u65 Z23 65)⟩,⟨Z489,Z2011,Z3880,Z489⟩,⟨Z808,Z2372,(R Z4166 u127 127),Z808⟩,⟨(R u85 Z1170 85),(R Z2884 u64 64),(R u85 Z1170 85),(R u85 Z1170 85)⟩⟩,⟨⟨(R u1 Z103 1),(R u114 Z1752 114),Z3572,(R u1 Z103 1)⟩,⟨Z519,(R u121 Z2096 121),(R Z3980 u127 127),Z519⟩,⟨(R u114 Z928 114),(R (R (R Z2461 u16 16) u44 44) u64 64),(R u114 Z928 114),(R u114 Z928 114)⟩,⟨(R (R (R Z1310 u25 25) u28 28) u58 58),(R u59 (R u57 Z3015 57) 59),(R (R (R Z1310 u25 25) u28 28) u58 58),(R (R (R Z1310 u25 25) u28 28) u58 58)⟩⟩,⟨⟨Z182,(R Z1842 u44 44),Z3666,Z182⟩,⟨(R (R Z589 u28 28) u44 44),(R (R Z2169 u108 108) u122 122),(R Z4052 u91 91),(R (R Z589 u28 28) u44 44)⟩,⟨(R Z1015 u28 28),(R (R Z2644 u116 116) u123 123),(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨Z1436,Z3187,Z1436,Z1436⟩⟩,⟨⟨(R u65 Z446 65),(R u101 Z1932 101),Z3763,(R u65 Z446 65)⟩,⟨Z722,Z2340,(R Z4101 u127 127),Z722⟩,⟨(R u21 Z1080 21),(R u114 Z2798 114),(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨Z1516,Z3319,Z1516,Z1516⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1628 u28 28) u64 64),Z3512,(R u65 Z32 65)⟩,⟨Z498,Z2028,Z3903,Z498⟩,⟨Z818,Z2379,Z818,Z818⟩,⟨Z1191,Z2900,Z1191,Z1191⟩⟩,⟨⟨(R u65 Z129 65),Z1756,Z3615,(R u65 Z129 65)⟩,⟨Z529,Z2112,Z4008,Z529⟩,⟨Z941,(R u114 Z2577 114),Z941,Z941⟩,⟨Z1315,(R (R (R (R Z3102 u108 108) u116 116) u122 122) u123 123),Z1315,Z1315⟩⟩,⟨⟨Z320,(R (R Z1865 u108 108) u116 116),Z3708,Z320⟩,⟨Z597,(R (R Z2220 u108 108) u123 123),(R Z4056 u91 91),Z597⟩,⟨Z1026,(R u101 (R u85 Z2736 85) 101),Z1026,Z1026⟩,⟨(R Z1441 u91 91),(R Z3206 u122 122),(R Z1441 u91 91),(R Z1441 u91 91)⟩⟩,⟨⟨Z459,(R u101 Z1937 101),Z3823,Z459⟩,⟨Z742,Z2346,(R Z4113 u127 127),Z742⟩,⟨(R u85 Z1107 85),Z2832,(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨Z1533,Z3327,Z1533,Z1533⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1653,Z3521,(R u65 Z65 65)⟩,⟨Z504,Z2042,(R Z3924 u91 91),Z504⟩,⟨Z883,Z2389,Z883,Z883⟩,⟨Z1200,(R u121 Z2944 121),Z1200,Z1200⟩⟩,⟨⟨Z150,Z1765,Z3619,Z150⟩,⟨Z543,(R (R (R Z2140 u41 41) u44 44) u58 58),Z4019,Z543⟩,⟨Z972,(R (R (R u114 Z2591 114) u116 116) u122 122),Z972,Z972⟩,⟨Z1328,(R Z3155 u127 127),Z1328,Z1328⟩⟩,⟨⟨Z400,(R u37 (R Z1888 u5 5) 37),Z3746,Z400⟩,⟨Z645,(R u101 Z2310 101),(R Z4061 u91 91),Z645⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2767,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u85 Z1490 85),Z3302,(R u85 Z1490 85),(R u85 Z1490 85)⟩⟩,⟨⟨Z465,Z1958,Z3832,Z465⟩,⟨(R Z773 u111 111),Z2356,(R Z4132 u127 127),(R Z773 u111 111)⟩,⟨(R u85 Z1112 85),(R Z2856 u127 127),(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨Z1548,Z3337,Z1548,Z1548⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u101 (R u65 Z1703 65) 101),Z3566,(R u65 Z70 65)⟩,⟨Z513,Z2055,Z3959,Z513⟩,⟨Z923,Z2405,Z923,Z923⟩,⟨(R u121 Z1271 121),(R u59 (R u57 Z3010 57) 59),(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩,⟨⟨Z159,Z1808,Z3656,Z159⟩,⟨Z556,(R (R Z2164 u108 108) u122 122),(R Z4034 u91 91),Z556⟩,⟨Z989,Z2636,Z989,Z989⟩,⟨(R Z1340 u122 122),(R (R (R Z3181 u58 58) u61 61) u64 64),(R Z1340 u122 122),(R Z1340 u122 122)⟩⟩,⟨⟨Z405,(R u101 Z1895 101),Z3759,Z405⟩,⟨Z678,Z2329,Z4067,Z678⟩,⟨(R u85 Z1068 85),(R u114 Z2791 114),(R u85 Z1068 85),(R u85 Z1068 85)⟩,⟨Z1511,Z3309,Z1511,Z1511⟩⟩,⟨⟨Z474,(R u101 Z1987 101),Z3874,Z474⟩,⟨Z804,Z2366,Z4159,Z804⟩,⟨(R u85 Z1159 85),(R Z2880 u64 64),(R u85 Z1159 85),(R u85 Z1159 85)⟩,⟨Z1556,Z3432,Z1556,Z1556⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2355500 ok2355500)

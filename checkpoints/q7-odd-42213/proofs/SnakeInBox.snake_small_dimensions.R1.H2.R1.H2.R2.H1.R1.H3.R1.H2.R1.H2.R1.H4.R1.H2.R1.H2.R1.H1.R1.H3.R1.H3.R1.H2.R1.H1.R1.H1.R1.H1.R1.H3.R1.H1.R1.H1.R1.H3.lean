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
private def s2598598 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 12885426230) (lf 548869) (lf 548869)) (lf 828759099802173576) (lf 15906611405) (lf 140754603163838)) (node (node (lf 7379454313395251101828) (lf 131955757547606) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8855234388183685070992) (lf 1540282755446259734) (lf 3522869)) (node (lf 7822230220957683957892) (lf 139100906021045) (lf 129757540286628) (lf 85771570872336)) (node (lf 4362330137) (lf 14295834821) (lf 141303419363565) (lf 123155906297886))) (node (node (node (lf 10000343173) (lf 109964048269376) (lf 10000343173) (lf 10000343173)) (lf 11879686285) (lf 1712209) (lf 141304224686305)) (node (node (lf 113811198828687) (lf 16643981419) (lf 113811198828687) (lf 113811198828687)) (lf 103916265447589) (lf 68725718605853) (lf 3408201)) (node (lf 118207768879239) (lf 9298023808193998979228) (lf 66528037642281) (lf 139647641436176)) (node (lf 303139) (lf 127007083520135) (lf 1859763) (lf 13423108168))) (node (node (node (lf 13355786375) (lf 15033172035) (lf 13355786375) (lf 13355786375)) (lf 12819226791) (lf 132506252353741) (lf 3416479)) (node (lf 12013756563) (lf 106115288604825) (lf 123709890863261) (lf 3391835)) (node (lf 120407060603027) (lf 106115691307167) (lf 139104396091597) (lf 15771828248)) (node (lf 12148121765) (lf 110514274869385) (lf 17181909176) (lf 17046683683))) (node (node (node (lf 92918464454791) (lf 126457259802696) (lf 92918464454791) (lf 92918464454791)) (lf 97318524493969) (lf 8043744303020015894674) (lf 3408169)) (node (lf 117108257235091) (lf 12550824091) (lf 105785658223678075989245982) (lf 3408249)) (node (lf 990895282651824268) (lf 1153027620231151800) (lf 140203907735727) (lf 123155772080156)) (node (lf 1384489) (lf 1794255) (lf 1711436585126035516) (lf 139649252048936)))) (node (node (node (node (lf 1204357) (lf 14227767350) (lf 1204357) (lf 1204357)) (lf 1417379) (lf 6376005711) (lf 141304359002353)) (node (node (lf 112709673787525) (lf 126458870415456) (lf 112709673787525) (lf 112709673787525)) (lf 837768498751226002) (lf 118211594469526) (lf 3506487)) (node (lf 17044108140551) (lf 139101174472885) (lf 131407143297191) (lf 98965710602256)) (node (lf 6510092319) (lf 117111747289221) (lf 141303419347153) (lf 139648580960286))) (node (node (node (lf 13221601413) (lf 126456722931776) (lf 13221601413) (lf 13221601413)) (lf 15906218149) (lf 53331750363153) (lf 141303956250817)) (node (node (lf 792713258540826760) (lf 17047576702) (lf 792713258540826760) (lf 792713258540826760)) (lf 846777897163571348) (lf 68725718556749) (lf 3539273)) (node (lf 1253401) (lf 35738356211759) (lf 909419) (lf 10939990040)) (node (lf 1466531) (lf 127008023044231) (lf 991335) (lf 14362632278))) (node (node (node (lf 11208417415) (lf 876611) (lf 11208417415) (lf 11208417415)) (lf 16040583343) (lf 123709085524113) (lf 3547567)) (node (lf 29138736029715) (lf 864792845361676440) (lf 139103053717661) (lf 3490145)) (node (lf 981886983952621714) (lf 140200551768223) (lf 16980484269) (lf 139648178307096)) (node (lf 1368103) (lf 936859236700815496) (lf 17181909176) (lf 105564391079976))) (node (node (node (lf 110512261111943) (lf 139651399532616) (lf 110512261111943) (lf 110512261111943)) (lf 132503030849681) (lf 1531274456545656852) (lf 3522857)) (node (lf 86321931657349) (lf 68723839311931) (lf 140752589652176) (lf 3506553)) (node (lf 6375858207) (lf 565315) (lf 140203773255855) (lf 138548935098396)) (node (lf 10920940888539839889416) (lf 1679437) (lf 141304224653533) (lf 13087703092)))) (node (node (node (node (lf 1335431) (lf 876598) (lf 1335431) (lf 1335431)) (lf 1925295) (lf 100949364644900102929432590) (lf 141304358969569)) (node (node (lf 112710479093893) (lf 138553498501216) (lf 112710479093893) (lf 112710479093893)) (lf 169328817643540) (lf 14832853203) (lf 3375425)) (node (lf 47832447000599) (lf 103915996946589) (lf 130857387475110) (lf 13087408144)) (node (lf 4362313745) (lf 1630279) (lf 1085498367919390896) (lf 12080930868))) (node (node (node (lf 7231862348606289805445) (lf 136352327729216) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8707709976289488437388) (lf 132505178595529) (lf 9482770506746634698944)) (node (node (lf 936845489248256136) (lf 138555109113976) (lf 936845489248256136) (lf 936845489248256136)) (lf 34638307581975) (lf 123709890977949) (lf 3342667)) (node (lf 828746454143238280) (lf 69823350956063) (lf 2056427) (lf 105563317338136)) (node (lf 29139809902597) (lf 1646665) (lf 1040471) (lf 15436374118))) (node (node (node (lf 1122313) (lf 16644595832) (lf 1122313) (lf 1122313)) (lf 35737416622121) (lf 8855378520966094717072) (lf 3211543)) (node (lf 46731190542357) (lf 4228358203) (lf 9298167940976811344028) (lf 3211631)) (node (lf 121506572230805) (lf 4362592317) (lf 1957999) (lf 92369446043676)) (node (lf 56628540153895) (lf 647235) (lf 17114816731) (lf 116559507521576))) (node (node (node (lf 92919001325701) (lf 15772319828) (lf 92919001325701) (lf 92919001325701)) (lf 106114751766673) (lf 121510330785989) (lf 3260715)) (node (lf 117108257235077) (lf 68723839311917) (lf 17181712592) (lf 3375485)) (node (lf 87421510402190) (lf 1728707) (lf 1974385) (lf 92369580261406)) (node (lf 92919941079177) (lf 7315497029) (lf 1153060609606779068) (lf 123157382692916)))) (node (node (node (node (lf 873787397950718084) (lf 16912449590) (lf 873787397950718084) (lf 873787397950718084)) (lf 7315267629) (lf 16040714439) (lf 141304358772929)) (node (node (lf 96217938927759) (lf 136354877866086) (lf 96217938927759) (lf 96217938927759)) (lf 103916265447603) (lf 16846119067) (lf 3522881)) (node (lf 87421443301523) (lf 7084401006900703232156) (lf 66527500755017) (lf 126453501706256)) (node (lf 6509764625) (lf 127007486189767) (lf 2056419) (lf 12886237248))) (node (node (node (lf 4764917767) (lf 14227767363) (lf 4764917767) (lf 4764917767)) (lf 11879702695) (lf 132505178595473) (lf 3227907)) (node (lf 12013707411) (lf 136902151184565) (lf 123709890928845) (lf 3473749)) (node (lf 101165338624136) (lf 96114251527134608856891438) (lf 13429734148749316948012) (lf 116558433779736)) (node (lf 99517145063557) (lf 12101532526851584983048) (lf 712759) (lf 16643981347))) (node (node (node (lf 40134926016521) (lf 17047249022) (lf 40134926016521) (lf 40134926016521)) (lf 62126769446953) (lf 14295916691) (lf 3490073)) (node (lf 46732801122309) (lf 12685107355) (lf 69825498701911) (lf 3441009)) (node (lf 846763051944411276) (lf 141300197728441) (lf 140203907735783) (lf 13087506460)) (node (lf 127005338427527) (lf 1679555) (lf 2072701) (lf 15771959336))) (node (node (node (lf 110511187435657) (lf 139652204838996) (lf 110511187435657) (lf 110511187435657)) (lf 132504104607913) (lf 117112082825364) (lf 3391797)) (node (lf 117110136348821) (lf 106115557187765) (lf 15906414757) (lf 3506557)) (node (lf 2080612377) (lf 46734143692805) (lf 13577312605488510992432) (lf 13087522846)) (node (lf 101716168319113) (lf 14027432077) (lf 141304358985967) (lf 131953475846196))))) (node (node (node (node (node (lf 548883) (lf 548918) (lf 548883) (lf 548883)) (lf 828759099802157192) (lf 15906480269) (lf 140754603065534)) (node (node (lf 7379454317793297612932) (lf 136353804124246) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 12550840499) (lf 118211661586583) (lf 3359031)) (node (lf 1237015) (lf 139100906021021) (lf 15839297700) (lf 86871082516496)) (node (lf 6509813785) (lf 117111478853765) (lf 132507192107217) (lf 126454441230366))) (node (node (node (lf 11074084997) (lf 116561118134336) (lf 11074084997) (lf 11074084997)) (lf 15906250925) (lf 53331750412361) (lf 141304224686273)) (node (node (lf 927837190414786694) (lf 16644923512) (lf 927837190414786694) (lf 927837190414786694)) (lf 101716973625493) (lf 68725987057749) (lf 3424585)) (node (lf 118208171532435) (lf 1564735) (lf 62129453998121) (lf 85772107743256)) (node (lf 319523) (lf 127008023109831) (lf 1728691) (lf 14227767331))) (node (node (node (lf 10134610055) (lf 15033983072) (lf 10134610055) (lf 10134610055)) (lf 11745419407) (lf 123709085556881) (lf 3449251)) (node (lf 14161240211) (lf 136902151184553) (lf 139103322218653) (lf 3211615)) (node (lf 120409073885339) (lf 140200686117039) (lf 139104396091565) (lf 131951596797976)) (node (lf 11611185285) (lf 114912455614601) (lf 17181909176) (lf 17046986878))) (node (node (node (lf 110510650499207) (lf 131954818023496) (lf 110510650499207) (lf 110510650499207)) (lf 132503030849705) (lf 1744981) (lf 3424553)) (node (lf 99516339626131) (lf 16845856923) (lf 1843297) (lf 3424633)) (node (lf 1302559) (lf 1153027620231151792) (lf 140203773452495) (lf 126454307012636)) (node (lf 26940786647049) (lf 1925327) (lf 1711436585126035516) (lf 12080037940)))) (node (node (node (node (lf 1335429) (lf 14362001462) (lf 1335429) (lf 1335429)) (lf 1532077) (lf 7449747535) (lf 141304359002337)) (node (node (lf 95118293082253) (lf 15772418144) (lf 95118293082253) (lf 95118293082253)) (lf 1482805) (lf 14430027926) (lf 3359035)) (node (lf 30238650343447) (lf 106115557073053) (lf 130857387704518) (lf 9664118800)) (node (lf 1946361873) (lf 13758931077) (lf 141303419347121) (lf 11274616867))) (node (node (node (lf 11074183301) (lf 12885778496) (lf 11074183301) (lf 11074183301)) (lf 12684992653) (lf 62127843385361) (lf 141303956119745)) (node (node (lf 936828446616682632) (lf 136355548954736) (lf 936828446616682632) (lf 936828446616682632)) (lf 828761849185206420) (lf 68725718556701) (lf 3195211)) (node (lf 1261021641035644936) (lf 35738356211743) (lf 1941739) (lf 92369177608216)) (node (lf 1859747) (lf 7896134315035445444742) (lf 991319) (lf 15033172003))) (node (node (node (lf 13355901063) (lf 16107044931) (lf 13355901063) (lf 13355901063)) (lf 16040452239) (lf 132505178546321) (lf 3383707)) (node (lf 29139004465171) (lf 1116998273120764072) (lf 139103053652125) (lf 3514795)) (node (lf 51129237069845) (lf 864796144299262110) (lf 15906480301) (lf 86871887822876)) (node (lf 30239724216359) (lf 110514207752328) (lf 17114833147) (lf 11274838056))) (node (node (node (lf 84122371432581) (lf 117661971955796) (lf 84122371432581) (lf 84122371432581)) (lf 106114751766697) (lf 186923151433748) (lf 3162411)) (node (lf 99516339658901) (lf 68723570860085) (lf 15101296848) (lf 3539321)) (node (lf 105014032031887) (lf 581699) (lf 9372026984762366017742) (lf 139648446742556)) (node (lf 10920940892388331929608) (lf 6241787981) (lf 141304224653501) (lf 109963242962996)))) (node (node (node (node (lf 1597575) (lf 1925174) (lf 1597575) (lf 1597575)) (lf 1925307) (lf 14027448519) (lf 141304358969537)) (node (node (lf 918828892453707908) (lf 139653010145376) (lf 918828892453707908) (lf 918828892453707908)) (lf 169328347742228) (lf 16846135515) (lf 3408193)) (node (lf 30238650327059) (lf 139100905971885) (lf 1071983720075411622) (lf 116557896908816)) (node (lf 6509797393) (lf 43435608825863) (lf 9445818464107209818288) (lf 442403))) (node (node (node (lf 1543577607) (lf 138551351017536) (lf 1543577607) (lf 1543577607)) (lf 4228243495) (lf 114912858284177) (lf 9482770504547611443392)) (node (node (lf 936845489248239752) (lf 139654620758136) (lf 936845489248239752) (lf 936845489248239752)) (lf 1396149973036613654) (lf 139103053766869) (lf 3359055)) (node (lf 84122707067016) (lf 34638576148511) (lf 1941613) (lf 10201096216)) (node (lf 10773132750418740527108) (lf 40136939708425) (lf 1040439) (lf 1925283))) (node (node (node (lf 40134925950983) (lf 16912449603) (lf 40134925950983) (lf 40134925950983)) (lf 62125695688745) (lf 8855446076609906966672) (lf 3375385)) (node (lf 29138736029701) (lf 1414164371881811994) (lf 9298167940976811278492) (lf 3285391)) (node (lf 103914386186381) (lf 1441187619047702576) (lf 69826572574823) (lf 98966515908636)) (node (lf 96218610196615) (lf 745539) (lf 17114816699) (lf 117659019165736))) (node (node (node (lf 110511187370117) (lf 131955623329876) (lf 110511187370117) (lf 110511187370117)) (lf 132504104607917) (lf 117112149942421) (lf 3309867)) (node (lf 117110136316053) (lf 68723839311901) (lf 140752589652176) (lf 3391869)) (node (lf 104464276209814) (lf 1859779) (lf 62129856946281) (lf 98966650126366)) (node (lf 101716705222823) (lf 14027432133) (lf 1139548160517701820) (lf 126455917625396)))) (node (node (node (node (lf 1409359877) (lf 17046683702) (lf 1409359877) (lf 1409359877)) (lf 7315234853) (lf 13893165199) (lf 141304224751857)) (node (node (lf 113810124972175) (lf 138553901154406) (lf 113810124972175) (lf 113810124972175)) (lf 101716973740197) (lf 1126020867820241050) (lf 3547567)) (node (lf 118207768879251) (lf 9298023808194401697964) (lf 66527500754985) (lf 131951059927056)) (node (lf 6510092313) (lf 113812943986823) (lf 2056403) (lf 548899))) (node (node (node (lf 9597689991) (lf 14228676692) (lf 9597689991) (lf 9597689991)) (lf 12819243183) (lf 123709085556937) (lf 3252619)) (node (lf 14161191059) (lf 101716973658265) (lf 139103322218709) (lf 3490133)) (node (lf 87421711769747) (lf 96114251522628260181950494) (lf 16980517101) (lf 117657945423896)) (node (lf 12148088997) (lf 12101532530700077023240) (lf 2039929) (lf 16644333688))) (node (node (node (lf 40134926082057) (lf 116561655005256) (lf 40134926082057) (lf 40134926082057)) (lf 62125695639569) (lf 14698602707) (lf 3522841)) (node (lf 83418980732527781374738436) (lf 12819325107) (lf 53332690001951) (lf 3457393)) (node (lf 990878240020267148) (lf 141300197728433) (lf 132507192058063) (lf 109961632350236)) (node (lf 783718705347707014) (lf 1794253) (lf 208915598770268) (lf 131952670539816))) (node (node (node (lf 110512261177481) (lf 123159664394326) (lf 110512261177481) (lf 110512261177481)) (lf 132503030800529) (lf 990909030104334484) (lf 3424565)) (node (lf 117110136283269) (lf 106115557187741) (lf 15839543492) (lf 3539325)) (node (lf 4362330141) (lf 117111747322053) (lf 111225344864161882050265136) (lf 109961766567966)) (node (lf 6789194545579406164104) (lf 14832738501) (lf 141304358887615) (lf 136351522422836))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1597494) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10994736881380318609442) (lf 8707854109071898083468) (lf 140204511707326)) (node (node (lf 86321394720901) (lf 138552827412566) (lf 86321394720901) (lf 86321394720901)) (lf 12148170899) (lf 14430126278) (lf 3408183)) (node (lf 17044108140563) (lf 106115557138605) (lf 1892455) (lf 9663963152)) (node (lf 4362330129) (lf 13490495621) (lf 132507192107185) (lf 131951999451166))) (node (node (node (lf 13221568645) (lf 117660629778496) (lf 13221568645) (lf 13221568645)) (lf 12684992677) (lf 62127843434569) (lf 141304224555201)) (node (node (lf 927837191354310790) (lf 16912449643) (lf 927837191354310790) (lf 927837191354310790)) (lf 103915996881045) (lf 53332555767837) (lf 3457353)) (node (lf 118208171532423) (lf 35738356244535) (lf 66527500509225) (lf 86871619387416)) (node (lf 1351843) (lf 118211393151111) (lf 137454121795762) (lf 14228414548))) (node (node (node (lf 11208351879) (lf 15435874371) (lf 11208351879) (lf 11208351879)) (lf 16040452263) (lf 132505178579089) (lf 3482023)) (node (lf 7748434236364146507923) (lf 136902151184537) (lf 139103053717709) (lf 3318163)) (node (lf 981886983952629915) (lf 140200686117023) (lf 132507057627309) (lf 136349643374616)) (node (lf 12148056197) (lf 114362699792580) (lf 2039992) (lf 98967321215016))) (node (node (node (lf 92919001325703) (lf 136352864600136) (lf 92919001325703) (lf 92919001325703)) (lf 106114751783057) (lf 51132995510293) (lf 3457321)) (node (lf 117108525670547) (lf 9224227824150620029082) (lf 1585320401457348688) (lf 3449251)) (node (lf 2080595991) (lf 1153027620231119024) (lf 140203773452463) (lf 131951865233436)) (node (lf 10920688686960707141640) (lf 1794243) (lf 141304224768237) (lf 105565196386356)))) (node (node (node (node (lf 1597573) (lf 15033172022) (lf 1597573) (lf 1597573)) (lf 1433763) (lf 7449731143) (lf 141304359002305)) (node (node (lf 112710479126669) (lf 131956428636256) (lf 112710479126669) (lf 112710479126669)) (lf 33538661720085) (lf 118211594469526) (lf 3277119)) (node (lf 47830836387863) (lf 139101174472877) (lf 130857387704486) (lf 105562780467216)) (node (lf 4362313753) (lf 14295801989) (lf 1153054011731837136) (lf 11275624488))) (node (node (node (lf 13221666949) (lf 15772155968) (lf 13221666949) (lf 13221666949)) (lf 15906349229) (lf 62128917192721) (lf 141303419248833)) (node (node (lf 7674638247921714299016) (lf 138554572243056) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 846776247694688404) (lf 123709890978005) (lf 3244363)) (node (lf 101715094462613) (lf 69823350956087) (lf 1958123) (lf 98966247473176)) (node (lf 1351717) (lf 8486430125394151096454) (lf 991287) (lf 15033720928))) (node (node (node (lf 13356032135) (lf 16107724912) (lf 13356032135) (lf 13356032135)) (lf 8781505959783715618958) (lf 132506252353681) (lf 3211529)) (node (lf 46732801122323) (lf 1116994424494424216) (lf 9298167940976811344076) (lf 3178861)) (node (lf 86322065875085) (lf 1144019871287689390) (lf 139104127393965) (lf 10469269532)) (node (lf 56628003282983) (lf 114362699792520) (lf 16980599003) (lf 13087604776))) (node (node (node (lf 92918464454789) (lf 123159530176596) (lf 92918464454789) (lf 92918464454789)) (lf 97318390276241) (lf 186922681532436) (lf 3195179)) (node (lf 117108525703317) (lf 35738221977629) (lf 17181712604) (lf 3187075)) (node (lf 105014031999119) (lf 1614019) (lf 8855513644349823500462) (lf 10603487262)) (node (lf 10920940892388331913224) (lf 7315529805) (lf 1153060609606910172) (lf 116560312827956)))) (node (node (node (node (lf 1335443) (lf 16107044918) (lf 1335443) (lf 1335443)) (lf 1053944579064430754) (lf 16040730831) (lf 141304358904033)) (node (node (lf 87420906365063) (lf 15772467302) (lf 87420906365063) (lf 87420906365063)) (lf 1387141674136010772) (lf 14832853147) (lf 3440961)) (node (lf 30238650327047) (lf 139100905971869) (lf 62129454243913) (lf 117657408552976)) (node (lf 6510092317) (lf 98531217821735768159698950) (lf 1153054011731607728) (lf 1335350))) (node (node (node (lf 4764803079) (lf 139650862661696) (lf 4764803079) (lf 4764803079)) (lf 7449468967) (lf 132506252353743) (lf 9482761497348356702400)) (node (node (lf 10134659219) (lf 139654889193596) (lf 10134659219) (lf 10134659219)) (lf 106115288703145) (lf 121510733455517) (lf 3391829)) (node (lf 101165338640532) (lf 34638307647519) (lf 68727060930637) (lf 13087473688)) (node (lf 99517413531813) (lf 12101532530700077023300) (lf 843863) (lf 16107044899))) (node (node (node (lf 40133852209157) (lf 16913031292) (lf 40133852209157) (lf 40133852209157)) (lf 35737416605737) (lf 14430150867) (lf 3408153)) (node (lf 46732801155093) (lf 12819341499) (lf 9298167940976408625308) (lf 3342703)) (node (lf 121508719730843) (lf 106115691421881) (lf 62129856897071) (lf 10469425180)) (node (lf 127005338443943) (lf 12175328519692063703106) (lf 16846119099) (lf 123156577386536))) (node (node (node (lf 110512261111941) (lf 136353669906516) (lf 110512261111941) (lf 110512261111941)) (lf 132503030833297) (lf 120960574963908) (lf 3326251)) (node (lf 99516339626117) (lf 68723570810925) (lf 1892579) (lf 3416479)) (node (lf 104464276209806) (lf 1613893) (lf 62129722695761) (lf 10603642910)) (node (lf 101716168335497) (lf 14832771277) (lf 1153060608667254972) (lf 12080472116)))) (node (node (node (node (lf 2483101701) (lf 12885450816) (lf 2483101701) (lf 2483101701)) (lf 11879686309) (lf 16040714383) (lf 141304224751841)) (node (node (lf 96217938911367) (lf 139653412798566) (lf 96217938911367) (lf 96217938911367)) (lf 101716973740181) (lf 1810525) (lf 3342663)) (node (lf 87421443301511) (lf 9298023808194401697948) (lf 57731273269289) (lf 136349106503696)) (node (lf 6510092305) (lf 127008023060679) (lf 2056371) (lf 1597603))) (node (node (node (lf 10134560903) (lf 14362001475) (lf 10134560903) (lf 10134560903)) (lf 11879702671) (lf 132505178579145) (lf 3326211)) (node (lf 10403111059) (lf 136901614280873) (lf 123709890928797) (lf 3539285)) (node (lf 102815008792731) (lf 106115691405471) (lf 16175177933) (lf 123155503644696)) (node (lf 11342749829) (lf 12101532530700077006856) (lf 25233924200) (lf 16912449571))) (node (node (node (lf 79790579942186610048679940) (lf 117661166649416) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 62126769446929) (lf 14430134419) (lf 3293473)) (node (lf 86321931657363) (lf 12819325083) (lf 53332689936415) (lf 3482023)) (node (lf 990895282651873428) (lf 141300197695665) (lf 132507192058031) (lf 116558702215196)) (node (lf 8486285992611741450374) (lf 1925325) (lf 208915598770236) (lf 136350717116456))) (node (node (node (lf 110512261243017) (lf 126458199326806) (lf 110512261243017) (lf 110512261243017)) (lf 132504104607889) (lf 120960574849172) (lf 3473717)) (node (lf 6641530511650192507012) (lf 139101174472891) (lf 15839543460) (lf 3383707)) (node (lf 6509813789) (lf 13758963909) (lf 13577312605488242360368) (lf 116558836432926)) (node (lf 792726454291169416) (lf 15906480325) (lf 140754603163886) (lf 138550545711156))))) (node (node (node (node (node (lf 1106053) (lf 13422362678) (lf 1106053) (lf 1106053)) (lf 1433773) (lf 1695823) (lf 141304359002361)) (node (node (lf 95117487743109) (lf 139652339056726) (lf 95117487743109) (lf 95117487743109)) (lf 12550824083) (lf 14430126230) (lf 3473719)) (node (lf 30238247673875) (lf 106115557138589) (lf 127008828350631) (lf 10939924496)) (node (lf 6509813777) (lf 14295867589) (lf 141303419363537) (lf 136350046027806))) (node (node (node (lf 11074117765) (lf 123158187999296) (lf 11074117765) (lf 11074117765)) (lf 11611185293) (lf 62128917192777) (lf 141303956250849)) (node (node (lf 1187857) (lf 17046683755) (lf 1187857) (lf 1187857)) (lf 846777897163571364) (lf 68725987057693) (lf 3490121)) (node (lf 711652314142883974) (lf 35738356244511) (lf 893035) (lf 10200834072)) (node (lf 1368227) (lf 127007486173319) (lf 1040505) (lf 14362001443))) (node (node (node (lf 13355835527) (lf 15436636262) (lf 13355835527) (lf 13355835527)) (lf 12819226767) (lf 132506252353737) (lf 3514795)) (node (lf 1220629) (lf 136901614182553) (lf 121510330736797) (lf 3408225)) (node (lf 981886983818403986) (lf 140200551866527) (lf 16980484301) (lf 138548666662936)) (node (lf 6641602578041397330052) (lf 936859236700815496) (lf 17181909176) (lf 11274731560))) (node (node (node (lf 110511187370119) (lf 138551887888456) (lf 110511187370119) (lf 110511187370119)) (lf 132504104607919) (lf 186923151433796) (lf 3506473)) (node (lf 117110136283283) (lf 1548349) (lf 141302345474257) (lf 3473785)) (node (lf 6375596055) (lf 1153027620096901296) (lf 131407143362735) (lf 136349911810076)) (node (lf 10920940892388331929636) (lf 1053962173398220994) (lf 141304224768221) (lf 12080144436)))) (node (node (node (node (lf 1204359) (lf 15435874358) (lf 1204359) (lf 1204359)) (lf 1532079) (lf 7449862223) (lf 141304358969585)) (node (node (lf 95118293049477) (lf 136354475212896) (lf 95118293049477) (lf 95118293049477)) (lf 169328817643556) (lf 1558297154291458074) (lf 3350935)) (node (lf 30238247673863) (lf 139101174472861) (lf 127008761233574) (lf 9664225296)) (node (lf 6509797401) (lf 7822338331541218279556) (lf 1153054011731837104) (lf 12080021539))) (node (node (node (lf 13221798021) (lf 131954281152576) (lf 13221798021) (lf 13221798021)) (lf 15906218125) (lf 123709085573321) (lf 9482770506747171700960)) (node (node (lf 936845489248256140) (lf 139654083887216) (lf 936845489248256140) (lf 936845489248256140)) (lf 846777897163456660) (lf 139103322218715) (lf 3293515)) (node (lf 101715094462601) (lf 35738356146207) (lf 1925347) (lf 10200989720)) (node (lf 29140078370853) (lf 8486466157489704943750) (lf 1040487) (lf 15435874339))) (node (node (node (lf 7305658333200028598407) (lf 16643981379) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1450033) (lf 8855446076609906966728) (lf 3178773)) (node (lf 29139004497941) (lf 1116998273120665752) (lf 8265136760400524181660) (lf 3342701)) (node (lf 103914386186389) (lf 1581121) (lf 9298240007368015970476) (lf 10940022812)) (node (lf 30239321546759) (lf 114362699776136) (lf 16980598971) (lf 109962437656616))) (node (node (node (lf 110510650499205) (lf 126458065109076) (lf 110510650499205) (lf 110510650499205)) (lf 132503030833321) (lf 1531274456545656852) (lf 3244331)) (node (lf 99516071190661) (lf 68723839311925) (lf 140752589652176) (lf 3219847)) (node (lf 855771350710796430) (lf 1630403) (lf 9372026984762365821102) (lf 10940039198)) (node (lf 101716168335525) (lf 6241755205) (lf 1153060609606910140) (lf 117659824472116)))) (node (node (node (node (lf 1597587) (lf 16643981366) (lf 1597587) (lf 1597587)) (lf 1417261) (lf 14027448463) (lf 141304358904001)) (node (node (lf 113809185431687) (lf 131956831289446) (lf 113809185431687) (lf 113809185431687)) (lf 1387141674136010772) (lf 14698569883) (lf 3473729)) (node (lf 84023517438318590189256710) (lf 139100905906333) (lf 62129454243881) (lf 123154966773776)) (node (lf 4362280977) (lf 118211393167559) (lf 1153054011597390000) (lf 12885426211))) (node (node (node (lf 1543626759) (lf 13422362691) (lf 1543626759) (lf 1543626759)) (lf 91277957943850287122137102) (lf 123709085573265) (lf 3195139)) (node (lf 10403094675) (lf 106115288703129) (lf 139103053766813) (lf 3424597)) (node (lf 101165338640520) (lf 69823216672799) (lf 68727060930605) (lf 109961363914776)) (node (lf 11611218085) (lf 12101424440460528091144) (lf 843831) (lf 16107462768))) (node (node (node (lf 40133852274697) (lf 17046683715) (lf 40133852274697) (lf 40133852274697)) (lf 62125695672361) (lf 14698586323) (lf 3473689)) (node (lf 46732801187861) (lf 12685107379) (lf 53332690034719) (lf 3408241)) (node (lf 121508719730829) (lf 141300197744817) (lf 110621361574202983892762670) (lf 105563585773596)) (node (lf 127004935774343) (lf 1695949) (lf 9372081034554964132026) (lf 126455112319016))) (node (node (node (lf 92919001391241) (lf 138552693194836) (lf 92919001391241) (lf 92919001391241)) (lf 106114751733905) (lf 120960574963860) (lf 3457327)) (node (lf 117108525670533) (lf 68723570810909) (lf 15906660517) (lf 3441021)) (node (lf 104464276177038) (lf 46734412161093) (lf 13577312605488510992464) (lf 105563719991326)) (node (lf 97318121808009) (lf 15906513101) (lf 2089087) (lf 15772057652)))) (node (node (node (node (lf 9463472261) (lf 13087801408) (lf 9463472261) (lf 9463472261)) (lf 12685025453) (lf 1071971074416623758) (lf 141304224751809)) (node (node (lf 113810124955783) (lf 16108052592) (lf 113810124955783) (lf 113810124955783)) (lf 103915996995749) (lf 68725718605909) (lf 3375433)) (node (lf 118208171548823) (lf 9298023808194401632412) (lf 66528037642313) (lf 138548129792016)) (node (lf 10625612833327407104016) (lf 118210990497927) (lf 1859795) (lf 13422362659))) (node (node (node (lf 11208302727) (lf 14362894422) (lf 11208302727) (lf 11208302727)) (lf 16040468655) (lf 114912724066449) (lf 3350935)) (node (lf 12013723795) (lf 136901614280857) (lf 139103322218701) (lf 3359063)) (node (lf 120407194837147) (lf 140200686117051) (lf 16175177901) (lf 126454038577176)) (node (lf 99517413499013) (lf 114912455614661) (lf 2097401) (lf 16912769148))) (node (node (node (lf 84122371432583) (lf 123158724870216) (lf 84122371432583) (lf 84122371432583)) (lf 106114751783081) (lf 14698569875) (lf 3326245)) (node (lf 99516071190675) (lf 16845889723) (lf 105785658228184424664186910) (lf 3539313)) (node (lf 990895282651873420) (lf 869299194305118384) (lf 140203907735759) (lf 117658213859356)) (node (lf 1035923583015338118) (lf 1695939) (lf 208915598639164) (lf 138549740404776))) (node (node (node (lf 6198790635083801870468) (lf 15772336214) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8855301943827497320616) (lf 1761367) (lf 3506485)) (node (lf 7822230218758660702340) (lf 103916399665309) (lf 15168209060) (lf 83572547584016)) (node (lf 2080579601) (lf 112713432342661) (lf 13577312604388730732592) (lf 117658348077086)) (node (lf 828755251310133384) (lf 13758931085) (lf 1153061709118554302) (lf 139650057355316))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x3d40df8311055d 0x8941138158916f 0xcfc1a182149173 0x19c0398018867f) (w 0x136e26d84809177 0x1a0a45ec0d50521 0x1bd437946838dfa 0x230612580a2917f)) (q (w 0x17b2461c59b0bf9 0x231e2e688c58a76 0x56c0b082d90291 0xb407280189193) (w 0x17b2465c47508ee 0x47c24348cd8b96 0x4ec0718158919f 0x46408e801891a3))) (q (q (w 0x23561cb848a91a7 0x235e07d838308f1 0x15dc2ed88bf0dad 0x236e067829091b3) (w 0x1f22086c10d09b5 0x233226dc831058e 0x187441348cd8c0e 0x18ac41948dd8c3e)) (q (w 0x85246ec8dd1122 0x17c21a0c33d0682 0x172246fc5cb0c1a 0x1bd434945c9857e) (w 0x238e16284da91c3 0x239630986071065 0x239445a861f1069 0x1aae37786aa91cb)))) (q (q (q (w 0x136c47182c10fb9 0x238e30c84ec89b7 0x16fa473c5330af5 0x1b9433d48e98c0e) (w 0x23b6377866c91d7 0x13a477c455090d 0xd1430048f1873e 0x22cc306883091e7)) (q (w 0x17fa47ac8e51162 0x1bd435a48f78ab2 0x200416087c691f3 0xe7428748fb8e5e) (w 0x1b2636586c891fb 0xa4a47fc8e10cf1 0x240e32089018cf2 0x1d12482c39d0911))) (q (q (w 0x136c39587310586 0x241e37286b689b7 0x11d2484c6f90bbd 0x172c2f7490b86f6) (w 0x243e1cf848a921b 0x85208bc651022d 0xdec23e465184d6 0x244e29d85f49223)) (q (w 0xf5433986c50d5d 0xa1415446af840a 0x245e0738018922b 0x19d248cc39f0031) (w 0x11da33ac2050c7e 0xd140bb491b88aa 0x247e2e78214923b 0xf9a490c4c908ed))))) (q (q (q (q (w 0x1f1a491c4b5098e 0xf32492c7e30576 0x852493c3cb07e6 0x1bd433c4929843a) (w 0x1eec42880189257 0x24b6365867e90a3 0x1702497c6cb0d75 0xdbc48c49318c0e)) (q (w 0x24ce13c82029233 0x1f82371c6e50dc5 0x173424d4935858e 0x24e629d858e926f) (w 0x223a339c6730409 0x126a49dc7d5058e 0x620a0c45f0282 0x4e249ec1210236))) (q (q (w 0x1de400c493f81d6 0x47c090811b0ede 0x20fc469877e8edf 0xd9a3b7c76f0f52) (w 0x83c1444779861e 0x69c16182b903b6 0xb401584fe9283 0x251647586f69287)) (q (w 0x25262ef89478522 0x252e06784a705ee 0x177a465c9231195 0x253614b8923928a) (w 0xab248bc0fb122d 0xfd418f83cf0046 0x641bd847d098a 0x168c22b845907ce)))) (q (q (q (w 0xa1424985a4929f 0xe0c1bd801907ce 0x245c4a7847908ee 0xdec07b847c929f) (w 0x11641f38019098e 0x24424a8c8cb08ae 0x115c1f38911898e 0xf3c1fa847c92a7)) (q (w 0x11641f388bb06f6 0xe0423c437b88ae 0xdee1b7837b1177 0xdec07880e10031) (w 0x23fc148437b86de 0x1d7c0bd877e92ab 0x6405b80dd02de 0xb14412812d1286))) (q (q (w 0xb1c0ed82410486 0x1e40994943834e 0x6740c487150ede 0x25662d9888692af) (w 0x6b44adc53309f9 0x257e04280a892bb 0x5da4b0c079026d 0x1c543bf80b1025e)) (q (w 0x11e24b1c19d0312 0x124c2694965871a 0x11e423b88cb0712 0x24f414485a50713) (w 0x25924b3c12d0236 0xdbc091801901f6 0x166c302496988aa 0xfdc27d496b919e)))))) (q (q (q (q (q (w 0x24f24b6c44f07e6 0xe2622a812d0712 0x25be39782bf0fc5 0x11dc14485e70b49) (w 0x1154477812d0236 0x79c4ae857e92e3 0x90411c835e92e7 0x3a406e801892eb)) (q (w 0x208c309887892ef 0x25ee0ca872292f3 0x11540d387411196 0x25f62dd85c509b6) (w 0x1982470c8e10de5 0x4e24bfc6790dea 0xff42a7498181d2 0x16942f384769307))) (q (q (w 0x69c1cc837a930b 0x1bb4335437b809a 0x36e06d82050c9e 0x6b4327c38109fd) (w 0x26262ea85a4930f 0x253c46580f912a5 0x253e0ed8207041e 0xbdc2538923051d)) (q (w 0x261e396898712a7 0x181c4c5c5b30e91 0x261e4c38747131b 0x69c15c82bd129d) (w 0x261c397494f8b8a 0x16c43a449878b7e 0x1c8c4a78986931f 0x69c1b7839912a2)))) (q (q (q (w 0x261e3a08507009a 0x251a4c8c5b90e5d 0x264e23b85df018e 0x121c01680b50031) (w 0x1154249847508ee 0x250405f8486932b 0x26542d289418592 0x11544be83e703c2)) (q (w 0xdbc4c8873b0746 0x1d04283804d034e 0x11544a049978b8a 0x184c10785d69283) (w 0xb240ed898d1333 0x7844a085a50e5e 0xf6c1d5897d08aa 0x69c1b7899707ae))) (q (q (w 0x261c3a08507009a 0x76a4bec5c50b7e 0x26360d382c91332 0x109c12c852312e5) (w 0x265e0c4872492e7 0x1b424c8c9910e75 0x1cba355c3d50d56 0x115446546d18b66)) (q (w 0x1340d3836f0756 0x1b4636887489333 0x191433186db12e5 0x191634a86970c86) (w 0x9640f381ad09f9 0xa8c23c49738a46 0x15fc1da895b06ea 0x190c32386d90d4e))))) (q (q (q (q (w 0x166c4b986630cce 0xe441eb854f0c0a 0x148c12c84270e82 0x26644bd46478e86) (w 0x724303860f0c8e 0x1cc42df87370e82 0x904103872b0572 0x69c2e282bd03b6)) (q (w 0xa2c4b7898b009a 0x141c28485c512fa 0x1b943514647930e 0x25ee2e585fc92e7) (w 0x13ec27f82290a9d 0x88c114820292fb 0xc4c10a49878a9e 0x198e37286629337))) (q (q (w 0xc044cd499d8db2 0x267e29985dc9337 0x177a4d0c59d0c09 0x25f24d1c6410de6) (w 0xbbc14749a5871a 0x2b40ce86fe934f 0xbc27e854f0446 0x25f41c78029004a)) (q (w 0x1bd435049a98e82 0x26a439849ab8d6a 0x16c43a486130c1e 0x263a4d4c3b106de) (w 0x106c20989a90c0e 0xdbc23f83ab07ae 0xec43238507009a 0x26a611184fc931f)))) (q (q (q (w 0x126a4d6c6070da1 0x13ea4d7c13f096e 0x151c27e49b18a8e 0xa1c2e785a49367) (w 0x6dc00c8215136b 0x151c27d84fd0716 0x26e60e082a6936f 0xc0e18183170429)) (q (w 0x5dc0b882dd0699 0x18f631f863c862f 0x13fc111858b1305 0xaf40dd84fd0406) (w 0xa242e885a48b17 0x153c161820b0c62 0x183c4c5463f930e 0xe3c004863e9307))) (q (q (w 0x162c1f3897d08b6 0x26ee0f785c48c7f 0x18fc1fe89bd89fe 0x26fe0d384e306de) (w 0x260c4df89bb09f9 0x26ee1d8872f0e82 0x119a4e0c95b0bb5 0x1a844e1c6410d6a)) (q (w 0xe444dd8051076e 0x26ee39c87470946 0x26ee4dd83751379 0x26ec21389830e85) (w 0x1cec1d185070e5e 0x69c0ed49838c8e 0x1b424dec04d1377 0x840b049c58c1e))))))) (q (q (q (q (q (q (w 0x2a4057801907ea 0x1bfc392808d11a2 0x6740c4872d0e46 0xd4c17382ef05e6) (w 0x14435083ba91a3 0x23437980a90c82 0xd4437f87230bbe 0xf9c468819d032a)) (q (w 0x18c432286050ba2 0xe441b7834f04b2 0x109c3a3874109c6 0x262a1a8c7430a46) (w 0x1cbc1a887310c26 0x69c12182410472 0x141c284804d0392 0x1d1c251873b0746))) (q (q (w 0x1cac4e286470e72 0x76c4c789ad1306 0x26b44c1804d034e 0xe744c84351931e) (w 0x24521a8c3510e6e 0x125c2d2464581c6 0x23462d9896e8c8f 0x13fa48ac5cd0b49)) (q (w 0x6b4149498386ea 0x262e320867909fe 0x1fba1a8c3510b7d 0x176a3f7c7e30b72) (w 0x263e35b86430dee 0x26b6299899188d6 0x20024e2c2e706c5 0x272641289c78b72)))) (q (q (q (w 0x16324e5c0d508d5 0x20224e6c5950446 0x7cc0ed49cf8b72 0x174c10a49d18472) (w 0x27562d9880a93a7 0x40c08881770ee9 0x192c35f810d0902 0x16c29183bb0d3e)) (q (w 0x206a086c391084e 0x1364086464b8b72 0x1a7e2d98814821b 0x1a9a4ebc5370bb9) (w 0x276e33389d98d96 0x148c21381eb0776 0x16cc40449dd84b2 0x196e324865a93bf))) (q (q (w 0xd024f0c9df10f1 0x278e1b383650616 0x1f8c4f2c5b30ffd 0x27a648386f693cf) (w 0x14cc1ba85db08d2 0x22f24f5c4fd09fe 0x27be17789ed9246 0x18e631d86390009)) (q (w 0x128c31dc2ef1291 0x11a44d583b693e3 0x27d62d987c693e7 0x5ca4fbc5330bb5) (w 0x16e444349f9827a 0x201a4fec81b13f7 0x116c4c449ff8b66 0x280e01781c69403))))) (q (q (q (q (w 0x176a502c19b06a1 0x192433443f187e2 0x281e14280188cd3 0xeea504c1d50429) (w 0x16c505c4270a46 0x283e09e815e941b 0xa4a4e5c9cb0fc5 0x16cc4e54a1181aa)) (q (w 0x176c37b86430d6e 0x1ade25184fb0a66 0x2ca324c6490d01 0xffc38587c704ee) (w 0x664028805b07e6 0x109c01789f3071e 0x18a406a881513d6 0x16cc40087e3100e))) (q (q (w 0xe441b786b706ea 0x27ca340c4a308c6 0x141c34046b7884e 0x28142df8351073a) (w 0x177c17389748d03 0x71450349758dee 0x20524e5c2af0552 0xe4402d85b31416)) (q (w 0x190c35189f50c52 0x76c15c84a312ea 0xe3a321c04d034e 0x13f427f802507fa) (w 0x76a2c5c1bb0b16 0x16942eb8975841e 0xe3c22e828507b6 0x13ec27e802f0032)))) (q (q (q (w 0x284e02681a706de 0x1c3412182390159 0x94014864303b6 0xedc1c784210852) (w 0xe441b7837507fa 0x784231804d034e 0x1bcc32086a100b6 0xede25185330bb6)) (q (w 0x18a4321c5b31001 0x83c2eb83db12fa 0x17dc2ec81a703b6 0x6422e82850b4a) (w 0x28560d384ff038a 0x18a441083b70f91 0xff40ed82070a9e 0xdbc295858b142a))) (q (q (w 0xd44283804d034e 0x16fc2ec839d08c6 0x284a1dbc681140a 0xbc0dd838f07ba) (w 0x1a041db84fb09fa 0x118c283836f0bee 0x1c321dbc5d9073a 0x2b40cd86818332)) (q (w 0x85450ac2430472 0x169450985d30c26 0xa141ee83f307fe 0x641c7808308ba) (w 0x13f401781bb0382 0x1340d3836f09f6 0x100c1fb8a1487bb 0x183c2e9854f042a)))))) (q (q (q (q (q (w 0x284e29581a70c26 0x18a450ac19b1069 0x1f8402d8a0b115e 0x19043508a1310d2) (w 0xa142d285db0de6 0x71400c808308ba 0x69c1c8836f0382 0x284e29985d9009a)) (q (w 0x153c314860f1429 0x13fc1fe81db040e 0xf74295858b1426 0x176402681a706de) (w 0x1a841ba898a87bb 0x18a44578a0b0d6e 0x16c06a89f1106a 0x128c43487e10ffe))) (q (q (w 0x1ade06a89008b17 0x16c3f289dd0ff1 0x260e0d689829203 0x35435a86b708d2) (w 0x282c0cd882e8d6f 0x240435b86410d42 0x1f1235bc4a300b6 0x2082480c7c913de)) (q (w 0x1adc3f58a1393de 0x162c309860f1202 0x1444df458b8946 0x13f427f837513e6) (w 0x169235bc4630722 0x85422e85d3050e 0x24060de81b70032 0x18c441784270d6e)))) (q (q (q (w 0x1340d384e306de 0x183c41a46b7905a 0x35450989ef0d6e 0x11aa35bc4a30bb2) (w 0x1f9235ac6410d6a 0x7242c586b70336 0xb0c2e246b78722 0x162c0ea86b7137f)) (q (w 0x7241c883b707ba 0xe7423183510a0e 0xede2df84a30746 0x8121eec4270769) (w 0x1ab41ea458b8cde 0x1ab617c82148cdf 0xbfe18882ff0429 0xabc15481b9140d))) (q (q (w 0x1b6e36e86da8d6f 0x27ce303860f1159 0x27cc45a861b115d 0x174409f849a940f) (w 0x285602d89dc9427 0x18fa50bc54b09f9 0x7d427e84ff07fa 0x18fa50cc1a703de)) (q (w 0x13fc1fe838f004a 0x28642e2463f89fa 0x16fc0cd88e49433 0x1aa433481e89437) (w 0x20bc02d85231416 0x195250ec8210f92 0x285434f49039206 0xe440d68a1d13fe))))) (q (q (q (q (w 0x7bc1db8a1b13ea 0xe742df861f0c36 0x20a4fac3510392 0x27d42e240838046) (w 0x287e16185c093eb 0x186c34f4a218c3e 0x1a9636e86a48d3f 0x852060c0c10511)) (q (w 0x152424d85a505c2 0x13f41f385e90bca 0x16cc40949b7936e 0x13f429589b69447) (w 0x26cc1f349b786de 0x26dc22d85b31026 0x141c02681a706de 0x286c4fa81d50746))) (q (q (w 0x26de2df8351076e 0x1f1a4fac08502c1 0x17ca512c801142a 0x16cc5124a278a92) (w 0xedc50d81c90722 0x16fa4dbc9b706a2 0x26de4db8a298c3e 0x286a515c54909f9)) (q (w 0xe741a883b713fe 0xdd423649b7936e 0x66c0c7875688db 0x286c34f85be93ff) (w 0x1a7e1a889b7076e 0x20624dbc8f90ca9 0x286e50d8a2d8b66 0x286a517c13b02e5)))) (q (q (q (w 0xede1a883b70d3e 0x1a7e44285b91031 0x274a332c6dd0cc9 0x26dc23549d38a62) (w 0x192c30989c69437 0x2842518c5b10336 0x184c4ac4a338342 0x28d615e85c492b3)) (q (w 0x256451bc19b1049 0xedc2df8a311016 0x16c44ea43b786a2 0x28c62d8881a92b3) (w 0x274251cc5cb0bfd 0x16c440549d1834e 0x28f62d988789477 0xedc2df860713c1))) (q (q (w 0xa2410983e6947f 0xfec05f84b30427 0x261623c898508ee 0x131425982130b49) (w 0x6401684750bce 0x11542438985016a 0x1340d3836f0746 0x285442e42138a0e)) (q (w 0x179e41288810fa6 0x84c40549858b62 0x16fc51f85b10b66 0x290e2d888249483) (w 0x28fc40d821313f5 0x84e2df8a410c0e 0x75415e899b0d6d 0xe644a746b7834e)))))))) (q (q (q (q (q (q (q (w 0x1f8450a8869129f 0x239450388a90d6e 0x176428381c90722 0x69c02689170c0e) (w 0xdbc4a74a4186de 0xf9a4a7c507009a 0x11e423b83fb0966 0x29161b783ab08aa)) (q (w 0x7241c881e11309 0x187c4a78a450746 0x69c02689170c36 0x28fc1098a4106de) (w 0x76a523c3510b7e 0x69c0f08a470422 0xe8c4c24a47809a 0xe443ec894f148a))) (q (q (w 0x69c02689170392 0x288c35b498586de 0x245c5208a47130a 0x187c30d8a3f0426) (w 0x1340d3836f0b7e 0x71400c421386a2 0x1ade1b785a508b2 0x1f824c2c5b90fa5)) (q (w 0x124c3028a3f8b66 0x11dc23c83fb07ce 0x14241b783a308aa 0x1f1c12089850fb2) (w 0x69c026891703b6 0x1dea3ecca3506de 0x5d43408785142a 0x55c0aa8183015e)))) (q (q (q (w 0x175c301860f08ee 0x14240e483910b36 0x104c1f0821306a2 0x55e026836f0756) (w 0x64520c38d09fd 0x55c2d28459148b 0xae414c82a1063e 0x84c0d389170a0e)) (q (w 0x90c10782070fb2 0x253c1b782390482 0x29120abc04d0422 0x245c1558a45850a) (w 0xa7c35b4a4786de 0x1342838157148e 0x16e42f3429f834e 0xa7c2eb86130c1e))) (q (q (w 0x7241c881570b82 0x83c1098a3506a2 0x253c1b783ab07c2 0x206a0abc04d0422) (w 0xe445128613021a 0x66c400410d9016 0x43440a8629053f 0x7240ab88070b7e)) (q (w 0x90c3ec8a3506a2 0x436108894f0482 0x232c2e282b9063d 0xdbc08683a308aa) (w 0x81c109804d034e 0x49a086c211041e 0x124c2d2828512d2 0x11e424383fb07ce))))) (q (q (q (q (w 0x141c1d1845508ee 0xdbc0d3804d122e 0xa6c52241578422 0x16440cd8a1c863f) (w 0x6422c847909f2 0xc7c15681ad038a 0x14240e483911396 0x69c48b83510a0e)) (q (w 0x104c0868239146a 0x253c1b781570756 0xd7a0abc04d0422 0x8e408681570572) (w 0x69c51a81db0482 0x183c4f0410d809a 0x183c51e415790e6 0x179e2d98978863f))) (q (q (w 0x43440485bf140a 0xedc4e7410d876e 0x28544ef89788d6f 0x7240ab885b0722) (w 0x21ac1ce85bf06a2 0x28620abc3b70d6e 0xc7c43884e306de 0x23b4361431f9012)) (q (w 0xc7c3e847d9840a 0x21ac1ce83a302ae 0xedc28385bf0d6e 0x26544c641578426) (w 0x200416189410b4a 0x69c1b785b31026 0x17140cd8455009a 0x43410983510a0e)))) (q (q (q (w 0x25742ee421382ae 0x4ec0ae431f851e 0xdbc4a883aa876f 0x256235bc04d034e) (w 0x22c05742138426 0x1adc1ce899890b7 0x206c309829e8d6f 0xc7a465c21306a2)) (q (w 0x1a4c32086790de6 0x19064968290863f 0x20941d186b713fd 0xd44502882d0b72) (w 0x27ea476c8cb02ae 0x245e3b586b70746 0x22a40ab83511296 0x23b41a7861311ca))) (q (q (w 0x2ba109c2131196 0xe3423e48cb84ea 0x24b61c083ce91db 0x18124a0c38108e9) (w 0x274c10a894f868e 0x43410987ee92a3 0x1d4a4aec5bf0746 0x84c3fb86b7031e)) (q (w 0x25742df810d06a2 0x19fc148410d82ae 0x1ff430389e482af 0x17142df896f057e) (w 0x2aa109c10d0252 0x11842d2435180d6 0x1fde02c89dc8d6f 0x151c4d98a0309f5)))))) (q (q (q (q (q (w 0x71c1c784fe92bb 0x17342d282890012 0x113a4b4c95d07ce 0x263605880a907f2) (w 0x25744b4845b07cd 0x81c107821112e2 0x17142df82c703b6 0x1341b781a70746)) (q (w 0x84c145810d0a0e 0x27f24acc9590427 0x84c4ac85bf0c0e 0x1c54039895e8427) (w 0x6540ce89570ebe 0xe74283836f1286 0xb1c0ed89d10486 0x4342e2804d034e))) (q (q (w 0x16fc30389fd0b62 0x27f45218213073a 0x17142df82c50c0e 0x84e0868213073a) (w 0x1fdc028898d0e3d 0x76c3ef824313ba 0x219c2e282c713a2 0x69c0e4839d0746)) (q (w 0x281c271804d0722 0x28b447288b50c1e 0x16924a1c213021a 0x1a7a4acc1470186) (w 0x84e2df82131286 0x250e17b80d71291 0x1dd24aec0c708d5 0x175c4ac495f8b66)))) (q (q (q (w 0x256424c864692b3 0x90c12081768c8f 0x171416381db12be 0x17124acc04d034e) (w 0x25c60ed8969858e 0x256408649958422 0x11f424e85da92b3 0x234c37e838d0de2)) (q (w 0x1364240895f0d7e 0x40c1b78391034e 0x104c2c8853313aa 0x1344e8836f0756) (w 0x11544b34481825a 0x83c1bd84810746 0xb1c16281db0c62 0x1341b781a70b8a))) (q (q (w 0x43427185090a0e 0x256414582130bb2 0x4fc2eb86b68903 0x4640ba82890c8e) (w 0x90c120895f023e 0x69c16381db041e 0x169226cc28b0bb2 0x1712323c2e305c2)) (q (w 0x1341b7848109b2 0x2564109810d0a0e 0x43402681a7132a 0x16cc0c488008903) (w 0x43424085c5058a 0x136608f81768903 0x904121881b13f6 0x76c41a81890f12))))) (q (q (q (q (w 0x1340d382c7058a 0x1aea240c481021a 0x12042e246418c82 0x184c0c489c68903) (w 0x62441246b78902 0x1ade24086130d6e 0x27440ed82430151 0x1e40428139058e)) (q (w 0x1d7c0d3885d12ae 0x1aee0ce8715032a 0xe3c1a8c08506a1 0xf5c209841b12fa) (w 0x25dc35d83b10756 0x6540ce875f0e2a 0xdbc0d3887f104a 0x1aee23185d9009a))) (q (q (w 0x87c35fc2d90635 0x1bc6057816102b6 0x13ea4abc1a712e9 0xe3c378808b0a9e) (w 0x17640d3897706a2 0x118c309860f0516 0x27743a846f18762 0x25424acc05100ee)) (q (w 0x2c405582390442 0x724378874b12b2 0x253a110c195034e 0x16e438546f18ba6) (w 0x106c2668221129f 0xf8c1eb83e10826 0xdbc1c883b10756 0x118c2ec84e3009a)))) (q (q (q (w 0x67430786130d76 0xb1c03e81388443 0x253e0ce894e87c7 0x10fc1f385d10c09) (w 0x8e412182410162 0x76a03cc0790422 0x69c4bb83e387c6 0xf8a4a8c04d06de)) (q (w 0x190423543e3834e 0xe6403c83e3018e 0x434284804d06de 0x5c21f1c2130946) (w 0xd4400c88d30276 0x1d6c320c4130836 0x253c1f183ab0ef6 0x1341b781a70442))) (q (q (w 0x184c35b86bb0a12 0x141c08684810c1e 0x8860ca821305de 0x25421f1c36f0c81) (w 0x1c6c1f183ab00f2 0x67411087650f0a 0x1341b781a7032a 0x1204307810d0a12)) (q (w 0x271c35d40798d6e 0x1e4283810d0426 0x1e6240860f0c26 0x88624086131391) (w 0x277438580510161 0xeac40384130fee 0x76c3e3824306f6 0x274440488151026))))))) (q (q (q (q (q (q (w 0x7242dc85c5058e 0x1341b78391034e 0x1e4240860f021a 0x104c4b143e38442) (w 0x90c120837b0756 0x171416389d103b6 0x69c1f1886b10fe 0x1e4086804d06de)) (q (w 0x6243be40798442 0x9044b8422192d6 0x1340d3822106f7 0xf8e0c487748443) (w 0xb1c0ed824112d6 0x562320c1a70b8a 0xacc195874b0122 0x1bcc0a486f50d0a))) (q (q (w 0xf9c081811b127a 0x166c2e884870bbe 0x90418d896b0c0a 0x255c0ed82070422) (w 0x17640d381c9058e 0x25244a180c70b8a 0x128c177828b0c82 0x23bc1c486048c83)) (q (w 0xb1c0ed82110482 0x1341b781a70b8a 0x84c2ec84e30a12 0x25e2108c3a3021a) (w 0x562110c5f70442 0x1d5c10380910636 0x24f44a181db0292 0xf9c163812d0236)))) (q (q (q (w 0x17442e985c5090e 0x69c4b586050b36 0xdec416828b0bb2 0x128c30981a70c82) (w 0x1e41d182110442 0x1424026836f0902 0x171203cc213021a 0x6243b94211857e)) (q (w 0xb1c0ed824112d6 0x69c30987e50b8a 0x4a446842138422 0x84c10885c50ffe) (w 0x1e40868509009a 0x1ab203cc0790fde 0x7141554213860a 0x43410880788443))) (q (q (w 0xc74105832080f3 0x1e603c85be821b 0x203418ec5b910f5 0xdee24e84ee8643) (w 0x27ea1c4c9470bb9 0xb242e24481873a 0x1ab6094828b0c83 0x13fc011854b038d)) (q (w 0x10ec1be83cf09f6 0x224c31586ac8d6f 0x21e2356c5bf00f2 0xa4445e80cf122e) (w 0x18ac41a82ef1152 0x1e4449861d116a 0x177235dc81b0b7e 0x1aec33d86e50dee))))) (q (q (q (q (w 0x141c2e281ef12b6 0x22d4315883505de 0x16fc03c88930c3a 0x13643c4467b8d5a) (w 0x136640d83530656 0x13fc356c3fd09f9 0x1bd433c828f035a 0x1adc1d584d90d26)) (q (w 0xbbc145836f07ae 0x1f8412c861d116a 0x189c45785c5058e 0x13f226cc62b106a) (w 0x19e62a7897d1406 0x81c121824109b2 0x69c2e282c703b6 0x189c30e88a9009a))) (q (q (w 0x141c33d87490516 0x13662df80791126 0x25f233dc41309d5 0xdd439080af011a) (w 0xeec1dc81970842 0x7ac33386cb0d4e 0x22bc12c88a900b6 0x1aee0c6876a8d6f)) (q (w 0x120443485230d6e 0x1f8412188af0722 0x274415e881b03b6 0x1340d381c90b8a) (w 0x187431588350a0e 0x8443a485bf0c4e 0x1e444984d90ffe 0x13664ce81ea8903)))) (q (q (q (w 0xfdc35bc073079d 0xdf427f84fb038e 0xcac18f83528de7 0x1bcc1d5896b0f02) (w 0x1fc4177867907ae 0x222c026836f034e 0x223412c81e11122 0x76c10382410422)) (q (w 0x141c02681a7101a 0x183c0f086070a12 0x184403c8613104e 0xf3a18fc5bf0902) (w 0x100c05646798046 0x184419040838106 0xc8603c85bf0902 0x25f427f808309f5))) (q (q (w 0x1bce22a84788107 0x108421580830e2d 0x1a9c1dc83bb06ea 0x148c0f586670d96) (w 0xc841ce885f00b6 0x96444585070722 0x90c11c831f0e7a 0x181c309882703b6)) (q (w 0x7840e4860f111a 0x1204308804d034e 0x2032041c0790b7e 0x12ac4a141db8b72) (w 0x183c480863e863f 0x18fe30886071116 0x2664353c18d0ec1 0x1341b781a70c7e)))))) (q (q (q (q (q (w 0x184430988271116 0x20c3ea81d50a0e 0x1844190839d0746 0xc8603c85bf0902) (w 0xc8439e893b0b89 0x120430880790b76 0x177a041c0830b7e 0xc86255846b13d2)) (q (w 0x163a240c2c50b89 0x292283c59507ee 0x16c0f5463f8486 0x84a3fbc5230ee7) (w 0x21ae1b2836104ca 0x11aa468c0d10ea9 0x152419f48d38956 0x172c18485ef06c2))) (q (q (w 0xd9c138833e9203 0x874153491786c2 0x24ee11185ef0b3a 0x58249ec4f50a1d) (w 0x159410a49478116 0x25464d583bc929f 0xaba4abc45b0909 0x8524acc367043a)) (q (w 0x15ba4adc2fb0616 0x89c0b049638832 0x1b9637286d892cf 0xaaa4b5c03f026d) (w 0x25c607781390046 0xa524bac26706c9 0x10ec279429585ee 0x27a42f04977897e)))) (q (q (q (w 0xd9c13983408bc3 0x10d4278497986c2 0x266626084f2932b 0x144a4e3c4b109d9) (w 0x8409a49c98722 0x3ac15749cb826e 0x1a8e37286a2939f 0x16421583bd0afe)) (q (w 0x275611c83648dcb 0x277618282130682 0xd841b382710681 0x99404c824c93bf) (w 0xc1410989dd0682 0x4f417249dd93be 0x8401182ae85cb 0x149428d886093c3))) (q (q (w 0x27f6299850093d3 0x24a2501c53b0bdd 0x10428749298476 0xabc1418928940b) (w 0x11e2494c3670552 0x263c2334a1581e6 0x28662d082a6931f 0x13ca50ec4551429)) (q (w 0x18f40024a2587ee 0x28b602c83bc8c7b 0x28f6457825b0e41 0x1812522c3a10799) (w 0x1a6c34c4a478aa2 0x1a6e22680b28d33 0x170a524c9d30bfd 0x96c4394a4b8c56))))) (q (q (q (q (w 0x1140544a4d8e26 0x8fc4e94a4f807e 0xc3417e821494a3 0x295606b88d294a7) (w 0x1d5252bc4f50a15 0x274a52cc81905e6 0x296e30186010ac2 0x2976292852110c5)) (q (w 0x297e182827306cd 0x17b4530c5990a01 0x8541a3860094c7 0x14ac2f74a6593a6) (w 0xd8415489290b3a 0x107446049298612 0x116022863e9183 0x175a144c1a90511))) (q (q (w 0x14b42b545318a62 0xebe1b783ae8ad7 0xeb22b6c52d0ad9 0xdbc1d543ad86de) (w 0x11861b884608757 0x77a1c7c36d071d 0x69c0ee41df834e 0x15be296856e83bb)) (q (w 0x71a2a7c52b0a9d 0xb8406041c7834a 0xb8629689628183 0xe5229cc5270a71) (w 0x14a42ab439586d6 0x6ce0d081b28aaf 0x292a2ebc2b7127d 0xc4c49d463f8572)))) (q (q (q (w 0x14ae29589869277 0x12372c25b0dc9 0x19ac10240058c6e 0x19ae33682048c6f) (w 0x8da102c6710409 0x1a2c16942378cee 0xf5635883d485a7 0x123a208c6b30821)) (q (w 0x1bf4169448f8d82 0x104637e841085a7 0x8da247c6f5091d 0x1b2c32c42378dba) (w 0x18de37686368cb3 0x19aa002c6ef0009 0x1b4c102466b8dde 0x1976362865c840b))) (q (q (w 0x6232fc68f0cbd 0xdc400c43df87be 0xdb61b6801886e3 0x621b7c36f0031) (w 0xf6400c437386e6 0xf961f2801887b3 0x62336c7cd0031 0x207c00c46719076)) (q (w 0x1a2e42a80188cef 0x62347c8590031 0x20fc00c46b1909a 0x1b0640280188d67) (w 0x62362c8470031 0x210c00c46cb8e6a 0x1b763f480188da7 0x62376c7110031))))))))) (q (q (q (q (q (q (q (q (w 0x5c1f340198eb2 0x1bbe3ce83e6802f 0xf9a006c00d07cd 0x1ecc37740138026) (w 0x3060d480c087cf 0x19b21b9c1ab06e5 0x1e94338466d8f1a 0x19de3cc86768ce3)) (q (w 0x1a3a345c7bf0d15 0x1edc358468f8f86 0x1ace3d486b28d63 0x1b12360c7950d81) (w 0x1ca436546c58f62 0x1b4e3d686d28d97 0x1bb236ec7910db9 0x1d3c00c46ed8e0e))) (q (q (w 0x1b9629186e48033 0x1da2377c60d1201 0x24b237ac2ed05de 0x5c42846fd888e) (w 0x1c1e451800d0026 0x1c4629e84410b19 0x1cd60dd82850555 0xd2a3a7c5590b1d)) (q (w 0x172c4bd86010492 0xcc4195881a8eb3 0x1ece21a84e88f3b 0x143429f81d513a5) (w 0x13d42ac874f0bfe 0x180c10f8a508f9b 0xd141b283610c02 0x1fa61a18364843f)))) (q (q (q (w 0x201611d82470151 0x247a40fc4270779 0x20ee2fa85f10446 0x79a41fc5cb0c01) (w 0x852421c1ad0392 0x18e2423c27104ca 0x166c2444107820e 0xb9614182e4909b)) (q (w 0x21560d181a103cd 0x21662e6845b135d 0xa1422e81230189 0x1c72480c0e30276) (w 0x247e3dd88a3108e 0x1c2c4098795108d 0x206c1a28774927f 0x261e04a836c92c7))) (q (q (w 0x26be3068345107d 0x17c2528c39b078d 0x13144854a678802 0x29a607d84769217) (w 0x3400980170ced 0x34009868e94d7 0x1bc0594a6d9152 0xd141b14a6f810a)) (q (w 0x29ce04580a894e3 0x2240594a75812a 0x41e08781068113 0x43e29385dd1149) (w 0x2296091812510a1 0x29c253bc36908cd 0xe742424a798c2e 0x29f6304897a94f7))))) (q (q (q (q (w 0x177a53fc609107d 0x15642ca4a8185d2 0x1824306882e9507 0x20d431188ae950b) (w 0x185c45a4a85950a 0x2a1654288ad1066 0x142a543c5590c05 0x2a2e2ac8a89873a)) (q (w 0xeea546c45508f5 0xbc1b64a8f80b6 0x18142ac86349523 0x27643744a938c02) (w 0x2a5e2ac8510952b 0x2a6622a80f908f5 0x29aa548c1a51521 0xe44245482d905a))) (q (q (w 0xfec2694a6b8206 0x150c4864a9b88f2 0x26c21c80ae953b 0x2a7e00b836e8873) (w 0xd8a1f6c3ed0bb5 0x185c1a28a5b04e6 0x2a8e2ac850c9543 0x5c00680130d65)) (q (w 0x1a3419d46b390fe 0x21fe2cc86048677 0x1232552c4550909 0x173c2f94aa788aa) (w 0x185c19f8a5a9553 0x99c19f8a489557 0x29ea524c61704e6 0x10f43834aad88aa)))) (q (q (q (w 0x173c2f74aaf8862 0x2ace1ba83b89563 0x143255ac0131521 0x183c2ac85fd0b32) (w 0x17f42cc850a956f 0x183c55b855900f2 0x2ae61a48a5a956f 0x29b255dc31105fe)) (q (w 0x16fa536c8a9002e 0x181c4864abd8c1e 0x2b0620c8604957f 0x277443582490425) (w 0x99c10a486b93be 0x69415349dd84e6 0x16741554ac38352 0x12342cf850e958b))) (q (q (w 0x2b262518818958f 0x2a7a565c3a90911 0x1ac254fc397073e 0x2b3644f80170026) (w 0x562567c45511ad 0xe742454ad1827e 0x142c12289ba95a7 0x941e24ad58a1e)) (q (w 0x39c23c4ad7879a 0x2b6e124856c95b3 0x2afa56ec83f12f6 0x10fc1e34a6794ce) (w 0x14c21bfc06f06fe 0x11741b84abf8926 0x2b8604a80a895bf 0xe52571c4150add)))))) (q (q (q (q (q (w 0xe4424243958d3a 0x25404286768d3b 0x20da572c0b10166 0xdae1b58369076a) (w 0x2b9e058801f015d 0x20e28580830a19 0xbbc2ee4ae98bee 0x2bae20c83ac8bbb)) (q (w 0x1342576c0bd0291 0x13c2268c4d507b6 0x91c05144d5885e 0x2562577c17302e2) (w 0x256630c833f060a 0x202494c6251251 0x4d409b8101001e 0x24bc2374af19396))) (q (q (w 0x29262ac8a4888df 0x2812579c5330a05 0x14f42814a05807e 0x2bde47c8a5495eb) (w 0x134122850903b9 0x2be63068a3883bb 0x3a457dc06b0271 0x2bfe30f85c295fb)) (q (w 0x121a580c06706e1 0x47409b4b0388ba 0xcfc1b04b0580be 0x14643eb4b0794be) (w 0xf409c45198f9e 0x28c0bb4b09826a 0x14fc0e084fc8147 0x1f6e28f87da9617)))) (q (q (q (w 0x2c3628580790a19 0x1702587c4f509f9 0x1ac0984b118c1e 0x13d427d4b1381d2) (w 0x2c5e1c0847c962b 0x278a58cc61b0b81 0x237a58dc2fb108e 0x2c3258ec30f0992)) (q (w 0x115423a4b1f89ea 0x277e58d89de9643 0x26e2110c0f50441 0x211c1af49b9860a) (w 0x2c8e22384f09637 0xeb4592c4f50b49 0x11d40168476964f 0x2cae2d988569653))) (q (q (w 0x16cc4014b2d8c0e 0x29de2518a76965f 0xabc15482851521 0x55e23781569663) (w 0x11be301824b02ed 0x13ba599c44709d1 0x16b44274b35889a 0x2ce61cc850a966f)) (q (w 0x15642fe4b3b8ac6 0x2cfe2d68802967b 0x23225a0c455119d 0x2a541dc4b438122) (w 0x2d1e2af8602968b 0x5da5a4c385078d 0x35c1484b4b882e 0x2d3e27a8ad4969b))))) (q (q (q (q (w 0xaba5a8c229038d 0x17ba5a9c1bb056a 0x2d562a485cb061a 0x13c25abc5470be5) (w 0x151c2fa4b59886e 0x170e16285c296b7 0x55a5aec607107d 0x2a6c23b415781ae)) (q (w 0x2d7e1d184849537 0x2d8617182dd0c09 0xb8e17182dd0c01 0x200a5b1c4b908f9) (w 0xa4a5b2c8450b6e 0xd140a44b678c92 0xb8c2cd845b0c02 0x1214025848685c7))) (q (q (w 0x2dae1d2848a96d3 0x11545b44b6d824a 0x2dc617788bc96df 0x12325b9c0490915) (w 0x189c2df4b75824a 0xea45b9850e96ef 0x2dee29d84fc96f3 0x71a5bec0490911)) (q (w 0xa8427e4b7f8a96 0x17f456d86009703 0x2e0e176829095b7 0x2112485c4551215) (w 0xe942464b85920a 0x2e260768920970f 0xbdc1484b8b88aa 0x2e3e21883ce971b)))) (q (q (q (w 0x143a5c8c3a10795 0x2e4e1d084f503ae 0x17d25cac59b16d1 0x10ec2754a25944a) (w 0xa1422e80c4972f 0x11da062c11b01be 0x14ec5584b9988b2 0x2e6e11d85929563)) (q (w 0x153a5b5c12116d5 0x116445d4b9d845e 0x2e8627a84fe973f 0xf125d1c5d10935) (w 0x166c2f64ba58702 0x2e9e1f983f708ea 0x2caa5d4c073078d 0xbc44eb4bab8c22))) (q (q (w 0x275e26084ea85e3 0x2eb659f85bf109d 0x9745d7c42b0af9 0x2ece116854e9763) (w 0x213c4018bab1759 0x116c5b44b3f967e 0x2eb62dc88029757 0x15f25dac9730d29)) (q (w 0x66c4204bb784b2 0x6bc06d4bb9967e 0x29dc0ca83250652 0x23e41a9828f0522) (w 0x1aa435086990c92 0x1f2c12c852306d6 0x1f9c17785c5058e 0x1e6c5dc87330422))))))) (q (q (q (q (q (q (w 0x210400180011092 0x64018837167e 0x2074001c6131655 0x62df88030002) (w 0xe2df80031005 0x22ec09685b71709 0x6bc3ec40db88aa 0x2a040c4832909c2)) (q (w 0x1be41a984e5051e 0x24bc34986c70c92 0x128c53b89c30d7a 0xb2412c80db1072) (w 0x21243cd83d10f96 0x20f442083d306d2 0x176431885f7175a 0xa2c2df8571167e))) (q (q (w 0xc40e82ef1006 0x66c39940018002 0x2104000896901b7 0x6001881d167e) (w 0x1f9a06dc21101b5 0x207442080db0002 0x659f85c50006 0xf3403d8063169d)) (q (w 0x1c3c41b8b65073a 0x4210842d084e 0x2eb441e8b3f1082 0x24f45b98ad48003) (w 0x1ee22e89048007 0x13d406dc39d0005 0x4596885286d7 0x16fa000c5bf1006)))) (q (q (q (w 0x3b448d43d18c36 0x111404680b287a7 0x111615c85c0885b 0x212c2db8ab71089) (w 0x2cfc42088030002 0x2e92000cb2f10ae 0x122a270c3970862 0x157c2ca470f8242)) (q (w 0x1e6e1d684848e67 0x2c823e5c0f31235 0x459b47d98702 0x116c24340019006) (w 0x200e2cf84fa8fcf 0x20de27f8b5109f5 0x3845cf48398b3e 0x14ec30485ec907b))) (q (q (w 0x3cc15548418b96 0x212611381c6908b 0x19c2425c4f51515 0x21c4009800d002e) (w 0xb961a382e490a7 0x9a410a89d305fe 0xea456f426984ea 0x15ba13ac48b090e)) (q (w 0xa0c1534871847e 0x97c32849058376 0x29de01781c68ca3 0x2b7e27e84fb044a) (w 0x14ec48985ed0b32 0x6243814b2b8c36 0x66c4cb4703833a 0x87e30c821e965b))))) (q (q (q (q (w 0x2aa610a83031551 0x2cbe06680d90c79 0x16f259bc4a31385 0x5c3654b3f8a3e) (w 0x1d063a0800d0026 0x2d3e257845b126d 0x4a5a8c2dd028d 0x8525b2c42f0876)) (q (w 0x17b41168b7385aa 0x345664b858be2 0x840fd489f913e 0x4740994acd8056) (w 0x2d465a88170973f 0x178a5d2c54b0a01 0x10742b6421b8436 0x86c1474bad8496))) (q (q (w 0x86e45f892b05ea 0x2ee6103820f0635 0x1e4a4d3c1a1134d 0x2ef63e08bbb8b66) (w 0x1dc3c54bbf8c26 0x1c1612e82590e0a 0x269a5e0c0c70269 0x1e3c3c581e512fe)) (q (w 0x6840d182bf058e 0x1e5c02887051782 0x1ef430787b5177e 0x4cc5dd87c10c0e) (w 0x18445de41e5818e 0x1e4c2dc87a68e0b 0x16e43c9497f823e 0x1c140c487aa9783)))) (q (q (q (w 0x2ef2382c97f0eda 0x1c143cb476d8c1e 0x16cc3e04705977e 0x79638281e492ff) (w 0x1c163dc85ad0f25 0x2c3a3dcc4bb0f95 0x7045154bbd8a76 0x2f1622a88ba9787)) (q (w 0x2a2251cc5591471 0x22fc4e04a8989ea 0x1fdc4ce857c9383 0x15443cf8523084e) (w 0x1e9c0d18b1f06d6 0x1eac2db87af0b72 0x183c3da82590c22 0x184c3cb8a350f16))) (q (q (w 0x68e3c985b30f82 0x16fc0d182110e4d 0x1fde2998b0e8347 0x18125e3c3fd071d) (w 0x184c222484d909a 0x2f2e251846a9793 0x24120d1c1a30e09 0x25d2482c2b505f2)) (q (w 0x2c1c52f8213067e 0x297e20c83aa92eb 0x269e0d189a70f1d 0xf3a583c6130b7d) (w 0x2f3e27d8bcd87ee 0x280a5e8c55915d1 0x7943934bd38c12 0x1e3c0d08a330526)))))) (q (q (q (q (q (w 0x166c23d4a338346 0x2f5e2b08a5297ab 0x16fa5ecc3751629 0x18a450f476d8eda) (w 0x2f7631485c097b7 0x25fa5efc6290b7d 0x25fe3c985bf0c26 0x78409481a30591)) (q (w 0x1eba4bfc5c512fe 0x148c28b879f06d6 0x18440cd87aa8f3f 0xb0c3cb8bbb0f82) (w 0x25fc3c585bf0b8a 0x199433e828e8f5f 0xbb45c4874c92ff 0x6844d382970f7a))) (q (q (w 0x1e9c22a81a30f1e 0x1e7c42a41a19782 0x68433e86650e9b 0x1e5c0f2878b04b2) (w 0x16fc2e28481058e 0x2f043d387af0e4e 0x1d320d0c76d0f6a 0x2f043d381e104b2)) (q (w 0x19f4332876d0f6a 0x1d36251894883cb 0x18443de89f10f55 0x16cc06a87c10c0e) (w 0x171416387930e4e 0x1e8c0d1878f0b7e 0x68e0f2878b0342 0x16fc0d18bbf0f2d)))) (q (q (q (w 0x68451987a28347 0x4e20d0c5bf0346 0x1ea0d1c2c100e2 0x684382407b8236) (w 0x79602881e88343 0x2892382c02f071d 0x3c454d4727897e 0x1e2e2018b9c8edb)) (q (w 0x28e23c7c60d16a9 0x18543d947938c12 0x1e7e13e8a788f2f 0x231a3d1c3f5174d) (w 0x172c53347a78966 0x1ebe30e85be8f57 0x1eaa3d9c61712e9 0x30c17147ab8c0e))) (q (q (w 0xfb625483ec85c7 0x14623dac0171569 0x182c4bd451993d2 0x1f0630a8b348f7b) (w 0x209242ac3fd0be9 0xfec38248c78b72 0x16ac2da889892eb 0x446088812a934f)) (q (w 0x27c6090811b0d1d 0x119a512c45b0919 0x22fc47c84a907e2 0x28ce0778afa87e3) (w 0x28e608d80df0269 0x169c533c5ad1035 0x2ad62fc85a494f3 0x2cd62d585ad1015))))) (q (q (q (q (w 0x220a5aac5650c09 0x2e7640b8b898b72 0x14b44a74ba7966a 0x181c4bd494f8a26) (w 0x2efe26185f29777 0x2dca4ccc4411331 0x56c0ae82470456 0x122a115c17302e2)) (q (w 0x122a5b9c049009a 0x9d25e0c03d0082 0x2f8600a80090246 0x325f1c39d12ad) (w 0x125f2c443086e 0x68431e40058342 0x18e60d086388c7b 0x19d2339c1a10ce5))) (q (q (w 0x6842c546758342 0x18de0d086368b17 0x812335c1a10cd5 0x68435742058342) (w 0x41e0d081068d5f 0x21420d0c1a1165d 0x203a597c0dd01d2 0x1dc0fd4be7963e)) (q (w 0x8a410e859097d3 0x2fb6213857c97d7 0x5c00680130da5 0x18f41ea488b9116) (w 0x1b8e37185bc97df 0x2be242ac3fb10a9 0x16a444e4bd797ae 0x8b40b04bf18b4e)))) (q (q (q (w 0x69c5044bf3845e 0x30c24b81469413 0x4845e08132828f 0x2dcc5e088f097eb) (w 0xeb424548f18242 0x21c0544b7384ea 0xc625fbc06b108e 0x143a18cc207041e)) (q (w 0x2fee0eb8bf98752 0x2ff620083f709d5 0x2fba176c2ed1699 0xb409c437786ee) (w 0x27225a6c38f004a 0x26740f649c98392 0x2fbe5b386ea933b 0x204a382c70509f9))) (q (q (w 0xeaa451c8a30b5a 0x1342854bff8082 0xea45ba4c018a1a 0x22542db88129807) (w 0x225606a812a9027 0x7b2602c5370d5d 0xb41c7497f92fe 0x13f453b84fa980f)) (q (w 0x25ae024896a9813 0x302e0258047062d 0x4cc07480dd06dd 0x303e25189ee981b) (w 0x176a08bc005022d 0x47c2454c11893e 0x305602d81ec9827 0x1b525bec04d16f9)))))))) (q (q (q (q (q (q (q (w 0x12740b046758cea 0x14b457488128dab 0x288c454452d8a5e 0x272c13a452d8a5a) (w 0x11c1d6452f823e 0x22a654a83ba9027 0x1b32511c4bd09d5 0x16c1de46378c6e)) (q (w 0x2a5622484ea8d9b 0x305e2c581cf0c71 0x144a60cc0f711d9 0x11c0b84c1b8752) (w 0x307e32482ec983b 0x228a610c0d90c71 0x10242be452d8a5a 0x182c41f4409881e))) (q (q (w 0x5be09e816e881f 0x228e550830b14b5 0xd9a550c4470789 0xadc611c3090c4a) (w 0x86610c81ec984b 0x295a613c095009d 0x94c2c54c298ab2 0x14ec2814c2b84ae)) (q (w 0xc9c197858a985b 0x30c615b82ae985f 0x2a8a424c0271091 0x15943de4aa389ea) (w 0x30d62a481c69867 0xcfa61bc2590afd 0x14b410a433f8a5a 0xd062968340842b)))) (q (q (q (w 0x278a4d2c52d1349 0x14b418149e38a5a 0xbfe29682fe8607 0x84a4bec52d12f9) (w 0x14b44ad42138a5a 0x1bbe29686ee92b7 0x294a4bcc52d12f1 0x14b44cd4a538a5a)) (q (w 0x29962968a649337 0x245a006c52d0019 0x14b441d49178a5a 0x211e29688469077) (w 0x5a009c52d0025 0x14b455540178a5a 0x2aee2968aba9557 0x21aa4acc52d12b1))) (q (q (w 0x14b44ee486b8a5a 0x1ece29687b293bb 0x2a7a524c52d1491 0x14b458d4a9f8a5a) (w 0x277e29689de9637 0x19425c2c52d1709 0x14b413446518a5a 0x2d962968b6484d3)) (q (w 0x2f92554c52d1551 0x14b41154be58a5a 0x1ed629687b48457 0x28225fbc52d17ed) (w 0x14b45eb4a098a5a 0x2f5e2ac850a8a5b 0x30e600680170d81 0x3400b80130d89))))) (q (q (q (q (w 0xd9c182833e9877 0xcfc1b04c3d86ca 0x30f412f826b0426 0xd9c135833e987b) (w 0x14fc27e4c3f86c2 0x5c3364c41836e 0x19441b2466d801a 0x30fc18682fd067e)) (q (w 0x241432842fd8c1a 0xd2410a4c239846 0x27c5a88176987f 0x15244864b51823a) (w 0x311606a872e9887 0x2140184c478fc6 0x312e17785e29893 0x31360d481a50555))) (q (q (w 0x11ba627c349107d 0xd245aa446f8692 0x31462378a6496ab 0x314e36080911871) (w 0x2a262ac2610151 0x3a43694c578132 0x4f410a4c5981ba 0xc0c0b0815d0116)) (q (w 0x5c009801898b7 0x8942fa4c5d801a 0x2346468872e98bf 0x17c2115c13b0455) (w 0xfdc1e44c619336 0x19b6009866c98c7 0x1daa61cc0131871 0x15542be4c65894a)))) (q (q (q (w 0x8ae08c822a8aab 0x7ea611cac31845 0xdda633c1d300ca 0x54115437786f2) (w 0x31a611482148457 0x295425582f70bc1 0x1d9c06887448bc3 0x140c3c5803081a3)) (q (w 0x31b60db8a2a98d7 0x1c1a637c55d0a19 0x110c3834c718962 0x274c1724c73886e) (w 0x18453a42e5842a 0x273e18a89ce94eb 0x2e9a63ac5490429 0x313c4cd4c7788fe))) (q (q (w 0x4643604c4f855e 0x13f41fe854e98f3 0x313c3ac4c7b89fe 0xabc1808309189a) (w 0x13f40168bc68eb3 0x16e44074bc789fe 0x9b453a45b58b6a 0x301629a8c0494eb)) (q (w 0x313625884c1002d 0x15e260ec04b1839 0x1812205c57f0816 0x18442df45698ad2) (w 0x31f61c7897c989f 0x1ef255ccab914c9 0x13046384c7f8ac6 0x3206141821498e3)))))) (q (q (q (q (q (w 0x2d4e5a98a19178d 0x320e10a8a0918dd 0x205a642c5990b9e 0x1be46254c878b72) (w 0x1be652a84ab125e 0xf2c1e78413075d 0x5dc5d686049913 0x6dc4d481fc9917)) (q (w 0x323621d87069353 0x31e2475c8eb0db1 0x4643474c79823a 0x8e40ef4c8f823a) (w 0x32462d7882883bf 0x16bc4444c93906a 0x12a424f86ae992b 0x18de31b8538992f))) (q (q (w 0x67e0cf865d0ce5 0x205a32ec34713f1 0x192445e46738b66 0x27e652a82f70d7a) (w 0x1c1a52ac95b06cd 0x144a64cc4af097e 0x47433b4c9b8756 0x35c3b54c9d8232)) (q (w 0x20ee11d883a993f 0xc5e2b3841d062d 0xcfa650c4291459 0x328e300878f8f1e) (w 0x2b52652c0591415 0xd041b14a5f94be 0xda61b48376994f 0xd244cd8c4314c9)))) (q (q (q (w 0x2f642334377907e 0x150e2a1833e97b3 0x2152621c09d0429 0xbc53b838f061a) (w 0x13d429d84fb09fa 0x13ec61a84fe9953 0x1e4c2a1858e986b 0x13fa2a1ca490ab2)) (q (w 0x143a3c9c385038a 0x10c42cb4cab8092 0x17344ee837d0f6a 0x27722e6c4fd09f6) (w 0x6ac5bd47b59562 0x29743e749dd834a 0x2ac42cc85cc8f9f 0x2be22e6c53b1406))) (q (q (w 0x2be63c78a530aca 0x2e825bdc5650a19 0x2432656c385037a 0x27743db490d8a8e) (w 0x157452947b78a42 0x6ec5a949dd8b1e 0x28245bd4b53856a 0xdf44d84a09842a)) (q (w 0x15642ad8a6c9363 0x2ce62ad8b3896f7 0x13f2657c007038d 0x30fa10ecc09043a) (w 0x8bc0ac4c3f868e 0x173e2e78c74845f 0x192e2df86070c95 0x30221a6c20b0699))))) (q (q (q (q (w 0x2f9a63ac5ed0b32 0x192a2a9c5510aa6 0x173c2fa464b8b62 0x17d22e7c3030be2) (w 0x17c618182150a9a 0x1c5f3c38f1869 0x152462f8a2a9963 0x276e4ed881e9457)) (q (w 0x132c21f808d0809 0x27d262fc54706fa 0x125c23049f581d2 0x25541a940c38186) (w 0x214224bc32d08c3 0x92c64d495580be 0x23ca04ec0a1013a 0xbfc17240a18c32))) (q (q (w 0x30f615a8c3c85cb 0x150a611c2b51845 0x2c5fb45438c2e 0x2d460078b5097ef) (w 0x301218bc563062d 0x90c04e4c058a4e 0x228e1a288a2813b 0x308a322c3150c89)) (q (w 0xf845a84c238612 0x8ae06e822a96a3 0x442451c6171145 0x147444b411180b6) (w 0xb1c3974c9b8a46 0x192e3258c869967 0x32643c0670799 0x266a65ac43b085e)))) (q (q (q (w 0x110442a858d0aba 0x2c3c27d81c5071e 0x32de29d862109ea 0x155a1d9c3b303d5) (w 0x4fc0b946758cea 0x6540cd87229973 0x15a61a485689977 0x14ec2c7823b0c05)) (q (w 0x172c501899b0ac2 0x1ac0994a038c12 0x13d42b18ae8997b 0x33062db873e997f) (w 0xd2a661c0d70ea9 0xb5618c883f05aa 0x226218cc6731165 0x1f6c3e74cc58b6e))) (q (q (w 0x1edc3c647cf94ba 0xefc1f9838e8f1b 0x192e2d5864a8f6f 0x4c00b800d06e5) (w 0x17a40158b168fb7 0x193c2df84fb186a 0xe445594cc78702 0x332621b84ea9567)) (q (w 0x248607284591241 0x23762ec88dd0b7d 0x11f246fcaf911bd 0x332e1c68a410056) (w 0x1812666c62509d9 0x3dc0b04ccf8ac6 0x26c0bb4cd1810a 0x12bc25f885299a7))))))) (q (q (q (q (q (q (w 0x335e27a864e99ab 0x20ee1b0883b06cd 0x85219dc2050675 0x23ac2bb4cd98476) (w 0x13d40de8a4091d7 0xede07283b699b7 0xdb2515ca2b18e9 0xe1c1f38013002e)) (q (w 0x148c3664c75871a 0x337e0a0801699bb 0x2aa670c54d0429 0x13aa671c029004a) (w 0x10540094ce588a2 0x16cc4064ce787e6 0x294a675c89319d3 0x33b61b283670482))) (q (q (w 0x33be3a482c51069 0x14ec1c088031175 0xb1415f87e49007 0x12cc22b847499e3) (w 0x1e3e3c7883e99e7 0x14b6186833f0a59 0xd2a67ac4570b49 0x11ea67bc2070416)) (q (w 0x34009837101fa 0x151c63a83e7002e 0x6ac5e887b088f7 0x33ee05a80fc99f3) (w 0x2e02088c9030221 0x2c644898b2b0b32 0xdc2481c53b118a 0x145c4304b1987ce)))) (q (q (q (w 0x4aa431cc9b10c6 0x32dc6544b2b818e 0x326e02381769703 0x227217ec2c105f9) (w 0x2b0c3c84ca98b6e 0x816102868c9587 0x140a346c05f0261 0x32de1ba8533035a)) (q (w 0x164516857f03da 0x16b43974a2d84b6 0xd941238a5299fb 0x9dc03b80b106ce) (w 0x2fa43764cff8582 0x2c00881a5034e 0x16bc39f46ed802a 0x34061c083c897d3))) (q (q (w 0x201a681c0950d1d 0x2e0a682c8150a3e 0x3c441c4b83819e 0x342607684769a0f) (w 0xf12509c4571425 0x32685c3cf0082 0x4ca686c431087a 0x17ac56f4d0f940a)) (q (w 0x13e627c82ac95bf 0x344630d86231061 0x1c060ca819d0e01 0x354689c4a31321) (w 0x259622a89649a2b 0x1fd63fa85dd1055 0x295a68bc1030255 0x2b5c1b64d198ab6))))) (q (q (q (q (w 0x34762d988929a37 0x279268fc5b91101 0x6543f24d218c22 0x1fc2691c2bf058a) (w 0x1d4c4b78d231a42 0x305a3a9c2bf0252 0x15d42084c178396 0xe426f81eb0ae6)) (q (w 0x18e43618033006e 0xe62c5866b180a 0xdc0f58573046d 0x16e401c81170066) (w 0xb4c60b85b30566 0x17742ef84a10296 0x1a4434186970002 0x6bc34a8663117e))) (q (q (w 0xa44065828f0362 0x9641a986931256 0x13f429985dc8067 0x6b4019876309ea) (w 0x22fc495828f021e 0x9641a985b70d26 0x16cc45a40338dea 0xcc4488611006f)) (q (w 0x1daa019c7530252 0x5ec01cc7610c22 0x22ba019c0330b66 0x32e30886270b66) (w 0x32c446860f1a39 0x184451f40338066 0xce16380330faa 0x25b4445806b0111)))) (q (q (q (w 0x36c369820b04fe 0x264023841b1916 0x166c2cf845d028e 0x1f9c245817302ee) (w 0xc74627811f119e 0x313c3c081910e2e 0xcac19182c50c1e 0xb1c019832d0072)) (q (w 0x38468181768113 0x13ac23b8451025a 0xe1c1c68c7508ae 0x167c23a40cb8702) (w 0x21e420380cb09f6 0x127425084ab180a 0x36e29988af0002 0x13f4443859f119d))) (q (q (w 0x192414781ad0b72 0x14cc06d85df0df6 0x1e2419283290646 0x221a06dc32d0656) (w 0xbb443c85b91682 0xcac19687890c92 0x11f46838474821f 0x45c66480ca822f)) (q (w 0x12ac43c81910e42 0x43c37d85e3093a 0x22d43c4862701b6 0xcac01c80891126) (w 0xb1c0198323065a 0xce3a986f5057e 0x261a01ccb4b09d5 0x5dc23b8451016e)))))) (q (q (q (q (q (w 0x31d422b84eb02e6 0xe341c383810072 0x3024103834c8113 0x22fc27a85dd0a66) (w 0xd4c2d78693101e 0x1f1c12c881b0646 0x2260448116816f 0x12ac2ef8c1f0df5)) (q (w 0xe3463c40cb8eaa 0x140a044c1170112 0x2ac1c680270f16 0x334c04d812f18f2) (w 0x139c61c81910e16 0x202404484ad0972 0x1d543ca86f50196 0x5ec3ba40899032))) (q (q (w 0x189c40a80b70112 0x1d5440c880d0c22 0xafc16382c50066 0x1d2a019c7530dea) (w 0x2fb2044c1950312 0x22401940b78a46 0x32e0ca87688113 0x36e28689bd0a15)) (q (w 0x2b72087c24113a9 0x12bc276414b8c16 0x8de2d688088363 0x22ca13fc5a910f9) (w 0x2d6a169c8990b5e 0x19821a6c85319aa 0x2e0428c44118d6a 0x1286312878d0f9e)))) (q (q (q (w 0x227c1b68a9f1541 0x137e0098017001a 0x4e228cc0170201 0x144a040c1010102) (w 0x12122b9c4850b3e 0xac2bac4ff0b3e 0x4e401185748bc7 0x3427884130bc6)) (q (w 0x2bc4090811b0102 0x130c25f8625169a 0x4c1d64081895e 0x2fc444c45758826) (w 0x2fc440b45e38b6e 0x198616285e38bc6 0xd5420a8a9d0ad9 0x20fc3de833f0686))) (q (q (w 0x189427886610c4a 0x16b461c466b8102 0x12bc25f8c990d23 0x2b52361c081058a) (w 0x1214245859f0242 0x19ae33586c30746 0x13b2361ca79102d 0x1212335c6250cd6)) (q (w 0xf9c37ac36f06e2 0x10dc5f28013002e 0x13c23c6c4af097e 0x15cc33047cf8c4a) (w 0xf9c20984150f7a 0x1e343358081034e 0x333425784bf08c6 0x2d6433540818f9e))))) (q (q (q (q (w 0x189425d8cd50f4a 0x20631284ed0102 0x17c04b83a5009d 0xd34338812112d6) (w 0x79c0e88c3a869b 0x12844dd84110a1a 0x21c4009866d1872 0x13dc1a68b591932)) (q (w 0xa0c2f782a7035a 0x3bc10a828105be 0x8ec24e84af018e 0x1c9c41d89290dde) (w 0x93c49d87b506c2 0xadc1848a391586 0x20414587b9184a 0x24a040c6250b86))) (q (q (w 0x33b44028443159a 0x4e41868a5319fe 0xd9c1b286ed0ef2 0x1894053827700ee) (w 0x92449c40938582 0xb04312825f06ca 0x12bc28c40a78102 0x29c22884f30976)) (q (w 0x97c3bc80931846 0x24e31280810582 0x404053c11b1605 0x24c25f84f30f46) (w 0x189412f87791846 0x1b02049c0810582 0x46c4f881018b66 0xbf404981351612)))) (q (q (q (w 0x24e04082c1041a 0x43c0498acd0345 0x204160862504be 0xfcc0d28a628127) (w 0x1c9c2798a5307ee 0x29e2106c625097e 0x8341f3870705fa 0x18940d885c30126)) (q (w 0x331440b40938102 0xac5d085e2841b 0x2d342e183df0346 0xb041eb84ed0976) (w 0x48420a87bd0102 0x13c4209848b0236 0x1eea040c0930c4a 0x10543de808114f2))) (q (q (w 0x18942e1809309e2 0x170c34887068103 0x20426a81b112ee 0x169c33940818c4a) (w 0x24c53c88b28127 0x1b042d9868e8477 0xb7e00381268503 0x140a17ec4b51425)) (q (w 0xe8c285430d8702 0xbdc46d434d8ac6 0x12862d488288823 0x17d42f985cb0c65) (w 0x30a40268aa289ef 0x31d425c84748a33 0x178e07c891a8b87 0x202a330c5a30909)))))))))) (q (q (q (q (q (w 0x10ac516466b8c96 0x19c617783528cdb 0xd82348c5af10dd 0x9429546ed92b6) (w 0x1bbe17782908a57 0xe740d381ab0a1d 0x2df468d47278f52 0x1de61ce807b078a)) (q (w 0x5400580110201 0x176463d41018f86 0x8260d581a50412 0x33e410488e90f7d) (w 0x2c00a86c10b6e 0x4063dd81010022 0x54104c5ad0d81 0x13f23c6c0110016))) (q (q (w 0x2f4a3d1c1ab034a 0x13045cb47a98b96 0x1f3e2658b568f73 0x5dc20d841d1099) (w 0x20fe0668c209077 0x5c2080c78d0201 0x21362458aef0836 0x6ae0d581a50c9d)) (q (w 0x2b0a429c4130759 0x214246dc7910612 0x137427249298b52 0x25de30c84f09273) (w 0x180c31a85cb0c09 0x14d629a85da930f 0x236e3c882b711b5 0xb824dec5a90d89)))) (q (q (q (w 0x275649e850d189e 0x1bda4f8c3f509d9 0x13b2371c5df0dc6 0xadc4224a13895a) (w 0x178a0d4c1a50352 0x169c34745e3897a 0x28b61048850908b 0x28b251fc49f0bbd)) (q (w 0xdcc4be4a2d91d2 0x4041b6857107b2 0x14d2140c281145a 0x9142b744a98952) (w 0x225229ac50f0a16 0x2644ad489580b6 0x298e25184e4945b 0x2b5254ec08b02b1))) (q (q (w 0x8944b34ac386e6 0x2b362e88cf492cf 0xf220d8c60b0361 0x8a41fb81c70046) (w 0x11e21e4c97d09f6 0x18442764add81e2 0x227c006828095df 0x10ec5b28017113f)) (q (w 0x1d2425e86ba95e3 0x10dc2218a6c8d77 0x2d2e10887fe9607 0xa8615085c51165) (w 0x17125a6c3a31a31 0x66c41a8b578572 0x22cc3ff8b4b0e92 0x4fc58184ea96b3))))) (q (q (q (w 0x1c8425e80f902ba 0x6040cb876b0f12 0x18fc41a415d831a 0x11544fd415d82ba) (w 0x2d640ae88929607 0x1ffc5a587490542 0x25fa0aec8791166 0x22d412c852305de)) (q (w 0x189c30e8835115e 0x16c0d685bf0c56 0x20e44a042a18fc2 0x25fe58b802b0702) (w 0x1d2415088690d76 0x32a440d42a18516 0x2c5e31585be8d77 0x2532150c2a1106a))) (q (q (w 0xf2a5a5c0cf05ee 0x19f41cd866503ca 0x74428b82930d1e 0x2274063802b01ca) (w 0x25f42cf84f51176 0x1f840d6881b0702 0x18a44578a6d0bb2 0x1dac25a84c70b7e)) (w 0x12743a481ad1696 0x3a3 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,67),(1,1040455773166551208),(2,1769950938648330244),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(25,636377351706632983346751995969),(27,139654889177143),(28,8302025738899525197974),(34,113260906135695),(60,1121523314164293729),(61,1040449724912705683),(64,1139534415212847257),(65,1121527164602957950),(68,636377351706632984446465417281),(73,2031743),(78,69823804974946434722029711),(80,1148555359034024095),(81,62266690256615168531366022),(83,14429659283),(91,111225344864155832655675433),(96,12081062043),(97,117661972979867),(98,968373436022988947),(101,1134992876326625345),(104,9150287705672744869909),(109,1071983720075215016),(128,163),(131,14647012062339038109700),(134,1135012671898681500),(135,1153027619828392103),(136,215423631761244696245591810068),(139,8117526766917053120665),(160,1126020867819806867),(163,116010960257179),(165,9408979020254428274894),(171,3394583752918306299933),(174,9371689152660254654516),(183,7010605008561659625614),(207,2150093891843227276655378194169872),(208,15089819494550180372486),(209,869287647083921541),(212,959372835650035865),(213,14295834787),(216,140204712927451),(217,1315079681447600132),(227,810742502202318980),(232,2832533598175086428198757198871777400560001077),(237,15033172055),(238,131404995559591),(239,126455716831366),(258,1436706559140151340),(260,80273342496889),(262,16644882552),(264,16711590041),(265,869298644079460514),(266,102266259734690),(268,89464532510089730620424200),(269,1878069770264682541),(270,1062973768954421416),(271,9408852893623251124383),(272,828761849185149061),(277,990879339733262483),(279,8744603462786566275220),(283,14228070484),(285,2081016),(308,631422264494694302494345109649),(314,1040449722295435396),(319,126458199482454),(320,80273342496881),(324,102266662445202),(330,11363757328497979400212),(335,105559626268697),(336,5152348601477024830053250245836853),(361,139654621610104),(362,633902378470032429699657089180),(367,711652314142883973),(368,1144046262788087982),(369,9445881501855931441307),(370,77075699505508196780597405),(374,1387155418836803613),(376,1711436585461358637),(382,1148538315798208669),(383,851279847053607069),(385,1139514621251829917),(390,129756667912356),(395,8818584112559427936406),(396,17047683192),(398,123159664394295),(399,68725181423645),(400,562996686692261908),(413,311992928758686608703401328670),(415,1148524020670759074),(416,869299742987010207),(422,1148544913740849359),(424,7674552683927042113669),(436,262470492295739760873408970758),(437,127008023060648),(438,887298196832829572),(439,896305396087570564),(440,950348591616016516),(441,124804368744580),(443,9445881522744638849183),(445,140752589553757),(447,923348437818286213),(452,563009331076177940),(455,954875284611965060),(458,15053002578593220976646),(469,963883583378350214),(470,1035941177416278150),(471,1035945575865442438),(473,732891938021799531370334461990),(475,8117526762517597233299),(484,5111761499650803220531328954204325),(488,16980582641),(489,990910129816969369),(490,15053020595190753755202),(492,923326993851793540),(494,99136086640987943144570948),(495,932334193106534532),(497,86867928686646),(498,986377388634980484),(499,119860593524899),(502,1711436583582441549),(504,229256563695693),(516,13577312602189103489072),(517,13577312604388730724400),(519,140204712927422),(520,1387177408263856153),(534,8892253978219175354504),(540,8892262985418564313228),(546,140754200043701),(560,2398355985748044677140),(566,186930197864468),(567,1153061704084742294),(573,5132036479801457706109681142038680),(576,16711688345),(583,1878052727834763290),(587,38385793119740276307787796),(592,126456723087424),(596,1711436585461522509),(616,1135030266232471708),(618,140752589545673),(620,13614165527149926465544),(621,833231906056503320),(623,557138912068617926376649146480),(624,1085485721992159433),(635,626472622134718654160500687036),(636,8744644003431160627348),(643,1153054011731583152),(652,140203907670151),(661,623994324093684069876196778117),(662,9408979020801700765858),(663,8523364137139640197273),(664,1144052860663316666),(666,9372026980363782439110),(668,1639371844329504812),(673,9408979020804250935458),(679,1135039063399170220),(681,9187050567989889605686),(682,111225344837137533896097839),(683,13503584176538181550126),(692,1148555357825917087),(693,1144046262788341966),(694,1080995317645164718),(695,1144046262788145326),(697,1071983719337214118),(698,8486484173537817460935),(709,1783483730447679532),(730,1884247),(737,8302016735000147902669),(740,140754199945369),(742,77380587593315588282744994),(743,9445872497402972487837),(747,869294244422164616),(750,1711436585125814325),(752,563009332753899549),(753,1013428127954018461),(755,9482747966747794997303),(760,633901772789696058665725083805),(795,33853944816841031409844268),(796,1787965337157812228),(797,563000535318700052),(798,1842008532686258180),(799,136904298733749),(800,1121501872412491928),(801,12885942336),(802,1139511872942481555),(803,124258908332187),(804,3547445),(805,2072663),(807,124259109773476),(808,869296994543542434),(812,3514649),(813,3547417),(814,1148520719988269206),(815,3350821),(816,14430027955),(817,3449129),(818,3481897),(820,3547433),(821,16980295734),(822,911223011752229737491532685329),(823,14610298737421724516418),(824,11806479192865823432752),(825,16644038776),(826,311994441502579288907440308268),(827,864771401797632064),(828,936859236566343813),(829,123709823770823),(832,864770299802419225),(833,3383607),(837,1134987379439861884),(838,6789090952341408063623),(839,1143994578694602878),(840,126458065313876),(844,3547457),(845,8892344050210917417096),(846,14430126151),(847,16913186940),(849,3023177),(850,3481929),(851,1008892084880941081),(853,13540387581146570522690),(854,124258572869796),(855,262470492037476332793191841836),(856,1080944183911415920),(857,981902380337037398),(858,229254349103124),(859,936859236566245509),(861,17047535742),(863,9298023808193998979227),(864,80273342496822),(865,17047683126),(866,1035908187637710950),(868,3514721),(869,684627416702812184),(870,99135754491495030840434713),(872,17046896664),(873,1008886589873487968),(874,846763051541692509),(877,3481969),(878,810728206269186100),(881,563016480854868028),(882,4169450589554852831249),(886,77378373754333815016538269),(887,1387177409069359124),(888,140203705983135),(889,118211795779732),(890,968362990125498500),(892,4612172453920750608413),(894,1085491219550249096),(896,85771571437633),(897,86871083065409),(898,8707881132868618485957),(899,1117012568181407864),(903,118210788794503),(904,1153054011731747021),(915,127007083225174),(921,9445881516149381390512),(922,828761848581095571),(928,981897982155882520),(934,4612122914324513988628),(935,9445881516151260635312),(937,9482747951909220589620),(940,77380661434325731995058324),(950,623989487689469876100127727749),(951,689133764974657566),(953,89464347903039054343880729),(956,571993285661219343514167689369),(965,138554573168781),(966,1335417),(967,1153061709319512226),(969,124258304303237),(971,1148550411231920335),(973,8486470663288825380998),(974,139642339319839),(975,9408924951217557463185),(977,1933475),(979,1153060609002791125),(980,140204713058492),(981,1148557009912176828),(983,16980582625),(985,9408924951217289207970),(986,77380587593311189900599458),(987,954878033323925636),(988,123708817088669),(990,140204713033953),(992,1148550411231920273),(997,990910129817165977),(998,633902378027486212865582768290),(999,1139548158437064861),(1004,120960709206217),(1005,124809201172684),(1011,14698602646),(1012,9445881489759491457199),(1015,14362771508),(1018,14020390286112150356075),(1019,15503491181),(1025,1139543211171717268),(1026,860283745827127432),(1033,1035941177416278159),(1039,99136086640987943144554504),(1046,981897982156210240),(1051,1017921280006226052),(1052,950367285595668612),(1053,9408807865323961442454),(1054,117111478493331),(1055,14647097636781151133702),(1056,140204713058524),(1057,10921224683490514436137),(1058,1143994578694602873),(1059,869296994543485073),(1060,98967322140813),(1061,1148550411634532553),(1062,7932816108708321951878),(1064,1116972980930379896),(1065,1035942826683719814),(1066,1153060606586691772),(1068,1139531116677685405),(1069,7674638263315883761806),(1073,1080990367828746281),(1077,77378373727310567179542673),(1080,1144046262788145329),(1087,140203706310846),(1093,1008926177124515936),(1098,84627943648308485461057558),(1103,8855419053362740609158),(1105,9408924951215812632733),(1106,9150553421901131186296),(1108,13909313449923613081608),(1115,828761848849604741),(1116,779213455781740692),(1117,117112082866324),(1118,1387155418501259289),(1119,3416445),(1120,131401304367238),(1121,140754603065555),(1122,1153060609606951132),(1123,117660629598263),(1124,66498963570875804693971084),(1125,8892267487367984693388),(1126,1148557009912430812),(1127,118211594150041),(1128,702645110458204181),(1129,1531292598487195668),(1130,118211393167510),(1131,959382182841196677),(1132,37783101322573159686963280),(1133,1139516819536814132),(1134,139104931807296),(1135,9408979015305954599074),(1136,3121473),(1137,140202833838273),(1138,1157562001888608320),(1139,111229919670204060412805168),(1140,17114833145),(1141,11400596804790783901776),(1142,120960574455941),(1143,14430150806),(1144,968384431072067719),(1145,1153061709118185631),(1146,1157494381789249600),(1147,9445881521099398504638),(1148,3416405),(1149,833201119059836952),(1150,1040455773166575782),(1151,2629941),(1152,968373436358566035),(1153,9445872513350387859624),(1154,106115422920873),(1155,3449173),(1156,235303877705788),(1157,1139528917520589001),(1158,1153061709319610556),(1159,118210990096519),(1160,959379434061930644),(1161,1153060609002799292),(1162,1139534965237235890),(1163,77380661164111953577394321),(1164,7933005284632488460420),(1165,120960709206164),(1166,1148524018523095182),(1167,9150454357554480742416),(1168,139102516387987),(1169,169882935853116),(1170,833250047327371304),(1171,112713432350856),(1172,1116972980930379879),(1173,3416373),(1174,117111948648584),(1175,3514709),(1176,140204713124024),(1177,8892199939422498881672),(1178,9372067487466761732136),(1179,1139531666702352538),(1180,12986944727638283509791),(1181,9445872477612233072813),(1182,15503769766),(1183,869296994542600208),(1184,120960574963913),(1185,563000536660877341),(1186,3121461),(1187,8117414164280441471121),(1188,563000534983155732),(1189,563003283292266521),(1190,4612100382582011887636),(1191,631419243840446821342454792354),(1192,12581147876616525348872),(1193,563003283292323869),(1194,74959046177398833338679416),(1195,14698602694),(1196,631417429234200764237563052180),(1197,869298643609600157),(1198,186926976696405),(1199,10604240926),(1200,905324690440110225),(1201,869299739899117598),(1202,118211795386501),(1203,990887036851560596),(1204,16711491737),(1205,101166278189191),(1206,8855455092055700259016),(1207,1121498015665127448),(1208,828761849185116293),(1209,3449161),(1210,995412079304810661),(1211,140202833739969),(1212,77380144655277889709949087),(1213,140754603188462),(1214,1135039062660972740),(1215,8117526769665832190117),(1216,828748653367722117),(1217,15167168549),(1218,117659018911784),(1219,77078171666487937311703230),(1220,1017933926403367090),(1221,1878125302581207060),(1222,594278926303840326245927731336),(1223,563009333223923780),(1224,563009333223923732),(1225,66498779337604652276875317),(1226,140753663434959),(1227,711652310518341656),(1228,1153054010859167901),(1229,1139514621721690274),(1230,13614165527149926449160),(1231,208923115102268),(1232,140203706007731),(1233,229256563753020),(1234,9298240001319292731525),(1235,16644882519),(1236,1017908634884292744),(1237,2793801),(1238,1067421837338255380),(1239,140204712665247),(1240,139103389196489),(1241,139103389196452),(1242,1139534964633067667),(1243,2793753),(1244,869295895300423853),(1245,95668787273862),(1246,1035908187637710969),(1247,16711688361),(1248,1878125300434313308),(1249,229254349103172),(1250,1153027620231053373),(1251,140752589643933),(1252,1071983720074371111),(1253,101165338640517),(1254,1153054011731607725),(1255,9334881263145278742681),(1256,101716705206406),(1257,1148555905367113890),(1258,75264487748621820547678374),(1259,123709018448029),(1260,3514697),(1261,89766911538974567040581640),(1262,5192923329041194566371423450169506),(1263,77378373727300121617735825),(1264,846777897163235461),(1265,77378373727307818400473245),(1266,139650056773684),(1267,17047126068),(1268,1035937873579024425),(1269,8338666980381257539604),(1270,4612100396326377136153),(1271,4612100396326712680473),(1272,140752589562061),(1273,1157565308677881968),(1274,8117414155484079988869),(1275,208923115102300),(1276,562996686222499865),(1277,139652339056695),(1278,124257968619629),(1279,105563586043929),(1280,1017933926738911410),(1281,1148557009375109282),(1282,127008760733831),(1283,1157562001888608368),(1284,77077544414110445611589794),(1285,99136086609449551411879944),(1286,99136086609449551411879961),(1287,8117414171977157157004),(1288,1387155418031357977),(1289,140752589643989),(1290,959382182505652377),(1291,124258572673188),(1292,1022420481855627428),(1293,154487558414356),(1294,968391031027835033),(1295,140754200043689),(1296,139104932602025),(1297,123709354016925),(1298,120410953269398),(1299,1139548159443697837),(1300,16980582593),(1301,77380587570811335853113512),(1302,58337644395336281235792015),(1303,855771350912123027),(1304,17046364214),(1305,828761847507329157),(1306,16711590057),(1307,963875879883816985),(1308,968375087102369939),(1309,14362337334),(1310,9372026932528314458153),(1311,1711436583985127484),(1312,124259109470341),(1313,117660630114368),(1314,1040445876621869191),(1315,140204511314031),(1316,9408924972108614082722),(1317,136904298733752),(1318,8855391997672062066729),(1319,792725353370058887),(1320,7674777890300112208007),(1321,1139516821281816738),(1322,77378373727307819205804189),(1323,15973802182),(1324,1134992872366907446),(1325,9445881516148173144226),(1326,1080973869852729385),(1327,72241841135667323954593926),(1328,138004548583588),(1329,12987070831177568526416),(1330,9445881479313325572255),(1331,17046683769),(1332,990909030104211589),(1333,14428987415),(1334,1144034165945630846),(1335,7674750854955835465861),(1336,9445881489759759892639),(1337,6494033123002691993736),(1338,6383334645262242160775),(1339,887308094182588581),(1340,2080889),(1341,127008023134409),(1342,140204713058542),(1343,140204713058494),(1344,1711436584052072507),(1345,9445881516150924902576),(1346,1157494381789184064),(1347,1153061708514517182),(1348,130857387614409),(1349,9408924972110828986569),(1350,990910129817288852),(1351,99135754491495030974652441),(1352,108312969494662),(1353,631425591586668718407550501054),(1354,123709823721617),(1355,1148550411634393254),(1356,8117535783463230546077),(1357,76170591758968490734878868),(1358,6936754980772325261457),(1359,65894390187793823386845316),(1360,1085491218744918212),(1361,140203907670182),(1362,14430150854),(1363,118211795796118),(1364,76473265944715673285705885),(1365,1148550409084043426),(1366,127008023158985),(1367,9150670547930928717944),(1368,1153060609002537147),(1369,12101960436988187844616),(1370,9482775003198496850098),(1371,1148554810352263265),(1372,9445881516146965102751),(1373,633902378027297056732491276445),(1374,17114800369),(1375,1144052860663341242),(1376,1148555357826113726),(1377,8523287567148807929988),(1378,1130504673687797908),(1379,1040449724711485590),(1380,1134960438653132854),(1381,1040449725516660871),(1382,1148542164492001458),(1383,968391031363379333),(1384,8080520668436440973452),(1385,127008023060630),(1386,1040455772025454726),(1387,114362699792517),(1388,959382182505652371),(1389,9445881521099331387598),(1390,959382182505422981),(1391,9482765988849933254824),(1392,6493970066010503446663),(1393,1144046262788169902),(1394,4219216619733235869011128433573952),(1395,936845489248256133),(1396,1148554810150936802),(1397,1076486768202145926),(1398,981886983952621719),(1399,140204444491996),(1400,8855450585157538005193),(1401,13154680941),(1402,132504910069924),(1403,1878069769794920477),(1404,9408979015304142626978),(1405,828746454008995973),(1406,828748653367795845),(1407,139104932602040),(1408,63778253305456582278062212),(1409,1144031417501466679),(1410,828749752879423623),(1411,17114800321),(1412,101165338624135),(1413,132506319233197),(1414,1121527164602957921),(1415,15839584420),(1416,140204444623032),(1417,6789108968389319204997),(1418,15839584452),(1419,16711950529),(1420,65894242622850078675615876),(1421,58337681405932864185581713),(1422,1148557007496159389),(1423,136905171460193),(1424,120960709206212),(1425,140753663434953),(1426,137454457340082),(1427,75565612286276769188036742),(1428,120960574963845),(1429,1261089810957910024),(1430,86871619936321),(1431,9150292209824074612856),(1432,7268863942938726662278),(1433,1153054010859290825),(1434,1753209),(1435,1878069770600489028),(1436,1085494518957596873),(1437,1148544913740783817),(1438,1153061709118578919),(1439,206716307120201),(1440,118211795476633),(1441,544759511306613043529272934533),(1442,13909313446075121041416),(1443,1153061708514320574),(1444,936859236700323973),(1446,132506655056079),(1447,1139534415481462938),(1448,932332544510337159),(1449,7822320313293814014121),(1450,1148555359436529823),(1451,16711688373),(1454,140204713124030),(1455,127008023134415),(1456,140203705983131),(1457,1013427027905642644),(1458,1013429776953188487),(1459,238047824478228),(1460,14430126215),(1461,118211392774279),(1462,118211392823431),(1463,14430150791),(1464,11363757346092111798297),(1465,64987363763653682459099268),(1466,968389381894430855),(1467,16712081633),(1468,127008761372807),(1469,8892407130847169839230),(1471,8744680027829260558468),(1473,1387144422915022873),(1474,77380587633858430155210914),(1475,968389382498336903),(1476,136353804124215),(1477,1139528917520195737),(1478,1387177408263856148),(1479,1085481323140251784),(1480,1040442027995627655),(1481,127007083274375),(1482,16846086279),(1484,120960574455955),(1485,77380144857966262831538351),(1486,16644751480),(1487,716156463324659847),(1488,15503753380),(1489,1148538865957093530),(1490,1017926228882333860),(1491,2031830),(1492,7674750867053080682629),(1493,14698602631),(1494,131957436235919),(1495,111225344864159680946372625),(1496,111225344864159680946511889),(1497,1135039063399170237),(1498,2695489),(1499,111225344864159681416273961),(1500,1135012671898681519),(1501,140204713124078),(1502,139104396042404),(1503,9335178530961348853917),(1504,14429528199),(1505,139103388999853),(1506,118211795820692),(1507,1017930077441392789),(1508,140204444229813),(1509,1531292599292960788),(1510,1067465825119142024),(1511,1017926229218066568),(1512,1148554810352263394),(1514,1130524467044843668),(1515,1148550411634622662),(1516,1531353631180947541),(1517,136905372475561),(1518,136905372475576),(1519,16712081601),(1520,127008022716563),(1521,127008291610825),(1522,1013429776952729733),(1523,626465972009548977187404972164),(1524,126454038781976),(1525,1085498366040055973),(1526,111225344864159682557190192),(1527,207261498900500),(1529,1067474069576982676),(1530,118207768854663),(1531,58337533764408135539343493),(1532,1040455773166289031),(1533,1040455773166313607),(1534,15906644173),(1535,963883583378350217),(1536,130857387704455),(1537,1040449725516734599),(1538,309519165997544756919495245870),(1539,954875284611965077),(1540,1062973768954380456),(1541,9371842311335093461127),(1542,60150036978056947540492422),(1543,4612122914324849532953),(1544,1711436585126027349),(1545,118210788843673),(1546,89464347903039054343864345),(1547,2150098843603716459575852614696964),(1548,120960574529669),(1549,8781690634858912858247),(1550,109412078534791),(1555,59847953106111429574983815),(1556,140203907670214),(1557,14610330271413866733609),(1558,139104395755684),(1559,14610298723676822274079),(1560,7121289988698641997972),(1561,1148557008704381103),(1562,9335070422577039343748),(1563,111225344855152482161532969),(1564,119860593524790),(1565,1035947774888738918),(1566,9445881489759290073250),(1567,1148522919883980959),(1568,132506319167657),(1569,6862963503626974257287),(1570,684593876228808725),(1571,810731501515096085),(1572,59243416400319521383055493),(1573,14020088505352482988085),(1574,1013431426018943123),(1575,17114800353),(1576,9445881478213142831254),(1577,65894057934701073666195510),(1578,6457121613859492298888),(1579,6494042131301458346120),(1580,8264848494286016135264),(1581,626464157218677831915835392145),(1582,981897982155915292),(1583,1139523419156750481),(1584,77380587633858429484122274),(1585,8744680039376146169992),(1586,9371648620262064889941),(1587,55617081744409742328144007),(1588,1067455377946484898),(1589,76171181955672715442585733),(1590,139103388934313),(1591,1085494518957334694),(1592,9150598491985956544632),(1593,9150598490336890331256),(1594,119861063303365),(1595,2031703),(1598,76171182090807096301387908),(1599,1148557008704381135),(1600,815249950523097250),(1601,72846304045459243500118178),(1602,76473819441644812828483746),(1603,936859236700463239),(1604,8486466154740724072582),(1605,77078245453459831821426838),(1606,74961702832839809687953528),(1607,9371662145907978174590),(1608,126456723136576),(1609,139653413339200),(1610,126458870620256),(1611,2535563671855448907461402672087084),(1613,896320790122905735),(1614,7084265880767993774144),(1615,9371648620261259255829),(1616,99135754568056224505733137),(1617,9445881522749269614754),(1618,99136086609449551411879953),(1619,77378373745322217581068447),(1620,139653412798519),(1621,1040455772025315463),(1622,127007083274373),(1623,810742502202318983),(1624,626465972009548977187404972167),(1625,1121498023382663192),(1626,1013429776953188485),(1627,7315431461),(1628,986392782670373014),(1629,85772108308545),(1630,689133216293068933),(1631,140204444541135),(1632,126454038192152),(1633,702608274738290709),(1634,136354877866039),(1635,76473745587104629921317032),(1636,123709823770769),(1637,124259579633797),(1639,1148555359436791998),(1640,8117526762517462917253),(1641,932349587141869713),(1643,127007888842916),(1644,860289795288826018),(1645,127007888580741),(1646,99136086532888357612363801),(1647,9224362942036186472595),(1648,9335119967121145446562),(1649,936857034120347781),(1650,72543851202616101191614608),(1651,1076480171736342663),(1652,15033426016),(1653,17047486560),(1655,9372067487464949284888),(1656,1121498022309003316),(1657,139102919499972),(1659,105565935476894),(1661,6641530511650326749316),(1662,10201538584),(1664,959381083329708168),(1666,1080973869852729398),(1668,990909030104015001),(1669,114362699776135),(1670,1085487370991116421),(1671,8523413659692305645703),(1672,1157564208629350464),(1673,563009333559468052),(1674,4612172460519162552345),(1675,1261090910469521416),(1676,132506654990534),(1679,131955757547575)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2598598,get4 s2598598 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2598598 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20d40e888e50b7d 0x7441a7864083a3 0x1a7450541d18516 0xdd44ed81e883cb) (w 0x3240698479182e 0x86c14982eb018e 0x148c02d892b1346 0x32435081e48193)) (q (w 0x1daa064c45500b6 0x22d426480d3831e 0x127442b88a70192 0x16e44438bdf115e) (w 0x21a440d819b106a 0x1d243f081ad03a2 0x32645982a11126 0xdd440f8b670d51))) (q (q (w 0x115448d8475018e 0x746291805b035a 0x11f43b5896714ed 0x221c08880c7019e) (w 0x32414581ad03a2 0x1f8445982a11126 0x20e2088c81b0e92 0x18a416441d18702)) (q (w 0x22bc2e2828b0b7e 0x3244bf88690222 0x2a2064c8b30516 0x13ea088c0b3082e) (w 0x74445d41e58a7a 0x31d43f38bfe83a3 0x13d4502831715aa 0x254c50342a18702)))) (q (q (q (w 0x15bc07685710ed6 0x2c7c15083170266 0x2c540c48789191e 0x8a42df85b7113a) (w 0xa2c0d681c7040e 0xa8640d8481106a 0x3c40178b0308f1 0x224a150c81b0542)) (q (w 0x19c234ec2a10f5e 0x2ddc45786a984b2 0x1e24495879d0d26 0xbbc22a88cf051e) (w 0x1a742dc88b5110e 0x20d415088931036 0x6b43f080c90902 0x16dc40d40c99166))) (q (q (w 0x22cc4b480c88543 0x48c092868e8d3b 0xbc015847890af 0x215c4fd48a788aa) (w 0x16e4477888690af 0x3240de881b10ae 0x20d242bc87902ba 0x32445989bf0302)) (q (w 0x3263c4869d0e92 0x32234ec2c31495 0x299c43c815d10ae 0x57620c848a8193) (w 0x3242bccab15a9 0x1c82472c4c7096a 0xd041af4953815a 0x2d405e815892cf))))) (q (q (q (q (w 0xa560678294817b 0x2b620a4c4950291 0x149460a49db88b2 0x56c35f816094cf) (w 0x10d431384e88d7f 0xe0e1c18adc94ef 0x11da56cc589079d 0x39c23b4add896a)) (q (w 0xc245d94b0388b2 0x20e27a80828613 0x2d2e01580b906dd 0xd425acc5b71135) (w 0x18545414b5b814a 0x122608d848896fb 0x2e061eb83e109a5 0x2a7e54f83970019))) (q (q (w 0x2d8a5cbc0b51789 0x16dc3f14b63870e 0x13045a14bd38fe6 0x81c06d4b4387b6) (w 0x13f420c854f17e3 0x25f41c28a910756 0x2427a88570096 0x307e07481329523)) (q (w 0x1b72610c24b0149 0xd4236ec1210236 0x23a43fe4c238836 0x30962d787f28ffb) (w 0x1bd23fec7fd13cd 0x31e613a81250246 0x14aa63dc00701f9 0x6f427e84ff07fa)))) (q (q (q (w 0x1fa63f48a548a57 0x29564f28b070ff5 0x81c647c5331811 0x99c4ad4c9991b2) (w 0x15fa4bcc9e312f2 0x1f8a12bc52304ae 0x1344e84a5594aa 0x14c24e8c50b0a1a)) (q (w 0x32ae32385a50932 0x1ed23f1c5ad0fc5 0x121a133c26714a6 0x2fc2d247b5816a) (w 0x1ed423b849304ea 0x2c52529c4f508aa 0x335663a8ccd8a7a 0xeb2676c00914a5))) (q (q (w 0x308267ac9571756 0x28b40ba4c21883a 0x6f463c4a2d86be 0x30a428c83aa99f3) (w 0x340e30b8b3c99ff 0x104c683c8c30909 0x47c3f34d1b882a 0x1f8e3f187fa9a3b)) (q (w 0x13f2133c62304cd 0x183465147fb9086 0x328e306878e9087 0xe7427a82450a1d) (w 0xf1a2b5c56b0ade 0x1cc5804d2180ce 0x348e13e83629603 0x2fea53ec55f14f9)))))) (q (q (q (q (q (w 0xe6c6804d2589ea 0x3c44b24d0180d2 0x1ffa694c6dd1a4f 0x34a447747ff957a) (w 0x34ae31885be9a53 0x2dbc47780b506dd 0x3c63d40b5954a 0x211c4ad8a0e98f7)) (q (w 0x174456d4a0f84ca 0x2a361c68a8c9a5b 0x25ea543c617150d 0x172c3008b850492) (w 0x2ca405a891a970b 0x1e4424e8d2f88aa 0x91e12380a49a63 0x15ba16ec2dd19b1))) (q (q (w 0x3a45a14cd98492 0x13d46364d338012 0xa41ff838e9a6b 0x1f7c16387469a6f) (w 0x143c1e08ba08fbf 0xf0627a81f503f2 0xbc269cc11f026d 0x5ba178c6e1117e)) (q (w 0x16f20b7c847067a 0x2b041d5433d8a4a 0x262622f89889583 0x70427e822d0559) (w 0x13fc520836c9a77 0x1ac614086b09a7b 0xcf269ecd3d038a 0x2d1602d8525168a)))) (q (q (q (w 0x140248ac45b1229 0xab269fc1c50716 0x2e92189c1c10626 0x6043a54ba58382) (w 0x158c56680129a83 0x38c07a86b0959b 0x26c21b80ac9a87 0x1c5c0c28780886f)) (q (w 0x351e25189a29a8b 0x1d9a6a4cc7509f5 0x352e43a88b1063e 0x11e423a84b518f5) (w 0x2dfc5d04d4d88ae 0x2dfe27a8c751a92 0x100e20183ff1629 0xe841be8c631629))) (q (q (w 0x14c2631c4f5140a 0x123a6a7c2e1041e 0x1adc0e3448f893e 0xdbc1b683ca9aa3) (w 0x2c544ba8bbc9aa7 0x47434649758a76 0xaa414282808d1b 0xcfa5dec2af038a)) (q (w 0x182c5c2478d8f1a 0x12e43834d558986 0x4f40ba4d57895a 0x6960d28b4a9ab3) (w 0x12225a5c20b17ed 0x132c2f8448988ba 0x173631185cc8be3 0x3142311c0091685))))) (q (q (q (q (w 0x13d44ea4b438202 0xf9e1f384de93ab 0x1de226fc5cb0f9d 0xb5408641a7834e) (w 0x2ac11e80a4821b 0x32b46a9423d8166 0x111c5be42d59726 0xbbc23289a28ef3)) (q (w 0x1afc11281608f9f 0x2fcc35f48499092 0x149c3fa4b938f16 0x2fce1be8ccc8feb) (w 0x1644286823901b5 0x18542e88b3c97ef 0x274c11c850c98a3 0x10d420f42398b32))) (q (q (w 0x333630c84ee883f 0xf126adc6290889 0x2c341cc856715c6 0x58411280309abb) (w 0x8961fa83f30d7e 0x23f26afc38509fd 0x3bc61848fd89ea 0x3ec379831c9ac3)) (q (w 0xe9c68c431d871a 0x346627a81e50026 0x13b26b1c08b02bd 0x3945cc4d658c16) (w 0x6ec3db8bf69733 0x2c3c27a850b038a 0x27c427847b7962a 0x121421d83ac93e3)))) (q (q (q (w 0x166c1eb84e9172a 0x359e2d6881897ef 0x35a616282ed1065 0x22526b5cd1b09e1) (w 0x313c01b49b7936e 0x100458a40379032 0x35be5028b9e9adb 0x307a6b8c56513a5)) (q (w 0xeac29a4d7380e6 0x4fc258849a9aeb 0x115c25689409aef 0x35ee2cf8ad49af3) (w 0x1d3c3e6853f0f19 0x5da3a7c2790c2e 0x9241d587cd8096 0x2761708419013a))) (q (q (w 0x2b541eb800718f9 0x2b52124c4f50a6a 0xfec58a4d7d8756 0x36062e886009aff) (w 0x13f469b81b70d7d 0x360e27a8b93162a 0x1232541c6171505 0xe041e44d8590ae)) (q (w 0x226a1e4c4f519ae 0x8444584d878b52 0x291c2be4d899ace 0x1fb2523c6e70db6) (w 0x2e82698c4a31a62 0x7240d6893d1566 0x25cc33181eb182a 0x18444f3466380b6))))))) (q (q (q (q (q (q (w 0xfdc28149e78b7e 0xdf449383c503f2 0x1fc469887fc9567 0x66c3964c1593ce) (w 0x1f944f387f1058e 0x1f962e285bb14aa 0x2f4e3f2836b17a5 0x2aa612cba11849)) (q (w 0x4c41c83ff87fe 0x303400383a5008e 0x328402884210e12 0x1f143c883b9076a) (w 0x2adc4f247098722 0x147429187f30ff2 0x119c35c86a50e12 0x1fac3f287c5182a))) (q (q (w 0x1f9c4f387f117a6 0x122c2e285bf0ea6 0x147669487ed090e 0x20e4011802b0265) (w 0x25bc28e837509fe 0x1f94243859f0b8a 0x1004266451d8e5a 0x116c27f84fb1092)) (q (w 0x2c341d647098b3e 0x25f4266858107c2 0x13323c8c4fb0802 0x13d41d683d707c2) (w 0x1ffc3c547918f22 0x21240188503184a 0x295438484850f22 0x1fc45e987e50b76)))) (q (q (q (w 0x48436e8d2913ce 0x1d4c28e812d025e 0x1cb43fe85d90b7e 0x126459340318b8a) (w 0x23240ad83e10182 0x2c9416b82888933 0x125424983ad02b2 0x121424c84cd07c2)) (q (w 0x116c26688c885af 0x34dc1c582d785ae 0x16fc09687530062 0x279c3fe85d90b8a) (w 0x46c36e8d2917a6 0x1cb428e8121023e 0xc409486408063 0xc62dd8a550fca))) (q (q (w 0x167c41c80230c9d 0xc601887ee8933 0x14765ff8a0515a9 0x25f411483f71aa1) (w 0x2b5236ecba1162a 0x3042d247099582 0x198c36c40c38186 0x2c7c2a88bb70e5b)) (q (w 0x1d4e2918259084e 0x35223c8c08b1195 0x142430247c58a96 0x3a465e47e5891a) (w 0x95e29b82568fd7 0x20ea27bc54d09ed 0xef229bc11f068a 0x3104641405580aa))))) (q (q (q (q (w 0x307a2a6c4f50baa 0x47c63c82cb00e2 0xf8469647ed8a5e 0xc601887e28fdf) (w 0x2c6a20dc41b1025 0x113a3f1c159027a 0x2c405483f916a2 0x1eca227c09500be)) (q (w 0x2e323d9c031056e 0x13d406d40d781ae 0x84c01847f18ab2 0x1fce48280308427) (w 0x2c2a3fcc4151341 0x9c41b147fd89ea 0xea46c247ff860a 0x40422a8d3d1027))) (q (q (w 0xbf45f248cb89ea 0x283c62b49059446 0xd046ac49a192b6 0x2b2a4f2c84704e2) (w 0x16dc44b49e78242 0x288e2d78896941f 0x295607b80e50d61 0x8723a6c0d50e99)) (q (w 0x156404145858b0a 0x2b0606a8a1a956f 0x210e2e581011085 0x1ac2585c4bd09d9) (w 0x2c9e03d839d1a42 0x35cc09980670d61 0x2f4e58486b0971b 0x2a6a1cdc39b0789)))) (q (q (q (w 0x16ac13f4a9b8fce 0x2a861cc8aa084ff 0x21f25f2c0d517dd 0x36243a34bef8b56) (w 0x30560df8d6097ff 0xf7a60fc5ab10f5 0x184c5184c258042 0x18a4309856e98af)) (q (w 0xb2409682749943 0x13ec1c783d71942 0x71c103822901b6 0x13d41b58bc70056) (w 0x1d52096c5bf0f2a 0x20245e3831f1726 0x112427383ab1a5e 0x1c2c21b80b30a6a))) (q (q (w 0x1dd40eb81f5032e 0x1e54318818113aa 0x1e2c1038cb30b7e 0x6dc27e82231882) (w 0xc427a8c6d1032 0x17141618801057a 0x10de0cd880c8757 0x32cc1d58449989e)) (q (w 0xeae2e282c31002 0x2e8427e83870a9d 0x112465944e789ea 0x31b62e282c31002) (w 0x1e542568d2f1475 0x171416185bf0c62 0xa5a690cc6d1036 0x14cc06385dd128a)))))) (q (q (q (q (q (w 0x348461c8d4916c6 0x16fc40c863105de 0xb0c40082bd0062 0x24f420c81ad18da) (w 0x13d42e281ef0a1a 0x3524200847a852f 0xa0452989211872 0xa5c325880b17f6)) (q (w 0x7bc49e850d0832 0xaf4163879509ea 0xa5e66d88150b8a 0x246c14080b90b49) (w 0x192c4058bfb08aa 0x13f427385e50bd2 0x16fc27a8cdb052e 0x121214bc8150756))) (q (q (w 0xe3c140839d08ba 0x1d5223dc4f517f6 0xb4014818f02c2 0x17ac2f4880d08f6) (w 0xff42a7861d0cd6 0x16fc27a8ba109fa 0xa5c40a83ab1966 0x31e440540298b8a)) (q (w 0x6f40c087750b62 0x1e54636881b0052 0x171416188011966 0x1b041d48a3a8053) (w 0x115c49e85a5050e 0x352466d81ef0a9a 0x16042ad880909fa 0x20644068b0d181e)))) (q (q (q (w 0x186c3138c831036 0x20041d580290c1e 0xaf41618cb30062 0x17142df879509ea) (w 0xa5e0e384e68053 0x17140948c570591 0x1afa1d5c0290b7e 0x30243c5854f0802)) (q (w 0x13f4116822e88f7 0x31c23d822d9172 0x128c18f89490eaa 0xc417788090186) (w 0x30e2117c8011032 0x3c384447b8f8a 0x25f455a83810512 0x82c23d83db08ae))) (q (q (w 0x11ee2fd85f909ea 0xa5c2a784011995 0x17e4117847b1812 0xa42df8631197e) (w 0x1cbc16284f5161a 0x1714405880d0756 0x8bc3078a30845f 0x13f2117c80b0b7e)) (q (w 0x12f40768b931092 0x26ec64382488757 0x36c4ea82e115c6 0x16fc308862709ea) (w 0x30245fe854e88f7 0xcc1d5847b040e 0x189c31582c91002 0x16fc27a822f09c6))))) (q (q (q (q (w 0xc82117c0290b8a 0xeae52c875511a2 0x202c2df86111461 0x2004145896f086e) (w 0x8be2e2822f0572 0x30e463a89db16fd 0x2d7c3ca86c114a6 0x13d401484551026)) (q (w 0x139c4538a4089cf 0x26ec4ea44e789ea 0x153c3a98207101a 0x2e841fe87c7102a) (w 0xae440084f509fa 0x201c2e2828b12de 0x1536014822f06d6 0x189c2c08b0d1019))) (q (q (w 0xa2455a46bf89ea 0x81c10580db0ade 0x116c35f854f0a9a 0x2e8427e83fd1872) (w 0x2b541d180090b7e 0x8bc01484f5000e 0x2fb44d186d68a9b 0x203412c82ef0946)) (q (w 0x206465089d51002 0xc41d184e71012 0x302435f88150a46 0x16fc2a681c50386) (w 0x8bc1b588070f8e 0x1c56a81dd0aa2 0x15e20eec02909ea 0x1c2c12d8059133a)))) (q (q (q (w 0x77411f824b015a 0x9c01181ad0aa2 0x1f1c40a85230a66 0xfdc117836b100e) (w 0x30242df86bf0a9e 0x71427a80290386 0x58401940598a9a 0x18ac40082c91772)) (q (w 0x16458680db101a 0x302435f854f0802 0x7140e1802b004e 0x17142df84f50a9a) (w 0x23842ee40278052 0x25bc1458c8f0ce2 0x9643ba879d0302 0x1b0440a880117c2))) (q (q (w 0x81c0ec86270c56 0x36c2868ae9101a 0x17142df84f5161a 0xa411788190f8e) (w 0x31345c94059804e 0x1b0410380331812 0xe8c1d482e109c6 0x16fc27a82490c62)) (q (w 0x4b402c802706d6 0xa4164822f09ce 0xf8a0eec5c5069e 0x313c2a6c80d18f2) (w 0x177611780270f2a 0x25bc5f081810ee9 0x7741d4828b0502 0x139c2e285dd0492)))))))) (q (q (q (q (q (q (q (w 0x8bc1b58571004e 0x1cb45f641dd8052 0x18ac162880d0e5e 0x17142df81dd1002) (w 0x1f1c29180590aa2 0xa4117836b100e 0x177610381c683bb 0x311c25182e113d6)) (q (w 0xae4162880d0492 0x964400862b0c26 0x171427a857103ba 0xdac40c87c70b7e) (w 0x8bc27388090052 0x200202cc059004e 0x205431486270a9a 0x1e54117802700b2))) (q (q (w 0x132c0b040278b7e 0x57461c87550806 0x3474176812d15be 0x1cbc324828b023e) (w 0x2fb43a986df12de 0x19ac1b588070a46 0x1dd427a8b0d08c6 0xa43e382590312)) (q (w 0x203430d88150aa6 0x187c40085c50c3a 0x9c474881b0b7e 0x2b540768d6e80b3) (w 0x331c0ca809d0eaa 0x2c344b7872f0516 0xa40c4877509ea 0x187c40085c50c36)))) (q (q (q (w 0x203402c880909ce 0x9c47485bf0c3a 0x35746798c38813b 0x186c27a83811362) (w 0x9c30e880d11d2 0x16602c88090b7e 0x16440387530139 0x187440a8801101a)) (q (w 0x1f1c013861b0c3e 0x2452013c5bf0052 0x25d446240298512 0x240a02ccd35190a) (w 0x26ac234409d92ea 0x32842cb856e825b 0x81c1c783d707e6 0x13ec10e8c09005e))) (q (q (w 0x7764c48016805f 0x332c4d2838d1ad9 0x1f3c4e1422f89ea 0x174422f8b2489cf) (w 0x154e2a78c088a9b 0x1d0c4568c0f10e5 0x15dc3518a0c8c3b 0x20841c884270a46)) (q (w 0x30242b585350a66 0x13d410385650ace 0x14d63e4882f0aa2 0x71c1eb80071ae9) (w 0x2c545d0897d0452 0xe2c006462b89ea 0x1afe10382e08d47 0x154a384c0371121))))) (q (q (q (q (w 0x1c5a3cecc0907fa 0x124459247c58dca 0xedc14044918baa 0x184c50f43b799a2) (w 0x158c1d18d068bab 0x122c2cf88568f9f 0x246a453c3a316be 0xe8c24648b98992)) (q (w 0x240e0a48158918b 0x248626084b10019 0x9a4a2c8e51651 0x2626443896f8b72) (w 0x26761e6858715c5 0x24f456a8245007e 0xdd45d0424589ea 0xfb435749a3835a))) (q (q (w 0x81c3ce862a934b 0x18ae27a847b16ee 0x11a23cec38f106d 0xee435088f90daa) (w 0x1e740038ad50722 0x2f1c1ba8d3707fa 0x6b43b58ba109fa 0x22f4508841105ce)) (q (w 0x21a423180d500b6 0x1b5627a81e10516 0x160412486bf0a9d 0x6b45d084fd07fa) (w 0x171467782ef051e 0x17640f084630b7e 0x56235fc08309ea 0x14fc22d82150c8e)))) (q (q (q (w 0x34dc1fe855d16f6 0x2e8427e8bc7115e 0xb9c0d6876b0a46 0x22f450884110daa) (w 0x262423187c30d7e 0x1afe04184f510d2 0x20c2df858117b1 0x24bc5bb88930946)) (q (w 0x15ea36ac6bf0cfe 0x2b451e87210856 0xfdc5d081c70046 0x3024201853307fa) (w 0x81c11f824b0aa6 0x22bc12482e10a46 0x1afc33e86db0daa 0x176427a80830aa2))) (q (q (w 0x784145886908c6 0xa600480288af7 0x30242a38be714da 0x13d4103820f0ace) (w 0x2b541eb8cb08d7f 0x1b5627a82e10ade 0x1afc36a861b0139 0x22d44c484630106)) (q (w 0x27614581e10af6 0x15ee04e89690fc1 0x360c3c48cf9178d 0x12743b584f50302) (w 0x1ebc01b89ef063e 0x1a7441a857b0e92 0xa2c4c484630f86 0x15ee2b8809d0fc2)))))) (q (q (q (q (q (w 0x16fc2e282c30c61 0x15ec04e87e10ae2 0x1afe0cd87488d3b 0x20d42bd889312d2) (w 0x2743f0869d1442 0x1a760cb89528af7 0x31ba3c4c9690e91 0x281c02c495383aa)) (q (w 0x118c3e18c0f116a 0x15ec4578bdb106a 0x1f843c4809d0fc2 0x2ddc4494059813a) (w 0x15ec4578059013b 0x2c5469b80ae80b3 0x92c21085330e42 0xb842be85791762))) (q (q (w 0x229c2a888710db2 0x118c04186630492 0x28d43f0852304b2 0x18fc41a8b77115e) (w 0x21a44c480590062 0x8443a4457b8f5e 0x15ee02c80310af6 0x164331c2110061)) (q (w 0x15ec44986bf0f13 0xea46a18bbc8d7f 0xc1c457861f0492 0x20d415c8d5b088a) (w 0x262423181e10d7e 0xc2222c0590062 0x11143f08059146a 0x1d242bd889301a6)))) (q (q (q (w 0x7544ce40598f12 0x17141b588fd0782 0x1641ce80830b7e 0x17c1b840599312) (w 0x27ea069c1330fd6 0x16443c87c31a5e 0x65c3a44445804e 0xae415f8721106a)) (q (w 0x3c5028289015a 0x1a7441a40ad95aa 0x25a44df81f50e92 0x24f420e8b25015a) (w 0x2b8c170856f157e 0x153c103820b0446 0x171427e85e90f16 0x11c406484f50106))) (q (q (w 0x11141fd805910f2 0x20c2c084fc815b 0x16fc02c80c909ea 0x111649a874883eb) (w 0x2e842df81f50159 0xf3202cc0590192 0x2b61e5851119ce 0x1cea0fac5b100b1)) (q (w 0x16cc02c447192de 0x16c60138abd0af7 0x9c2f4c8e90af5 0x251463c89968d3b) (w 0x1ce422a8b5f0e46 0xb1c080873b032a 0x25bc0f085bb09b6 0x16fc308857a8d7f))))) (q (q (q (q (w 0xb1c35f873d0f13 0x16cc01346bf804e 0x1afe35f85c48f87 0x9a0fac61303e9) (w 0x21a62ea87e18af6 0x128c17784e71291 0xa3c4d1846689cf 0x1bec37b8649120e)) (q (w 0x26264b48470926b 0x1afc25185e90e8d 0x313c02c45e9804e 0x267639e89978f86) (w 0xbbc49a45e98bd2 0x1afc51a80310bd2 0xc42f482ef0bbe 0xb6c5ae45e9946a))) (q (q (w 0x35fc46642db922a 0x282416d87410a8e 0x34d427a8989197e 0x4042f487470fc2) (w 0x136c2e242db92d2 0xb6e2dd81e105b6 0x1cf22f4c1210d61 0x274235fc481162e)) (q (w 0x9122c2c4f50b0a 0x16fc27a80db05c2 0x81c2b780da848b 0x327414b8039126b) (w 0x189c14584f5045e 0x154c52f8bf08073 0x12e44168b5109ea 0x189c01c84ad097a)))) (q (q (q (w 0xe641e440398516 0xa2c25684b9105a 0xf244bf8cd68793 0x189c331828b0072) (w 0xdf46a88ba08073 0x11ec10385530876 0x18aa1e4c21109ea 0x189c01c83c90422)) (q (w 0x1a8c58a40398b7e 0xe8c33b882d17fa 0x34746098be10752 0x209c3bb88dd0072) (w 0x9c02c832d066e 0x158c30140398646 0x3b40618172865b 0x14746be8b9f023a))) (q (q (w 0x1c3f588c0866f 0xf2608f8c7902ee 0x35cc0b981d10185 0x24411286b68877) (w 0x4646a983851522 0x171462c843b025e 0x222a048c4f5066e 0x244631811d1972)) (q (w 0xcc2fc83c9066e 0x13d42e28cbf0106 0x1e0441385f70516 0x16fc331860f0c0e) (w 0xe462788270656 0x40416d80270646 0x15e2019c99d0d7e 0x13f442f85330a46))))))) (q (q (q (q (q (q (w 0xa3c43d81ad06d6 0x1a5c49586db0b72 0x1c2433882ef0d26 0x13d404188e90aa2) (w 0x9642e282bf0062 0x1f544138abd111a 0xcc4ce85f7004e 0x265c3f082db0d7e)) (q (w 0xe62f482748067 0xa65f380290019 0x83c2b38c090a8e 0xdac5c586d5040e) (w 0x2c7c16d8a4309ea 0x84441988e90066 0x20e2dd85bf11ea 0x20b410385471811))) (q (q (w 0x347408f815d0ade 0x5f43bb409191d2 0x20c3ab8a430122 0x2c7c2df821111ea) (w 0xb6c2dd883309ea 0x17dc69540838066 0xcc04185d909c6 0x13d410886dc8123)) (q (w 0x4be46380268233 0xa22112c3810231 0xb6c1b542898416 0x2bdc4248756866f) (w 0x45c36b802b1046 0x152c2008577038e 0x2e844be85510a66 0xafc27a8b1f162a)))) (q (q (q (w 0x109c04185d919e2 0xcdc41085230066 0x20bc16d87c9025e 0x125411641178b8a) (w 0xcde1fd84cd0aa6 0x337c0038d1d05ad 0x34dc15f838f105a 0xe408d827485af)) (q (w 0x1d5c19b82d68073 0x17642718823063e 0x8bc15f8cf10762 0x17e401c838b005a) (w 0x13d458f85bf197e 0x176408082db0b8a 0x24402c80330106 0x2082041c117025e))) (q (q (w 0xb6c097808306d6 0x2465e8857a8107 0x2f4a041c5b10105 0x3ac1838a3913c2) (w 0x2f242bd41178bae 0x1704309857a825f 0x20e0418027058a 0x1b5216bc3a31549)) (q (w 0x13f219bccbf0ace 0x207c0d681e311ce 0x192435286db0526 0x109c23486bd0d72) (w 0x28a439841e38a46 0x81c14b43c98106 0x11545af856e87f7 0x1fdc604802f040e))))) (q (q (q (q (w 0x16fc30988d90a66 0x25bc39d83b10e62 0xb6c3958523084e 0x127458f855109ea) (w 0xf243a380330e86 0x20c3988b570106 0x128c64c82e08793 0x154427a87470492)) (q (w 0x1cc2170c7390e86 0xa221dc083160e 0x1b5419b8547041e 0x1cc4170861f1456) (w 0x148c213873b0762 0x2c7c27a82db0e56 0x1d0c1e4843b0066 0xdb2014c96f0106))) (q (q (w 0x246c66588130f6a 0x13d416d84551642 0xb84097802885c3 0x1cc439480270792) (w 0x16c4041896f0e76 0x1cc40fa85be8053 0xdac39d412f8106 0xa439b82db025e)) (q (w 0x115c56e40298106 0x4be5e887e08107 0x2b320fac2230439 0x160431882970512) (w 0x13f41c782110b7e 0xd3c27182db1742 0xcc58f84f50052 0x320455a400f801e)))) (q (q (q (w 0x1ab45d0421d8aca 0xa5e5028a448513 0xffa170c21108e1 0x2545d0800f12da) (w 0xa3c38a81ad062e 0x47436f8649033a 0x297c05b8007140a 0x17641a784e310ba)) (q (w 0x2c7c2a884f508e2 0xb8401882ef0066 0x1f4c014888104b2 0x5ca007c2db12de) (w 0x30c08c83850ede 0x18c42fc82250bf6 0xd3c271800f0b7e 0xa416d84710bb2))) (q (q (w 0xb840198b1f09ea 0x4bc0c4896f0efe 0x3e014803309ea 0x25b401c800716b5) (w 0x16fc3188cbf0aca 0x1c0c27a8b1f06d6 0x138c16d87250e96 0x3c2ec834f0202)) (q (w 0x4660198029032a 0x3c097c10118f1 0xb40158ba0844b 0x2e82170c06b0266) (w 0x3a409980250046 0x47c11282e10e02 0x19040148033001e 0x89601482db069e)))))) (q (q (q (q (q (w 0x1b5c45f87f70bb5 0x96458f8551016e 0xdac39587370052 0x1ce425182db001e) (w 0x49456342e18066 0x79c14081c90752 0x148c17081ad038a 0x154405b86df0cd2)) (q (w 0xa40198259163e 0x1cac007836b0e6e 0x3c16d88cb05b6 0xa40198cbb1202) (w 0x31e2170c225001e 0xb8408f82bf1396 0x8960078101044a 0x1c6c08f87eb18f1))) (q (q (w 0x46411287430eca 0x4040198195033a 0xca007c00f0052 0x16c4014800f0312) (w 0x303408f823c801f 0x14438f8769010a 0x25cc5058ca51ad2 0x1b7c36c83910c92)) (q (w 0x8bc2be8ad510ee 0x109c2918259000e 0x1f7c4f980310072 0x23a42a8886712da) (w 0x32fc2e285bf0422 0x2af427a8b1f06d6 0x40401984e305b6 0x1a7a08cc00f0052)))) (q (q (q (w 0x46608c800f11d2 0x1eac14184910e81 0x2f0c4cd8c61042a 0x181c49885650592) (w 0x13d458f8cbf0b96 0xcc16d81190e8e 0x3c014834f0202 0x2e12007c0270af6)) (q (w 0x28d41b540298c0e 0x2641a481748067 0xb9417f8a9c8233 0x38e071813b0232) (w 0x4640ac808b05c9 0x3c4b78a368423 0x89601885c50572 0x8f6013878910f5))) (q (q (w 0x8f215fccb515ad 0x89601382250b72 0x21c42b7824b015d 0xc40198224847b) (w 0xe8450283ca8067 0xb6e0068b18844b 0x2b2170c10106dd 0x1e8a01ec03d0092)) (q (w 0x1e42df850d0b02 0x1b4c1b986b106de 0x12407d88ec8093 0x35ec53440499606) (w 0x1245618049146a 0x18c2024cb03146a 0x2c9427e85e50b02 0x11dc14e82a3156a))))) (q (q (q (q (w 0x13d42e282b90b7e 0x156c63a8d1880f3 0x168c23984f8815b 0x11f41518ba0853b) (w 0xc0414e85f2866f 0x34ec56682150c62 0x2b419b8473070e 0x1e42cd85a308ae)) (q (w 0x13d452b893d03b2 0x442e285bf0572 0x31d419b40ad8092 0x2b41d384570b8a) (w 0x1e4286429d8092 0x2b4026829d09ea 0x12601889970092 0x209a03cc013113d))) (q (q (w 0x2d5c4cb8761031a 0x27fc00740ad801e 0x1242056cb57015a 0x2c3c6a482150536) (w 0x13d42ae85810f46 0x2b4018429b8ffa 0x116455f8b24815b 0x36c369820f050a)) (q (w 0xc74445855b1802 0xa6a14ec4f5004e 0x171414e8b1f0ab6 0x265c51a85bf0c1e) (w 0x18c465f8c748537 0xa6c27a85bf12fa 0x2b426484b5098e 0xc4024899716ae)))) (q (q (q (w 0x313425880788093 0x5c03c40ad8982 0xa6e4c2802680f3 0x25bc43d87531049) (w 0xc451a829b001e 0x217214dc0271a3e 0xcc013829b0b72 0x1a8c5d0429b932e)) (q (w 0x1f9c13a829d838a 0x66c42f42b9997e 0x3c41087e10c22 0x1f14446431d8b7e) (w 0x1c3219bc19b0faa 0xcdc3e4882f0dca 0x88c1ba80250166 0x2e8437a85330f16))) (q (q (w 0x2ad40e0828509fa 0xae41d48483043a 0x32fc574896d0006 0x28d400781010c22) (w 0xe27a831d0b7e 0x4043f3829d16e5 0x13d45bc8a35114e 0x14c410780da843b)) (q (w 0xa141ed8b251a9e 0x92427a86b118fa 0xf6c49a854e81b7 0x36c0e2829d09fa) (w 0x229c5bc821d0906 0x28d427a80030492 0xa6c01880490066 0x215c0ae40038d3a))))))))) (q (q (q (q (q (q (q (q (w 0x2d5c00140338746 0xa22001c5b10062 0x158c4bd404989ea 0x83e00982da81b7) (w 0x87627a87051629 0x24f40f78caf1375 0xc14584190ace 0x12dc265807883df)) (q (w 0x12cc26280788513 0xa763e788df0537 0x105415cc95700f1 0x2acc1e083cd0b0e) (w 0x17141ce836b1512 0x8b426842db8b7e 0x2e4143849b1412 0xe042a6845f0186))) (q (q (w 0xb6c34e897d00f2 0x13d457485f91676 0x184c16483c105aa 0x1714001828b0b7e) (w 0x30e080800f0252 0x30c1be8bcd1629 0x4a430982c90782 0x1714001828b001e)) (q (w 0x19e40e340c38b7e 0x30241be804907ee 0x26fc12282070aa6 0xc14580c30c62) (w 0x30e2df84f50d3a 0xf042df8ad91629 0xc1458bdf0592 0x8b62e2800f0252)))) (q (q (q (w 0x9161df858714ad 0x320c0eec28703b9 0xa5c1e682e1002a 0x32b4620822d048a) (w 0x2fcc59c82c90782 0x17142df80c317be 0xc145812909ea 0x30e0138789001e)) (q (w 0x8b6007894b0005 0xa122c18f001d 0x1e2443642d5863e 0x1a74122870905aa) (w 0x5ec4134245804e 0x16fc63c86130f02 0x1eb434e8abd045e 0x9c4cb887b0af6))) (q (q (w 0x8b444242d5848a 0xa0216dc2d50d3a 0x2ad45b788ef017e 0x13d41178b1f0b7e) (w 0x2fe2b884550d3a 0x20ca170c7c300b2 0xb844568bdf031a 0x91416a82db045a)) (q (w 0x3522116c69d001e 0x3494345858114a6 0x13d466d8b1f169a 0xb242df869d0f7e) (w 0x1714001828b17be 0x2512122c00f0252 0xfea16ac45505ae 0x2fc318856f137e))))) (q (q (q (q (w 0x16fc1228b5f115a 0xa2c22a82d5163e 0x2fe271869d0006 0x1e7465085dd0091) (w 0xa2c00781290592 0x91627a80c30006 0xb5e2b289530c61 0x9c1438ab50af5)) (q (w 0x31f2143cb1f09ea 0x85462081b70092 0x2fec34582d7050e 0x138c5af8245137e) (w 0x13d434e80c30f7e 0xa1e2e285bf163e 0xdc469280330489 0x1a743df828708ba))) (q (q (w 0x17142df8b1f09ea 0x2b9c0cc871e848b 0x32841ae896d0496 0x4a4164803317be) (w 0x30c27180030516 0x2c7c27a800f0d3a 0x1a8a143c5c50b7e 0x18c428489570ac6)) (q (w 0x942c0854f1352 0x6f45d0804909fa 0x16fc1228287137e 0x1a7427184f5163e) (w 0x256c0fa8362848b 0x184c2b2834514ca 0x1da405f824483eb 0x2b9434040bf8d3a)))) (q (q (q (w 0x153c00480250446 0x3c4be8c7d043a 0x87627a80c30d3a 0x1ac410a81230cb9) (w 0x87402481bd036e 0x15943cc84631a4a 0x13d465f896d163e 0x303c3bb84e30186)) (q (w 0x1952122c003001e 0x78c44a83751316 0x25b411e428781aa 0x31f40f7840305af) (w 0x17144f581bd036e 0x60c0cc82450e1a 0x138c34e82870f92 0x13d425180d508c6))) (q (q (w 0x20842b88b1f0aa2 0x30c001800f181e 0x8f432e8a0883df 0x8740248403036e) (w 0x3c0cc870d0f32 0x13d458f831712da 0x2c5210ec4e30186 0xdd432e8ba118d2)) (q (w 0x1f2429a863103c6 0x1a74145821d0b7e 0xc06a846309c6 0x1e640618821001e) (w 0x15c458f855109ea 0x7bc081810b0eee 0x3c60784a3004e 0x24441741ef8006)))))) (q (q (q (q (q (w 0x303c01384f503de 0x303c3ab8003001e 0x24605f8003001e 0x294c5cc84c71059) (w 0x2d7c1648d250cee 0x1e6422a82d50b8a 0x3c09488230eae 0x24604880030516)) (q (w 0x294c5cc84c7002d 0xf942d98b7a83df 0x8760f786b107b2 0x31746a484011641) (w 0x87400c8a5318ea 0x115466d8b5f0202 0x8f669284f5004e 0x8b4048819b001d))) (q (q (w 0xcc1fd8ca08123 0x13d458f85bf045e 0x2f7c34e80030516 0xa2c0fa4033937e) (w 0x13f20fac4f50006 0x30c001828b005e 0xd04691402f89ea 0x18a42ae853f12b6)) (q (w 0x1e2c1d182d6845f 0x30c34e822f0492 0x8be0fa802f09ea 0x2934291872d0aed) (w 0x329a122c00f10e6 0x16142ae853f12b6 0x10a4122862917ba 0xbc299822f0e26)))) (q (q (q (w 0x138c001828b03ea 0x1e940f08b1f0aa2 0x8bc0c1877c845f 0x8be00780330eba) (w 0xa4a122c1830f09 0x2c540d6853311d6 0x148c0f183751742 0x2c7c2a884f5084e)) (q (w 0x128c001800f01aa 0x6b45b386fa83c7 0xbc29989eb0bb6 0x3c06a8b1f09ea) (w 0x912017c4a30006 0x4045e8876503ea 0x78411781e3005e 0x13d40078033017e))) (q (q (w 0x60c3b841e3963e 0x2c7c2ea875103ea 0x8be007810103c6 0xf5c66c887106bd) (w 0x1d3429582e718fa 0x1a74117802f0586 0x30c0198003017e 0x8be58f84f5001e)) (q (w 0x8bc3e885e7143d 0x78c019834f004e 0x287c01787d0845f 0x78c117862917a2) (w 0xbe27a8033017e 0x17540fa81830ef5 0xbc3d0875b0fc2 0x30c0078091163e))))) (q (q (q (q (w 0x2c5c42f402f845a 0x268c1dc40338186 0x195c49586a51422 0x24600780030caa) (w 0x15ec27a81f515d1 0x196444a810b0f02 0x1f543d680270cfe 0x3c01988690ec2)) (q (w 0x148c44640bf8006 0x225402c8ab70122 0x2b443c0810b0b66 0x2b541c883a31116) (w 0x12469b879d000e 0x6b41738bc71742 0x16c05f8a11117a 0xa2c01387610faa))) (q (q (w 0x3c01984630186 0x2c5c43484f50006 0x2d7c0f786d28067 0x115416a89bf1026) (w 0x2c5c3d6886d0ec2 0x872019c03309ea 0x115416a823d1026 0x2f1a024c4f5004e)) (q (w 0xc1458d83037a 0x16627a80c30d3a 0x225429182b10ee5 0x19f433286a904b2) (w 0x24ac349867f0cb2 0x2992048c2ef117a 0x2ec05c81b7156a 0x360c02c86b1178e)))) (q (q (q (w 0x1e0404887d51a4a 0x3544a4849d0302 0x22342b2804910da 0xa2c65f8bd115d2) (w 0x217c27a800f004e 0xbbc3b087ad0186 0x1c240018033104e 0x265c013857b0d3a)) (q (w 0x21ea001c22d005e 0x3c00189970336 0x3c5838824801f 0x25bc013857b0006) (w 0x3e17b83888007 0x3a013c44309dd 0x35ac0a5400f819e 0xce15e8030805f))) (q (q (w 0x203c024c5af1035 0x2460018a2280b3 0x324205dc5af1069 0x48c24340bf8006) (w 0x16cc40740c388ba 0xc0f7c5af03c7 0xbdc491841083eb 0x8b60018690843b)) (q (w 0x8be09181250ced 0xc3eb85b70f8d 0x9161838030847b 0x1fba124cc1d075d) (w 0x31d459042878006 0x10644bd42b18536 0x47c09a42bd890a 0xb5e4fb859285ab))))))) (q (q (q (q (q (q (w 0xd1416dc123145d 0xc1e07b8a8c85c3 0x1f7218bc0ed1175 0x8f63e3823d0b5a) (w 0x214a18ec3971825 0x22c42d80a90082 0x239454643378836 0xe1e2f1803086d7)) (q (w 0x17fa07cc0f90061 0xc21c4c5611736 0xf8467a40eb81d6 0xa161428030872f) (w 0x346a15bc2b70061 0xc21d3c9770c32 0x6fc01843118622 0x6d60da8030837f))) (q (q (w 0xc2153c2a70061 0x22dc01842ab8556 0xaa615480308773 0xc217cc2f90061) (w 0x3cc0184305860a 0xab6156803081e7 0x3f2157c2af0061 0xa2c07f40fd8516)) (q (w 0x3d607a803081ff 0xc206fc0df0061 0x3bc01840e781ce 0x3ee07d803081df) (w 0xc2151c2a30061 0xaec01842b5856a 0x6e60dc80308577 0xc214cc2990061)))) (q (q (q (w 0xc0401842838506 0x6ee0dd80308603 0xc20e0c1c10061 0xa2c16641c5838a) (w 0xb2614582c8859b 0x71a165c28b0595 0xa2c18d41c78516 0xa9615280308637)) (q (w 0xc218ac3150061 0xa2c06042ff85fe 0xefe50a80308183 0xc21e0ca1d0061) (w 0x266c01843c99276 0xfee4b88030879b 0xc21ffca190061 0x1cd401844039202))) (q (q (w 0x10ee54c80308853 0xc222fc8d70061 0x256401844719576 0x11ee435803088e7) (w 0xc2241cb310061 0x88401840c5818a 0x12462e480308443 0x20e224dc28b1771)) (q (w 0x2b3c01844c58516 0x13e63e5803089a3 0xc2134c2690061 0x28cc01845099472) (w 0x14ae5e480308a3b 0xc2172c2e50061 0x1d640184531987a 0x15364e780308a6b))))) (q (q (q (q (w 0x30d21bbc3770061 0x2d4c01845538516 0x15be32280308ac3 0x4322bdc7930061) (w 0x280c018410d8516 0x161614588368b03 0x33ea0d4c1a90061 0x30c401845878516)) (q (w 0xc2618480308b27 0xc22d8c63f0061 0xa2c3fa45c193b6 0x175e69f80308b93) (w 0xc22eecba50061 0xa2c6a643138626 0x17966a180308bc7 0xc22f3c28b18f5))) (q (q (w 0x1edc01845e9977a 0x183e6c480308bf3 0x126230fcac50061 0x2ffc01844998516) (w 0x18ae14587ec8c53 0xc231fc7ff0061 0xa2c0e84641982a 0xa2e3fe803083a3)) (q (w 0xc208bc1170061 0x84401840e381c6 0xc64dc80308423 0x191643a800310dd) (w 0x357a0b6c16d048d 0x1fcc328424789ea 0x27241dd465186be 0x131c03c465983d6)))) (q (q (q (w 0x16dc4054679896a 0x140a340c00310fa 0xfce29e859707e6 0x1692017c60b005d) (w 0x2bc2348c5d30506 0x251c172442f885e 0x12540a2469785fe 0x10bc5f187ee828b)) (q (w 0x13ca278c4f11646 0x135463889c7191a 0xe745d48b2689ab 0x23d457c85f489e7) (w 0xd3c2fb87bb1162 0x12142cf8b3a8beb 0x46417f469d873a 0x16cc45942118422))) (q (q (w 0xf9c2b880788d5b 0x5c5cb88d487cf 0x1ade3ec84b9095a 0x22ec1e38bc11849) (w 0x10bc54f84550702 0x12e4256810100f2 0xf9c27086b70fb2 0xf1e3ec84ad0972)) (q (w 0xf9e25784bf153d 0x21ba256c5d10bf9 0x16b440046b78b6e 0x1afe00188310d73) (w 0x18aa36ac6431069 0x169c40d462b8006 0x1c7448f8a728daf 0x240c0b046d98416)))))) (q (q (q (q (q (w 0x1b7e105830b0dbb 0x238a0d7c1af0431 0x2bb210cc97707ea 0x191e323848d023e) (w 0xf3a0f2c37d03c9 0x1a0444146e59a1a 0xa242b483028deb 0x15a62e585ed0bde)) (q (w 0xaa22f7c1ad1299 0x1bd2380c31501d6 0xa141544705966a 0x6ac580892c8e27) (w 0xbdc40c4715907a 0x94c2aa471b8eaa 0xfdc209820e8aab 0x167c1c084fb0796))) (q (q (w 0x20f40d58b0108ae 0x16dc40b47158e2a 0x2d9452880788e3f 0x25041c08d790972) (w 0xe0c41e86b100ce 0x48448747298e2a 0x1cae0338b9104fe 0x1c541c1883d0d62)) (q (w 0x5f43c3472d8702 0x16fc39ac88f0ece 0x1d062db88288e73 0xb1404487439002) (w 0x25840b887390e6a 0xa6c2298079092a 0x2e44209804b008e 0x20f4358872900ce)))) (q (q (q (w 0x1cb41c083170706 0xf2c38a894107ea 0xe0c41e86b100ce 0x19c1e783810e2a) (w 0xe0c1c0883d0d62 0x19c1b7404b8e2a 0x1612162c3cf078a 0xdbc1b983cb00fa)) (q (w 0xe041df883d0356 0x190a229c7150706 0x140c12480c90112 0x2af42df85c50b12) (w 0x2e4418b846317be 0xfd400984b3092a 0x20f41c182c50862 0xe7c38a89410356))) (q (q (w 0xe0402580670796 0x2244d386f48113 0x19c5c883cb073e 0xe04395838108a6) (w 0x134c03e85528113 0xdbc1f283730796 0xb141fa84470112 0xc5c4a083830096)) (q (w 0x6ac41e8715077e 0x14ec6a4404b8702 0x1cea044c4d30fb6 0x3263af88851296) (w 0x16fc3b381930e39 0x1d9a124c44b0b12 0x17143a282c5831e 0x12c124830d03f2))))) (q (q (q (q (w 0x1c5c0c5873c8493 0x111c02582490ec2 0x169427a827f0896 0x1fc2c380b90916) (w 0x124c45d802101fa 0x112c218808908ae 0xf2c1e283f5088e 0x2c9205cc04b0702)) (q (w 0x115c24988bb034a 0x335c5f984d3034b 0x1d8a124cb81075e 0x16a439f430d8b52) (w 0xe0e025894b062f 0xe044858cf30111 0xe0c6c383bf89c2 0xc36271839d061a))) (q (q (w 0x32429d8b1504fd 0x12c1c085ab061a 0x12ec60f40c98172 0xc3412480b8861b) (w 0x2a8413f42498192 0x9fe6bc83810d66 0x9fa186c62d1645 0x92612484b90b56)) (q (w 0x1d401084991175 0x16a444440758702 0x9241e3839d04ff 0x1d9a064c0b90192) (w 0x16fc3a288b1001e 0xf3c28185330b12 0x12c1c080210056 0x2f140d580b5178a)))) (q (q (q (w 0x3e06483c7077e 0x861eb8bf3075d 0x164437d85331895 0x71c14a81f70c92) (w 0x10641868beb1062 0xebc1e180751702 0x2e424e83811912 0x1d9c0258745001e)) (q (w 0x71e06488b1035a 0xe646ab81a50111 0x32405c8021038e 0x324441864b001e) (w 0x6344184021801e 0x30b41d78b81061a 0x1d143b3802119ae 0x32405c804b0702))) (q (q (w 0x186c2c64021801e 0x10645bb8b810a76 0xc64483af0786 0xe0405c800f0042) (w 0x79437e84d2801f 0x200c0e8859f00d2 0x1c2f385e31176 0x3e0258381001e)) (q (w 0x167c22c8ccb01f9 0xe04007847508fa 0x2e3c009400f8096 0x13141b881e500d2) (w 0x30645cc859f08ae 0x3c1c081ab08ea 0xdc42188d008043 0x6ac22c820f098a)))))))) (q (q (q (q (q (q (q (w 0x10c41cd40698702 0x26f442840b98026 0x7e40f885c70a22 0x112c2c1858900fe) (w 0xf2c1e2864f09f6 0x22ec072836f06e6 0x2e402581ab00d2 0x3c01084c7096a)) (q (w 0x1d437240698702 0x3c01084b500d2 0x15ec1ef400f8702 0x20c2cf820f0172) (w 0x6ac07c89111176 0x861c0800f0b82 0xf1423a84470111 0xdbc1ec83df06e2))) (q (q (w 0xe0400785c10356 0x10f468540218042 0x167c22f40698172 0x1a401040758af6) (w 0x8600780750702 0x1d41f28b69174d 0xe0400785c10356 0x203a034c02108ae)) (q (w 0x16dc397407f8b52 0xa8c28140838e7e 0x1a42df85c50b12 0x6ac03a83e51a16) (w 0x8422b88bb0b82 0x222a007c381001e 0x862cc85d103ca 0x1ac2034c5ab1015)))) (q (q (q (w 0x3c5e284d101ce 0x1d630a8b46801f 0xab2044c0350c79 0xab205cc311037e) (w 0x21421c40c98382 0x4945c340e584d2 0x3f615e82b081cf 0x2dc20d2c42f09d1)) (q (w 0x5820d5c6eb0c92 0x298a0dfc08501ea 0x50c49b41c7884e 0x90428941d188b6) (w 0x13a45fb857483e3 0xe5a0fbc59b090a 0x71415641f98006 0x92641f846a841f))) (q (q (w 0xa5654f855f1a0d 0x14326819d00b9 0x207c1da8035019a 0x6c40d24005884e) (w 0x2416f40358c16 0x696160823c80bb 0x22720d8c9b708d5 0xc3d8878f0b66)) (q (w 0x1e3c35642a38c4a 0x18942db82a30f76 0x30448a42a38b5a 0xc61d42b1969e) (w 0x16e438242df8e0e 0xe0e42186ac861b 0x8f4036806110a1 0xe6612782590152))))) (q (q (q (q (w 0x11421b5c0f706d5 0x2221cdc3e107b6 0x6e1de83b50036 0x26b2044c9d3148d) (w 0x1bc6248503018e 0x33f43a243af870a 0xefe2d68744877b 0x24ca1e1cac91011)) (q (w 0x187441742c18582 0x343518af4878b 0xf6e0dd823c879f 0x3121f0c09918a9) (w 0xdb412282f9028a 0xf0427c81a90906 0x3ce07982b705aa 0x8f20a2c6130921))) (q (q (w 0x16b440641a98406 0x224c0a2888f0407 0x7142c942d599d2 0x11cc30042f981de) (w 0x16c411d44198c32 0x2c011861f0832 0xadc07782d50272 0x1ac408087b285ab)) (q (w 0x214442282b70a12 0x106615b85b10a12 0x1b4a218c0df0e25 0xadc16a84190a12) (w 0x168415442d58e0a 0x4845e081368553 0xb5638282b705aa 0x282c14083910911)))) (q (q (q (w 0x1ecc08b441993b2 0x164a08bc2b70202 0xaaa21cc0eb048a 0x1b5a21ec0df050a) (w 0x1d52225c7950f66 0x1ac21c870b0326 0x106448440238046 0x37c40a85e905ce)) (q (w 0x3cc360844b0786 0x176415b88070046 0x1fa011c23d00a2 0x8c01f8041127a) (w 0x1b0403d807e8047 0x16b4011806700e6 0x1902011c2d50e0a 0x1c9c6a94041860a))) (q (q (w 0x1ce2d6807e80cf 0x3ce06f80ef0d81 0x44090827500e5 0x16b407980ef0e0a) (w 0x113c1ab81768023 0xadc09c40f3812a 0x852008c0230022 0x328c53c4023900a)) (q (w 0x46008860f11b6 0x46c09081a30d61 0x1c421486b08347 0xadc0d1813100ca) (w 0x9d608086508347 0x13424685a30061 0x1e341ab81b503f6 0xa941ad8c668063)))))) (q (q (q (q (q (w 0x19401882750426 0x3bc06f86b10242 0x40415b85310346 0x16b423588088063) (w 0xb020d1c8f901bf 0x4438280310376 0x19405382088377 0x6ee38280110376)) (q (w 0x6ec00580411555 0x29e400887050062 0xadc2e283188023 0x3cc23d40318022) (w 0x4844284041856e 0x51410640f38236 0x18142ce83fa8377 0x6ec2b28aab0072))) (q (q (w 0xc1419f8213056e 0x1c1401881450f76 0x10438e41bb8022 0x138c0be81930f0e) (w 0x122c48c87670f76 0x1eec15b843110a2 0x6ec17c80f3022e 0x44018814505aa)) (q (w 0x5143dd87b30e0a 0x3312008c0110062 0x1bd440b870f0752 0x10663b80108063) (w 0x1c2a08bc5ad1029 0x5164068775030e 0x16d20c3c5af0c89 0x4602080110006)))) (q (q (q (w 0x203a020c0031929 0x16dc3ba41938b5e 0x196032823c8377 0x2920fdc5d50479) (w 0x9c45a580b3082e 0xb7a104c06b040e 0x7fc11e42138b86 0x11fc03d806683ff)) (q (w 0x2924209859480cf 0x185c614855919fe 0x2d34283888a84e3 0xd342cc8d0284eb) (w 0x15642568274854b 0x9d63d68a490c2e 0x1eb41a1874f0fe1 0x8215bc003111e))) (q (q (w 0x9d43d682711676 0x156415b85ff0b32 0x3d415640218c2e 0x12541fa800c84eb) (w 0x5840ac81110166 0xade042835906ba 0xd8a118c2730461 0x2262160c617067e)) (q (w 0x1b7216ac5150a3e 0x82c188808b017a 0x5843e085e4817b 0x83e07a820e85f3) (w 0xc160c6817b0e49 0xc161828d410e45 0x2cb43c081810e79 0x32ec353873c86af))))) (q (q (q (q (w 0xd6e3818d4486b3 0xfee3c381810e89 0x104e3b3818d0e89 0x1d8a20bcbe90e91) (w 0x16d440544198b5e 0x19841078c788853 0x1ba44ec83bb0722 0x158411e805b067a)) (q (w 0x1b82107c3b1048a 0x83c06a85bd0346 0x16ac40584270f2a 0x66c40088090a3e) (w 0x60c3ba85d90786 0x1dd20d1c18f0eaa 0x29e44d7820f8306 0x16a440781a31032))) (q (q (w 0x68e40b819b1002 0x5dc054808b0681 0x1b0402f809502de 0x8ac3ca830f13ea) (w 0x2c4c58286c082df 0x47c0b7822b0596 0x5dc0a688048863 0x11c069805f02e2)) (q (w 0x121c3f5836f1816 0x8ac08f80290916 0x9041d28c26808f 0x23402f81771872) (w 0x316c0b086c10132 0x10c418a80eb037e 0x1e54115816f008e 0x8a023c11f10b2)))) (q (q (q (w 0x5dc53a813d029a 0x1e54335804702e2 0x2e7c04a805f023a 0xf8462d402380be) (w 0x1b0403b80e9010a 0x8c335822b008e 0x12dc61c40238f2a 0x4041b640478996)) (q (w 0x53630a84e8823b 0x5b20b7c11f0919 0x111c21740438086 0xa1e308828682db) (w 0x33521b6c1010b99 0x12f454a43d787ae 0x10be0018ada87c3 0xe2218c0110e5d))) (q (q (w 0x14a433a40398202 0x112e29386368873 0x822227c5170aa9 0xc5494209800e) (w 0xdde305837688a7 0x261a00ac01501c5 0xcfc6c040e38006 0x2e00580e488af)) (q (w 0x55a072c1010ad1 0xb1c11e415785ee 0x9ae135823c858f 0x8f2136c26d0479) (w 0x6d411e426f84de 0x97e12f823c836b 0x8f213bc2770479 0xb0c11e427984f2))))))) (q (q (q (q (w 0xad615a823c8587 0x8f213dc27b0479 0x98411e426384c6 0x7ce0f9823c84c3) (w 0x8f203bc0770479 0x1c411e407d80fa 0x1b6036823c80e3 0x8f2030c0610479)) (q (w 0x74c11e41b98372 0x7560ea823c83a7 0x8f20ebc1d70479 0x6f411e41b7836e) (w 0xaee15d823c837b 0x8f2019c0330479 0x7f411e42018402 0x8f60f089ba83fb))) (q (q (w 0xb32167c1e1059d 0x78416442cd83c2 0x7860f082ca8593 0x4741b9853b09f5) (w 0xb7a08ec68b0d62 0x24a2165c5af0b4e 0x1a3c61486c5157a 0xf641b786b10596)) (q (w 0x1712165c3df07ca 0x1f41e543d9858e 0xf960d287e88797 0x19dc00c861704f2) (w 0x1ac408e82ef05ee 0x476120823c8033 0x142a120c1010595 0x1ac42ac810106de)))) (w 0x165c68f06e6 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,67),(1,2040039),(2,245449061981886955979799796570446642157862618759602180),(5,631422265453843926784230334516),(6,119860593524869),(7,968391031362994228),(8,12953264180),(9,119860593524871),(10,9408555636254152204340),(11,119860593524883),(12,5172415587750704074399627444920360),(13,8296317647994327530687072294838290),(16,9408924972110694588512),(17,76472675374176390186410038),(19,1153045214430601361),(20,1148557009912299682),(23,9408979020254428274903),(24,1116976829288087638),(25,136901613223976),(26,9408979020254092689609),(27,138555177050236),(28,1080990918591586436),(30,8523377657286786998407),(32,136904231084128),(33,113262516691087),(34,113260906135695),(35,1139532215585316918),(36,17046495286),(37,14295834777),(42,99135754491495030840303621),(44,17047535670),(46,86871620378757),(48,79723788034088),(50,84121834545192),(51,69823399088004176815374468),(52,14362288182),(54,79723788017704),(56,84121834528808),(57,1884281),(58,1148550411231813822),(59,84122371432488),(60,131956026753228),(61,1040449724912705683),(62,110511187370024),(63,15436030006),(64,1139534415212847257),(65,15436283928),(68,62645041786282901234557361720662818864),(72,136905304825968),(73,2031743),(78,1144051210724032608),(80,1148555359034024095),(81,62266690256615168531366022),(83,14429659283),(86,1080987620459790493),(90,968391028745871492),(91,111225344864155832655675433),(92,6567820099297731452980),(93,139650862473280),(94,52291871576608168582717492),(95,136902083600448),(96,12013756469),(97,14429708435),(98,968358592548855860),(100,846774598091571252),(101,1134992876326625345),(104,9150287705672744869909),(105,522459663867091640850098307217),(107,1387177410411536413),(109,1153061709319823567),(111,1531340429659439124),(113,77077876509571710413439166),(114,77380661434356522011582621),(115,968389382498410631),(117,86321931657268),(119,84122639835188),(121,9150553418602596302968),(122,86321663090740),(124,117108525670452),(125,117107988668468),(126,633902378470248618427038736594),(127,7822104116319625445429),(128,163),(131,14647012062339038109700),(134,77380661159608901960958005),(135,1153027619828392103),(136,932341889620869256),(139,16107118704),(140,1148514122918477969),(142,105014568730665),(150,1481734860644581396),(151,127008022716548),(160,1126020867819806867),(162,123155906691126),(163,116010960257179),(164,995397782834733202),(165,9408979020254428274894),(166,1148550411231920336),(171,4612100396326914007069),(174,131406069620886),(182,123709689569481),(183,968389381894430873),(195,116556756353108),(201,15436079158),(207,2150093891843227276655378194169872),(208,15089819494550180372486),(209,74961222744554350787870745),(210,106115288473640),(211,69823399128566814393819289),(212,828759099466383400),(213,13909408028264029921305),(215,89464532510094128935411720),(216,227806659595640129534912806932),(217,1315079681447600132),(218,95118829191208),(219,11611185192),(220,90718635196456),(221,10604044318),(222,11074052136),(223,8117414155483543019572),(224,11611185204),(226,11074052148),(227,106390084321065885277790281),(232,9335043413626007806109),(233,96218475716648),(234,127005338427432),(235,127004801294376),(237,15033172055),(238,1017926779175133331),(239,126455716831366),(240,1116998273119723561),(241,15436079206),(242,132506319429833),(247,1884287),(248,8781690634857772212399),(249,101716705206312),(250,2039935),(251,633901168695811223512527069384),(252,136903896260808),(253,140204444229672),(254,792724804889280552),(255,828753601908244520),(256,828759099600601128),(257,15033376864),(258,1436706559140151340),(260,58337054081508224680427653),(262,16644882552),(263,86867928596505),(264,631398387398010097933592174644),(265,68010121093121211617968230),(266,102266259734690),(268,140202833715393),(269,1878069770264682541),(270,563000534513197081),(271,9408852893623251124383),(272,828760198508224564),(274,1040455772227010695),(277,990879339733262483),(278,136903425777748),(279,7932964730244871258176),(280,72846488364282292471103628),(283,14228070484),(284,77078282337941328869294242),(285,2081016),(286,95668719894569),(288,9798992004),(290,106115556941876),(291,127007083233413),(292,119998431797099967476572166),(299,111225787599515054718165033),(303,106114751782952),(304,97318524297256),(305,132503030849576),(307,1139543209829343394),(308,631422264347052794260856381492),(309,106114751766568),(310,97318390079528),(311,132503030833192),(312,77077913371525312981508258),(314,6936777502618954014772),(315,106114751537192),(316,132504104607784),(317,132503030603816),(319,126458870571104),(320,80273342496881),(321,12550823988),(322,12013690932),(323,1148554810285105371),(324,1139542661952815261),(325,132506654711860),(330,5192928280800687553055973053112482),(331,1040455772696813703),(332,103916265431092),(333,1139542661952872654),(334,5192928284428276740701096485855394),(335,105559626268697),(336,17046683751),(337,139103321989175),(338,9408924972110090723521),(339,846777896962129972),(340,1022420481855356980),(341,828760198978109492),(342,846774597487591476),(343,846777896022474804),(344,9335070438522575577141),(346,106115287646248),(347,636359517689484320943453044869),(348,1080982121895002310),(349,101715093651496),(350,9445881522746920943823),(351,1013429776416292997),(352,77077913200374231879483554),(353,136902151184424),(354,1116978477548707865),(355,136901614051368),(356,864792843481686057),(357,1040411787265081470),(358,1116994422614433833),(359,1116998273120534569),(361,139654621610104),(362,1117019159009239113),(363,940911810001746959790855135324),(365,968378384160891027),(366,860284847150874779),(367,981897982155620454),(368,9408807857625299656851),(369,9445881501855931441307),(370,77075441242078467832651828),(374,1387155418836803613),(376,1697925786579247149),(380,5172571588446711140951438570602548),(382,1148538315798208669),(383,851275997957562420),(384,139100906020916),(385,1139514621251829917),(386,86871888822337),(387,990910129816969349),(388,8855504620655411175476),(390,1753143),(392,103915459944500),(393,1139508573870653492),(394,139100905775156),(395,126454038732824),(396,17047683192),(397,9298023808194401632309),(398,968387732828315801),(399,68725181423645),(400,562996686692261908),(406,1153061707843231934),(411,69520614221783755847344273),(413,311992928758686608703401328670),(414,206716306792489),(415,1148524020670759074),(416,869299742987010207),(422,1148544913740849359),(424,7674552683927042113669),(427,123155906756673),(428,123155772538945),(429,123155906691137),(436,262470492295739760873408970758),(437,968391031698727045),(438,1139543210366345404),(440,950348591616016516),(441,124804368744580),(443,9408979012003527122996),(445,140752589553757),(447,923348437818286213),(449,1139547058119573559),(451,1013428127953821748),(452,77380661420846272885686447),(455,954875284611965060),(458,15053002578593220976646),(459,126458535796936),(460,5030399104025886063096356072333361),(461,1080984321119551632),(467,1148541614467702977),(469,76168082704488503928430646),(470,1035941177416278150),(471,497701467544257804522291429461),(473,732891938021799531370334461990),(475,544757999522153730336105742449),(476,828757449729155124),(478,16644243480),(479,136349642842136),(480,968391031027605556),(481,1135023660840230966),(482,623994323171292798251346698293),(483,123709488275657),(484,9445872477611964604468),(485,905332389907210280),(486,1139514621251829812),(487,1085487370789486725),(488,16980582641),(489,990910129816969369),(490,15053020595190753755202),(491,1085494518420775117),(492,16711360552),(493,11073388584),(494,99136086640987943144570948),(495,932334193106534532),(496,1013427027636887697),(497,86867928686646),(498,633902376256351068415522447400),(499,76472860120872193237770402),(502,1711436583582441549),(504,229256563695693),(505,1153054009516753060),(509,1116979579208007745),(511,1022420481855488052),(513,968361341596360756),(516,13577312602189103489072),(517,13577312604388730724400),(519,140204712927422),(520,1387177408263856153),(521,1116978479696379969),(523,139653413011480),(524,126454307217436),(525,126457260597391),(527,8892402623948269338766),(532,15436791862),(534,8892253978219175354504),(535,9445881521099935449294),(536,106106496385048),(539,123149664829465),(540,38085258954455229361668140),(541,8117535783463230349364),(542,828752501658509364),(546,9372067487464949088280),(548,1148554798539653145),(549,4132561606655657492524),(551,13577312601638340780073),(553,77078319285472674971123902),(555,9445881504053746565282),(560,2398355985748044677140),(566,186930197864468),(567,1153061704084742294),(568,633902378027297046286929469492),(576,16711688345),(583,15385147559110341468186),(587,38385793119740276307787796),(589,1135012671898640437),(592,126456723087424),(596,1711436585461522509),(598,140754603065563),(618,9445849982155426603128),(620,13614165527149926465544),(621,833231906056503320),(623,1148557006959247517),(627,15385147560759206092853),(632,1153061707440644297),(633,72544072541028086879649945),(635,5132063720527172475002407752269997),(643,1153054011731583152),(652,140203907670151),(654,828746453807570996),(661,140204444229684),(662,9408979020801700765858),(663,8523364137139640197273),(666,77380661434325730854076468),(667,9408807865324162769049),(668,1639371844329504812),(673,9408979020804250935458),(678,9334881253798960111668),(679,1135039063399170220),(683,13503584176538181550126),(693,9372026984761090752713),(694,1080995317645164718),(695,1139511871331786804),(697,1071983719337214118),(701,124258303909940),(704,1148557009374953524),(707,5756068781163868618805),(709,1783483730447679532),(730,1884247),(740,1711473419906539573),(743,9445872497402972487837),(747,1062973770631782452),(750,1017926228882333748),(752,563009332753899549),(754,1080950232232017972),(756,6936804515419081547828),(759,6087988544859135189012),(760,77380587431177754084917405),(762,631424382144263702471448166520),(764,8892402629997194018868),(775,138548733771828),(783,1130504672546816052),(785,8301958157964865077381),(788,138546787024920),(789,571993284996929368187349442613),(796,1787965337157812228),(797,563000535318700052),(799,9445602264932588593204),(802,116556286443604),(803,68312352557032067629801625),(804,3547445),(812,446499651663900788226638423720145010892808),(813,3547417),(814,1148520719988269206),(815,3350821),(816,14430027955),(817,16711360564),(818,3481897),(820,3547433),(822,911223011752229737491532685329),(823,14610298737421724516418),(824,11806479192865823432752),(825,16644038776),(828,1080985420899664029),(829,123709823770823),(832,16711860310),(833,3383607),(838,6789117975588439728263),(840,1148542163887808564),(843,5172559195142712139902418035023924),(844,3547457),(845,8892344050210917417096),(846,1148544913002586313),(847,16913186940),(849,119860593467525),(850,3481929),(852,96718677764131257546350633),(853,13540387581146570522690),(854,139654620708919),(855,262470492037476332793191841836),(856,131951194325124),(858,229254349103124),(859,126458064961591),(860,12885893184),(861,17047535742),(863,15503720512),(865,17047683126),(868,3514721),(869,684627416702812184),(870,99135754491495030840434713),(872,17046896664),(874,17047224384),(876,614076596539625614927100575760),(877,3481969),(879,58337054081510423905058956),(881,563016480854868028),(886,77378373754333815016538269),(887,1387177409069359124),(888,140203705983135),(889,118211795779732),(890,14362280022),(892,4612172453920750608413),(896,9334881261495541506100),(898,1753174),(899,1117012568181407864),(900,138555176222816),(904,1153054011731747021),(909,1134992872098414645),(911,16643981415),(921,9445881516149381390512),(928,126456722620471),(929,15436611648),(934,4612122914324513988633),(950,623989487689469876100127727749),(953,89464347903039054343880729),(956,9408924972110761762992),(966,1148524020670759033),(968,8892267487368790024334),(971,1148550411231920335),(973,8486470663288825380998),(975,9408924951217557463185),(979,1153060609002791125),(980,140204713058492),(981,1148557009912176828),(983,16980582625),(988,123708817088669),(990,140204713033953),(998,896320790122840199),(1009,32071479521656860587651390155357560972),(1010,631424986422634005957142962326),(1011,14698602646),(1015,1153061708447400155),(1020,1148532817837670579),(1021,89469218532590681822986281),(1026,860283745827127432),(1039,99136086640987943144554504),(1053,9408807865323961442454),(1055,14647097636781151133702),(1056,140204713058524),(1057,17114833089),(1059,869296994543485073),(1061,1148550411634532553),(1062,7932816108708321951878),(1064,1116972980930379896),(1065,1035942826683719814),(1066,1153060606586691772),(1068,1139531116677685405),(1069,7674638263315883761806),(1073,1080990367828746281),(1087,140203706310846),(1098,84627943648308485461057558),(1105,9408924951215812632733),(1106,9150553421901131186296),(1108,13909313449923613081608),(1116,1139528917520195732),(1118,1387155418501259289),(1119,3416445),(1120,131401304367238),(1121,140754603065555),(1122,1040449725517127830),(1124,66498963570875804693971084),(1126,1148557009912430812),(1127,118211594150041),(1128,702645110458204181),(1129,1531292598487195668),(1136,3121473),(1137,140202833838273),(1140,17114833145),(1143,14430150806),(1144,968384431072067719),(1145,1153061709118185631),(1146,1157494381789249600),(1147,9445881521099398504638),(1148,3416405),(1149,833201119059836952),(1150,127008023060646),(1151,2629941),(1154,77077322994619921527349381),(1155,3449173),(1158,1153061709319610556),(1161,1153060609002799292),(1163,77380661164111953577394321),(1164,7933005284632488460420),(1165,120960709206164),(1166,1148524018523095182),(1168,1013431426018943109),(1170,833250047327371304),(1171,112713432350856),(1173,3416373),(1175,3514709),(1179,1139531666702352538),(1180,12986944727638283509791),(1183,869296994542600208),(1185,563000536660877341),(1186,959382183176544389),(1188,563000534983155732),(1189,563003283292266521),(1191,631419243840446821342454792354),(1192,12581147876616525348872),(1194,74959046177398833338679416),(1195,14698602694),(1197,869298643609600157),(1198,186926976696405),(1199,10604240926),(1201,869299739899117598),(1202,118211795386501),(1203,58337607600936672474448031),(1205,101166278189191),(1209,3449161),(1210,9335137995815655211208),(1211,140202833739969),(1212,77380144655275689210273949),(1216,828748653367722117),(1217,15167168549),(1222,594278926303840326245927731336),(1223,563009333223923780),(1224,563009333223923732),(1225,66498779337604652276875317),(1226,140753663434959),(1228,1153054010859167901),(1231,208923115102268),(1232,4462608014786254088084278891085960),(1234,517249969057418876661654349337364661649452),(1239,140204712665247),(1240,139103389196489),(1241,139103389196452),(1242,1139534964633067667),(1248,1878125300434313308),(1250,1153027620231053373),(1251,140752589643933),(1254,1153054011731607725),(1257,1148555905367113890),(1259,123709018448029),(1260,3514697),(1262,5192923329041194566371423450169506),(1263,77378373727300121617735825),(1265,77378373727307818400473245),(1266,58337201673478512206553230),(1267,1040449725516685447),(1268,1035937873579024425),(1269,8338666980381257539604),(1270,4612100396326377136153),(1271,4612100396326712680473),(1272,17181712589),(1274,8117414155484079988869),(1276,562996686222499865),(1278,124257968619629),(1279,105563586043929),(1280,1017933926738911410),(1286,99136086609449551411879961),(1287,131956831289399),(1289,140752589643989),(1291,124258572673188),(1293,154487558414356),(1298,120410953269398),(1299,1139548159443697837),(1300,16980582593),(1302,3914975526336782522183730309841041),(1303,855771350912123027),(1311,1711436583985127484),(1312,124259109470341),(1316,9408924972108614082722),(1317,136904298733752),(1319,792725353370058887),(1322,1080981019094589574),(1324,1134992872366907446),(1325,9445881516148173144226),(1326,1080973869852729385),(1328,138004548583588),(1331,89464975092337560468619289),(1333,14428987415),(1335,7674750854955835465861),(1336,9445881489759759892639),(1339,1121528813467697359),(1340,2080889),(1341,127008023134409),(1342,140204713058511),(1343,140204713058494),(1344,1711436584052072507),(1345,9408924972109620846768),(1346,1157494381789184064),(1347,1148550411634352318),(1348,130857387614409),(1349,9408924972110828986569),(1350,990910129816895621),(1351,99135754491495030974652441),(1354,123709823721617),(1355,1148550411634393254),(1357,623989487578789411657870393492),(1361,140203907670182),(1362,14430150854),(1363,118211795796118),(1364,76473265944715673285705885),(1365,1148550409084043426),(1366,127008023158985),(1367,9150670547930928717944),(1368,1153060609002537147),(1372,9445881516146965102751),(1374,17114800369),(1376,1265562078530674713),(1381,1040449725516660871),(1385,127008023060630),(1387,114362699792517),(1392,6493970066010503446663),(1395,936845489248256133),(1397,1076486768202145926),(1399,140204444491996),(1401,13154680941),(1404,9408979015304142626978),(1405,828746454008995973),(1406,828748653367795845),(1407,139104932602040),(1408,7785431311701242953865),(1412,101165338624135),(1413,140752589594781),(1415,15839584420),(1416,140204444623032),(1417,6789108968389319204997),(1421,58337681405932864185581713),(1422,1148557007496159389),(1426,137454457340082),(1428,120960574963845),(1429,1261089810957910024),(1430,86871619936321),(1431,9150292209824074612856),(1433,1153054010859290825),(1434,1753209),(1435,1878069770600489028),(1437,1148544913740783817),(1438,1153061709118578919),(1439,206716307120201),(1440,118211795476633),(1441,1153061703883415702),(1442,4464440867097980248089),(1444,936859236700323973),(1446,132506655056079),(1450,1148555359436529823),(1452,138553901154359),(1454,140204713124030),(1455,127008023134415),(1456,140203705983131),(1460,14430126215),(1461,118211392774279),(1462,118211392823431),(1463,14430150791),(1464,11363757346092111798297),(1466,968389381894430855),(1467,16712081633),(1470,9408924972110761820336),(1473,1387144422915022873),(1474,1153061709319733410),(1476,136353804124215),(1477,1139528917520195737),(1478,72542965475144645926355090),(1482,16846086279),(1484,120960574529683),(1486,16644751480),(1489,1148538865957093530),(1491,2031830),(1493,14698602631),(1494,131957436235919),(1495,111225344864159680946372625),(1496,111225344864159680946511889),(1497,1135039063399170237),(1498,2695489),(1499,111225344864159681416273961),(1501,140204713124078),(1503,9335178530961348853917),(1506,118211795820692),(1507,1017930077441392789),(1509,1531292599292960788),(1511,1017926229218066568),(1514,1130524467044843668),(1515,1148550411634622662),(1518,136905372475576),(1519,16712081601),(1521,127008291610825),(1522,1697903792319922201),(1526,111225344864159682557190192),(1527,126458199482470),(1529,132506654974153),(1530,118207768854663),(1532,1040455773166289031),(1534,15906644173),(1536,130857387704455),(1537,1040449725516734599),(1538,309519165997544756919495245870),(1539,954875284611965077),(1543,4612122914324849532953),(1544,1711436585126027349),(1545,118210788843673),(1547,2150098843603716459575852614696964),(1548,120960574529669),(1549,8781690634858912858247),(1552,131402243891334),(1553,62871780468309880617443461),(1555,59847953106111429574983815),(1557,14610330271413866733609),(1559,14610298723676822274079),(1561,1148557008704381103),(1563,111225344855152482161532969),(1567,1148522919883980959),(1569,6862963503626974257287),(1570,684593876228808725),(1573,14020088505352482988085),(1575,17114800353),(1576,1148550411634614491),(1577,65894057934701073666195510),(1581,626464157218677831915835392145),(1583,1139523419156750481),(1586,9371648620262064889941),(1589,76171181955672715442585733),(1591,1085494518957334694),(1592,9150598491985956544632),(1593,9150598490336890331256),(1594,119861063303365),(1595,2031703),(1596,1040449722295509124),(1598,76171182090807096301387908),(1599,1148557008704381135),(1605,77078245453459831821426838),(1609,139653413339200),(1611,2535563671855448907461402672087084),(1613,896320790122905735),(1615,9371648620261259255829),(1617,140204712665250),(1618,99136086609449551411879953),(1620,139653412798519),(1621,9372081020809457844379),(1627,7315431461),(1628,986392782670373014),(1630,689133216293068933),(1632,126454038192152),(1633,702608274738290709),(1634,136354877866039),(1636,123709823770769),(1638,1148541614803255489),(1639,1148555359436791998),(1640,8117526762517462917253),(1641,932349587141869713),(1646,99136086532888357612363801),(1647,9224362942036186472595),(1648,9335119967121145446562),(1649,936857034120347781),(1650,72543851202616101191614608),(1653,17047486560),(1654,8523382168584002486419),(1659,105565935476894),(1662,10201538584),(1666,1080973869852729398),(1668,990909030104015001),(1671,8523413659692305645703),(1672,1157564208629350464),(1673,563009333559468052),(1674,4612172460519162552345),(1675,1261090910469521416),(1677,1153061706769506511),(1683,118211795427461),(1687,120960709206178),(1689,8301958157964865118341),(1691,116561655931021),(1692,968375085625974920),(1699,1878069770600489020),(1700,1062973771504853198),(1701,9298276022415904407605),(1706,1148557008301211805),(1713,8117414164280441520273),(1714,140204712927452),(1715,16912449657),(1717,1153061707440644303),(1720,9408970012505484394658),(1723,9224385467181551575197),(1728,140754602909886),(1731,138553901154425)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2598598 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a6a1b7c3730a19 0xdce042827b84f6 0x2e62ce80f50171 0x3d61a4856501c5) (w 0xfac1f086cd10c9 0x325c357887507de 0x20a21f0c84f1142 0xfae001873f0902)) (q (w 0x98e13782630429 0x16642cd841b0c8d 0x32e4645817702e6 0xec057426f823e) (w 0x35c4300403b8166 0x31c37940af8c06 0x26cc0db8aa887df 0x2b5c12044598a8e))) (q (q (w 0x13d42b58415052e 0x17dc14bc39d1512 0x167c0f2445f80f6 0x2d7c33c847688e7) (w 0x10bc0ae85fc88eb 0x16dc406447b823e 0x223c23ec0031112 0x122607b80b48907)) (q (w 0x144207ec45501f9 0xf021d0c3a103ae 0x6f4520438d871a 0xb0c2e2449189ea) (w 0x12561c88aa48927 0xaba03dc07b052d 0x7fa0dcc0ef0372 0x9020efc1a903be)))) (q (q (q (w 0x5dc09d813d1886 0x97c10a429782e6 0x21e04382088933 0x328a104c06115c1) (w 0x8413f44b38f5a 0xf341fa838884ff 0x172c2a0890d0bda 0x12de25b8b848713)) (q (w 0x14b42e58b3d0941 0x15641d044b98f52 0x157c68d85948743 0x244c1b689748977) (w 0x99e133853b13ba 0x9021b6c1d518dd 0x11744788b011692 0x4c00b8240898b))) (q (q (w 0x12fc257800d801a 0x36c257cb85002f 0x131225fc10101b7 0x5c20e82bd1a36) (w 0x40401a83e70f7a 0xd65b4879a802f 0x2df411cc9cd0471 0x9ac10a42bd8ab2)) (q (w 0x180c1b185d30aca 0x6dc50b43e78c02 0x174c03c8565042a 0x4043008d810c06) (w 0xd14043441d89ea 0x1e42288d8108ae 0xe9c4bb82190072 0xe2c53040878202))))) (q (q (q (q (w 0x1e20e1c54b0386 0x32196c32d1b02 0x86610c83a7072e 0x321c5c8c30919) (w 0x9e45418507086a 0x321d3c55918a2 0x115e4f88a13132a 0x271c262c9990019)) (q (w 0x14fc58744cb932a 0x6dc27e44d1836e 0x1c412044d38a92 0x8a40d444e180ca) (w 0x11405442298446 0x6a410082270222 0x1cba100c07704da 0x203440388150346))) (q (q (w 0x60c3bb41a38b76 0x119400242278e62 0x119653085fc800b 0x121219bc337187d) (w 0x180c2cd8b9515d6 0x11c01144f98c02 0x11e3aa870b0eea 0x13ee41d8cb90019)) (q (w 0x2cda284c19b0e5d 0x108c49c450b86ea 0x344c65b84688847 0x35543aa451197ca) (w 0x145640c872f031a 0x1ef4261841509dd 0xce20a5c60b0296 0x25c03c4205840a)))) (q (q (q (w 0xee01d80b1011a 0x25e25b85410019 0xfcc00684350e65 0x35da058c61507b6) (w 0xd8219cc5d108b6 0xf94187826b0f1a 0x2221f9c60d034a 0xd7c127826b04be)) (q (w 0x9ac12f82e48113 0x13e220ac34506be 0x9ac24c44b7868a 0xd8e30083630ba6) (w 0x90210fc101043d 0x54c10489a100da 0x9dc1af8a2d02aa 0x47c3f3800c82a7))) (q (q (w 0x182c00b431d863a 0x32e4669800c802f 0x17941cf8b748933 0xe7e15382af0b46) (w 0x304420589a50afd 0x12c414a800c89df 0x185459981010982 0x7fc02681de852b)) (q (w 0x20641e18510809b 0x1d1a258c6e111f2 0xa3423544c18306 0x91415a84148a23) (w 0x2343c684fa882b 0x97c37645178116 0x1c6c2f7425f86ca 0x1f41f281a91986)))))) (q (q (q (q (q (w 0x1cbc40688fb0786 0x11a1b2c101069e 0x139c1768819033a 0x1b840c4834d0c92) (w 0x1cbc59f84f50dd6 0x201c4008815101a 0x143c1d48c2087cb 0xf92022c0450a1a)) (q (w 0x68a1f2c0730b5a 0x2e9c1f281290b5a 0x1a8c27f43e58b76 0x338c28144e78fce) (w 0x15e438584210a66 0x15441278bb10afa 0x6f427a850d03fa 0x12fe30584be8a3f))) (q (q (w 0xe6c0f98d370151 0x13ac09c8c6b001a 0x1d5405680e91a66 0x1b6c28f8819063e) (w 0x29c27085bd0dce 0x6f4273811f008a 0x12fc27a834d0072 0x201a273c5ad00e6)) (q (w 0x33f4273851f8b5a 0x16b468244e787ca 0x139e08b84e70a4f 0xd1e1a385f10019) (w 0x16b409481ab0a29 0x40427385270b7a 0x6ae59a86b907ca 0x1f41e5838500cd)))) (q (q (q (w 0x19e47e81d7073a 0x26d416581bd048d 0x134c006821508b6 0x7540eb84f51362) (w 0x303c101438591fa 0x19c67e83851ace 0xf2e2fb84f51676 0x255c34e892700f1)) (q (w 0x1ae21f2c39d00fa 0x1cc0d581010796 0xf41b843cb966a 0x29ec24582bf08ba) (w 0x2cd401ecbe3073a 0x40403981ab0796 0xafe4ba88408357 0x241c147898308cd))) (q (q (w 0x177c37d86f70c92 0x16b4177880d0786 0x6ac15f84f51ace 0x6ac42586b900e6) (w 0x32147cb3500e6 0xaf41a683cb8882 0x314430a8b3d0b32 0x6ac1478b3508cf)) (q (w 0x1dd20d5c10100e6 0x26bc0bec75502fa 0x4040d1881907e6 0x12cc448428f8356) (w 0x1812147c1ab051e 0x6941af826b13a6 0xd14100814487e7 0xfca100c1a50f1a))))) (q (q (q (q (w 0xfce28681d512b6 0x15944ad80890b79 0x1d5427a820107e6 0x68c213831f034a) (w 0x40440a88071a0a 0x203414781ab00e6 0x210c40c40898b5a 0xb2a0d2c5ad0356)) (q (w 0xebc4b1877505b6 0x6640d6870b0306 0x37c35e86490526 0x1cbc3aa88fd03ae) (w 0x6ac18f85f7188a 0x16b4251807307ca 0x1a41018089034a 0xa9400640898b5a))) (q (q (w 0x6962ac8617095a 0x1a7c68a836504e1 0x4042a18507034a 0x156430b858f0a66) (w 0x1cc044802104f2 0x21a010c5ad0356 0x22630c83a707ca 0x1b42e8814101fd)) (q (w 0x22c054807902c2 0x1c2a07fc0ad0886 0xc2c02280ff02fe 0x1e341a2896304d6) (w 0xd34056841d199a 0x206418f875509ea 0x4042fb872f1946 0x2cd40448619074e)))) (q (q (q (w 0x16b403981ab0042 0x1162f582ae8043 0xb2c10a85651801 0x6e41548283036a) (w 0x3ac380856f0a9a 0x22615d85f7062a 0x203404481950ea9 0x1cc080860f1002)) (q (w 0xe12044c1a30042 0x3fe2fb84f51676 0x206403980890202 0xff45d982ae8113) (w 0xf6c27e84ff178e 0xdd44c7414189ea 0xf6c27e84ff0a66 0x6ae40683c309ea))) (q (q (w 0x8403980890bb2 0xe24256800c8113 0xaaa0daca7d0c12 0xdb45e382150506) (w 0x40427a828b07b6 0x6d40d588188403 0x1cc08080890ab2 0xa0c15340898042)) (q (w 0x6d635585568357 0x9c61b6859916a9 0x22659a85ad0111 0x2cec10a81dd0595) (w 0xf6c5f9824706da 0xe842fb84f50516 0xff418482ae83bb 0xf6c27e84ff178e))))))) (q (q (q (q (q (q (w 0x224123c2b509ea 0xae2147c0730042 0x13f427f8b3b07fa 0xa3c1ce84f507b6) (w 0x156428381a4851f 0xa4e13c81a58c2e 0x1cc0108089051e 0x182c2574089966a)) (q (w 0x13d41a68d67051f 0xa9608080730112 0x309a06dc60b01b5 0xea40eb8061024a) (w 0x187c5aa82e48553 0x1743f242b98772 0x24941d583390696 0x8a42e8845b03fa))) (q (q (w 0x1a8c103820b0446 0xff42a7838f004a 0x13f427f834d1002 0x36c01e84f507b6) (w 0x40403980210112 0x17659a85ad054a 0x2c40ee81f30401 0x17462881011546)) (q (w 0x176044802100e6 0x2cd41d3803d048d 0x84044805d0c32 0x8611b80730202) (w 0xd2404c82610499 0xa4202ec56503aa 0x31c5e54089907e 0x776066846a8163)))) (q (q (q (w 0x11741b881510d19 0xe8c04d816f02e2 0x1c2c02380231626 0x1d543ba811f033a) (w 0x20040f082ed0312 0x192403981010b76 0x8429085bd0dd6 0x177a011c843101a)) (q (w 0x1b8445f880105de 0x7ce40c85210b7a 0x304c006837f0289 0xe744ab869d0072) (w 0x14c12981ec828b 0x135c33782490d5e 0x10e20f6c0010846 0x2dc20481e7046a))) (q (q (w 0x94c12d819e816f 0xbac14681ed016e 0x71c06f82570bbe 0x51440384270952) (w 0x1bac33485050bee 0x1b2437088bf11f2 0x16f437386db0dd2 0xc7c40881290a42)) (q (w 0xf0c0f9834f1032 0x840398023101a 0x14c1c983ba8047 0x16b401140df884a) (w 0x28941d482408047 0x1e42e8807919be 0x13044218226833f 0x7b601181630312))))) (q (q (q (q (w 0x14220f9cce10be5 0x26bc400420b8046 0x7b410588190eea 0x1cbc62284b083db) (w 0x7b42ec85210b7a 0xda2011c0230042 0x14845478b45084a 0x16b4011880c83db)) (q (w 0x13c40434023822e 0x2bf438540878c32 0xc7c0c281e10eaa 0x201a105cd670b76) (w 0x82c0104227807a 0x1dd2105c5ad1002 0x82c2d681e10a5e 0x16ec25f8039010e))) (q (q (w 0x8401180730202 0x8c25f80728417 0x1cda11acd670453 0x101c0568a9501be) (w 0x1bfc2778089180a 0xc9c6178181060a 0x6140008a3f065e 0x22fc4ec86db0ce2)) (q (w 0x1b9c17886990c92 0x16f437586e10dd2 0xbbc12c81630a42 0x1b8445f85c88113) (w 0x8c1a785bd0112 0x8d410580210a42 0xe44087894e8113 0x7b4185895b05f6)))) (q (q (q (w 0x59c385848f122e 0x5fc082810902ca 0x186411384f5112a 0x1cbc16688010eaa) (w 0xc7c40881010b76 0x2764375865b0dc2 0x8429085bd0dd2 0x8d4105802300e6)) (q (w 0x2062044c5ad0112 0x22f439741058452 0xbbc2de86eb0c92 0x2002084c0210a42) (w 0x4241668775043e 0x8401185bb020a 0x45c2d680890416 0x168c1894023966a))) (q (q (w 0x30fc07583a302de 0x6540718755008e 0x2b4c4038bed0aa2 0x6740c48775023e) (w 0x1b6c0088101101a 0x14842de82590dce 0x1cc2d680230042 0x852023c0230c1e)) (q (w 0x11c35c40898d22 0xada023c0230022 0xee463c406f80de 0xd6416780f505ca) (w 0x4042dd834f06ae 0x1cc02380230042 0x11c42186b8808f 0x145c52740479ace)))))) (q (q (q (q (q (w 0x4940318095009e 0x29c403786b11232 0x84409e88471636 0x1c2c05882450806) (w 0x258c3ba87550346 0x17dc0c1818f0332 0x13e39780230202 0x6b4266840108c9)) (q (w 0x2fb405b86970aa2 0x4fc0e3842704ae 0x142c108880701ea 0x1c2c0a2877501d6) (w 0x6240ce8a810eaa 0x4042fb8259032a 0x4428284a30bb2 0x16b40088801117e))) (q (q (w 0x1b9c33486c90db6 0x16f437586e10dd2 0x8c2dd80110c6a 0x11c2ec80210a42) (w 0x13c400406f80e6 0x16f437088f90a12 0x84290804700de 0x2da435840478b5a)) (q (w 0x11e0238202809f 0x1be30780db00e5 0x2d82058c17b0ea9 0x56449081490ac6) (w 0x2de042800705f2 0x166c2e88b5f0019 0x1594402860481c7 0x1ac04280b705fe)))) (q (q (q (w 0x34cc07180ef014e 0x1b6c3368226816f 0x1ba4373866913b2 0x8429085bd0dd6) (w 0x1c2c02380730202 0x58c0118101016e 0x2c402380730072 0x2c601180111002)) (q (w 0x14459f842b1151 0x34c09988070e16 0x1c2a05bc0eb171a 0x4cc0c886b100d6) (w 0x1d5419080c717ea 0x47c1c880b714b2 0x2c43ba8c13119e 0x404400806f0bb2))) (q (q (w 0x29c00880210a42 0x28a037c023008e 0x16b403740a396aa 0x2c60c0831680df) (w 0x3205bc3110191 0x200430c89f11ad6 0x11c03783970162 0x186405884a08193)) (q (w 0x1bc02380c909e2 0x3260c0872e8163 0x11ac3c6849d1ac5 0x1c2c2cd82e30c02) (w 0x17941d4817f091a 0x4161228619018e 0x33340cf83f902c1 0xe8c1c54109815a))))) (q (q (q (q (w 0x6fc228410f8ac6 0x2b40848ccd0c46 0x18640b18105021e 0x1e340574105848a) (w 0x16c59580bc815f 0x2bc08188070e16 0x1864397810502fe 0x196c47c80c91002)) (q (w 0x14842de86eb0dc2 0x2c40b1806f0042 0x2be0808023008e 0x1ee45f1869d00f1) (w 0x11c05880af017b 0x1cbc0bc8754815f 0xbe2057c0af00de 0x23404c809505fe))) (q (q (w 0xdba058c4fb02ee 0x30fc2fd83b91836 0x902058c4030162 0x40c0928b2b0572) (w 0xe8c24540c98806 0x32058c0b1015a 0x2c408780ad004e 0x13d4336870b0192)) (q (w 0x1dcc53381c9035a 0x16ec40082cf04b2 0x276437586690cb6 0x16f437386db0dd2) (w 0x40401180730a42 0x11c05787750672 0x1bc397802100b6 0x15445d7893e804f)))) (q (q (q (w 0x29c430185d3049e 0x186412289630142 0x17dc3ba8807004e 0x1b9c36d80af0046) (w 0x8402385210b7a 0x8e0398047017a 0x1d5446888d31031 0x8c039810101b6)) (q (w 0x1bc2de86e111f2 0x16b401080470a42 0x9e1418a008047 0x8e2d680231029) (w 0x202a023c11f1979 0x8e2d685ab0046 0x102c2bc83ed0369 0x2eda037c259186e))) (q (q (w 0x16c21283bb081a 0x8e0118808815f 0x2c63de815d051d 0x8f2011c5ad0045) (w 0x23f427a82250aca 0x84205ec37d1512 0x29fc40c40c9827e 0x41619180db8046)) (q (w 0x206401181010971 0x8c2b885f7150a 0xbbc25186e28213 0x1fc4258806821f) (w 0x8c087813d8a4a 0x203459a81050042 0x201c425880e821f 0x5dc20d8c12827f)))))))) (q (q (q (q (q (q (q (w 0x233a0a2c11f0762 0x514403831d08e6 0x5163ba83230046 0x15642ed85330bf1) (w 0x22fc011872f028a 0x66c25185bd0dc2 0x4f4082810f0312 0x32082c0210046)) (q (w 0x414034410f83ca 0x351c3704105901a 0x5162188800827b 0x200403fca8700fd) (w 0x41608283230046 0x4120a4c27f104d 0x15646c341058b5a 0x8c30a840f0c06))) (q (q (w 0x176a0acc1050646 0xcbc225815d86f6 0x11041f48571064e 0x58e2de86e1117e) (w 0x22fc0b2c37b0bbd 0x14e40ae41918dc2 0x740d9865f0d9e 0xcec11981e703d6)) (q (w 0x58c0c882ef05d2 0x1bac3708669117e 0x842b885f70b7a 0x11041f481591022) (w 0x185430085d1001a 0x8c082832300ea 0x23dc11c8778803b 0x56622386150ab2)))) (q (q (q (w 0x8c20aec44102c9 0x20040f28a611a6e 0x79c0d685450b32 0xb9c16882050466) (w 0x3440885f702ba 0x206403a86010ba2 0x103c30a810114b6 0x19a400e80230646)) (q (w 0x16f437088bf0dd6 0x762d68021020a 0x27a42cc85d1021d 0x8408084670c02) (w 0x1d601180750c2a 0x1d45f7815910b9 0x84080851b0a4a 0x185452d40758046))) (q (q (w 0x16ac03a801d042e 0x8c0808323020a 0x2540358240803b 0x540bb8499085a) (w 0x1c2c3ba811f04d2 0x20340ce81890a12 0x36c17782f30eaa 0x16f4375869906a6)) (q (w 0x5600e80230202 0x176c55185330ff5 0x1bac3708669117e 0x128c01180210b7a) (w 0x16a4414855910fe 0x540848023104e 0x5403f8022802b 0x30fc3ba40158b5a))))) (q (q (q (q (w 0xb9c3d4802280eb 0x16f4375869906a6 0x1fe0848819003a 0x13340b583f50f21) (w 0x32410882070d2e 0x1c2c03a877501d6 0x20340ce81890a12 0xd4c17782f30eaa)) (q (w 0x4042de86eb0d32 0x79a03ac5d90046 0x2a8c09e81c90a22 0x19a425180230942) (w 0x16f437088f90dd6 0x14c1b440c98042 0x135c1da865901b7 0x13941c8880709ba))) (q (q (w 0x166421084851516 0x156459e82d71186 0x2aac4b1827300e6 0x1b240ee80c90c2e) (w 0x19a447c88bf13b2 0x16f437586e10dd2 0x8c01081010bee 0x10c2064c4a31022)) (q (w 0x32440089630306 0x1fc03a81490bee 0x5600a801d0046 0x7655185190239) (w 0x16ac38285ad0029 0x4042338072802b 0x542d580230e0a 0x146c09f8022802b)))) (q (q (q (w 0x8400a80758a4a 0x1d4010401580d2 0x562d6801480eb 0x200430b89c50279) (w 0x1fe00a824f0046 0x176a064c2eb0bbd 0x22fc1f88a810896 0xafc40c41058946)) (q (w 0x1a403980231096 0x41437041098b5a 0x41612882550b7a 0x4142de801d00fd) (w 0x15c401080150212 0x80c2d6802300e6 0x342e88452802b 0x2d3400e85f90a7a))) (q (q (w 0x1d400a40218ab2 0x119a00ac5ad00d2 0x8c38280758202 0x202403980150b56) (w 0x1c4400640158b5a 0x1fe2ac861518a2 0x156430b801d0c05 0x18403686b0820b)) (q (w 0x426042811080c3 0x1d52087c20f1019 0x268209ec80d1296 0xbf41db806118a6) (w 0x60c3ba8123024a 0x19e440681990e16 0xeb209fc101002a 0x5f20a4c41b0f9a)))))) (q (q (q (q (q (w 0x203440c89af163a 0x9dc030810882b3 0xb8435881990e16 0x4f40c1877501ce) (w 0x39e00a8455101a 0x2002084c5ad053d 0xe20aec7551706 0x58e00a80730922)) (q (w 0x16b40b1829f19f9 0x151c6a441658406 0x2c94060893700f2 0x30627a85cb0536) (w 0x5ae080860d0539 0x43c02e895b076d 0xea41dd80570e16 0x4fc33c848d0722))) (q (q (w 0x206421380e7027a 0x115440a88070e5e 0x1cc0b2816b155a 0x16f437489d9002a) (w 0x80c2d6810102c6 0x540398aad0a4e 0x39e080828e80af 0x1dd463c890502b9)) (q (w 0x1afc0cb81810e16 0x1d52087c101002a 0x43c30c8b0b0822 0x206459f86eb0c92) (w 0x2ab440a88070e5e 0x1cc22a8b5f01ce 0x16b40b1801500ae 0x2a613680a880af)))) (q (q (q (w 0xa1416581d717f1 0x13fc63a85d1164a 0x12441ed84f5069a 0x11542fb807300ae) (w 0x4f43974057802a 0x46c248824081cf 0x5422a89e7090e 0xa4c35c807306ae)) (q (w 0x852087c07300ae 0x43c13886f109a2 0x40403980570ab2 0x174c13184ba821f) (w 0x115401a855f0bfa 0x1d40808615078e 0x15e00a8057021e 0x5403acd270071))) (q (q (w 0x56414f410f80e6 0x5408785ad0e5e 0x5545ea413d8406 0x1f8c4ad8b550232) (w 0x1ac438580f7010a 0x300c17083750332 0xa7c3ba896319ba 0x1cbc0738183084e)) (q (w 0x11542fb8815100e 0x276409e85bb059a 0x297408785bd0dd2 0x540398aad00ae) (w 0x39e10185ad0202 0x2da408d8d270481 0x33f400a8455090e 0x15c082807281ef))))) (q (q (q (q (w 0x80c07380f70212 0xab43fc8ae681cf 0x3e5b4800e820b 0xe441ba83dd022d) (w 0x276400a8aa50782 0x33f402b833d0dd2 0x147c02b8a5d01ce 0x8440aa85e88213)) (q (w 0x10ec07c8777024a 0xdd44ff8183091a 0x19b440f83910e1a 0x16c0cd882f141a) (w 0x4a4167801508aa 0x1ba44ec86eb0cd2 0x15c2de86e70db6 0x42428f81010b76))) (q (q (w 0x43e02b8a5d01ce 0x26c0e289e50209 0x49409186790502 0x1dd44b1824501f2) (w 0x60c3aa848d0876 0x63c1c8870b06ea 0x2054506866d103e 0x16c00a84550bee)) (q (w 0x1ba44ec86eb0cd2 0x15c2de86e70db6 0x297408485ad0202 0x416073810f00ae) (w 0x3427a85dd0111 0x20ec20d809918ea 0x40422a848d02ee 0x416082851e8113)))) (q (q (q (w 0x1c2c4a284211845 0x1d5408d8241076a 0x2da41c88375033a 0x2a941e08195090e) (w 0x276422a872f028a 0x2c1b541098dd2 0x16f42d681088017 0x15c29280e7002a)) (q (w 0x123460183368213 0xbf411782410112 0x1ddc134800b0806 0x6644ff81830e1a) (w 0x40400a84550336 0x2aac14580728017 0x39c084800b0202 0x3a005c51f020a))) (q (q (w 0x39c00a800b08aa 0xfbc095400b8406 0xdd419e86eb0cb6 0x15c07b8b4500b6) (w 0x2a941c888ef0206 0x2c1e3851f002a 0x319443c400b802a 0x15e005881a801f)) (q (w 0xeea039c1bd0a05 0x206a044c3b501b6 0x40424e88170052 0x32a206dc4a31032) (w 0x404001849d0052 0x3de080802881cf 0x82404c8b2f18b5 0x416080824f0732))))))) (q (q (q (q (q (q (w 0x824137826d05b9 0x27d40af80190552 0x66080822b05ce 0x426115810508c2) (w 0x2140458c3f052d 0x25cc002410f8202 0x4241a980d90d2a 0x8ac08781050032)) (q (w 0x6743c3871d023e 0x39c3a288b3093a 0x66c00083b101b6 0xc0c0f940018312) (w 0x9bc5aa865d09f6 0xc8c1958787023e 0x22cc3a285cb0002 0x127406d819b01ce))) (q (q (w 0xf8a000c1010762 0xb1c05384e11a72 0x66c2d988170e5e 0xc50740018002) (w 0x205400cc8ab000b 0x23a440d40018002 0x11142e240e7902e 0xf94662410591d2)) (q (w 0x41445988650e8a 0x600080e70336 0x16cc073c3d90e5d 0x6000819b0ce6) (w 0x186c53e80971199 0x16cc65440978202 0x25c02cc059020b 0x210445940978006)))) (q (q (q (w 0x25c40b81098b66 0x422000c49d0002 0x1e204bc817093a 0x854319834d03a2) (w 0x13d426985cf08b2 0x1dc4c641098202 0x8fc125871d0e8a 0x14340ce819b0746)) (q (w 0x13d408481d50a1e 0xd3c24e886505aa 0x25c455800109c6 0x16dc07f88988003) (w 0xc6440b81010002 0x225c2db88148003 0xc474805881ff 0xf5c38340018002))) (q (q (w 0x13d41a680c08213 0x205c22a85b71132 0x25c00088751166 0x21e2060c8170b66) (w 0x61c014c1010052 0x600080c1093a 0x2060c1011a5d 0x6080849d1a5e)) (q (w 0x121a087c49d0181 0x1154594811781e6 0x4642c384868233 0x21d422a8b2908ee) (w 0x3844f38240824b 0x129409240e188aa 0x496000849d0ece 0x3c00184a50831))))) (q (q (q (q (w 0x3c0c3849d01ee 0x494000849d01ee 0x4f62c388ee801f 0x115448d8b2907b2) (w 0x12740008125001e 0x115468487448003 0x12740cd88750ece 0x445884a70946)) (q (w 0x4962db83c2801f 0x43c251813f8c8a 0xc5ac41598002 0x16dc2d780da82bb) (w 0x56443b80031136 0x6000800f021e 0x2c42007cb4d0211 0x30409f40db8592))) (q (q (w 0x42624e85d90946 0x2e2c09fc1950ecd 0x1d1408488751162 0x2c4c12041598336) (w 0x56c0f0813b0d1a 0x7c20adc11f011a 0x1c1c0bb83a30ace 0x47c62d809902b6)) (q (w 0x56e08084f510b2 0x8520afc1890f0d 0x3d432e8303144e 0x18cc0b1c1010b96) (w 0x17c61381d90b9e 0x1c740ad8b2f0752 0x6243c3811f033a 0x4271834f093a)))) (q (q (q (w 0x66c3a281091162 0x4040ac84a50ece 0x25c45840019132 0x638f80010212) (w 0x127407b81e31139 0x400181091136 0x3b40cd874680bf 0xa204bc8771236)) (q (w 0x127404b85af0182 0x1daa04bc0cb0053 0x25c07b85af032a 0x4084849d0052) (w 0x118c092402980be 0x127407b82a0812f 0x401485af012e 0x2ca409e400180be))) (q (q (w 0x7e2014c4551236 0x17e1e586271666 0x5b468d81f7085d 0x25e308828709d2) (w 0x85461f809902ed 0x11f204cc1010cba 0xc04b40c18002 0x7d457786ba812f)) (q (w 0x3060608003093a 0x25c2748a7700bd 0x2eac120405f8c22 0x2d7c60c82131732) (w 0x115424e85af1132 0x4060888f10ea 0x32e52a8476812f 0xd422080e31679)))))) (q (q (q (q (q (w 0x32c3cb814d0c2a 0x127404b88b316d2 0x223c43a83c708aa 0x19ca01ac0010182) (w 0x185426240978182 0x4046aa40cb8f2e 0xf840d7806e8213 0x219402d8523015e)) (q (w 0x22840cb871d152a 0x199424f8505109e 0x1bec33e86db0d4a 0x1aa419483250c92) (w 0x22c45b8892b0d26 0x83440b88ab0212 0xd424e83390196 0x22cc000888f0e8a))) (q (q (w 0xd1a037c0c1012e 0x103c3058c7f1866 0x2be08083390296 0x2294351899f0809) (w 0x11b4281413d801a 0x4f404c81b70a96 0x19fc324892f0df6 0xd34006808d16e2)) (q (w 0x65c38e84f518e6 0x22c417780d5041a 0x1d1419c80cb015e 0x22cc01a849d00de) (w 0x4060888f012e 0x19c201ac0c107f6 0x2efc45886ef11fe 0x5c419180c7029e)))) (q (q (q (w 0x106c0a48bf5172a 0x22ac12e862b10a6 0x3438e844117fa 0x19ec3f3816d18e6) (w 0xd3c609811f09d6 0x1884276406f8202 0x13b430a8318811b 0x1274000888f0133)) (q (w 0x166c5df40af8182 0x2cbc0f08afa8197 0x31cc1cb8bab0072 0x1c7209ec4eb152a) (w 0xd3c09e8149830a 0xd4057806f0f0e 0x127400080c1111e 0xc6c05280a88297))) (q (q (w 0xe44fa80850936 0x2e8c1cb8bab0286 0x2a546648c7308b6 0x29c2708d6509d6) (w 0x25c45981490153 0x1bc3c380af0296 0x223c1a7849d006a 0x21d201ac0010182)) (q (w 0x359445884ab0052 0x223c24e80971166 0x30401a87670002 0x12ac08c88748053) (w 0x25c4598d651162 0x223c01a87670052 0x624e80010182 0x2fa014c2c317b9))))) (q (q (q (q (w 0x200201ac0011452 0x214c05540978b6e 0x6ec3c140ab8836 0x2fe0018082815f) (w 0x30644d84a310dd 0x43c02080030b5e 0x23d42df4035806a 0x302020c0010bb2)) (q (w 0x104001810f024a 0x19cc01ac47d006a 0x30665188b28083 0xd400088310082) (w 0x1b44d0410f8202 0x4660808cd1010a 0x21d425383070ecd 0x223c08788b10946))) (q (q (w 0x2a9a092c49d006a 0xb8445282411936 0x60c3c34143868a 0x50c3a2888f0293) (w 0x1d9c02088b3024a 0x22c42518875094e 0x4418888f021e 0xc1c0a14035806a)) (q (w 0x43e15188168083 0x115423b8b6914a9 0x1561bc8054824b 0x20c424e88e30631) (w 0x87a0a5c0350002 0x1fc18c414d859a 0xc02c414f969a 0x12740a5805f00b3)))) (q (q (q (w 0x16cc0604035806a 0x22c40008831102e 0xf4c3b3405f8202 0x17c25184a710ea) (w 0x17e01a849d111e 0x21d407880e10419 0xd404088b10956 0x11dc02f80011062)) (q (w 0x1274255887508aa 0x20c401a80811162 0x132a060c05f0002 0x86416940f18c5a) (w 0x83404386ac8297 0x3043b3881701e2 0x4418803500be 0xfac24080ba80bf))) (q (q (w 0x25c1f540bb8252 0x17c060c4810252 0x205a000c001006a 0x63c44740358706) (w 0x5663a2876700bf 0x2294042806d0221 0x1b613b809b02ee 0x16cc45989af0291)) (q (w 0x21640b8745111e 0x50c08c806d0cf1 0x6643c3871d068a 0x2bcc4c8406d8306) (w 0xf9c15b802d0056 0x54c06a824112b6 0xb84154805d00c2 0x1e1c38e8875068a))))))))) (q (q (q (q (q (q (q (q (w 0x33140c1819900da 0x1d1400085b31166 0x223c04288b102b2 0x2262015c8170202) (w 0x16cc45985b70526 0x32015c8170056 0x162a016c4c7096a 0x1d1202ec2eb05ea)) (q (w 0x223c01588310336 0x1860cd88308057 0xedc40b8c031989 0x60c0cc87870e3a) (w 0x223c3a2830f0992 0xb344ef406d88aa 0x6643c3871d010b 0xac036862f0306))) (q (q (w 0x1d1444781591156 0x5541af406d8202 0x26c0ba89e5059a 0x1c741a280410cf2) (w 0x1b40c181990f0e 0x564015888f0e8a 0x216c4b340418202 0xb3404d843313ca)) (q (w 0x40442c830f0e0e 0x2832036c71d18be 0x1954350889514d6 0x466432809b8d6a) (w 0x6640c1878700da 0x22ac000887501aa 0x10402f8767111e 0x1b63a2802b1062)))) (q (q (q (w 0xac00080d50231 0x466447874510ea 0x18bc0a481010109 0x223c0cc871d00da) (w 0xac418805f0ece 0x8f447e406d8e8a 0x27943788095175a 0xb341af8b1b04ca)) (q (w 0x4640a48101068a 0x210c458874d05ce 0x1c7402f876700da 0x20c402088750332) (w 0x22ac015888f0e8a 0xae3a2888f0336 0xc62020c0011291 0x40401581591146))) (q (q (w 0x20c444787450292 0xae44787450336 0xbdc3a280cf0081 0x1d9c015810f1162) (w 0xac25e81248083 0x4b402a405f8082 0x5fc38e405586f2 0x1fbc003819e80db)) (q (w 0x110c0218c71014a 0x2cc36c811118e6 0x22c50d812b00a2 0x1e1c085817f0e3a) (w 0xcfc1a1834504d6 0x205c4a482e706c6 0x21d406a83190c32 0x22c43a2800100be))))) (q (q (q (q (w 0xac4188041021e 0x42c0d840418202 0x10e3a280d5102e 0x19cc459814d0f0e) (w 0x21d4432802b0002 0x106418804100be 0x85202fc101067d 0x4041a040858202)) (q (w 0x29608089e2812b 0xc0a059c10113a5 0x40417f40cf8202 0x466080895a8223) (w 0x211a092c1010799 0x4041ef412d8202 0x5360808aaa8293 0x29220a9c10108e1))) (q (q (w 0x40429741558202 0x56e08088a282b3 0xdda0b2c10105c9 0x40457c416b8202) (w 0x5d60808cec82db 0x30fa05ac1010169 0x40458041778202 0x61e080897882fb)) (q (w 0x2ae2069c10101a5 0x40431541918202 0x67e08082c0832f 0x10520d1c101052d) (w 0x40412f41ad8202 0x6c60808488835f 0xaf20d9c10104c5 0x40413341b58202)))) (q (q (q (w 0xf6080803c836f 0x1602058c1010161 0x27e43a241018202 0x6ee015810f1162) (w 0x1d9c26a86190d59 0xf1c43a88170376 0xc7c43a41bb8056 0x20c40dd8040837f)) (q (w 0x410e87668083 0xac418810f1162 0x14413d41bb8e8a 0x1b4085808b0256) (w 0x56c0cf8ac10f0e 0x252417385b31166 0x6ec22b887501aa 0x18b408788b10002))) (q (q (w 0x20c402082790056 0x115a036c8170e8a 0xac41880410c5a 0x113413e8596833f) (w 0x62c2f0871d0a66 0x10c3c381870ece 0x4166819f10ea 0x104316810f1162)) (q (w 0x1d14036802b1062 0x13540dd404390ca 0x20c4020862d0086 0x10e20980418056) (w 0x10c01581090631 0x43e4f7887480db 0x10417780011325 0x43c01584bd08aa)))))) (q (q (q (q (q (w 0x4021806d1162 0x22c2015c7450082 0x5d412040418c76 0x1b62828cc48087) (w 0x20c2087c8431165 0x1db40794035806a 0x5d622a88ef072e 0x38607980e11535)) (q (w 0xaa0c3c31f1161 0x349c070417582ea 0x6fc015845502ea 0xd63b380351162) (w 0xac01a845f0419 0xfdc1fa85f481c3 0x255c383885509e6 0x22cc47a869d02da))) (q (q (w 0x1764106839d01c2 0x38601580351062 0x4025894310e9 0xaa025c02b0ece) (w 0x2f4383407b80f6 0x1ee03d869d12ae 0xd4070804b1161 0x12e03a8874806b)) (q (w 0xd6447813f0069 0x192401580d70095 0xbdc0a585df0df6 0x441880811162) (w 0x14cc039404b8056 0x21d40ab86f906ea 0x12fc01c88b10922 0xac00086731166)))) (q (q (q (w 0x1d9c01a820d0096 0x1d60bd878680e7 0x205c0f08cc502b2 0x12c039834f0056) (w 0x61a025c767006a 0x21d401588310102 0x5c6a54073878e 0xf1c01585af1166)) (q (w 0x1d200bc0350096 0x5c44c839d1826 0xd402580730056 0x118c0db40178ece) (w 0x21d43d3800e806b 0x5c6888035002e 0x349c02140359062 0xac22a89e7001e))) (q (q (w 0xd445881bf002e 0x223a007c767041a 0x3e0078767032a 0x5c007814f0419) (w 0x167c55781a6801f 0x5e5eb8a9712ae 0x138201ac09506c1 0x10e09b813501ba)) (q (w 0x46c07984e11301 0x10e015800f0086 0x12e243845d01a5 0x2142039c63b018e) (w 0x10a03ac68d1626 0x10e015812909b6 0x20608a81130c71 0x2dac638808d0081))))) (q (q (q (q (w 0x409980c7165e 0xdcc079802b001e 0x10c0c2871d00ee 0x4a020c00f0056) (w 0x33c042828909ee 0x289407a865d013e 0x1c409940138752 0xac0af812f01d2)) (q (w 0x223c021820d001e 0x1dc08f815e80ef 0x10e447802b0086 0x22fc06484a90d5d) (w 0x94c1d9801a80ef 0x135c35783d50112 0x1a9436481c70846 0x109c34386890cca))) (q (q (w 0x59c0e3401b8a46 0xa340f386670d92 0xacc04085df1856 0x3640668c170036) (w 0x86c06484a90d6a 0x301200dc523117e 0x2064a4899105d6 0x3340d083950111)) (q (w 0xacc0e581cf0102 0x71c21184d702ce 0x109c34286a10d8e 0x423f801b0a46) (w 0x83428288a1109e 0x10c43a888f10ca 0x135c03b401b9162 0x276436480df038e)))) (q (q (q (w 0x177c14681e90cce 0x33441f8c1700a6 0x86c2c5846b01b2 0x14e29188f9117e) (w 0x14c3638169038d 0x400d8333066a 0x223c02188a1109e 0x6e458887510ca)) (q (w 0x834076845508e9 0x28a029c02b001e 0xd142cd8007197a 0x22cc467812f0a6e) (w 0x447c895d0b66 0x834015811f102e 0xe44652871c80ef 0x4bc24580e9197a))) (q (q (w 0x83400780770d42 0xac08f88311156 0x19cc087801a80ef 0x14c43a80770f0e) (w 0x205c455888f10ca 0x5c200dc0431062 0xfc009813102a2 0x158c1d18513047a)) (q (w 0x22cc0b180f50512 0x13d41a781e10b66 0xac08f800f041a 0x2ed43544013902e) (w 0x5cc1c883230776 0x14422e813b02de 0x109c0f0813100ea 0x47c007834f0a46))))))) (q (q (q (q (q (q (w 0x22c431d80c70056 0x22ac0ce871d0026 0x223c0af8001111e 0x4e02188650036) (w 0x4c007815b0631 0x83415f83188037 0xac0078b8b0026 0x1d400e8a2e807f)) (q (w 0x8342d981e11166 0x205c015811f001e 0x18ec0ce80c70e3a 0x6c418803f1162) (w 0x4c021888f0002 0x22cc0aa81a48037 0x20c440b820d0b66 0x62444740138026))) (q (q (w 0x4e009801b0f0e 0x339200dc3a318e1 0xe46388d330152 0x13d42d988b3069a) (w 0x8341a78197102e 0x4e200ec02b001e 0xe459788c9003e 0x7e5af8b6b08ba)) (q (w 0x125c56582e70195 0x3cc09a80c7165e 0x7c3838d330a8e 0x9641a781e10562) (w 0x3c261806f1156 0x13d401584bf1166 0x6c609401f841a 0x834007802b00de)))) (q (q (q (w 0x177c47086a88037 0x10e1778331007f 0x83441880870631 0x13aa028c02b0026) (w 0x7402840538736 0x14400f801d8026 0x15ca00fc8170026 0x158c1d18605023a)) (q (w 0x1c1c09e805280df 0x34cc071806f18e2 0x10c4598039000e 0x1e1c00e801f1162) (w 0x22ac028834f0036 0x3c009820d0002 0x1043c3401d8056 0x7407888310036))) (q (q (w 0x8f200dc013001e 0x2dac20f85730486 0x264638855b0746 0xac009801d0036) (w 0xaa007c20d001e 0x4e106800f00ce 0x834007839d00f5 0xe7400b40138026)) (q (w 0x83400780130632 0x9ac01a400f8056 0x7d40074013814a 0x5e00780030d76) (w 0x113c12981cd09b1 0x764a884688037 0x5da00fc19b1045 0xae5ae80e50a92))))) (q (q (q (q (w 0x68a002c0051029 0x2fc007403582ee 0x10e0cd88288083 0x66c4ff802b0eed) (w 0x15b2015c6070306 0xd1423786031076 0x174083880080a3 0x20cc50d874d112a)) (q (w 0x15400d881d1056 0x7c06a80430336 0x6e1e2842700b6 0xc43085b7100d) (w 0x29c42e9812c803f 0x124c007405391e6 0x1540cd86d480ab 0x66c04b40558da2))) (q (q (w 0xc02a81fb0086 0x25943654043801e 0x2cb40618b6f0362 0x10202ac4e306b2) (w 0x125450640418086 0x522021c6570d4a 0x1d2c14d80c316da 0x31c4b288b91236)) (q (w 0x10c47781030256 0x17602d8183031e 0x202203ac09b10dd 0xc03a85b70136) (w 0x1de116887880eb 0x1d603b80d500e9 0x181c07e405d80ba 0xae421802a80ef)))) (q (q (q (w 0xac457405d80ba 0x23ba015c05d0122 0x10e02d80431a2e 0x48c02ec183015d) (w 0x121447783a50292 0x31c4b2847918ea 0xc22a83970086 0x184c25b805c8087)) (q (w 0xc43180750036 0x2fc00280430056 0x1600780010082 0x3a00dc2c315fd) (w 0x412002c005003e 0x313c241401f8006 0x16007800500b2 0x3a015c9ef10d9))) (q (q (w 0xf640074041803e 0x4343d54043800a 0x1d0202ec607099e 0xd441ad40758006) (w 0x2dac5dd86b1175a 0x1dc02e82891a36 0x172c303847b01ee 0xc1cb80a70902)) (q (w 0x1de5b7824080bb 0x31c38c811f0095 0x18ec0ce87630f06 0x222444d81950312) (w 0x304001805d0b6e 0x11ec1f1880c80bb 0x1d5203dc5cb0c0e 0x47c40c870b00e6)))))) (q (q (q (q (q (w 0x1ec0ce819507c6 0x17440680c100ba 0x1d0c177803e80bb 0x13e4191802f006e) (w 0x1204001805d0c22 0xc000801701fe 0x16021800f000a 0x6e001801b1925)) (q (w 0x6c2df84930c61 0x1b541618a4a8037 0x10dc073401b8036 0x3c00d8041001e) (w 0x1d244f68878805f 0x1c2201bc2ef0b66 0x20243d784e313de 0x1ebc38480370e5e))) (q (q (w 0x6c01784e3078e 0x6e002800f0002 0x3c00d81fb00e9 0xde474815c805f) (w 0x14cc28181bd0169 0x1bbc32486fb1896 0x2f141c080c7006e 0x2d6460786b6806f)) (q (w 0xfe01b88e90006 0x313c01f802b1121 0xc660803711d2 0x1400d8001005e) (w 0x7ec400402b801e 0xbc224872e805f 0x6e007801b0056 0x17142df86130591)))) (q (q (q (w 0x6e007801b002e 0x11740be837d179d 0xae467831d0b3e 0xf8a017c1890f05) (w 0x304015802f0b6e 0x16462784830006 0x1600780050036 0x1400180291925)) (q (w 0x140078abd001e 0x3c5ef80048037 0x3c00d801701b6 0x66c6754017800a) (w 0x3c001841716ee 0x1455e8017000a 0x6244af4017801e 0x12c390401b8d76))) (q (q (w 0x25240ce80c7193e 0x7bc45a887905de 0x47c05d800307a2 0xc00d40299682) (w 0x203200dc0290176 0x27400d85b316ee 0x1400b8abd0036 0x2e74000c001001e)) (q (w 0x180c2b28118800b 0x5e04a81a2801f 0x17a00dc06b12a9 0xd54007402984d6) (w 0x333422883f902c2 0x1a02007c0ad0c32 0x1400180010b6a 0x20d424087488003))))) (q (q (q (q (w 0xae219800c800b 0x2017c5ad0001 0xbc40d40378b4e 0x2c59a402f806e) (w 0x180a000c02f0002 0x902017c619068a 0x15c40540379806 0x20d40058824807f)) (q (w 0x21ec00588928083 0x220400588ae8087 0xae21f802a8017 0x29bc12080630075) (w 0x12e00a88788077 0xea02bc01514f1 0x6d459e402b8056 0xee30a807f086a))) (q (q (w 0x1712013c001004d 0x2592019c0010066 0xc04558405981f6 0xe3408b405d8002) (w 0x16e400086f508aa 0x162031c3bf0b5a 0x16b466240598002 0xe1c0cd888e80d7)) (q (w 0x229400b407380c6 0x16b40398766802f 0x167466740738002 0x71454682ad005a) (w 0x60c3c383450286 0x16dc44c85b31166 0x223c0398831048a 0x16b43b380f9070e)))) (q (q (q (w 0x1e1a016c00100c6 0x18c47788a502f2 0x16b44418059005a 0x169c01f402d8b72) (w 0xb440b85ab005a 0x18e0538076805b 0x1ce000852b0e62 0x51403985b30009)) (q (w 0x16000802d00b2 0x16403180550e79 0x30c1824055800a 0xe1c5b78241014e) (w 0x1bd402c800500aa 0x16000802d0b76 0x1562dd819b0905 0x409483870609))) (q (q (w 0x1545b782410186 0x14340802d00b2 0x14ac44e4005805a 0x16cc2db80559052) (w 0x401680050006 0x2004295804880b3 0xb40018059101e 0xc2da8001000a)) (q (w 0xaec1de4005805a 0x25ac0ef402d8002 0xf6c033807d03fe 0x167c24640498002) (w 0x6cc14182ab178e 0x19409081a9009a 0x1402483db0402 0x1c40ef404d8002)))))))) (q (q (q (q (q (q (w 0x80402680598482 0xf6c002843d0092 0x1c1401683bd0002 0x4940d58084809b) (w 0x6a40ff83c903a6 0x492031c00100ca 0x1c40dc81ff03aa 0x10f4031824100b2)) (q (w 0x50466240598002 0x18e00080050046 0x2c3c5e3804500b1 0x205c031820d09ea) (w 0x14024823b0046 0x1c14026802d07b6 0x3312016c3bd0002 0x5408088170042))) (q (q (w 0xb427180050476 0x15a010c001069e 0x2cd44414045800a 0x255c16f40218042) (w 0x226434e80bd073a 0x16cc45980498b6e 0x114441802d102e 0x2dc2d188ce805b)) (q (w 0x3ac441811f1686 0x6543b3815f0002 0x1d141a784e30c6a 0x231400d80aa809b) (w 0x23c2d1871d02de 0x7140bb82ad033a 0x137c120800d09f6 0xc5442c84030062)))) (q (q (q (w 0x4441811f01d6 0x1340c48787027e 0x1d1401686731166 0x20c2006c021008a) (w 0x3402287450022 0x66c006cc770002 0x1c743cf87868037 0x16cc45981990306)) (q (w 0x44558831048a 0x11400d800d102e 0x86022800d058a 0x16842cf8275009d) (w 0x914016c0010806 0x15ec02740318002 0x210c030404d8002 0x24c459800d1162))) (q (q (w 0x60c006404f808a 0xac22d804c80b3 0x14c018839f06ba 0x1c745d380010806) (w 0x3401085710332 0x1643c380931166 0xae022801b1062 0x7040e28017174d)) (q (w 0x1e1c00d88310056 0x6e000804500b2 0x3400d824500c1 0x341628001008a) (w 0x18bc009401b808a 0x9140c18787035a 0xad42ec857109c6 0x66c41882c50002))))) (q (q (q (q (w 0xae01684fe8027 0x5e0e081c5002d 0x15c400e83750056 0x914291805b084e) (w 0x128c00981830f0e 0x21d4432819b1062 0x1a8200ec001000a 0x19841c88a0d1382)) (q (w 0x128c2b8802d055a 0x7406380170002 0x91400981830f0e 0x21d4432819b1062) (w 0xb145c48001000a 0x205c010801b009e 0x198c006c00d008a 0x3400180830002))) (q (q (w 0x2c2428e82408027 0x4a00bc00101d6 0xc02a40138336 0x342d985b70002) (w 0xc0c9801b8026 0x14ac40d401d801a 0x4c00d8801003a 0xc42006c001001a)) (q (w 0x415340138002 0x7600083b88037 0xaba010c0010559 0x4077402b8002) (w 0xc60008284805b 0x702026c0010531 0x40e2404f8002 0x156000811080a7)))) (q (q (q (w 0x100a02cc00107fd 0x40a940618002 0x19600080c480c7 0x592033c0010441) (w 0x429a40718002 0x1d6000816a80e7 0x17e203bc0010bad 0x4314407b8002)) (q (w 0x1fe000863e80fb 0x3aa040c0010515 0x412240838002 0x22600085e4810f) (w 0x42046c00107b5 0x415d40118002 0x24600082b4811f 0x502049c0010171))) (q (q (w 0x412340958002 0xc02b888e8003 0x16dc00680051112 0x1ec2ae8084812f) (w 0x226203dc0050102 0x1745bb807b0b5a 0x17603e853b0c42 0x1f9c0978053079d)) (q (w 0x343a03dcb4d023e 0x13aa03ec24101e6 0x2c3c1e789c70b12 0x2ddc5a68c7100a6) (w 0x19422e8caa8133 0x20c04c807d0062 0xec3c3817b0ece 0x226441884f500f6)))))) (q (q (q (q (w 0xc3400885d916ee 0x11404b85b700ba 0x1d1401d8a7880bb 0x16dc02e873f0006) (w 0x27d401c403b812e 0x14047809480bb 0xc02b88aa80cb 0x142db803b112e)) (q (w 0x14f401382de8077 0x2d341b68b0f010a 0x23444c84f50102 0x2ddc00285b700ae) (w 0xa542094027812e 0x140203dcb770252 0x14fc00e838f00b2 0x6440318999009e))) (q (q (w 0xfea02cc615000a 0x16420940638252 0x114459807b00c6 0x2ddc01382cf0b66) (w 0xec1a780970252 0x2046624027861a 0x20c42d988b3029a 0x9c04b8b77008a)) (q (w 0x2242d18c02804f 0x6200dc02b0036 0x9c23f85b30016 0x2ddc361400b861a) (w 0x34005880d102a 0x2ddc40b40198bee 0x203400c881b002a 0x34002800b102a)))) (q (w 0x6638488b08017 0x223a013c04b10e9 0xf4662403b8086 0x3401d804510ca) (w 0x3d8b66 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8855477603456163258408),(1,2040039),(2,213),(5,112),(6,97),(7,347127895785024533937102779927061402386576),(8,1581209),(9,12684992669),(10,17114497145),(11,828748653367804049),(12,138546787582048),(13,594281042256012006377548669085),(14,101166680875141),(15,17047691319),(16,103366039732372),(17,140203840405625),(19,136353669955668),(20,1148524020670799912),(21,103366442385556),(22,10268876933),(23,1148548761964257439),(24,1466515),(25,2039848),(26,9408614184149490778244),(27,8523364151433089925252),(28,1080990918591586436),(29,1117015861346697302),(30,1117010910859821111),(31,69277353426998),(32,864760405808562240),(34,121),(35,7932816108158431928453),(36,77078171553877598681882665),(38,12685090995),(39,1417381),(40,633902377990588234863572410518),(41,1351813),(42,12685000861),(43,1736825),(46,594281042440601046503136632977),(47,140200686117036),(48,118208171581587),(50,9298240004067198967848),(51,101167016419461),(52,14362288182),(53,16644882487),(54,136347495751735),(55,77078245412919189978529833),(56,1148513574035120285),(57,9445881522744840192148),(58,140204712927391),(59,129757540360325),(60,131956026753228),(63,1153027620231028881),(67,12953559197),(68,131951932645510),(70,1351720),(71,12416393256),(72,12953526312),(73,138000320405637),(75,1835063),(80,1148555359034024095),(83,14429659283),(86,1080987620459790493),(88,1148557008301645974),(89,140204578291884),(104,9150287705672744869909),(113,1148555909192671436),(121,9150553418602596302968),(132,140204712927389),(163,116010960257179),(209,7010537454567249068164),(215,9445602264933326889000),(225,138002468020357),(237,15033172055),(254,792724804889280552),(359,1116998273120534569),(367,981897982155620454),(390,1753143),(406,9445881515601169055934),(412,9408852907918982635677),(422,1148544913740849359),(532,15436791862),(679,1135039063399170220),(833,3383607),(877,3481969),(879,58337054081510423905058956),(1010,631424986422634005957142962326),(1062,7932816108708321951878),(1106,9150553421901131186296),(1120,131401304367238),(1127,118211594150041),(1166,1148524018523095182),(1259,123709018448029),(1269,8338666980381257539604),(1278,124257968619629),(1429,1261089810957910024),(1450,1148555359436529823),(1537,1040449725516734599),(1539,954875284611965077),(1575,17114800353),(1598,76171182090807096301387908),(1634,136354877866039),(1638,1148541614803255489),(1659,105565935476894)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2598598 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x10e4418015110d 0x16e42d98005007a 0x1cc01680f2807b 0x3312025c60b0162) (w 0x1d14047804b00ca 0xec4046800b0ae2 0x220c006803b007a 0x12e2d980451166)) (q (w 0x33dc09387e503f9 0xce422d85d10446 0x153c0048007004a 0xd341fe8c7d00f2) (w 0x331427a84fd09fe 0x2340058571069e 0x12c09488830762 0x22cc0848005007a))) (q (q (w 0x3402285b30076 0x6bc01483668013 0x20c430c8091010e 0x22cc006803b0012) (w 0x1d9a004c5b3008a 0x46624025831a 0x12c00480251062 0x140058571008a)) (q (w 0xcc2dc803d0762 0x260ed803a8003 0x114459804910c9 0x172014c0010b66) (w 0x16942288017009a 0xb7c056845b09d6 0x1c05380e300de 0xfdc4eb40178072)))) (q (q (q (w 0xe427a801700ee 0x8416c8146802f 0x47c02385a3109a 0x1d9c0bd8787119e) (w 0x1c0168053002e 0x22cc03688990072 0x15c401483b1008a 0x342d980090016)) (q (w 0x543a440078002 0x10441840098e8a 0x540038042802b 0x142d980090022) (w 0x14c01a40078b72 0x8c4474009809e 0x22c00740119126 0x17f402f85630dbe))) (q (q (w 0xac2ce80310c02 0x3e04386190042 0x110c2bb8c0713f9 0x158c0568ccd0842) (w 0xacc0e485130aa2 0x195c38e86830db6 0x2cac0bf83a90ca6 0xec42b8800f0112)) (q (w 0x604418810b0a46 0x13d4002805b0f0e 0x18042b280b2801f 0x1c7200ac05f0c06) (w 0x3c191817f00fe 0x18646628015009e 0xa43c381811062 0x1144598001000e))))) (q (q (q (q (w 0x2c2b885b30022 0x1d9a007c005001a 0x1143c3800f02f2 0x1674033400f800e) (w 0x4c1a48b550346 0x2400d401380aa 0x2d5403840098026 0x2294033801d0b3a)) (q (w 0x24c01b40098012 0x186405080150b36 0x1840358009059e 0x22cc00381290002) (w 0x15c42d98011008a 0x3c002800d0016 0x27ac02988a48003 0x229448e400980a2))) (q (q (w 0x300c03f81c31182 0x166c0048015065a 0xbc1a280a10b32 0x9425588310c32) (w 0x9c000876701a2 0x1d400c80070252 0x16cc00888b3001e 0x114002800b0ae2)) (q (w 0x7c000c30d001a 0x60008097189e 0x205a003c057102d 0x16bc40d803f189e) (w 0x11fc0068001101a 0x203c00180068013 0x1600080050012 0x1a440b80030851)))) (w 0x1000a 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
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
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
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
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h28 h44 h59 h64 h91 h108 h111 h114 h116 h122
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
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
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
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
  have good : Claims4 f s2598598 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4050 u91 91),(R u1 Z7 1),(R u1 Z7 1)⟩,(R Z1040 u116 116),(R u101 Z1939 101),(R (R Z3260 u111 111) u123 123)⟩,⟨⟨Z190,Z4129,Z190,Z190⟩,Z1231,(R (R Z2192 u41 41) u44 44),Z3570⟩,⟨Z510,Z1533,(R (R u114 Z2592 114) u122 122),Z3896⟩,⟨(R u16 Z783 16),(R u114 Z1752 114),Z2887,Z3972⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4067,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1105 85),Z2011,Z3304⟩,⟨⟨Z346,Z4156,Z346,Z346⟩,Z1325,Z2339,Z3653⟩,⟨Z547,Z1552,Z2665,Z3917⟩,⟨(R u21 (R u1 Z836 1) 21),Z1801,(R u121 Z2943 121),Z3994⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4085,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1166 85),Z2051,Z3331⟩,⟨(R u65 Z449 65),Z1437,Z2370,Z3735⟩,⟨Z651,Z1587,Z2793,Z3935⟩,⟨(R u114 Z927 114),Z1848,(R (R (R Z3100 u116 116) u122 122) u123 123),Z4015⟩⟩,⟨⟨⟨Z173,Z4107,Z173,Z173⟩,Z1214,Z2112,Z3509⟩,⟨Z489,(R u85 Z1490 85),Z2408,Z3859⟩,⟨(R Z723 u80 80),(R Z1655 u80 80),Z2841,Z3952⟩,⟨Z989,(R u101 Z1895 101),(R (R Z3183 u58 58) u61 61),Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4054 u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1061 85),(R u37 Z1960 37),Z3292⟩,⟨⟨Z286,Z4134,Z286,Z286⟩,(R Z1282 u91 91),(R (R Z2220 u108 108) u123 123),Z3578⟩,⟨Z517,Z1539,Z2639,Z3901⟩,⟨(R u16 Z787 16),Z1756,Z2899,Z3980⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4072,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1109 85),Z2029,Z3308⟩,⟨⟨(R Z400 u80 80),Z4161,(R Z400 u80 80),(R Z400 u80 80)⟩,(R Z1337 u122 122),Z2346,Z3660⟩,⟨Z565,Z1558,(R u37 (R u21 Z2716 21) 37),Z3921⟩,⟨(R u85 (R u65 Z873 65) 85),Z1811,(R u59 (R u57 Z3001 57) 59),Z3998⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4091,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1170 85),Z2055,Z3339⟩,⟨Z462,(R Z1441 u91 91),Z2374,Z3762⟩,⟨(R Z670 u69 69),Z1599,(R u114 Z2797 114),Z3939⟩,⟨Z936,(R Z1867 u116 116),(R (R (R Z3104 u108 108) u116 116) u122 122),Z4019⟩⟩,⟨⟨⟨Z177,Z4113,Z177,Z177⟩,Z1218,(R (R Z2139 u41 41) u44 44),Z3515⟩,⟨Z496,Z1504,(R (R Z2482 u108 108) u111 111),Z3863⟩,⟨(R u16 Z734 16),(R u37 (R u1 Z1666 1) 37),Z2852,Z3959⟩,⟨(R Z1013 u28 28),Z1905,Z3198,Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4059 u91 91),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1068 85),Z1983,Z3296⟩,⟨⟨Z291,Z4139,Z291,Z291⟩,(R (R (R Z1311 u25 25) u28 28) u58 58),(R u101 Z2307 101),Z3614⟩,⟨Z522,Z1543,(R (R Z2645 u116 116) u123 123),Z3905⟩,⟨(R u16 Z791 16),Z1765,(R Z2908 u116 116),Z3984⟩⟩,⟨⟨⟨Z87,Z4076,Z87,Z87⟩,Z1128,Z2043,Z3314⟩,⟨⟨(R Z404 u80 80),Z4165,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1358,Z2359,Z3670⟩,⟨(R Z612 u80 80),Z1563,(R u101 (R u85 Z2746 85) 101),Z3925⟩,⟨Z897,Z1818,(R u59 (R u57 Z3011 57) 59),Z4004⟩⟩,⟨⟨⟨Z141,Z4098,Z141,Z141⟩,Z1187,Z2060,Z3424⟩,⟨Z472,(R u21 Z1449 21),Z2378,Z3820⟩,⟨Z704,(R u16 Z1609 16),Z2806,Z3943⟩,⟨Z945,(R u37 Z1878 37),(R u121 Z3143 121),Z4023⟩⟩,⟨⟨⟨Z181,Z4119,Z181,Z181⟩,Z1222,Z2148,Z3522⟩,⟨Z500,Z1515,(R (R (R Z2486 u80 80) u108 108) u111 111),Z3873⟩,⟨(R (R Z772 u80 80) u111 111),(R u101 (R u65 Z1703 65) 101),Z2859,Z3963⟩,⟨Z1018,(R u37 Z1911 37),(R Z3207 u122 122),Z4041⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4063 u91 91),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1080 21),(R u101 Z1996 101),Z3300⟩,⟨⟨Z334,Z4151,Z334,Z334⟩,Z1315,(R u101 Z2322 101),Z3619⟩,⟨Z539,Z1547,Z2655,Z3911⟩,⟨(R u16 Z795 16),Z1797,(R u121 Z2939 121),Z3988⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4081,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1156 85),Z2047,Z3321⟩,⟨(R u65 Z440 65),Z1433,Z2366,Z3712⟩,⟨(R (R Z617 u80 80) u108 108),Z1575,(R Z2776 u50 50),Z3929⟩,⟨Z923,(R Z1842 u44 44),(R u59 (R u57 Z3015 57) 59),Z4011⟩⟩,⟨⟨⟨Z160,Z4102,Z160,Z160⟩,Z1200,(R u121 Z2100 121),Z3437⟩,⟨Z479,(R u85 Z1481 85),Z2388,Z3828⟩,⟨(R Z718 u80 80),Z1645,Z2837,Z3948⟩,⟨Z981,(R u101 Z1890 101),Z3158,Z4029⟩⟩,⟨⟨⟨Z185,Z4123,Z185,Z185⟩,Z1226,(R (R Z2167 u108 108) u122 122),Z3564⟩,⟨Z504,Z1527,(R u114 Z2586 114),Z3878⟩,⟨(R u16 Z778 16),Z1727,(R Z2881 u64 64),Z3968⟩,⟨Z1029,(R u101 Z1935 101),Z3239,Z4046⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4051 u91 91),(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z1041 u116 116),(R u101 Z1941 101),(R (R Z3262 u111 111) u123 123)⟩,⟨⟨Z191,Z4130,Z191,Z191⟩,(R u121 Z1268 121),Z2211,Z3572⟩,⟨Z512,Z1536,(R (R (R u114 Z2593 114) u116 116) u122 122),Z3897⟩,⟨(R u16 Z784 16),Z1753,Z2888,Z3974⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4068,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1106 85),Z2016,Z3305⟩,⟨⟨(R Z349 u69 69),Z4157,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1328,Z2341,Z3654⟩,⟨Z551,Z1553,Z2666,Z3918⟩,⟨(R u21 (R u1 Z842 1) 21),Z1808,(R u121 Z2944 121),Z3995⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4086,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1167 85),Z2052,Z3333⟩,⟨(R u65 Z450 65),Z1438,Z2371,Z3752⟩,⟨Z654,Z1588,Z2794,Z3936⟩,⟨(R u114 Z928 114),Z1851,(R (R (R Z3101 u108 108) u122 122) u123 123),Z4016⟩⟩,⟨⟨⟨Z174,Z4110,Z174,Z174⟩,Z1215,Z2117,Z3510⟩,⟨Z491,(R u85 Z1493 85),Z2435,Z3860⟩,⟨Z724,(R Z1656 u80 80),Z2849,Z3954⟩,⟨Z1001,(R u101 Z1896 101),(R (R Z3184 u58 58) u64 64),(R Z4034 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4055 u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1062 85),(R u37 Z1961 37),Z3293⟩,⟨⟨Z287,Z4136,Z287,Z287⟩,Z1288,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3589⟩,⟨Z518,Z1540,(R (R Z2641 u116 116) u123 123),(R Z3902 u91 91)⟩,⟨(R u16 Z788 16),(R u114 Z1757 114),Z2900,Z3981⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4073,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1110 85),Z2030,Z3309⟩,⟨⟨(R Z401 u80 80),Z4162,(R Z401 u80 80),(R Z401 u80 80)⟩,(R Z1338 u122 122),Z2348,Z3663⟩,⟨(R (R Z589 u28 28) u44 44),Z1559,(R u101 (R u85 Z2736 85) 101),Z3922⟩,⟨(R u85 (R u65 Z875 65) 85),Z1813,(R u59 (R u57 Z3002 57) 59),Z3999⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4095,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1171 85),Z2056,Z3341⟩,⟨Z465,(R Z1442 u91 91),Z2375,Z3763⟩,⟨Z678,(R Z1600 u91 91),(R u114 Z2798 114),Z3940⟩,⟨Z941,(R (R Z1868 u108 108) u116 116),(R u121 Z3132 121),Z4020⟩⟩,⟨⟨⟨Z178,Z4114,Z178,Z178⟩,Z1219,(R (R (R Z2140 u41 41) u44 44) u58 58),Z3517⟩,⟨Z497,Z1507,(R (R (R Z2483 u80 80) u108 108) u111 111),Z3864⟩,⟨Z764,(R u37 (R u1 Z1672 1) 37),Z2853,Z3960⟩,⟨(R Z1014 u28 28),(R u37 Z1907 37),Z3199,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4060 u91 91),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1073 85),(R u101 Z1985 101),Z3297⟩,⟨⟨(R Z298 u69 69),Z4140,(R Z298 u69 69),(R Z298 u69 69)⟩,(R (R (R Z1312 u25 25) u28 28) u58 58),(R u101 Z2310 101),Z3615⟩,⟨Z524,Z1544,(R Z2646 u123 123),Z3907⟩,⟨(R u16 Z792 16),Z1772,Z2909,(R Z3985 u91 91)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4077,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1140 21),Z2044,Z3315⟩,⟨⟨(R Z405 u80 80),Z4166,(R Z405 u80 80),(R Z405 u80 80)⟩,(R (R Z1362 u25 25) u28 28),Z2361,Z3680⟩,⟨(R (R Z613 u80 80) u108 108),Z1565,Z2753,Z3926⟩,⟨(R Z908 u50 50),Z1822,(R u59 (R u57 Z3012 57) 59),Z4008⟩⟩,⟨⟨⟨Z151,Z4099,Z151,Z151⟩,Z1189,Z2061,Z3432⟩,⟨Z473,(R (R Z1470 u25 25) u61 61),Z2379,Z3823⟩,⟨Z705,(R (R Z1628 u28 28) u64 64),Z2811,Z3944⟩,⟨Z968,(R u37 Z1882 37),(R u121 Z3144 121),Z4024⟩⟩,⟨⟨⟨Z182,Z4120,Z182,Z182⟩,Z1223,Z2152,Z3524⟩,⟨Z501,Z1516,(R (R Z2487 u80 80) u108 108),Z3874⟩,⟨(R (R Z773 u80 80) u111 111),(R u101 (R u65 Z1704 65) 101),Z2860,Z3964⟩,⟨Z1020,(R u101 Z1932 101),(R Z3209 u122 122),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4064 u91 91),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1083 21),(R u101 Z1997 101),Z3301⟩,⟨⟨Z335,Z4152,Z335,Z335⟩,Z1316,(R Z2325 u111 111),Z3620⟩,⟨Z542,Z1548,Z2656,Z3914⟩,⟨(R u16 Z796 16),Z1798,(R u121 Z2940 121),Z3989⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4082,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1157 85),Z2048,Z3322⟩,⟨(R u65 Z441 65),Z1434,Z2367,Z3713⟩,⟨Z645,Z1579,(R u114 Z2790 114),Z3930⟩,⟨(R u114 Z924 114),(R Z1843 u44 44),Z3052,Z4012⟩⟩,⟨⟨⟨Z161,Z4103,Z161,Z161⟩,Z1201,(R u121 Z2102 121),Z3439⟩,⟨Z481,(R u85 Z1484 85),Z2389,Z3829⟩,⟨(R Z719 u80 80),Z1647,Z2838,Z3949⟩,⟨(R Z983 u91 91),(R u101 Z1891 101),(R (R (R Z3179 u58 58) u61 61) u64 64),Z4030⟩⟩,⟨⟨⟨Z186,Z4124,Z186,Z186⟩,Z1227,(R Z2168 u122 122),Z3566⟩,⟨Z505,Z1529,(R (R (R u114 Z2588 114) u116 116) u122 122),Z3879⟩,⟨(R u16 Z780 16),Z1749,Z2882,Z3969⟩,⟨Z1036,(R u101 Z1936 101),Z3246,Z4047⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4052 u91 91),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 (R Z1059 u5 5) 21),Z1957,(R (R Z3263 u111 111) u123 123)⟩,⟨⟨Z284,Z4131,Z284,Z284⟩,(R u121 Z1271 121),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3574⟩,⟨Z513,Z1537,Z2594,Z3898⟩,⟨(R u16 Z785 16),(R u114 Z1754 114),Z2889,Z3977⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4069,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1107 85),Z2017,Z3306⟩,⟨⟨(R Z352 u69 69),Z4158,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1331,Z2342,Z3656⟩,⟨Z556,Z1554,Z2667,Z3919⟩,⟨(R u85 (R u65 Z862 65) 85),Z1809,(R (R (R u121 Z2945 121) u122 122) u123 123),Z3996⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4089,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1168 85),Z2053,Z3335⟩,⟨Z455,Z1439,Z2372,Z3756⟩,⟨(R Z668 u69 69),Z1589,Z2795,Z3937⟩,⟨(R u114 Z929 114),(R (R Z1865 u108 108) u116 116),(R (R (R (R Z3102 u108 108) u116 116) u122 122) u123 123),Z4017⟩⟩,⟨⟨⟨Z175,Z4111,Z175,Z175⟩,Z1216,Z2135,Z3512⟩,⟨Z492,Z1496,(R (R Z2456 u44 44) u64 64),Z3861⟩,⟨(R u16 Z725 16),(R Z1657 u80 80),Z2850,Z3957⟩,⟨(R Z1010 u28 28),(R u101 Z1898 101),Z3186,Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4056 u91 91),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1065 85),(R u37 Z1970 37),Z3294⟩,⟨⟨Z288,Z4137,Z288,Z288⟩,Z1305,(R (R Z2222 u111 111) u123 123),Z3610⟩,⟨Z519,Z1541,(R (R Z2642 u116 116) u123 123),Z3903⟩,⟨(R u16 Z789 16),(R u114 Z1758 114),(R Z2906 u116 116),Z3982⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4074,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1111 85),Z2031,Z3310⟩,⟨⟨Z402,Z4163,Z402,Z402⟩,(R Z1339 u122 122),Z2356,Z3665⟩,⟨Z594,Z1560,(R u101 (R u85 Z2742 85) 101),Z3923⟩,⟨Z883,Z1814,(R u59 (R u57 Z3003 57) 59),Z4000⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4096,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1180,Z2057,Z3352⟩,⟨Z469,(R Z1444 u91 91),Z2376,Z3810⟩,⟨Z702,(R Z1601 u91 91),Z2799,Z3941⟩,⟨Z943,(R (R Z1869 u108 108) u116 116),(R u121 Z3137 121),Z4021⟩⟩,⟨⟨⟨Z179,Z4115,Z179,Z179⟩,Z1220,(R (R (R Z2141 u41 41) u44 44) u58 58),Z3519⟩,⟨Z498,Z1512,(R (R (R Z2484 u80 80) u108 108) u111 111),Z3866⟩,⟨Z767,(R u101 (R u65 Z1692 65) 101),Z2855,Z3961⟩,⟨(R Z1015 u28 28),(R u37 Z1908 37),(R Z3205 u122 122),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4061 u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1987 101),Z3298⟩,⟨⟨Z331,Z4149,Z331,Z331⟩,(R (R Z1313 u25 25) u58 58),(R u101 Z2311 101),Z3616⟩,⟨Z529,Z1545,Z2653,Z3908⟩,⟨(R u16 Z793 16),Z1791,(R Z2910 u116 116),(R Z3986 u91 91)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4078,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1142 21),Z2045,Z3316⟩,⟨⟨(R u65 Z434 65),Z4167,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1431,Z2362,Z3708⟩,⟨(R (R Z614 u80 80) u108 108),Z1570,Z2767,Z3927⟩,⟨Z920,(R Z1839 u44 44),(R u59 (R u57 Z3013 57) 59),Z4009⟩⟩,⟨⟨⟨Z156,Z4100,Z156,Z156⟩,Z1193,(R u121 Z2093 121),Z3433⟩,⟨Z475,(R u85 Z1475 85),Z2381,Z3825⟩,⟨Z707,Z1633,Z2813,(R Z3945 u91 91)⟩,⟨Z969,(R u37 (R Z1888 u5 5) 37),(R u121 Z3150 121),Z4025⟩⟩,⟨⟨⟨Z183,Z4121,Z183,Z183⟩,Z1224,(R (R Z2164 u108 108) u122 122),Z3525⟩,⟨Z502,Z1518,(R u121 (R u114 Z2516 114) 121),Z3875⟩,⟨(R (R Z774 u80 80) u111 111),Z1712,Z2871,(R Z3965 u91 91)⟩,⟨Z1023,(R u101 Z1933 101),(R Z3210 u122 122),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4065,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1103 85),(R u101 Z2000 101),Z3302⟩,⟨⟨Z343,Z4153,Z343,Z343⟩,Z1317,Z2329,Z3651⟩,⟨Z543,Z1549,Z2657,Z3915⟩,⟨(R u16 Z797 16),Z1799,(R u121 Z2941 121),Z3992⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4083,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1158 85),Z2049,Z3327⟩,⟨(R u65 Z443 65),Z1435,Z2368,Z3715⟩,⟨Z647,Z1582,(R u114 Z2791 114),Z3931⟩,⟨(R u114 Z925 114),(R Z1844 u44 44),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),Z4013⟩⟩,⟨⟨⟨Z162,Z4104,Z162,Z162⟩,Z1202,(R u121 Z2106 121),Z3473⟩,⟨Z486,(R u85 Z1487 85),Z2391,Z3830⟩,⟨(R Z720 u80 80),Z1650,Z2839,Z3950⟩,⟨Z985,(R u101 Z1892 101),(R (R (R Z3180 u58 58) u61 61) u64 64),Z4031⟩⟩,⟨⟨⟨Z187,Z4126,Z187,Z187⟩,Z1228,(R (R Z2169 u108 108) u122 122),Z3568⟩,⟨Z506,Z1530,(R (R (R u114 Z2589 114) u116 116) u122 122),Z3881⟩,⟨(R u16 Z781 16),(R u114 Z1750 114),(R Z2884 u64 64),Z3970⟩,⟨(R Z1038 u116 116),(R u101 Z1937 101),(R (R Z3258 u111 111) u123 123),Z4048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4053 u91 91),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1060 85),Z1958,Z3291⟩,⟨⟨Z285,Z4132,Z285,Z285⟩,(R u121 Z1280 121),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3577⟩,⟨Z515,Z1538,Z2636,Z3899⟩,⟨(R u16 Z786 16),(R u114 Z1755 114),Z2893,Z3978⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4070,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1108 85),Z2028,Z3307⟩,⟨⟨Z353,Z4160,Z353,Z353⟩,(R Z1336 u122 122),Z2345,Z3658⟩,⟨(R Z559 u91 91),Z1556,(R u37 (R u21 Z2710 21) 37),Z3920⟩,⟨(R u85 (R u65 Z868 65) 85),Z1810,(R u59 (R u57 Z3000 57) 59),Z3997⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4090,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1169 85),Z2054,Z3337⟩,⟨Z459,Z1440,Z2373,Z3759⟩,⟨(R Z669 u69 69),Z1595,(R u114 Z2796 114),Z3938⟩,⟨Z930,(R Z1866 u108 108),(R (R (R Z3103 u108 108) u116 116) u123 123),(R Z4018 u91 91)⟩⟩,⟨⟨⟨Z176,Z4112,Z176,Z176⟩,Z1217,(R (R (R Z2138 u41 41) u44 44) u58 58),Z3514⟩,⟨Z495,Z1500,Z2475,Z3862⟩,⟨(R u16 Z731 16),(R Z1658 u80 80),Z2851,Z3958⟩,⟨(R Z1011 u28 28),(R u101 (R Z1904 u69 69) 101),Z3187,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4058 u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1066 85),(R u37 Z1972 37),Z3295⟩,⟨⟨Z290,Z4138,Z290,Z290⟩,(R (R (R Z1310 u25 25) u28 28) u58 58),(R (R Z2299 u41 41) u61 61),Z3613⟩,⟨Z520,Z1542,(R (R Z2644 u116 116) u123 123),Z3904⟩,⟨(R u16 Z790 16),Z1760,(R Z2907 u116 116),Z3983⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4075,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1112 85),Z2042,Z3311⟩,⟨⟨(R Z403 u80 80),Z4164,(R Z403 u80 80),(R Z403 u80 80)⟩,(R Z1340 u122 122),Z2358,Z3668⟩,⟨Z599,Z1561,(R u101 (R u85 Z2745 85) 101),(R Z3924 u91 91)⟩,⟨Z894,Z1817,(R u59 (R u57 Z3010 57) 59),Z4003⟩⟩,⟨⟨⟨Z139,Z4097,Z139,Z139⟩,Z1182,Z2058,Z3412⟩,⟨Z471,(R Z1445 u91 91),Z2377,Z3817⟩,⟨Z703,Z1606,Z2803,Z3942⟩,⟨Z944,(R (R Z1870 u108 108) u116 116),(R u121 Z3138 121),Z4022⟩⟩,⟨⟨⟨Z180,Z4117,Z180,Z180⟩,Z1221,(R (R Z2142 u41 41) u58 58),Z3521⟩,⟨Z499,Z1513,(R (R Z2485 u80 80) u111 111),Z3868⟩,⟨(R Z771 u80 80),(R u101 (R u65 Z1698 65) 101),Z2856,Z3962⟩,⟨Z1017,(R u37 Z1910 37),(R Z3206 u122 122),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4062 u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1076,(R u101 Z1988 101),Z3299⟩,⟨⟨Z333,Z4150,Z333,Z333⟩,(R (R Z1314 u28 28) u58 58),(R u101 Z2320 101),Z3617⟩,⟨Z534,Z1546,Z2654,Z3909⟩,⟨(R u16 Z794 16),Z1796,(R Z2911 u116 116),Z3987⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4079,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1154,Z2046,Z3319⟩,⟨(R u65 Z437 65),Z1432,Z2365,Z3710⟩,⟨(R (R Z616 u80 80) u108 108),Z1572,Z2768,Z3928⟩,⟨(R u114 Z922 114),(R Z1840 u44 44),(R u59 (R u57 Z3014 57) 59),Z4010⟩⟩,⟨⟨⟨Z159,Z4101,Z159,Z159⟩,Z1195,(R u121 Z2096 121),Z3436⟩,⟨Z478,(R u85 Z1478 85),Z2386,Z3827⟩,⟨Z717,Z1641,Z2832,Z3946⟩,⟨Z972,(R u101 Z1889 101),Z3155,Z4027⟩⟩,⟨⟨⟨Z184,Z4122,Z184,Z184⟩,Z1225,(R (R Z2166 u108 108) u122 122),Z3540⟩,⟨Z503,Z1519,(R u114 Z2574 114),Z3876⟩,⟨(R (R Z775 u80 80) u111 111),Z1723,(R Z2880 u64 64),Z3966⟩,⟨Z1027,(R u101 Z1934 101),Z3211,Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4066,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1104 85),(R Z2009 u111 111),Z3303⟩,⟨⟨Z344,Z4155,Z344,Z344⟩,Z1319,Z2335,Z3652⟩,⟨Z545,Z1550,Z2664,Z3916⟩,⟨(R u16 Z798 16),Z1800,(R u121 Z2942 121),Z3993⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4084,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1159 85),Z2050,Z3328⟩,⟨(R u65 Z446 65),Z1436,Z2369,Z3716⟩,⟨Z648,Z1583,(R u114 Z2792 114),Z3933⟩,⟨Z926,Z1845,(R (R (R (R Z3099 u108 108) u116 116) u122 122) u123 123),Z4014⟩⟩,⟨⟨⟨Z172,Z4105,Z172,Z172⟩,Z1213,(R u121 Z2109 121),Z3496⟩,⟨Z488,(R u85 Z1488 85),Z2405,Z3832⟩,⟨(R Z721 u80 80),(R Z1653 u80 80),Z2840,Z3951⟩,⟨(R Z988 u91 91),(R u101 Z1894 101),(R (R (R Z3181 u58 58) u61 61) u64 64),Z4032⟩⟩,⟨⟨⟨Z188,Z4128,Z188,Z188⟩,Z1230,Z2170,Z3569⟩,⟨Z509,Z1532,(R (R (R u114 Z2591 114) u116 116) u122 122),Z3895⟩,⟨(R u16 Z782 16),Z1751,(R Z2885 u64 64),Z3971⟩,⟨(R Z1039 u116 116),(R u101 Z1938 101),(R Z3259 u123 123),Z4049⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

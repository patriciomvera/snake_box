import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2755963 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3490079) (lf 155653) (lf 155653)) (node (lf 8191210140627843072142) (lf 125356405981236) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 1441187619047604256) (lf 69825364451415)) (node (node (lf 92919001325703) (lf 3244363) (lf 92919001325703) (lf 92919001325703)) (node (lf 56628540137479) (lf 14227865684) (lf 56628540137479) (lf 56628540137479)) (lf 57729796874311) (lf 57731273269289)) (node (node (lf 46730922074131) (lf 3473785) (lf 46730922074131) (lf 46730922074131)) (lf 4228243495) (lf 14966989007) (lf 1007715)) (node (node (lf 118209782210711) (lf 109961632350236) (lf 118209782210711) (lf 118209782210711)) (lf 34638307581975) (lf 9076798002144061571222) (lf 8523735103))) (node (node (node (lf 4630683653) (lf 3424553) (lf 4630683653) (lf 4630683653)) (node (lf 35736342700049) (lf 12214689846) (lf 35736342700049) (lf 35736342700049)) (lf 55530505183301) (lf 6510338081)) (node (node (lf 24740957921293) (lf 3490135) (lf 24740957921293) (lf 24740957921293)) (node (lf 26940786663461) (lf 15301640288) (lf 26940786663461) (lf 26940786663461)) (lf 8560262142083443769540) (lf 15638241481)) (node (node (lf 117108257235091) (lf 3342721) (lf 117108257235091) (lf 117108257235091)) (lf 1450033) (lf 12396644407632502292496) (lf 1728691)) (node (node (lf 119307817394327) (lf 13087522846) (lf 119307817394327) (lf 119307817394327)) (lf 8254873627) (lf 1117012018962530456) (lf 1729450434685042752))) (node (node (node (lf 2617368583) (lf 3424565) (lf 2617368583) (lf 2617368583)) (node (lf 319523) (lf 138551351017536) (lf 319523) (lf 319523)) (lf 117111747289221) (lf 13134568226422340206628)) (node (node (lf 96217938927759) (lf 3539297) (lf 96217938927759) (lf 96217938927759)) (node (lf 1044928033423917192) (lf 138553901154406) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 1794255) (lf 2056427)) (node (node (lf 30238247673875) (lf 9664552976) (lf 30238247673875) (lf 30238247673875)) (lf 12953460909) (lf 14295916691) (lf 16577781975)) (node (node (lf 10404368998033204142098) (lf 13422362659) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 16980025517) (lf 9224371956933029675162) (lf 3383707))) (node (node (node (lf 22541666164743) (lf 3227973) (lf 22541666164743) (lf 22541666164743)) (node (lf 99517145063557) (lf 16644595832) (lf 99517145063557) (lf 99517145063557)) (lf 127007486189767) (lf 108203214755541699262988326)) (node (node (lf 1204243) (lf 3342701) (lf 1204243) (lf 1204243)) (lf 1417261) (lf 14832738501) (lf 16040911055)) (node (node (lf 84023517438318590189256710) (lf 117657945423896) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12148170899) (lf 972894631594852500) (lf 8523833403)) (node (node (lf 14832345243) (lf 117659019165736) (lf 14832345243) (lf 14832345243)) (lf 69823216607263) (lf 121510733455517) (lf 3277079)))) (node (node (node (node (lf 1204357) (lf 3244321) (lf 1204357) (lf 1204357)) (node (lf 18144022470673) (lf 136351522422836) (lf 18144022470673) (lf 18144022470673)) (lf 12953460897) (lf 69825364418591)) (node (node (lf 110510650499205) (lf 3211601) (lf 110510650499205) (lf 110510650499205)) (node (lf 100617059377319) (lf 15772319828) (lf 100617059377319) (lf 100617059377319)) (lf 57729796874249) (lf 66527500509225)) (node (node (lf 29139004497941) (lf 3219847) (lf 29139004497941) (lf 29139004497941)) (lf 7449468943) (lf 16040714439) (lf 811059)) (node (node (lf 7896026205551422750854) (lf 125354795368476) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 11437512780695877238806) (lf 119311441764553) (lf 115457101795695841518534718))) (node (node (node (lf 10000343173) (lf 3162411) (lf 10000343173) (lf 10000343173)) (node (lf 87046201075363972919820312) (lf 12214845494) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (lf 55531042086981) (lf 12986944728738600452128)) (node (node (lf 9887797121271134789636) (lf 3277149) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 10920940892388331929636) (lf 16643981408) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 8560262142083443769480) (lf 128108474212521)) (node (node (lf 99516339658901) (lf 92368640737296) (lf 99516339658901) (lf 99516339658901)) (lf 26941055115281) (lf 14027432081) (lf 8121147495)) (node (node (lf 119307280490633) (lf 10603986974) (lf 119307280490633) (lf 119307280490633)) (lf 12953542813) (lf 6241869851) (lf 3227907))) (node (node (node (lf 4765048839) (lf 3359031) (lf 4765048839) (lf 4765048839)) (node (lf 29140078370853) (lf 14227767363) (lf 29140078370853) (lf 29140078370853)) (lf 8412670172895966150788) (lf 128108474179749)) (node (node (lf 927828394321764486) (lf 3391845) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 483373) (lf 16912449643) (lf 483373) (lf 483373)) (lf 1053962173398220994) (lf 16980484325)) (node (node (lf 47830836387863) (lf 9664708624) (lf 47830836387863) (lf 47830836387863)) (lf 11879653521) (lf 51132995510293) (lf 206716307161192)) (node (node (lf 87421711769747) (lf 15301640227) (lf 87421711769747) (lf 87421711769747)) (lf 1564735) (lf 68725718605909) (lf 3326217))) (node (node (node (lf 40133315338245) (lf 3211591) (lf 40133315338245) (lf 40133315338245)) (node (lf 810742502202318980) (lf 1597566) (lf 810742502202318980) (lf 810742502202318980)) (lf 127007083520135) (lf 9076870068535266394310)) (node (node (lf 5570224147) (lf 3309935) (lf 5570224147) (lf 5570224147)) (lf 7315234853) (lf 14832738445) (lf 16040960233)) (node (node (lf 118207768879251) (lf 10201423896) (lf 118207768879251) (lf 118207768879251)) (lf 29140480991253) (lf 52232641372183) (lf 16980598971)) (node (node (lf 52231030448159) (lf 11275165736) (lf 52231030448159) (lf 52231030448159)) (lf 106115691405495) (lf 139103053717661) (lf 3473689)))) (node (node (node (node (lf 1597587) (lf 3309861) (lf 1597587) (lf 1597587)) (node (lf 35736342749209) (lf 12214362166) (lf 35736342749209) (lf 35736342749209)) (lf 680003) (lf 122610177982670)) (node (node (lf 92919001391241) (lf 3424597) (lf 92919001391241) (lf 92919001391241)) (node (lf 127005875314855) (lf 14362083414) (lf 127005875314855) (lf 127005875314855)) (lf 12101532530700077023240) (lf 128108608659625)) (node (node (lf 46732801155093) (lf 3441021) (lf 46732801155093) (lf 46732801155093)) (lf 16040468655) (lf 8781650092566125265038) (lf 2023651)) (node (node (lf 18143619768329) (lf 136349911810076) (lf 18143619768329) (lf 18143619768329)) (lf 1107989974220161190) (lf 119311441666201) (lf 8523817057))) (node (node (node (lf 11074183301) (lf 3326251) (lf 11074183301) (lf 11074183301)) (node (lf 106113677910173) (lf 116561118134336) (lf 106113677910173) (lf 106113677910173)) (lf 97926681079912863791333380) (lf 15504023779)) (node (node (lf 918828892453707908) (lf 3318163) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 10920940892388331913224) (lf 15301697636) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 745551) (lf 136904835670185)) (node (node (lf 117110136316053) (lf 9664225296) (lf 117110136316053) (lf 117110136316053)) (lf 97318524493969) (lf 5839167571) (lf 8523800663)) (node (node (lf 972865490711134356) (lf 15771877406) (lf 972865490711134356) (lf 972865490711134356)) (lf 16980074653) (lf 104576584825608357357961242) (lf 3326211))) (node (node (node (lf 13355786375) (lf 3522871) (lf 13355786375) (lf 13355786375)) (node (lf 55528088969221) (lf 786499) (lf 55528088969221) (lf 55528088969221)) (lf 56630687899719) (lf 1044961022799544484)) (node (node (lf 82209907429028706310520840) (lf 3359079) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 876603) (lf 138555109113976) (lf 876603) (lf 876603)) (lf 6241755205) (lf 16980484269)) (node (node (lf 30238650327059) (lf 92369177608216) (lf 30238650327059) (lf 30238650327059)) (lf 3959857203) (lf 12544200348022960848916) (lf 16712122584)) (node (node (lf 981871590655615122) (lf 1032227) (lf 981871590655615122) (lf 981871590655615122)) (lf 69823350956087) (lf 53332555767837) (lf 3293455))) (node (node (node (lf 40133852274697) (lf 3375433) (lf 40133852274697) (lf 40133852274697)) (node (lf 1026919682631049348) (lf 125357748158536) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 7896134315035445444742) (lf 9076870068535266164902)) (node (node (lf 12013707411) (lf 3391859) (lf 12013707411) (lf 12013707411)) (lf 15906218149) (lf 7449747535) (lf 130857723297968)) (node (node (lf 100615582834823) (lf 10201579544) (lf 100615582834823) (lf 100615582834823)) (lf 1387137825643986964) (lf 12618104419007622332438) (lf 1711436586065690716)) (node (node (lf 86441664369572614550765582) (lf 11275321384) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 106115691307167) (lf 1826911) (lf 3277083)))) (node (node (node (node (lf 1409359877) (lf 3309863) (lf 1409359877) (lf 1409359877)) (node (lf 35736342732825) (lf 117659958689846) (lf 35736342732825) (lf 35736342732825)) (lf 1728707) (lf 53332690051153)) (node (node (lf 6198790635083801870468) (lf 3359063) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 819750800968704134) (lf 15772336214) (lf 819750800968704134) (lf 819750800968704134)) (lf 119311039013061) (lf 136904835915977)) (node (node (lf 46732801122309) (lf 3506559) (lf 46732801122309) (lf 46732801122309)) (lf 12819226767) (lf 53331750395977) (lf 2056403)) (node (node (lf 1261025489527685128) (lf 92369580261406) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 9076653868811560468630) (lf 136903762026649) (lf 8389599297))) (node (node (node (lf 1105927) (lf 3277107) (lf 1105927) (lf 1105927)) (node (lf 106113677893777) (lf 126456722931776) (lf 106113677893777) (lf 106113677893777)) (lf 125908377215173) (lf 59930162520101)) (node (node (lf 43432789811215) (lf 3440993) (lf 43432789811215) (lf 43432789811215)) (node (lf 128104447385737) (lf 15301853284) (lf 128104447385737) (lf 128104447385737)) (lf 1679555) (lf 1007723)) (node (node (lf 6641530511650192507012) (lf 117657408552976) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11879702673) (lf 5839151123) (lf 7986667575)) (node (node (lf 17044376608787) (lf 11274616867) (lf 17044376608787) (lf 17044376608787)) (lf 12953428125) (lf 14967070931) (lf 3449251))) (node (node (node (lf 11208417415) (lf 3440961) (lf 11208417415) (lf 11208417415)) (node (lf 88255274414894044026257412) (lf 15435874371) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 56630687883271) (lf 57731273252903)) (node (node (lf 7674638247921714299016) (lf 3539303) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1925293) (lf 14027432133) (lf 69826438291535)) (node (node (lf 47830836371463) (lf 10201096216) (lf 47830836371463) (lf 47830836371463)) (lf 3959840787) (lf 121510599237781) (lf 8523849851)) (node (node (lf 85837127537679366701088780) (lf 11274838056) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 69823216705567) (lf 68725718556701) (lf 3522835))) (node (node (node (lf 79791760605864921497911300) (lf 3490121) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 30239321546759) (lf 136352864600136) (lf 30239321546759) (lf 30239321546759)) (lf 1646665) (lf 57731273498697)) (node (node (lf 7748434236364146507923) (lf 3375481) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3288719399) (lf 7449862223) (lf 129757943038128)) (node (node (lf 118208171532435) (lf 98966515908636) (lf 118208171532435) (lf 118208171532435)) (lf 99517816152213) (lf 119311441649815) (lf 139105000063196)) (node (node (lf 7010483411371519295630) (lf 109963242962996) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 860289795624386718) (lf 69825498701911) (lf 3490077))))) (node (node (node (node (node (lf 155655) (lf 3522847) (lf 155655) (lf 155655)) (node (lf 8191210140077751713934) (lf 126455917625396) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 12953575601) (lf 52232909938719)) (node (node (lf 110511187370119) (lf 3260747) (lf 110511187370119) (lf 110511187370119)) (node (lf 88858040197222780681601030) (lf 125358553464916) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 44535120453641) (lf 66527500738633)) (node (node (lf 46731190509587) (lf 3506553) (lf 46731190509587) (lf 46731190509587)) (lf 3154436111) (lf 16040730831) (lf 1007699)) (node (node (lf 118209782145159) (lf 116558702215196) (lf 118209782145159) (lf 118209782145159)) (lf 11437260579116744491030) (lf 9076770979996205891734) (lf 8523604031))) (node (node (node (lf 4630814725) (lf 3457321) (lf 4630814725) (lf 4630814725)) (node (lf 53328528744465) (lf 15772074038) (lf 53328528744465) (lf 53328528744465)) (lf 55531042054213) (lf 6510321745)) (node (node (lf 42333143965709) (lf 3539287) (lf 42333143965709) (lf 42333143965709)) (node (lf 22542605918217) (lf 15435874400) (lf 22542605918217) (lf 22542605918217)) (lf 7969930299079227113608) (lf 15638241449)) (node (node (lf 117108525670547) (lf 83572547584016) (lf 117108525670547) (lf 117108525670547)) (lf 35737416622121) (lf 14027448521) (lf 1126035161941164210)) (node (node (lf 119307280507017) (lf 109961766567966) (lf 119307280507017) (lf 119307280507017)) (lf 11585104751532957909018) (lf 1117012018962432152) (lf 3162371))) (node (node (node (lf 4764852231) (lf 3473717) (lf 4764852231) (lf 4764852231)) (node (lf 417827) (lf 12885934144) (lf 417827) (lf 417827)) (lf 125908377182341) (lf 13134550210374361710628)) (node (node (lf 113810124972175) (lf 3309923) (lf 113810124972175) (lf 113810124972175)) (node (lf 1044931881915957384) (lf 15436071014) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 1925327) (lf 1941613)) (node (node (lf 47830433718291) (lf 15771762704) (lf 47830433718291) (lf 47830433718291)) (lf 11879686289) (lf 14698602707) (lf 16577781943)) (node (node (lf 10404369013426501156891) (lf 14227767331) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 16980025501) (lf 1810525) (lf 3457287))) (node (node (node (lf 40133852209159) (lf 3260741) (lf 40133852209159) (lf 40133852209159)) (node (lf 125906229469349) (lf 16912449603) (lf 125906229469349) (lf 125906229469349)) (lf 113812943986823) (lf 108203214782563847118569510)) (node (node (lf 1543675923) (lf 3211631) (lf 1543675923) (lf 1543675923)) (lf 3288703013) (lf 15906480325) (lf 16040911023)) (node (node (lf 84023517546408279781031942) (lf 10201333784) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12550856883) (lf 990909030104334484) (lf 8255135803)) (node (node (lf 14832345237) (lf 11275075624) (lf 14832345237) (lf 14832345237)) (lf 96111964126363120197550110) (lf 139103053766813) (lf 3375385)))) (node (node (node (node (lf 1597573) (lf 3178789) (lf 1597573) (lf 1597573)) (node (lf 35736342749213) (lf 138550545711156) (lf 35736342749213) (lf 35736342749213)) (lf 106115624206496) (lf 105785658228184424664121374)) (node (node (lf 92919001325701) (lf 3244369) (lf 92919001325701) (lf 92919001325701)) (node (lf 96218610196615) (lf 136353669906516) (lf 96218610196615) (lf 96218610196615)) (lf 12101532530700077023300) (lf 15638257893)) (node (node (lf 46731190542357) (lf 3309947) (lf 46731190542357) (lf 46731190542357)) (lf 11879702695) (lf 13893165199) (lf 679987)) (node (node (lf 1253401) (lf 126454307012636) (lf 1253401) (lf 1253401)) (lf 11437512784544503480342) (lf 136903762043093) (lf 8523849849))) (node (node (node (lf 11074084997) (lf 3195179) (lf 11074084997) (lf 11074084997)) (node (lf 87046201075363972919820304) (lf 12885450816) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 46734412128261) (lf 1859683)) (node (node (lf 86321394720901) (lf 3342685) (lf 86321394720901) (lf 86321394720901)) (node (lf 89464347790445215167578120) (lf 16912449632) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 8560262142083443753096) (lf 16712016073)) (node (node (lf 117108525703317) (lf 98965710602256) (lf 117108525703317) (lf 117108525703317)) (lf 35737416572945) (lf 14027399313) (lf 8121147479)) (node (node (lf 119307817394313) (lf 125354929586206) (lf 119307817394313) (lf 119307817394313)) (lf 16980123835) (lf 6376087635) (lf 3252619))) (node (node (node (lf 79187223900077411688054791) (lf 3408183) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 55528357437477) (lf 14228676692) (lf 55528357437477) (lf 55528357437477)) (lf 1630279) (lf 130307497435301)) (node (node (lf 927837190414786694) (lf 3457381) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 876589) (lf 16913358972) (lf 876589) (lf 876589)) (lf 5436448837) (lf 15906676941)) (node (node (lf 30238247673863) (lf 85772107743256) (lf 30238247673863) (lf 30238247673863)) (lf 12953460881) (lf 1531274456545771588) (lf 136905775456473)) (node (node (lf 102815008792731) (lf 15435874339) (lf 102815008792731) (lf 102815008792731)) (lf 35738356244535) (lf 51133398294557) (lf 3178765))) (node (node (node (lf 22541666164741) (lf 3227975) (lf 22541666164741) (lf 22541666164741)) (node (lf 1026919682631073957) (lf 116561655005256) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 127008023109831) (lf 9076870068535266394278)) (node (node (lf 82814444134824463330082835) (lf 3342703) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11879686309) (lf 1695823) (lf 16040960209)) (node (node (lf 87421443301511) (lf 15771828248) (lf 87421443301511) (lf 87421443301511)) (lf 1387137825643986964) (lf 12618104422856248672326) (lf 2072701)) (node (node (lf 34636696870935) (lf 15771959336) (lf 34636696870935) (lf 34636696870935)) (lf 106115691405471) (lf 139103053652125) (lf 3490073)))) (node (node (node (node (lf 106662426886276) (lf 3326245) (lf 106662426886276) (lf 106662426886276)) (node (lf 53328528793625) (lf 13087719478) (lf 53328528793625) (lf 53328528793625)) (lf 811075) (lf 122610177982622)) (node (node (lf 110511187435657) (lf 3473749) (lf 110511187435657) (lf 110511187435657)) (node (lf 127004935774343) (lf 125358687682646) (lf 127004935774343) (lf 127004935774343)) (lf 12101532530700077006856) (lf 16712016103)) (node (node (lf 29139004465157) (lf 3359103) (lf 29139004465157) (lf 29139004465157)) (lf 12819226791) (lf 1712209) (lf 2023635)) (node (node (lf 10330320810210796666888) (lf 138548935098396) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1107989974220161174) (lf 136903762043033) (lf 8523817025))) (node (node (node (lf 13221666949) (lf 3178801) (lf 13221666949) (lf 13221666949)) (node (lf 106113677910169) (lf 117660629778496) (lf 106113677910169) (lf 106113677910169)) (lf 97926681115943859833552900) (lf 1053968771944571074)) (node (node (lf 1171471) (lf 3342687) (lf 1171471) (lf 1171471)) (node (lf 92919941079177) (lf 15772450916) (lf 92919941079177) (lf 92919941079177)) (lf 876635) (lf 893035)) (node (node (lf 117108525670533) (lf 13087408144) (lf 117108525670533) (lf 117108525670533)) (lf 11879702697) (lf 6107603027) (lf 8523800631)) (node (node (lf 972861642219094152) (lf 136350046027806) (lf 972861642219094152) (lf 972861642219094152)) (lf 12953493677) (lf 14967087323) (lf 3350935))) (node (node (node (lf 10134610055) (lf 3359035) (lf 10134610055) (lf 10134610055)) (node (lf 55528894341157) (lf 1597536) (lf 55528894341157) (lf 55528894341157)) (lf 47833655336967) (lf 1062975421309026468)) (node (node (lf 82209907429036952849072140) (lf 3408231) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 10994736881380318609442) (lf 16644030584) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 7315497029) (lf 139104127590573)) (node (node (lf 47830836371475) (lf 98966247473176) (lf 47830836371475) (lf 47830836371475)) (lf 3557187603) (lf 1531274456545656852) (lf 136905708339416)) (node (node (lf 981886983818403986) (lf 98967321215016) (lf 981886983818403986) (lf 981886983818403986)) (lf 69823350956063) (lf 68725987057693) (lf 3326223))) (node (node (node (lf 40134926016521) (lf 3408201) (lf 40134926016521) (lf 40134926016521)) (node (lf 1368103) (lf 126457259802696) (lf 1368103) (lf 1368103)) (lf 8486430125394151096454) (lf 9076870067985174806694)) (node (node (lf 14161191059) (lf 3506547) (lf 14161191059) (lf 14161191059)) (lf 1417357) (lf 6375989319) (lf 1071986469257216176)) (node (node (lf 118207768879239) (lf 86871887822876) (lf 118207768879239) (lf 118207768879239)) (lf 1387137825643986964) (lf 12618104422856248573974) (lf 16980599021)) (node (node (lf 86441664369572064459407374) (lf 100067638165556) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 105015911309471) (lf 53332690034775) (lf 3326235)))) (node (node (node (node (lf 2483101701) (lf 3326247) (lf 2483101701) (lf 2483101701)) (node (lf 53328528777241) (lf 12214599734) (lf 53328528777241) (lf 53328528777241)) (lf 1859779) (lf 6510338141)) (node (node (lf 7379454313395251101828) (lf 3408215) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1035923583082487942) (lf 136353804124246) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 128107668906181) (lf 136904835915945)) (node (node (lf 83417800140907063963435012) (lf 3539327) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 16040583343) (lf 44535388905489) (lf 2056371)) (node (node (lf 1261025489527668744) (lf 98966650126366) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 4228341787) (lf 136903761928345) (lf 8389402689))) (node (node (node (lf 1543577607) (lf 3309875) (lf 1543577607) (lf 1543577607)) (node (lf 106113677861009) (lf 12885778496) (lf 106113677861009) (lf 106113677861009)) (lf 117111478853765) (lf 55531981545509)) (node (node (lf 9961593105863934074886) (lf 3473761) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 792726454291169416) (lf 15435915366) (lf 792726454291169416) (lf 792726454291169416)) (lf 1794253) (lf 1941739)) (node (node (lf 7822230220957683957892) (lf 9664462864) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 106114751766697) (lf 6107586579) (lf 16712130791)) (node (node (lf 32437673631771) (lf 12080021539) (lf 32437673631771) (lf 32437673631771)) (lf 16980123821) (lf 16846151899) (lf 3482023))) (node (node (node (lf 13355901063) (lf 3522881) (lf 13355901063) (lf 13355901063)) (node (lf 99517413531813) (lf 15436636262) (lf 99517413531813) (lf 99517413531813)) (lf 98531217785703672605851654) (lf 61029808365607)) (node (node (lf 7674638256168252850316) (lf 3178861) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1532079) (lf 14832771277) (lf 69826438291503)) (node (node (lf 47832447049751) (lf 13087473688) (lf 47832447049751) (lf 47832447049751)) (lf 92484965266054652776169490) (lf 119311307415701) (lf 8389615707)) (node (node (lf 10478164982626875818004) (lf 13087604776) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 34638307647519) (lf 105181121531399715726917660) (lf 3178773))) (node (node (node (lf 84122371432583) (lf 3539273) (lf 84122371432583) (lf 84122371432583)) (node (lf 56628540153895) (lf 138551887888456) (lf 56628540153895) (lf 56628540153895)) (lf 44535120453701) (lf 57731273498665)) (node (node (lf 1220629) (lf 3408249) (lf 1220629) (lf 1220629)) (lf 4228259887) (lf 6375989263) (lf 974947)) (node (node (lf 118209782145171) (lf 100066027552796) (lf 118209782145171) (lf 118209782145171)) (lf 12148056213) (lf 135804250415255) (lf 8523833455)) (node (node (lf 8191075032088930599054) (lf 116560312827956) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 1581121) (lf 53332690001951) (lf 3522845))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3178785) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1318945) (lf 12080472116) (lf 1318945) (lf 1318945)) (lf 12953575585) (lf 69825364418639)) (node (node (lf 110512261111943) (lf 3293515) (lf 110512261111943) (lf 110512261111943)) (node (lf 88859811084653856798556166) (lf 126458065109076) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 57729796874309) (lf 66527500738601)) (node (node (lf 46732801122323) (lf 3539321) (lf 46732801122323) (lf 46732801122323)) (lf 7449468967) (lf 14027448463) (lf 1007667)) (node (node (lf 6715326495144419672198) (lf 117658213859356) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 11437512784544503578662) (lf 9076798002144061472918) (lf 69827243532351))) (node (node (node (lf 78582687194285503361908741) (lf 3506473) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 53330676293657) (lf 136351656640566) (lf 53330676293657) (lf 53330676293657)) (lf 46734143692805) (lf 6510321697)) (node (node (lf 24740957888517) (lf 3359067) (lf 24740957888517) (lf 24740957888517)) (node (lf 57727112241189) (lf 876640) (lf 57727112241189) (lf 57727112241189)) (lf 8560226109437932765320) (lf 136904835899593)) (node (node (lf 117110136283283) (lf 85771570872336) (lf 117110136283283) (lf 117110136283283)) (lf 26941189333009) (lf 14027448465) (lf 2023543)) (node (node (lf 88520954912905) (lf 116558836432926) (lf 88520954912905) (lf 88520954912905)) (lf 1564859) (lf 6376104027) (lf 3187075))) (node (node (node (lf 2617434119) (lf 3506485) (lf 2617434119) (lf 2617434119)) (node (lf 811043) (lf 13422362691) (lf 811043) (lf 811043)) (lf 7822338331541218279556) (lf 13134568226422339960868)) (node (node (lf 96217938911367) (lf 3342691) (lf 96217938911367) (lf 96217938911367)) (node (lf 1044931881915941000) (lf 16643981419) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 1794243) (lf 68726792429645)) (node (node (lf 17044108140551) (lf 136349106503696) (lf 17044108140551) (lf 17044108140551)) (lf 106114751733905) (lf 14430134419) (lf 16577650871)) (node (node (lf 10404369013426366930962) (lf 14362001443) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 16979959965) (lf 53332555817045) (lf 3178761))) (node (node (node (lf 40134925950983) (lf 3293509) (lf 40134925950983) (lf 40134925950983)) (node (lf 125905424130181) (lf 16913031292) (lf 125905424130181) (lf 125905424130181)) (lf 127008023060679) (lf 128108608413863)) (node (node (lf 1812111379) (lf 3244399) (lf 1812111379) (lf 1812111379)) (lf 7315267629) (lf 13758931085) (lf 16040714415)) (node (node (lf 87421443301523) (lf 125354526933016) (lf 87421443301523) (lf 87421443301523)) (lf 12282388627) (lf 990910679573102740) (lf 114248139091603012690067514)) (node (node (lf 8117288054694580748428) (lf 125355600674856) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 96114251527134608856825886) (lf 139103053717709) (lf 3408153)))) (node (node (node (node (lf 1204359) (lf 3227941) (lf 1204359) (lf 1204359)) (node (lf 53328528793629) (lf 12080627764) (lf 53328528793629) (lf 53328528793629)) (lf 565315) (lf 122610245099679)) (node (node (lf 110511187370117) (lf 3375445) (lf 110511187370117) (lf 110511187370117)) (node (lf 127005338443943) (lf 138552693194836) (lf 127005338443943) (lf 127005338443943)) (lf 12101424440460528091144) (lf 136904835916005)) (node (node (lf 29138736029701) (lf 3342715) (lf 29138736029701) (lf 29138736029701)) (lf 12819243183) (lf 16040845519) (lf 13651140118577370775602)) (node (node (lf 18143619768341) (lf 10469859356) (lf 18143619768341) (lf 18143619768341)) (lf 93696104730988573316399126) (lf 119311441764505) (lf 8523849825))) (node (node (node (lf 13221568645) (lf 3244331) (lf 13221568645) (lf 13221568645)) (node (lf 88521357631641) (lf 13087801408) (lf 88521357631641) (lf 88521357631641)) (lf 55531042021381) (lf 6913040483)) (node (node (lf 112710479126669) (lf 3211615) (lf 112710479126669) (lf 112710479126669)) (node (lf 10920940888539839889416) (lf 1032288) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 647245) (lf 16712016041)) (node (node (lf 99516071190661) (lf 100065222246416) (lf 99516071190661) (lf 99516071190661)) (lf 11215908654132681342992) (lf 941365585509941392) (lf 8121147447)) (node (node (lf 720660063086346376) (lf 126454441230366) (lf 720660063086346376) (lf 720660063086346376)) (lf 12550840477) (lf 8255168603) (lf 3260675))) (node (node (node (lf 10134560903) (lf 3473719) (lf 10134560903) (lf 10134560903)) (node (lf 29139809902597) (lf 14362001475) (lf 29139809902597) (lf 29139809902597)) (lf 47834058006599) (lf 1062977070778040516)) (node (node (lf 1187857) (lf 3506533) (lf 1187857) (lf 1187857)) (node (lf 483375) (lf 1032299) (lf 483375) (lf 483375)) (lf 6241787981) (lf 15906676909)) (node (node (lf 47830433718279) (lf 86871619387416) (lf 47830433718279) (lf 47830433718279)) (lf 1466419) (lf 1531274456545771540) (lf 136905708339416)) (node (node (lf 120407194837147) (lf 16643981347) (lf 120407194837147) (lf 120407194837147)) (lf 35738356211759) (lf 53332555767885) (lf 3326221))) (node (node (node (lf 40133852209157) (lf 3293511) (lf 40133852209157) (lf 40133852209157)) (node (lf 1026915284316102788) (lf 117661166649416) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 118211393151111) (lf 8781695141208057757862)) (node (node (lf 10134659219) (lf 3482023) (lf 10134659219) (lf 10134659219)) (lf 1450157) (lf 5436465223) (lf 16040730801)) (node (node (lf 100615985504407) (lf 136349643374616) (lf 100615985504407) (lf 100615985504407)) (lf 169328347856932) (lf 12617996332616565440534) (lf 68727732019293)) (node (node (lf 86441664369572614550798358) (lf 136350717116456) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 106115691372719) (lf 995415378645057692) (lf 3522841)))) (node (node (node (node (lf 1089541) (lf 3211559) (lf 1089541) (lf 1089541)) (node (lf 53328528793617) (lf 109963377180726) (lf 53328528793617) (lf 53328528793617)) (lf 1614019) (lf 122610177917086)) (node (node (lf 110512261177481) (lf 3490133) (lf 110512261177481) (lf 110512261177481)) (node (lf 100617059360903) (lf 126458199326806) (lf 100617059360903) (lf 100617059360903)) (lf 114912455614661) (lf 15638257865)) (node (node (lf 46731190509573) (lf 3383707) (lf 46731190509573) (lf 46731190509573)) (lf 11745419407) (lf 53331750412361) (lf 2023603)) (node (node (lf 1261025489527685140) (lf 10470015004) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 1107986125593821334) (lf 136903762026697) (lf 8523620417))) (node (node (node (lf 13221798021) (lf 3211569) (lf 13221798021) (lf 13221798021)) (node (lf 106113677910161) (lf 12885688384) (lf 106113677910161) (lf 106113677910161)) (lf 117111747322053) (lf 1876069)) (node (node (lf 17043571204103) (lf 3375457) (lf 17043571204103) (lf 17043571204103)) (node (lf 128104447402149) (lf 136354743648356) (lf 128104447402149) (lf 128104447402149)) (lf 12175328519692063703106) (lf 909419)) (node (node (lf 117110136348821) (lf 109960827043856) (lf 117110136348821) (lf 117110136348821)) (lf 106114751783057) (lf 5704933395) (lf 7986798679)) (node (node (lf 972865490711134344) (lf 138549069316126) (lf 972865490711134344) (lf 972865490711134344)) (lf 12953493661) (lf 16846135515) (lf 3375365))) (node (node (node (lf 11208351879) (lf 3211583) (lf 11208351879) (lf 11208351879)) (node (lf 55528894275589) (lf 15301640259) (lf 55528894275589) (lf 55528894275589)) (lf 56629748359175) (lf 1062977070777794724)) (node (node (lf 82209907429036952849072136) (lf 3457383) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1433773) (lf 16912466044) (lf 1433773) (lf 1433773)) (lf 5167947789) (lf 9298226494919463764140)) (node (node (lf 47832446984211) (lf 100065759117336) (lf 47832446984211) (lf 47832446984211)) (lf 3959873587) (lf 121510599237843) (lf 16712007896)) (node (node (lf 1286173) (lf 100066832859176) (lf 1286173) (lf 1286173)) (lf 34638576148511) (lf 68725718556749) (lf 3522833))) (node (node (node (lf 40134926082057) (lf 3424585) (lf 40134926082057) (lf 40134926082057)) (node (lf 30239724216359) (lf 13422649416) (lf 30239724216359) (lf 30239724216359)) (lf 8486466154191170060422) (lf 1908841)) (node (node (lf 12013723795) (lf 3539315) (lf 12013723795) (lf 12013723795)) (lf 1941677) (lf 7449731143) (lf 130857723101360)) (node (node (lf 118209782161559) (lf 10469269532) (lf 118209782161559) (lf 118209782161559)) (lf 169328347742228) (lf 103367511432038389123694614) (lf 16980599005)) (node (node (lf 88521357582479) (lf 105565196386356) (lf 88521357582479) (lf 88521357582479)) (lf 105015642808479) (lf 69825498701915) (lf 3391773)))) (node (node (node (node (lf 4630585349) (lf 3375401) (lf 4630585349) (lf 4630585349)) (node (lf 53328528777233) (lf 125356540198966) (lf 53328528777233) (lf 53328528777233)) (lf 1613893) (lf 53332690051105)) (node (node (lf 1155085) (lf 3424599) (lf 1155085) (lf 1155085)) (node (lf 1035927981531652230) (lf 138552827412566) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 119310502109321) (lf 128108608430249)) (node (node (lf 83418980840616371454885892) (lf 3211649) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 16040452239) (lf 53331750395921) (lf 1859795)) (node (node (lf 88520954929301) (lf 100066161770526) (lf 88520954929301) (lf 88520954929301)) (lf 8254906427) (lf 1117012018962530504) (lf 8120967233))) (node (node (node (lf 2617319431) (lf 3375413) (lf 2617319431) (lf 2617319431)) (node (lf 725166411895472272) (lf 15772155968) (lf 725166411895472272) (lf 725166411895472272)) (lf 125907571875973) (lf 57731139018789)) (node (node (lf 9961593105864873598982) (lf 3490145) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1044931881915957412) (lf 15772467302) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 1925325) (lf 1958123)) (node (node (lf 1237015) (lf 125353990062096) (lf 1237015) (lf 1237015)) (lf 11879686313) (lf 14430150867) (lf 16712130775)) (node (node (lf 50029859676187) (lf 12214255651) (lf 50029859676187) (lf 50029859676187)) (lf 16980123805) (lf 14967070875) (lf 3514795))) (node (node (node (lf 13356032135) (lf 3547567) (lf 13356032135) (lf 13356032135)) (node (lf 95119098552453) (lf 1925187) (lf 95119098552453) (lf 95119098552453)) (lf 98531217821735768159698950) (lf 108203214782563847118798918)) (node (node (lf 7674638256168252850312) (lf 3195245) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1925295) (lf 15906513101) (lf 13503516619794991923246)) (node (node (lf 47832446984199) (lf 109961363914776) (lf 47832446984199) (lf 47832446984199)) (lf 12282405043) (lf 990910679573217476) (lf 8389615675)) (node (node (lf 10478164982626875768844) (lf 109962437656616) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 69823216672815) (lf 105181121517887267174711324) (lf 3277077))) (node (node (node (lf 92918464454791) (lf 3162443) (lf 92918464454791) (lf 92918464454791)) (node (lf 56627600613383) (lf 13422805064) (lf 56627600613383) (lf 56627600613383)) (lf 57729259987013) (lf 66527500755017)) (node (node (lf 15944596496403) (lf 3424633) (lf 15944596496403) (lf 15944596496403)) (lf 3288719375) (lf 7449731087) (lf 974931)) (node (node (lf 100615985488007) (lf 105563585773596) (lf 100615985488007) (lf 100615985488007)) (lf 99517749035156) (lf 9076798002144061571270) (lf 8523833439)) (node (node (lf 8191210140627843104918) (lf 117659824472116) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4362592305) (lf 69825498701903) (lf 3359007))))) (node (node (node (node (node (lf 1106053) (lf 3211553) (lf 1106053) (lf 1106053)) (node (lf 18144022470681) (lf 15772057652) (lf 18144022470681) (lf 18144022470681)) (lf 106115691323553) (lf 52232641437727)) (node (node (lf 92918464454789) (lf 3342667) (lf 92918464454789) (lf 92918464454789)) (node (lf 88859811120685952352403462) (lf 14227955796) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 44535120437257) (lf 57731139051561)) (node (node (lf 15944596496389) (lf 3187075) (lf 15944596496389) (lf 15944596496389)) (lf 7449600047) (lf 14966972615) (lf 811091)) (node (node (lf 7895918115861830975622) (lf 10469769244) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 11437512784544503578646) (lf 9076798001593970114710) (lf 69826438225983))) (node (node (node (lf 9463472261) (lf 3522857) (lf 9463472261) (lf 9463472261)) (node (lf 87045020344130017658339344) (lf 138550679928886) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 55530236715013) (lf 6510223393)) (node (node (lf 9887797121270329483268) (lf 3178845) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 26940786663433) (lf 1925216) (lf 26940786663433) (lf 26940786663433)) (lf 8560262138234951729288) (lf 136904835899561)) (node (node (lf 86321931657349) (lf 86871082516496) (lf 86321931657349) (lf 86321931657349)) (lf 35737416605737) (lf 14027432137) (lf 8523817079)) (node (node (lf 119307817394325) (lf 117658348077086) (lf 119307817394325) (lf 119307817394325)) (lf 12953542837) (lf 8255152219) (lf 3195139))) (node (node (node (lf 4764917767) (lf 3522869) (lf 4764917767) (lf 4764917767)) (node (lf 1351717) (lf 13423370312) (lf 1351717) (lf 1351717)) (lf 8412634141899923931268) (lf 125909316706469)) (node (node (lf 113811198828687) (lf 3375461) (lf 113811198828687) (lf 113811198828687)) (node (lf 385069) (lf 16644923512) (lf 385069) (lf 385069)) (lf 1925339) (lf 13429788191944845393964)) (node (node (lf 30238650343447) (lf 138548129792016) (lf 30238650343447) (lf 30238650343447)) (lf 12953460905) (lf 1744981) (lf 2039929)) (node (node (lf 10404369013426501148690) (lf 786467) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 864793395117523100) (lf 53332555816989) (lf 3227913))) (node (node (node (lf 22541129293829) (lf 3342661) (lf 22541129293829) (lf 22541129293829)) (node (lf 125906229436549) (lf 1032259) (lf 125906229436549) (lf 125906229436549)) (lf 118210990497927) (lf 131407143297191)) (node (node (lf 1812127763) (lf 3285391) (lf 1812127763) (lf 1812127763)) (lf 3020201997) (lf 15906611405) (lf 1076488969238724782)) (node (node (lf 100615582834835) (lf 126454038577176) (lf 100615582834835) (lf 100615582834835)) (lf 1482805) (lf 1761367) (lf 16980599003)) (node (node (lf 1302559) (lf 126455112319016) (lf 1302559) (lf 1302559)) (lf 96114251522628260181950494) (lf 121510330736797) (lf 3424537)))) (node (node (node (node (lf 1597575) (lf 3260709) (lf 1597575) (lf 1597575)) (node (lf 18144022437905) (lf 105565330604086) (lf 18144022437905) (lf 18144022437905)) (lf 581699) (lf 122609976598687)) (node (node (lf 110512261111941) (lf 3391829) (lf 110512261111941) (lf 110512261111941)) (node (lf 100616656707719) (lf 14228111444) (lf 100616656707719) (lf 100616656707719)) (lf 12101532526851584983048) (lf 128108608659657)) (node (node (lf 46730922074117) (lf 3416479) (lf 46730922074117) (lf 46730922074117)) (lf 11879702671) (lf 14966972559) (lf 2056439)) (node (node (lf 13745439023113) (lf 15771861020) (lf 13745439023113) (lf 13745439023113)) (lf 855784546461073558) (lf 136903762043081) (lf 8523849793))) (node (node (node (lf 11074117765) (lf 3309867) (lf 11074117765) (lf 11074117765)) (node (lf 88521357631633) (lf 109964048269376) (lf 88521357631633) (lf 88521357631633)) (lf 97926090784102505085681668) (lf 106993846205060452603936802)) (node (node (lf 918828892453732493) (lf 3277151) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 10920940892388331929608) (lf 126459138850916) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 745549) (lf 15638012073)) (node (node (lf 117108257235077) (lf 105562780467216) (lf 117108257235077) (lf 117108257235077)) (lf 106114751783081) (lf 1728595) (lf 8523800679)) (node (node (lf 7969714099905612644488) (lf 10604077086) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 16980074677) (lf 6376087579) (lf 3293443))) (node (node (node (lf 11208302727) (lf 3506487) (lf 11208302727) (lf 11208302727)) (node (lf 55528894308389) (lf 14362894422) (lf 55528894308389) (lf 55528894308389)) (lf 56630151028807) (lf 1062977070778040484)) (node (node (lf 26940249612297) (lf 3539301) (lf 26940249612297) (lf 26940249612297)) (node (lf 876591) (lf 1925246) (lf 876591) (lf 876591)) (lf 7315529805) (lf 16980484301)) (node (node (lf 47832447000599) (lf 10200834072) (lf 47832447000599) (lf 47832447000599)) (lf 3691421747) (lf 1531270608053633044) (lf 16712122600)) (node (node (lf 837756402579759250) (lf 16912449571) (lf 837756402579759250) (lf 837756402579759250)) (lf 35738356211743) (lf 68725987057749) (lf 3211535))) (node (node (node (lf 22541666230281) (lf 3342663) (lf 22541666230281) (lf 22541666230281)) (node (lf 1026919682362613892) (lf 13422559304) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 127008023044231) (lf 9076843046387410583718)) (node (node (lf 10403094675) (lf 3359091) (lf 10403094675) (lf 10403094675)) (lf 1417381) (lf 6376005711) (lf 130857723298000)) (node (node (lf 118208171548823) (lf 138548666662936) (lf 118208171548823) (lf 118208171548823)) (lf 169328347856916) (lf 12618104422856248672278) (lf 8389501021)) (node (node (lf 86441664369572614550798350) (lf 138549740404776) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 106115691372703) (lf 1135028616763637916) (lf 3244315)))) (node (node (node (node (lf 872488965) (lf 3227943) (lf 872488965) (lf 872488965)) (node (lf 18143888220177) (lf 116560447045686) (lf 18143888220177) (lf 18143888220177)) (lf 1630403) (lf 122609909481630)) (node (node (lf 110512261243017) (lf 3539285) (lf 110512261243017) (lf 110512261243017)) (node (lf 127005875364007) (lf 14362173526) (lf 127005875364007) (lf 127005875364007)) (lf 114912455614601) (lf 15638257833)) (node (node (lf 46732801187861) (lf 3408255) (lf 46732801187861) (lf 46732801187861)) (lf 16040452263) (lf 53331750412305) (lf 2056419)) (node (node (lf 1261021641035644936) (lf 10603487262) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 1107989974220062870) (lf 119311307448473) (lf 8389599329))) (node (node (node (lf 7231862348606289805445) (lf 3244337) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 106113677893785) (lf 125357211287616) (lf 106113677893785) (lf 106113677893785)) (lf 125907840344261) (lf 57731139264549)) (node (node (lf 25840603766799) (lf 3408225) (lf 25840603766799) (lf 25840603766799)) (node (lf 97318121808009) (lf 138553766936676) (lf 97318121808009) (lf 97318121808009)) (lf 1695949) (lf 876643)) (node (node (lf 117110136283269) (lf 116557896908816) (lf 117110136283269) (lf 117110136283269)) (lf 12953460911) (lf 6107619411) (lf 7986798647)) (node (node (lf 972865490711117960) (lf 10604232734) (lf 972865490711117960) (lf 972865490711117960)) (lf 16980123829) (lf 14832853147) (lf 3416479))) (node (node (node (lf 13355835527) (lf 3350935) (lf 13355835527) (lf 13355835527)) (node (lf 88255274378863047984037892) (lf 15302418532) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 56630687948871) (lf 1892455)) (node (node (lf 6493974569610265067656) (lf 3506535) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1532077) (lf 7315628109) (lf 1957999)) (node (node (lf 30238650327047) (lf 105563317338136) (lf 30238650327047) (lf 30238650327047)) (lf 3691405331) (lf 121510599237829) (lf 2056315)) (node (node (lf 51129237069845) (lf 105564391079976) (lf 51129237069845) (lf 51129237069845)) (lf 69823216705591) (lf 51132995575837) (lf 3490067))) (node (node (node (lf 79791760533807327459983364) (lf 3457353) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 56628003282983) (lf 15772221512) (lf 56628003282983) (lf 56628003282983)) (lf 8486466157489704943750) (lf 66527500755045)) (node (node (lf 14161240211) (lf 3252619) (lf 14161240211) (lf 14161240211)) (lf 1433647) (lf 5302181903) (lf 130857454665904)) (node (node (lf 100615985488019) (lf 92369446043676) (lf 100615985488019) (lf 100615985488019)) (lf 12148170917) (lf 119311441748119) (lf 16980484317)) (node (node (lf 122606352326799) (lf 12080144436) (lf 122606352326799) (lf 122606352326799)) (lf 864796144299262110) (lf 53332690001999) (lf 3440925)))) (node (node (node (node (lf 2483200005) (lf 3408169) (lf 2483200005) (lf 2483200005)) (node (lf 53330676293661) (lf 126456051843126) (lf 53330676293661) (lf 53330676293661)) (lf 46734412161093) (lf 6510338129)) (node (node (lf 15944059559941) (lf 3473751) (lf 15944059559941) (lf 15944059559941)) (node (lf 1384489) (lf 14362329174) (lf 1384489) (lf 1384489)) (lf 119311039013001) (lf 16712016101)) (node (node (lf 99516071190675) (lf 3244417) (lf 99516071190675) (lf 99516071190675)) (lf 8781505959783715618958) (lf 53331750363153) (lf 1859763)) (node (node (lf 88520954929289) (lf 105563719991326) (lf 88520954929289) (lf 88520954929289)) (lf 3959840795) (lf 977398781112287384) (lf 1729451534465302592))) (node (node (node (lf 4764803079) (lf 3391797) (lf 4764803079) (lf 4764803079)) (node (lf 303139) (lf 136352327729216) (lf 303139) (lf 303139)) (lf 125908377247941) (lf 13134568226422340206660)) (node (node (lf 87420906365063) (lf 3514795) (lf 87420906365063) (lf 87420906365063)) (node (lf 8560081976655523119240) (lf 136354877866086) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1695939) (lf 1925347)) (node (node (lf 17044108140563) (lf 126453501706256) (lf 17044108140563) (lf 17044108140563)) (lf 106114751766673) (lf 14698586323) (lf 16712130743)) (node (node (lf 50029725442067) (lf 12885426211) (lf 50029725442067) (lf 50029725442067)) (lf 12148121757) (lf 14698569883) (lf 3547567))) (node (node (node (lf 1122313) (lf 3178821) (lf 1122313) (lf 1122313)) (node (lf 125905692598437) (lf 16643981379) (lf 125905692598437) (lf 125905692598437)) (lf 118211393167559) (lf 108203214782563847118798886)) (node (node (lf 7674638256168252833928) (lf 3244397) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 128655344124076) (lf 14027432077) (lf 13503584176538449985582)) (node (node (lf 84022336846697872777953286) (lf 116558433779736) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12550840499) (lf 990910679573217428) (lf 8523833435)) (node (node (lf 10537361549) (lf 116559507521576) (lf 10537361549) (lf 10537361549)) (lf 69823216672799) (lf 139103053766869) (lf 3211543))) (node (node (node (lf 110510650499207) (lf 3195211) (lf 110510650499207) (lf 110510650499207)) (node (lf 56628540203047) (lf 117661971955796) (lf 56628540203047) (lf 56628540203047)) (lf 40136939708425) (lf 66527500754985)) (node (node (lf 29138736029715) (lf 3449251) (lf 29138736029715) (lf 29138736029715)) (lf 7449485359) (lf 14027448519) (lf 974899)) (node (node (lf 118208171532423) (lf 10469531676) (lf 118208171532423) (lf 118208171532423)) (lf 1499191) (lf 8191327264458147414166) (lf 8523735135)) (node (node (lf 8191210140627843104910) (lf 12080382004) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 4362477601) (lf 69825498701855) (lf 3440927))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x15aa3b2c6b90ec9 0x17dc2b54ad788a2 0x1c541cb4ad988ae 0xd741c9438f871e) (w 0x2b6e298856e872f 0x15b256ec90f1191 0x22642b6c5730dfa 0x6642b9c7e30f82)) (q (w 0x15b2570c5fb15bf 0x4441b74ae38bf6 0x2262573c34f15cb 0x2bae4388ae9922a) (w 0x1a042478aed8ada 0x1c241c44aef88a2 0x1ef446a884f0cc2 0x15b444f88a10f76))) (q (q (w 0x1ce4228868104f6 0x2bc648a88488f77 0x6541c38af38fc6 0x2bde0888af5869e) (w 0xb4c1ee82750709 0x1eac405882d04ae 0x143d187a90f4a 0x1c7c335480b8e66)) (q (w 0x53c0ca4af98e2a 0x1b24019844695f7 0x1d9c3bc855d0abe 0x3bc0e74afd8a7e) (w 0x2bfe57487e2839f 0x2c0637f870b0add 0x2c0e3bc87190abd 0x56c582c34f070d)))) (q (q (q (w 0x2c26298854c960f 0x15c2489c9151225 0x2c2e298873902b6 0x15fe2bf87130b09) (w 0x161609b843b0ac1 0x1c2c586c10906dd 0x2b8e0a48ae2961f 0x2c4650586c91401)) (q (w 0xb7a589c70f0ef1 0x6d21f5c3eb07e2 0x18b432e4b158466 0x27e42ca89fa962f) (w 0x16545184b199412 0x29aa58dca3f145e 0x2a2a58ec5990b36 0x2c7e58e8a790b2e))) (q (q (w 0x25b44ae859512bd 0x166c5374b21963e 0x258c592caa91647 0x1fd648787f4964f) (w 0x2ca644c89151119 0x2cae42088ff0fed 0x29f21b5c36b03ba 0x2cbe3aa8b2d8d56)) (q (w 0x22d2598c2331351 0x2ca42a74b33922a 0x2cde298856b166b 0x23be3e088ef0e19) (w 0x2ce653785971501 0x227a420c8ff1081 0x2cf646a8b3b91da 0xe1459fcaf11079))))) (q (q (q (q (w 0x2d0e35887549683 0x223a5a2c7070c85 0x2d2645b8b47921e 0x25744b286a512d9) (w 0x2d3645a86289697 0x19325a7c6c90c99 0x2ccc44c4b518d52 0x22f25a9c6291667)) (q (w 0x11942c148bd917e 0x2d5e47f889096ab 0x2d660ee85510fee 0x15725a4cb490c51) (w 0x1cac59b4b5b886a 0x2d7633b8aa0966f 0x57a5afc23712e5 0x21041ba415f8fbe))) (q (q (w 0x1d523efc40110b2 0x16a43144b618d56 0xcec16f45a98b5e 0x27e42cd8a088b5f) (w 0x2d9621a856496c7 0xe120fdc22d03f5 0xd3c1b84b679092 0x2dae39e8a9e96d3)) (q (w 0x2db6358873f0ea5 0x2dbe50481311515 0x2a3a3dec7bd0ff1 0x22123fcca0d0262) (w 0xb4c25a882f1162 0x2dce39e875096e3 0x1d425baca7914da 0x1ac43a94b778e7e)))) (q (q (q (w 0x2dee233801296f3 0x1fdc3dc88910aa5 0x20c20ecc5d103b2 0x2da2418c2d30f66) (w 0x243c47d48919682 0x14f42af4b41907e 0xd3c396889096fb 0xa3e147838e9123)) (q (w 0x1c243214b7f87de 0x2e0e3988ad29703 0x12a25c2c5e90abd 0x20fa5c3c4a709b2) (w 0x29840094b89921e 0x2e2e45f884494c3 0x2e3e1b88b8d912a 0x166c54d4b918a9e))) (q (q (w 0x164c5364b938b22 0x224a5c9cb9314f2 0x153c5cac8cb11da 0xa241c74b978c86) (w 0x225645f88949733 0xb125bdc41716f5 0x8dc51a4b9b868e 0x2e7e11689a8973b)) (q (w 0x23ea47ec8ff11f9 0x2e8e2a78ba1968e 0x231c5d2c91511a1 0x2ea636486ee974f) (w 0x2eae38987210729 0x153a5d6cba70cc1 0x20bc1694baf8e16 0x2ec628486e6905f)))))) (q (q (q (q (q (w 0x2ece19d825b0589 0x1be25dac3470815 0x212a5dbc6d1067a 0xd3c41f83870f6e) (w 0x4a5dcc72d16d2 0xd1c16149a19342 0x179c5b24bbb8d5e 0x2ef61e8838496cb)) (q (w 0x2efe41f890f103d 0x2162093c127036d 0x1942410c82111fe 0x16543a948598872) (w 0x2f0e385836e9783 0x1edc123883f06e9 0x22e447f8874978b 0x21d42484bc78922))) (q (q (w 0x1ee645c80730f72 0x1ea243ac0731245 0x144168bc991ee 0xebc1e082de9797) (w 0x145e48880979b 0x8c1564bc9896a 0x2f461a7836c979f 0xdf25e9c8f71101)) (q (w 0x1cec3a74bd586ba 0x15aa332c66517af 0x2f6e3988bd98bf2 0x2f76447890f10e5) (w 0x2f7e0e685e30b81 0x1ccc5f0c34f0709 0xec41e282de97c7 0x2f9e127864297cb)))) (q (q (q (w 0x21f23d8c7b30f61 0x1ece25a87cb120e 0x23242a587070c7d 0x21cc3dbc7b7111e) (w 0xfcc17782de9193 0x2fa61ae839706fa 0x213c5f5c8bf1141 0x2fbe12782a897db)) (q (w 0x2f8a5f8c36305bd 0x45c2a64be387a2 0x1e544ab4bf38ba2 0x2fde28986f697eb) (w 0x190a5fcc24706e1 0x28ba5fdc24f0d0e 0x15aa5feca370846 0x1d325ffc5310e72))) (q (q (w 0x2fb42b64c018b16 0x2c1e39c8b069807 0xe22602c78d153d 0xd3c2b68c0797da) (w 0x5245704c09829e 0x21e645f887895c3 0x1e6c5214825904a 0x1fb2606c78d1817)) (q (w 0x303e0cd87ed8f7e 0xfaa608c78d151d 0x304e118840b0772 0x25e260ac4230a95) (w 0x2d5c4884c178216 0x30663c68a289223 0x1ea63d587a90009 0x66a3d5c7c116cd))))) (q (q (q (q (w 0x2ca45ec4b678fca 0x2f6629887310a9a 0x153260dc52d0ddd 0x307e1b88c1d8e16) (w 0x1b52610c5130ddd 0x308e37886f709ba 0x7f2612c687091d 0x1bc0cc41cb8396)) (q (w 0x309603a8c24984f 0x30a64fc84231401 0x30ae50e84231429 0x30b614b8bf10725) (w 0xabc413c7bf104d 0x1efc4284c2f90f6 0x30c614682de90a3 0x211a619c11116d1))) (q (q (w 0x109453847bf8f7e 0x2f2c1694847885a 0x20b641682d29797 0x12d261ac2050335) (w 0xe9c16f48819102 0xefc1d682de986f 0x7360e685c0875b 0x1f921dfc6c90c9d)) (q (w 0x9a241fc83f121e 0x2b744394c3985de 0x30f656e881e9877 0x2ef261fc11106e1) (w 0xf7c57b4bbd8e66 0x27d257bc733028e 0x23b443b4c418f2a 0x305a621c7e910ef)))) (q (q (q (w 0x310c0cd4c178222 0x311e5ee854e988b 0x24a2624c21315ed 0x193a625c07500e2) (w 0x1e544eb4c4d8da6 0x89410d897c989f 0x314e579819898a3 0x152a62acb470fc9)) (q (w 0x1e8c0024c578b9a 0xd2c60947a38f4a 0x264c2e8854c8f4b 0x316e574883c98b3) (w 0x1fa4411c8ed1045 0x317e57f857098bb 0x14c439c814f15f6 0x318e603857098c3))) (q (q (w 0x319639c814f069e 0x2b54633c7951481 0x31ae3df8c3e98d3 0x31b62a68c550329) (w 0x31b2637cc550a99 0x90c61f4c718216 0x52c0cc4c73847e 0x2b861098ae098eb)) (q (w 0x31b23f3c8ff0fcd 0x14c45ed4c778a62 0xe2c37f838298f3 0xe2e0a4899c8707) (w 0xdc263dc795151d 0x31fe0cd8c7d907e 0xe22640c79513e1 0x1ce46044c83869e))))))) (q (q (q (q (q (q (w 0x321622186509813 0x66a643c0750331 0x1a1c1564c89821a 0x21241c44c8b849e) (w 0x2e2c1b747c18f82 0x310c0cc4b8b8fd6 0x323622185649887 0x27c2647c0751915)) (q (w 0x3e2648c9e10bf2 0x24544384c938392 0x45c2e88bd8992b 0x32662cc874c992f) (w 0x207264dc59b0ea9 0x21264248c9d922a 0x1d3264fc09101b9 0x1ce46314ca18b36))) (q (q (w 0x328e2c9875498c7 0x1602652c05f0921 0x17c0d64ca78a7a 0x32e18a80ca9953) (w 0x1ce41c68bed0ae1 0x30de1d98c36862b 0xdba64fc349193d 0x20942474cab967e)) (q (w 0x32b603a8423055e 0x32be085821918c1 0x18fa658c53d0ac1 0x245446346fb8df6) (w 0x32d638486409967 0x56c18a4cb786e2 0x13743784cb987be 0x31740cd4cbb8dee)))) (q (q (q (w 0x32fe03a82ae997b 0x330632e87010f11 0x330e22886090ad9 0x33162b887070cb9) (w 0x331e2058335186d 0x42c664c5d91611 0x333634f874e9997 0x330c667caff0325)) (q (w 0x334e19b840a99a3 0x153266ac0c101b9 0x6f45b84cd78bb2 0x1a4c3a74cd98376) (w 0x61a66ec73b19b7 0x124a0c3c009000e 0x209c1554cdf97ba 0x33860bd8a608557))) (q (q (w 0x338e56d8b290a99 0x339603a806f1269 0x339e1db8acb186d 0xea61d483b905bd) (w 0x15c2637cc6f0325 0x243c4694ce9967a 0x33b63558a1499d7 0x33be02d805d0729)) (q (w 0x2dc261dcc3b091d 0x198236dc6d90db6 0x1a4c3aa4cf18e0e 0x2bae575848e99e7) (w 0x2eac1c983130535 0x2ca42b84cf58e42 0x14c439a84511612 0xe34385857499ef))))) (q (q (q (q (w 0x19822bac84d113e 0x228438488bf11ae 0x102c1f683a89143 0x33e419b83a899f3) (w 0x33f619b8c3699f7 0x1cd42b888a10629 0x56c3048574862b 0x24443b8457587be)) (q (w 0x29da450c5510ee3 0x2e5431f49118d56 0x33fe47688d4972b 0x2342447cceb111d) (w 0x316c1b94c9d993a 0x49e046812698b7 0x2f2a675c0b719b1 0x6ec0dc80b5016e))) (q (q (w 0x2d610481ed03e2 0x3406139813d0729 0x102a465c8ed1195 0x30dc1f58d038616) (w 0x30418f4d058766 0x34141f583351a0f 0x15c2682c3b3186e 0x2ba447c4d0999e2)) (q (w 0x29ca686c56d1a17 0x2262687c6890cfe 0x108c2b886431966 0x802659c62d08a2) (w 0x4c42b04d118be2 0x345620e84929a27 0x344a68bc71f06f9 0x1ec40024d198a7a)))) (q (q (q (w 0x7740508cd88f63 0x1bd268dc20903b6 0x347619b840b0636 0x30da68fc0730925) (w 0xc52690c40b07da 0x3041004d2388a2 0x2fe05f80dc9a4b 0xdf2693c3a507ed)) (q (w 0x75c0f64d2984ce 0x22343ff854f0a96 0x226444e891511fe 0x75e29884230ade) (w 0xe523ffc3170721 0x22661ae83970626 0xe5a44ec62d0cbd 0x226469348ff8e86))) (q (q (w 0xbbc1be4d27872e 0x2400381889a57 0x311e623848e8313 0xe3a42dc85d10b5) (w 0x18b43304d2d8616 0x349a698c4511a5f 0x34c25f4c89917d2 0x2cec56d4d318e6a)) (q (w 0x325424748d591aa 0x1641c848d191a2 0xb7c1f68cd29677 0xb7a64ac3bb0756) (w 0x335a699c3bb0756 0x18c43344d35822e 0xfb4696840a9a6f 0x338e2988ce29a5b)))))) (q (q (q (q (q (w 0x6dc69cc02d0ac1 0xe3a69dc713025e 0x21744014d3d87de 0x2e0e3958b829007) (w 0x10c425a8bd310c1 0x26d40ad8a2697a7 0x33f667e8d209a7f 0x34863bc87170ca5)) (q (w 0x35064d6815b143d 0x350e53d8423156d 0x1b9a02ac0550195 0x105c23b40cb8d7a) (w 0x11ce20b847288ef 0x11c2319c41b0c65 0x10542244471882e 0x111620a84448893))) (q (q (w 0x11d2223c415088d 0x1aec36a4475882e 0x1b9e35e8bb08dab 0x30025d8c73f072d) (w 0x1cfc3a74c018e7a 0x34662c68d189a8b 0xa0a363c6b30d8d 0x90414342838482)) (q (w 0xa161208284850f 0x10ca1adc24306b5 0x10342184433881a 0x1176207845c8863) (w 0x1b7a22dc40f08b5 0x103421746df8d6a 0x1b7635a86dc885f 0x95a317c6b70c5d)))) (q (q (q (w 0x8fc12c4257847e 0x2dfe0be8b7e84b3 0x2b5a698c6791a61 0x1cd456c4ad78e6a) (w 0x330e0a48cc295b3 0x30b22bac7330ae9 0x1c4c67a4c2d8e86 0x2bf62628afc99eb)) (q (w 0x3302656c6871959 0x1ad436d4cc18e5e 0x341611a8d048db7 0x202a659c7351965) (w 0x1ebc002480b847e 0x1e9e3d380048f5f 0x92002c7ad0009 0x1f0c02540258f6a))) (q (q (w 0x1eb63eb80ea8097 0xb4a075c7d901d5 0x20ac16947b59052 0x1f0e41c835a85a7) (w 0xe8a1adc83b06b5 0x21f425a43a390a6 0x1f6643f84b48faf 0x12d2414c8830969)) (q (w 0x221c25a482b910a 0x16c645285b0896b 0x18ba41cc8c50c5d 0x23c4386462f9186) (w 0x214e47a870c9077 0x1d92386c8f30e19 0x242c3b2487d921a 0x1ff648a87fc8ecb))))) (q (q (q (q (w 0x16c21d1c9150745 0x243c41d45b1922a 0x12e476804a9077 0x20023f5c8bf0fd5) (w 0x22fc3d64801917e 0x1fee42e87fa8f5b 0x3aa3eac85d0fa9 0x241c3da40eb90ba)) (q (w 0x1f5e48387d68f6b 0x1e9a42ec90911b9 0x242416947a79212 0x1f6648487d885a7) (w 0x20323e3c8f70f8d 0x23dc40b480d91ee 0x218647b8860902f 0x203a435c8f710d5))) (q (q (w 0x239c431480f91ce 0x16473800490c7 0x1f42414c8e71051 0x22c443247d19162) (w 0x21b6458886c90cb 0x20aa3d7c8b10f5d 0x215c3e9482b9162 0x204e42b88128fa7)) (q (w 0x206a3f9c8570fe5 0x215c3e4481b90ae 0x1f3642b87cc8f93 0x4a25fc4bf0025) (w 0x105400944198832 0x105e20b8012882b 0x4a20dc41b0025 0x131400944b98972)))) (q (q (q (w 0x215e4ed8012898b 0x4a43fca570025 0x292c0094883948e 0x221e5168012910b) (w 0x4a452ca650025 0x293c00948b194d2 0x230e5098012917f 0x4a462ca5b0025)) (q (w 0x294c00948dd92b6 0x4e499801291cf 0x1322008c0110991 0x3c264400b8016) (w 0x13261228838801f 0xe3a317c2450c5d 0x12ec57e4839985a 0x23c633c8cb291db))) (q (q (w 0xdb2479c24f196d 0x2f2a47ac24f1702 0x93447bc35306a2 0x12aa483c37506de) (w 0x9b2484c6a10872 0x242e1be8d2b0056 0x23d65c48add11e9 0x2c007801114c1)) (q (w 0x59c530490d958e 0x56c1c3490f82e2 0x1d0c3374915879e 0x21441c349338522) (w 0x276e1ef8b0692b7 0xdf2509cb4106dd 0x1d22516c26306c2 0x134c5b84a479746)))))))) (q (q (q (q (q (q (q (w 0x190432186b305ca 0x27e42288a029497 0x14e422987a8949f 0x29f2529c56f0ada) (w 0xdf252bcab90846 0x1a0c55c4a5b84c2 0x1e4c56a4a6594fa 0x1cac56d4a698f32)) (q (w 0x7b467581f095fb 0x2c1a5a0c1f10172 0x19025d1c34f1956 0x102a616c8431196) (w 0x10742b14cb387da 0xc3418c80d6996f 0x351e42f842e99d7 0x352629a85331791))) (q (q (w 0x154a6a5c78d15a5 0x31542a94d4d8216 0x42c6a8c19b1a9f 0x2ebc1b74d538ba2) (w 0x1d425d7cb89168e 0x355e39e8d558b16 0xcfe19f833505bd 0x160a6acc1410f51)) (q (w 0x41c0cd4d5b8e32 0x357613d889c820f 0x357e0cc8381055d 0xe1412883551795) (w 0x8fc1544d61855a 0x150c5ef4d638482 0x12d25efc7670c1a 0x1fb46af4d658b8a)))) (q (q (q (w 0x143f04d5f904e 0x18742a6416382c6 0x4040a587b09acf 0x35a60cd8199021e) (w 0x5046b5c357070d 0x35be1f783929adb 0x35c63a2835d0302 0x26da6b9c5c50a95)) (q (w 0x6526baca2907de 0xe1a6bbc101027e 0x2bc42a6870b0dfa 0x6543f287e3168e) (w 0x143ee4d79828e 0x35ee13d86608fbb 0x24325adc5e516b5 0x221a6bec60f0c1a))) (q (q (w 0x35fe005800f0022 0x360603a84230925 0x22c26c1c2790711 0x3616567800b001e) (w 0x226055808901bd 0x66203fc07f017d 0x3562055c061028a 0x60c45840bf8296)) (q (w 0x361e0a383869ab3 0x157a6c4c0fb0abd 0x183c2bf4d8b8b12 0x9643d788109b1b) (w 0x5e40bf8a609b1f 0x33860c18ce09b23 0x364e208840d0a95 0x1acc3eb88db0d8d))))) (q (q (q (q (w 0x20ca6cbc2e51b2b 0xe12419c32d0f6a 0x11942be4d9987ae 0xb943634d9b8e82) (w 0x36661aa8d989b3b 0x8421787b110cd 0xfd46834d9f881a 0x368635b86409a0f)) (q (w 0xab26d1c7090cc1 0x4726d2c241047e 0x11c330411d8fba 0xbfc17c889c8fbb) (w 0x36a61e189949b4f 0x43c0cd4dab95aa 0x232c4804dad80d6 0x18b43a486411203))) (q (q (w 0x10a46a44daf8e52 0x36c66c9854d0aa6 0x264a6d9c4f90cb9 0x36de1db8db5876a) (w 0x290c6dcc3b715a9 0x36ee3ce87970f22 0x24123eec0450fb9 0x1d240cc8dbd8fda)) (q (w 0x37066db8a429b7f 0x2b526e1c4cf1b39 0x371e3c88dc58f2e 0xab26e4c62d0c7d) (w 0x135c3224dcb80ea 0x3f42ee4dcd89a2 0x20a43d488a90202 0x14f46c540fd9102)))) (q (q (q (w 0x367441888e08bbb 0x135c31f4d8b8d66 0x374646f8d9c9b9f 0x1f726e9c4650cd1) (w 0x158a6eac7290c5a 0x36743224dd78a7a 0x34be3948d2e9bb3 0x12426edc6c30ef1)) (q (w 0x1acc6d04ddd80ea 0x377e28a84909b43 0x124a6f0c0350829 0x1e4455c4de38a3e) (w 0x31d60308c749bcb 0x15326f3c01f0559 0x1122074c10101d2 0x16245aa4de9806a))) (q (q (w 0x1ca444e4deb8a7a 0x37be3f581949bdb 0x290a6f8c1371149 0x1e445144df38f22) (w 0x37de1e1897c9beb 0x31741584df99482 0x36dc6fc4dfb8336 0x37f643c89029bf3)) (q (w 0xb7a6ffc791151d 0x28f46bf4e01866e 0x37ce3ce8df29aff 0x37e61fd87971bf1) (w 0x380e26584cf0f6d 0x2522702c10b1b6d 0x1adc31f4e078696 0x51c1c44e098d66)))))) (q (q (q (q (q (w 0x38363ce8a429c17 0x383e2b084e10bdd 0x1494370846b0a21 0x105a708c60f0186) (w 0xc9c4174e138022 0xa5c3354e158646 0x3c45f4e178dc6 0x386654c80110016)) (q (w 0x198270dc791153d 0x14cc2a54e1d84fa 0x38863ca8ad29c3f 0x38966dd8e23947e) (w 0x389e6c88d7d0afd 0x2b4a714c7371ab9 0x109c2474e2b9b76 0x190c61e82ac9c5b))) (q (q (w 0x38aa717c62d04f6 0x9ec1564e2b8f1a 0x38ac1db8ad09c63 0x36ee7128dbb1c57) (w 0x1982629cc530705 0x18b433d8d5d09ea 0x19026aec27b0e6e 0x14f46cd4e2585ca)) (q (w 0x1b844864e338b12 0x1a5423284a89c6b 0x148c293890c9c6f 0x38ee3c68ad09c73) (w 0x28bc71ec79514f9 0x111a720c0751c7f 0x390e2af856109c2 0x35b2004c009024a)))) (q (q (q (w 0x355c63d4e4595e6 0x208c1fe82ae9c8f 0x1dcc56a4e498fd2 0x1c8c28986f50f2a) (w 0xc2c43b86331b02 0xa6c3f482dd062e 0x4f40c185770332 0x1a1c14f83970722)) (q (w 0x3514349873d0ea2 0x1eda2bbc35d0f36 0x144c31186f50d86 0x1f943f488771b02) (w 0xfdc0cc831b061a 0x15dc69383a5027a 0x1cf43438e470846 0x15de3ca8ab887ef))) (q (q (w 0x317415643f787ee 0x264c56583ac8f6f 0xf0c4c743ad9132 0x354c3cd83ad179a) (w 0x355c63d88990846 0xfdc2bb873d0302 0x15f402d8184875b 0x14f42c580090b02)) (q (w 0x36b43d441858e7a 0x28a2055c0ab1aee 0x38fc1d683f78f2a 0x123a1d6cdbb1c82) (w 0x4dc43b8561083a 0x112c0cc84170fd2 0x16042be813d02fe 0x1cf429e858b0012))))) (q (q (q (q (w 0x349e3c68a4298bb 0x349c71fc3c31481 0x392e5fe8d5312fa 0x39041d68d571462) (w 0x31ec51843ad9b76 0x393e0078de09c9b 0x1584270800b088d 0xfdc5074e518abe)) (q (w 0x29f43438c5c87ef 0x62c0c287951572 0x214446c4e5386fe 0x17f42fa88809cab) (w 0x1ea472281988beb 0x394c63d4e45817e 0x31740c24c7b9b76 0x28dc5178a310d0e))) (q (q (w 0x39046dd818b18f6 0x35ca0c2c3ad06fe 0x145428c882b0a66 0x21dc1578d811c2a) (w 0x1f943f48b471046 0x360262ec4230d0e 0x38bc43d845d0a2a 0xff41258cad1abe)) (q (w 0x35a405f886f105a 0x31740cc8c751b5a 0x18fc6e18d8087fb 0x212c4268add10ee) (w 0x237c4168355070a 0x1cdc71782511c8a 0x52c21186870c5a 0x1eac40e4c5d98a6)))) (q (q (q (w 0x20b415783550f57 0x944722824b18ba 0x52c21186871c5e 0x100262ec73718a6) (w 0x317419182af1042 0x1e6c6d548218d0e 0x31763ca84231aa6 0x9146d28c3d0c85)) (q (w 0x92c1584c3d847e 0x21a443682d31c2a 0x3604247851508ba 0x6643f4882310ee) (w 0x108c61e83cb0702 0x9e413a827b0d0e 0x2b3c0088d8490db 0x15dc62e8e3c98f7))) (q (q (w 0x357e3c68e3e98bb 0x39040c28c5d1c95 0x14f42c5855e830b 0x36167238dba98bb) (w 0x36ec6c28d571461 0x17144648c249b0b 0x238425a845d1b3a 0x2326343842310de)) (q (w 0x30f41e583cd07f9 0x35821fec4230d0e 0xabc1938d9d0df6 0x21cc428882715ba) (w 0x12b428a8d8110f6 0x1bee2118687187a 0x14646b0c8bb0c51 0x309446488770b9a))))))) (q (q (q (q (q (q (w 0x21bc211845d195a 0x36041918c2e9193 0x238446485150df6 0x314c0a581410d0e) (w 0x94441182ac8df7 0x1bec6b487b10fd2 0x208462981410296 0x1a1c61e879b07fa)) (q (w 0xa846ec41418846 0x21cc42d8add0802 0x12b428a8d8110f6 0xff634384230f36) (w 0x1bee2e685190c51 0x1bec25a8d491ae5 0x21cc43b8b471176 0x23841fe845d184a))) (q (q (w 0x30f46d68d6910de 0x9e413d84230d0e 0x35221fec14110da 0x14546a8854b021e) (w 0x22e424986fb0c46 0x1fa43f38b4710ee 0x50413c83fd0fca 0x299c2118687187a)) (q (w 0x2ae42f88a7d159a 0x6146c28e4b0f2a 0x29ea0a0ce41075a 0x61653e878d076e) (w 0x3414663831b186d 0x6140a043ad846a 0xff61da8994830b 0x1d45478a571aa6)))) (q (q (q (w 0x1e341db8a8c88bb 0xd0470046fb9aae 0x1f9e3c68db68683 0x208603a84231aa6) (w 0x20843c683b7156d 0x11766ab845d0df6 0x2ada37dc78d1519 0x11740c248218f1a)) (q (w 0x289a0a0cdbb0282 0x22dc31441858b9e 0x21b61128a4288bb 0x314245dcadd0c7d) (w 0x21b643682251abe 0xff2464c34b1285 0x504436821b0fce 0x117c2338e128283))) (q (q (w 0x21b639b8d7a8fcf 0x2e1e5c38449094d 0x19bc33483170531 0x18ce35f86328533) (w 0x30be254802d0941 0x227261ec1250ac1 0x1aac3a64cad8dae 0x34162c78cc78e7a)) (q (w 0x36a0a0cdbb0282 0x1eda6afc3390182 0x1e5454f47b784e6 0x35ce0a08a331ad3) (w 0x1d526c2c6ab1781 0x1e345b54da58b2a 0x36ee0a08c049b57 0x167a6e1c147134d))))) (q (q (q (q (w 0x21241564dd98d56 0x36ec1db8a9c9093 0x378a0a0cd730282 0x113c6d94d7380e2) (w 0x1084362863e9b77 0x380627184469bc7 0x384e46688950a95 0x1cdc1e6827f0709)) (q (w 0x390614083889c7f 0x20bc41687af017e 0x13c4276865c9c8b 0x1f404388869c97) (w 0x395e47186de9ca7 0x291272cc24706f9 0x396e207840d0916 0x3976216810f0aa5))) (q (q (w 0x19aa722c7371c89 0x164c3a846658cca 0x3472730c73d1cbf 0x16545b04e638a26) (w 0x37401380b09ccb 0x4f41c7402781b6 0x1b243bc40db84e6 0x39a634989e69ccf)) (q (w 0x228638087071141 0x1be2735c3b512ed 0x5d42c04e6d8d96 0x39c614a838e9cdf) (w 0x160a739c6930ea5 0x29a5d5c1751756 0x20c20c47b38f66 0x39de28384729ceb)))) (q (q (q (w 0x19f44f34e798b02 0x19241364e7b93ba 0x1340db4e7d806a 0x217c2184e7f8362) (w 0x34ac1364e818f46 0x2b5a742c37d1d07 0x56c6714cf199e2 0x174408b8ce29d0f)) (q (w 0x3a2e0ad8ada9d13 0x19a2746ccdd13cd 0x2ca460a46658cca 0x18c43274e8f95ae) (w 0x1a34318864c9d23 0x1ffe18d87fe9d27 0x2b6a74ac53d0b05 0x2cec5d84e978e6a))) (q (q (w 0x34c259dc35d0e7e 0x144c37a4bb1974a 0x35362118d4c9d33 0xe3a74dc0590535) (w 0x18c43324e9d84e6 0x1d3a74fc73b0d1a 0x3652750c73b0d1a 0x5343d842e985d2)) (q (w 0x220425a8a530286 0x15b459e865c9d47 0x1b245898ccc9d4b 0x3aa659e86609d4f) (w 0x1572755c6d71d31 0x1cc46714ead8a7a 0x1a942c787529d5f 0x3ac66958e7c8ea7)))))) (q (q (q (q (q (w 0x19e4759c423172d 0xbc06b4eb58c5a 0x2ba45d28cc481af 0x3ade5ca854e998b) (w 0x154a75cc1831d29 0x16ac2a64ebb8846 0x90c1c245ab8b4a 0x53c2b84ebd8482)) (q (w 0x3b0657888f89d7f 0x2112761c34f06dd 0x3b161b78def9bde 0x3b1e2ae80330abd) (w 0x6526a9c21b1aa5 0x42c10d85d11a9e 0xb0c1a289309a9f 0x364a764c05f00e2))) (q (q (w 0x167c3a84ecb8b9e 0x3b3e08481949d9b 0x1d3a768c2250329 0x17442a94ed38cea) (w 0x35ec4ec4ed58216 0x19d434986ad14b2 0x3b5e67f8413081e 0x3b665748bdb14cd)) (q (w 0x1ce4208840f1d7d 0x3b765c6836e9db7 0x1d2276fc79114cd 0x3b8e5748ee191f2) (w 0x1592772c7bf15cd 0x2942773c1330876 0x3bae52f8ee99dbe 0x3bb6515879314cd)))) (q (q (q (w 0xdba230c4610cd1 0x24043214eef822e 0x37f43a449018e92 0x3bc63a085829bfb) (w 0x3bce56e88fb0e91 0x2d5277ac2f104d1 0x103c6bd4b558e82 0x16345be4d7b8826)) (q (w 0x3bde21c856096fb 0x228a77cc6a31909 0x2ba463c495b92b6 0x164c2a58a4d111a) (w 0x3bee2068411081e 0x158277ec7bf119d 0x141c2c14eff8e26 0x162c2c04f018b02))) (q (q (w 0x42c6304f038e7a 0x23bc41e836e98c3 0x160c28386149e0b 0x2f6c76b889e9e0f) (w 0x1ccc208840f0e9e 0x3c2e1a78d869e13 0x27dc1e18caf12fd 0x3b6c45187bf15ce)) (q (w 0x13842b04caf881e 0xd241614f0d8abe 0x383e707855e9e1f 0x1c4c788c5990ea1) (w 0x1cdc3408d7a9e27 0x235c43c8c249af7 0x3c5e1a7883a9e2b 0x1602785c3df1e15))))) (q (q (q (q (w 0x15fa78cc57d00b6 0x1cf43a7446d88da 0x14f42c58f189e37 0x1cf43a64f1d8e7a) (w 0x3c86400884e9e3f 0x3c22791c0590b05 0x3c265288a4d0e76 0x103420881110a9d)) (q (w 0x3c267848a669e4b 0x3c9e36486cf088d 0x1bda794c0710331 0x1b5c4988f2b8692) (w 0x122c32e85130a3e 0x24c6209840d081e 0xb0a5bcc59b16f1 0x16245ad4f2d8102))) (q (q (w 0x4ac5c24f2f8a7a 0x3cce29184aa9e63 0x1a243a44f358892 0x3ce623484a69e6f) (w 0x3cee38787191e31 0x3c860f68f21070d 0x159279ec3470df1 0x106279fc1310872)) (q (w 0x1a143a44f418a82 0x3d1639687489e87 0x102a7a3c5410abd 0x3d2619982bd0626) (w 0x11b27a1c72d1e85 0x150477b446d82e6 0x2e865d087489e97 0x1de27a6cedd0a9d)))) (q (q (q (w 0x136426e855d0e32 0x1d0423286709e9f 0x3d4e35687549ea3 0x1a4c5228d7b14b1) (w 0xf441c34f558d56 0x3d663ac88ee9eaf 0x25647658b291db5 0x2e943304f5b9492)) (q (w 0x15162a28b549ebb 0x28442cd85951eb5 0x3d6e6828a4d14a2 0x2d827afc0971215) (w 0x32bc5244f5b9eb6 0x2d842cd859512b2 0x29345088f5b14c6 0x1aac3a74caf9a0a))) (q (q (w 0x3c941db89f69ec3 0x298c5b085951492 0x3b6c44d8b471eb6 0x28ac6828a4d1422) (w 0x326c4ac4caf995e 0x2b5a657c6ab195e 0x39845268a670bf2 0x29647aa88d717d6)) (q (w 0x1d54356869313b2 0x29145288a110822 0x186472d4f5b995e 0x235c56b8c1510f2) (w 0x296452a8893113e 0x1a4c34f8ed71eaa 0x2944208874f0cea 0x16645248caf148a))))))))) (q (q (q (q (q (q (q (q (w 0x3d6c2c98a4d0e72 0x1ab43a74e5b9422 0x396e72d89d91ec7 0x295475385c31df5) (w 0x298c4ec89310cf2 0x21dc67f8ecb1af6 0x2f6c44d889f168e 0x1cec3a58a6714b2)) (q (w 0x293452487391cb6 0x103c7ad85930b32 0x29145288a110822 0x167c3aa4e5b995e) (w 0xdf27adc5471df7 0x295413186510ab6 0x1d5452c89310cf2 0x1d3c38887150e76))) (q (q (w 0x102c1028ade9263 0x1e5451583471d92 0x31941398a670bf2 0xe1c1e4840f0822) (w 0x27dc4518851069e 0x159c7ad8a491262 0x227c43b8cff1dae 0x29446578a451db6)) (q (w 0x2564508814f0e72 0x2b406f49319cb6 0x3c2452c4c658a52 0x33fc49889d91af6) (w 0x28442b38edb113e 0x32bc5228e5b12b2 0x24c478d8a4c9263 0x19d44688f549af7)))) (q (q (q (w 0x103420780751af6 0x291472d89591422 0x1cf47b148d1995e 0x27644988a4d1423) (w 0x1bc2468ceeb11a2 0x1282498c6f90a06 0x117c29186a10872 0x35ee1238654995f)) (q (w 0x15f272dc6e50de1 0x17bc26085b308e6 0x165c79f4ec99e1a 0x2df60988b7c9daf) (w 0x1602756c4391d59 0x1c743264eeb8a86 0x194477a864c9e13 0x3d2a79fc71d1deb))) (q (q (w 0x3b8c2b84f4b8242 0x3b8e3958411081e 0xe627aac73f1999 0x3d544684f5b8e8a) (w 0x376a774cee914be 0x20ea6edc63f0b86 0x27dc3ab8f6586d2 0x1b0c1238bd50ef2)) (q (w 0x190c2e180fb14c6 0x364c2a78ecb0c7e 0x10342088f111492 0x226c468873f0826) (w 0x22344638a6717b6 0x3b6439a8411081e 0x2d0a6c9c411081e 0x29144ec8ecb8b36))))) (q (q (q (q (w 0x364e6c986790cf6 0x1cfc6c98cdb14b1 0x29544688edf14be 0x1d143a84d939dd2) (w 0x3b7c52f859311a2 0x364e5288d93149a 0xdf276cc2910729 0xcc0d94edf8262)) (q (w 0x1445d54ee9805a 0x18525d5c745009e 0x1d146534f678976 0x3da639f8f10994f) (w 0xdf27b5c69f0e99 0x6d27b6c263023e 0x3d7c0d94f6f812e 0x3dc640b82869ebf))) (q (q (w 0x25fa7b9c6cd0c9d 0x25644bfc10b076a 0x138c2244f759b26 0x2bea224c4a1185e) (w 0x2c041c44f778222 0x2c00888849ef3 0x2f2a7bdca89001e 0x38fc1c483cb01c6)) (q (w 0x115c63c4bcb870a 0x16be19785ae9c7f 0x32827bec7430721 0xa8c2474f7f8e76) (w 0x37aa7c0cd3108a2 0xf745b84deb8e82 0xd41344f8387ae 0x19347c3c2ef1f0b)))) (q (q (q (w 0x1c5c7c5c64f1f13 0x3ca27c6c6c90ef2 0x3e3e1118a0f029e 0x3e46162830b0581) (w 0x197433083050505 0x3e5631889329f27 0x3e5e08281190f61 0x2c007801111b9)) (q (w 0x2c041c34f9992d6 0x2bc40a787391f37 0xe9416f4f9d95d2 0x3e863bc82f51f3f) (w 0x3227d1c2071d9d 0x1541c7805302da 0xc401482ba80ab 0x23de47b836e9f4b))) (q (q (w 0x3e9e04b8597036d 0x6b40d880930b39 0x3e563488f948127 0x20340ae8d8304ad) (w 0x95e417882d0f5e 0x2ba41c480490ae1 0x57448288f910a2 0x3ea63ca89d0901b)) (q (w 0x3eae4278beb15b5 0x3eb639c8b0702b6 0x3ebe0ca8dbd0e91 0x15b2478c53111e1) (w 0x3ec62288d31167a 0x271a7d9c12d1a51 0xedc4df89d10f2a 0x33a667486609f6b)))))) (q (q (q (q (q (w 0x3ede03a845115c1 0x3ee64e3878d13a1 0x3d8a7dacfb5139e 0x5d42c14fbb8e7e) (w 0x8fc1208dca9f7b 0x296e09b8a5a9b97 0x91411f84230c85 0x3f063c889d09f7f)) (q (w 0x66a7e1c791138d 0xfb45cc4dbd9b7a 0x3f1e2cb85849f8b 0x19027e4c13d1f5d) (w 0x2e842a64fcb8d86 0x3f36037819a9743 0x90c1208bbd13a1 0x3b865788ee0977b))) (q (q (w 0x3b063a48ec10711 0x27127e7c14f0711 0x301c2b74fd19422 0x1d343898ef6980f) (w 0x374e3188dd29fa7 0x26fa7eac4e30889 0x9047e74fa99f52 0x1c5476f4fcf8486)) (q (w 0x173c5844fd79932 0x3f6610b819a9613 0x1d527edc69f1391 0x2e9c7df4fdd8b32) (w 0x27044e489cb1a62 0x904355869f0d26 0x2cfc7e74fdf8cea 0x3ed44dd823f1866)))) (q (q (q (w 0x3f067e089c69fc3 0x6c40d680970b39 0x3f067e089cc9fc7 0x3f027f2cfdf0e9d) (w 0xef44ba4fdf9fbe 0x271c4e08451192e 0x1cec4e889cb0b36 0x26ec7ef874f0eaa)) (q (w 0x3ee44e78fc11f6a 0x271c7d48fe1129e 0x26f439f8fe492eb 0x30224bacfc112ea) (w 0x3ea62fc89cf88a2 0x27444e589c1129e 0x1cec2ca8599137a 0x9043a787550e7e))) (q (q (w 0x25d44e18fb51376 0x155c74949c7938e 0x25d478889c29d27 0x1a7c4e34fb98e7e) (w 0x372c64e8d309fbf 0x1aac34989c11396 0x19d41208fdf1392 0x372e7dc894f138e)) (q (w 0x23647dcc7bf06d9 0x27044e489cb1a62 0x90435886a70d36 0x3ed44dd823f0486) (w 0x372c4dc49cb938e 0x3bfc7884dcb9396 0x8fc1218fb89dff 0x270a7efcfb51376))))) (q (q (q (q (w 0x102a789c9751e26 0x2ef44df8fe18466 0xf240ad8321132e 0x208c75e83891ac6) (w 0xdc441e884315e2 0x1074789856101f6 0x16647ef88cf0c86 0x91411f82430482)) (q (w 0x272c4dc89751386 0x271c33a8dcb137a 0xdb2120cfb51376 0x253c7e7884b1712) (w 0x26ec11f82430482 0x3f6c6e589bd1f6a 0xcc466a423f938e 0x90e3af883a8483))) (q (q (w 0x274411f8fc31399 0x8fc39889d0847f 0x9163438fbe847f 0x253a198c23f1fa1) (w 0x355c4e1494f9cc2 0x8fc78d89c492eb 0x3ed463989ba932f 0x91446787bf129e)) (q (w 0x1a7c35589c91382 0x26e411f89c5132e 0x8fc4e289750662 0x9160b48544847f) (w 0x1bc437c85030195 0x8fe11f8fc08663 0x30d22a2c0350889 0x16445aa494f80be)))) (q (q (q (w 0x25666c9895892eb 0x1322317c4130c5d 0x3b6c4ac44138826 0x265e29e8f028993) (w 0x3ab24dccf2512b1 0x165c7a549bb8b12 0x9162c88244937b 0x37b24dfc6771a5d)) (q (w 0x19dc6ea49c18cee 0x199639d86649387 0x3d3a4e2c72b0e91 0x1d1475c49c789b6) (w 0x272e34c8f7e9393 0x23b24e6c589195d 0x1ce448a48ed8bbe 0x274633b8dae922b))) (q (q (w 0x36025dec7391d7d 0x1cac6714c358d0e 0x32be39a8cc498e7 0x38ba406c7391019) (w 0x1ce47bc4cc58cf6 0x184c26086169a5f 0x19b438886708c27 0x19b61b08f6c8c2f)) (q (w 0x22338c67b1c51 0x133470140098a82 0x360634f8f8c9ac7 0x364e2538033170d) (w 0x36be33f8685155d 0x35247cb8d650a95 0x123c28c851500ca 0x359611f81190916))))))) (q (q (q (q (q (q (w 0x372e2e285cd0969 0x393a5f3c62d17cd 0x343c73d4dd58022 0x339443a895c9a1f) (w 0x19dc7798be690eb 0x3d942a74ded8e52 0x1d245d788fa9c07 0x38a65098748975f)) (q (w 0xaa2717c34f1f71 0x19ec6d383070f56 0x1eae338827b0e6e 0x843ee80e30f5d) (w 0x2bc41b886430712 0x207c40e8b8915ba 0x18b41bf88d1069e 0x9ec33d824f0e6e))) (q (q (w 0x14d44294da7847e 0x36743d7842f0eb6 0x292c00e847f09a6 0x38bc46786430c82) (w 0x369c15682a9007e 0x20bc3da886511b6 0x19846ae837f11a2 0x18b439b827b0cf6)) (q (w 0x1ad4127834f0f56 0x214a432c23f0ce2 0x214a29dc7630a76 0x21843ae842f1a92) (w 0x8fc26988811b2a 0x1e8c2998d46885f 0x10bc3b1853b10a6 0x11fc26982e510ca)))) (q (q (q (w 0x38bc46786430c82 0x1ad46ae837f11a2 0xab401f82a90ce2 0x1cdc13d867b0cc2) (w 0x2832217c23f0c5a 0x290c29dc995076a 0x219620988ee90c3 0x152a525c25506e1)) (q (w 0x1841564d4799be 0x8fc7404e4f84fa 0x1b441a186f89cf7 0x15345c683748687) (w 0x290a740c7790b86 0x53c6714ead8bf2 0x3ae6507873912ae 0x3ab475c85d11bed))) (q (q (w 0x1aac6a2859b146a 0x11e458d858f1466 0x223c6984eb98e8e 0x3af67c08642911f) (w 0x224c5d288771196 0x18b42988c15111a 0x35cc05381d89d7f 0x1f340df8a3518a2)) (q (w 0x1b1c46d88e10f46 0x1154128824b1b2a 0x190c31f84cf09da 0x21dc4658c35184a) (w 0x255c6a6810b1126 0x170c75f8a331cc2 0xf0c4be876b1456 0x28bc35689d70cea))))) (q (q (q (q (w 0x2ff43498a390c5a 0x1a7c51b8a310d56 0xd6438641bf847e 0x290c17b872f0f6a) (w 0x236c3ab8bcd0f46 0x1b0c3638d490ef2 0x13b422a82510496 0x3094321863f099e)) (q (w 0x225443b88cb186a 0x39844ab8d4d1126 0x28ec51e8ebf1466 0x8fc316876b1456) (w 0x7642e88a3483b3 0x25f45188bfd037e 0x1ab44eb86750786 0x1a7c51b86931472))) (q (q (w 0x28ca0dfc6ab145e 0x22645e641d99aae 0x4f40a78a0f0e7e 0x28d46288ead15be) (w 0x76422883c3147a 0x1d43498a39037e 0x1ab44eb86ab145e 0x3ac476f41d992ae)) (q (w 0x1d4438987151a26 0x7641acc5990262 0x2f320dfc6ad037e 0x34bc13986170dc6) (w 0x112c3f18af115d2 0x1eec56f81991472 0xf0c6288a3d00ea 0x28cc0a78a351d5a)))) (q (q (q (w 0x6fc6a28a0f1802 0x2bc45748d2e83b3 0x7646d28a2e899f 0x7660df895713ae) (w 0x9cc1318d31146d 0x2fda276c2c3058a 0x19e475284910dae 0x4945168a370c5a)) (q (w 0xd24276805f1ca6 0x21dc67f8f8f125e 0x15b4451889f0fda 0x1cec5178a3908a2) (w 0x53c0ec874f1cca 0x28d45198ead0e72 0x6fc6a28a0f1802 0x314451a41d992ae))) (q (q (w 0x42c45187ed032a 0x28d2276c14f12fa 0xf0c2768e971d5a 0x6fc6a28a0f029e) (w 0x13b64ab81d91462 0x1cec3a68eb90b3d 0x42c2b384ed1472 0xf0c4be81d91462)) (q (w 0x28ca0ecc1bf12ae 0x7660df81d91e36 0x193432784e10a89 0x28dc276c6c91d4e) (w 0x2f6c44d8b47182a 0x28bc22885d10a62 0x28e45218a351462 0x1c4439d85990b36)))))) (q (q (q (q (q (w 0x39843a787551466 0xf0c4be81bf03b2 0x153c7cb8dca837f 0x15c20ecc23f182a) (w 0x1cd422885390286 0xdc477e86428a8b 0x65457f8ada8f6b 0xd432484468f9b)) (q (w 0x4c46898f0d11b7 0x242c0408418945b 0x2afa485c7210056 0x19725fbc72b0e6a) (w 0x65a697c62d08a2 0x37945504e53829e 0x3ab60a1856e9bcb 0x22c2758c695094d))) (q (q (w 0x27c275cc17302d2 0x1c09d4edb8d0a 0x115c5e4413b801a 0x8fc74b856b0286) (w 0x1f64456860a9793 0x1cd422885709de7 0x34c472a83889e07 0xd5c1c44f138e72)) (q (w 0x1f6c08d4f2582aa 0x124208dc23f0f46 0x1f6e2268bff09de 0x363a7a5c2e304b1) (w 0xb8c08781110202 0x1d415782ad032e 0x133c47c4d8f847e 0x27127a7c14f1e86)))) (q (q (q (w 0x3b7a685cafd1a16 0x3ec2741c1311d06 0x16347644f65827a 0x26a25bec13116fa) (w 0x33fc55685751fc2 0x2df454884511a62 0x9cc14683131546 0x29bc61b85af0576)) (q (w 0x22c5538aa11436 0xedc1af835d0e2a 0x1c847e38261076a 0xa34764435f94b6) (w 0x131c0c482bb186e 0x6cc70782330812 0x22c00381b71d8e 0xed41db835d0e2a))) (q (q (w 0x1c847e3813104c2 0x13a40574b7d94b6 0x2a7201bc557006e 0x15d44d540af980a) (w 0x235c6988ab9143a 0x1144245887910ee 0x235e3c68a7c89d3 0x1e345614ec994f6)) (q (w 0x2bc76484e91582 0xa3418b86f50a26 0x31ea274c67504e6 0x130c2638ac70f16) (w 0x1b542748c3719ce 0x158c20e84430882 0x102415d82c5006e 0xd74045823b0466))))) (q (q (q (q (w 0x9841da83b70766 0x296c3908fc70262 0x2b3a01bc5990b1a 0xfac5658ac70f16) (w 0x296c1ae8189176a 0xdc0d683b3076e 0x16342cc8ef906be 0x22c1308d1716fa)) (q (w 0x158a01bc131000e 0x12e426284150bde 0x17fc2fd8a9e86bf 0x269c2fc89b68883) (w 0x1cb451444418882 0x352c56844e98e4e 0x3be63c88ad496fb 0xedc2cc8dc71c55))) (q (q (w 0x4c4485835e9c57 0x1cac3968a189217 0x289439c8a9a9edb 0x2ccc2b64f6d9eda) (w 0x3de63c58aac9667 0x2aac2cc8f7f9552 0xaea715ce2b076e 0x6841c74f818516)) (q (w 0x3e3e1f682891f1b 0x227dac6e30c2d 0x39fc7d388e70cda 0x3dfc5554e7f8262) (w 0x19b400483b71686 0x1e2c5554fa79c56 0x3efe55683b71f73 0x3c445a187131459)))) (q (q (q (w 0x28b620482c30576 0x6cc02c8fbf1552 0x39fc7d388e70102 0x39fe71580370262) (w 0xae40db8a2d16f9 0x39fc1db8131056a 0x3cb448542b59c56 0xed41db80370586)) (q (w 0xadc0db490b84c6 0x25c00442b78812 0xadc13182c31216 0x308a004c1311c56) (w 0x1d5456382df062e 0x98c15a82b70012 0xe9c1db83b30262 0x3e0416f40099c56))) (q (q (w 0xd7c26380810b5e 0xdf439083611c1e 0xedc1d383b50012 0x38ac01b81310766) (w 0xedc6e38e7e8013 0x8744b940098012 0x8544924037924e 0x4a01bc037041a)) (q (w 0x250c007800b0022 0xad656e88f28027 0x79418c82f31f3d 0x15fa0f2c1fd03f6) (w 0xe0a0fdc04d00a2 0x15ba15bc3df02b6 0x116a179c1490c06 0x43c3d8835f90de)))))))) (q (q (q (q (q (q (q (w 0x35dc0cc8195007e 0x10ac2a748f3847e 0x21a43ec87a7021e 0xe0c6b6804908b6) (w 0x2ba45de88f303d2 0x180c42887ed168e 0x342c48288fb11f2 0x8fc0a48531138a)) (q (w 0x18043028b7083d3 0xd44572442b847e 0x242e38e856291e7 0x250e0a482110331) (w 0x336205ac23f0169 0x8fc68d4a2d847e 0x1b6e11f86da95cb 0x1e8a483c23f120d))) (q (q (w 0x8fc00247a3847e 0x1e9e11f87a6800b 0x1ec266cc23f1a91 0x8fc3d447b1847e) (w 0x1ebe11f87ae8f53 0x2d02417c23f105d 0x8fc4184b41847e 0x20b611f882c9063)) (q (w 0x294a169c23f05a5 0x8fc6d84a53847e 0x58e11f81629a37 0x38525b8c23f16e1) (w 0x8fc4194d49847e 0x2ae11f80aa9067 0x47207ec23f01f9 0x8fc6cf411d847e)))) (q (q (q (w 0x362e11f8d8a9aef 0x391205fc23f017d 0x8fc7514d9f847e 0x2f2e11f8bca9b63) (w 0x23da707c23f1f05 0x8fc7cb48f7847e 0x8fe11f82569c2b 0x95e4b6858d1535)) (q (w 0x95c2c5859912c1 0x38ae39d8a1e84af 0x391653f859312bd 0x39fe2cc8fbb12a9) (w 0x3a8e3d788190509 0x374a7c0c5b30c29 0x1ebc4174dd38d1e 0x38c07281ec9f07))) (q (q (w 0x1d1c12b8e4481cb 0xa44348866a9c8b 0x93c4f04f978c62 0x25c1624f9f9526) (w 0x147c4a34fa78d62 0x385425a4fbf94f6 0x134c3634fc18a9e 0x93c3168be70c82)) (q (w 0x1f163d187c49f87 0x3aca7e3cd451451 0x1cec5614eb38c5a 0x1ce40a787cc9f9f) (w 0x2c00788e69fa3 0x12d27edcaa70022 0x11342454fdf8f62 0x18e44504fe58a2a))))) (q (q (q (q (w 0x22343df88ef06e6 0x1be22a8c551112e 0x1e444b146398d92 0x3f9e12783709143) (w 0xac15e4fe9869e 0x1c6c3bc4feb8586 0x1c9c3948ac29fdb 0x260a7f8ce291fdf)) (q (w 0x185a7f9c1110212 0x30ec31f4ff59862 0x3dc2df81d29877 0x1c4c0ba839281ef) (w 0x5d465345bf8e42 0x1814226856a994f 0x38542094ff78e4e 0x57a7fcc45108a6))) (q (q (w 0xb6c1e3415f8f4e 0x11bc3374ffb85aa 0x46a7fec7410526 0x17cc4404fff81c6) (w 0xa245f850018bee 0x2fc639f838f0726 0x3b62801c41f1fbd 0x165c2b24ed98e86)) (q (w 0xe1a802c43b025e 0x401e1a78739029e 0x27aa332c6930cc9 0x2d1c60f5009868e) (w 0x307e48288fb0f7e 0x209624988250561 0x2b2a7cbc7431f2d 0x144238500b8f2e)))) (q (q (q (w 0x2bc447c8f44a01b 0x1264326500f960e 0x2204435845aa023 0x2a244788a76a027) (w 0x2b3a80ac5990b36 0x3b40db50178f1a 0x9ec5f05019836a 0x3f6c3c88acea037)) (q (w 0x407626384c3097a 0x12f435e834b1835 0x402260dc6bb0986 0x51c1c150098cfe) (w 0x1bc464501f84f6 0x408607d8fae9193 0x1afc35d84390c99 0x1d5424c8c1aa047))) (q (q (w 0x1af434f864d0dde 0x209260dc6bf0d76 0x4c1908a7700e6 0x12f426384c30696) (w 0x193c123864d083a 0x1aec37785130d7e 0x1de480548258d7a 0x3f6c35d86c10bda)) (q (w 0xed426384bd0986 0x193c7c288252046 0x1afc35d82d90c9a 0xb6660d8ac713d6) (w 0x26c47cc820f0331 0x114470c818102ea 0x10741c7848f027a 0x9cc13d86531446)))))) (q (q (q (q (q (w 0x21e415882af048e 0x241448187ed104e 0x131c26184bd0e92 0x1cc39486bf0d76) (w 0xc8416c86a114ee 0xd2c00989eb0806 0x402425e84c70986 0x65a16ccc1b158e)) (q (w 0x1cf43a948258222 0xb6616c8ab28ea7 0xaba60dc27b1e9d 0x23244f54f4f84f6) (w 0x207c5c48bd0a013 0x3a6c1c9500b849e 0xdb41a68e9b8722 0x207c5c4900b1446))) (q (q (w 0x1cf432b840305ba 0x12f426184c71c32 0x27ac127901d158e 0x23247cc502385b2) (w 0x9ec511838f02ea 0x408c15882a904e6 0x19ec2018321049e 0x131c70c89eb05b2)) (q (w 0x3f6a464c4bd0986 0x18d47308f990282 0x12f426184c71c32 0x408c4648a06a047) (w 0x407456382d913d6 0x339e16e8ce69193 0x12f4673878d1fb5 0x339e56784c70986)))) (q (q (q (w 0x11441b885391aed 0x342c2b68b010ade 0x25ac0b689b10c12 0x9f41c7813d2012) (w 0x2ba415482b104e6 0x241447c88270f7e 0x37b43a489d109a6 0x1cbc33d84030642)) (q (w 0xb6412788c9159e 0x26c66738a0713d6 0x2a9a4e8c7eb1f45 0x1fac0ca8ded8436) (w 0xdb44c788450212 0x165453b5009877a 0x14c41588a8900ea 0x20f442188ef1046))) (q (q (w 0x4024565875906da 0x12f409e90151f32 0x19ec31684c70986 0xaaa804c24f0e5e) (w 0x34c400988d900e6 0x12f419089110696 0xb6433d84c70986 0x9cc3a788c913d6)) (q (w 0xd343a89009071e 0x26c4563873f1d36 0x195c20182dd0642 0x281c12788c9159e) (w 0x4e16c89eb19ce 0x9ec155d00b0551 0x281c12780131446 0xb6433d832119ce))))) (q (q (q (q (w 0x16542f6401393d6 0x4a16cc4c7097a 0x4241ba4013868e 0x130e225861685bb) (w 0x15b2464c14f099d 0x1ec41af49b1829e 0xe243858bbc86bf 0x40743328ac699cf)) (q (w 0x4c55e86bf0d7a 0x193c7c2864c8027 0x40260aa856e8ccb 0x40560b481210365) (w 0x3be01980ef082d 0x2202741c35d1d05 0x1ea408d85cb0bae 0x407602d84768237))) (q (q (w 0x408e4df85690705 0x4c51e8795154d 0x93c1554013959e 0x17d2155c67b04f6) (w 0x108c5f350258f52 0x40a612682b0a04f 0x1da678c45119e1 0x57468440778f8a)) (q (w 0x56c3dd47c588b2 0x368e6d183849a13 0x214413d90231835 0x306e47c8ba5120a) (w 0x28f651e8795159d 0xac2811c175071d 0x174791502b80ea 0x2ba45d28cf09e47)))) (q (q (q (w 0x3afe3408ebe99e3 0x4c35d86bd0de1 0x1af63d788188027 0x3c444b5502d9f26) (w 0x2a2608b81091512 0x131c25e8f110bd9 0x1d46f6819aa05f 0x21143f5902f12d6)) (q (w 0x29dc1278a8906ea 0x1a3434c89eb1566 0x263c009873b0d36 0x1d40a7902c9bdb) (w 0x66c0ca806300da 0x2ba45d287eb0a8a 0xd341b7883d108a 0x2a64391873508a2))) (q (q (w 0x86c2f68d570aaa 0x1afc26384bd0d82 0x2a24009867514ba 0x25ac16c8a77131e) (w 0x2af43168751205e 0xedc5038aa71bda 0x1b0435d8779077a 0x40b6123837494bb)) (q (w 0x155c3f28bc50ca5 0x12f410d85ed0336 0x263c35f86bb098e 0x1a9c4f58075154e) (w 0x29dc4b58a5d1566 0x1d4454482d9205e 0x1b0435d87790026 0xedc50383bd131e))))))) (q (q (q (q (q (q (w 0x12f6356801285b3 0xdb441e8cf11221 0x12f44f5824f04f6 0xd3c00986750bf2) (w 0xef46f68abd154e 0x1c9436086bb0ef2 0x288c39e8a99159e 0xedc50382d90e7e)) (q (w 0x4e34f801285b3 0x4e00982d91565 0x2a9c00990171595 0x6c2009caa7147a) (w 0x1ec0da42d98256 0x12f6127836c80f7 0x1242263c4230a9d 0x1e4456346bb9bfa))) (q (q (w 0x367a009cacf0026 0x2fc41646bf81fe 0x24462fc89b08d83 0x25ae21185c91c3d) (w 0x263e12583270561 0x26c60a18101032d 0x946128842d0c85 0x27ae13e8459137d)) (q (w 0x2eba503c6050969 0x1d42494a238222 0x50c0a687b0947b 0x29de02d847094bb) (w 0x339a544c4210915 0x2a660a7803f007a 0x102a0e1c39b0385 0x23ec7a2439b87de)))) (q (q (q (w 0x4cc6464ab39712 0x2b1e0398490957b 0x1ea2009c013154d 0xa043e24aa782ba) (w 0xc04183865e8f8b 0x2b3e09781b29597 0xa865f082a106d9 0x38ba5d7c6a304e1)) (q (w 0x8dc16c4bc5849e 0x2d162118b4485b3 0x65a646c271057d 0xaba673c061029a) (w 0x11c7ff4d9f8092 0x14c43958d0b0ad6 0x25644e288f915d2 0x37f673d854a9bdb))) (q (q (w 0x29743d884590ae1 0x10c42d28e1e9fff 0x16c270fc867096a 0x373c2a5439f873e) (w 0x1e4c5564dcf8852 0xb443e188eea02f 0x1b7c32f42d18d72 0xe0c1c483d10e12)) (q (w 0x53c7ff827b11d6 0x3684151889c8f87 0x115c6d9502f8d6a 0x88403c4bc99792) (w 0x40c63c989f09b67 0x1ea41688bc91101 0x2e945748531000a 0x20a445485da9793))))) (q (q (q (q (w 0x16ac45585daa067 0x2ba42b8856b14ba 0x153c268840d11f2 0x23ec5a385310a9a) (w 0x40de2d084a6a06b 0x405a81cc4b10bb5 0x1846cf503b8f3a 0x367e52e87b10ae2)) (q (w 0x3f2168c6b705a1 0x114c6b18e090b4a 0x14c461a8423182a 0x21e447d8add168e) (w 0x3f6279810f1206 0x21bc25a896b08b5 0x10a42a5486f8f62 0x3c9435a8fde92d7))) (q (q (w 0x1f6281ec27b0ce2 0x3c9443482a31b42 0x2a6481e835f08b6 0x16ac2688423085a) (w 0x21442a6854f1ca6 0x2b745a389050fda 0x13cc2648ba511f6 0x53c56d8531177a)) (q (w 0x1cac4e288f915d2 0x358c704886e8993 0xd7c61a842301fa 0x21e447d8add168e) (w 0x40408784f31206 0x21be6db8a4081fb 0x2aac1e18db712f9 0x15342e285cb0b92)))) (q (q (q (w 0x271447d8b472076 0xedc6fb4c358a62 0x1c141cf835a9ac7 0x21bc2e4875b11de) (w 0x2f2461a810b1ac6 0x18b41288dcf0f5e 0x40ec1b385310e56 0x23ec56e8b4711f2)) (q (w 0x342c0a68143138a 0x2b0c47f8a28873f 0x3ed247fcd750e0b 0x4c5e68695052e) (w 0x112c5fe8a0f1472 0x2ba4298872b0ad6 0xfbc1cb4bfd91f2 0xedc5fe4c358e86))) (q (q (w 0x2d1c2a7903b0c6a 0x2714298839f11f6 0x29043c58a4297fb 0x3ed63a18ac29bef) (w 0x289c5208c351369 0x23fc6fb4c359582 0x2ff447fcc350f16 0x342c0a4813d2076)) (q (w 0xbe41434bfd873e 0x358a61ac2ad0562 0x23fc5fe810b2076 0x342c09e8149073e) (w 0xedc51a439fa076 0x2ff63c583fc91ff 0x2aaa81ec61d0bb6 0x23fc51a903d19ae)))))) (q (q (q (q (q (w 0x187481787d7114e 0x26c42b88faf09e6 0x15342d58bc90286 0x1fb481d83670e56) (w 0x27ac1cf8ae9120a 0x373c12888f9174a 0x23ec5a38add0c5a 0x290a47fc531138a)) (q (w 0x2f2430089b187fa 0x373c47f810b0202 0x1cac31689eb04a2 0x2d1c81d83670a62) (w 0x23e45d288fb15ba 0x1f5a47fc39f138a 0x176c81a88a709e6 0x15342a784d10b56))) (q (q (w 0x40be47d8b470a62 0x3ebc81aca5d1b95 0x1534395861d0bee 0x271447d8b470a62) (w 0x1ec40308196a07b 0x1814521503f94ba 0x15c4001845aa083 0x1f6452e903f10d2)) (q (w 0x28ec8208003896a 0x2ba448287ed0e56 0x153c26885ab11f2 0x23ec5a385310a9a) (w 0x108c1db8869938a 0x2d1c298854f085a 0x1c12821c9c511f6 0x181c2b88d75027a)))) (q (q (q (w 0x2ba439584f30c0a 0x2b32382c53111f2 0x411e56490458f16 0x21a482387050005) (w 0x1344211842d2086 0x1cac2a6854f0b56 0x2d1c48287ed0a62 0x271447c8ae911f6)) (q (w 0x1c1602482ac8007 0x21a60a680610ae2 0x42c821cd631bed 0xe7c47f903b0006) (w 0x41263c585daa08f 0xc0858bfd1b6d 0x40ec1cf88ff208e 0x28ac4bf854e8007))) (q (q (w 0xf921cfcb47081a 0x12d41aa885505e6 0xe243d383070f0e 0x306c3388fff1b9e) (w 0x2144316827b13d6 0x23ec56e8b47120a 0x14c45de84f3174a 0x23e4574814f15b6)) (q (w 0x404087872b138a 0x21541f248ff8992 0xbec6e782d30856 0xd54157824b03d2) (w 0x21a422983830e12 0x3f413c880d00c2 0x2414413885111fe 0x132447d8add168e))))) (q (q (q (q (w 0x2b6c2988bbd09e6 0x271447c8ae9029e 0xed44c640fd8e56 0x42c07e8a3b03d3) (w 0x23ec1cf80030992 0xe81d8531138a 0x172407ec3b713dd 0x15342a7842d1792)) (q (w 0x50c4ec83670a62 0x1d0c4f3862d029a 0x5244cc83ef072e 0x39aa1cfc9d5027a) (w 0x18b46e7839f0216 0xfbc1cb874313ce 0x342c09e81491332 0x40ec4eb85310e56))) (q (q (w 0x23e447d8add168e 0xe7e00189d5138a 0xe7c1f2cc9113c5 0x1eb21cfc0030ace) (w 0xd5c10b820f0386 0x1f243d880791ada 0x10b454c84b50fe6 0x394c2d584d10846)) (q (w 0x13cc2a6854f15f6 0x53c56d8531177a 0x159c1f241c38e56 0x23e4574814f15b6) (w 0xc1cf872b138a 0xe7e3c88a348007 0xb241ad43e59486 0x169c61a88ef04b2)))) (q (q (q (w 0x11346d888151022 0x1e9c3d7841300ea 0x50c0a78a5d1cf6 0x2ba42b5840f029a) (w 0xffc158435b89a2 0x10ae00e80231b5a 0x132620784511cf6 0x53c00282d106b5)) (q (w 0x15ac207814d0286 0x1344264435b95d2 0x1324215835a8993 0xd9c2a6854f07ca) (w 0x2d1c48288270fda 0x14c4395856b11f6 0x50c4e288f915d2 0xa1a1f2cd0b029a))) (q (q (w 0x3d2c12c82af058e 0xf9c200442b986a 0x3d2c12c82c9058e 0x42c81d9042858f) (w 0x28721f2c00307ca 0x114473d43e78d92 0x103c0a6814306b6 0xd6e2688ae90ad6)) (q (w 0xfec200cbfd10dd 0x289c69e89b48993 0x1eb466484c88f5b 0x7401182ad04e6) (w 0x15342a783b706b6 0x2d1c482882706ce 0x5240a7813d11f6 0x23e4298872b1a16)))))))))) (q (q (q (q (q (w 0xedc20044c9938a 0xf941fd84c90216 0x13bc25a43e58006 0x1473d82d11bba) (w 0x50c0a7840d14ba 0x41043eb44018ad2 0x176c45383ff1476 0xffc6fb861d0ed6)) (q (w 0x132410c8a348993 0x209c01182b1081a 0x10046d6861d003a 0x153c2d58ce709a2) (w 0xc47c890310f2 0x24143f6872b06ce 0x23ec5a385310a9a 0x182a264c3e5138a))) (q (q (w 0x187441488af0f16 0x1eb41fe860503d2 0x209c1568273076e 0x1eb20f4c9c5120a) (w 0x13240f48cd7076e 0x8c6d682ad04e6 0x53c0a48401003a 0xc1b3872b027a)) (q (w 0x240c43c882711f2 0x1fb467383e50b56 0x153c268840d120a 0x23ec5a385310a9a) (w 0x2a945e941e9938a 0x13cc03a806b0c3a 0x7a42b881971f5e 0x153c2d5840d09a2)))) (q (q (q (w 0xc298872b0a9a 0x23ec5a389050fda 0xf944e288f915d2 0x18143cc8a4283d3) (w 0x2d1c8008e1f0bb6 0x1ea43d8810b11f6 0x1416887a3114e 0x404395853111f2)) (q (w 0xd9c0a7814d021e 0x21e42a4848f0b4a 0x15a40c789c51206 0x1eb63c98a348993) (w 0x12b42e687f38c16 0x5241f285a50992 0x43c08087a7115a 0x1326001814d03d2))) (q (q (w 0xb1c158832b0a41 0x12c43008ddd1486 0x52420090011cf6 0x222442a87a90ad2) (w 0x1ebc408800505a2 0xd9c0a7814d0f4e 0x22b40a487f2858f 0x3832414c14d0f4e)) (q (w 0x12b425788290bf2 0x1cac264854b058e 0x216c47c80030a62 0x23ec5a38905104e) (w 0xf944e2890310f2 0x63c0c68101021e 0x8c44d4418f83d2 0x12d430283fc858f))))) (q (q (w 0x18041fe44c98b4a 0x14c4264854b0802 0x21ba264c14d06ce 0x1e2c6db4829876e) (w 0x12bc256885b8c16 0x21bc3cb882890df 0xb440c783fb0992 0x1e9c00287b1115a)) (q (w 0xc1b385310e56 0x21e447d8b4711f2 0x42c1f289c51206 0x5340a78101021e) (w 0xc7c1e90292 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,448185073570311969668955021337),(2,1805979735667294212),(4,959372835650085017),(5,1053962173398220933),(7,1053962173398220935),(8,1053962173398220947),(9,235),(18,124521868339641412000743429),(19,515044718053547161499015979150),(27,711654512695975969),(37,128450951049373550557331463),(42,7600914342913118437519),(59,178283313818643190094904737796),(61,7969714099905612619911),(63,62871559003799854343397511),(68,62871559003799854209179781),(73,614082944839038146326748627089),(85,983009019136208714960300400665),(87,138552827191382),(90,389300641935207681905832873525591345864708),(95,14647012062339038109700),(101,131407076245678),(107,53198824209243672341971077),(109,104465885880343),(114,86441664369572614550757395),(116,12544200348019135275027),(117,130869245464505973024653331),(119,896324638145159302),(123,116010960257179),(126,869294245160124456),(131,10330320812410021150725),(141,144295177574126863061208438789530416365572),(142,207993875794555023565875363844),(147,7969898751339095335045),(157,954862087519248519),(160,8412530502476195242009),(175,163424406791147737239764647940),(177,212945636025492529259076435972),(194,9297978721614351212598),(195,963857191877664901),(196,963870386419851397),(199,30077191149060059893568175841613127703),(223,1139547607808778304),(225,2630018293968935261291329570106953346507667367636290969620),(229,67102393593621030745907350),(230,75566055071195379098968221),(231,837756402579759253),(235,160630060596891669320068071977207424327702),(236,3791270980257251462960290220463081835398078470),(242,38884422116382780138394144179387285652),(244,3671532122687995592476582287187988),(253,999917878961578119),(287,231980319633811849511895247523618401842687926962634756),(288,62870599741582824055120008),(289,126035202699298451896287282),(290,1040449724912705683),(296,107598235323386772274356229),(299,977398225181523992),(300,10773348927599370608644),(321,10846928735012546469894),(322,10847144907794660253702),(323,10847144912193109417990),(327,855784545856962695),(332,609136625549358428175966994566),(336,6288309583861816948296806316777513),(341,3800484172986658979881),(346,1032535084037082625523725967380),(347,11437553330685045162015),(355,869283249305419806),(360,1022659369385599101623331094546),(361,1769972931565568044),(364,7969952812676565639318),(366,1387137824704405529),(372,37480722203628425615786021),(377,103367511418527590241263641),(394,2109625640725028670359478737354774),(408,1062977070844739758),(415,1053948428160475281),(416,128655813984433),(417,1139538263033618577),(428,9187528004530670469273),(429,2531904137786323517201348591656991726917772202881562370052),(431,252563344724350999821138575364),(437,227796987340456418969676578828),(449,1396149973036613654),(453,6715326459403781218327),(455,104465886920854),(459,1107989974220185750),(461,869295345208918175),(463,105561640083520),(465,15237560078127449128986),(468,128655813886109),(470,1053948427824783505),(479,1139538264443338916),(498,3671532122687995624002882143330329),(499,1139541010067259446),(501,1053948428495978655),(507,105565330874422),(510,106115019816988),(512,169914817381783904966153651505403795891097941338423109330722144260),(521,224307217989731),(522,108311694327940),(523,109411205955716),(524,116008275722372),(525,124804368744580),(533,3300910509964962717898521519793856967237222404),(535,59488956659663841706005026728650768388),(536,11953940561512800755716),(537,11953940565911115702276),(544,117658348167263),(546,954875284611965060),(547,1026932878649892996),(548,586853704731496090487578239174),(557,12027736546106405347334),(558,15348127970173423058976),(560,74357719601440902302261449),(566,8191327264457945718919),(568,963883583378350214),(569,1035941177416278150),(570,1035945575462789254),(571,1035945575865442438),(602,15053020595190753755202),(604,112709740839044),(606,1387164214124494889),(607,113809252466820),(609,1071984270166507591),(610,120406322233476),(611,12544240880419607224340),(615,15237433991081509568534),(628,12214804599),(630,76473745614135025456545992),(669,106111328223260),(674,12618036865012607426579),(680,170161456580979376626012010576416694747156),(694,1540282755446259734),(697,1265563178176659478),(698,128150822743997068924469279),(699,125351037247553),(703,999917878962077846),(706,7969952822025367494789),(724,12986944727088527310875),(725,1531276106215890964),(727,1053948428160475305),(728,124826092304153396034289690),(735,968389931113570457),(750,990910129817329812),(762,119688342092277903713206338),(777,14967029918),(779,1071984270166769830),(791,222108194734179),(793,15436906723),(796,1139538264443191472),(818,71335183677961894102401192),(822,1031423831812808851),(824,13208364209366676987945),(861,36574359943362274600206344),(862,1328598175166021636),(863,28317776302989068642130713966038496449290116964356),(864,2150098843603716468584700197396484),(867,1639378441399271468),(874,1135037413527748780),(877,314470321470415540720478142508),(878,1648378493358686254),(879,1648386740299874350),(883,131407076188334),(893,1135023662853529684),(898,89464347894028006462652423),(902,15790962431127678763058),(937,136904567349449),(946,14905536733288342437946),(952,1535796200598241372),(977,1751936540138848260),(978,1053948426348372113),(979,1769950938648330244),(980,1787965337157812228),(981,886396201694677381888801579044),(982,105561640083552),(983,1823994134176776196),(984,1842008532686258180),(985,2150158270771006118234128973406212),(986,257522057164172478927826354196),(987,10367822327739895283720),(988,106691540864086463316566033),(989,31133308234815862091358230),(990,3514653),(991,3547445),(992,15237542059880044871702),(993,147289833930978736988972014214284426911004082849242960829591207940),(994,886468435639809360009598787591),(995,3252489),(996,3350793),(998,292182262238226981049451331604),(1000,3318031),(1001,3350799),(1002,3547409),(1003,14352044320389790793794),(1004,14499618272979467206722),(1005,6937396204549923920748881704837128),(1006,108203214755541699262603271),(1007,19647332203720035019259924),(1011,70730204196258027646017668),(1013,3514649),(1014,3547417),(1017,866616060403652158264554668062),(1018,3416349),(1020,689132665060360244),(1021,3547421),(1022,3383583),(1023,1108016912255041711),(1024,3514655),(1025,3547423),(1029,28318010464902690997973752619012672195767316824068),(1030,13909236889828251287559),(1031,3285285),(1033,3350821),(1035,3252519),(1037,3350823),(1040,1135032458946576481),(1041,3481897),(1042,10330559516384411435016),(1043,3547433),(1045,14942340130748496445506),(1046,1783483730447679532),(1047,1819512527466643500),(1048,1842030525603495980),(1049,32038895664264827462058000),(1052,8634116662475879710870),(1053,15385134061506068627506),(1055,2531609),(1056,3449141),(1059,1026930671908069381),(1060,11474343210751126437896),(1064,3547447),(1065,15938536383717355175986),(1067,756685010740740136),(1068,8560320698775009566884),(1069,58157639768814441981487136352873201692),(1070,3219821),(1072,69273527943196),(1073,3285317),(1074,1022661787384861834065461526578),(1076,56830500705233119013845751985411923975),(1077,3252551),(1078,108202698242201285109932073),(1082,900803498021822473),(1083,3481929),(1084,3514697),(1086,15053110685878018850874),(1087,1026900988382969956),(1088,14610298737421724516418),(1089,900800198816596040),(1090,954843394345042004),(1091,864771401797632064),(1095,12581143384562709635110),(1096,36572293687334791633207316),(1098,3514709),(1100,1107986125795221654),(1102,108203214782563847118823462),(1104,83571407527960),(1106,1134987379439861884),(1112,80273342496894),(1117,15385071003414905503812),(1118,3514721),(1119,963850593599782998),(1121,819735405523927094),(1122,1035908187637710950),(1124,15237433991081509568537),(1125,3481957),(1128,1491011),(1130,13245293721362373451798),(1131,109959552180296),(1133,1049450876786745509),(1134,684627416702812184),(1139,80273342496864),(1142,1139531116745236680),(1143,15237560108916392214578),(1144,31133566489239492302766102),(1145,1387155418434150425),(1146,15385052987364913618985),(1147,6247244621162274576897000062631940),(1150,3449209),(1152,36574359943373821150003236),(1155,6247244621162274576897001472032774),(1156,8449581680390435315848),(1157,1022438075987951764),(1158,1117012568181407864),(1159,9150409303414520447096),(1160,103367843486942513972305945),(1161,3383679),(1162,11437373174605322534943),(1176,129757943029936),(1177,8560329705973257527465),(1185,10330568530181138620424),(1191,1261096415543894036),(1196,548888),(1197,12654997893409333985302),(1205,12544240884268099321933),(1210,8523364151435908554902),(1223,89464348029149190027550728),(1227,1121518367436087446),(1232,711649014467035166),(1240,99514258554908),(1244,186922681524277),(1245,1031445275377049801),(1246,1031441426146336915),(1247,13208413748962578186278),(1248,13208413752811003355174),(1249,13208413748962577801223),(1250,206716307046487),(1251,1139529467276435661),(1252,7969961830873688367239),(1253,136904701452441),(1254,1031442526463713481),(1255,255044061059611542253212057625),(1256,15827545123067422515222),(1261,11437553330685045284895),(1283,1010197459362780703868869771330),(1288,16711868585),(1289,207261499015188),(1297,36574359943365023043592217),(1302,2150128559605231334346751075393563),(1310,99135754491495030840434713),(1315,36574359943365023983239188),(1317,11363649242107861958661),(1319,8486403092793753395252),(1321,8052963399303364416785811996065796),(1323,1026930674659663941),(1325,959366238378991749),(1326,15089828501747556081668),(1328,1116972980930379896),(1330,1026930674659958889),(1332,16912425025),(1339,963883583378350231),(1348,99135754586074471910154310),(1363,119989097627488584571437060),(1369,169882667515959),(1374,8449599696438547423365),(1379,99135754491495030974652433),(1381,108203214755541699262930991),(1383,7969952790685863182469),(1387,12618036868861838114889),(1388,12618036870511105556559),(1389,12618104422856248696854),(1390,3416421),(1391,28412966809682178847457288),(1392,3579060201952221798408),(1393,12618009843414641926169),(1394,386578382959305069783817477890380000296977),(1395,1387155418165714969),(1396,3383639),(1397,12654934849062871531528),(1398,1481735960290443286),(1399,255044061059611549399232200712),(1400,3383607),(1401,2547993),(1402,292172589650934328110566522900),(1403,38386530966984125631946777),(1404,1071984270166614182),(1405,10330568524683647590420),(1406,12618117933655130808342),(1407,2810137),(1408,1540282755446104086),(1409,9335115471769868869780),(1410,11437512784544503603222),(1411,11437373172956055117855),(1412,12544348973408069525524),(1413,12617964806318856790047),(1414,1387137825643929625),(1415,1387154318519672857),(1416,1067452076055625780),(1417,139104798736604),(1418,7969862721992052097160),(1419,108203214782563847118823494),(1420,8006697641899207491636),(1421,8006751685094735937600),(1422,1121515614495211592),(1423,977365239832674376),(1424,977347095474798616),(1425,1121515614495309896),(1426,977365239832772680),(1427,977347096280104984),(1428,2810197),(1429,2531613),(1430,136904835055688),(1431,136903694205000),(1432,869283249036984350),(1433,1589822351347335190),(1434,1544781406935744532),(1435,36573474423088291454156820),(1436,977365238222061640),(1437,1121500773102297223),(1438,2941271),(1439,2548021),(1440,3189150858733424164177580376726053472253952017),(1441,136903694819497),(1442,107598235323379625314820132),(1443,3416405),(1444,12581116359116990316576),(1445,8596867351469420511256),(1446,15200554017583746646048),(1447,1139538264443338948),(1448,8707894651363880632489),(1449,12654903335411828523040),(1450,8523368657784919367830),(1451,3449173),(1452,227806659927749071908561387532),(1453,9335025395928628043977),(1454,1026887242541228128),(1455,7121168378863580069916),(1456,16711876809),(1457,8006697660043565269044),(1458,7969952819276588228756),(1459,1873515038850056200),(1460,1387138925356941332),(1461,136905774579798),(1462,1121515067961434281),(1463,9150274193224595308596),(1464,262470492037476332793191841836),(1465,16711876823),(1466,972887478728573000),(1467,16711876791),(1468,1121531560635736217),(1469,968384434159108228),(1470,138555109081185),(1471,869295344739147911),(1472,13134550210372348305444),(1473,16643973207),(1474,9335025395928627650708),(1475,574473094970082794893887996036),(1476,3416373),(1477,154484940881940),(1478,2793781),(1479,1535756613347213332),(1480,25692699239112873404039188),(1481,977365239832690760),(1482,12581165904211053658180),(1483,257522057164249056065618214932),(1484,855784546259771542),(1485,1044941227764777096),(1486,725165861937872960),(1487,725165861937872926),(1488,36574359943368872475377684),(1489,3210012722242485739540),(1490,3383655),(1491,2941285),(1492,1139541563179573456),(1493,7969961814377993674887),(1494,107900983300638041969311782),(1495,8596993480850920480900),(1496,15237474531176885067814),(1497,8560158544446727987336),(1498,106115624149152),(1499,1139538263033618601),(1500,36572293687334791498874900),(1501,905329639316308104),(1502,12617964804669589348377),(1503,2531625),(1504,1121531562716471497),(1505,169330361147412),(1506,1950114167680049193),(1507,13023869734385554604040),(1509,28317910111549796070685366212282779530186689921028),(1510,139103925870766),(1511,89464347885020807342129157),(1512,169328482099236),(1513,2150183033198643116711202311913476),(1514,100617461989524),(1515,16712007911),(1516,38386973855493776128655380),(1517,12618144956902162448454),(1518,2793801),(1519,1139531116677685405),(1520,11437512784544503603238),(1521,11437553318590417379366),(1522,139103925813405),(1523,107598235332395619655786537),(1524,74357571847317936231596180),(1525,3514711),(1526,2810167),(1527,89464348029142593159110694),(1528,75264266203021708254060694),(1529,12544222866021097578525),(1530,864774699862466584),(1531,136354877857879),(1532,1387199398496583700),(1533,107598124629397786098835497),(1535,12617996332616766767159),(1536,136904768676053),(1537,1400671166997774358),(1538,117656133574742),(1539,292182262238213482896630792214),(1540,28412966809694825110355993),(1541,105561573007457),(1542,12885925985),(1543,1950076232515354632),(1544,116556621946964),(1545,1053948427489239197),(1546,12544240884268099321929),(1547,810733700538114069),(1548,100063947530294),(1550,1531274456545517588),(1551,13909259409475521249300),(1552,130857723297873),(1553,76171108339870595208839340),(1554,99135643779503741924089881),(1555,10330361346455935041553),(1556,8412616116498780954676),(1557,8412616117598292582454),(1558,11400574283493642354724),(1559,8560262142083443769477),(1560,8634116660276118233255),(1561,11363577185613537116185),(1562,6004321182859828938078344638955526),(1563,128655813943470),(1564,98967322140804),(1565,267426484283635815526437519368),(1566,7969952822025031950483),(1567,11363577184513824161817),(1568,864790093025255476),(1569,1481701871268839432),(1570,1481701871268823048),(1571,257517220870620737397615394824),(1572,38386973823950984403214361),(1573,756683907134595081),(1574,9335097462319832473764),(1575,864783495955488808),(1576,864776896871931929),(1577,18740379517029239962648584),(1578,2793753),(1579,12544222866021097775172),(1580,841875394796636959252603879444),(1581,1544763812601954324),(1582,1121517267924459668),(1583,10367601642015057035286),(1584,26297272838392927807053849),(1585,26297162157928486757777430),(1586,7563957791726800871560),(1587,1135012667737473121),(1588,138551351017569),(1589,15975263202941212065817),(1590,27808430166941764950343700),(1591,227806659927586938473215590408),(1592,27808430166941765218803734),(1593,36573474445607390108893204),(1594,10330424401798990340103),(1595,27808503967428858670661652),(1596,12618144956902162473030),(1597,119860593524862),(1598,1265540635704983572),(1599,16020111946448387969286152),(1600,92365486825512),(1601,11437512780696078565398),(1602,8560320698775009263749),(1603,10330505466592283009046),(1604,10330415389651463372805),(1605,89464237222577360865640456),(1606,4706083583113257583045430704406660),(1607,89464237222577360865640473),(1609,63475173286816934754680979),(1610,1139539361538695328),(1611,38386973832974677473402909),(1612,1121531562716471449),(1613,136904768561305),(1614,2941225),(1615,7674606730971398152334),(1616,1121531562716373145),(1617,136904768675993),(1618,12101681162682389569606),(1619,8191327264458348617881),(1620,720660063086346249),(1621,170977615298580),(1622,108207678930658481849278502),(1623,124825649627337670324174870),(1624,972895731307806868),(1625,869295345209041056),(1626,13134568226422339821604),(1627,990909030103941189),(1628,314463067140644518311135330335),(1629,130857454641328),(1630,1337586683192967176),(1631,89464347903039054343880729),(1632,7748766872050519959116362566647870),(1633,103367843513964111937658905),(1634,31133566403654604560826376),(1635,136903694934217),(1636,12544348967910376710164),(1637,12544348967910376710169),(1638,16712122597),(1639,12654610563498200170504),(1640,21103583736698346516996984514950627336),(1641,106115624198304),(1642,62870636662092569238446216),(1643,12544348966810663755796),(1644,262468981064678267941168398340),(1645,16712122599),(1646,2040039),(1647,12581147876616525348872),(1648,9150553435095270719608),(1649,35666780080896418227863572),(1650,900799093062967305),(1651,10330568516986596392967),(1652,2393581855892524277896355246293014),(1653,7047444454062500708488),(1654,1121524412534292534),(1655,1107994922022486151),(1656,1022574139598789428403421913126),(1657,16711999704),(1658,8486452634044358377606),(1659,31133234447846165530722324),(1660,8633945521841279074461),(1661,1053948427959009437),(1662,1053948427959181472),(1663,3481959),(1664,1107986125592780823),(1665,869299193432563872),(1666,16711868617),(1667,71937838568131166416920721),(1668,31133308234815862091358239),(1669,4464580491881843695638),(1670,1697908742404227094),(1671,1035937876733272169),(1672,7010483411371250794591),(1673,7969952822025031950489),(1674,12101951378660031799304),(1675,124806717800596),(1676,968391031027835033),(1677,6896281739058667973788143892611076),(1678,1062963874222170272),(1679,99135754491495030840434705),(1680,9335115476717939490980),(1681,2109625640725028683870277619466262),(1682,67102393539577835217404049),(1683,105561505669184),(1684,1031423832416747653),(1685,99517749108884),(1686,869295345141809302),(1687,886400735498763035597402202185),(1688,13208332683068834390054),(1689,139103925969070),(1690,12544348966810663952413),(1691,9076870068535266418886),(1692,7969952822021810364549),(1693,9113664467040757555333),(1694,869295344537821334),(1695,9297978755151536250903),(1696,8486322015906839584791),(1697,9298185943824139460677),(1698,16712007863),(1699,257519336601526065335468851208),(1700,14905446628855839596585),(1701,136347831435361),(1702,102762421323924269040902169),(1703,3579051193653321211926),(1704,27808430103891370167140360),(1705,3579051193653321211912),(1706,136905708200149),(1707,16711868629),(1708,7932924193449842868350),(1709,9261373529272213880982),(1710,13208332683068297371689),(1711,7674633752569565028492),(1712,15643275875352775884832),(1713,139100368142364),(1714,31060567259791251540050830394205915729809016954901),(1715,102762273763482478850613268),(1716,117654254436417),(1717,11437512784544503349267),(1718,11437512784544503373843),(1719,9076667379610442522774),(1720,968380035039142047),(1721,99135754568056224505602065),(1722,869299739899117598),(1723,25390246441303524251942918),(1724,227806659189820762165157765140),(1725,1062977070777794597),(1726,9150589481488032718968),(1727,981897982156210240),(1728,9335174023513095176360),(1729,93696104699460626541625351),(1730,136905708183753),(1731,93696104730988573316341785),(1732,990910679573217301),(1733,37480722140567033904218156),(1734,7969961827575153287318),(1735,3300891422915476072662508808581667514126352390),(1736,9150553421901131186296),(1737,574473094970082794893888102536),(1738,37480722203628425615786028),(1739,37480722203628425615786033),(1740,11437553347727743967270),(1741,8523395679932775022793),(1742,1639378441399271473),(1743,37363449434614085240053889525919342684423099400196),(1744,1603340298196131876),(1745,7261870196598804012851694345314342),(1746,136904768659657),(1747,1002839641639843438053548269609),(1748,139100368650268),(1749,1121532105290686550),(1750,10330559509787811454981),(1751,1035953266741813289),(1752,3813588059840100953665745196412329075820142596),(1753,5354734418376218543577812869103620),(1754,1135013221117165596),(1755,106115019800604),(1756,106115019817084),(1757,886400735277397600364078424137),(1758,1697874653382606856),(1759,36574359943335883099521032),(1760,815220810108633116),(1761,7895918079571503816727),(1762,138546921807969),(1763,16912425057),(1764,13134568226422474448964),(1765,123314344747336099095494722),(1766,13134550210374026240036),(1767,881516070503235683983752314957),(1768,1783493629475127345),(1769,9076870067985376272585),(1770,8634058124478226407589),(1771,990910129817288852),(1772,9187528006731908677784),(1773,881489781753121847771413585988),(1774,99135754491495030974652441),(1775,99135754568059523376398344),(1776,108312969494662),(1777,107599010100150317097787465),(1778,15301812324),(1779,89464347758918367367462917),(1780,1026937276964839589),(1781,1040449725718405270),(1782,20106683039604657009802977272479784964),(1783,1391629878721429524),(1784,76170185763930494244798588),(1785,12885893217),(1786,100063679094838),(1788,869294242005786652),(1789,257506036793989633953746812936),(1790,462800636228615779887016488839898437042180),(1791,116556353511508),(1792,1067478469435760772),(1793,69292905601647017956311193218529533989),(1794,7121258432159866363925),(1795,106114751381520),(1796,1603340298196131908),(1797,93696104699460626340372505),(1799,2576128490155799620174094440783916),(1800,1040449725315408017),(1801,1607835650211070020),(1802,15089819494550180372486),(1803,9076843046387410460847),(1804,981902380337037398),(1805,117655865139286),(1806,886400735277397600362400391175),(1807,555397317154975466006884425784626829082628),(1808,136347495702593),(1809,136352327729249),(1810,107598235323386769858469924),(1811,614083549412826601206813065336),(1812,4464643547771903033364),(1813,1121532109115932726),(1814,99135754586070623149162501),(1815,238047958835236),(1816,89464348038150891455676424),(1817,1040453574143418569),(1818,9150661547879103561848),(1819,8523368657784785150088),(1820,1117012568382709880),(1821,1135043454063018081),(1822,109957672927297),(1823,103367843513969610435764303),(1824,93696104915636158038458375),(1825,68916741670855888258367620),(1826,1121515609998917656),(1827,1121514511225487425),(1828,84930876043463644256976904),(1829,108203214755541699263078479),(1830,116561118240852),(1831,89464348038143194538647559),(1832,4746648413806832134428326526255252),(1833,10330568524683177787400),(1834,2941239),(1835,1765480330611507246),(1836,99517748903973),(1837,1062977069301235887),(1838,12544240884268098854917),(1839,136905708200089),(1840,16711868569),(1841,1062955626676879441),(1842,16711852233),(1843,139105000005852),(1844,1121524411595014184),(1846,1044961021591658672),(1847,74357129233564152391721113),(1848,855784546259615879),(1849,136905708331224),(1850,7785431306752970793092),(1851,1035950523265114246),(1852,4990042280206309504225034221305990),(1853,247610980104290664207699984388),(1854,1049447026616762533),(1855,9187455946935826300952),(1856,626473226449374387265144651796),(1857,68916630855267512113897604),(1858,8412530547011919970436),(1859,292182262422703458124873064468),(1860,292183169190855145391458066454),(1861,103367511432038389324898335),(1862,136900472782888),(1863,255046176938135870873455444041),(1864,1062977070912282788),(1865,75264340174670879870623957),(1866,9076770979996407218326),(1867,12618036868861838139414),(1868,130857722839121),(1869,74357424264358147099312296),(1870,104465886789671),(1871,136905171460325),(1872,16711999717),(1873,252559716987521837668862312452),(1874,2393596711475411674350242536931350),(1875,139104932896988),(1876,103669742931986839857840166),(1877,129754184147025),(1878,103367511432038389123325971),(1879,38386863175029333870952468),(1880,8523368650087532626056),(1881,257522661737839327822798422036),(1882,31133566480230643780583444),(1883,267426484283635822124312592404),(1884,968358042658701438),(1885,12544240884268099248148),(1886,487343506729484181095382454188539709521961),(1887,255046176864326375480163336233),(1888,36574359943348529161093142),(1889,169328482099220),(1890,1955580069388444942356),(1891,990910679573217413),(1892,138551887667272),(1893,136902687924377),(1894,9187586551877662736536),(1895,10330415389651731947542),(1896,10330613566177009647636),(1897,16712122473),(1898,12544222866020157857817),(1899,8449599694788474871961),(1900,1040432131183288470),(1901,756674014751826021),(1902,187470289715220),(1903,959366238378950809),(1904,170982179258472),(1905,544992735355494422),(1906,1950105371587026969),(1907,8117540287063193264261),(1908,972885831676248197),(1909,9076798003793396162710),(1910,12885893187),(1911,1387155418031472669),(1912,8523368657784919343254),(1913,2555846082366163931527589801771038),(1914,70126147164355531113824388),(1915,8449581680390569533588),(1916,138546787590241),(1917,9187523501482879549592),(1918,2924853),(1919,9187451443338011680916),(1920,9076770979996205965462),(1921,12618036865013211799574),(1922,36876591371245432298946580),(1923,609133904986603922695329661078),(1924,1062977070777917636),(1925,93696437024583479422345241),(1926,972894631594926228),(1927,1044928033423761544),(1928,136905708183705),(1929,255046176679795867854066466838),(1930,108504818881517118028062745),(1931,126035018231857714196570165),(1932,9076798002144061571207),(1933,16712007895),(1934,1121518367436087431),(1935,136904768684247),(1936,2393557084698662332589892580884502),(1937,9076770979996205637767),(1938,11437512798288398827539),(1939,1139541011276013700),(1940,10330505461644010897425),(1941,1071984268623028369),(1942,8560081976655523029127),(1943,1139528917520589001),(1944,9335025395928627650713),(1945,8560262141533687939208),(1946,4706083593994918282795631124742276),(1947,1693419988264230953),(1948,70126220906298579530875015),(1949,1130525566757953671),(1950,1062977069368484009),(1951,70126147096801536703266948),(1952,117112149426308),(1953,1693419987123232809),(1954,206716307046455),(1955,990910679572709523),(1956,8560158541147924627616),(1957,10773348927599706152964),(1958,3136315825087020679188),(1959,89464348038150891925479432),(1960,8781695141207319584934),(1961,16711876777),(1962,16711983287),(1963,93696437024588977114857494),(1964,124826276911220015699214386),(1965,7932955736241568268438),(1966,124825944775242850415198246),(1967,564565947324798962360032346260),(1968,16712122569),(1969,16712122537),(1970,45640750174646680762785830),(1971,122609372602526),(1972,136903493345433),(1973,136905708314840),(1974,136353804632183),(1975,7969898756287098986646),(1976,14647174191377277050886),(1977,1044961022799356068),(1978,869294239589621781),(1979,84628017489329076144701465),(1980,8389599328),(1981,981901280825409620),(1982,1040435979809603750),(1983,16644022368),(1984,122610379243678),(1985,262463237744553761983627837444),(1986,887308094182588581),(1987,108313976307877),(1988,71335183677961894102368421),(1989,8707908163813707776168),(1990,8006742712535601127577),(1991,65591346981561035033682073),(1992,1044931332160127112),(1993,59488916131983744046680402108340305926),(1994,1040457421293019305),(1995,1071983720276615337),(1996,981897982155882520),(1997,846844682976075229385384714262),(1998,15237433991081979469849),(1999,8412679160296561352741),(2000,9335178529861501706414),(2001,10330415389101976133654),(2002,792726454291046533),(2003,9187383869000824160409),(2004,2576121064631516120094526006411289),(2005,11474406290286256496662),(2006,28412966877252667945951263),(2007,36574359943335883099521044),(2008,31133566520765789206003734),(2009,1031423832416788613),(2010,135801967984742),(2011,31133418915280303409061913),(2012,138546988916832),(2013,16711606441),(2014,74356907868128918665355417),(2015,9298059812248247607377),(2016,462801633109047799366691630839095225655302),(2017,7383678546517717019819654160678953),(2018,869295345141883030),(2019,136904767946806),(2020,45641414334000021838700564),(2021,13135149190774271000612),(2022,10330361346455935025169),(2023,136905774579814),(2024,28412966877248818111520788),(2025,75264192591703943576887444),(2026,1067469673342738564),(2027,9187523500931043066009),(2028,10330307299411780313096),(2029,119860593524832),(2030,136904768659609),(2031,262470492037476332790507159556),(2032,869299193499607193),(2033,614082944839078682571887001748),(2034,99135754568063921825587268),(2035,11363649242107862130708),(2036,11363649243207575085076),(2037,1044931881915957381),(2038,139104060407987),(2039,15436030071),(2040,8486047266639467397140),(2041,954848886466486293),(2042,589330189420618157237992784041),(2043,103367843595028905834700873),(2044,2028486098790218399601680219283477),(2045,105565197295772),(2046,8560329705974398263431),(2047,67963718160773255194799747774682382340),(2048,119687567288493311217205314),(2049,17614096571487847391846150224063021060),(2050,990909029500002437),(2051,11437373172956055117849),(2052,103367511432038389123571731),(2053,1337624618357661737),(2054,963883583378350217),(2055,36573843357957120254713887),(2056,71335183677961896585732297),(2057,2150187984958800258232302042628102),(2058,7969961830870668173448),(2059,8120959041),(2060,972865490711109768),(2061,93696104915640006664953897),(2062,1035945575865442455),(2063,93695551328666361425813529),(2064,45036951424192707251347478),(2065,968378385771577497),(2066,2576128492272046993798198600974340),(2067,881444743842984925567394422825),(2068,89464347812967061796225029),(2069,89464347903039054343864345),(2070,169335864074260),(2071,34438015136442600313782760830736516315251969523716),(2072,92367097438248),(2073,2515281263158786803703400460992540),(2074,17614238568164834107961725334996574212),(2075,5030612050569196355788775116439688),(2076,105181121531399714988720156),(2077,991297),(2078,164714279970289154314182705462891342102532),(2079,8296198800612104747845613456080900),(2082,8389599339),(2084,861644655201941898341357551644)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755963,get4 s2755963 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755963 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7a40c78f751dd9 0x1ec47a58868831f 0x21a2264c8131b3e 0xb44407800504b2) (w 0x1fca12ccae90596 0x40477184c91166 0xc4828827021e 0x63c2b884f306ce)) (q (w 0x14c439588f915d2 0x27140f483e50b4a 0x13cc12c8dcb0597 0x3b8c26483e50ae2) (w 0x7a40878101031e 0x241441388f915d2 0x14c41b38003138a 0x1e6451d42d18e56))) (q (q (w 0x28f43e1835e8fe7 0x186463a82cf1476 0xb44165861d1b96 0x21e45d287ed10a2) (w 0x40426485491206 0x241441381e9021e 0x13cc77183670006 0x23e4574818f0ae2)) (q (w 0xf94298872b138a 0xb466d48aaa8597 0xb4230cc76511dd 0x42c12c84b50baa) (w 0x43c0808ee30992 0x241441388f915d2 0x1cac2988367138a 0x1d480f835e85a3)))) (q (q (q (w 0x8444a183cf18ea 0x17ec30482d11486 0x1fb442885a50596 0x3b8c1f2857109e6) (w 0x7a40878101031e 0x271448288f915d2 0xb2e39585310006 0x1ebc40a88110855)) (q (w 0x114422982d18f4e 0x182c2578e1f00ea 0x23ec5a382590f26 0x1324459857109e6) (w 0x2ba408781011dc6 0x2714482882711f2 0xac212cc72b0a62 0xd341aa8d491cb2))) (q (q (w 0x114c20987af11de 0x16b470f807508a2 0x1e4c30584b3095e 0x13cc07d8a3504b2) (w 0x132445983e50ae2 0x43c080818f1dc6 0x209c47c8ae903d2 0x1cac1b38003120a)) (q (w 0x14c44e288fb168e 0xf3e310819884b3 0x1d9602f86a1094d 0x9ec7a78f4b0559) (w 0x1f0e3d7835f1022 0x107c5178765079d 0x1fb451b8a3b096a 0x13242b884f30896))))) (q (q (q (q (w 0x43c080818f1dc6 0x209c47c8ae903d2 0x1cac1b38003120a 0x2d1c165854b083a) (w 0x17cc29889c511f6 0x159c12c85a107ca 0x1e740c585470e8e 0x1824556425984b2)) (q (w 0x9661f282590bf6 0x4122165c5d51b6d 0x169430582cb1156 0x1324459857109e6) (w 0x209c47c8ae91dc6 0x14c41b389c5120a 0x43c080810b0e56 0x10c4257885a8597))) (q (q (w 0x22cc433857109e6 0x23e45748ee30992 0x1cac1b38905104e 0x271447d8b470a96) (w 0x2a9425a43cf8a62 0x342407c6010ecb 0x20bc19482b105ce 0x12cc2d688ef06aa)) (q (w 0x9d405e880f0c16 0x2054408822b0856 0x1ebc6c787cf100e 0x114c0cc84130f4e) (w 0x1d4228841f08f6 0x1fb4165854b079e 0x42c47d8b470faa 0x1324459857109e6)))) (q (q (q (w 0x2ba408781011dc6 0x2714482882711f2 0xfec395853106ce 0x2f430483fc817b) (w 0x2b346e540bd8216 0x9646fc80bc8203 0xf940f4810b031e 0x2f681880038006)) (q (w 0x63e00e847f1cf5 0x13cc00e847f17a5 0x66a0f4c571032e 0x1fb481e861d003a) (w 0x14c42a7854d120a 0x9664e288fb168e 0x134456d85ab03d1 0xb2e298854d0a9e))) (q (q (w 0xed44bb8cd701f9 0x2d1c29880bd13ae 0x2f600189c511f6 0x25dc1da903113ad) (w 0xe00180bd0216 0x27d405ec24f06e9 0x1e4c05e8a0c81fb 0x1e2c50640fd81fa)) (q (w 0x1efc07e42e7817a 0xaba07ec9c5120a 0x2f9452043cf860a 0xe521f2c01305ee) (w 0x1b2469043fd9f6a 0x1e4c1fe8a1d144e 0xf946a48cbf04e6 0x23bc1a68351105e)))))) (q (q (q (q (q (w 0x4f42ed84b30b4e 0x40fc455841d0b86 0x1ebc31787ed03aa 0x114461a8249048e) (w 0x63c3d388151cf6 0x15ac207814d0286 0xd6c0a784d115d2 0x23ec5a3854f0a9a)) (q (w 0x271447c8905104e 0xf9639585311a16 0xf942e487f31b61 0x50c07e8e7b089a) (w 0x15ac2078d0b029a 0x134447c8ae90e56 0x2d1c298854d0a9e 0x26521f2c9c511f6))) (q (q (w 0x36c21fec97d0f26 0x103c2e582191476 0xff4298856b089a 0x3f40c78e7b0336) (w 0x50c48287ed07ca 0x15ac2078d0b029a 0x134447c8ae90e56 0x2d1c298854d0a9e)) (q (w 0x27d207ec9c511f6 0x24143df83ff06ea 0x8c6d682b1138a 0x14c42a780fd003a) (w 0x2d1c48288270fda 0x283207ec9c511f6 0x3f408889f50f26 0x2f44ff40fd8006)))) (q (q (q (w 0x271448283e58f7e 0xabc18180d087fb 0x23bc1a8882f064a 0x2a411584b30b4e) (w 0x1e2456640d18bb6 0x1ae416786b507c6 0x3442e58db111e6 0x11343178c350492)) (q (w 0x39ec0cd845108f6 0x1fb41fe835b031e 0x24143ea87bf104e 0xfec0a4814f1226) (w 0x201c52e88ab0f5e 0x1f2c3d38855102a 0x15ac20781430f46 0x53447c8ae90e56))) (q (q (w 0x15342a784d11a16 0x271447d8b470a62 0x11348228db081a3 0x3442e482e71cf6) (w 0x1efc2a6854f09a2 0x50c47d8b47120a 0x15ac2078d0b029a 0x23e457485310e56)) (q (w 0x4444ff40d1938a 0x27fa068c0d1059f 0x43c2a7802306ea 0x1efc29880fd01a2) (w 0x271447d8b47120a 0x10040f440d18006 0x10346738ae9140a 0x1adc1a988ee81fb))))) (q (q (q (q (w 0x65c165818f0d72 0x13bc3b241e98ae2 0x15a452e8e7b1bba 0x7a42068ce70286) (w 0x16ac6738ae901fa 0x15342a784d1081a 0x240c43c83e50a62 0x24143f688fb168e)) (q (w 0xc39589c511f2 0x34600182cf01a2 0x8c1ba800313fd 0x14c4068810f0a9e) (w 0x23ec5a389050f7e 0x1e4450640d1938a 0x7a63df80bc81fb 0xb9e4e28111120a))) (q (q (w 0xb9c0c786250335 0x4442a6854f0b9a 0x50c0a6840f01fa 0x14c43958d0b0ad6) (w 0x23ec5a389050fda 0x3f64e288f915d2 0x3f4173c5f91419 0x9621adc0d10006)) (q (w 0xd6c4dc8111159a 0x2d1c06880fd0bf2 0xe00189c511f6 0x36ca068c25306e9) (w 0x3d6481740fd807e 0x116c10b83530c5a 0x3ebc01f80790f62 0x29744358571032e)))) (q (q (q (w 0x181425a88810f92 0x2ba448287ed0e56 0x16ac2a684d111f2 0x4442a78423085a) (w 0x271447d8b470a62 0xd6e00189e284b3 0xd6c1f1c79113e1 0x1eb455640038006)) (q (w 0xf9604188a486b7 0x27fc1fec3b71555 0x28341da898687ff 0xd6c1ff8cc90f16) (w 0xffe4e288fb168e 0x114413d8bcf1cf5 0x11347ef4401831e 0x36e4506442b884a))) (q (q (w 0x115c13b8b7088b7 0x16ae7b8882c8993 0x37cc2e887910a75 0x23ec5a3854d07fe) (w 0xb7a1ffc531138a 0x4c1c983e907da 0x172c2eb8fde8a77 0x646f34115822a)) (q (w 0x1ae435b88ee8c3b 0x1d7c36e87888ecb 0x107c25a47cf8962 0xc96192882c8fe7) (w 0x3ee4407c3b70f59 0x204e12483749023 0x10ac16683d70f9d 0x23ac73d84011016))))))) (q (q (q (q (q (q (w 0x2da43d8824f0492 0x209c428834f02aa 0x11c48989050f7e 0x1cac47c8ae90ad6) (w 0x15342a784d11a16 0x271447d8b470a62 0x3fe43af88ee8f9f 0x14c4211841f0856)) (q (w 0x108c1684829820a 0x13d436e42d18042 0x1d841c2878904f6 0x13d616683d706aa) (w 0x1f3a408c81113fd 0xf3a3e7cb69049a 0x20b41f0878905fe 0x169c12488ef06a2))) (q (q (w 0x11442158c350826 0x209c05e8e7b031e 0x134448989050f7e 0x23ec5a3854d0a9e) (w 0x1e9c40a87b10f52 0x23e4574856b008e 0x342c298872b138a 0x15ac023895902be)) (q (w 0x1cac4e288f915d2 0x287217fcd0b0a62 0x1da1e7c013192a 0x92440540d381a6) (w 0x8cc64a43e1869e 0x93417f81531352 0x2a944b18a1b1a16 0x24143df83750026)))) (q (q (q (w 0x1efc4ac87cf138a 0xbfe55289c5120a 0x261c5ce8c951435 0xfec4b182ff022e) (w 0x93c1f047cf8026 0xd3c27a836d07c3 0x41470a88eb0f9e 0x204455282ff0232)) (q (w 0x214400189590f5a 0x11c48989050f7e 0x271447c8ae90ad6 0x3ee468585310e56) (w 0x132440b8c3485ff 0xbfa264c2ad105a 0x113421842ff8f22 0x229c45487d710c6))) (q (q (w 0x18ba218c4d10bb6 0x13d622684511056 0x113427a882b0c31 0x2b547338ab889eb) (w 0x283a30cc8ef0eae 0x22023d6c97b077a 0xc923e7c5d50b92 0x2f944c543258652)) (q (w 0x4c36486530c62 0x1b2435086548653 0x215617f8aac9023 0xb4242dc0771869) (w 0x27fa168c45108fe 0x12b481c4863876e 0xc0418181ee90d3 0xbf417d81ee8607))))) (q (q (q (q (w 0x200c41383030552 0x256406982ae85fb 0x12d440d828681a7 0x124a181c44d08a2) (w 0x39ea435cbe10546 0x21be2a6854f09a2 0x222625688691bf9 0x2da2329c7770ca5)) (q (w 0x21aa453c119049a 0x176c43e84cd073a 0x45c45585490b4e 0x2f8417d82ae8b4f) (w 0x12d43b1823f04ea 0x169c2a5847f083e 0x11341a785310492 0x152a2d3c34f06da))) (q (q (w 0x169c3e7875b0fe6 0xd3c3b28ff911de 0x22222d3c44d0a62 0x13d23adc7b11156) (w 0x10ac1818353059a 0x2564566841f0a62 0x5543b2842a8607 0x25642988303069e)) (q (w 0x2592181c41f008e 0xbdc0d8896f0652 0x23bc3b1882d0653 0x3fe41b482050f52) (w 0x153431480fb01c6 0x92418184b30b8a 0x11ec15782b1048e 0x256420e842508fe)))) (q (q (q (w 0x22f44828827027a 0x23ec5a38bf31206 0x342c395856b008e 0x271447c8ae915ae) (w 0x159c23c859d0a62 0x402181c5470e8e 0xc0c2a5854f1c2a 0x11c47d8b4712b2)) (q (w 0x2ba42b5844d1a16 0x14c439589c511f2 0xc0e1a9836e8203 0x372c70a854f0856) (w 0x113429885c50b9a 0x854194832c8967 0x30d40af82470492 0x20d440a80fb027a))) (q (q (w 0x8144ac80e30f4e 0x89c3b183248653 0xca41a7815b11de 0x1e9c3d48629100e) (w 0x11fc23d841f0856 0x38c08c8ff9083a 0x2b34259854d0a96 0x209c4ac81010f3a)) (q (w 0x240c45e89050f7e 0x11c47d8b4717e6 0x2b5c685872b0ad6 0x14c44e288f915d2) (w 0x1d1c2b384790b3a 0x40a2080c7970a8e 0x1322194ce7b031e 0xab41a882f9159a)))))) (q (q (q (q (q (w 0x934453881306e2 0xc0c73d818f0652 0x1efc41389590a92 0x2ba42b58047120a) (w 0x14c439589c511f2 0x17342e281011a16 0xaa417e8286831f 0x209c1a88369038a)) (q (w 0xe841ce81ee850f 0x200c14388ef10fa 0x1ea43f7815f0c4a 0x256407187a7102a) (w 0xa1c1a78618850f 0x170c56c84f70c5e 0x15ac02380e30f5e 0xa1e4ac872b15d2))) (q (q (w 0xd441b4832510b5 0x25643d388150f52 0x7bc10a832c85fb 0xe841ce82c9059a) (w 0x57c17e88ef10fa 0x1ebc31787a9106e 0xa820f7c95901c6 0xd3c477887d073a)) (q (w 0x13dc143862f03de 0x1e745668dcb15b2 0x38c08c8e150f5e 0x25642e2818f0a9e) (w 0x1efc401882710a2 0x23ec5a38bf3120a 0x23e4574856b008e 0x342c298872b138a)))) (q (q (q (w 0xf3c51b418f8202 0xa1e4088a2e83df 0x2044150c3bd1301 0xc0e0f7828705fb) (w 0x1d1c4b78093128d 0x91c181813d0ace 0x57c10a80770562 0x241441389590a8e)) (q (w 0x271447d8b4717e6 0x38c07d80470a62 0x24e102879d0232 0x2b5455c881114f9) (w 0x9ec1548303848e 0x107448288270126 0x132c31484ad06be 0x15ac02381191cf6))) (q (q (w 0x40439588f915d2 0x2564685854d01c6 0x14c447d8b470a96 0x63c4e28903117a) (w 0x24e00182ff10aa 0x290c4ca8cf91451 0x271447d8b4717e6 0xc84102879d0a62)) (q (w 0xc0c15643298026 0x56c13d8227019e 0x18a43ce80930652 0x202425684cb06be) (w 0x46420e87a91cf6 0x63c2a6854b01c6 0x22f4482882712b2 0x23ec5a38bf31206))))) (q (q (q (q (w 0x23e4574856b008e 0x342c298872b138a 0xc17f88550202 0x2152049c8550f2e) (w 0x370450640cf8f3a 0x17442e780cf0126 0x18a2067c2ff10aa 0x57c73d820d0996)) (q (w 0x84071895905a2 0xedc5214101808e 0x25ba113ca0d031f 0x18a410282270362) (w 0x1d1c23c847b0b3a 0x3ec17f85670a8e 0x2ba42b5813d0f3a 0x2d1c2a5872b11f2))) (q (q (w 0x240c45e853111f6 0xffc0678d0b138a 0x89e00188550126 0x1f0c314821d00ed) (w 0x256473d84ad0996 0xb443cb822685a3 0x840238ded0202 0x2ba445e854b0ad6)) (q (w 0x240c0718827168e 0x342c48288fb11f2 0xc298872b138a 0x33c04983ff10aa) (w 0x11e1db8a0c8043 0x2654514823719f5 0x290c049c01312e2 0x2fcc17f8bd1019f)))) (q (q (q (w 0x93c48287bf0f3a 0x23ec5a3800310aa 0x860108531138a 0x843ce845b1485) (w 0x21543cb82ff10aa 0x1b248168d208043 0x107456a8ab90203 0x14c42a6854f0b86)) (q (w 0x107c229842a844f 0x15c40ac8e1485a3 0x14c420f82d1096a 0xbfe3038603020a) (w 0x2ab2181c76718f5 0xfc38243298f3a 0x11401d82ac865b 0x25aa196c32d0ae2))) (q (q (w 0x2a821d0c4b51b9a 0x45c06743cf8202 0x2aaa113c22707ff 0x153c2e1841d079e) (w 0xef44c343cf8a9a 0x2aac08b8a350857 0x14c411385f9079e 0xf3e3d488de844f)) (q (w 0x40ec11383ff0179 0x1efc47d8b470042 0xffe00189c5120a 0xffc30086050741) (w 0x368419680bd1c2a 0x1cac81d8227049e 0x8400189590a62 0x2d1c48287bf104e)))))))) (q (q (q (q (q (q (q (w 0x23e457488fb15ba 0x1efc7614227938a 0xffe4e289050743 0xe241afc27b06bd) (w 0x56c30382ff0ae2 0xbfe082834f0a62 0x406c33183070dbd 0x23bc7fc862f04f6)) (q (w 0x12c425785ad1c3e 0x14c41a78765174a 0xe7443e447f91d6 0x2f84331841311de) (w 0xdb21cec34f174a 0x1d6c248839d0546 0x182c27984ef09f2 0x11fc1cec8b3069e))) (q (q (w 0x4143d78e15022e 0x14c41a7876505fe 0x1d841d144ad95d2 0xd3c124880b07ae) (w 0x406c3c38662895f 0x12bc1b644b384f6 0x12b430081c18382 0xd3c3b28ae905fe)) (q (w 0x143f881170a62 0xd7a256c959020a 0x56c2b883890b4e 0xd3c5748531073a) (w 0x4143d48e15022e 0x9ec3c2886486bf 0x7021cec389070e 0x1694434835f0c12)))) (q (q (q (w 0x209c42884ad0a96 0x240c43c88fb168e 0x45c39588f90eca 0x143f88e151156) (w 0x229c01083ff020a 0xd3c40689050f7e 0x25641138531138a 0xa1c51b41c18006)) (q (w 0xa1c17e8ab8850f 0xd3c1b6824715aa 0x152c20e841f0f3a 0x17dc2fc90011b96) (w 0x41470a87a90382 0xc4ac83ff022e 0x229c47d8b470042 0x23e43b289050f7e))) (q (q (w 0x27141a7880d0e56 0x176a0e0c2270a62 0x702143cdcd0b4a 0x1efc113834f097a) (w 0x33a0e0c9c5120a 0x2d1c69a878b0f32 0x70429889c511f6 0x19424740cf8006)) (q (w 0x1efc1b7406588a6 0xbf613d8662844f 0x9d45f082fb01a5 0xd3c12480a9047e) (w 0xdb44ac87a30f96 0xbf420988ef0eba 0x181c24587990452 0x13cc27784fb09f2))))) (q (q (q (q (w 0x173c2a485d50f9e 0x2e943ea882710a2 0x2d1c69a890310f2 0x1cac47c876511f6) (w 0x1e8c40287a91c2a 0xd3c40683ff020a 0x1efc45389590a62 0x11fa054c9c5120a)) (q (w 0x4143d78b4710a2 0x1e2c48287bf114e 0xd3c40683ff1c2a 0x23ec395853111f2) (w 0x1e5c30540d3938a 0xea44ca42299166 0x92411f82f70026 0x21444ac872b06da))) (q (q (w 0x23bc3ae834f0f7e 0x13e417e8413146a 0x34c11485f709e6 0x2a42a5879905fe) (w 0xffc0828e150f16 0x2144010800312b2 0x70469a8ba515d2 0x1efc45388fb168e)) (q (w 0x1cac47c8765120a 0x14c44e2834f101a 0x33c1a784bd019e 0xe4e289050f7e) (w 0x283a054c8631469 0x1c5c32640cf876e 0x706388864c81a7 0x2a2081c1030229)))) (q (q (q (w 0x2a60018aab202e 0x17e4173879d031d 0x8405485f915aa 0x1e1447740038006) (w 0x456345864c8153 0x2a40c7c1551ad5 0x7415640a986ae 0x8a679287b10046)) (q (w 0x45211fc6d304d1 0x4c16f41158c62 0xb9e00983ea85bf 0x304a17dc0131071) (w 0x4c61142ff8026 0xfae0098be486bf 0xea21ffc013186d 0x4c67c43a98026))) (q (q (w 0x12b60098cfc88ff 0x2f32257c0131a65 0x4c5f444c98026 0x2e009800a89eb) (w 0x3a19fc013067d 0x4c008400f8026 0x13e60098e508023 0xd021d6c0130759)) (q (w 0x4c64a43418026 0x169e0098cfa89f7 0x1e922d6c0130fcd 0x4c7d045db8026) (w 0x16be00985ae8c07 0x37520f2c01303c9 0x4c5f846078026 0x18660098ff48c17)))))) (q (q (q (q (q (w 0xa009c0131861 0xc92001c29f0ed6 0x1ea403b82a71b32 0xc6e2407792b2) (w 0x8614f80210bf2 0x38e4ac80e302bd 0x258a0afc0211559 0x1e2c0af42a79662)) (q (w 0x18be11b898682bf 0xc010815f1555 0x861e6882e8007 0x2aac0afc7971ef1) (w 0x198e0af8ad4879b 0x1b4e00580111185 0xa5c19c86e31a0d 0x3ae0dc80ea8e0b))) (q (q (w 0x2e823adc6d70ded 0x28344b8875d8222 0x1e1619783a88ec7 0x122a3c3c34f1019) (w 0x2ab2277c4f309de 0x2ca478147998f2e 0x1f0e16389868f4b 0x1f9e351825f1ee5)) (q (w 0x27fc3f9c1170c5d 0x2026040829c900b 0x20361318f4907fd 0x2056005801110ad) (w 0x2d7a41ac5af0815 0xef44ca48378466 0x283442ac1171073 0x1cac2988ba1076e)))) (q (q (q (w 0x12bc2d78cb290af 0x215c331485b8756 0x18b432048579486 0x27cc088895490cb) (w 0x21ae3ee8f9290d3 0x258a43ec03f0ae1 0xca442b42cf859e 0x2226229857090af)) (q (w 0x3292453c62d0c85 0x45c4a948a98a26 0x2592456cc171296 0x57444448af8222) (w 0x22ce5cf89869113 0xb0a30dc61b10ad 0x1e242bc3490d5e 0x83c211842d007e))) (q (q (w 0x6541658571032e 0x1f3c77987c70292 0x153c2ea85cf0b4a 0x5c414740798a62) (w 0xccc19e82de841f 0x70c0a782ca851f 0x5247d141c38e56 0x20dc116899e867b)) (q (w 0x5241038fae8b4b 0xfcc16f47c78e56 0x18b47c943f387ea 0x186e30d8aac8f9f) (w 0x342a071c11901c5 0x178c6bf48ff829e 0x7960e481e492d7 0x25fe5518f951541))))) (q (q (q (q (w 0xdb2075c35301d5 0xd9476c49b984a6 0x20560078814938b 0xb7a369c00f0da5) (w 0x1e5c6dc43e987d2 0x174441c8ad493d7 0x2ab44f587630b9e 0x1d8e521872b0a62)) (q (w 0x26524f5c9eb1485 0x27ac5564a3d8ba2 0x1b3c6f449eb941a 0x1be416284a50d92) (w 0x147c53e80970d5e 0x18a41a3844b0a26 0x2d1c57488b70ad6 0x25242e88bf3111a))) (q (q (w 0x81411b823b132a 0x2b5439585310a8e 0xc4f88a430f2e 0x1e5c27d8ad49533) (w 0x186c4f58aad1532 0x3d125afc7631486 0x2d7c514834f1426 0x4f454c8fe301f6)) (q (w 0x159c2a38aad1a16 0x27c43b1861b0e8e 0x24ca30dc9eb0006 0x3b643b1c71f0d2e) (w 0x27ae69684ae9267 0x22c230dc3290c35 0x1e444f149c5938a 0x2d7e3c8861a9533)))) (q (q (q (w 0xff45cfc78b0c35 0x27fc5af8a3516be 0x16bc16243fd96be 0x2e8613183a70d52) (w 0xfa20f2c16503c9 0x20415d43e987da 0x1e444ff4bc98516 0xaec5d782c2979b)) (q (w 0x2f3e35186f0975f 0x10942a78019091d 0x2fa6212900297cb 0x2fc60bb817d11cd) (w 0x2ff64b38f9512c9 0x21e447d8b4717c9 0x104c1214be59206 0x186c3c983fc8487))) (q (q (w 0x2aac59884fa87fb 0x17e43c9878b146a 0xb3a609c61b0c12 0x291e5238c1b86ce) (w 0x17e41fe872b0a62 0x304c50d4c238c36 0x186c2fc8c231827 0x45c45981ac9847)) (q (w 0x72c16f4c3181f6 0xd1c17f41cb87e6 0x186c2fc8c12986b 0x297401183749827) (w 0xc39582590596 0x12d42a485f907fa 0x186c302860109a2 0x24143df87ed081a))))))) (q (q (q (q (q (q (w 0x23e457488fb168e 0x17e44b1872b0e92 0x9666098c230c36 0x1d7430d85f912c5) (w 0x14c439583fd04b2 0x2bac2b542599826 0xa242574a5d88a2 0x29bc04b8bbb1827)) (q (w 0x24cc55184511847 0x112c5748afd027a 0x20142a78b37111a 0x1e4451a8aab09f6) (w 0xd9c30d85310f26 0x2cde5cf825907fa 0x2cdc61bc7911435 0x2d7c5234b378c36))) (q (q (w 0xff43958531166e 0x1a8c36480d2948f 0x9c415e40d39cce 0x13ea5afcfeb166f) (w 0x32464c58c75846e 0xa8651782a114f5 0x34c6f284231845 0x1e4c3c88aab146a)) (q (w 0x10742e18b9f0c36 0x36c45fe4c23948e 0x112c228897f0b8a 0x1cac298856b1fee) (w 0x134420684250846 0x40dc4a784fa92ff 0x2aac51a8a6f0d5e 0x25fc3c9879112c6)))) (q (q (q (w 0x1fb4574856b0896 0x308c3a4890511f2 0x1d1c29885670a8e 0x2e7c12c861b0e56) (w 0x253e5238549083a 0x289a4bfc8171101 0x30da523ca0f077a 0x32a4a7c61b129e)) (q (w 0x304c1614bfd8a46 0x114453780970d5e 0x15ac22589331546 0x31cc446813d15d2) (w 0xd1c27d88050a9a 0x1e4c3c88a351556 0xd9c30d872b0a62 0x253c5cf825907fa))) (q (q (w 0x253c3ae861b1142 0x30dc298872b07fa 0x186c0018a990c36 0x2fa43d8824284b3) (w 0x3f8a121c4250846 0x3ec2a389631166 0x1ec426684b48ebb 0x21e45f48be50916)) (q (w 0x18ec73d44cd9206 0x153c1b884d10046 0x45c3ae89e28c77 0x159c266863b129f) (w 0x23443c380030e8e 0x276c5a387bf06fe 0x20ec30286010f22 0x63c47d85310efa))))) (q (q (q (q (w 0xe1c2b4813d200e 0x1cac1a7861b0f06 0x9647a2890510a2 0x253c2a6418f87fa) (w 0xe1c803813d031e 0x1cac3a385670f06 0x2d1c298834f0006 0x241442889db11f6)) (q (w 0x1e4412c83fd1e8a 0x45c3ae418f8c36 0x278c1a7856706de 0x276c3df80030e8e) (w 0x186c3c8890510a2 0x342c09e8f4511fe 0xe12c83fd031e 0xc0c7c7911549))) (q (q (w 0x11fa001c003159a 0xff611b82598f0a 0x133669a85d90ee1 0x29822b4c18f1599) (w 0x34c230dc17d02ee 0x123a31dcf03167a 0x42c4b8475d90e6 0x42c4b14771932a)) (q (w 0x14ec27a4785930e 0x153a3c3c35d1a56 0xccc7f548ff97d2 0x4034161494f8d5a) (w 0x23fe5a388fe973f 0x2f5a5f2c59b1edd 0x25442b4c238d36 0x5940b58a6090af)))) (q (q (q (w 0x19ae371866a98e7 0x2bea64ac05f091d 0x3156298854f18aa 0x32ce0ad85fb15b5) (w 0x40ca65fcea91779 0x1b9437a4cf98852 0x14c43d28c1499f7 0x1fac5f582ca8f4b)) (q (w 0x33f6425884f168e 0x342e36486a30c9d 0x1322690c4e10889 0x34ce16082c50616) (w 0x35ae13180970d52 0x3f1a6bfc15517d1 0x1ab47c84d8f8d5a 0x22c04088a49b33))) (q (q (w 0x36b63d490009b3f 0xa726d8c4b71e69 0xdf41858d9300ba 0x25c3588fa70582) (w 0x2de439d87150b36 0x122c2f98d7e80bb 0x114456b8ad91e06 0x2de629887391112)) (q (w 0x305427780190235 0x21e444a8bff091e 0x57446388cd15d2 0x3acc478864302aa) (w 0x108c298862d08a2 0x13be70986428237 0xb02699c2631a65 0x2cf46974d7f84e6)))))) (q (q (q (q (q (w 0x122c36b8c20967b 0xe1a610c4511a5e 0x3f45de4db39096 0x1fac5f58195032e) (w 0x167c7a940fd829e 0x42c10c8c549b73 0x193c0198fd498ab 0x1c4438a837d0ca2)) (q (w 0x116414083148067 0x37062958cd4862b 0x1ec407e884f1ad9 0x9cc6568ac09adb) (w 0xd1c5dd8c2306be 0x37365d98ab70d62 0x25226eac44b1779 0x17c04a8c6f0446))) (q (q (w 0x3c0a6f3ca431742 0x27e45018a4f15d6 0x18ec1238d7e95d7 0x152a31dc53111e2) (w 0x3f946e54b95972a 0x1ec45a38877182a 0x297400d889b113e 0x1ce4298811b15ae)) (q (w 0x19341328d209aff 0x3a9c66687111a16 0x1a9c31a876b1622 0x376e6ed854a9a43) (w 0x37a64bc83bd13e9 0x37b62a485d11da2 0x35b4024884f0705 0x1f2410c8c6101fa)))) (q (q (q (w 0x10b42a484b52066 0x1260a785310852 0x14c460a8b291111 0x1f2600e854e81fb) (w 0x3302594c8770921 0x227c5f58cff1232 0x115c30286d90ad6 0x37de7dd8a1a9adb)) (q (w 0x2aa26fcc0031552 0xcc3a74dfd8006 0x3882019c6a704c6 0xedc51f4e0d8006) (w 0x384e6a58ad11c1a 0x39467dd8e1f8006 0x363a72cc78d1b1d 0x396451380cf0f2a))) (q (q (w 0x33e6fc8e1f1ca2 0x2e523b7c76f1175 0x108c3168c210d86 0x224c43b888d174a) (w 0x106a45dc531182a 0x34cc685808b0102 0x19b6131866d0d46 0x37f25cac1891dd1)) (q (w 0x17b2699c0031c42 0x384c6fe45ed8b66 0x1e3c5554df98006 0x18ea70fcaad1c27) (w 0x114455b8d43192a 0x29ec781889f10ee 0x1dbc44d4e518a62 0xdf40d48d988edf))))) (q (q (q (q (w 0x2a8408d82470992 0x19b459187151546 0xdfc4688f531ec6 0x62c6fc8c23019e) (w 0x151c2cf411b9c3e 0x1220d4cf530ace 0x3f4463680498c02 0x261c3c2821918aa)) (q (w 0x2a840a78d6d0786 0x6a423c8b271546 0x1ce414f80030a62 0x1dac611837f11a2) (w 0x342a336cf5307a2 0x1c443368d9984c6 0x37e470f811b1ec6 0x167a08dcaad019e))) (q (q (w 0x17644c3466d8d62 0xcc1da8aa11176 0x166c5518aab146a 0x1d5461185471646) (w 0x85c6364b238d5a 0x18244d483ad1276 0x261c3c285d91d5e 0x2ab45558531076a)) (q (w 0x2c8c51a8963029e 0x46c6fc80cf0e72 0x39661db81be9647 0x2c8e6fc811b1646) (w 0x35fe0aa815d1afd 0x29ec7288ab71a86 0x151c0c58ecb0066 0x17e4067837f11a2)))) (q (q (q (w 0x1e343568c231582 0x37326a1cdf91646 0x3abc312819300be 0x1e3452086ad1c0a) (w 0x33fc45187ed0f2a 0x37362fc8adb113e 0x98c328849d1741 0x25bc2cf814f1b9a)) (q (w 0x1d3c3aa87111a86 0x1e543c68a410d5a 0x33c39c85670a8e 0x2b526a1cb231bf2) (w 0x174445d4dcd8f36 0x3f3c4308a7d1572 0x3b2c01986ad0e9e 0x21866e687390a8e))) (q (q (w 0x379c55c8cad06bd 0x2e945dd8bb304e6 0x335c637888d00be 0xed44ca810b0436) (w 0x25c42e7814f068e 0x1d3c7e78ad51486 0x373443081a90d62 0x33c39c85311a86)) (q (w 0x39620d4cb231bf2 0x28f445d48618f2a 0x3f3c53e8ab90786 0x3b2c01986ad1ec6) (w 0x6a443087390a8e 0x2ece0678df91646 0xf0c4ca85d118e1 0x53c2988e59044a))))))))) (q (q (q (q (q (q (q (q (w 0x6a44308bb312e2 0x33e0678df91646 0x280c575805f0c75 0x30a450089f90a62) (w 0x18ee45486f68353 0x282c506878d13fd 0x1dbc78148a9819e 0x1dbe298862d0f4a)) (q (w 0x33c506879513fd 0x30a40c58d7e95d7 0x151c4fc859f0352 0x280450189f70ace) (w 0x308c7a989ff0bf2 0x1ab45068fbb13e6 0x6a606780031412 0x37b475783bd1159))) (q (q (w 0x1fb45a38add1bb6 0x53c56d88a31136 0x17e40d4859b12a6 0x14c4500862d13fe) (w 0x280c7dd89f30e72 0x3d4c3a7870f1846 0x22a457589f5141a 0x33c0018a090d5a)) (q (w 0x2c8e80886f88353 0x1c440d48d210d92 0x27d41a3874f1ea6 0x22a42a386ad15d6) (w 0x33e00180cf1412 0x23c444d8b471c05 0x18b421185311e06 0x153c1b486428353)))) (q (q (q (w 0xda65a38add1076 0x2be4284828f173d 0xa4476c893306c6 0x181401f90129153) (w 0x226c0cb8adb0ae2 0x281a575c5310fca 0x14c45758adb1ffe 0x2b9c59f9006940f)) (q (w 0x12ac27f847695d7 0x114c7ef4af9894e 0x1fac44a82ca973f 0xb2e41e884515d2) (w 0xfcc3054bb395ce 0x31be688856a8c17 0x19425d9c14f1765 0x1e3c5564c718e22))) (q (q (w 0x1e62798078995b 0x105a59ecb3d15ad 0x14c47474cd799de 0x2fcc5c68eee99df) (w 0x2cd456b4b8d869e 0x6b259ac5310846 0x227c07d8877194a 0x11442988f0319ee)) (q (w 0x34466e5854a994b 0x224c574887716f1 0x21448034b79911a 0x1e943b6863e9a43) (w 0x2b7431684230352 0x350e2988f031136 0x25145f9851f1691 0x81411b823b1322))))) (q (q (q (q (w 0x35fe6a58aa89693 0x4f46714de78006 0xc6f38ad09bdb 0x37e629386f89bcf) (w 0xb2a701cd7f15a1 0x39465738f4d0846 0x2ef456d80790a99 0x211457487eb112a)) (q (w 0x14c47284079907a 0x53c1a787390222 0x39ae3c78a289ca3 0x287a607cc0f112d) (w 0x30c2747c7350e72 0x30ee75b8c3b00be 0x1e25d9c1111765 0x1e60a787390a62))) (q (q (w 0x17cc4358de312fd 0x1e6c656486b8bee 0x3aa66938a3492ff 0x1ab4610497f92fe) (w 0x3b66353874e9843 0x55480082550f51 0x350c6778de309de 0x1ce407e84230c5a)) (q (w 0x173c60a88931196 0x1e5455540fd8a62 0x2b544bf8a411dc7 0x1e546e6497f92fe) (w 0x1ab445d4ee99556 0x9644c34eed8bb2 0x9664b18eed0c5e 0x2a8a317cb271ea5)))) (q (q (q (w 0x18bc12c8eed9846 0x1cd477642598006 0x17642a8425984b2 0xea418d835e8aa3) (w 0x261c779c40b0772 0x3cd61b38117100a 0x3bce1fd8b9d1de5 0x3cd47798551130d)) (q (w 0x30ea2a8c635068e 0x1db42a84c3b8846 0x56c61d86ad1176 0x4f44b18a1b069e) (w 0x14c421184511a86 0x3bb4316873504b2 0x2c9c7a98de684b3 0x25fc067800304b2))) (q (q (w 0x3f3c3a742599bce 0x379c35685518f1a 0x21ac677476d84b2 0x18b407e84511a86) (w 0x2e94067829f0e6a 0x305444988cb111a 0x25643b685cf0a62 0x3b2c46b40fd84b2)) (q (w 0x21ae3c689708edb 0x379c07e82590eda 0x9666118ac281fb 0x3c123b6cee5112d) (w 0x22ee1a781110a62 0x22ec3ac807915cd 0x1cd43168fbb1436 0xa7c5288c231546)))))) (q (q (q (q (q (w 0x33c07e81111bce 0x1e343b68fc680f3 0x173c2a68de70d5a 0x14c407e811100f2) (w 0x144c5944079819e 0xb0c37b889f00be 0x2fe432740fd9616 0x133444b86c30f7e)) (q (w 0x3f44d444cd9a6a 0xea417f831b0626 0x45c40289870816 0x2c2a07ec34706ce) (w 0x3d244d4824718b6 0xfec5ce83a905fe 0x13344c34805869e 0xd3c22880fd100a))) (q (q (w 0x14c44b18a1b1546 0x1d540018b27068e 0x1d3c3888c231f76 0x1d6455640fd8d5a) (w 0x29c207ecaa101fa 0x144c65244cd9d96 0xb0c0ad86f70346 0x102c18989b70636)) (q (w 0xd1c11b83a905fe 0x91c04882c48347 0x1efc28f83731292 0x45c5f9889716f2) (w 0x2b0c1a781a3132a 0xd1c06785311f8e 0x159c23c859f0b9e 0x25fc35687550a8e)))) (q (q (q (w 0x13344b241a39bce 0x29f47658970899b 0x3f43c68c230346 0x1e46f3897f019e) (w 0x2ecc50d40fd92b2 0x379c3988fbb11a2 0x2ab406780fd00f2 0x167c3588fc680f3)) (q (w 0x1e343b681a39ea6 0x44403c85cf0a9a 0x159c2a380fd0316 0x1e66f380cf0a62) (w 0xc4c18d863b0585 0x21dc11b83a90816 0x2b5c64b889f1326 0xd1c6118ac108a2))) (q (q (w 0x29ec55585f90d5a 0x33c298896f1d96 0x3f603c8de712fe 0x159c2a384791b71) (w 0x20163588d448c77 0x264c4a385db1369 0x1f342e882230426 0x22ee088814f19c6)) (q (w 0x29ec45d8805144d 0x62c55585f90c76 0x25fc067873101fa 0x1e456a80791bce) (w 0x116422b8fde80f3 0x18ee1a78f4c81fb 0xdc443780230a9d 0x2452437cb89168e))))) (q (q (q (q (w 0x22ee0ad85fb1f56 0x153248ac5c505a1 0x2d1c777854f19f2 0x8c218497f9712) (w 0xdc42a7854d0ae2 0x2e245a38beb1dde 0x14c41c3884b109e 0x256c56d4023869e)) (q (w 0x15c612a8f828863 0x1f9444d887d032d 0x10b481a487d829a 0x256e298854f0a9a) (w 0x2de65cb870906e5 0x18041e8897f1b65 0x25fe1a785310c0a 0x2e76140845918c5))) (q (q (w 0x37f460ac5f915a5 0xd3c7ab4c3b8006 0x32961de899098b7 0x33e64d9815b1449) (w 0x226c5a38bf31949 0x350e2988b8315b6 0x1e40678e0d147e 0x36ce6fe8c3b0006)) (q (w 0x2afa010c3cb0041 0xa445c186d7113a 0x2eec35786f704e6 0x18a404b8513068e) (w 0x2d245d288b714f2 0x2fcc2e8888d168e 0xff44f58991040a 0x22760018531144a)))) (q (q (q (w 0xeec1d582e71069 0x56c4d988358466 0x4f47068a3f113a 0x33c61d8dfd1b66) (w 0x2276001896d00f2 0x1ce430083d10045 0xfac1478e5a8047 0xa3e35186c90762)) (q (w 0x144c35183470c71 0x2d1c2fd88b70c52 0x8cc5f985d11366 0xff442d8991040a) (w 0x56c6a143b18a62 0x17ec74343fd9366 0x45c2e888351366 0x28947b683bd1322))) (q (q (w 0x37f46998a3f0762 0x159c4b6889d156a 0x18e60018079019e 0x1c7c1b1866b05bd) (w 0x22763a183f30732 0x27ae56d8ee51145 0x2b9a61dc14f0e72 0x36ce76887e51712)) (q (w 0x11da6f3ceaf15a5 0x12bc22486e50dc6 0x1abc37c86f70d92 0x144c28f8a79068e) (w 0x17445a388b70c52 0x8c44a2899117e6 0x159c2a38b7f046a 0x305442d82050a62))))))) (q (q (q (q (q (q (w 0x26442e88de68893 0x11244d98149077a 0x159c2d08111182a 0x31b2224c5470316) (w 0x32942d0c5d10436 0x37f42248a25029e 0x18e40888d33147e 0x1e406780030a62)) (q (w 0x34ce2e18d468c73 0x53c011c97f0045 0x351e3af8be892ff 0x2f9480c816b1161) (w 0x8b42cd8097024e 0x5ae0e281f2824f 0x213c5f58f031dd9 0x286c398853118b6))) (q (q (w 0x34cc0f241c59f76 0x24ec4c389a90a36 0x22c040809111ce 0x3ec4598c3100be) (w 0x385425a82cf022e 0x14c40e2813d02ba 0x18242f8895906ce 0x3eec50d86010c0a)) (q (w 0x18e406781110bf2 0x228c4288c5a838b 0x7145f4888902ba 0x256408287310a62) (w 0x3eec50d86010c0a 0x18e406781110bf2 0x44431c80030c5e 0x3e20e2c5f9019e)))) (q (q (q (w 0x7247b187130e2a 0x20447389871352 0x45c07d8c310116 0x10c409e815b059e) (w 0x3eec50d834f07a2 0x33c398863906ce 0x351450f40f9838a 0x1e5407c41c58d5a)) (q (w 0x25645f4863a81f3 0x8c0ae81550393 0x33c29886050c02 0x3e439880790ed6) (w 0x196c5f141e592b2 0x214448c883b0f12 0x228c44d8beb0ebe 0x11446b68bff0392))) (q (q (w 0x10c40ae81551dda 0xd3c1e8862f03ca 0xc298818b1bee 0x3e43988639019e) (w 0x7967dd88d08393 0x109421187b10825 0x258a0f9cf4d1e0a 0x25fc61d41c98392)) (q (w 0x1dac06781c91bee 0x18e40f280f90e62 0x170c73340f980f2 0x114459a8bd9143a) (w 0x308c3a781c50e1e 0x3e20e4c6ad0bf2 0x3b2c4aa40f98f2a 0x3b2c5394413942a))))) (q (q (q (q (w 0x1f8c0ca451b92ce 0x2d1c56e8dda8c0b 0x3c0c0d4889b0eae 0x18b421187350a62) (w 0xda43ab8dda8353 0x18e21b4cb4715ba 0x265231dc0f91b1e 0x3e412c48b3822e)) (q (w 0x32540d6497f8c72 0x6a41b4813d10e6 0x1144298862d0846 0x178c2f58c7a97cb) (w 0x2ae4618ce67051e 0x8b407d8be5192b 0x22ec4db8b8d132a 0x29f47b1870f069e))) (q (q (w 0x2ab44bf89711d96 0x18e407c863b0e72 0x34ce29880cf00f2 0x21cc46986c31841) (w 0x18b421183691d6e 0x1c3c6998c950a62 0x26547658a7d1ec6 0x2ab45c6873912e2)) (q (w 0x18ec03c863901f2 0x1e64bf8531019e 0x25fe0a781111b65 0x3e431d8079155a) (w 0x108c1b44079819e 0x291c4bd40f98c5a 0x114464b8fbb06d3 0x363c61181c50ed6)))) (q (q (q (w 0x104a31dc0cf1bee 0x262231dc63b1f76 0x152a523ca37077a 0x196c6e5883b1a8e) (w 0xa046608d6d1c2a 0xd3c39c8cb907be 0x33fc44d8b470bf2 0x2f6c5f58919113e)) (q (w 0x196e08284510a62 0x25aa610c3bd133d 0x20d4753828f0bd6 0x338c2e18ea692d7) (w 0x25ac610815b0cb6 0x3e452385f912b2 0x325c39c8bdb1136 0x14c431d8451019e))) (q (q (w 0x91c32d837292d7 0x25f441a8d0b12e6 0x291c76c871112d6 0x228c44d87bf01f2) (w 0x25642988c9717b6 0x33c31d834f0e72 0x854314465b88a2 0x2fcc618899492d7)) (q (w 0x26dc585889b168e 0x3b643878a43106a 0x20d44db4c958a62 0x2ae40d4815b1486) (w 0x33c228865b192a 0xef44c5465b8c76 0x226c5a38bf3192b 0x35044d685fb0ade)))))) (q (q (q (q (q (w 0x14c432d8a39106a 0x1ce41bf8c23019e 0x151c23c8db90c76 0x2fcc150465b8ace) (w 0x17ec2b7889b168e 0x28bc41a89a302b6 0x1ce43b585311d96 0x1c445fc8d0a9973)) (q (w 0x22b45f988970f7e 0xd9c29883bd1296 0x2fe415e4d0b869e 0xd1c3bd865f04e6) (w 0x1efc5d288ef069e 0x22b45f98897111a 0x1ce41b385311296 0xef431680cf069e))) (q (q (w 0x1d3c4b88d0b099a 0x32e44ab895d0d62 0x308c067865b0a36 0x1d1c31744cd8c76) (w 0x172c07588fe8a37 0xc546b688a31136 0x56c1ef8b0b19ee 0x196e266896281d7)) (q (w 0x20d408b80eb1351 0x25640678531130e 0x196c51a84510e72 0x3ae31d84cd0a36) (w 0x133407583bd1469 0x2ab42668c231546 0x53c4f540eb899a 0x146e1de8a42899b)))) (q (q (q (w 0x168426685f9132a 0x1cd40888531029e 0xc5c4a78b368c77 0x1bdc37c86c9095e) (w 0x18a42898bb7068e 0x86c5a388b70d5a 0xd9c29885d117e6 0x20144c0465b8bf2)) (q (w 0x196e32d83bd12f6 0x196c5078805145d 0x3eec0e4465b8c76 0x68c31d81110cb6) (w 0x62c2b385470c76 0x53c2d08c948347 0x308c51c81110a62 0x35143368b768393))) (q (q (w 0x68c0e48a1e8cdb 0x159c0c5866d1846 0x1db42a641a38a8e 0x2a450341c98222) (w 0x18b42168af115d2 0x2ecc7a6883d1712 0x261c0e485d715ce 0xd3c39c81110a62)) (q (w 0x18041bf88d1029e 0x33c72880a9877a 0x68c51a837f11a2 0x33c0758739099a) (w 0x33c07581a3155a 0x33c07581a31546 0x19b450d41c99846 0x62c06781a30392))))) (q (q (q (q (w 0x3ae2a3856701d6 0x25440d1c59b16c1 0x2e9421741c993ba 0x1ed441e842d099b) (w 0x93c316900b06e2 0x17342a6476d869e 0x3d344228401112a 0x10061a7853106de)) (q (w 0x2f6a1f0c24d07c1 0x21bc40f889b0802 0xd3c298815502ba 0x395403b44018eda) (w 0xaac80582ad085e 0x201613d834f049e 0x26042cd88370361 0x45c1de80fb115a))) (q (q (w 0x301c09e815b0802 0x14c42fc81c904f6 0xd3c398836712b2 0x202a47fc9e30393) (w 0xab41eb82e3049a 0x207c02f901b055e 0x2cc443781b51096 0x4f40aa815b02ba)) (q (w 0x9ec1a787310a62 0x13445e942e38eda 0x21bc2a6854f0002 0x212c22b8601168e) (w 0x2e741c48c63180e 0x14c43b68b4b05c6 0x2c9c1a7873112b2 0x5745ce400184f6)))) (q (q (q (w 0x180608b842a85c7 0x2c9c3aa88ff0002 0x607587470392 0x406a0e4c3bd12ed) (w 0x33fc0e482fd0f02 0x2f6c451889f10a2 0x11443988531192e 0x2e94259856a8393)) (q (w 0x12ce3988af115d2 0x12cc41e860106dd 0x422881c913c6 0x61a780eb0a62) (w 0x259a0e4ccdd1545 0xb445ed44b399ba 0x7cc41e875f15d2 0x1cc4298836f1e9a))) (q (q (w 0x153448a854e83e7 0x2114574889517b6 0x7ca168c531107a 0x7ce1a7815502ba) (w 0x7cc56d82271145 0x7ce2fc834f0e62 0x2f6c3ed88291a21 0x21145748877112a)) (q (w 0x1cc4298883d1086 0x2622113ce15069e 0xef4300c98b1d42 0x89c1b647db822e) (w 0xd3c41b81ad00be 0x89e127811701f6 0x20a62cf8cf312cd 0x56c0ae82270fb5)))))))) (q (q (q (q (q (q (w 0x11e44148959027a 0xdb2113c5470ace 0x21443df87db87c2 0x301c1eb88a304f2) (w 0x414113843115b6 0x7242fc8e8d03e6 0x1cc44ac80eb0a62 0x15320f9c001069e)) (q (w 0x2a8a113c24f171e 0x2c9c414c7510e76 0x272c4a848378e8e 0x2fca47fc9e713ba) (w 0xdbc3008845112a 0x262a300c34f077a 0x24561de89811396 0xdc4422889517e6))) (q (q (w 0xd3c2988601049e 0x259c34c8bd68c03 0x45c48a494f92ba 0x20dc47f894f0c02) (w 0x6075800103e6 0x1efc80d83d70fb5 0x1f220f9c34f10a2 0xab44228077112a)) (q (w 0xf5c1f083710552 0x21bc425881f2036 0x1db413d834f12b2 0x2b6c47a889a80ef) (w 0x7621f0c4230e62 0x21cc4228fe5112a 0xf840ae88f506da 0xd3c298824f0846)))) (q (q (q (w 0x272c51780eb13ae 0x28d451b85f91472 0xf8651c8bd70d1a 0x221c79f87151925) (w 0x1a94041808d0e9a 0x166c51b841d035e 0x372c51788050a96 0x225c4518e3f15ae)) (q (w 0x56c0f9899f0b4a 0xd9c2fc8c07027a 0x3ec13d89570e62 0x46408b897d1c2a) (w 0xd3c4eb82e312b2 0xf8451a81050a62 0x3ac000895912ae 0x1dc168836e835f))) (q (q (w 0x25642fc8c0702aa 0x14c41a782e30e62 0xf840d78a3504f6 0x3ac000895713ae) (w 0x1a4c4b3400192b2 0x376203bc73f0e9e 0x1d3c3a885670a8e 0xb464aa873f035f)) (q (w 0x287a1f0c24f1d65 0x16963a78bd70e7e 0x180650f89cb1429 0x1a362d28693143d) (w 0x169434686931921 0x1a3600082d1022e 0x1d442cd869314e5 0x18062d286010e7e))))) (q (q (q (q (w 0x2de23e4c51f1a3d 0x153c44b87bf049e 0x14c473487db8846 0x2aba300c6010b4a) (w 0x169430086930d3e 0x3ac00082d10d1a 0x166c39f8a148c03 0x33b4346c7550e9e)) (q (w 0x166c63a8980900b 0x2016402873f0ea2 0x201456b80f91135 0x1eb241bc1170a62) (w 0x8dc0f7486f8e7e 0x21bc3a7869f1312 0x1cc42fc883703df 0x45c300800105a2))) (q (q (w 0x23fe39f8a1a906f 0x20de08b88370855 0x3f43af81bd0b61 0x10a411989a302a6) (w 0x27745f3825109f6 0x33b439f87510b36 0x338c44688931196 0x20142e88bf3192e)) (q (w 0x1cc407585310c5a 0x287207ec68d0bf2 0x29c22d8ca150d4a 0x1cfc3a8859b0d3e) (w 0x3f634680fd0b62 0x114459a8c9703dd 0xb444ac85f901fa 0x3f641b86010002)))) (q (q (q (w 0x1d1c59388ff0ea1 0xf8434f8aa083df 0x286c39f89e30e9e 0x180441b80fd03de) (w 0x3f600080eb0a62 0x226c07c869f146d 0x17e4398853115ae 0x7bc3498a3883df)) (q (w 0x1d3c3a8859b145e 0x255c507873f146a 0x1332000c00101fa 0x190446788c7104e) (w 0x3f61a7862d049e 0x29f20f7c00112e1 0x13363a882d18b36 0x3f22d8cccd1571))) (q (q (w 0x2e5c740842d0d86 0x1a9455c862d049e 0x29f4514859b0eaa 0x1c3c39f8fcf13e2) (w 0x16c2266c531099a 0x27c43498ac307c2 0xf863a784cd0a62 0x16c620582050c51)) (q (w 0xf86075885507c1 0x102c574830f18dd 0x12bc1b782e7107a 0x56c4db82330776) (w 0xd3c13d8c63027a 0x3f3c4f88a2908a2 0x13341f087250e7e 0x3ac29881ef10aa)))))) (q (q (w 0x60008a430002 0xedc4fc8b6316c1 0xc3e1db895283df 0xf862cd86a50ea9) (w 0x43a381ef061d 0x21dc67f8ebc83df 0x18b444d889f15ba 0x27fc5008c2917b6)) (w 0x114423c853113a6 0x61f 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,5132066155903808271050460176490520),(1,66527433515093),(2,1805979735667294212),(4,959372835650085017),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,1040433780048076967),(16,14905446628856175190060),(17,95044010419382208240436718137709315305234449939218452),(18,124521868339641412000743429),(19,515044718053547161499015979150),(25,9187509989583680348329),(27,711654512695975969),(35,139101173956660),(36,3506505071890655281380902382630163422357140175828677957070344546500804633),(37,128450951049373550557331463),(42,7600914342913118437519),(46,5050884556047664919415846396526745),(50,99135754523020228232028167),(59,1121496922730577944),(60,6235476935654773530689),(61,7969714099905612619911),(63,62871559003799854343397511),(68,62871559003799854209179781),(73,869264000939163672),(84,23112146835087617355335716567712990675252038508569),(85,983009019136208714960300400665),(87,138552827191382),(90,389300641935207681905832873525591345864708),(94,1387164214124421140),(95,14647012062339038109700),(101,131407076245678),(103,6235476935654773530676),(104,1387164214124453908),(105,1139536614571671721),(107,53198824209243672341971077),(109,104465885880343),(113,210466129132569437224426446854),(114,86441664369572614550757395),(116,12544200348019135275027),(117,626472921746150365419855847488),(119,896324638145159302),(123,116010960257179),(124,69291141022103748890872116387703758901),(126,267426484357436292723412115460),(128,93096623194273017586163732),(129,262471398990104467994314973190),(131,10330320812410021150725),(138,129757876101316),(141,3671534594034602380215771791368244),(142,207993875794555023565875363844),(147,75263048623324056102576254),(157,954862087519248519),(160,8412530502476195242009),(175,1024121),(177,212945636025492529259076435972),(181,389329884951174371177438964367626783047694),(194,9297978721614351212598),(195,963857191877664901),(196,963870386419851397),(199,8523817067),(209,16711753881),(212,5131707152385610465595325896106006),(215,1121531557346730069),(223,1139547607808778304),(224,1112518865903722692),(225,321047155025504792638101754159215139189909801022988308),(226,1121522762394681398),(228,16710942816),(229,549700692219197856098387468438),(230,75566055071195379098968221),(231,837756402579759253),(235,160630060596891669320068071977207424327702),(236,3791270980257251462960290220463081835398078470),(242,16711491651),(244,1950114167545733140),(247,42041886164566169282209662164372291608),(249,589390163395085311909547851674508983418886),(253,999917878961578119),(263,855784545856987271),(275,250091696365813768841123405844),(276,4560924392418323822031692019704357676793511942),(287,76473302878739515617616004),(288,62870599741582824055120008),(289,312048047561831674076335165651463785574738449613864966),(290,1040449724912705683),(296,107598235323386772274356229),(299,977398225181523992),(300,136900540088422),(321,10846928735012546469894),(322,10847144907794660253702),(323,59157704398011392666285937046048768028),(327,1139536613699035293),(332,609136625549358428175966994566),(336,900788100027383836),(339,869283245211238424),(341,3800484172986658979881),(346,1032535084037082625523725967380),(347,11437553330685045162015),(355,869283249305419806),(357,51343824923999121172126868566312140820),(359,810731502253547541),(360,1121515614495555656),(361,1769972931565568044),(364,7969952812676565639318),(366,1387137824704405529),(367,12483674284),(369,3800421137435417001991),(371,106115691282591),(372,37480722203628425615786021),(377,103367511418527590241263641),(381,1040435979809554582),(382,886400735498763035595321565225),(383,106114684543133),(385,1139548708260118654),(391,37886649129585000110482034493290520628),(394,257522661221316971963724513287),(402,14610298719827592028177),(404,8456708161),(406,6937316980619277223369842771656711),(408,1062977070844739758),(414,10330568523584068886553),(415,106115355779217),(416,12953534641),(417,1139538263033618577),(428,9187528004530670469273),(429,12885893216),(431,9298230997419579277484),(436,819723306197762076),(437,227796987340456418969676578828),(449,1396149973036613654),(453,6715326459403781218327),(455,104465886920854),(459,1107989974220185750),(461,869295345208918175),(462,4605659275829549645168727809918390203228430358),(463,105561640083520),(464,238047958835220),(465,15237560078127449128986),(468,12953436317),(470,106115020087441),(472,2821381865775175735893882802935959502866522165),(479,1139538264443338916),(486,16912425056),(487,1643850149081956356),(496,136904567234713),(497,92367097700392),(498,76169742915970285777748092),(499,1139541010067259446),(500,106115691372716),(501,16979968157),(505,105015642783903),(507,105565330874422),(510,344406965306755336245535372903880069668917),(511,12953493678),(512,11601829025276819331300754356378783644129511530516),(521,9187298296753102962712),(522,108311694327940),(523,109411205955716),(524,116008275722372),(525,124804368744580),(533,139101173710876),(535,59488956659663841706005026728650768388),(536,292182262238226997544139243542),(537,11953940565911115702276),(544,117658348167263),(546,954875284611965060),(547,1026932878649892996),(548,344406965306817248057689495935021937500185),(557,106111328813108),(558,15348127970173423058976),(560,74357719601440902302261449),(566,8191327264457945718919),(568,963883583378350214),(569,1035941177416278150),(570,1035945575462789254),(571,1035945575865442438),(575,869295345208918173),(598,106115154485408),(599,16980123822),(601,136899399041048),(602,15053020595190753755202),(604,112709740839044),(606,1387164214124494889),(607,113809252466820),(609,1071984270166507591),(610,120406322233476),(611,12544240880419607224340),(612,16980025518),(615,15237433991081509568534),(628,12214804599),(630,76473745614135025456545992),(631,257522057164280582913217036324),(634,9076662876011016405140),(636,564566552341255224669725327508),(637,139101174423712),(653,139098758037568),(669,9076667379610442629270),(674,12618036865012607426579),(680,1121523858953519201),(692,991339),(694,1540282755446259734),(696,17614319630945720700304932218622590982),(697,1265563178176659478),(698,128150822743997068924469279),(699,125351037247553),(703,999917878962077846),(706,7969952822025367494789),(720,29319587441458402151284756),(722,136904767750198),(723,106115154313373),(724,12986944727088527310875),(725,262474118076966323544475885574),(726,8043748802220925706372),(727,106115355779241),(728,871568125338259554263332782160),(735,968389931113570457),(749,106113543676049),(750,990910129817329812),(758,1004424227167240348),(762,119688342092277903713206338),(769,1139548159443722414),(770,1855500640340590612),(771,981897982156251301),(773,9187302802008508194966),(777,14967029918),(779,1071984270166769830),(780,71939646596761015184359593),(781,9150409306713055330424),(782,10920940888539839766533),(791,9187239723021523025944),(793,15436906723),(796,9150346227178059522133),(797,5131704674691626647560023133560857),(809,9335083949871347564708),(813,2821383216934094614134857213866090988189425689),(817,16912466041),(818,71335183677961894102401192),(821,9076843046387410395302),(822,9187442435588128841880),(824,13208364209366676987945),(838,1121523860832321590),(861,36574359943362274600206344),(862,1328598175166021636),(863,28317776302989068642130713966038496449290116964356),(864,2150098843603716468584700197396484),(867,1639378441399271468),(873,981897982156128310),(874,1135037413527748780),(877,314470321470415540720478142508),(878,1648378493358686254),(879,1648386740299874350),(883,131407076188334),(893,1135023662853529684),(898,1040432130981879953),(902,15790962431127678763058),(937,136904567349449),(941,127557308907631),(942,15348159483824466067464),(945,1040440377856123049),(946,1860051524471373874),(950,257522661737839312978049310740),(951,2535558723118196651330077731618838),(952,702645113209921557),(962,702645111196655637),(963,1107986125795016852),(972,8456740985),(977,1751936540138848260),(978,31133566511758590756855830),(979,1769950938648330244),(980,1787965337157812228),(981,886396201694677381888801579044),(982,1139510765578272796),(983,1823994134176776196),(984,1842008532686258180),(985,2150158270771006118234128973406212),(986,257522057164172478927826354196),(987,10367822327739895283720),(988,106691540864086463316566033),(989,31133308234815862091358230),(990,3514653),(991,3547445),(992,15237542059880044871702),(993,869283245211238428),(994,886468435639809360009598787591),(995,36573843357940076079423508),(996,99135754568056224505733137),(998,292182262238226981049451331604),(999,59488916131983744046693912907222417414),(1000,3318031),(1001,3350799),(1002,3547409),(1003,14352044320389790793794),(1004,14499618272979467206722),(1005,257522056684620194401478844436),(1006,108203214755541699262603271),(1007,19647332203720035019259924),(1011,125909249401001),(1013,3514649),(1014,3547417),(1017,58336611337101117405700117),(1018,3416349),(1020,689132665060360244),(1021,3547421),(1022,3383583),(1023,1108016912255041711),(1024,3514655),(1025,3547423),(1028,69519950026403262925840521),(1029,28318010464902690997973752619012672195767316824068),(1030,8560320680630919962784),(1031,1139510220050866272),(1032,1139536613296603300),(1033,1387137825308483604),(1034,981897982156013608),(1035,3252519),(1037,3350823),(1040,1135032458946576481),(1041,3481897),(1042,10330559516384411435016),(1043,3547433),(1044,136903694008416),(1045,14942340130748496445506),(1046,1783483730447679532),(1047,1819512527466643500),(1048,1842030525603495980),(1049,32038895664264827462058000),(1050,1139516819939516569),(1052,139101173956636),(1053,15385134061506068627506),(1055,2531609),(1056,3449141),(1059,1026930671908069381),(1060,11474343210751126437896),(1064,3547447),(1065,15938536383717355175986),(1067,110512261349521),(1068,8560320698775009566884),(1069,1139516820879122592),(1070,3219821),(1072,1139547607070138465),(1073,139101173710900),(1074,13134568226422474448932),(1076,6715425574331791884309),(1077,83571273113624),(1078,108202698242201285109932073),(1079,9335174033398229811228),(1082,900803498021822473),(1083,3481929),(1084,3514697),(1086,125732639063381078859481095),(1087,1026900988382969956),(1088,14610298737421724516418),(1089,900800198816596040),(1090,954843394345042004),(1091,864771401797632064),(1092,103367511400510442348929031),(1095,12581143384562709635110),(1096,36572293687334791633207316),(1098,3514709),(1100,1107986125795221654),(1102,70126220757663846895968406),(1104,83571407527960),(1106,1134987379439861884),(1107,13134550211474074664996),(1108,70126220897290829648175254),(1110,810733705034899477),(1111,8412399899736201928725),(1112,80273342496894),(1113,702630816807034901),(1117,292183168932591710165287714847),(1118,3514721),(1119,963850593599782998),(1121,819735405523927094),(1122,1035908187637710950),(1124,15237433991081509568537),(1125,3481957),(1128,1491011),(1130,13245293721362373451798),(1131,109959552180296),(1133,1049450876786745509),(1134,684627416702812184),(1139,80273342496864),(1142,1139531116745236680),(1143,15237560108916392214578),(1144,31133566489239492302766102),(1145,1387155418434150425),(1146,15385052987364913618985),(1147,6247244621162274576897000062631940),(1150,3449209),(1152,36574359943373821150003236),(1155,6247244621162274576897001472032774),(1156,8449581680390435315848),(1157,1022438075987951764),(1158,1117012568181407864),(1159,9150409303414520447096),(1160,103367843486942513972305945),(1161,3383679),(1176,129757943029936),(1177,1040440377856041110),(1185,10330568530181138620424),(1196,548888),(1197,462801633332184017079218392570527962292244),(1205,106389051217826614903824401),(1210,8523364151435908554902),(1215,29319661241965289094422553),(1223,89464348029149190027550728),(1227,1121518367436087446),(1232,711649014467035166),(1240,99514258554908),(1244,1387164214124494893),(1245,1031445275377049801),(1246,1031441426146336915),(1247,13208413748962578186278),(1248,13208413752811003355174),(1249,13208413748962577801223),(1250,69822218352266621926539390),(1251,1139529467276435661),(1252,7969961830873688367239),(1253,136904701452441),(1254,1031442526463713481),(1255,255044061059611542253212057625),(1256,15827545123067422515222),(1261,11437553330685045284895),(1288,16711868585),(1289,207261499015188),(1297,36574359943365023043592217),(1302,2150128559605231334346751075393563),(1310,702630817612669013),(1315,1139536056761712668),(1317,11363649242107861958661),(1319,8486403092793753395252),(1321,8052963399303364416785811996065796),(1323,1026930674659663941),(1325,959366238378991749),(1326,2393581855892376703943765771452424),(1328,1116972980930379896),(1330,1026930674659958889),(1332,16912425025),(1339,963883583378350231),(1348,99135754586074471910154310),(1356,92367500550184),(1363,119989097627488584571437060),(1369,169882667515959),(1374,8449599696438547423365),(1379,99135754491495030974652433),(1381,108203214755541699262930991),(1383,7969952790685863182469),(1387,12618036868861838114889),(1388,12618036870511105556559),(1389,12618104422856248696854),(1390,3416421),(1391,28412966809682178847457288),(1392,3579060201952221798408),(1393,12618009843414641926169),(1394,386578382959305069783817477890380000296977),(1395,1387155418165714969),(1396,3383639),(1397,3210116308882340356121),(1398,1481735960290443286),(1399,255044061059611549399232200712),(1400,3383607),(1401,2547993),(1402,292172589650934328110566522900),(1403,38386530966984125631946777),(1404,574473699433001609407595872390),(1405,10330568524683647590420),(1406,12618117933655130808342),(1407,2810137),(1408,1540282755446104086),(1409,9335115471769868869780),(1410,11437512784544503603222),(1411,11437373172956055117855),(1412,12544348973408069525524),(1414,1387137825643929625),(1415,1387154318519672857),(1416,1067452076055625780),(1417,139104798736604),(1418,7969862721992052097160),(1419,108203214782563847118823494),(1420,8006697641899207491636),(1421,8006751685094735937600),(1422,1121515614495211592),(1423,977365239832674376),(1424,977347095474798616),(1425,71335183677961896585666736),(1426,977365239832772680),(1427,977347096280104984),(1428,15680200880999730036744),(1429,2531613),(1430,136904835055688),(1431,136903694205000),(1432,869283249036984350),(1433,1589822351347335190),(1436,977365238222061640),(1437,1121500773102297223),(1438,2393596711475411687861041419141193),(1439,2548021),(1440,3189150858733424164177580376726053472253952017),(1441,136903694819497),(1442,107598235323379625314820132),(1443,3416405),(1444,2765555129358877155019942786788499660527444021),(1446,15200554017583746646048),(1447,1139538264443338948),(1448,8707894651363880632489),(1449,12654903335411828523040),(1450,8523368657784919367830),(1451,3449173),(1452,227806659927749071908561387532),(1453,9335025395928628043977),(1454,1026887242541228128),(1455,70126110063690805182537894),(1456,16711876809),(1457,8006697660043565269044),(1458,7969952819276588228756),(1459,1873515038850056200),(1460,1387138925356941332),(1461,136905774579798),(1462,1121515067961434281),(1463,9150274193224595308596),(1464,262470492037476332793191841836),(1465,16711876823),(1466,972887478728573000),(1467,16711876791),(1469,968384434159108228),(1470,138555109081185),(1471,869295344739147911),(1472,13134550210372348305444),(1473,16643973207),(1474,9335025395928627650708),(1475,574473094970082794893887996036),(1476,3416373),(1477,154484940881940),(1478,3579051201351647666205),(1479,1535756613347213332),(1480,25692699239112873404039188),(1481,977365239832690760),(1482,65289890352962715876794501),(1483,257522057164249056065618214932),(1484,855784546259771542),(1485,1044941227764777096),(1487,17614096576439607659686152916426702852),(1488,8449514115399096279176),(1489,3210012722242485739540),(1490,3383655),(1491,2941285),(1492,1139541563179573456),(1493,7969961814377993674887),(1494,107900983300638041969311782),(1495,54408155911284314405404804),(1496,15237474531176885067814),(1497,2393586806745581217320864997351449),(1498,106115624149152),(1500,36572293687334791498874900),(1501,905329639316308104),(1502,12617964804669589348377),(1503,2531625),(1504,1121531562716471497),(1505,169330361147412),(1506,1950114167680049193),(1507,13023869734385554604040),(1508,6494042136800291659911),(1509,28317910111549796070685366212282779530186689921028),(1510,98964570316852),(1511,1071986469055627433),(1512,169328482099236),(1514,100617461989524),(1515,16712007911),(1516,38386973855493776128655380),(1517,12618144956902162448454),(1518,2793801),(1519,1139531116677685405),(1520,11437512784544503603238),(1521,11437553318590417379366),(1522,2821262073753440736214026580890744098942165045),(1523,107598235332395619655786537),(1524,2150158272886700121074969509773318),(1525,3514711),(1526,2810167),(1527,89464348029142593159110694),(1528,824246153117728864),(1529,12544222866021097578525),(1530,864774699862466584),(1531,136354877857879),(1533,107598124629397786098835497),(1534,1076486768806142126),(1535,12617996332616766767159),(1536,136904768676053),(1537,1400671166997774358),(1538,117656133574742),(1539,292182262238213482896630792214),(1540,28412966809694825110355993),(1541,105561573007457),(1542,12885925985),(1543,1535745066797269000),(1544,116556621946964),(1545,1139516820879122599),(1546,1116958684795887703),(1547,810733700538114069),(1548,100063947530294),(1549,684599925623136277),(1550,1531274456545517588),(1551,13909259409475521249300),(1552,1139497577679945758),(1553,16711999657),(1554,99135643779503741924089881),(1555,10330361346455935041553),(1556,8412616116498780954676),(1557,8412616117598292582454),(1558,11400574283493642354724),(1559,8560262142083443769477),(1560,9335178527109299806334),(1561,11363577185613537116185),(1562,106114214781085),(1563,100064081944630),(1564,98967322140804),(1565,3468379745757912539161),(1566,7969952822025031950483),(1567,11363577184513824161817),(1568,864790093025255476),(1569,1481701871268839432),(1570,1481701871268823048),(1571,257517220870620737397615394824),(1572,38386973823950984403214361),(1573,756683907134595081),(1574,9335097462319832473764),(1575,864783495955488808),(1576,864776896871931929),(1577,18740379517029239962648584),(1578,26297272829391227653955609),(1579,12544222866021097775172),(1580,841875394796636959252603879444),(1581,93696437024588977114882070),(1582,1121517267924459668),(1583,10367601642015057035286),(1584,26297272838392927807053849),(1585,26297162157928486757777430),(1586,7563957791726800871560),(1587,1135012667737473121),(1588,138551351017569),(1589,15975263202941212065817),(1590,27808430166941764950343700),(1592,1112516666678870180),(1593,9150301217023463555192),(1595,27808503967428858670661652),(1596,12618144956902162473030),(1597,119860593524862),(1598,1265540635704983572),(1599,16020111946448387969286152),(1600,92365486825512),(1601,11437512780696078565398),(1602,8560320698775009263749),(1603,10330505466592283009046),(1604,10330415389651463372805),(1605,89464237222577360865640456),(1606,4706083583113257583045430704406660),(1607,89464237222577360865640473),(1611,38386973832974677473402909),(1612,1121531562716471449),(1613,136904768561305),(1614,2941225),(1615,7674606730971398152334),(1616,1121531562716373145),(1617,136904768675993),(1618,1139547058119573532),(1619,8191327264458348617881),(1620,720660063086346249),(1621,170977615298580),(1622,8389394497),(1623,124825649627337670324174870),(1624,972895731307806868),(1625,103367511445549188207009823),(1626,13134568226422339821604),(1627,990909030103941189),(1628,344407130973464592520294103696043244183605),(1629,130857454641328),(1630,1337586683192967176),(1631,19608222563471558884526942178773352473),(1632,7748766872050519959116362566647870),(1633,103367843513964111937658905),(1634,31133566403654604560826376),(1635,136903694934217),(1636,12544348967910376710164),(1637,12544348967910376710169),(1638,16712122597),(1639,12654610563498200170504),(1640,21103583736698346516996984514950627336),(1641,106115624198304),(1642,62870636662092569238446216),(1643,9076694401208206639236),(1644,262468981064678267941168398340),(1645,16712122599),(1646,2040039),(1647,12581147876616525348872),(1648,9150553435095270719608),(1649,35666780080896418227863572),(1650,900799093062967305),(1651,10330568516986596392967),(1652,2393581855892524277896355246293014),(1653,7047444454062500708488),(1655,31133566520768538924982345),(1656,1022574139598789428403421913126),(1657,16711999704),(1658,8486452634044358377606),(1659,31133234447846165530722324),(1660,9150404802561591402519),(1661,1062963875161702575),(1662,51676131922945350140352820331382226964),(1663,3481959),(1664,1107986125592780823),(1665,869299193432563872),(1666,16711868617),(1667,71937838568131166416920721),(1668,31133308234815862091358239),(1670,1697908742404227094),(1671,1035937876733272169),(1673,7969952822025031950489),(1674,12101951378660031799304),(1675,124806717800596),(1676,968391031027835033),(1677,6896281739058667973788143892611076),(1678,1062963874222170272),(1679,99135754491495030840434705),(1680,15975272215088604815385),(1681,2109625640725028683870277619466262),(1682,67102393539577835217404049),(1683,105561505669184),(1684,1031423832416747653),(1685,99517749108884),(1686,869295345141809302),(1687,886400735498763035597402202185),(1688,13208332683068834390054),(1690,12544348966810663952413),(1691,9076870068535266418886),(1692,7969952822021810364549),(1693,9113664467040757555333),(1694,869295344537821334),(1695,9297978755151536250903),(1696,8486322015906839584791),(1697,42041865882160796612684998685074300950),(1698,16712007863),(1700,14905446628855839596585),(1701,136347831435361),(1702,102762421323924269040902169),(1703,3579051193653321211926),(1704,27808430103891370167140360),(1705,3579051193653321211912),(1706,136905708200149),(1707,16711868629),(1708,7932924193449842868350),(1709,9261373529272213880982),(1710,13208332683068297371689),(1711,7674633752569565028492),(1712,15643275875352775884832),(1713,139100368142364),(1714,31060567259791251540050830394205915729809016954901),(1715,102762273763482478850613268),(1716,117654254436417),(1717,9335083936124767641753),(1718,314472437127551907312496664638),(1719,9076667379610442522774),(1720,968380035039142047),(1721,99135754568056224505602065),(1722,869299739899117598),(1723,25390246441303524251942918),(1724,227806659189820762165157765140),(1725,1062977070777794597),(1726,9150589481488032718968),(1727,16644022392),(1728,9335174023513095176360),(1729,93696104699460626541625351),(1730,136905708183753),(1731,93696104730988573316341785),(1732,990910679573217301),(1733,37480722140567033904218156),(1734,7969961827575153287318),(1735,136900540088374),(1736,9150553421901131186296),(1737,574473094970082794893888102536),(1738,37480722203628425615786028),(1739,37480722203628425615786033),(1740,1139536614974202025),(1741,8523395679932775022793),(1742,1639378441399271473),(1743,9297920205609078169724),(1744,1603340298196131876),(1745,7261870196598804012851694345314342),(1746,136904768659657),(1747,1002839641639843438053548269609),(1748,139100368650268),(1749,1121532105290686550),(1750,2150175607069896720337864199553028),(1751,1035953266741813289),(1752,574473094970082798192624205956),(1754,1135013221117165596),(1755,106115019800604),(1757,886400735277397600364078424137),(1758,1697874653382606856),(1759,36574359943335883099521032),(1760,60755016477766968182710408),(1761,7895918079571503816727),(1762,138546921807969),(1763,16912425057),(1764,13134568226422474448964),(1765,123314344747336099095494722),(1766,138546921611329),(1767,881516070503235683983752314957),(1768,1783493629475127345),(1769,9076870067985376272585),(1770,12618469210577439219737),(1771,990910129817288852),(1772,9187528006731908677784),(1774,99135754491495030974652441),(1775,99135754568059523376398344),(1776,108312969494662),(1777,107599010100150317097787465),(1778,15301812324),(1780,1139509666066628636),(1781,1040449725718405270),(1782,45641303545442595146211348),(1783,1391629878721429524),(1784,76170185763930494244798588),(1785,12885893217),(1786,100063679094838),(1787,136900539842614),(1788,1062977069167222960),(1789,257506036793989633953746812936),(1791,116556353511508),(1792,1067478469435760772),(1793,16913465464),(1794,7121258432159866363925),(1795,106114751381520),(1796,1603340298196131908),(1797,93696104699460626340372505),(1799,2576128490155799620174094440783916),(1800,1040449725315408017),(1801,138546988712001),(1802,15089819494550180372486),(1803,9076843046387410460847),(1804,981902380337037398),(1805,117655865139286),(1806,886400735277397600362400391175),(1807,16912220225),(1808,136347495702593),(1809,136352327729249),(1810,107598235323386769858469924),(1811,614083549412826601206813065336),(1812,4464643547771903033364),(1813,1121532109115932726),(1814,99135754586070623149162501),(1815,238047958835236),(1816,89464348038150891455676424),(1817,1040453574143418569),(1818,9150661547879103561848),(1819,8523368657784785150088),(1820,1117012568382709880),(1821,1135043454063018081),(1822,109957672927297),(1823,103367843513969610435764303),(1824,93696104915636158038458375),(1825,68916741670855888258367620),(1826,1121515609998917656),(1827,1121514511225487425),(1828,84930876043463644256976904),(1829,108203214755541699263078479),(1830,116561118240852),(1831,89464348038143194538647559),(1833,10330568524683177787400),(1834,2941239),(1835,1765480330611507246),(1836,139104932503616),(1837,1062977069301235887),(1838,12544240884268098854917),(1839,136905708200089),(1840,16711868569),(1841,1062955626676879441),(1842,16711852233),(1843,139105000005852),(1845,100063947268150),(1846,1044961021591658672),(1847,74357129233564152391721113),(1848,855784546259615879),(1849,136905708331224),(1850,7785431306752970793092),(1851,1035950523265114246),(1852,4990042280206309504225034221305990),(1853,247610980104290664207699984388),(1854,1049447026616762533),(1855,9187455946935826300952),(1856,626473226449374387265144651796),(1857,68916630855267512113897604),(1858,8412530547011919970436),(1860,292183169190855145391458066454),(1861,103367511432038389324898335),(1863,126456051982423),(1864,1062977070912282788),(1865,75264340174670879870623957),(1866,9076770979996407218326),(1867,12618036868861838139414),(1868,130857722839121),(1869,74357424264358147099312296),(1870,104465886789671),(1871,136905171460325),(1872,16711999717),(1873,252559716987521837668862312452),(1874,2393596711475411674350242536931350),(1875,139104932896988),(1876,12885925952),(1877,129754184147025),(1878,103367511432038389123325971),(1879,38386863175029333870952468),(1880,8523368650087532626056),(1882,31133566480230643780583444),(1883,267426484283635822124312592404),(1884,968358042658701438),(1885,12544240884268099248148),(1887,255046176864326375480163336233),(1888,36574359943348529161093142),(1889,169328482099220),(1890,1955580069388444942356),(1891,990910679573217413),(1892,138551887667272),(1893,136902687924377),(1894,9187586551877662736536),(1895,10330415389651731947542),(1896,10330613566177009647636),(1897,16712122473),(1898,12544222866020157857817),(1899,8449599694788474871961),(1900,136905708314793),(1901,756674014751826021),(1902,187470289715220),(1903,959366238378950809),(1904,170982179258472),(1905,138546988941377),(1907,8117540287063193264261),(1908,16912449601),(1909,9076798003793396162710),(1910,136900539891808),(1912,8523368657784919343254),(1914,70126147164355531113824388),(1915,8449581680390569533588),(1916,138546787590241),(1917,9187523501482879549592),(1918,2924853),(1919,9187451443338011680916),(1920,9076770979996205965462),(1921,12618036865013211799574),(1922,36876591371245432298946580),(1923,609133904986603922695329661078),(1924,1062977070777917636),(1925,93696437024583479422345241),(1926,972894631594926228),(1927,1044928033423761544),(1928,136905708183705),(1929,255046176679795867854066466838),(1930,108504818881517118028062745),(1931,126035018231857714196570165),(1932,9076798002144061571207),(1933,16712007895),(1934,1121518367436087431),(1935,136904768684247),(1936,2393557084698662332589892580884502),(1937,9076770979996205637767),(1938,11437512798288398827539),(1939,1139541011276013700),(1940,10330505461644010897425),(1941,1071984268623028369),(1942,8560081976655523029127),(1943,1139528917520589001),(1944,9335025395928627650713),(1945,8560262141533687939208),(1947,1693419988264230953),(1948,70126220906298579530875015),(1949,1130525566757953671),(1950,1062977069368484009),(1951,70126147096801536703266948),(1952,117112149426308),(1953,1693419987123232809),(1954,206716307046455),(1955,990910679572709523),(1956,8560158541147924627616),(1960,8781695141207319584934),(1961,16711876777),(1962,16711983287),(1965,7932955736241568268438),(1966,124825944775242850415198246),(1967,564565947324798962360032346260),(1968,16712122569),(1969,16712122537),(1970,45640750174646680762785830),(1971,122609372602526),(1972,136903493345433),(1973,136905708314840),(1979,84628017489329076144701465),(1980,8389599328),(1981,981901280825409620),(1982,1040435979809603750),(1983,16644022368),(1984,122610379243678),(1986,887308094182588581),(1987,108313976307877),(1988,71335183677961894102368421),(1989,8707908163813707776168),(1990,8006742712535601127577),(1991,65591346981561035033682073),(1993,59488916131983744046680402108340305926),(1994,1040457421293019305),(1995,1071983720276615337),(1996,981897982155882520),(1997,846844682976075229385384714262),(1998,15237433991081979469849),(1999,8412679160296561352741),(2001,10330415389101976133654),(2002,792726454291046533),(2004,2576121064631516120094526006411289),(2006,28412966877252667945951263),(2007,36574359943335883099521044),(2008,31133566520765789206003734),(2009,1031423832416788613),(2011,31133418915280303409061913),(2012,138546988916832),(2013,16711606441),(2014,74356907868128918665355417),(2015,9298059812248247607377),(2016,462801633109047799366691630839095225655302),(2017,7383678546517717019819654160678953),(2018,869295345141883030),(2019,136904767946806),(2020,45641414334000021838700564),(2021,13135149190774271000612),(2022,10330361346455935025169),(2023,136905774579814),(2024,28412966877248818111520788),(2025,75264192591703943576887444),(2027,9187523500931043066009),(2028,10330307299411780313096),(2029,119860593524832),(2030,136904768659609),(2031,262470492037476332790507159556),(2032,869299193499607193),(2034,99135754568063921825587268),(2035,11363649242107862130708),(2036,11363649243207575085076),(2037,1044931881915957381),(2038,139104060407987),(2039,15436030071),(2040,8486047266639467397140),(2041,954848886466486293),(2045,105565197295772),(2046,8560329705974398263431),(2047,67963718160773255194799747774682382340),(2048,119687567288493311217205314),(2050,990909029500002437),(2051,11437373172956055117849),(2052,103367511432038389123571731),(2053,1337624618357661737),(2055,36573843357957120254713887),(2057,2150187984958800258232302042628102),(2058,7969961830870668173448),(2059,8120959041),(2061,93696104915640006664953897),(2062,1035945575865442455),(2063,93695551328666361425813529),(2064,45036951424192707251347478),(2065,968378385771577497),(2066,2576128492272046993798198600974340),(2067,881444743842984925567394422825),(2069,89464347903039054343864345),(2070,169335864074260)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755963 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x333418786931405 0x13363a783b7141a 0x1a7c31a8b110cc9 0xedc5068a03061e) (w 0x1334388873b0776 0x407581ef0ed6 0x13360df89f483df 0x2fca000c00103de)) (q (w 0x3aba0f7c117171e 0x53c7e886018c4a 0x309a312c1110bf2 0x16844bc475f8446) (w 0x1cc430087cc900b 0x2f2300c1110bf2 0x7a444b40bd9712 0x226c71f895b03d3))) (q (q (w 0x18063008111017a 0x262241bc2231f99 0x215649e89ab0bb6 0x23fe3a88dd90e9d) (w 0x6be000818b035d 0x197c1a5852b0eb5 0x27e43af86ab1256 0x301c3dd87e30e12)) (q (w 0x1d6e0a7827b099e 0x30ca48ac709172d 0x212c67e8b89049e 0x4440a79007129f) (w 0x1fb4151819692b7 0xb2c60388a31866 0x14c40a7834f15b6 0xe743f149eb8222)))) (q (q (q (w 0x9241518831032e 0xf5c1ee83891866 0xd3c4ad8cfd0596 0x4443988531029e) (w 0x286c551876d13d6 0xe7646881110e62 0x8d420583ab067d 0x10345f4433f87de)) (q (w 0x193c1dd8f849063 0x27ae364895b8c9a 0x1c443008a07943a 0x275450f836711a2) (w 0x1cfc000873b0c4a 0x180635580eb035e 0x28542288c9710dd 0x43128a1f0c02))) (q (q (w 0x18060d7873f0e76 0x27cc0a788d50eb5 0x17e439885311406 0x439f873b076e) (w 0x274a3adc601035e 0x18043ad886f876e 0x81c3e6460181d6 0x1d6e39881490c12)) (q (w 0x6bc39f873b0739 0x3ac4f180010c02 0xf7c218439d8c02 0x180443144318c12) (w 0x359c7bb439d873a 0x30cc42287eb112a 0x14c461d8ab9049e 0x23445d946018222))))) (q (q (q (q (w 0x241a431c37f0e72 0x225c3df88d59026 0x18d44314907829a 0x27c451480470c02) (w 0x407581af0e7e 0xe745564863873a 0x253c1c4439d90c6 0xdd2431c14f069e)) (q (w 0x1cc456d88a30f7e 0x444431494f849e 0x283c13d84cd10c7 0x1c9439d873f1472) (w 0xe744eb8a2b035e 0x2632000c0eb0002 0x3ada075c117077a 0x3ac6668ab10846))) (q (q (w 0x14c43a8859b14ea 0x151c47f86b70d66 0x3ae0008a3b0ace 0x3ac0d7c3b71409) (w 0x1e22075c0011476 0x245c2b7865f0702 0x6ba1c0c89b11a6 0x1c9439f8a211e2e)) (q (w 0xe0429886b90d6e 0x1ad435c85310bf2 0x2aec56687250d6e 0x2a9439f8a210e76) (w 0x60008a3b01d6 0x18f42a740eb9da6 0x226c3df8b471866 0x14c40a78adb1146)))) (q (q (q (w 0x25412043818222 0xb2c1528c328483 0x44439c814f10c6 0x262c10681d6854b) (w 0x26b46a083bd07be 0x29cc34389e7106a 0x259c2fc87550b36 0x1c9433a8fcf143e)) (q (w 0x2772165c73f0e76 0x9c21cec9510b36 0x133615e8feb0776 0xef44a5463d84e6) (w 0x15c2431c53117e6 0xdcc17b857184a6 0x253417f88ad095e 0x1d8422c815b02aa))) (q (q (w 0x2ba44778bdb0ade 0x218c44b888d0f7e 0xd3c4b885f9068e 0x1c9429883671972) (w 0xe74209862d11a2 0x19e433d86750eaa 0x3ac39f80010596 0x104e72c8952873b)) (q (w 0xe742098e5916c5 0x1d1c16586790eaa 0xb2e07580010cea 0x19e41cecb270ea9) (w 0x19d43a382cb1546 0xb2e075873b0002 0x259c55783e109d9 0x1cec38886750a8e)))))) (q (q (q (q (q (w 0xeec1db8f848827 0x1b243b0c64d0c9e 0x29c2431c71112ca 0x1a04431859b09da) (w 0x19d43aa8711053e 0x27942cd84ec90c7 0x2c8a477c67512a2 0x259447fc6c9068e)) (q (w 0x1c442b385470b3e 0x325c5004b0b8eaa 0x2ae452384511cb2 0x19d43aa859b14e2) (w 0x23bc585859b09da 0x151c209875510c6 0x3ac38880010cea 0x11e427644138596))) (q (q (w 0x104c5508755164e 0x19d43a385470596 0xb2e07587110002 0x3f3c31283b71405) (w 0x2a8c39f873b143e 0x104e16580eb0e76 0x27541db862513a5 0x28a2312c73f13e2)) (q (w 0x196e39f865b0c76 0x14c41de88ad1009 0x27cc402c14f0316 0x1cfc312865b1cb2) (w 0xb2c20986790cf6 0x2ab2312c00101d6 0x2a633c83810152 0x286c0548e5913fd)))) (q (q (q (w 0x1c9400084130c4a 0x2a616580eb0e7e 0x19d41b382a5140d 0x27fa152c29f11a2) (w 0x27ca209c3b7100a 0x1c441528413076e 0x23fc27642a58e7e 0x275450e84138eaa)) (q (w 0x1c9438885471766 0xa9433a873f11a2 0x407582cb0152 0x104c72c8a008c4b) (w 0x433a854710de 0x2a415286250e22 0x2a607580010596 0x19ec5178ecb13ad))) (q (q (w 0x28ba152c9570cf2 0x13b2165c68107c2 0xb2c4eb8ecb0cea 0x151c4ab82a5146e) (w 0x1cec51c87110002 0x27d2152c0eb0152 0x28e40df8a350c76 0x3ac39f8a0f0e76)) (q (w 0x2ac2054c0a9054a 0x166c53a867909da 0x2f5c3aa87111576 0x2ef2075c6750e9e) (w 0x212c44d83890cb2 0x1cd4298834f1e2e 0x28840d782a5829e 0x2f5c55d874f0e7e))))) (q (q (q (q (w 0x1adc51d80eb12d2 0x433a80a90d72 0x1b8437b40018a8e 0x1a3c31889ea8153) (w 0x6be0ad843081d7 0x18c4364868b12b5 0xd3c0f78ca48597 0x7be0008531049e)) (q (w 0x17446f644138006 0xfa44c882fb022e 0x2afc39883bb077a 0x28945698431982a) (w 0xc31c89ed0826 0xedc50444138002 0x400184130c4b 0x18ee2e889908827))) (q (q (w 0x2aa232dcb49046e 0x104e00080030826 0x1894402c3670595 0x2afc2098ab50c72) (w 0x6ba209c0010006 0x8fc3284863869e 0x20d41fe423f8c9a 0x44b681ef13da)) (q (w 0x10c451241ef8bf2 0x33e20f7c00103de 0x3ac41a8d430762 0x2afc4b681ef156a) (w 0x17e40008a7906ce 0xec642d8a2483df 0x2b4c00081ef1551 0x1a1c55a41ef8002)))) (q (q (q (w 0xec21fec9ed100a 0x20d46a189b302b6 0x14c42fc865b07fa 0x2b4c000896d1552) (w 0x455f841303de 0x10f4133865083df 0xff602c866e8763 0x7be00081ef0c49)) (q (w 0x7ba218c72b10c5 0x2a82312c9711142 0x1b24402c9e30d0a 0x12ba437c6750de2) (w 0x1e4443748ef8dc6 0x12bc4adc3410dc6 0x275e0f784130756 0x3fac37886c904e1))) (q (q (w 0x12bc00986e3057a 0xd9c1a383bb0756 0x281e2d782c293d7 0x104c33a89eb13ad) (w 0x27ae3c88aa293af 0x2ae24ebc1ef13ae 0x1b2455c4a479db6 0x27c437186850de2)) (q (w 0xeac33a8341095e 0xb0c04b8a7c9617 0xeec1d585af0026 0x275c56186751616) (w 0x18960f784130c4a 0x275e500868513a5 0x1b241a086e30de1 0xeac1db89d7095e))))))) (q (q (q (q (q (q (w 0x18940f784130cea 0x27e404b8a0693af 0xeac1db801312a6 0x104c33a89d70776) (w 0x275e0f789eb0c4a 0xb0a591cb0b1585 0x16bc00989f9012e 0x2b0c1dd83ab076e)) (q (w 0x18944eb89711646 0x18960f784130cea 0x343c4f283b70595 0x259479684708597) (w 0x1bc430c86c909fe 0xd1c25786e30dee 0x159c1d583bb0026 0x67c1c78a1e88e3))) (q (q (w 0x2b0c503840b0862 0x26b437883170636 0xd1c41a84af0d92 0x11c44b38aaf1406) (w 0x1a0c16583ab076e 0x19d431284790d12 0x2b120f7c1ef0826 0x7be0f780010ad2)) (q (w 0x208c67f8251085d 0x18b4425884d15ba 0x2242165c34f049e 0x2b92209c273048e) (w 0x18a44a289b30a3a 0x13ec102823b0466 0x10043fd88b7144a 0x338c44b8b4708ae)))) (q (q (q (w 0x17e42e88bf3192e 0x1cd44ac85311552 0x18e44f6811712da 0x5b46964401958a) (w 0xbdc20044318466 0x264425781ef15a6 0x41db8a09077a 0x144c45b85b08803)) (q (w 0x1bc437c8b470636 0x1b242fc85d117e6 0x19ec55a83411552 0x2aa222bc6750a62) (w 0xa24512815b1a86 0x25c4d98a070c12 0x25b422b89ed106a 0x1004569867514f2))) (q (q (w 0x264425783ab03de 0x41db8a09077a 0x281c18b86f08803 0x25c25786c908af) (w 0x25dc15089890b5e 0xa861de83ab0ed6 0xc5c37886c91541 0x29bc238c097140e)) (q (w 0x19d41a0879113c6 0x22841d584af0006 0x100400186770cfe 0x2da41f3451d83de) (w 0xc5c14482470de2 0x2b921f3ca07058a 0x268c2b4c1dd0146 0x25c01b893514ea))))) (q (q (q (q (w 0x2ba456c83e70122 0x225c44687bf0ff6 0x19d429885d117e6 0xbdc08b80030cee) (w 0xf9c2388a7c87cf 0x19d41a089f1106a 0x12bc00186770cfe 0x25c415083bd0756)) (q (w 0x19fc33a89590a3a 0x7bc20080030cee 0x12bc2d784568543 0x254c4e98b11012e) (w 0xeac3b582a113f2 0x19dc33f8675076e 0xa860f784010006 0x26cc51286091f59))) (q (q (w 0xf9e1e482e707d2 0x2aa44d985fb0cb5 0x334a200c5310466 0x28242008ad307ce) (w 0xa841dd83b7095e 0xa1f3c00112da 0xa841f384018cfa 0x1fb441b41ef83de)) (q (w 0x17e455442a1912e 0x9ba1f3c2051fa2 0x241c5f944578062 0xbdc55485310b42) (w 0x305c4c88a09095e 0x2b1452f83b7077a 0x2892238c00103de 0x2aa4205844907ce)))) (q (q (q (w 0xeec3ad89b305ce 0xef44c881ef182e 0x42d783b71412 0x27b40008ad30756) (w 0x21ba1f3c00108e2 0xa7c4f583410dc6 0x2c8c001867f0f22 0xa7c33f83ab095e)) (q (w 0x3c44144498006 0x286a238c0110016 0x19dc561451d829e 0x212c31b883a8b63) (w 0x1e0c3be90071772 0x14c41a7814f0e56 0x281230cc9ff0006 0x256c4f346259e2e))) (q (q (w 0xe045e646378cee 0x2d7a1c0c0030e56 0xe0461b46398512 0xc33a86350c72) (w 0x17e430c8a1a8703 0x18dc2d786390702 0x305c00186750c6a 0x1efc57389fe8703)) (q (w 0x53c57e87911146 0x18de31c8a1c8c33 0x4f402f8ccf15f9 0x13ec5cc82c3040a) (w 0xc6c18b87911436 0x186431b86c90de2 0x186660b80030cea 0x23445588bb31401)))))) (q (q (q (q (q (w 0x1adc152465b86fe 0x2344001872b1766 0x1b8c55189ff06fe 0x1df432d86c90de2) (w 0x17e400186750e56 0x3fac5f889a8854b 0x286c1f482891732 0x186430485f9054a)) (q (w 0xdd2152c0030cea 0x16bc1524619907e 0xeec25783811532 0x11241db83bd0756) (w 0x1fac44a81c2854b 0x21145788ae90eca 0x14c41a78ae7107a 0x283451481c38e56))) (q (q (w 0x2c8c2d7863911a2 0xc33a86350cee 0x23440e18a0c8703 0xedc1de8c1706fe) (w 0x2e6409e85a08387 0xc6c4ca8a29155a 0x18dc60b86c90de2 0xe040e189f10b5e)) (q (w 0xc33a8531095e 0x305c1d583bb0892 0xf9c15283b7077a 0x1a1c3ed41c383de) (w 0x1b2447786f083df 0x41cf8a3e854b 0x22744cf40018386 0x80a1c0c13d0292)))) (q (q (q (w 0x4521439f827a 0x148c05440018386 0x70e36786f88153 0x2b4a1f3c7950001) (w 0xf9c554444997ae 0x31ea32dcbd70c6f 0x196c224475b8dc2 0x1a4c34a8a788893)) (q (w 0x1e544b844498892 0x2b4c3ca8aa88cb7 0xce466a47658002 0x118637084608673) (w 0x1532185c30b0de1 0x7a6088853103d2 0x406a3bec3e714dd 0xf4433d883b8596))) (q (q (w 0x22861e8883a90df 0x3512483c3e713fd 0x19ec432495b965a 0x210c36188cb10cb) (w 0x275e12783751d02 0x1f7a185c3170615 0x4f40c883990792 0xf1c0ea8287129e)) (q (w 0xac415482e104e6 0x22ac4708d491f86 0x7a47ff8da10f5e 0x232c43e835306a2) (w 0x10b47828ae91046 0x20f44218b89081a 0x2e5c38d87570ed2 0x19ec31689d706ea))))) (q (q (q (q (w 0xfec3b58531049e 0x2a8408887310002 0x1d4439f8b271546 0x112439f895b07ce) (w 0x7a63008a288323 0x210c19388230551 0x464171836d1796 0x275c1a7827b0596)) (q (w 0x1d343878acd1452 0x93c46880010a62 0x25c455c82d10cf6 0x2cb47478ac303d2) (w 0x228450d41e9955a 0x3a3c0008aa30cf6 0x6440f483e71542 0x1e5450641918892))) (q (q (w 0xa1e3558d4483d3 0x6460c889071419 0x6460c8863715a6 0x1a7c36487111f15) (w 0x10b610c898685a3 0x644224c2d11999 0x1994175864e8323 0x6460c887648c03)) (q (w 0x18de4f18c810001 0x7bc55c41918322 0x22546b241ef8a62 0x3e422888cd10e6) (w 0x2b3452b8735204e 0x11e42988ab91586 0x19d40f7811112b2 0x43ca8d450d26)))) (q (q (q (w 0x280c1878a0c8e37 0x351433a86930e36 0xd3c510430f8322 0x3f94032836d03b2) (w 0x233443987bf112a 0x108c32288f5119e 0x23442988687049e 0x13bc384836c8c8b)) (q (w 0x1ec444b8dcb0f7e 0x21cc7f2806503b2 0x108c32288f50d66 0x23442988687049e) (w 0x7bc55c81050232 0x7a4000411987ce 0x4660c8830f0232 0x1942b5860901c5))) (q (q (w 0x6a407c88731136 0x35143498aa308a2 0x1a1c3ed84230222 0x2a84398837f0a62) (w 0x13fc3774065955a 0xf4441d81c881c7 0x1a1c55687311436 0x10ba032c0650002)) (q (w 0x93c5148ac3069e 0x64408c806481f3 0x2b7a032c1191542 0x1944ff41918896) (w 0x1e5456140658232 0x18dc22480648233 0x1a2c74840658eca 0x76633d876c8353)))))))) (q (q (q (q (q (q (q (w 0x7be3618c2d06d9 0x1992187c7e5106d 0x15ba277c7790e2e 0xe941e3463797da) (w 0x19161778c4c878f 0x374a38dc277055d 0x163465347578e82 0x1f6e1ae8fb28edb)) (q (w 0x3c923efc67b17cd 0x163480a483b8e72 0x22863998c5a90fb 0x1182455c7431c2d) (w 0x104466c44618d2a 0x241e1728d8a91c3 0x34ba179c53705e5 0x103473d494f8e6a))) (q (q (w 0x27ae343902693af 0xbf254cc7372035 0x1ce444442fd8e6e 0x2b9639a8cf09113) (w 0x404a3e2c7390f89 0x57418a4afd881e 0x2c463978d6c862b 0x6ba276c69f09d9)) (q (w 0x1cc443141af8e72 0x2c8e39a8ea490c7 0x3f23e3c1090f8d 0x1ce460340fd8cf6) (w 0x22a634b88a8965b 0x3ffa217c24f085d 0x8245a04b358e6a 0x90e2068242966f)))) (q (q (q (w 0x3afa206c679129d 0x19ec165494f8846 0x2d0639387488597 0x394a45dc7391175) (w 0xa8c5d84b4980ea 0x131c75a8c47111a 0x14c455c8a571697 0x2d7e340845108f2)) (q (w 0x2b0c4f8895b199a 0x2cba4adccdd0e7e 0x36a2597c9710b36 0x14c40a78aad0b42) (w 0x2cbe53e8b2f0b43 0x13b6666871109d9 0x28a4597847916be 0x2cbe2a38ac313e2))) (q (q (w 0x223e298888f098d 0x19466e895b165d 0xf9c1438a6e92b7 0xf9c50d4b2f92b6) (w 0x8641e1898696bf 0xe0c42787eb15f6 0x1e541e88aa304f6 0x2d7c66e8001029e)) (q (w 0x2d7e3ca8a6e95f7 0x2a8a5b1c79512c5 0x1e541ce4b798f2a 0x2cbc57d80010d56) (w 0x256c3be806512b6 0x43ca89e2873b 0x2b921cec95b073a 0xa8c447477d84e6))))) (q (q (q (q (w 0x2a82151c5311d6a 0x108c5a54afb8f2a 0x19d45bc845115f6 0x13b400085311a8a) (w 0x2cbe66e854708f2 0x17e434382a314b9 0x286c50e8c2b143e 0x151c2768cdd165e)) (q (w 0xa8e23c87310a62 0x2de413d888f15f5 0x42a384ed19ba 0x2792151c2a308f2) (w 0x226c5a384ed098e 0x14c42a385f915ae 0x33744f389e308f2 0xa8e4ad839d0546))) (q (q (w 0xa8a1ceca7500f1 0x25fc506488f9b1e 0x26da4adcaad0002 0x49e53e8971024e) (w 0xe7633a86b10739 0x2e3445d81271329 0x28341a7895b155a 0x41518531111e)) (q (w 0x148c37286f6824f 0x22ee1f38df6911f 0xa8a222c4450ca9 0x214a4bfc1271176) (w 0x8c42886b90d6e 0x14c41a78c3b200e 0xdfc46883d10e62 0x1e544ff814f0f2a)))) (q (q (q (w 0x18ba011c0010ed6 0x25fc011862f87ce 0x363a011c2a3024e 0x1684093c2a31176) (w 0x68c4b845a18046 0x1222d0ca7d0b42 0x31847e88c6d09e6 0xf0c4c3821918aa)) (q (w 0xa7c298876b1542 0xf441bf88d10e72 0x53c0008795154a 0x18bc7b187111b32) (w 0xa8c01181270b42 0x12670480788047 0x2b3412c867900f1 0xa8c01181278002))) (q (q (w 0x151c2768ab88b43 0x16862d0802308f2 0x18be11080710335 0x214e2768fbb1439) (w 0x3bb245dccdd1405 0x12400086790f2a 0x108c26388931196 0x2bea024c0010a62)) (q (w 0x42a3897f89da 0x8c2d0804908f2 0x49c55c40238546 0x49e7ae883c8093) (w 0xa8e53e86a51571 0x10ba2d0cb3f1531 0x388252ecba51046 0x8c55480010046)))))) (q (q (q (q (q (w 0x22a42848a768047 0x2d3a454cf971f2a 0x3fac30d4a778d42 0xfcc69281ca95f7) (w 0x2cbe72a86608397 0x1f8a5a5c2190329 0x8944a547c18f82 0x1e544ca4b8d843e)) (q (w 0x41e18b8f8216 0x1e125cec0010cb6 0x196a5cecb9d0786 0x2e3e1e18785171e) (w 0x1ce465f870918c5 0x2e740324bb1829e 0x2d8c4b84b9d8046 0x2ece0d18b9c96c7))) (q (q (w 0x29f456188f11571 0x91c66e8ccd0f2a 0xfec27a813d17aa 0x23c607d873f0002) (w 0x18241e981d71541 0x26a4398820b0fb6 0x29bc556898711ce 0x59c0b8816d11e2)) (q (w 0xfec1e184f5027a 0x8c07d800100ca 0x5b65ce873f1766 0x2ae44a783c31479) (w 0x151c66e84ed1586 0x5c61f389f114fa 0x253c18a8b110205 0x2a8c55089870d02)))) (q (q (q (w 0x151c66e84ed0786 0x29bc0c589590a62 0x286c00083d1154a 0x5b40b889e3155a) (w 0x8c5ce8bb300ca 0x18dc15b40658eca 0x40e39c860902b6 0x348a0b6c8490705)) (q (w 0x368a0b8c27b0d02 0x228c44f885119fe 0x82e295824083af 0x21a44ad81111881) (w 0x19400083fb1f76 0xb3c000865b0046 0x19476582418046 0x151c2768048859f))) (q (q (w 0xf4e167806514fa 0x214a1f3c39d0d19 0x169451080790cf2 0x1ab400085471a8a) (w 0xf9e032800107ce 0x2f944c6822d135d 0x19407d867900f2 0x25fc01181170002)) (q (w 0xf9c43187310a8e 0x308c5af8b790002 0xb3c00080650482 0x19e4500424187a6) (w 0x33c4fc84ed1176 0x151c1678241140a 0x2e3c011424180ca 0x29ba167c2410002))))) (q (q (q (q (w 0x40745c343d39c7a 0x6cc02e82611b62 0x272c04b8d6b16da 0x159c1ce83d30b36) (w 0x8c07d80650a8e 0x8e16780010482 0x3bb455086790235 0xcc1b38795154a)) (q (w 0xcc024854708f2 0x403282410a8e 0x8e3b2802308f2 0x12601183290001) (w 0x36bc4f2867713cd 0x278c33f8aa280bb 0x27c433f8ac280cb 0x1c4438f83928237))) (q (q (w 0x43c980488483 0x3e240d440018046 0x16c455c40238c62 0xb3e5ae8aa28093) (w 0x29ca0bec17d1161 0x2aba194c6830cee 0xca61948a710cfa 0x3c008800b0835)) (q (w 0xf4e0408414873b 0x322c19683510b55 0x2e24574882306e2 0x1f8c3f48323064e) (w 0x93c0cd8dfb0fca 0x2a8455280750d0e 0x2ab4398865713c6 0x1c141f5432793fe)))) (q (q (q (w 0x26a449d8987065b 0x844110821907cf 0x13d61278c7e8423 0x2a844ff85a580ea) (w 0x844193870b13c6 0x37bc1b8421194de 0x50e1a98143064f 0x23da2b9c5730329)) (q (w 0x346068837504aa 0x167a15acb890569 0x33cc3648d811d26 0x177c2f288148b57) (w 0x48c2a08b848b63 0x267c196892e8c6f 0x88c1098a0f18a2 0x1a3605e8b66865b))) (q (q (w 0x81c49d833f1351 0x1f4440c4705842e 0x23b421f8e348ecb 0x168c32686010de2) (w 0x18c4075868b0d92 0x3214018856481d7 0xd341cc46018886 0x18c434788588fa3)) (q (w 0x1a6e34d8d448fb7 0xaf47f582f104e1 0x177c2f2890c902b 0xc3618682de9093) (w 0xaea429cb290fd1 0x168c2b0802d1bc2 0x16bc7f58fa50d3a 0x5dc30d872106c6))))))) (q (q (q (q (q (q (w 0x2dfc1f78d3d0722 0x185a2d7c2910e86 0xbbc16f46ed8dda 0xdd412988f690d3) (w 0x292c2138b8091e3 0x7432148f784aa 0x2bc44508aac92b7 0x2f024bfc14f0fc6)) (q (w 0xeac1a046998d32 0x1a6639d8698935f 0x10fc00780110829 0xa5c1f54b298886) (w 0x12442108b9e96bb 0x14fc0e64b5f8926 0x130a0e6c5e90ece 0x88479444c38dc6))) (q (q (w 0xe2e0a7838a8443 0x2db63d4815914a5 0x2f825c0c5392011 0x239a13ac3dd04ea) (w 0x3a5c3c121025e 0x360a5c7c4d90a06 0x32d425e4b9d82ba 0x1de455086c3049e)) (q (w 0x3ec65b4b9f9cce 0x19025d9c0bd11ea 0x1b0c3648aa1049e 0x2f2e07d8564976f) (w 0x12f25e9c3e905f5 0x2e247f34be5869e 0x102c18984ae97cf 0x157c02c8f4097d3)))) (q (q (q (w 0x223c4244bed8366 0x1645f6829d17e3 0x15a20c4c1b30312 0x2dc05c818901f6) (w 0x213c3fa880103e2 0xf7c0ad838d1096 0x2b142b38a25069e 0x9cc41a89b317ee)) (q (w 0x8ec4a283bd1322 0x25c35782c317d2 0x25c1618c13068e 0x25644f686af068e) (w 0x13ba05bca3f12da 0x12bc5f886c90776 0x62635083ab0682 0x298467a81210abd))) (q (q (w 0x10147384bed921e 0x243c5f68bf1895e 0x33ea5f6c4fb200a 0x102625787770812) (w 0x10e43508f091ded 0xd643aa4bf78d92 0x39944fc8f5306b3 0x177c29f855c97f3)) (q (w 0x23f647e8f44980f 0x652609c27b099d 0x53c1a7827b0f82 0x1f945c48ec28f83) (w 0x53c60bc195182b 0x10ba615c109184f 0x208c67f8fe70226 0xd3c425884d1712))))) (q (q (q (q (w 0x210c4118228985b 0x1e9c0898a4b0f6a 0x18b46168b9d1076 0x9ec1a7824f0cf6) (w 0x26442978b849497 0x3d1261dc56f01f6 0x133c47d856d0cb2 0x196641e8b8915d2)) (q (w 0xd3c33f827b1d81 0x1ddc74c86289883 0x30ec0ca4c478b86 0x213c3f18beb067a) (w 0x56c10990071f3a 0x311c2288b329877 0x212405b86e514f2 0x2de55f85f90b86))) (q (q (w 0x15bc2978d891745 0x56c583884f17d6 0x2e8e04b8bba9667 0x2fac38089190f11) (w 0x29e4228856d1646 0x1c0636b83171746 0x14fc2e081cf0abd 0xa2c5d741cf8ece)) (q (w 0x157c09081a514c2 0x1b9418f4c4d9d8e 0xe340f882730166 0x228c48688511006) (w 0x14bc3bc856f0d9e 0x2dc0e78c4d0e32 0xfec1b3829f0816 0x30ec4b6815b069e)))) (q (q (q (w 0x12bc1dd85f907be 0x264410683ab0682 0x2ad2626c9b3077a 0x30b453c8c558312) (w 0x27b454c87bb18b7 0xd9c1de8991189a 0x56c1ef8abf0bf2 0x30b44c84c4d9366)) (q (w 0x14bc0c48f31156a 0x2a643dd810314f2 0xf7c1b389ed04f6 0x4841e94c6182b6) (w 0x1574763855f175e 0x2cf43bd870c87a7 0x399c55a862d0cf2 0x2fac1e987190a5e))) (q (q (w 0x2e8c53c84510ada 0x12bc6268313016e 0xd3c1fd83670776 0xa7c0ad85670c26) (w 0xd1c1de8991041a 0x30ec4b68abf18c2 0x2e0c56985f907be 0x42476243d39366)) (q (w 0xd3c0a7870d8436 0x1eec62d83888ef7 0x27b413d834f06ce 0x1bd42808200967b) (w 0x21243bb86e5018e 0x7e42de81d29877 0x48420a80c50402 0x3162ae8ec70abe)))))) (q (q (q (q (q (w 0x7f40fc850f0c21 0x30ec062853f01ee 0x8cc41a8b3d027a 0xb9c1a0877b12da) (w 0xeec1d584af1322 0x17e45c18567077a 0x7f655f83d315a6 0x2ebc53c805f19a1)) (q (w 0x8f40c3810910ae 0x26cc1b3856712da 0x15921e9c13d1322 0x243c05b82bb006a) (w 0xf4c0c5819f033a 0x216c1448b99027a 0x12bc55f83fb053e 0xeac1a083bb07d2))) (q (q (w 0x26cc1de8991041a 0x2ba4580836e816f 0xf4e3f287e31712 0x143e0a481091f46) (w 0x1df453c45bd92da 0x148c45a8675063e 0x102462386f10a0a 0x12bc42487770dca)) (q (w 0x15b2308c3ab0682 0x21c444f8ae501b6 0x147c248877d90ee 0x29e4228868100e6) (w 0x8ec4a2861117da 0x2dc4f685bd09f6 0xeec4c883e9041a 0x26cc55f85f9077a)))) (q (q (q (w 0x29e47f38c54816f 0x2e245748cc31602 0x4247d187e50fc6 0x25b40a4836713da) (w 0x2de05b8ad2921f 0x3e947f586e91605 0x18440fa861b063e 0x216c1448b99040a)) (q (w 0xeac1a084af07de 0xf4e1e981948c23 0x66c4a2805f1b81 0x2ad405e87e5106e) (w 0x186e4f683670312 0x66c3f28b8911a9 0x1ba610d810900ea 0x2f4187c30f1289))) (q (q (w 0x62430d8ab5046a 0xf4c0a686e914f2 0xd9c4b681090436 0xef44c88ac514be) (w 0x12bc17b83ab0682 0x8cc27d418993da 0x186c30881888c37 0x2afc0fe8a25016e)) (q (w 0x311a05bcad30bf2 0x2c1c599884f117a 0x19ca0fec5f907be 0x8ec38f80550a16) (w 0xa5c27d8f7d063e 0x7f4512874307d2 0x2e0c4d9820d0b7a 0x26441dd8ad30bf2))))) (q (q (q (q (w 0x1b8c1d58341077a 0x1dec5124055895e 0x159c41a85af12da 0x142e3f5883683fb) (w 0xdd46838845128a 0x2ad4512824f052e 0x25b4075877b0212 0x27b437183670ace)) (q (w 0x74c0ff40eb83fa 0x31c37a81650a02 0x177c42487771876 0x38e429f80c482cb) (w 0x1a5480286f718e6 0x1a2c01141d38dc6 0x171c5af40238d92 0x12443148427089a))) (q (q (w 0x1a1c039851f0f92 0x31407b81f883ff 0xc7c1398389027a 0x251410e81fe81ef) (w 0x22f45c080f70182 0x21145788ae910ee 0x2ad425e883d1086 0x5940e98a790046)) (q (w 0x8cc30d8a25069e 0xb9c0fe89ed01d6 0x26441a086e300aa 0xef41dd83ab095e) (w 0x2b1452f8b8306ce 0x204a02acad30bf2 0x238c3d382d30226 0x1c0c3c483090dba)))) (q (q (q (w 0x15b42b784f70086 0x20045f5891b03e2 0x21440dc81bb1712 0x2c1c790884b109e) (w 0x10e1a783df02b6 0xf4a02ac055016d 0x3ae0a480b78212 0x1bc445c867511f9)) (q (w 0x1ddc63d86e5188e 0x106207bc5df0bca 0x157c2b28541172a 0x3ec1238bc901ee) (w 0x56c32c836f06da 0x159c220837f069e 0x1c841c840f7936e 0xaec6f085610e26))) (q (q (w 0x2e640b3819f033a 0x216c1f48289041e 0x3ac4b880f71452 0xeec2578995041a) (w 0x26dc2b38441077a 0x56c60940f7868e 0x311c3728c7a82cb 0x36220b3c5df0bca)) (q (w 0x2c042b7836f0a5e 0x235467a8d88833b 0x67409e815917e2 0xbdc10684fb02ce) (w 0xeac25789950682 0x1efc5338acd077a 0x240c45e8ae9120a 0x1d2447c81651452))))))))) (q (q (q (q (q (q (q (q (w 0x2b0c07b89f10236 0x1e442b38441136e 0x1bc4364881481ef 0x2f2a0acc6970026) (w 0x22f41ba841d02ce 0x240c12788f50f7e 0x1d246f2890511f6 0x5644f88b0b0046)) (q (w 0x26541a086e3041a 0xef41dd83ab095e 0x26dc2b3844106ce 0x3faa07bc0f70f22) (w 0x5dc7d788b10cea 0x2dfc1448b99027a 0x42410d8c2b1452 0xeec257899505ce))) (q (q (w 0x20d41a38971077a 0x4240a688d4833f 0x7f625e8de483a7 0x28a438c834f1cce) (w 0x25c4119861b018a 0x2b340ce813d03a6 0xeac0cf89f114ce 0xeec17383bd132a)) (q (w 0x1e4425782f701ee 0x23e457489050f7e 0x252429286f4818b 0x59c63d821d0dca) (w 0x3142ef85e50eee 0xd041de8995095e 0x240c45e87910756 0x29f42288ac6818b)))) (q (q (q (w 0x1bd429285231292 0x17943bb8c7b0dca 0x74c7d741678bbe 0x1d2448287bf0212) (w 0x2ae43648b02833b 0xd3c76184bd01f6 0x6744b8861b1452 0x31430f862102ce)) (q (w 0x241448187bf10f2 0x2b34561811b0e92 0x3dc0cf89f114ce 0xeac1a083bd132a) (w 0x59e3c884af05ee 0xd3c4b8861b1451 0x1efc310836d033a 0x379448280c5049e))) (q (q (w 0x59c58580230e92 0xef4257899505ee 0x27c45338acd06ce 0x1543c880f7033e) (w 0x37cc71140559706 0x213a02ac055018b 0x3de0ad900713a2 0x1f020b3cd091449)) (q (w 0x27720e9c1090436 0x56c2b6816508a2 0x101474e420f95d2 0x29f40d082d395ca) (w 0x28a408d859709f6 0x2b0c4f889b702ca 0x20e20b2c5670882 0x1fb40b28971067a))))) (q (q (q (q (w 0x46c3a4890511f2 0x34347a24165936e 0xfa47c644f782b6 0x13dc514885b0512) (w 0x19f422883bb095e 0x159c220859714fa 0x3ac4ca44f7936e 0x13dc4b88213077a)) (q (w 0x159c22089b702ca 0x23aa0b2cac31706 0x17dc24586df0452 0x1f1457283070c3e) (w 0x114413d82fd1532 0x165c30d8a7d1452 0x8a65d28ae914ce 0x265417b821b0339))) (q (q (w 0x299c56683bd095e 0x21e41148971060f 0x23e44818851104e 0x27c408d8749120a) (w 0x1545618165033e 0x14ea08dc7911706 0x2ecc514813d0e26 0x311c1a6834f1602)) (q (w 0x3794371820d097a 0x8c25789950682 0xd9c1de83bb0756 0x27c44db85670882) (w 0x1efc57488bd0f22 0x241447d88f91206 0x165c53e86891e6e 0xc1a0b2c79113e2)))) (q (q (q (w 0x8a64b889f11616 0x46c5c1805502ca 0x1b8c0ac41658f22 0xd1c1dd83ab095e) (w 0x59608d836702ca 0x1efc1b3802303f9 0x28a479b834f120a 0x27c42cb861b14fa)) (q (w 0x46c0b2819f0452 0x46e5c180550f22 0x1cc24882d310e1 0x8ec0d089450a3e) (w 0x1144340816709f6 0x32920b2c001163e 0x17e44f68165121e 0x56c6018b0682cb))) (q (q (w 0x3e3c42d416787be 0x109c0348024833f 0x29412980bb0226 0x12d451687d30f62) (w 0x2a22012c1bd0372 0x2f3a012c0250a32 0x1b640128ab50d92 0x2b1452f87011982)) (q (w 0x33fc43b8ae905ee 0x7b45f58919113e 0x15b4451880303e2 0x264410685f908a2) (w 0x1bc2012c347077a 0x6ac364840b0636 0x19d433c8a07156a 0xe341398281004a)))))) (q (q (q (q (q (w 0x56c2b688a310a2 0x67c512834f07be 0xd1c2fc83ab095e 0x5940008b1f08a2) (w 0xef405b8990804b 0x26cc4b682130292 0x26cc2fc802500d3 0xfb40d082fa804b)) (q (w 0x27b40218a2509f6 0xd04371820d02b2 0xeec1d584af1322 0x2b1452f8367077a) (w 0x10a052cabf0bf2 0x26ca021c5f9041a 0x2e0c5698025014a 0x9656985f900d2))) (q (q (w 0x1a617383410815 0x8cc052c3bb0756 0x34f20b2c0250227 0x62414486af15f6) (w 0x26441a0877b144a 0x25b41de83ab095e 0x17e401281650b46 0x1542b3811b15a6)) (q (w 0x12f4572883c804b 0x15633c834f04f6 0x1bda012c0250189 0x94023411b8932) (w 0x2ba47cd41658f22 0x1d2448288f910a2 0x59406241898e56 0x6e60a7875e82cb)))) (q (q (q (w 0x157c2d186af0235 0xdec15e411b8ac6 0xb5416b83f883fb 0x28241db80c48453) (w 0x12f2012c02502ca 0x1dec4a84165907a 0x1dec4a642d392ee 0x1dec4b342d792e6)) (q (w 0x592183c98b05f7 0x9ec0a78989099e 0x5961a782d30ef6 0x1de47638e010ab9) (w 0x16be228816689ef 0x16f64f8899913ba 0x15441e820f1345 0x279a02ac34f097a))) (q (q (w 0x26b44c58abb0086 0x29c22e3c7251f9e 0x15455c89ab0b5e 0x159c22085c70b7a) (w 0x24b428987b880ab 0x1b9411d8409188e 0x12bc10684510816 0x287c4ea8a150682)) (q (w 0x1544ce86d30f5a 0x62c4ac83fb0756 0x16be2b384410cea 0x230407d87fb0ad1) (w 0x14946238561125a 0x347417b831b088e 0x101420184af1a76 0x170c0c589590eee))))) (q (q (q (q (w 0x23b436984eb1442 0x399438784f70bca 0x3cc45bb897b041a 0x26742cc8f110e26) (w 0x159c22085af00aa 0x2ddc679818b12b2 0x179479888ed0eaa 0x3c44387871309ee)) (q (w 0x2a6202ac5991cca 0x44c02a4403985a 0xada02acf1105a2 0x25c44a58965185a) (w 0xb4c16b816504f6 0x159c22083bd060e 0x3de1ef80f682cb 0x209c3df861d1fcd))) (q (q (w 0x93c07e8865119e 0x3f613d834f0cf6 0x1eb215bc73b02c9 0x5241098307816e) (w 0x1cfc15b899d12aa 0xade2b3844107f6 0x112c2b4c8ef0c2d 0x2ba4267856d04e6)) (q (w 0x2ac402145af82b6 0x20f425e8ab91312 0xb5c32b86930b5e 0x11041de816505a6) (w 0x23441a787390ace 0x20fc7f3404386fe 0xb5e0848fa302cb 0x2ba44f38cc313b9)))) (q (q (q (w 0x3e8c3f18cdd1ec2 0x26644bb89510292 0x1c2c5ed45af93e2 0x1efc57484bd0b7b) (w 0x3d922e3c8cf118e 0x18461c8839304e6 0x17947cc85250811 0x1b0c3088fed0bbe)) (q (w 0x93c20285c710ca 0x8f44ae845109f6 0x25944aa84fb1ec2 0x171e2b3844112e2) (w 0x1f8c16b8ae91601 0x26dc16bc33d0292 0x39944c0433d932a 0x3f9a30ecfb705ae))) (q (q (w 0x1f8c5c48ae90b7a 0x114403a819b0fca 0x42410d8f611346 0x110419e861d12e6) (w 0x3d8453845bd8ace 0x171c2de89ab1f6e 0x16f615b80430b5e 0x262a03bc07712a9)) (q (w 0xb5e66e89ad05ae 0xb5c2e3ccdd155d 0x11042d785bd00ee 0xef402182b70ace) (w 0x1ea2021c0550892 0xf5c416883300ce 0x20ec5ce827505ca 0x30b407e8be1055a))))))) (q (q (q (q (q (q (w 0x9ec80582ab0cf6 0xdfc468834f0e72 0x25942598067849e 0xfec4b489711296) (w 0xab4035842e8557 0x402c127867b19fe 0x74c1c48989109a 0x53c1a7873904f6)) (q (w 0x86c6f78fe6856f 0x2abc4c582d78212 0xaac0a782b719ba 0xaae1de834f05a6) (w 0x114415bc8530335 0x279c33a80710a3e 0x33743a7892913ba 0x86c39f833f1b0a))) (q (q (w 0x25dc4ea89510212 0x21ec3df84bc85a7 0x1844248834d05cb 0x21d4590851f08a2) (w 0xcfc5bb8d851246 0x17e433d873f07de 0x44b8896512aa 0x399450a44b38e8e)) (q (w 0xc1c17b814d0dd2 0x288446883fb095e 0xc1e10d8a290bf2 0x66a2d7c73f12f6) (w 0x211419f87eb19ca 0x4246c2830706ea 0x1242183c24f0436 0x24941a6851f05ca)))) (q (q (q (w 0xcfc22880750c22 0x25ec4c085f907de 0x16bc6c28307132a 0x214a172c2d30cf6) (w 0x19d428f883708a2 0x1d3c49e8ce514e2 0x42439f833f1b0a 0x12cc1728989143a)) (q (w 0x38aa172c2ab05a6 0xbe441943078e7e 0x204c15681ff06a2 0x208c43b88c11fce) (w 0x1f943f487ed1712 0x1d40cd8dfb05f3 0x288450a85f90d0e 0x4240a188d11452))) (q (q (w 0x7fa1a8c24f0436 0x1fa43f688771182 0x2aec539819b0bf2 0x339449f8a591586) (w 0x50c1a8833f19ba 0x1dc1fd81090436 0x33744c54077849e 0x7fc03b85c683ff)) (q (w 0xb4c17283071b0a 0x15402183bd0556 0x398c24840438892 0x2c5402f84af0eee) (w 0x56c438899b0466 0x13dc7d88ae5027a 0x19e422889f304f6 0x2ddc45d870f0e26))))) (q (q (q (q (w 0x16647888bf91cca 0x28342fc8a01004a 0x4740de8fde80ab 0x200c0c981ed01ca) (w 0x1b6421084270fda 0x2bbc451827d0f02 0x1d46618fb11646 0x27e4527862d0cf6)) (q (w 0x84c66e8e651176 0x281401280010292 0x1de50685f913ee 0xef4257831d004d) (w 0xd2c29583430dee 0x1c4c4958b5b046a 0x1f8c3558d850ebe 0x1eec2678b1913f2))) (q (q (w 0x53c3a3800104f6 0x133c1398568804f 0x2b7c0cc844b0fc6 0x27e44bc80750436) (w 0x280c3498699077a 0x3772013c14f004e 0x19ec495851f0efa 0xfbc19f89f9149e)) (q (w 0x27cc66e8e651176 0x254c03b899b004e 0x280450685f900aa 0x94224804313a6) (w 0x10e62789f0804f 0x15655c8795146d 0x2fba03bc1191471 0x23a442e8da71b3a)))) (q (q (q (w 0x1eac26986df11c6 0x23643ef86711aba 0x9ec1a78bc5119e 0x47607e867b049e) (w 0x25f42f4812b1605 0x1b0c08e879500ce 0xfdc3b580fd0d66 0x7b6012859916ee)) (q (w 0x15434f82d10e99 0x1664679807703da 0x7b60138043004a 0x17e44ab89cf145d) (w 0x112402a41ff8f2a 0x1dc13d81ff023a 0x943b58cdd1cca 0x4760f680270086))) (q (q (w 0x26dc4b88fb714f9 0x255c7db8a2e83ff 0xaae0ff8795133e 0x42437483231bf5) (w 0x2b7c0a6867b049e 0xb4e03a822508a2 0xe641a681ef1fd9 0x34c464e8c8a83df)) (q (w 0xfac1fa81ee85cb 0xb4c09e89950bd2 0x19ec316824f15be 0x11441128a67159a) (w 0xb4e03a82e504e6 0x1f7c43284211b2d 0x21cc4138add0562 0x17dc2f98ddd10f6)))))) (q (q (q (q (q (w 0x114403a82d30c3e 0x290c533897114fa 0xaac33d824f0ed6 0xb4e012873f1b0a) (w 0xc1e5c48add11ed 0x28ac51d86e912f9 0x1d4172827704fa 0x227c43b8ddc8647)) (q (w 0x4f456f856d0c4e 0x17a41f583f503de 0x1d417282730646 0x17e44ab8a2f08a2) (w 0x361415582d30f2a 0x18b412780250e7e 0x18640cc41ef8cf6 0x265411280750212))) (q (q (w 0xaae521897114fa 0x255c4be8c51016d 0x4f415587950bf2 0x9a4003829b0732) (w 0x91c7fd82ef078e 0x155c32686550e3e 0x1b2434f85e90e9a 0x195c0f780551b02)) (q (w 0xfdc39f8d850086 0x9c0f68025023a 0xfac5ae84c2816f 0x11044db833d15c2) (w 0x18640cd41ef8ace 0x662169c1090557 0x1c7409e8bb30fca 0x2d7416a88ab113a)))) (q (q (q (w 0xb4c4ca85e907d6 0x894343807503de 0x93c521897114fa 0x37ec0a182f883df) (w 0x1a1c12781090336 0x64430b42f980ea 0x2d7416a86e30702 0x1d417c897d07d6)) (q (w 0x28ac4ab8a2f065a 0x7bc3ca85f91476 0x1dc34985ab00aa 0xfdc39f8d85016e) (w 0x942b381ed023a 0x27d205bc0270086 0x9c05b811d83d2 0xd3c0a78f12804f))) (q (q (w 0x2de514897114fa 0xf741eb857106d9 0x5740aa885117c2 0x2b947d888d9107a) (w 0x25a459086791a62 0x39fc1a785f90002 0x308c74781e50e8e 0x6467a985991f76)) (q (w 0x3ec43f18ecf1301 0x24b20f6c14f099e 0xe2c0cd823500e2 0x2b947d881090fc6) (w 0x7b450a897b0cf2 0x3eec05b85f90322 0xef47a985991cca 0xd1c5f4820504e6))))) (q (q (q (q (w 0x2ae47d489648323 0x9cc0c88a1d14e2 0xd1c7328fbb099a 0x6467a985990d5a) (w 0x1b2475385570c99 0x424267860483db 0x2b0c4c5814f0bf2 0x308c0c881c512ce)) (q (w 0x81413983bd0b32 0x1c440f684cd17d2 0xd1c3568f631ea6 0x17e40a78fb08323) (w 0x27cc45d89f912a6 0x9cc0c88a01141a 0x166438881ed099a 0xd1c7328f531ec6))) (q (q (w 0x3d4a0c8cfbb0d5a 0xf2c35f41c58b32 0x1efc8038ed11372 0x228c03688510fda) (w 0x8941a7856d15be 0x3b420f7c451029e 0x34608480d1107e 0x35a17ccc430921)) (q (w 0x2524138822f0182 0xbe402f8071057e 0x26541f582d50666 0x7bc30f844101a2) (w 0x1144139828104fe 0x159c53e80b70cf2 0x2b3402a81e50d5a 0x25c40a78a43044a)))) (q (q (q (w 0x3eec0c883f7038a 0xf4a05bc025004e 0x2652068cb8501f6 0x53c11280d10ef6) (w 0x4245c58ed081a3 0x223c63d40d7869e 0x26541f581cd0666 0x3442f8844101ae)) (q (w 0x16546c2871316b6 0x290c4b8814f016e 0x3eec1fb86ad0ace 0x940138191038a) (w 0x228c3c08d20816f 0x19e422889111646 0x3460a785f90c5a 0xafa06bc77b12f9))) (q (q (w 0x221c138828b010a 0x18dc76382d50666 0x1c4c06b85e907d6 0x34458d8a2f0e9a) (w 0x15405b879512ae 0xfdc35687470002 0x9c0e28fbb0322 0xc0c6184055804a)) (q (w 0x1be44ca85290a06 0x3b441a481090de2 0x228c03887ed1292 0x894364856d15be) (w 0x2ca406940b7829e 0x26542f4828f039a 0x2dc2f884410ef6 0x361205bc56708a2)))))))) (q (q (q (q (q (w 0x29f2068c4390382 0x2de5218971016e 0x35e4be8c511d9d 0x399c06987671651) (w 0x35c2f4828f01a7 0x114448888a30fda 0x1e544ab8a2f029e 0x15436480d1016e)) (q (w 0x3eec0c883f70d5a 0x1560128027038a 0x64402a8cdd00ed 0x64408e8025004e) (w 0x2cba013c025004e 0x15663183890e0e 0x252203bc5951685 0xd6205bc2c3068a))) (q (q (w 0x4764b880d78b32 0x1eec0c8c61f05f1 0x7060a7845100ea 0x7be0cc8e4918a5) (w 0x9fe5d8870b00a9 0x7060e08e6514f9 0x2ae453e86c901a1 0x70433a867b0d02)) (q (w 0xf0c4ca821b004a 0x3f3c66d40d1804e 0x9406881c19586 0x6460c88ade81a3) (w 0x4f41cb83c107e5 0x265410d81ff0322 0x2b0c22886750786 0x1d40138d450d26)))) (q (q (q (w 0x28a439f8d8514fa 0x4744f8802501a2 0x2184012802701ae 0x9fa068c027004a) (w 0x25241a482c304e6 0x19e40c8805f00e2 0x2ae40a784510436 0x2b0c53e899512e2)) (q (w 0x6fa08ec6ad1b1e 0x7b41db811d0f2a 0x3d4c7b18e8f0e22 0xf0c3568fbb038a) (w 0x34401380771846 0x9e5568025804a 0x1efc5d98719173d 0x1d2447d8add120a))) (q (q (w 0xdb459f89da81a3 0x286c173834f1352 0xd041dd84fb0816 0x1cc4068411d8756) (w 0x944028aa113c6 0x24144138c8a81a3 0x24ec79b827300e6 0x14142928a6f063e)) (q (w 0x1b9420284090a46 0xeac257811d0682 0x17947ed824f0e62 0x278c55080d10bbe) (w 0x9c01289ff1552 0x476304850e81a3 0x1aea0c8cefd06e9 0x29bc49d845100e6))))) (q (q (q (q (w 0x1bd428985230a4a 0x177c2f28fdb0dca 0x286c09e853a837f 0x1144304820f0ada) (w 0xa9a0f6cae914de 0xb9c2058205033a 0x1d2447c81ed1352 0x3fb4277870f0d42)) (q (w 0x294436487311cce 0xeec4ff89e3154a 0x19455183ab0682 0x6fc25782f70046) (w 0x12bc1a08aa300ca 0x278c39883ab0046 0x2aa436483bd130e 0x6fe28686f4833b))) (q (q (w 0xeac257834119f5 0x9c0ce80d083db 0x3b845f040d1804a 0x941ad8aa8833b) (w 0x9ec69840d181a2 0x2aa44078aac841f 0x622068c0d1004a 0x626304815b07be)) (q (w 0x403a140c5251275 0x67c3418a1b07be 0x20d44d480011672 0xa241f48398833f) (w 0x276c2b78a1b027a 0x233c463885115d2 0x2a8c167862d0c7e 0x10747ed86e502b2)))) (q (q (w 0x1c8429786c30d9e 0x2c0c2b281cf0e26 0x2a84395819f0abe 0xb541de89ff068e) (w 0x18242b3861305b6 0x67e41a89a9155a 0x2e1c09782711791 0x12bc16a8347033e)) (w 0xc5c21d8c8c833f 0x46c2d1849d0936 0x46e16a855f0ac6 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16979255381),(1,66527433515093),(2,1805979735667294212),(4,959372835650085017),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,1040433780048076967),(16,14905446628856175190060),(17,1139537714687148200),(18,139102515896407),(19,139102516133975),(25,9187509989583680348329),(27,711654512695975969),(33,105564391350312),(35,139101173956660),(36,1035953267077488745),(37,128450951049373550557331463),(42,2393581855892118372950695221706774),(46,1035953269896061033),(50,1035920281392980064),(51,21103644623549703239168210948208271389),(52,869296994207924383),(59,136903493492905),(60,6235476935654773530689),(61,7969714099905612619911),(63,62871559003799854343397511),(68,62871559003799854209179781),(73,869264000939163672),(82,139101174235295),(84,1044962121036144816),(85,983009019136208714960300400665),(87,138552827191382),(90,389300641935207681905832873525591345864708),(91,70124818742060549638438928),(94,1878056573507805204),(95,14647012062339038109700),(98,16644571233),(101,131407076245678),(103,6235476935654773530676),(104,1139547059462144087),(105,9335083946572275892393),(107,1121513417351692441),(109,104465885880343),(113,1071986469257208007),(114,86441664369572614550757395),(116,12544200348019135275027),(117,28412966733120985584869401),(119,896324638145159302),(123,38386604753960420403027993),(124,7261835568130504767088946007318532),(126,3984960646211910934569),(128,93096623194273017586163732),(129,4685864852973475381279),(131,10330320812410021150725),(137,139101174227097),(138,129757876101316),(140,126450683093057),(141,2765602778694540012595407608498154895999959188),(142,4685864837028946092057),(147,93393873465262491872837670),(157,954862087519248519),(160,8412530502476195242009),(161,26296092093637178211598355),(172,626469599487903020087214702761),(175,1024121),(177,212945636025492529259076435972),(178,10367525062127546343444),(179,38386863152501987872251935),(181,389329884951174371177438964367626783047694),(182,257510268550889640517135679496),(184,255041945254959779763485745174),(190,6752224486341374673022),(194,9297978721614351212598),(195,963857191877664901),(196,4686017987457581506591),(199,8523817067),(200,196266382622740),(206,36574359943352377787457574),(207,344403642784527128724728311952520633909335),(209,16711753881),(212,129757876101284),(215,4685864854622742921247),(220,84628386433217748785111057),(223,1062972121566273712),(224,16711139430),(225,1139538263033880752),(226,136903493230745),(228,16710942816),(229,549700692145356836058130727057),(230,9335052420825128099997),(233,2393579378198651005213107135160345),(235,849262534098836176721727119398),(236,31133566480215799031472148),(242,16711491651),(244,98962556592180),(246,1139540462057152705),(247,2109531547609123647395826059362312),(249,589390163395085311909547851674508983418886),(253,999917878961578119),(254,8560104498502152011925),(255,495223773892404596404162060329),(261,7416379340485500854417),(263,108202661339699891323461673),(264,23112570686736085724985782029031968295136566386708),(272,10330505479785952755729),(275,250091696365813768841123405844),(276,105015575683230),(287,626467786025566774630070681732),(288,124807321936022),(289,38091802680887655526896382525813450387540240646150),(290,1040449724912705683),(296,107598235323386772274356229),(299,977398225181523992),(300,136900540088422),(314,93696437024583479422476329),(319,2393581855892118372950694416293910),(320,114912857423888),(321,10846928735012546469894),(322,10847144907794660253702),(323,16711753911),(327,1139536613699035293),(332,609136625549358428175966994566),(336,12581116329975435395089),(337,1121524408776425544),(338,9335097463419545591984),(339,869283245211238424),(341,1955517018993661739016),(346,126034501659974902867107860),(347,257515709381291294091886362632),(355,869283249305419806),(357,93997782959226897801060393),(359,1035953266741813344),(360,9335174033409303806120),(361,1955517018993930215432),(363,250093206342352544623625445398),(364,7969952812676565639318),(366,1387137824704405529),(367,12483674284),(369,3800421137435417001991),(370,255046176679795866753950859272),(371,106115691282591),(372,37480722203628425615786021),(377,12618104421206980812825),(380,257515709381291294091886379016),(381,569498361015992970395286675485),(382,108202919607636518030991401),(383,106114684543133),(387,126034354072496121145622533),(389,129757942767783),(390,105015844151468),(391,1030041071399455274237604077588),(394,31435871731117794429165575),(402,14610298719827592028177),(403,16020111946448387969302548),(404,1035953272043544681),(408,1062977070844739758),(412,7674633752569565028488),(415,1139516820879040657),(416,12953534641),(429,12885893216),(431,9298230997419579277484),(436,819723306197762076),(437,227796987340456418969676578828),(449,1396149973036613654),(453,819741999438700567),(455,104465886920854),(461,869295345208918175),(462,124809201172684),(463,8191210140077751648279),(464,238047958835220),(465,15237560078127449128986),(468,12953436317),(470,106115020087441),(472,8560320698774204096645),(479,1139538264443338916),(486,16912425056),(487,1643850149081956356),(489,28412966733120985182158868),(496,136904567234713),(497,92367097700392),(498,76169742915970285777748092),(499,76473081310598859493441552),(500,106115691372716),(501,16979968157),(510,74357498236005667501695111),(511,12953493678),(512,544992185599828041),(513,31133566376633007601950749),(516,9335047911177784402081),(518,13208364209366677250121),(521,50478740939424735659728916),(522,108311694327940),(523,109411205955716),(524,116008275722372),(525,124804368744580),(533,139101173710876),(534,702614322790277145),(535,7261835529744121302002566739337220),(536,869295345141801113),(537,11953940565911115702276),(544,117658348167263),(546,584377824689800799288105926788),(547,1026932878649892996),(548,1139547610291798184),(555,1026919682362613909),(557,106111328813108),(558,15348127970173423058976),(560,1108012517094449353),(566,8191327264457945718919),(568,981897982156275784),(569,1035941177416278150),(570,1035945575462789254),(571,1035945575865442438),(575,869295345208918173),(598,106115154485408),(599,16980123822),(602,15053020595190753755202),(604,112709740839044),(606,1387164214124494889),(607,113809252466820),(610,120406322233476),(611,12544240880419607224340),(612,16980025518),(614,626467785988524658898586902694),(615,15237433991081509568534),(628,12214804599),(630,1139547610292060360),(634,250079908047615781915729231880),(635,626473226154834541713504747720),(636,564566552341255224669725327508),(637,139101174423712),(645,15827743286948316479505),(653,139098758037568),(654,819707914578239511),(669,9076667379610442629270),(674,12618036865012607426579),(680,1121523858953519201),(694,1540282755446259734),(697,28412966809682178847457300),(698,128150822743997068924469279),(699,125351037247553),(703,999917878962077846),(706,7969952822025367494789),(720,11400551742402673942569),(722,250085952787434856848778534932),(723,106115154313373),(724,12986944727088527310875),(726,8043748802220925706372),(728,9335047913926496157736),(735,968389931113570457),(749,106113543676049),(750,990910129817329812),(758,1004424227167240348),(762,119688342092277903713206338),(768,70126147164368727669645445),(769,1139548159443722414),(771,981897982156251301),(773,9187302802008508194966),(776,4989943235028163120981304092057673),(779,1071984270166769830),(781,1139516820879040665),(786,1032496398927426845150341120055),(791,10330505479785952739345),(793,15436906723),(795,1139529467276009619),(796,574473093752453557095543177385),(797,9150287688079015387221),(798,626467785988524658898586902567),(802,1139538264443338925),(809,9335083949871347564708),(813,83569393803288),(817,16912466041),(818,71335183677961894102401192),(821,9076843046387410395302),(822,9187442435588128841880),(838,30527332484806378459922440),(844,136904701550793),(845,136904701305001),(862,1328598175166021636),(864,2150098843603716468584700197396484),(867,1639378441399271468),(874,1135037413527748780),(877,314470321470415540720478142508),(878,1648378493358686254),(879,1648386740299874350),(883,131407076188334),(886,8560329696627408642214),(893,1135023662853529684),(898,76471679358049257768853529),(902,3578907068569640706070),(909,89464348038147043567673352),(937,136904567349449),(939,1071983720276877513),(941,1076487319165960318),(942,15348159483824466067464),(944,76473265998789109008048296),(945,1040440377856123049),(946,2416911),(950,999917329071923353),(951,2535558723118196651330077731618838),(952,702645113209921557),(957,3579060193707361017881),(962,702645111196655637),(963,1107986125795016852),(972,8456740985),(977,1751936540138848260),(978,31133566511758590756855830),(979,1769950938648330244),(980,1787965337157812228),(983,1823994134176776196),(985,2150158270771006118234128973406212),(986,257522057164172478927826354196),(987,10367822327739895283720),(989,31133308234815862091358230),(990,3514653),(991,3547445),(993,869283245211238428),(995,36573843357952170841579545),(996,99135754568056224505733137),(998,292182262238226981049451331604),(999,59488916131983744046693912907222417414),(1000,9076653868810755031091),(1002,3547409),(1003,14352044320389790793794),(1004,14499618272979467206722),(1005,1040457422299799716),(1006,108203214755541699262603271),(1007,13134545706772720951337),(1011,125909249401001),(1013,3514649),(1014,3547417),(1017,58336611337101117405700117),(1018,3416349),(1020,689132665060360244),(1021,3547421),(1022,3383583),(1023,1108016912255041711),(1024,3514655),(1025,3547423),(1028,69519950026403262925840521),(1029,28318010464902690997973752619012672195767316824068),(1030,8560320680630919962784),(1032,1139536613296603300),(1033,1387137825308483604),(1034,71637415128336662732808358),(1035,3252519),(1037,3350823),(1040,1135032458946576481),(1041,3481897),(1042,10330559516384411435016),(1043,3547433),(1044,136903694008416),(1045,14942340130748496445506),(1046,1783483730447679532),(1047,1819512527466643500),(1048,262470492295739760873408970758),(1050,1139516819939516569),(1051,10330613552982870097937),(1052,139101173956636),(1053,1396163716931960851),(1055,2531609),(1056,3449141),(1059,1026930671908069381),(1060,9335169515514951745656),(1064,3547447),(1066,8412584547317232926736),(1067,110512261349521),(1068,8560320698775009566884),(1069,1139516820879122592),(1073,4685864854622742945823),(1074,13134568225872583925796),(1076,12483674277),(1077,83571273113624),(1078,108202698242201285109932073),(1079,2576158204646599973807473830567977),(1083,3481929),(1084,3514697),(1086,968391028141875336),(1087,1026900988382969956),(1088,14610298737421724516418),(1089,900800198816596040),(1090,954843394345042004),(1091,864771401797632064),(1092,12617964804669790674951),(1095,1044948926493753519),(1096,36572293687334791633207316),(1098,3514709),(1100,1107986125795221654),(1104,11437553318590417379350),(1106,1134987379439861884),(1107,13134550211474074664996),(1108,8523427204029648134313),(1109,1044962122311065775),(1110,810733705034899477),(1111,8412399899736201928725),(1112,80273342496894),(1113,702630816807034901),(1118,3514721),(1119,963850593599782998),(1121,819735405523927094),(1122,1035908187637710950),(1124,15237433991081509568537),(1125,3481957),(1128,1491011),(1130,762603103169222970812420751366),(1131,109959552180296),(1133,1049450876786745509),(1134,684627416702812184),(1136,32039670540121858879045636),(1139,80273342496864),(1142,1139531116745236680),(1143,139104261824705),(1144,6247244631740855145397218692874244),(1145,1387155418434150425),(1146,15385052987364913618985),(1151,626467786025566786176352264361),(1152,36574359943373821150003236),(1155,4575283464424686755886),(1156,8449581680390435315848),(1157,1022438075987951764),(1158,1117012568181407864),(1160,103367843486942513972305945),(1161,3383679),(1162,257522056684620191652565516308),(1176,129757943029936),(1177,1040440377856041110),(1185,10330568530181138620424),(1191,31133566511758590756855849),(1196,548888),(1197,107598235323386768985759749),(1205,106389051217826614903824401),(1210,8523364151435908554902),(1215,84930580994638757157576729),(1223,89464348029149190027550728),(1227,1121518367436087446),(1232,711649014467035166),(1239,16980123825),(1240,99514258554908),(1245,1031445275377049801),(1246,1031441426146336915),(1247,13208413748962578186278),(1248,13208413752811003355174),(1249,13208413748962577801223),(1250,69822218352266621926539390),(1251,1139529467276435661),(1252,7969961830873688367239),(1253,136904701452441),(1254,1031442526463713481),(1259,30225949719762040749342724),(1269,107598198429891477224464425),(1283,8560158547195238596744),(1288,16711868585),(1289,207261499015188),(1297,36574359943365023043592217),(1310,702630817612669013),(1315,1026913082473914473),(1317,556767253001527639625914131648641593843741),(1321,8052963399303364416785811996065796),(1323,1026930674659663941),(1325,959366238378991749),(1326,8621046651157975999391358970568708),(1328,1116972980930379896),(1330,1026930674659958889),(1332,16912425025),(1339,1139536614974365892),(1356,11437445230550093045801),(1363,119989097627488584571437060),(1369,169882667515959),(1374,8449599696438547423365),(1381,108203214755541699262930991),(1383,7969952790685863182469),(1387,12618036868861838114889),(1388,12618036870511105556559),(1389,12618104422856248696854),(1390,3416421),(1391,28412966809682178847457288),(1392,3579060201952221798408),(1393,12618009843414641926169),(1394,124825428261900238379884582),(1395,1387155418165714969),(1396,3383639),(1397,3210116308882340356121),(1398,1481735960290443286),(1400,3383607),(1401,2547993),(1402,292172589650934328110566522900),(1403,38386530966984125631946777),(1404,574473699433001609407595872390),(1406,262474119257666047147497807878),(1407,2810137),(1409,9335115471769868869780),(1410,11437512784544503603222),(1412,12544348973408069525524),(1414,1387137825643929625),(1415,1387154318519672857),(1416,38387232159450403762200638),(1417,139104798736604),(1418,7969862721992052097160),(1419,108203214782563847118823494),(1422,1121515614495211592),(1424,977347095474798616),(1425,272378244514564324466885181462),(1426,977365239832772680),(1427,977347096280104984),(1428,1031444175731146949),(1429,2531613),(1430,28412966863738020437475350),(1432,869283249036984350),(1434,8296352310013454361379438493581316),(1435,389300641935232441916208542080267184160785),(1437,1121500773102297223),(1439,2548021),(1440,206716709838952),(1441,136903694819497),(1442,107598235323379625314820132),(1443,3416405),(1444,84628017435285879810891796),(1445,10330469431197724491796),(1446,15200554017583746646048),(1447,1139538264443338948),(1448,8707894651363880632489),(1449,12654903335411828523040),(1450,8523368657784919367830),(1451,3449173),(1452,227806659927749071908561387532),(1454,1139537711600033949),(1456,16711876809),(1457,10201079832),(1458,7969952819276588228756),(1459,1873515038850056200),(1460,1387138925356941332),(1461,136905774579798),(1462,65969876167093161302309371872375095300),(1463,9150274193224595308596),(1464,262470492037476332793191841836),(1465,16711876823),(1466,972887478728573000),(1467,16711876791),(1468,126452360855617),(1469,968384434159108228),(1470,138555109081185),(1472,12618104422856248451091),(1474,9335025395928627650708),(1475,959350843269759072),(1476,3416373),(1478,702645111263600673),(1479,1076480171736342663),(1480,25692699239112873404039188),(1481,977365239832690760),(1483,257522057164249056065618214932),(1484,855784546259771542),(1485,1044941227764777096),(1486,93696104843578564000686087),(1488,8449514115399096279176),(1489,905329639316308121),(1490,3383655),(1491,2941285),(1492,1139541563179573456),(1493,7969961814377993674887),(1494,107900983300638041969311782),(1497,1032508491543344742373878308905),(1498,106115624149152),(1499,881489781273506500205563256873),(1500,36572293687334791498874900),(1501,905329639316308104),(1502,12617964804669589348377),(1503,2531625),(1504,1121531562716471497),(1505,169330361147412),(1506,1950114167680049193),(1507,13023869734385554604040),(1508,6494042136800291659911),(1510,98964570316852),(1512,169328482099236),(1513,1040437629076996246),(1514,100617461989524),(1515,16712007911),(1516,38386973855493776128655380),(1518,2793801),(1519,1139531116677685405),(1520,11437512784544503603238),(1521,11437553318590417379366),(1522,1387164214258737193),(1523,15385039450176544382996),(1524,1139516820409344160),(1525,3514711),(1527,89464348029142593159110694),(1528,9334921796641235320967),(1529,12544222866021097578525),(1530,864774699862466584),(1531,9335083944373252595860),(1533,107598124629397786098835497),(1534,1076486768806142126),(1535,12617996332616766767159),(1536,136904768676053),(1538,117656133574742),(1539,1139531116745236676),(1540,28412966809694825110355993),(1541,105561573007457),(1542,12885925985),(1543,1535745066797269000),(1544,116556621946964),(1546,154485075124244),(1547,2029380556482165260308),(1548,100063947530294),(1549,684599925623136277),(1550,1531274456545517588),(1551,13909259409475521249300),(1552,1139497577679945758),(1553,16711999657),(1554,99135643779503741924089881),(1555,3209981195944173182996),(1556,8412616116498780954676),(1558,93997782959210404992327709),(1559,8560262142083443769477),(1561,11363577185613537116185),(1562,106114214781085),(1563,100064081944630),(1564,98967322140804),(1566,7969952822025031950483),(1567,11363577184513824161817),(1568,36574359938844929735073814),(1570,1481701871268823048),(1572,38386973823950984403214361),(1573,756683907134595081),(1576,864776896871931929),(1577,18740379517029239962648584),(1579,12544222866021097775172),(1580,841875394796636959252603879444),(1582,1121517267924459668),(1583,10367601642015057035286),(1586,7563957791726800871560),(1587,1135012667737473121),(1588,138551351017569),(1589,15975263202941212065817),(1590,27808430166941764950343700),(1592,1112516666678870180),(1595,27808503967428858670661652),(1596,12618144956902162473030),(1597,119860593524862),(1598,1265540635704983572),(1601,11437512780696078565398),(1602,8560320698775009263749),(1603,10330505466592283009046),(1604,10330415389651463372805),(1605,89464237222577360865640456),(1607,89464237222577360865640473),(1612,1121531562716471449),(1613,136904768561305),(1615,7674606730971398152334),(1616,1121531562716373145),(1617,136904768675993),(1618,1139547058119573532),(1620,720660063086346249),(1621,170977615298580),(1622,8389394497),(1623,124825649627337670324174870),(1624,972895731307806868),(1625,103367511445549188207009823),(1629,130857454641328),(1630,1337586683192967176),(1633,103367843513964111937658905),(1634,31133566403654604560826376),(1635,136903694934217),(1636,12544348967910376710164),(1637,12544348967910376710169),(1638,16712122597),(1643,9076694401208206639236),(1646,2040039),(1647,12581147876616525348872),(1648,9150553435095270719608),(1649,35666780080896418227863572),(1651,10330568516986596392967),(1652,2393581855892524277896355246293014),(1653,7047444454062500708488),(1655,31133566520768538924982345),(1657,16711999704),(1659,31133234447846165530722324),(1662,51676131922945350140352820331382226964),(1663,3481959),(1664,1107986125592780823),(1665,869299193432563872),(1666,16711868617),(1671,1035937876733272169),(1673,7969952822025031950489),(1674,12101951378660031799304),(1675,124806717800596),(1676,968391031027835033),(1677,6896281739058667973788143892611076),(1679,99135754491495030840434705),(1683,105561505669184),(1684,1031423832416747653),(1685,99517749108884),(1688,13208332683068834390054),(1690,12544348966810663952413),(1691,9076870068535266418886),(1692,7969952822021810364549),(1694,869295344537821334),(1695,9297978755151536250903),(1698,16712007863),(1700,14905446628855839596585),(1701,136347831435361),(1702,102762421323924269040902169),(1703,3579051193653321211926),(1704,27808430103891370167140360),(1705,3579051193653321211912),(1706,136905708200149),(1707,16711868629),(1708,7932924193449842868350),(1709,9261373529272213880982),(1711,7674633752569565028492),(1712,15643275875352775884832),(1713,139100368142364),(1716,117654254436417),(1719,9076667379610442522774),(1720,968380035039142047),(1721,99135754568056224505602065),(1722,869299739899117598),(1723,25390246441303524251942918),(1724,227806659189820762165157765140),(1725,1062977070777794597),(1726,9150589481488032718968),(1727,16644022392),(1730,136905708183753),(1731,93696104730988573316341785),(1734,7969961827575153287318),(1735,136900540088374),(1736,9150553421901131186296),(1737,574473094970082794893888102536),(1738,37480722203628425615786028),(1740,1139536614974202025),(1741,8523395679932775022793),(1742,1639378441399271473),(1743,9297920205609078169724),(1744,1603340298196131876),(1746,136904768659657),(1749,1121532105290686550),(1750,2150175607069896720337864199553028),(1754,1135013221117165596),(1755,106115019800604),(1757,886400735277397600364078424137),(1758,1697874653382606856),(1759,36574359943335883099521032),(1761,7895918079571503816727),(1762,138546921807969),(1763,16912425057),(1764,13134568226422474448964),(1765,123314344747336099095494722),(1766,138546921611329),(1767,881516070503235683983752314957),(1768,1783493629475127345),(1770,12618469210577439219737),(1771,990910129817288852),(1772,9187528006731908677784),(1774,99135754491495030974652441),(1775,99135754568059523376398344),(1776,108312969494662),(1777,107599010100150317097787465),(1778,15301812324),(1780,1139509666066628636),(1781,1040449725718405270),(1784,76170185763930494244798588),(1785,12885893217),(1786,100063679094838),(1788,1062977069167222960),(1791,116556353511508),(1792,1067478469435760772),(1793,16913465464),(1794,7121258432159866363925),(1795,106114751381520),(1796,1603340298196131908),(1797,93696104699460626340372505),(1799,2576128490155799620174094440783916),(1800,1040449725315408017),(1801,138546988712001),(1802,15089819494550180372486),(1804,981902380337037398),(1805,117655865139286),(1806,886400735277397600362400391175),(1807,16912220225),(1808,136347495702593),(1810,107598235323386769858469924),(1811,614083549412826601206813065336),(1812,4464643547771903033364),(1814,99135754586070623149162501),(1815,238047958835236),(1816,89464348038150891455676424),(1817,1040453574143418569),(1819,8523368657784785150088),(1820,1117012568382709880),(1821,1135043454063018081),(1822,109957672927297),(1824,93696104915636158038458375),(1825,68916741670855888258367620),(1826,1121515609998917656),(1827,1121514511225487425),(1829,108203214755541699263078479),(1830,116561118240852),(1831,89464348038143194538647559),(1834,2941239),(1835,1765480330611507246),(1836,139104932503616),(1837,1062977069301235887),(1838,12544240884268098854917),(1839,136905708200089),(1840,16711868569),(1842,16711852233),(1843,139105000005852),(1845,100063947268150),(1846,1044961021591658672),(1847,74357129233564152391721113),(1849,136905708331224),(1850,7785431306752970793092),(1851,1035950523265114246),(1852,4990042280206309504225034221305990),(1854,1049447026616762533),(1857,68916630855267512113897604),(1858,8412530547011919970436),(1860,292183169190855145391458066454),(1861,103367511432038389324898335),(1863,126456051982423),(1865,75264340174670879870623957),(1866,9076770979996407218326),(1867,12618036868861838139414),(1869,74357424264358147099312296),(1871,136905171460325),(1872,16711999717),(1873,252559716987521837668862312452),(1875,139104932896988),(1876,12885925952),(1877,129754184147025),(1878,103367511432038389123325971),(1880,8523368650087532626056),(1884,968358042658701438),(1885,12544240884268099248148),(1889,169328482099220),(1890,1955580069388444942356),(1891,990910679573217413),(1892,138551887667272),(1893,136902687924377),(1894,9187586551877662736536),(1895,10330415389651731947542),(1897,16712122473),(1898,12544222866020157857817),(1899,8449599694788474871961),(1900,136905708314793),(1902,187470289715220),(1903,959366238378950809),(1905,138546988941377),(1907,8117540287063193264261),(1908,16912449601),(1909,9076798003793396162710),(1912,8523368657784919343254),(1914,70126147164355531113824388),(1915,8449581680390569533588),(1916,138546787590241),(1917,9187523501482879549592),(1919,9187451443338011680916),(1920,9076770979996205965462),(1921,12618036865013211799574),(1923,609133904986603922695329661078),(1925,93696437024583479422345241),(1926,972894631594926228),(1927,1044928033423761544),(1928,136905708183705),(1929,255046176679795867854066466838),(1930,108504818881517118028062745),(1932,9076798002144061571207),(1933,16712007895),(1934,1121518367436087431),(1935,136904768684247),(1937,9076770979996205637767),(1939,1139541011276013700),(1941,1071984268623028369),(1942,8560081976655523029127),(1943,1139528917520589001),(1945,8560262141533687939208),(1947,1693419988264230953),(1948,70126220906298579530875015),(1949,1130525566757953671),(1950,1062977069368484009),(1951,70126147096801536703266948),(1953,1693419987123232809),(1954,206716307046455),(1955,990910679572709523),(1956,8560158541147924627616),(1960,8781695141207319584934),(1961,16711876777),(1962,16711983287),(1965,7932955736241568268438),(1967,564565947324798962360032346260),(1968,16712122569),(1969,16712122537),(1971,122609372602526),(1972,136903493345433),(1973,136905708314840),(1979,84628017489329076144701465),(1980,8389599328),(1981,981901280825409620),(1982,1040435979809603750),(1983,16644022368),(1984,122610379243678),(1987,108313976307877),(1993,59488916131983744046680402108340305926),(1998,15237433991081979469849),(1999,8412679160296561352741),(2001,10330415389101976133654),(2007,36574359943335883099521044),(2008,31133566520765789206003734),(2011,31133418915280303409061913),(2012,138546988916832),(2013,16711606441),(2014,74356907868128918665355417),(2015,9298059812248247607377),(2016,462801633109047799366691630839095225655302),(2018,869295345141883030),(2019,136904767946806),(2020,45641414334000021838700564),(2021,13135149190774271000612),(2023,136905774579814),(2024,28412966877248818111520788),(2025,75264192591703943576887444),(2027,9187523500931043066009),(2028,10330307299411780313096),(2029,119860593524832),(2030,136904768659609),(2032,869299193499607193),(2035,11363649242107862130708),(2036,11363649243207575085076),(2037,1044931881915957381),(2038,139104060407987),(2039,15436030071),(2040,8486047266639467397140),(2041,954848886466486293),(2046,8560329705974398263431),(2048,119687567288493311217205314),(2051,11437373172956055117849),(2053,1337624618357661737),(2059,8120959041),(2063,93695551328666361425813529),(2064,45036951424192707251347478),(2065,968378385771577497),(2066,2576128492272046993798198600974340),(2069,89464347903039054343864345),(2070,169335864074260)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755963 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb3c7f8834f1435 0x31c18f828d0512 0x1b9408e89a905ce 0x261c36781091fb6) (w 0x1c6429f83bd0ef2 0xd1c2b38aad0236 0x258c4ff84af05aa 0x24ea08dcaa9033e)) (q (w 0x81410b8a6f0416 0xd3c7148c170d06 0x1cac0a780f71352 0x19d47e440f7895e) (w 0x18e41f487051732 0xd1c55080f71436 0x27fc55684af05aa 0x46c07d842b0e56))) (q (q (w 0xedc554819f12c6 0xc7c282840881ef 0xd1c42d828907d2 0x286a08dc6e505aa) (w 0x2ab4167811b0312 0xb5416d86e502b2 0x17942ef8fdb068e 0x29ba08dc8351352)) (q (w 0x19d434182cf0152 0x46c257411d9542 0x27043c090068237 0xa341448aa31436) (w 0xfc4063831f04e6 0x12bc55683470dca 0x23e44d48851174a 0x258c3a487c7120a)))) (q (q (q (w 0x2a8439589ff0236 0x3f6c08e85e9130e 0x941a385e50bbe 0x2aa406880f7076e) (w 0x94554835b004a 0x177c2f28fda81ef 0x12ba08ec0d30237 0xd6c0acc3471cb6)) (q (w 0x3dc36486a3023a 0x34606880251552 0x59a07bc1091c51 0x29943a441678c12) (w 0x67e0a483d28313 0x2c5a0e7c4750a21 0x19e42288ad70efe 0x1f8c3bf8cae8417))) (q (q (w 0x9fa181c19915be 0xc8e13d827f829e 0xcb613d845104fd 0x401a19ec0ed0271) (w 0x5540f943439956 0x9ec46c8f1302ba 0x7ce398834f041e 0x261c1a8c1090d19)) (q (w 0x258c10283bd00ea 0x278c39f8f1109f6 0x286c0f981c886b3 0x278c1db89ff06b2) (w 0x7ce5508aa514a2 0x2a8c228863d04fd 0x308c1db8a1b12c6 0x7cc3568fbb038a))))) (q (q (q (q (w 0x9406884af066e 0x945378aad0e62 0x1c3c38984f683e7 0x83a1acc5991e22) (w 0x2a8c1b6cbc511b2 0x166406b8cf313fe 0xe0601289e301a2 0x33740b6827b1545)) (q (w 0x5b64f189ff049e 0xe1c30b870b1ba9 0x2bc457486930dc6 0x9cc13d87e31546) (w 0x261c10c81ef0332 0x1d40b683c30992 0xf441c08963029e 0x2a8406889e3155a))) (q (q (w 0x5b639c8025146a 0x1144206877f0ad9 0x213c5f5884d19fe 0x3444ff90070392) (w 0xf440128963029e 0x9cc0fe8562872f 0x296c228827f088e 0x1c4c38a83331546)) (q (w 0xe5c3a784c919ba 0x1ce455086ad004e 0x5b41ac8963146a 0x9453780d103e6) (w 0x12f4385820a804f 0x231c3df8ae9174a 0x943bc8bb7119e 0x3aaa0b6c62d0e62)))) (q (q (q (w 0xac46ee840d0642 0x2ecc40f887311a6 0x114412780750ee6 0x1d720b6c16d0e32) (w 0x242c2258bb3083a 0x1b8c45586170e3a 0x4244c383eb16ba 0x2a8c349821101f6)) (q (w 0x258c03a89ff02da 0x3eec4f18a6f1ed2 0x28d40138a1b155a 0x940688aa103e6) (w 0x4f4228830283fb 0x1a4c44c82191546 0xf0c6a284c9130e 0x1d455681fd0417))) (q (q (w 0x1cfc4f18f6912c6 0x3440138a1b1f76 0x940f98a3514de 0x7f678880d0804f) (w 0x9ec55186930cd5 0x261c10c8c5304e6 0xe5c0a783c30992 0x258c03a80d107a2)) (q (w 0xf9a181c02503fa 0x250c15881090656 0x2a8c3f2881f0422 0x27fc127816d1766) (w 0x7f44b180750e32 0x1c5c4f183031436 0x2ab436787790e1e 0x2a840f98a35004e)))))) (q (q (q (q (q (w 0x286c105802514de 0x3444f180750606 0x7f44b18717155a 0x9c36787790e1e) (w 0x29bc55081f3146a 0x1de43878f63004a 0x9e01380d10d9e 0x864084897f0329)) (q (w 0x292c551416d829e 0x35c67989e313fe 0x24745288599038a 0x2d220f9c7391242) (w 0xd3c127810918fa 0x7f64f18e5913fe 0x13341a7827300a9 0x2a8c22883b713fe))) (q (q (w 0x7f461186ad068e 0x1ce40f98963029e 0x1e9a0f9ca351542 0x66c13e87e5060e) (w 0x93c084814305ca 0x258c03a89ff1546 0x278c72c8cdd040a 0x286c7dd84fb1ed2)) (q (w 0x28d43d0891d03e6 0x294406887470ed6 0xe020a1c0251542 0xe1a0f9c0d1038a) (w 0x14dc2108aad1c1e 0x112c5de8c250e16 0x1a4c370898f0c2e 0x2bc4574882310ee)))) (q (q (q (w 0x9ec3f187e91546 0x1d40f7819904e6 0x13ac5528a5101a2 0x7cc4b1814f0e72) (w 0x5b44ff41fd804a 0x82e01281f312c6 0x13243bb83331cb5 0x7f44f186ad0416)) (q (w 0x3440f989630432 0x942f489870236 0x7f610c835083e7 0x155431987750e45) (w 0x35145bb835d0d26 0x258c03a81fd13fe 0x3eec39f8f6913c6 0x3440a181f31436))) (q (q (w 0x942f489871542 0x9e0128a6f004e 0x46c0ac8e590891 0x1a7c3648a351d4e) (w 0x195412382d28287 0x258c2ab821900ea 0x27fc1688c990e9a 0x278c0a1869f0d92)) (q (w 0x7ce75385e9130e 0x9ec5518e9319e5 0x86403a814f03de 0x35c6a289631436) (w 0x3a9c2f4898703e6 0x1a7c3648a6f13c6 0x9406880270286 0x3664388874e83df))))) (q (q (q (q (w 0x5b64c3816d13fe 0x71450d828f12c6 0x50c0f78fbb023a 0x9c01280d10d3e) (w 0x7be39a8322804f 0x9e0688e65004d 0x34401286790391 0x3a4c75341c9804e)) (q (w 0x1a045518cf30d92 0x50c55041f393c6 0x7cc147811c8287 0x3f744b1814302da) (w 0x2a840f98fbb1436 0x19d406880250392 0x19d46d2411d804e 0x94013811d14de))) (q (q (w 0x11442b9402581a2 0x40128dfe804f 0x2a141b689fa81a3 0x1cfc39d83b7142e) (w 0x44ef8a8b1506 0x44c4d2411d804a 0x7bc67f895f0aea 0x2a14228820f04f6)) (q (w 0x2a0c54789df0d0e 0x22020a1c0250002 0x14dc29c86d916da 0x2b5c2068421084e) (w 0x2b745748ba50fbe 0x27ec248887310e2 0x24dc1db851f00e6 0x13ec30d823b134a)))) (q (q (q (w 0x50c2288a171d9a 0x1cc42fc8cdd150a 0x2a1c5248567151e 0x4744ef86871516) (w 0x29ac5418a8101a2 0x2a047268001004a 0x3ec208ec0250002 0x13344d2827302b6)) (q (w 0x167c2fc8e59106a 0x308c3aa8a85151e 0x1ab42b383fb068e 0x2a2c08e8fbb142e) (w 0x29ac5418a8101a2 0x2a0472680250002 0x3c0a08ec001004a 0x1ce419641438e16))) (q (q (w 0x72666e8a8482db 0x7ce35683470999 0x5b2105c7030f11 0x13b408e420f8d02) (w 0x9454080d11516 0x37fc54040d18002 0x8460008025023b 0x19c147c3bd1305)) (q (w 0x41fd89df150e 0xb5c1474067804a 0x2a144e5895f029e 0xa1c50b8067069e) (w 0x2a2c54783b713f6 0x2a040688a830422 0x19e012800113be 0xb443a681d31641))))))) (q (q (q (q (q (q (w 0xedc50b898313f6 0x277c23c8287077a 0x40128a8b0d4a 0x2a120e9c73501a2) (w 0x2a2c35281d317ae 0x2a040688067023a 0x2a0472680250002 0x2a2a033c0250002)) (q (w 0x9408eca811bfe 0x42414741d38002 0x133c10287e3032a 0x27ec0f9827317d2) (w 0x2a3c2fc83471cb2 0x19b44af8a17029e 0x3442b381d31d96 0x19c01280011502))) (q (q (w 0x1c4447f41d387f6 0x37fc5458ed91686 0x2a0406881d30d52 0x393403380250002) (w 0x9601280011502 0x259a033c5a117c9 0x2a2068c98b0436 0x1c5c3b040a98d2a)) (q (w 0x15aa0e9c6c91cce 0x37a20f9c40f0822 0x106c32942119ac6 0x3c0058b290022) (w 0x1572147c5e50bbe 0x3bda158c4390b2e 0x54c5b642d38b2e 0x1ac083415394a6)))) (q (q (q (w 0xc0e102840a820f 0x2aea183c155154d 0x395a191c6b5081a 0x103469887d9060a) (w 0x53c76743238646 0x1aa421c84a48657 0x322412a895a865b 0x5f60bb817c84ab)) (q (w 0x19321a8c30b1775 0x19321acc4dd09b2 0x2ca4005800f0836 0x23b44e385030022) (w 0x1b241a38f3d0de2 0x2b0c33e8a7c8703 0xf060978f3e872f 0x12821e3c14f1141))) (q (q (w 0x25c2028c4ab00a2 0x4247d743cb8ff2 0x148c293800a87a7 0xf9e0368e2c87bb) (w 0x25d21f8c5391d59 0x1a7433743f382ea 0x1c2c5cb43f788ca 0x93c34384230f6a)) (q (w 0x103e0468ace8813 0x39840c7c18f1589 0x250411c898c8823 0x21e444a8d731daa) (w 0x2a1c2118e09119a 0x355c5588a750cea 0x33347b0874f09f6 0x1d1455287951476))))) (q (q (q (q (w 0x2b243c68aa48857 0x1d22215c9690856 0x10ac0c744499b7a 0x10ae3708d36831f) (w 0x2a5c5668411031d 0x2f0c2a6418f9442 0x2c5c5d38da08823 0x11d635a867b049e)) (q (w 0x1ea224dc1110329 0xf042ae449d821a 0x1bec54043c18aca 0x130e3998f0a8967) (w 0x133639986091d15 0x2aa2275c3a70681 0x34d2277cad10f1a 0x340a27bc1171dba))) (q (q (w 0x9453f45058626 0x1bc10b84488a1f 0x10145cc84ae8a23 0x14e62118dc88a5f) (w 0x3ef22aac5090de9 0x47bd45698e8a 0x1c3c6ad456b9c32 0x15d60128e3a8ae3)) (q (w 0x15fc2c185b90c29 0x60c0bd84148b43 0x66400c81948b47 0x66c01d8d1a8b57) (w 0xb9a2d7ce5d032a 0x345c64245b98776 0xfc33045bd84ce 0xf64e18199007a)))) (q (q (q (w 0x285a01fc7931161 0x1e1a2e3ca190002 0x169a302c1a1034e 0x1e345404613846e) (w 0xd0e1a783428c33 0x2e245748b0f1e05 0x4245a587e50fc6 0x187e2ec8c768c3b)) (q (w 0x131a310c6ad1735 0x3bd2313c4090e0e 0x1b240d4463d8d3e 0x1db473b85828353) (w 0x163429e874502ea 0x392c227848a8c7f 0x194e33f87488917 0x189a32cc79114c1))) (q (q (w 0x297442146278222 0xe62335c34f107a 0x19b63a2818107de 0x15820e5c1810395) (w 0x1d441246718b16 0x1ace09785608ce7 0x67a35ac0ff0f4d 0x5b4514419f8222)) (q (w 0x5b639f8b6b1f9e 0x1aee78688db0ac1 0x435fc5cf15a9 0x2b745a2854a8da7) (w 0x71406b46e9968e 0xc8a380ca0d151e 0x2c8a382c6430842 0x1bdc1d686d70882)))))) (q (q (q (q (q (w 0x144c28f89490d5a 0x281a390ca9f08a2 0x17c13f82730d5a 0x114439a8ab90cf2) (w 0x165453e858b153e 0x1c1216dc3ff05b6 0x2ef42b68dbb0a6e 0x21c456e8ae9174a)) (q (w 0x1c8416d849110e6 0x299c52183ff065e 0x18b432b8aad141a 0x114439a8ab90cf2) (w 0x2a7c0a7859514fa 0x2e9419142db8b16 0x145428c87e30be6 0x195c17c819915be))) (q (q (w 0x3c3a17cc4510cf2 0x17c03889490d5a 0x89413f827305f2 0x25c4533814f05b6) (w 0x1cd455c8679155a 0x29f42c58a9f08a2 0x182a13fca8f0b2a 0x1d9405d42db82fa)) (q (w 0x2ee03180710506 0xf9c14180e50d79 0x1fb443b80410326 0x200c0f884fd0176) (w 0x228c44f83c9060a 0x2b8c3088fb11646 0x26dc22082130292 0x28a439f835d05b6)))) (q (q (q (w 0x18b433c845104fe 0x283414f897114ce 0x2ab42ca8a7d1572 0x964547858b153e) (w 0x98c130825b1ea6 0x2b4c3808a0d048e 0x2ee66e8ad28083 0x396112821b1361)) (q (w 0x1d543898e7d0ac1 0x39455641f18ea2 0x34a417c8ab881cb 0x4f403a8a6702fa) (w 0x11440f78a290f0e 0x3a120becac30d02 0x1e1c0be8187199a 0x11440b681ef1452))) (q (q (w 0x2a7c2ca8a7d0d02 0x3945568d5703e2 0xdec1bb80bb1586 0x27c44b88ad305de) (w 0x3960128dcc8177 0x11ac215416d9486 0x61e3ad8e9e82fb 0xb5417582f10661)) (q (w 0x7c61078a7c83df 0x9665618fcf1ce5 0x2ea130c69f1801 0x2b4c50687010082) (w 0x83c7e74041951e 0x2dac6c240bb96d6 0x1cdc13d8389029e 0x1a645148ac3069e))))) (q (q (q (q (w 0x3f4a13fc9f116ee 0x43407c8ab90546 0x208c67f837101f6 0x212c426834f1712) (w 0x2ddc34c827f1452 0x11e44b889f1048e 0x9fe13d8c8281f3 0x962141cb7715a5)) (q (w 0x25c44f88a7d041e 0x1aec34f845684b3 0x96454f853d0e9a 0x29f41418a290176) (w 0x25c44f8836701f2 0xc461c40bb95a6 0x1e6c55640f986ce 0x2a7c0b68aac84b3))) (q (q (w 0x1d6c37842838b16 0xa8e17882eb03de 0x1a4c17f81ff1585 0x16542f085e70546) (w 0x7fe175858b153e 0xa8e084821b0555 0x91c13581ff132a 0x29f403a8aad06ce)) (q (w 0xa0c4f889710b2a 0x25c403a82a283ff 0xa8e7aa8a288507 0x53c5e8883f0331) (w 0x2b0c10782a285b7 0x26542f085e7030e 0x2ab412381ff0506 0x165453e858b153e)))) (q (q (q (w 0x33320c3c9f112e2 0x7fe7c385630e26 0x9aa141c3350751 0xd9c0ff826b85de) (w 0x2b4c05d818701f2 0x1aec0978c388177 0x3c447ee83e10e26 0xd9c137859906ce)) (q (w 0x4bc01a8efe81f3 0x3baa07cc59901f2 0xf7425541878c1a 0x9ec228805483ff) (w 0x3e405d40558e72 0x71456940bb95a6 0x53c19340f98176 0xd3c1238d57153e))) (q (q (w 0x176c4a442a392e2 0x86c1118a43132a 0xb9a175caad044a 0x8d41a2840b05de) (w 0x1c416d8d8e85f3 0x29f454f82f91292 0xbac12380771aae 0xbae0728aac85b7)) (q (w 0x290c6ab8327953e 0x19c216dc97105b6 0x5fc45843318a7a 0xc4338417982f2) (w 0x2b4a0bfc53d006a 0x10407c80bb05b6 0x9454f42db951e 0x1ed21bbcad31aae)))))))) (q (q (q (q (q (q (q (w 0x157431680fb083a 0x1a9c3a58ab90d76 0xd3c38982470cea 0x2da1f3c73f1452) (w 0x302402f807104e6 0x26dc556844115c2 0x29f46118ac308a2 0x1aea05bca9f00ee)) (q (w 0x2dc3a583e703c6 0x3d8c389873f1452 0x355c61180771586 0x1ac45e040b792e2) (w 0x2b5405b8c0a87cf 0x2ec5698377155a 0xa8c51440b781f2 0x2b0c0a480268547))) (q (q (w 0x355c34d8a9f0882 0x42439f83e714fa 0x42415189b7040e 0x25c455689b7040e) (w 0x3e416d80b7132a 0x2a3c56980410176 0x14ec1b182de804f 0x2de3a2853a8083)) (q (w 0x301c2f289cd18f5 0x10e42c4879715aa 0x2a3c0138aad1376 0x34c35181588177) (w 0x3143cb8ad50d92 0xe0207cc747155a 0x3143cb8ad50d46 0x9a407c8559155a)))) (q (q (q (w 0xdec018874705de 0x3e605d8027151e 0x28a4151cab316d1 0x1e5c1c08ad485b7) (w 0x21dc2f88d6086ef 0x26c3448d1f03f6 0x252428f837713e2 0x81411d81b314fa)) (q (w 0x170c20e86bb0362 0x158401a8eb90abe 0x3e4062853d0b1a 0x9c3a38a8f0176) (w 0x14342be409b955a 0x9a20d8c7410cd2 0x7bc1bb8ad5076e 0x9c3a380c50f2e))) (q (q (w 0x158401a80bb0d76 0x6c454780f90a7a 0x158435d8aad0c8e 0x2a3c29e80bb01f2) (w 0xdde3cc80268363 0x2ca40d8850901c5 0x192c1bb8ad50bbe 0x14f42b0855f0d76)) (q (w 0x38e54780bb01f2 0x6c6284850d0afd 0x34a1bdc0751c61 0x1d1c06281d302b2) (w 0x283416e899481a7 0x27c20acc3b7077a 0xb7619083492056 0x155c3cb80d315a9))))) (q (q (q (q (w 0x38c55680270c96 0x1b246e240d3951e 0xf9e1cb81150703 0xe0601383811559) (w 0x18a406285131e79 0x31ec06381f88857 0x17841d481e105ce 0x8944ca89b71486)) (q (w 0x31e102821b0426 0x11603180450331 0x3e4c5b480ff0939 0x23ac472881b008a) (w 0x198432e83050dbe 0x17c46dd85870896 0x2e9445e80c70856 0x23e448187ed0f7e))) (q (q (w 0x97c5068749120a 0x91c533829f04c6 0x31e2e1853d0e8e 0x28a47ad83e90189) (w 0x91c156827304f6 0x27c403a871f0e8e 0x4545618fef018e 0xe0432687110c56)) (q (w 0x2ab40698dd707ce 0x29f4547802701f2 0x31e04d89710176 0x3143cb815915a9) (w 0x1d1c123881f1712 0x2ab4013809b12e2 0x3fc0f780c681ff 0x31e0698381022a)))) (q (q (q (w 0x375c06385e51b89 0x9c55680d301f2 0x17a46e240c7951e 0x26c4b8821b132a) (w 0x19246eb8aad004e 0x34e07c8a8f018e 0x265403a81090891 0x116c35185e913e2)) (q (w 0x1d1c062879715aa 0x2ec53e87290cea 0x2ab4013809b12e2 0x2a3c06386491bae) (w 0x1a2c56180d301f2 0x31044f840c7818e 0x99c1328a29141a 0x1ca409e81790302))) (q (q (w 0x4f403a8dbe81a7 0x26dc109867d0e52 0x2ec53e80c701a6 0x26c4b88aad004e) (w 0x3e60bd8d5881a7 0x1efc07c8bd11451 0x9945068749120a 0x19f406989f104c6)) (q (w 0x2ec53e82470e52 0x3712069c0c7004e 0x4c07a87230ed2 0x1a447fe866f1162) (w 0x9c29e826504be 0x15e42bd8a8f155a 0x2b0c31880e3018e 0xff414c401381a6)))))) (q (q (q (q (q (w 0x19ba07ac6310d16 0x84c34581990f6e 0x1d407a8181136e 0x18c400989f10d12) (w 0x15ec2bc80d31586 0x38c55680c7027a 0x2ec53e809b12e2 0x1582009c027048e)) (q (w 0x163475c80350062 0x504135409b92e2 0x14f404d89f10ace 0x5044b8409b955a) (w 0x6ca05dc5671a32 0x2d545618cc500be 0x3a0c721841d1452 0xf2c4b8858d1a32))) (q (q (w 0x91c13783670282 0x27c455c853d0ace 0x31e54780130136 0xc4015858d0365) (w 0xc401a8cb081a7 0x66c37f816481c7 0x2654084821b0892 0x375c3cb8ad50bd2)) (q (w 0x38c2c48a7d00ea 0x2ec50680d312e2 0x2ae406380350062 0x4c04d8a4713e2) (w 0x112204dca8f004e 0x26c55640bb80ea 0x31e31689008137 0x2d540248fef0e91)))) (q (q (q (w 0x18b43218add11f6 0x91c5aa8ac30092 0x390c20e8ab90a7a 0x390a069c0350a7a) (w 0x177c33140e3806a 0x2b0c02480c681eb 0x185a07fcab9048e 0x140428684a90566)) (q (w 0x181c07f8e330d3a 0x10d42af80f50b5a 0x34c2d184e901c6 0x34e01a841d0a7a) (w 0x2b0c13986970cdd 0x1c24315862d1c16 0x23ec4288add0c86 0x13a44db8749120a))) (q (q (w 0x5e42bd85791452 0x22c2071c41d0b46 0xc042378ea301c2 0x361c2c385ab008a) (w 0x185410981471c16 0x1d045568a67136e 0x199c16140459586 0x17c34b82dd0de6)) (q (w 0x35cc4a4844b091e 0x7dc06f40f592e2 0xacc33740d981b2 0x161c1a480d90572) (w 0x2b0c3a0804501ea 0x1c24315862d1292 0x2b7443c86431ae6 0x240c42887ed104e))))) (q (q (q (q (w 0x1cb43a4890511f6 0x107414f853d048e 0x1165568971006a 0x31e5618fef018d) (w 0x31c1488d3d0189 0x107455c8747048e 0x37e23789c481b3 0x31c06c86150b0e)) (q (w 0x38c0228a290e8a 0x12dc25d84e509b2 0x29942238e01155a 0x16342c4897114fa) (w 0x2ae429e824701a6 0x31a022c035083a 0x3cf2063cab90092 0x37ac22384d90d2e))) (q (q (w 0x2ab4062841d018e 0x91c0638deb1c02 0x26c01a841d0e8e 0x31e54780270026) (w 0x19dc069c62d0f69 0x2bc440b8e0b050a 0xf6c41e82e1105a 0x2da41a7827107aa)) (q (w 0x36612383671772 0x12a2071d0210089 0x299402482c30dda 0x265410380e30cea) (w 0x13406c8a0d026a 0x22c401c805b00b2 0x28a42748971136e 0x168c75c817901da)))) (q (q (q (w 0x3ec2ad80c7027a 0x2b3420e8035008a 0x4c55c8027151e 0x242a01cc09b053e) (w 0x22c41fb85b301da 0xac02682b318f6 0x128425385230a4e 0x1d046f584651c66)) (q (w 0x19d453280490b12 0x160c02682c2808b 0x1d0434b846f0526 0x91c1ba804680b7) (w 0x1d2448287bf01f6 0x4c04d8039008a 0x2ab40628a8f004e 0x1d1c1bb8ad50ac2))) (q (q (w 0x2a3c01380390a7a 0x3e47808c7a808f 0x15842ae80310bca 0x290a063c53d180e) (w 0x2712063c0c714d2 0xd1c02d8feb01f2 0x3fbc34b8291018e 0x14f4023872509d2)) (q (w 0x2a3c013809b0072 0x3fbc06f8932808f 0x9745e9405b89d2 0x13a47f78df300b6) (w 0xfa43b18f7c80b7 0x15e407c825d1be6 0x13a47f7829100b6 0x1efc0ac405b955a))))))) (q (q (q (q (q (q (w 0x2b541238749120a 0x2ab402d8797018a 0x1d1c023858d12e2 0x4c04d8039008a) (w 0x198a009ca8f004e 0x9c0098a9f004a 0x9e2a08c3c8027 0x10ca01cc4f315f9)) (q (w 0x93c06940458996 0x16e3068b28808f 0x26da04dc43b0d65 0x17842af40c78c1a) (w 0x1f7c13d8bac81a7 0x19aa06cc67b0c5a 0xd3c25e80d9084e 0x13544eb40d98e6e))) (q (q (w 0x154c074806100ea 0x654083819b03ba 0x42c3f587bd112a 0x12dc26085ee80c3) (w 0x16b422f800a81bf 0x3a60128a0a81c7 0xc6c16f40f593fa 0x27e468280f481ff)) (q (w 0x41e2948d5e81eb 0x27f20acc5290385 0x303a0b2c0e91422 0x3d40b289d300ea) (w 0x3b542768c2882cb 0x3d423c8a0b02ca 0x62c45685470436 0x1c09c40f592f2)))) (q (q (q (w 0x3d46aa89fa82cb 0x3d607489fd0e7a 0x1cf407a8e5f12a5 0x842074c0e913fa) (w 0x282c0f480e903aa 0x1a0478a866081d3 0x3a44ff40f58c5a 0x5e61ef8d7881d3)) (q (w 0x3fa0ccc73d1ed5 0xe9437c86f705ea 0x70e19d827081ff 0x32a0eac455091d) (w 0xe6a0f0c6ef066e 0x163c5a141e98696 0x28243c680e883ef 0x78437c4211941a))) (q (q (w 0x3ec20e833083c3 0xbfc19b83a884bb 0x996141847e84bf 0x39b2108c21113fd) (w 0x16ec39142678a4e 0x3c607680f10b02 0x4520bec74102f9 0x161a08acb290d96)) (q (w 0x1ea2135c1810e8a 0x15f2031c06d00c6 0x39ba137c53d0b1a 0x9ba141c5910e8a) (w 0x14f42be42858e82 0x390214cc73d0b16 0x378425342b38fba 0xb760468e748573))))) (q (q (q (q (w 0x3caa17ac4b71ecd 0x315a180c52b0d5e 0x1a2c0be4305883e 0x72e11781ca82fb) (w 0x70e16181c30581 0xe52160c46f1de1 0xcc63a2836502f6 0xcb604284630659)) (q (w 0x84219dc12f1a71 0x3b420b42118e8e 0x3b614c8f1d132e 0x8461088bcd1411) (w 0x17020b2c00d02c9 0x3172077c55d01de 0x14f42c58ec701da 0xa665e18bf281db))) (q (q (w 0x2d1c46087bf022e 0x95c2af4377916e 0x10ec2d18dea8703 0xe6e08686b4872b) (w 0x164412284650571 0xf9e0b78b148573 0xbb61d282ed0619 0xc364b081091309)) (q (w 0x3c3a191c6570645 0x5143d443f78122 0x13444eb43fd827e 0x2a7a213c54f0a9a) (w 0x21ac4b1442b8f16 0x1e3c3c68a348867 0x257c00089608893 0x277c00089e088af)))) (q (q (q (w 0x117e594864c88b7 0x15842ae85e102c9 0x4bc25f446f8a7e 0x165c207447f8242) (w 0x105c20a8eb0881f 0x12ee0848fd8893b 0x2e02072c79501c9 0x4dc2de44c18e72)) (q (w 0x134639f8d6e8997 0xfda133c6a104cd 0x1ce45ce43f78d5a 0x13ce394865289cb) (w 0x10ba07fc2ed01fd 0x1cdc0eb42ed869e 0x10be16a863883af 0x1ba21bdc68106f5))) (q (q (w 0x19ec02344fd8846 0x143639b886e808f 0x1520a9c1f302a5 0x1cdc15940558d02) (w 0xace085861e83e7 0x26aa01ec6770079 0x28822abc9ad0cee 0x156635c86b70c4a)) (q (w 0x156e4b781111415 0x15e64b7878b12e1 0x15ee1a78cfd0711 0x230a2bec78b0091) (w 0x15a620b84190ad2 0x239a2c0c3e90721 0x1ed22d5c16902e6 0xab4335801d0032)))))) (q (q (q (q (q (w 0xd3c13d900b17a2 0x3d1a00cc24f0c5a 0x9ec01c45ad8246 0x2ef42b785d50b92) (w 0x2ba42a684e50712 0x1f943f18b4715e2 0xd3c0a787390a62 0x43c0cb40398222)) (q (w 0x9454a410f80d6 0x2e643f382de89cb 0x9061c983630482 0x1162488045091d) (w 0x2204470806303a9 0x1bf429985350916 0x7566a28a2680c7 0x1a0422881d715ad))) (q (q (w 0x123a1b1c53104f6 0xbb22b7c8771062 0x212c5c48fe7021a 0x16f64268cff1046) (w 0x337456045c18712 0x3c0c57f86728b93 0x1c2463545d58a62 0x93c3138409112e)) (q (w 0x24545c845db8222 0x182e11189468c0f 0x2b4230fc5f915a9 0x189656a8aab0f22) (w 0x1cd40a7827b0af5 0x19d40ea86248af7 0x2b0439d8ed283ab 0x189e31289ef0cf6)))) (q (q (q (w 0x29ec66e86811581 0x18e6312855b0346 0x18943138ea1156d 0x29ec0d1896e8c87) (w 0x2b0434086478af6 0x18945318ac90c86 0x754505862713de 0x251a31cc9ef0c72)) (q (w 0x1f8c4da81b9075a 0x25bc46481030373 0x1a0413d8a7b0346 0x3b8c5208ea11582) (w 0x14c43138ab70c72 0x2b542fc89ef0c4a 0x109a0eac1d51556 0x225441d82ad003a))) (q (q (w 0x210c4228af11046 0x9ec5c88371107a 0x109e298834f05c6 0x2aac298861f1659) (w 0x298c323462784f6 0x18e6312824f1592 0x2a6456a83d71015 0x93c124834f1592)) (q (w 0x2b5a321ca63049a 0x2d1c5f583052002 0x18e4321884b109e 0x2b243138155060e) (w 0x2aac1a782e314c6 0x29ea182c24d0a62 0x18ac33084511942 0x152c20e865118e2))))) (q (q (q (q (w 0x33fc5f58ad91b96 0x212c426884f168e 0x156c0828e150c86 0x93c55b869f060a) (w 0x18945318ac9048e 0x27bc13d873903aa 0x2aac505834f05c6 0x8b40d643058a62)) (q (w 0x17c313813d1a7e 0xab44b780fb1326 0x208c619837117e6 0x212c4268b89168e) (w 0x27bc13d837f03aa 0x14c45558a0b069e 0x32a41564307860a 0x8b45e888431046))) (q (q (w 0x8b607d81171326 0x109420f8dad15c9 0x109c00e82ec8c4f 0x2e944118627055a) (w 0x2e441b8883d1086 0x53c69f896f045a 0x2b241838389027a 0x1ce41bf81d514c6)) (q (w 0xd3c17189ef04f6 0xc142988aab1416 0x1541658426845b 0x8b40aa883b020a) (w 0x7544f7827b060a 0x2aaa082ca0b069e 0x3374312422d8c3e 0x41608282ad9582)))) (q (q (q (w 0x2902165c5d11b69 0x1e5408184cf0372 0x2aac2988ad50bf2 0x27bc0a7827b020a) (w 0x36741544103855a 0x2b2c417824b0c82 0x214467f87af0706 0x228c44f835706aa)) (q (w 0x298c5648e97165a 0x373c40e827b0e72 0x231c1288531111a 0xab431681d513de) (w 0xb8e1258e248373 0xb8c0108fe11481 0xb8e1e48ac90642 0x2c544a7859b14f5))) (q (q (w 0x92c0108a410596 0xb8c15782a900be 0x9ec0ea8aab1592 0x1894081896f13de) (w 0xab455b862d020a 0x3162010c8c7103a 0xf92154c0fb0252 0x3d7c0d98361011a)) (q (w 0xd8c53d859b055f 0x55469f87af0042 0x18941bf8a63027a 0x7544f788c704a2) (w 0x223415482ad0c5a 0x414081896f156e 0xf3a010c5311556 0x8459681b906ae))))))))) (q (q (q (q (q (q (q (q (w 0x94413d853114c6 0x18b40ea89ef118e 0x33a2010c2ad156e 0x55639c845902ba) (w 0x229404186ab1b25 0x166c2a3812d023e 0x29ec225859b055e 0x133c5728bff027a)) (q (w 0x40c4b7802115d2 0x18b40aa81050c4a 0xab44f7827b156e 0x25ba010c53103aa) (w 0x84312810307c2 0x12441d68fbe8043 0x290411981ad00be 0x21c444682a91dd2))) (q (q (w 0x8453d845115ca 0x2aac298813d1a7e 0xab413d837f03aa 0x414081896f13de) (w 0x27bc3dd8a7a8043 0x25bc0d182ad0042 0x2aac30f86250206 0x17444a785c88043)) (q (w 0x68c3098a7b1326 0x333455b89ef1556 0x18940108a270e7e 0x37646a241039482) (w 0x151c2b381030ea2 0x18940108a270e7e 0x18947dd80219dd2 0x2c4418a856e8207)))) (q (q (q (w 0x2b0444f80e108a2 0x3374266805f1b3e 0xbfc28289b5140e 0x17142e889930752) (w 0x68c53d86ad0a62 0x18941a383a50792 0x2b2403c8a41176a 0x4164b780211556)) (q (w 0x2b5c260844d0485 0x2ba42a58c791112 0x18a445b88b5168e 0x2ed407f8513020a) (w 0x14c456480791482 0x840d18a7b0d5a 0x17e4398896f0c4a 0x120431441059556))) (q (q (w 0x2d1c57488b718f2 0x31e20aac5f9111a 0x152c23e848516a6 0x5562fc853102aa) (w 0xdcc02f85490919 0x3d242828247140e 0x29045da83a9074a 0x1efc2e889930f2a)) (q (w 0x6e644f88771146 0x3854139815d0095 0x12d42a783f70166 0x12242428fbf193e) (w 0x2b240dc85130a2a 0x1714356853114c6 0xd3c08281550b9a 0x68c53d8103144e))))) (q (q (q (q (w 0x2aac4b786250042 0x12e44d8b47113e 0x114c226847d1f81 0x2b2444d8b470096) (w 0x17342e2853114c6 0x289c1a7810502aa 0x18940d18a7b0206 0x1722025caab12de)) (q (w 0x14c42fc804b15ae 0x18940d18a7b1556 0x3a22025cad512de 0x8dc11989931a7e) (w 0x2b2403c8a410206 0x1cc4025802112de 0x1e65558ad50bf2 0x17444c9823718cd))) (q (q (w 0x3b2c5558a7b02aa 0x18940258ad500f2 0x1892025c96f0042 0xb1203cc0210d5a) (w 0x2441a2807905f2 0x87452089b5128e 0x25bc025821f041a 0x251a059caab0042)) (q (w 0x26d4282821507ee 0x3ba45208c350752 0x1894010896f1556 0x2cc4c9804b040a) (w 0x9cc42b89468097 0x8b47e88b2d0446 0x40c513834f029e 0x44403c87550b3e)))) (q (q (q (w 0x151c2b3804b0316 0x843128aab0a62 0x1e610d8db68097 0x1b9c20e85230949) (w 0xd7c18b854f0196 0x64c02f8bbb1742 0x2d1c03c8e05068e 0x2b6c451889b0fda)) (q (w 0x159c0c5814f0b3e 0x3eec51385310a8e 0x2aac56a85f90e62 0x33c33a87550e76) (w 0x847b183b31592 0x1e6312804b01d2 0x29ec0198679156d 0x2b0403c896f1936))) (q (q (w 0x3a42a38f630e76 0x12c06786750c4a 0x2aac6348ac90042 0x12e77c8aaa8043) (w 0x2b4203cc3dd0945 0x2ce55580d71df2 0x2aac059800918d1 0x3a627e845c8167)) (q (w 0x153429985351061 0x398456841038aa6 0x2a340108a9d0096 0x504548404b8166) (w 0x2ce31a85db13fa 0x3a6a082c44d1bbd 0xac42c41558ffe 0x1fa0aec71d1e7e)))))) (q (q (q (q (q (w 0xa0a03fc34b0a56 0x60412041b98b7e 0x28320eac3ef0e8a 0x13c14e42118422) (w 0x8760368492842b 0x33ac06e84df0161 0x102a058c2d5066a 0x10ac025421f89d6)) (q (w 0x36ac7b1422d876e 0x12c548822d1536 0x20341af422d876e 0x3b0a120c3b3068e) (w 0xffc1084243822e 0xaa670d8a908507 0x29fa156c3b70421 0x1e5c54640b38166))) (q (q (w 0x4946f842af804a 0xb8e10d80ba8597 0x2ae2176c5d11519 0x9453642ff8f1a) (w 0xb060b982c0860b 0x29f2183c35d1dbd 0x843c683158346 0x2c945c98b1d0002)) (q (w 0x181425643218e8e 0x1e3401043358e7e 0xc845bb43458002 0xd5e00c89dc86ab) (w 0xedc53d878d14dd 0x29cc1ab821106c7 0x29c4356867519e6 0x285418a87550d3e)))) (q (q (q (w 0xc560d1832106aa 0x3d8c666814113b9 0x29bc2cf85670e7a 0x1e3453d432192ba) (w 0xd5e1b18a7c86ab 0x1e244f186d70481 0x2fac4288919203e 0x18243ac8e971146)) (q (w 0x26a45558a8102b6 0x2a32120ca911546 0x1e341b1ca9d0042 0x1dc2120c24106e3) (w 0x56c2fd8ce3076a 0x2ab454786d3136e 0xf2466e8241153e 0x1c941d9821f05ce))) (q (q (w 0x286a10fc3b70e9e 0xedc1b1821f1832 0x1aac1db83630866 0xd5c5b0858f0b2a) (w 0x87e18a8211095a 0x2eec310831310d1 0x102c1d280ff093e 0x90635583471686)) (q (w 0x286454f822315ed 0xd5e49c89a714fe 0x26dc5478213033d 0x43bd89828707) (w 0x1e341b183bd0b8e 0xb9c22083570706 0x2bac547435787d2 0xf240f38d75153e))))) (q (q (q (q (w 0x173c1bb862883cf 0x35d21c1ca7f130a 0xf24088819f0686 0x26940758982833f) (w 0xdc2208383033e 0xeec1b1837103ce 0x144c29583570772 0x3994355840b01fe)) (q (w 0x2c22075cb610b1e 0x2a7c70389f10542 0xd8c3c68a8f0222 0x90407583410756) (w 0x3ae5b0858f1cca 0x44458483a1112d 0x79e13d85c0833f 0x29fc3c6802506c5))) (q (q (w 0xd5e3c68ac08543 0x3bdc42c80310c79 0xe0e2ca86ab0872 0x87a1d0c67b0031) (w 0x13ec76440eb81d6 0xee607588d6874b 0xef4536877b1301 0x1821e7cf630e7a)) (q (w 0x2b9c4c088450436 0x18d40e985c3077a 0x29b46008a6b13ba 0x17f43144061804a) (w 0x260410d85d10b5e 0x11c437b8bdf0a26 0x24d40ac88ef1c22 0x22f426188371346)))) (q (q (q (w 0x211457887eb112a 0xe847f38a73107a 0x29ac088806114e2 0x29f41a78a751802) (w 0xf3c0128a6d13ba 0xe9450a83b914f6 0x29c21eec0eb043e 0x1a4c34f8a730742)) (q (w 0x24d4285884487c3 0x29c41a581111fce 0x300403083dd14d6 0x27740128a6d07c2) (w 0xd3c1dc8a7b079e 0x87c07583a5142a 0x115c435836281d7 0x2c845b043a58b1e))) (q (q (w 0x25721dcc95d0e8e 0xee42a383a516c2 0x3ae18a80eb12ba 0x1d1c4ae8b2716c1) (w 0xee6088857a874b 0x286a1e7c0eb1559 0x2a021eec0eb050e 0x1c4438983830772)) (q (w 0xe242de8aa11ed6 0x2a941a7836704f6 0x2a44414814f13c6 0xe0e39988d1198e) (w 0x201c47380e10f4d 0xd2c295807f0112 0x65c037893b0456 0x261c0878f7719ce))))))) (q (q (q (q (q (q (w 0x26a455584f70072 0x218c08880010a62 0x16545488a81029e 0x2a944f183830b1e) (w 0xa1c46883dd069e 0x3ac1d283fb0482 0x29bc1e78315043e 0x235c537406f81d6)) (q (w 0x3eec7618a1480ff 0xcac53640898212 0x3eec3a78a150e7a 0x22442287eb0d5a) (w 0x1fc53d4089840a 0x2260448981077a 0x3863f28be714e1 0xf84084883700c2))) (q (q (w 0x8d44c08a6f126a 0x29ec1a789dd0462 0x3ae037808900fe 0x18408880e10935) (w 0x27746008a6f14d6 0xf840128a6d069e 0x81407589a3028e 0x29ec037808913ba)) (q (w 0x1c2c636406180fe 0x126c05e87e481c3 0xfb425740bd8222 0x43e1a6839301d7) (w 0xb8413983e9071d 0x237c6ce86c717de 0x208c46587a910ca 0x1ed442188470852)))) (q (q (q (w 0x4fc0a2810f187e 0x93c08880bd027a 0x355c182410f8c5a 0x20dc41f8c3e843f) (w 0xcfc2688935069a 0x2f4087813d1346 0x93c10f8a6b0222 0x29bc538867514e6)) (q (w 0x1cfc7aa874f19ba 0x1fc53d8061142a 0x814522808913ba 0x337454a406180de) (w 0x171c22d8a9303b2 0x34142a381110002 0x3994287407f850e 0x3d8203fcd0500fe))) (q (q (w 0x1fe1b3807f05a2 0x27844ea819f13bd 0x8d4496408993c6 0x31b43f6838b106e) (w 0x173c5848531112e 0x2f61028111033e 0x1f0c01c86091451 0x31b43f285d90ab2)) (q (w 0x44429887cd032a 0x2a0428e8367040a 0x2f41508a8e8073 0x2a4201cc06f0072) (w 0x87e5b5810f8f1a 0xe2115c10f153d 0x1fc1b1822b0e72 0x2f450d403980c2))))) (q (q (q (q (w 0xd8c1158039142e 0x3414037806100fe 0x3414044403980c2 0x18403f803913de) (w 0x399403086ab1a8a 0xacc540403980c2 0x1e341028a910a3a 0x2bdc11889a680ff)) (q (w 0x81450c8a7f130a 0x67c57b87c28113 0x286a05ec619040a 0x22405e82318f1a) (w 0x2ff4378407f80fe 0x3eec03f40bd8df2 0x188203fc1f700ee 0x906003808504e2))) (q (q (w 0x20b42e880a106d5 0x2a5c53f8a911272 0xe2419583d7017e 0x211457887eb070a) (w 0xd3c0848375107a 0x2240008982817f 0x91c1388015017e 0xc0437b849f0c42)) (q (w 0xa7417b8317077a 0x205436882730482 0xd1c3558367040a 0x7dc2e38c231686) (w 0x3d8c3928fbb00ee 0x2f424f83508113 0x22205fc3470df2 0x79461180bf0d92)))) (q (q (q (w 0x1aac037807f06c6 0xe45a181f700ee 0x4547407f80c2 0x3f1a044cf6316d6) (w 0x2c2444b87ed1eee 0x2a7c5478aad0222 0x1dc355808906c6 0x18401c807f03ee)) (q (w 0x8201cc06f040a 0x2c9c4b0845710d6 0x39945b0895f0b1e 0xe4030c95d0e8e) (w 0xacc4c34039862a 0x1843c6851d076a 0xd8c3558d45040a 0xd8c30c85671cca))) (q (q (w 0x265203fc5671cca 0x28a41da814f0566 0x1841b1807f151e 0x35147328567040a) (w 0x18610880250d56 0x29f4537802506a9 0xc54037803900c2 0x2dd46ab832080c3)) (q (w 0xdc203fc74714da 0x39945488a9f076e 0x844030807f1a0a 0x79a01cc3150072) (w 0x1282030c34f0e6e 0x25c5d0407f88c6 0x79627386d48113 0x2ae415a88d3137d)))))) (q (q (q (q (q (w 0x79e02e8ac313e2 0x1be20fbc4ad0421 0x90634586c9135e 0x29ba143c339095d) (w 0x25ba150ca7d0f22 0x174c4c142b38096 0x1e447dc42b58b9e 0x8441db82e18cc6)) (q (w 0x185429181be8603 0xc8601282a8860b 0x322195c0251521 0xe640fa80530a56) (w 0x2a438f831f0dee 0x1d0c45586e3052e 0x1e444b840538d2a 0x393c6bb40c992c6))) (q (q (w 0x424320898b09a6 0xdd438483530222 0x209c12784bd11ea 0x23ec56e89050f7e) (w 0xf412a88f083eb 0x25dc316821b0212 0x7d44f489d913ce 0x1fb43df8add174a)) (q (w 0x1d2448288fb11f2 0x278c0fa8748807b 0x3fbc02e8de5007a 0xf625782f7077a) (w 0xa5c30b84650641 0xf40fac6950dc6 0x26fc551403d895e 0x20f45d287911bca)))) (q (q (q (w 0x6cc07d836f03ce 0xd9407184c5011a 0x1b3c3b98723069a 0x5d42c1844b0c66) (w 0x3fb2046c5910e8a 0x79e18283930b66 0xe3c5f88273011a 0x1d140dc85bf02ea)) (q (w 0x32421884fb0642 0x23625781f5066e 0x10c40dc817503cd 0x3241908745066e) (w 0xa8401e808d0d86 0xf618084af01d6 0x1bc4388871f02a9 0x1a8436480230cca))) (q (q (w 0xc041b382a1007a 0x12bc19b83bb01d6 0x5dc262856a8047 0x8f419e8bf703aa) (w 0x2143648267017e 0x14c5d188571fd6 0xa24503888f085e 0x8c357885b0a5e)) (q (w 0xef425783ab066e 0x3ac18083670542 0xf65ee85528047 0x2a42029c78d1481) (w 0x32b451a408d8002 0x3263c78a8e817f 0x28dc51885db145d 0x5de2f48c5c82ab))))) (q (q (q (q (w 0x6e64c085db1311 0x8420eac5db156d 0x1c1c30341418282 0x6e44a541e78812) (w 0x5560aa89568373 0x7d653e85db12e1 0x95623c80391819 0x108c343824f03cd)) (q (w 0x1b84235861683cf 0x40cf8020852f 0xa8627b8994833f 0xc160008b090041) (w 0x1ed21a8c4790071 0x15721a9c34f049e 0x12a21aac53d0b16 0xdc62538617171e))) (q (q (w 0x21ca046c08d1501 0x36321c1c7c909fa 0x1ce4659438b82de 0xe9609e8f008733) (w 0x277a069c53f01a5 0x115a1dbc9dd0846 0x185a1dcc59b0b1e 0x53c6e143cf809e)) (q (w 0xf86005841887bb 0x136026805906e1 0x41202cc0b31525 0x2ce2fb844d15da) (w 0x29ea082c00f07c1 0x29ea1b8c3630b1e 0x28ca1b8c3710b2a 0x1fac0cb43e18f2a)))) (q (q (q (w 0x6341c443e5909e 0x20745c48af11fce 0x1d41a78c8b103e 0x130c5798672831b) (w 0xe451743ff828e 0x109e1038c168813 0x10a60008cc90041 0x1d9c2ef80ef0abd)) (q (w 0xed61da821081df 0x1e3420585b913dd 0x354c625834b046a 0x27c401c825f12ee) (w 0x18a424187ce8857 0x1ebc5d288b71032 0x5144468b4700da 0x17446a68d53027e))) (q (q (w 0x4fe10986791a9e 0x24a46258c451ae5 0x4fc4bb85a70472 0x312410985ff13aa) (w 0x1cbc4ec842b1332 0x33744f3867913e2 0x7b209fc1110072 0x7bc32741458a4a)) (q (w 0x333434f87110cca 0x4fc156442b99ba 0xe423c89df076e 0x355c4f0413f92a2) (w 0x4fa1dbc9ef004a 0x278c1db845b1cc2 0x16c4276413f93de 0x26bc37c86f10a06)))))))) (q (q (q (q (q (q (w 0x279434f8ea70d92 0xe423c89ef027e 0x4fe4f889e30f1a 0x8421dbc6db0f11) (w 0x4340cb40d781ae 0x1a547a8442f80da 0x10ce4d7840a8863 0xf062cb84390781)) (q (w 0xe8a09ac1350421 0xf8c4f143a38376 0x278c09f804287c7 0x842021c3e313da) (w 0xd8410841298252 0xd860b98dea827f 0x84212dc25b0421 0xe9c108437d86fa))) (q (q (w 0xece1d98210874f 0x4e2098c1310421 0x47c108413986ce 0x4960928210823f) (w 0x842096c12d0421 0xd741084137826e 0xde61bc821086bb 0x8421d7c3af0421)) (q (w 0xd9c134426384c6 0x9c61b3827084d3 0x8421e1c3c30421 0x344c10843e397aa) (w 0x115e695821088a7 0x84222dc4c90421 0x1614108445d9ae2 0xeb61d6821088c7)))) (q (q (q (w 0x84223ecb3b0421 0xd9c79f44819dae 0x12167eb82108907 0x4ea004c0090421) (w 0x1e1c108413b86ce 0x12361b388ac8913 0x8fa019c0330421 0xd9c168423f86ce)) (q (w 0xec61d8821085a3 0x18f2249c4cb0421 0xd9c19e449f86ce 0x128e1b38c38867b) (w 0x156a013c0270421 0xd9c0e144a586ce 0x11be1b3846e8387 0x8420b2c36702c9))) (q (q (w 0xd9c0ae404b8096 0xc1e183821082bb 0x842159c2b30421 0xb2c108422d845a) (w 0x22604482108597 0x10aa108c3350421 0xd9c1e0433586ce 0x7260e48a8a86cf)) (q (w 0x5841ea83db105d 0x58600287af0fc2 0x1b021e0c0710975 0x9d61a7838904ea) (w 0x10ae2a687070cbd 0x1b2c37c84d90ca9 0xf961f283888953 0x9245f083d704e9))))) (q (q (q (q (w 0x43c54e4275849a 0x333454f82d107af 0x3332256c29f1f3e 0x2612168ca9305a2) (w 0x382c4d3825f161a 0xe41bd881d15e2 0x2a5413d834f0e6e 0xdea256c4ad19ba)) (q (w 0x210c578882304ea 0x2a5c13d84ad107a 0x337454a8737149a 0x8d41e08938895b) (w 0xd1c12f840b130a 0x2a5439b8be10792 0x29b425689e119ba 0x130c4d388450fd6))) (q (q (w 0x12d65b5883d15e2 0xf0415e82f91271 0x211425a87eb04e6 0x12b44f086ad068e) (w 0xd3c5868a6d16d6 0x81c57a42f9930a 0xbe44d383dd07be 0x1cdc0c58985061a)) (q (w 0xbe65b58cdd152a 0x11e417c83bd07ad 0x2a5217ccb6b0072 0x24320e4c1c90002) (w 0x12e21ebc5b309b6 0x2aaa091cee70246 0x401043dd804a 0x12b638a837c8043)))) (q (q (q (w 0x2a8a25ac7970041 0x12d44f18aa11152 0x1a0c344856708f2 0x286a25ac0030cfa) (w 0x2b4a25ac4b51bea 0x130655484bb8aea 0xeec56844b5896a 0x13265698aa90f1a)) (q (w 0x35419283d90745 0x14d421280b90f52 0x154c081870b0e06 0x22d43ea8b4717e6) (w 0x17fc31488c1116e 0x1cc2e881170a3e 0x1e3427d8ad08173 0x2f1a06acaa915a6))) (q (q (w 0x17fc05c862908aa 0x27b4340807315a6 0x2f4c0208abf1f8a 0x264428f85d10992) (w 0x8ec11b8aa9128a 0x297c0ba80d5040a 0x2d1c20840738e8a 0x1cc54d40b99712)) (q (w 0x1ce56284b5144a 0x35613c81570711 0x9e616288090579 0x10dc36586a10c99) (w 0xc41788268864b 0x1c4c638864d0ac2 0x7fa1c4c74d0e22 0x12b43a841ff8d42)))))) (q (q (q (q (w 0xe8c38986ba8747 0x3d8c3ca8b6a87b3 0x10465198a9b1522 0x9e221bc8cb114d) (w 0xef44c242799e92 0x3d8c54d44b58ba2 0x9e47f582708997 0x1ab4276822917d2)) (q (w 0x8b40e28433068e 0x104466e8ecb106a 0x8a654d84cb0e7e 0x2a7454d821f0995) (w 0x19e4074421f8452 0xb1454984b5048e 0x13b428f8e450356 0x3d4c0e283470d5a))) (q (q (w 0x1e3454e8ecb0072 0x8ec11989390882 0x132c5b5821f040a 0x337454a818b0822) (w 0xb42074ca911536 0x2a541568a99185a 0x2a6c07489e119ba 0xf8411b89850357)) (q (w 0x8ec1f041c59522 0xf7c0e2421f9272 0x21e43e4821e838b 0x108c24489eb119a) (w 0x69c0d086751526 0x1d3c6668e451726 0x337454a818b16ee 0x1cfc07489e11522)))) (q (q (q (w 0x2a7c54d81c51432 0x8445bb40e9953a 0x2a4460280e88343 0x69e6b48a9081d3) (w 0x3a44d382331466 0x7165a38eba81d3 0x10cc50c83c90355 0x2a7c3c68a9d09f6)) (q (w 0x69c51980e91522 0x2a441de80ae81d3 0x3a44c281a71466 0xb4a074c2a9015f) (w 0x165c48441ab8256 0xd9a108c9bd05ba 0x148c082421f8d42 0x14fc108822989b6))) (q (w 0x41210fc21f137a 0x2d4425384dd09fe 0x1c742cb84390d52 0x8444de82dd0a7e) (w 0x21f843e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16979255381),(1,66527433515093),(2,1805979735667294212),(4,959372834844647476),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,11073994836),(12,3837386693622234521641),(16,8322211925),(17,1139516820878729288),(18,2072663),(19,972894630654926900),(25,9187509989583680249908),(27,711654512695975969),(28,16711688264),(30,1481734860644581396),(31,657599221734514753),(32,9076667379610174193814),(33,1376296),(34,6653432566578965862610439078215684),(35,31133566403653505653219348),(36,1035953267077488745),(37,138548733771828),(38,574474001738252496559116836999),(40,8560262142083443753095),(41,1135012667737251904),(42,31133049917338539434254358),(44,68916667879307815548166169),(45,69219231389185426411004063),(46,1035953269896061033),(48,31133566345106709893292054),(49,267917366081851534907446259885672749303423917843750916),(50,1035920281392980064),(51,3800484176835083935785),(52,869296994207924383),(55,136902150979656),(57,5030515472806618623608389731000351),(59,136903493492905),(60,65894427067769522454855813),(61,7969714099905612619911),(63,70125667467950870096281735),(68,8449514115398290841652),(70,139102583947360),(73,869264000939163672),(77,7969952822025367265413),(82,139101174235295),(84,127007486189744),(85,983009019136208714960300400665),(87,117658012811350),(88,3914977999496187675971710406951044),(89,31435650370187261385031688),(90,389300641935207681905832873525591345864708),(91,7932969247040450429078),(92,1878051627853062164),(93,299617156655992210732762734612),(94,8707908164361785835694),(95,12885925984),(98,16644571233),(99,1004423127856300062),(100,116556621840449),(101,131407076245678),(103,6235476935654773530676),(104,8486204919017993150497),(105,986407079945412756),(106,93696104699460626541699079),(107,1121513416479154228),(108,31133566426180849974550569),(109,104465885880343),(111,138553297854620),(112,27808430027330176501858324),(113,981902929958609095),(114,6510272577),(116,14362550358),(117,139101174489271),(118,1121518367771648213),(119,626464763342037829934531534982),(120,609134811717862121814629720211),(122,2393579379407060383555913190260761),(123,36574359943347429649391641),(124,968374535333118078),(126,3984960646211910934569),(127,15570960575),(128,93096623194273017586163732),(129,841831266642862133021270769670),(130,981900731069595794),(131,7563953288127307718796),(135,117656268021846),(137,139101174227097),(138,8523427206229543993549),(140,126450683093057),(141,1139532216055480416),(142,16644735060),(143,84122639949876),(145,544758907139062834766384636038),(146,117107988783156),(147,93393873465262491872837670),(148,86321931657268),(150,84122639835188),(152,117108257234996),(154,117108525670452),(155,117107988668468),(156,5756068780064155664437),(157,954848892909838389),(159,12013690932),(160,8412152194057900466201),(161,12618036865012607639574),(162,1139540461989929105),(169,983027758704023976658424029188),(170,564564738362135384879714967593),(172,1139538262832316561),(174,4706086068968265568331063597539381),(175,1024121),(176,144294014114227627264418196650797851262980),(177,212945636025492529259076435972),(178,702645114753835061),(179,4685864846376405737503),(181,389329884951174371177438964367626783047694),(182,105561572778071),(184,255041945254959779763485745174),(187,9335174015816043831444),(188,314464578408531934399791570964),(190,127008962699471),(191,1121514519010779269),(194,9297978721614351212598),(195,9076784491345179041942),(196,13872978474104242774134),(198,2393574419183758345369718553321497),(199,7181353014),(200,196266382622740),(204,136904567357655),(206,36574359943352377787457574),(207,3579060210200169848857),(208,1121502422369509428),(209,16711753881),(211,14362001473),(212,139103724937380),(213,8449568167941815640217),(215,4685864854622742921247),(216,1076479072627450006),(220,564561109961182881686277660700),(223,1062972121566273712),(224,16711139430),(225,574473094121338893473657421877),(226,15385039471619370197012),(228,9335088446873300566118),(229,67103315912816914783772817),(230,9335052420825128099997),(231,4827783005190447967763901656973446),(233,9335097462319429984424),(234,623990693146725068796143673369),(235,103669226418631032005124134),(236,31133566480215799031472148),(240,8707908164362255843521),(242,1135037413527888044),(243,3726625148993387438100),(244,869295344135168145),(246,1139540462057152705),(247,127558785278117),(248,60450940024156627608608793),(249,886458763716739102561779728391),(250,60451899358438950529572905),(251,106115154313268),(253,999917878961578119),(254,30527775260712291088408584),(255,69219046926241691201503365),(261,115457101777677043888709694),(263,3800421132487614603289),(264,8449568168492041576601),(266,1035927981531652233),(270,99135754491495030840303621),(271,8449568168491571421237),(272,10330505479785952755729),(275,250091696365813768841123405844),(276,8154442781310892712082),(277,14362320982),(280,100064081977398),(287,626467786025566774629265080373),(288,1139537714687377601),(289,1387155418165714973),(290,1040449724912705683),(296,107598235323386772274356229),(298,136902687563873),(299,977398225181523992),(300,8456740929),(301,95119098552372),(302,1121514519009992725),(303,12953313437),(304,136904567349461),(305,125905424130100),(306,869295344135151761),(307,125907840344240),(308,774711505958502453),(309,8191322758108935544991),(311,9076798001594171441305),(312,1026915284114505781),(314,421971238869983576702597875999341021536281),(319,93696104915636158239940630),(320,114912857423888),(321,12953436212),(322,8523395679382884892825),(323,76472232805442658157863048),(327,9335083947122031706276),(331,1044962121573064870),(332,102770058298488781589946388),(336,47152756107473800789401650),(337,4464580470439084851220),(338,9335097463419545591984),(339,869283245211238424),(340,14362288214),(341,1955517018993661739016),(342,16980123700),(343,954829647966298196),(344,8449599694789079015577),(345,138546787024920),(346,954848891298914397),(347,257515709381291294091886362632),(348,574474001627504458328219648134),(352,8523368657784918974599),(355,869283249305419806),(357,9298118361792853803060),(359,1035953266741813344),(363,250093206342352544623625445398),(364,7969952812676565639318),(365,55010773916964935329677332),(366,950370032562618505),(367,12483674284),(368,2064505),(369,2454463747326773778158466527076372),(370,255046176679795866753950859272),(371,106115691282591),(372,37480722203628425615786021),(373,8456429633),(374,9298113844446847803421),(377,12618104421206980812825),(378,14966956190),(380,616568798629556285809763983385),(381,569498361015992970395286675485),(382,108202919607636518030991401),(383,125352714993761),(384,12953002036),(385,106115624206369),(386,1531277205459083284),(387,959367336950964276),(389,129757942767783),(390,7895909108658213396501),(391,1030041071399455274237604077588),(394,136902150922312),(400,16980295801),(401,59485508650031222213458178638443257922),(402,125909249663177),(403,14362329153),(404,1035953272043544681),(405,16980295776),(406,69218862422775455957721223),(408,118209782268051),(410,1121526064956637237),(412,7674633752569565028488),(413,7969952822022145908869),(414,5756068781163868618805),(415,1139516820879040657),(416,12953534641),(417,3210012722242485690388),(418,69825498636373),(424,16711753921),(425,257522057164172480027539349524),(426,1121517267924459716),(427,1135033558458220641),(428,1044961022799651021),(429,12885893216),(430,12282388532),(431,9298230997419579277484),(432,8523364153085175996551),(433,138552828133500),(436,819723306197762076),(437,227796987340456418969676578828),(438,31133566489232894025179177),(440,1135044009858662472),(443,1589824000480419869),(444,98417364869172),(445,89464311009554755215458329),(446,97867541938228),(448,66498779337617298539855896),(449,17282012708762051217952512947041632273),(452,616564265711238705781526560821),(453,7969961827575153287321),(455,104465886920854),(458,8523364153085176357047),(459,1035937873914699881),(460,12618009843415648755743),(461,14499438108649850052614),(462,124809201172684),(463,8191210140077751648279),(464,463926290647785513),(465,1121515065478119476),(466,9076770979996205965335),(467,12953542708),(468,12953436317),(470,106113543577652),(471,16980074548),(472,8560320698774203703348),(473,12953428020),(474,12953296948),(475,4259615216634865371870020713575019373090258988),(476,9335174016915488710680),(479,1139538264443338916),(480,10330505473189151449105),(481,16979828788),(483,93696436884977388666396697),(485,671105619348324376),(486,16912425056),(487,8781695141206178209927),(489,299617156655902133792211673110),(491,9150589484786903531640),(492,616568799330636213230876393524),(494,8322285655),(497,100616321007668),(498,292170473846215003929512673288),(499,7969961819875954598024),(500,106115691372716),(501,16979968157),(504,12618104422856248205331),(505,8523364151435908800665),(507,1121489227089125521),(510,14647012049144898576388),(511,314462462345625762575249825817),(512,544992185599828041),(513,31133566376633007601950749),(516,136902620020800),(518,13208364209366677250121),(519,959377231817392261),(521,50478740939424735659728916),(522,108311694327940),(523,109411205955716),(524,116008275722372),(525,124804368744580),(531,16624685514200497409671188),(532,1531271707766267924),(533,59489849122827325449165343867925741588),(534,702614322790277145),(535,10330505473188882989061),(536,1071983719337238694),(537,139101174481056),(539,15680200893645992788004),(544,117658348167263),(546,584377824689800799288105926788),(547,1026932878649892996),(548,12885942397),(553,7969952822025031721012),(555,97868145918004),(557,16979968052),(558,968380035038961716),(559,71335183677961896652873934),(560,1108012517094449353),(561,7969952822025367101492),(566,8191327264457945718919),(567,66196658576715272812552245),(568,981897982156275784),(569,1035941177416278150),(570,35667259745789626152296489),(571,1035945575865442438),(574,1121500773101920308),(575,959380530352267398),(576,8449599694788474642484),(577,70126147096801535897665589),(578,9187523500929902125108),(581,7261914762440218286556985017573444),(582,702645110458195989),(585,1044961021926613044),(589,10330559516384881221654),(590,69823435981488475943780484),(591,75264081897717704300724277),(593,92370050777141),(594,9297843628468399939605),(596,1044961021390094500),(598,135800693096500),(599,16980123822),(601,138552693219412),(604,112709740839044),(605,136347495702615),(606,1387164214124494889),(607,113809252466820),(608,16643981399),(609,11437553313092724842521),(610,120406322233476),(611,12544240880419607224340),(612,136352395272312),(616,9187347844052699832470),(626,139103657705574),(628,12214804599),(630,1139547610292060360),(631,138555109138552),(633,206716307038249),(634,250079908047615781915729231880),(635,4612068869479248314397),(636,564566552341255224669725327508),(637,139101174423712),(642,106114617499808),(646,314467903544966811121101479977),(648,299617156655848088947147309073),(653,139098758037568),(668,107598382910852910686052425),(669,9076667379610442629270),(674,12618036865012607426579),(680,1121523858953519201),(682,1062963875161890992),(683,8486529181490973843486),(692,65289927048272686871511094),(693,9335034403677772824780),(694,1540282755446259734),(696,1130522268155822230),(697,28412966809682178847457300),(698,1116962534630105175),(699,125351037247553),(700,138548666638360),(702,1035953267010379881),(703,999917878962077846),(704,9076667379610442629286),(720,74356907868126719641895062),(721,968382234062151812),(722,250085952787434856848778534932),(723,106115154313373),(724,12986944727088527310875),(725,968358042658701408),(726,990910679572783251),(727,56497869158021764166160151371535556628),(732,139101174489247),(735,968389931113570457),(739,1139528367697477686),(746,255041945365640239257001074710),(749,3726625148993387438105),(750,990910129817329812),(758,1004424227167240348),(762,119688342092277903713206338),(768,70126147164368727669645445),(769,1139548159443722414),(773,9297807599672186118169),(776,4989943235028163120981304092057673),(777,106115154288793),(779,1071984270166769830),(780,116556756394068),(781,1139516820879040665),(782,255041944922882352690147565590),(791,10330505479785952739345),(793,15436906723),(795,1139529467276009619),(797,9150287688079015387221),(799,69521167687169556727668870),(802,1139538264443338925),(812,9150242659781672165473),(813,83569393803288),(822,7932969247040450379935),(838,30527332484806378459922440),(863,1134976381840236629),(878,1648378493358686254),(879,1648386740299874350),(883,131407076188334),(893,1135023662853529684),(902,3578907068569640706070),(909,89464348038147043567673352),(937,136904567349449),(939,1071983720276877513),(950,999917329071923353),(951,2535558723118196651330077731618838),(952,702645113209921557),(957,3579060193707361017881),(962,702645111196655637),(977,1751936540138848260),(978,31133566511758590756855830),(980,1787965337157812228),(983,1823994134176776196),(985,2150158270771006118234128973406212),(990,3514653),(991,3547445),(1000,9076653868810755031091),(1003,14352044320389790793794),(1005,1040457422299799716),(1007,13134545706772720951337),(1013,3514649),(1014,3547417),(1017,58336611337101117405700117),(1018,3416349),(1021,3547421),(1022,3383583),(1023,1108016912255041711),(1024,3514655),(1032,1139536613296603300),(1033,1387137825308483604),(1040,1135032458946576481),(1041,3481897),(1043,3547433),(1045,14942340130748496445506),(1047,1819512527466643500),(1051,10330613552982870097937),(1052,139101173956636),(1056,3449141),(1060,9335169515514951745656),(1064,3547447),(1066,8412584547317232926736),(1068,8560320698775009566884),(1074,13134568225872583925796),(1077,83571273113624),(1078,108202698242201285109932073),(1083,3481929),(1084,3514697),(1086,968391028141875336),(1087,1026900988382969956),(1089,900800198816596040),(1090,954843394345042004),(1091,864771401797632064),(1096,36572293687334791633207316),(1098,3514709),(1106,1134987379439861884),(1107,13134550211474074664996),(1111,8412399899736201928725),(1112,80273342496894),(1113,702630816807034901),(1119,963850593599782998),(1122,1035908187637710950),(1125,3481957),(1128,1491011),(1130,762603103169222970812420751366),(1134,684627416702812184),(1136,32039670540121858879045636),(1139,80273342496864),(1142,1139531116745236680),(1143,139104261824705),(1145,1387155418434150425),(1146,15385052987364913618985),(1155,4575283464424686755886),(1158,1117012568181407864),(1160,103367843486942513972305945),(1161,3383679),(1176,129757943029936),(1196,548888),(1205,106389051217826614903824401),(1232,711649014467035166),(1239,16980123825),(1245,1031445275377049801),(1246,1031441426146336915),(1252,7969961830873688367239),(1254,1031442526463713481),(1259,30225949719762040749342724),(1269,107598198429891477224464425),(1289,207261499015188),(1297,36574359943365023043592217),(1310,702630817612669013),(1323,1026930674659663941),(1328,1116972980930379896),(1330,1026930674659958889),(1339,1139536614974365892),(1356,11437445230550093045801),(1374,8449599696438547423365),(1383,7969952790685863182469),(1387,12618036868861838114889),(1388,12618036870511105556559),(1390,3416421),(1391,28412966809682178847457288),(1392,3579060201952221798408),(1395,1387155418165714969),(1396,3383639),(1400,3383607),(1402,292172589650934328110566522900),(1404,574473699433001609407595872390),(1409,9335115471769868869780),(1410,11437512784544503603222),(1417,139104798736604),(1425,272378244514564324466885181462),(1428,1031444175731146949),(1429,2531613),(1432,869283249036984350),(1434,8296352310013454361379438493581316),(1435,389300641935232441916208542080267184160785),(1439,2548021),(1440,206716709838952),(1443,3416405),(1446,15200554017583746646048),(1447,1139538264443338948),(1450,8523368657784919367830),(1451,3449173),(1452,227806659927749071908561387532),(1457,10201079832),(1458,7969952819276588228756),(1459,1873515038850056200),(1463,9150274193224595308596),(1464,262470492037476332793191841836),(1465,16711876823),(1467,16711876791),(1468,126452360855617),(1469,968384434159108228),(1470,138555109081185),(1474,9335025395928627650708),(1475,959350843269759072),(1476,3416373),(1478,702645111263600673),(1485,1044941227764777096),(1489,905329639316308121),(1490,3383655),(1492,1139541563179573456),(1493,7969961814377993674887),(1498,106115624149152),(1501,905329639316308104),(1503,2531625),(1506,1950114167680049193),(1508,6494042136800291659911),(1513,1040437629076996246),(1516,38386973855493776128655380),(1519,1139531116677685405),(1521,11437553318590417379366),(1522,1387164214258737193),(1524,1139516820409344160),(1525,3514711),(1527,89464348029142593159110694),(1528,9334921796641235320967),(1529,12544222866021097578525),(1530,864774699862466584),(1531,9335083944373252595860),(1533,107598124629397786098835497),(1536,136904768676053),(1539,1139531116745236676),(1540,28412966809694825110355993),(1544,116556621946964),(1546,154485075124244),(1547,2029380556482165260308),(1548,100063947530294),(1549,684599925623136277),(1550,1531274456545517588),(1551,13909259409475521249300),(1552,1139497577679945758),(1555,3209981195944173182996),(1558,93997782959210404992327709),(1559,8560262142083443769477),(1561,11363577185613537116185),(1562,106114214781085),(1563,100064081944630),(1572,38386973823950984403214361),(1576,864776896871931929),(1582,1121517267924459668),(1583,10367601642015057035286),(1586,7563957791726800871560),(1587,1135012667737473121),(1597,119860593524862),(1601,11437512780696078565398),(1603,10330505466592283009046),(1607,89464237222577360865640473),(1612,1121531562716471449),(1613,136904768561305),(1617,136904768675993),(1618,1139547058119573532),(1621,170977615298580),(1622,8389394497),(1623,124825649627337670324174870),(1624,972895731307806868),(1629,130857454641328),(1630,1337586683192967176),(1633,103367843513964111937658905),(1634,31133566403654604560826376),(1637,12544348967910376710169),(1638,16712122597),(1643,9076694401208206639236),(1646,2040039),(1647,12581147876616525348872),(1648,9150553435095270719608),(1651,10330568516986596392967),(1653,7047444454062500708488),(1655,31133566520768538924982345),(1659,31133234447846165530722324),(1663,3481959),(1664,1107986125592780823),(1666,16711868617),(1671,1035937876733272169),(1674,12101951378660031799304),(1677,6896281739058667973788143892611076),(1683,105561505669184),(1688,13208332683068834390054),(1694,869295344537821334),(1698,16712007863),(1700,14905446628855839596585),(1701,136347831435361),(1702,102762421323924269040902169),(1704,27808430103891370167140360),(1707,16711868629),(1711,7674633752569565028492),(1722,869299739899117598),(1725,1062977070777794597),(1726,9150589481488032718968),(1727,16644022392),(1730,136905708183753),(1736,9150553421901131186296),(1738,37480722203628425615786028),(1741,8523395679932775022793),(1763,16912425057),(1766,138546921611329),(1768,1783493629475127345),(1771,990910129817288852),(1774,99135754491495030974652441),(1777,107599010100150317097787465),(1778,15301812324),(1781,1040449725718405270),(1788,1062977069167222960),(1793,16913465464),(1801,138546988712001),(1806,886400735277397600362400391175),(1807,16912220225),(1808,136347495702593),(1811,614083549412826601206813065336),(1812,4464643547771903033364),(1815,238047958835236),(1817,1040453574143418569),(1819,8523368657784785150088),(1820,1117012568382709880),(1821,1135043454063018081),(1822,109957672927297),(1825,68916741670855888258367620),(1826,1121515609998917656),(1827,1121514511225487425),(1834,2941239),(1840,16711868569),(1842,16711852233),(1843,139105000005852),(1845,100063947268150),(1852,4990042280206309504225034221305990),(1863,126456051982423),(1866,9076770979996407218326),(1875,139104932896988),(1876,12885925952),(1885,12544240884268099248148),(1889,169328482099220),(1890,1955580069388444942356),(1891,990910679573217413),(1893,136902687924377),(1898,12544222866020157857817),(1908,16912449601),(1915,8449581680390569533588),(1916,138546787590241),(1917,9187523501482879549592),(1920,9076770979996205965462),(1923,609133904986603922695329661078),(1932,9076798002144061571207),(1933,16712007895),(1934,1121518367436087431),(1935,136904768684247),(1937,9076770979996205637767),(1939,1139541011276013700),(1942,8560081976655523029127),(1943,1139528917520589001),(1945,8560262141533687939208),(1947,1693419988264230953),(1948,70126220906298579530875015),(1949,1130525566757953671),(1950,1062977069368484009),(1953,1693419987123232809),(1954,206716307046455),(1961,16711876777),(1962,16711983287),(1965,7932955736241568268438),(1969,16712122537),(1972,136903493345433),(1980,8389599328),(1983,16644022368),(1984,122610379243678),(1998,15237433991081979469849),(1999,8412679160296561352741),(2001,10330415389101976133654),(2008,31133566520765789206003734),(2011,31133418915280303409061913),(2012,138546988916832),(2013,16711606441),(2021,13135149190774271000612),(2023,136905774579814),(2029,119860593524832),(2030,136904768659609),(2035,11363649242107862130708),(2036,11363649243207575085076),(2038,139104060407987),(2039,15436030071),(2041,954848886466486293),(2059,8120959041),(2065,968378385771577497),(2066,2576128492272046993798198600974340),(2069,89464347903039054343864345),(2070,169335864074260)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2755963 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x84410f82290901 0x3ce2108c9bd0a7e 0x20c20b421f8d1e 0x127a041c4ab0942) (w 0x298420d84a7012e 0x10e422989bd082e 0x1a842cb82110136 0x114c76583888453)) (q (w 0x10e435085970422 0x8a400785df1c06 0x20c29182b109b6 0x165c108809b0d42) (w 0xb82114c439137a 0xac426d800f0bbe 0x26c35080830a46 0x165c1088229137a))) (q (q (w 0x25c11f42298872 0x131420d84a70bde 0x20c26d8229082e 0x6ac158809b0d42) (w 0x26f42cb821108a6 0x1b2422f40838872 0x4a0d5c5ef073a 0x85c15542118f22)) (q (w 0x8444c3893b12c6 0x216403b8e03048e 0x17c35080830a8e 0x36145be40778a56) (w 0x2aac01c80be8453 0xb8423c82291552 0xa404c80770e22 0x14fc2ef8ef701f6)))) (q (q (q (w 0x136c29585230356 0x20c21c84a70942 0x8443ed40778d42 0x159c01280df08ee) (w 0x6aa04cc0770a8e 0x1a8421c8f2f180e 0x1e5c77c8211939a 0xf3204cc0990552)) (q (w 0x8b604c82298656 0x23c014815d1ded 0x8441e6415d8872 0x380a04cc099045a) (w 0x4a116c6a11802 0x844116423f8f1a 0x37c23b42118132 0x2b4411f8aa8845b))) (q (q (w 0x2a6c01280990a8e 0x8b204cc2110132 0x10e404c87db1022 0x37a04cc21100ee) (w 0x11dc24b85091752 0x84404c8cdd15f2 0x1de350843900ee 0x2fdc38e83250bdd)) (q (w 0x1dc0b2846f1dee 0x4e203bc0830872 0x159438e85410c02 0x20c21c80770aba) (w 0x3ccc00740778d42 0x120c20c8325010a 0x2af42d6871d0a7e 0x1dc35084390aba))))) (q (q (q (q (w 0x1064291832c810b 0x10e42a081050906 0x148c03f40998d42 0x78c77b407f801e) (w 0x2142f385e10132 0x5740ff409980ee 0x1dc04285e10132 0x12fa03bc6a10872)) (q (w 0x1c74082807f0762 0x4d45b28ef701a6 0x10e403b80270d42 0x10640d5855c810b) (w 0x9c35084b9097e 0x266042843900ee 0x1fe03f852700a1 0x34e1d8871d08c5))) (q (q (w 0x34c21c807f0131 0x380a03fc6a100ee 0x1fc21c8c0705c2 0x26635087110e9a) (w 0x129a06fc5750025 0x2a6a082c46703f6 0x87a06fcaa901be 0x144209ac469079e)) (q (w 0x261c49d89e300ca 0x37c09a85791b8e 0x1c8c7328725020a 0x193413183790dd6) (w 0x144295809910b2 0x157407d85b30b6a 0x14fc60384c51dee 0x9c04280d300fe)))) (q (q (q (w 0x20c21c854700ee 0xc8417040278d42 0x25ba028c0270b12 0x162411440778c16) (w 0x2161958fb880ff 0x1fe3c8807f004d 0x2a6a04cc6c905c1 0x1442c485950982)) (q (w 0x4941be4027804e 0x37e25d8a9a81a7 0x2352082c0251535 0x144687413584ee) (w 0xb9c0fc405180ba 0x3c0430a80570466 0x15e0b98f190b06 0x8202ec1110c5d))) (q (q (w 0x1efc121415d8f1e 0x78e13a8c328357 0x18a0bcc20702f1 0x3534263806d0bae) (w 0x2e9443c88950336 0x233c46388cd0fda 0x42c211862d0cf2 0x1b60a7857280c7)) (q (w 0x108c33c84371125 0xf7c57a41fb9d76 0x7fe3998213028e 0x60c14a83f51eb5) (w 0x6fe28081be8423 0x14e2014c0291961 0x61450b421f8cf2 0xad41768992830b)))))) (q (q (q (q (q (w 0x2a3c0008a9e8453 0x43403582aa8003 0x1d465e837a80d7 0x3e7c03a82aa845b) (w 0xbe450c423f8086 0x86c11f8fbb1ec6 0xab41de830d130a 0x69c51980391d4e)) (q (w 0x1d1c05789611522 0x286417c82ac84f3 0x2bc4b08fbb1ec6 0xa560d38a330e8e) (w 0x1ddc1868335047d 0x69c5198039055a 0x261410d829504f2 0x1d1c05789611522))) (q (q (w 0x17a42768058847f 0x9e414a8043047e 0x69c519803908f2 0x1663a380af12c2) (w 0x7720d3c1111d89 0x2e447d409d813a 0x9e67bc804a847f 0x9e214ac2c50085)) (q (w 0xd1c0214279855a 0xac613180428553 0x3a473082791551 0xdf2162c79704f3) (w 0xab402542d1827e 0xb4a162c2c505a7 0x398456982d38f1a 0x9e6162827901d2)))) (q (q (q (w 0x2982162ce5510d9 0xe0a0b4c16902e6 0x1ea176c6870846 0xcbc5e4407b8476) (w 0x2a841a28ab885f3 0xc960b88ac2861b 0xcb6574851f1699 0x26a44c382091275)) (q (w 0x35c7bf4037806e 0x6da104ca810012 0x2404883f70b3a 0x8ec13c85671746) (w 0xd1e3cb8ad2866b 0xcd460880d70f1a 0x12c14185050412 0x1ba104c23b055a))) (q (q (w 0x1e5c5698cdd064a 0x28a455689b702b6 0x5c455143258a62 0x1e2c5548cdd00de) (w 0x1e3450d89a902b6 0x141419a8043064a 0xd2c20583c907f2 0x8ec156804b074e)) (q (w 0xeb413c82090a62 0xe9c1d9806880df 0x12a104c23300d3 0x29ba0afc2ad02be) (w 0x1fe5568a8100fe 0xab4025815f1afd 0x2600480d6864b 0x25244db832d0731))))) (q (q (q (q (w 0xad43c68a29151e 0x10a06bc5670882 0x1e940b8830d0066 0x176429883df02b6) (w 0x261c54089a91546 0x2406b8aad1436 0xc9466e80390346 0x9e40378209006e)) (q (w 0x26156804b076a 0xce0018ac5019d 0x12c6bf81a10011 0x35fa004c15f055a) (w 0x9e40108479062a 0x1bc33f800280df 0x2a02067c04304f2 0x33c06bcb6f055e))) (q (q (w 0x240988279062a 0x35c13c40cf88f2 0x11e400483150262 0x1bc2be803281af) (w 0x9e418a80d70042 0x33c04484790cae 0x1be3c6804a8067 0x2409882d31501)) (q (w 0x2260048131151e 0x33e01082b517b1 0x18244d48b3100d1 0x10a44468ae915ae) (w 0x4a407d80cf130e 0x22429880090262 0x33e13c831508a2 0x9e42b382330881)))) (q (q (q (w 0x35c03489b681af 0x22345748ad70bf6 0x3ec0678aad060a 0x9e404485310012) (w 0xe5c0014069862a 0x98c5cd40cf95a6 0x19d41948d0f0102 0x9e453c88830006)) (q (w 0x195c004811f025a 0xe03480890066 0x22432b8345019d 0xce03482790066) (w 0xc01984011551 0xe13c808900d2 0x1ba019c0810085 0x1d1c2b381310392))) (q (q (w 0xc55182790012 0x3374561832519ba 0x10a001c003064a 0x15402140098d5a) (w 0x184c4c34055869e 0x1e3404940699436 0x2a82034c0690316 0x1dfc2068a1b1eaa)) (q (w 0x2ab4551853115ae 0x10a44468ae9174a 0xc08b8cdd062a 0x1b1429c406f80d2) (w 0x17cc55c86790646 0x256418a8ad71eaa 0x224c4658ba50316 0x1e345618ad91452))))))) (q (q (q (q (q (q (w 0x2fcc4468ae919ba 0x1bc298800300d2 0x2524289896a80d3 0x14145da83f701fe) (w 0x1a7c45983a9046e 0x2ae402a8cf7116a 0x2b5c677815b15d2 0x159c0018441136e)) (q (w 0x33741a28ac30a62 0x15412f82a080ab 0x14c42e78315068a 0x1560018069069e) (w 0x97c4c3406f955a 0x1bc0d780551352 0x1a41a7853109ee 0x93c17640558006))) (q (q (w 0x1be73080ae80d3 0x1ba02ac74700aa 0x1563a380550042 0x1a7c02180d9156d) (w 0x68c53d84511ea6 0x16647b48fdd144e 0x337400183631582 0x2063a38e61015e)) (q (w 0x1d1c7308025015d 0x186454740818102 0x2a8a02ac0550102 0x2260408cdd0f1a) (w 0x2a82040c78d0101 0xc067ca1b01b2 0x3d4c0218b770102 0x11447ee869f0b32)))) (q (q (q (w 0x1d1c02a8d57015e 0x2ae2040c3150112 0x28a4021869f06da 0xc545bb8f531fba) (w 0x33740408ac30006 0x1d1c03780550b32 0xfa41dd8ad480ab 0x1d14791838f0f2e)) (q (w 0x1545698a29155a 0x23b4513406f82e6 0x1bd2040ca1b0f2e 0xfb420386e70d9a) (w 0x6d4040838f07d2 0xfb43018ad08103 0x2894554838f0f1a 0x16ec2ae84470102))) (q (q (w 0x2dec30a8f810a5a 0x3c8c74a8f0105ea 0x1ec03780551e32 0xf9c43e856902e6) (w 0xb5413882f880f7 0x2892040c4af0006 0x1bc03d8745186e 0xb0443e80550ad2)) (q (w 0x35fa037c87d0ad2 0x23b430a407b80aa 0x141c03d8ad10113 0x111a03dc05507ce) (w 0x2b4206bc55d1cce 0x154569878d0eee 0x22428080d703da 0xbd4569878d15a2))))) (q (q (q (q (w 0x2aa41f3807b0ae2 0x35a03dc17300aa 0x21242ae877909c6 0x11b4569878d15a2) (w 0x154554807b1e76 0xb84793877880f7 0x2262ae807b1e76 0x399c0e8870f00ad)) (q (w 0xb8422383bb11da 0xb641f3887d05ea 0x2242ae807b02e6 0x14043bb81ec80af) (w 0x16cc17a8f810bde 0x15c0b982d907ce 0x17942ef800e80af 0x11b404482e101af))) (q (q (w 0x10a02bc07b00ae 0xb841ef80670102 0x2a8c1538aad1542 0x1e4400180830316) (w 0x202033c173036a 0x93c151407b8106 0x19c55c807b0086 0x6cc001808301f6)) (q (w 0x104a033c2e102e6 0x1240e18b9b07be 0x19c33a80510aae 0x6cc07d83e70006) (w 0x2b42028c1730106 0x2b4c554878d00f6 0x100c021406780aa 0x2ad456983df00ce)))) (q (q (q (w 0x1444c88abf1366 0xb0416c80570106 0xf9c02a800302e6 0x241c5f7405180de) (w 0x210c1ea83db1046 0x3f9c448876b09a6 0x3ec09585ef008e 0x19dc1a78cb10aba)) (q (w 0x10c13d80fd049e 0x12e426284a70d5e 0x12744628415082e 0x21f4028887f1342) (w 0x16441f380030106 0x2ab439380f6808f 0x1fa02bca1b069e 0xbf455088d90356))) (q (q (w 0x29bc5d180430032 0x6602b89631436 0x1b240e9828f0889 0x128c02180cf0952) (w 0x11e423980071e5a 0xab402b89630032 0xef44c383ab0682 0x2a8c37283170dae)) (q (w 0x6622584af0dc6 0x1b2479e84971775 0x19f403282cf14de 0x1b8c55183170032) (w 0x60c1c74019895e 0x64011847908e6 0x1b9418d83170656 0x261a00cc4af0dc6)))))) (q (q (q (q (q (w 0x305a02bc96301ee 0x1de410b85b7073e 0x14ac3b3860d1276 0x1b241338f3d1fb6) (w 0x19f403282cf14de 0x1b9455180570cea 0xc74396832b0dc6 0x26a41a783110636)) (q (w 0x3b0c41e8af10986 0x2ab41de89870212 0x15e4b18a1b055a 0x196307860d1fb5) (w 0x14f479780ef01c5 0x10b44b1406788ce 0x30d4021407b971a 0x2063518b4e80ff))) (q (q (w 0x22fa01fc03f110d 0x1e444734083804a 0x355c04140899162 0x131425f8089121a) (w 0x4e2041c8a50972 0x33e2b0855d0bd2 0x15ac682808914c1 0x12fc25c84c50106)) (q (w 0x1abc02140d9914a 0x12fc06c847081df 0x127a06cc4c50972 0x3d8c02140818102) (w 0x398446e85db01ef 0x243439e808110fe 0x105420d80d90112 0x1314041856b110a)))) (q (q (q (w 0x20625f84b9114a 0x2214010814111cd 0x3d8c0218e6111ba 0x1314041856b0e7a) (w 0x229404084bf0972 0x22601280588107 0xee206cc7910ae9 0x332c01040fd8b2a)) (q (w 0x47e28083d681ff 0x2c12094c7f30005 0x12dc08a412b8e5a 0x26e2cb809a822b) (w 0x992096c72d1905 0xd742c0415b8472 0x3c607980f082bf 0x2c2079c72d0339))) (q (q (w 0x25640b040b18632 0x8433c876e82c3 0x96c02141718846 0x676197804282e7) (w 0x10a0d0c6a70085 0x1a5c02141ab8d46 0x6d634e8042835f 0x10a0e1c3490085)) (q (w 0x24402141c98666 0x25604a80428123 0x10a04bc0970085 0x21c021408b8116) (w 0x1f603e8042810f 0x10a0e8c2890085 0xa3402141d38516 0x8de14980428413))))) (q (q (q (q (w 0x10a11cc2910085 0xaf4021408f811e 0x98e15d804284b7 0x10a132c2c30085) (w 0xa7c14d4043857e 0x9b614f826c84e3 0x1962134c29f04d1 0x20e47388b10106)) (q (w 0xfc04082ad1149 0x1b24326869f14c2 0x20c452841b082a 0x2061548264807f) (w 0x20e2c88097094d 0x24120d2c1a50529 0xf7c09542799c5e 0x22c43c6803e8513))) (q (q (w 0x340407a403f91ce 0xd7c178825a8517 0xa3636b82730de2 0x3da147c0090ea9) (w 0xcc401f42918e7a 0xa4a14dc02b0527 0x121c4eb42938116 0x71c25885a91a36)) (q (w 0x39c01d80050fe2 0x18a428b80a6800b 0x238400285f50592 0x225476a8bf309aa) (w 0x1ea457387cb108a 0x66c01d81630f46 0x4441bb80b90fca 0x2cac573400581ce)))) (q (q (q (w 0xec002816303ba 0x44405c87e50336 0x1c2c5ac400581ce 0x6c00e801706d6) (w 0x2d5c4208298802f 0x5c00281db0fee 0x44405c87e50336 0x28cc6828a2e800b)) (q (w 0x86c00240178072 0x15451c401b828e 0x31200eccdd12ce 0xcc028403b87f6) (w 0x1bc5d58b86814f 0x3c0408d8ec70abe 0x14f450d874502ea 0x39e090803e80df))) (q (q (w 0x4f40ba82891435 0x12bc5f2820882c7 0x1e4c51a88ef0862 0xa260458ace838f) (w 0xcf214cce791d29 0x53c030429f9d8e 0xa9e2218cb08543 0x14f40038bab00a1)) (q (w 0x11b406b8b1280a3 0x185206bc53d1e32 0x1b244d780d7037e 0x1c29e80a681af) (w 0x6fe1628a98814f 0x1d4409883d90ea9 0x335c4e4803e8263 0x4dc0bf83e2855f)))))))) (q (q (q (q (q (q (q (w 0x49e225812682ff 0x18541f58fed0421 0x111c27084e302ca 0x3c740678e431e02) (w 0x1cf400680070306 0x23b478f869f0a7a 0x18dc099803e800f 0x14f414c40cf82ee)) (q (w 0xa601680288267 0x9c2016c2390525 0x5ec19883930626 0x3da4046417786ca) (w 0x2464c417b9556 0x8402a80be8307 0x2fe14785991502 0x4c20d0c1a10e9d))) (q (q (w 0x28d40ae8a810b32 0x4c655681a300aa 0x33fc56b877f05f9 0x6fc0eb884d0e0e) (w 0x1a0413d83d117c6 0x6fe66e8aa308a2 0x6fc50d878f02f5 0x15451a8a6f155a)) (q (w 0x159c05f81a30262 0x2162b38084817f 0x99205fc0bf1552 0x2ab2098c239035e) (w 0x317c67340bf817e 0x53639a814d08b2 0xb3c37184af05c1 0x90417040998132)))) (q (q (q (w 0x19fc3428aa31542 0x1bda0bdd017146a 0x5ec15486f90132 0x26633a9017146a) (w 0x2f400c808300ad 0x19d416786c90de2 0x11e4011832b0552 0x20e3188a768033)) (q (w 0x23bc30b8209095d 0xb84195801908ca 0x6680b8a350cea 0x2a8c550808305c1) (w 0x6600c867f0d0a 0xb8419588ef0ead 0x19fc3428aa31542 0x4aa041d017146a))) (q (q (w 0xf7c55081c7167e 0x16cc4d48e67055a 0x2d546cd813d00ca 0xcac2a18767155a) (w 0x286c29185271fb6 0x4ae23c82e10046 0x16cc02b85ab0afd 0x1b2473386f1017a)) (q (w 0x1d9c09582cf087a 0x19d4170832b0046 0x148c2938fdb08f2 0x26400c8499092a) (w 0x405c51a80830552 0x2a8415282e08033 0x19f434182a91546 0x19d400c8a6f0d12))))) (q (q (q (q (w 0x1f4200cd017146a 0x4247d18e29027a 0x24143f683bd130e 0x13fc2aa40578e92) (w 0x261c0848ec28107 0x2d0448287bf077a 0x26600c8aad055a 0x1fb41e0833f1275)) (q (w 0x8c4c38b41120a 0x742095c3bd155a 0x81c08480570176 0x8c4c383ed0e4e) (w 0x1d141de84af155a 0x286c09589a90656 0x15e18080990032 0x9ba037c58d00dd))) (q (q (w 0x46c04181ed0a02 0x14f42c6855f0eee 0x3b0c12180fb1502 0xcac7a289050f7e) (w 0xcdc1de89870006 0x284c79b4099895e 0x4a4811834d03a2 0x8c1f68a810a76)) (q (w 0x286c037817509f6 0xeec25780030132 0x1be1958aad0e4e 0x14044d481630afd) (w 0x46c04181ed0716 0x2a042c6855f0eee 0x1efc761824301f6 0x286c7a2890510a2)))) (q (q (q (w 0x2ab403787130e8a 0xef42578987066e 0xcac02b89630006 0x7440af40198032) (w 0xb8202bc3b30506 0x13ca00cc35b0032 0x1bf4113406f847e 0x174460f87490dfe)) (q (w 0x2661278685022e 0x87c453848b05d1 0x2f14482411b8c5a 0x1a2408582e28253) (w 0xb7c0b982948217 0x3d12095c1d3009e 0x10c40c4415f84f2 0x2e4371820911f6))) (q (q (w 0x22cc2e882a5095e 0x13a40d783bd132a 0x390a0b1c2a90006 0x25c0458be9034a) (w 0xa5412d853d0b1a 0xaa40098a8f0352 0xcc0164173835e 0xaa40b981630262)) (q (w 0xce0e884ae805b 0xcc0b1c4052045 0x8fc7a2417389f6 0xc2c05e417b872e) (w 0x91c15180490d92 0x3bc04b8265052a 0xc45985d102f6 0x5ee1de89950552)))))) (q (q (q (q (q (w 0x14f404b809b008d 0xa2409e812c808f 0x21f4131803f04e6 0x3454658412d8b1a) (w 0xfc4a481210a3e 0x4b402f808b0122 0x2414481885110f2 0x11c1cb8a7d1e8a)) (q (w 0x4c547858d014e 0xb40b98a2902f6 0x3d0a016c0030552 0x9240b040478252) (w 0x57c0a880d5003e 0x10cc11989b71d86 0xd3c274818b159a 0x9fc1e480031452))) (q (q (w 0x241407988510f7e 0x2b0c1cb84f304f6 0x11c55c81a9004e 0x28a42748013151e) (w 0x265200fca430006 0x1efc045c3bd0486 0x28a47a289050006 0xc84012802d003e)) (q (w 0x1e443ce82e11486 0x26bc152401f8032 0x19fc3428ac31572 0xc84016801f0cea) (w 0x1e443ce8a4305c2 0x1a2c152401f8032 0x1bc56140d5935e 0x174408b8ab901aa)))) (q (q (q (w 0x23b4783406f8132 0x2a3c29e858d0eda 0x1d14049847900de 0xdfc011861b02ea) (w 0x62c001802d003e 0x1e443ce8a430642 0x2ae200fc2e10032 0x1bfc7f784f50352)) (q (w 0xb603a86890176 0x20e2049c1091071 0x1e7428d40998436 0x2ee00c879105c2) (w 0x9c51480471bc9 0x4240168a7d0046 0x26400980bb132a 0xb8400f8971151e))) (q (q (w 0x643c8879d1486 0xb843ce8a43055a 0x3fba016c0190f22 0x161a023c4e917a6) (w 0x2dc51440bb8a02 0xf4c1a6834f027a 0x3b1205bc1091c52 0x1bfc02380f3827a)) (q (w 0x82436480488253 0x19d412d86750616 0x12bc1dd8129016e 0x2641de89950212) (w 0x4c01682ad0552 0x1e7452182e10642 0x643c8801f12e2 0x2660778df8805b))))) (q (q (q (q (w 0xe5a070c0e11d89 0x2da094ca6501aa 0xab4070813d008e 0x25c410d87710642) (w 0xef44ca85d1003e 0x1b3c15480990252 0x1e7452182e1005a 0x290c1dd80190f22)) (q (w 0xb8400c87910f3a 0x11c03782ac808f 0x1e7452183bd132a 0xb400c879105c2) (w 0x29f40858838808f 0x1e447f7879d1486 0x8c0458a2880df 0xab403784790117))) (q (q (w 0x2b0c27989050f7e 0x1e444b8879d1486 0x44401182da80df 0x50434285db049e) (w 0x943ce8a431bca 0x1e4400f897105c2 0x1ba04cc02d0032 0x1e74521809901aa)) (q (w 0x7c17080190f22 0x80c4db406f805a 0x126c514813d028e 0x2e433e87e50046) (w 0x170c2db821b016e 0x1de44ca87710bda 0xb5418e831b055a 0x31ec0658767077a)))) (q (q (q (w 0x6ac37886f90a06 0xaa42a389710d92 0x290a04ccfef1586 0x1d2448287bf0116) (w 0x14cc26b811a8117 0x131c2118ebb043e 0x2b745d288790116 0x23ec47c8903168e)) (q (w 0xab453381110e92 0x3fbc04c8de50092 0xb8419087971586 0x11c016801f12e2) (w 0x1e443ce8a4300de 0x3e45f840498032 0x13ec12d802b0536 0x6bc15482390262))) (q (q (w 0xac2748a228057 0xae52184230d06 0x4f40a380c70b0d 0xd3c0d3408b8a86) (w 0x26545ef89b68133 0x22c04c821b0426 0x2a42328a2918f6 0xab40158a7d0046)) (q (w 0x1243a080d51bca 0xb4023806f0552 0xb84190801f12e2 0x643ce87911486) (w 0x3c008803e8033 0xd4134400b8016 0x289c252822c801f 0x465608a8d12de))))))) (q (q (q (q (q (q (w 0x7e54681d512dd 0x8e560820f144d 0x2a42015c12b04b5 0x30c005402d817e) (w 0xb60168962808f 0x136c2af81230679 0x129c250804d011e 0x162429e84651bd6)) (q (w 0x28f45474049886a 0x319402380dc809b 0x14940054047845e 0x11e0e18c65008e) (w 0x29f456189eb1571 0x248c2ed893c80df 0x77c083800a8117 0x3040e581f90c1e))) (q (q (w 0x6041f583c507ea 0x14ea047cbdf045e 0x11a04cc74502ea 0xa440624047845e) (w 0xd6400540a987f6 0x1be437887170dca 0x35f40338e26816f 0x2fe2c48f2f1d8e)) (q (w 0x14f409082c1007d 0x1363ca804c8187 0x3c2063c0091e3d 0x26ec06ec00b0c66) (w 0x4e40998f011e5e 0x38629e833d02ca 0x3c60be81151219 0x3e612781910fbd)))) (q (q (q (w 0x2ad202dc60f00b5 0x462083c68701e2 0x1932085c03b19ba 0x399c38b83bf001e) (w 0x1e00380ce801f 0x1a067ce470075 0x382003cd050b16 0x14f42c58c5d1d8e)) (q (w 0x3a08ac73d19ba 0x15dc007c69f0d92 0x4662e183eb05aa 0x20ac5b88d490e35) (w 0x204c3118491089e 0x2e24411887711e6 0x1d40cd87e50fd2 0x8943a683710d02))) (q (q (w 0x129455b896f0d3e 0x1cf408c8a631592 0x7d208cc5cd0b8a 0x46608c8d050f2a) (w 0x1bc5148bc5119d 0x2ddc34f85770f2a 0x164c66e8d051e3e 0x164c0cc406f8232)) (q (w 0x151c037804c8233 0x1e6c01d810b019e 0x3ec07c404d8152 0x1be1aa8c5d083a) (w 0xb540078aa11502 0x300454040a987d6 0x337455180a90012 0x13470f804d0b86))))) (q (q (q (q (w 0x33e2ed8aa08153 0x1cf407b810b801e 0x341453783eb05aa 0x3c2868aa08247) (w 0x164c5bb80c71436 0x2a8c556812312c6 0x170c1f582d519ba 0x1bba054c0a9009a)) (q (w 0x2b43658d5f0196 0x5da056c22f0a52 0x3639e8cdd001a 0x2a602680a91c3d) (w 0x32e55581151501 0x3c044dd843501b9 0x59419e81390266 0xd542c58c5d1d8e))) (q (q (w 0x37639e8cdd0a7a 0x32606e80c90195 0x1de434f87170c89 0x42c2ed86d11542) (w 0xa44065cd0514de 0x261c4b185d91556 0x1342e180c90b86 0x98455040c98152)) (q (w 0x107466e8aa301f2 0x37439e818281bb 0x2a041aa8c5d01f6 0x1a7c0f38aa081bb) (w 0x164c6828f1f14de 0x164c4c380c7022e 0x170c05480c901ba 0xa7c2af40a9809a)))) (q (q (q (w 0x1340548aa8818f 0x28d42e78a40809b 0x173c06789628153 0x3c0aa40c9803e) (w 0x25f41f582d501ee 0x170c51a8a310ba2 0x17440dc40cf8e7a 0x1d410d868c81bb)) (q (w 0x391454189830212 0x162c00783bd01ba 0x159c02680170b1e 0x2a0206ec5c30776) (w 0x3dc06e89630196 0x1342e180cf819e 0x2dcc2c7858b0e7a 0x2a60548a3081bb))) (q (q (w 0x4207cc58b0df5 0x78403b84d91af6 0x183c00586cb015a 0x61462489b50c1a) (w 0x25bc00f869f1eaa 0x337411480f90b9e 0xdea008c0390b16 0x19541238c33177e)) (q (w 0x183c36581e109b2 0x286c1ff89a900ca 0x176c550869f1eaa 0x444b18aa31502) (w 0x374054803919ba 0x3dc0268b730b16 0x1b2405b40118e7a 0x13406740659cce)))))) (q (q (q (q (q (w 0x170c00880ed0e7a 0x32203bcb730b1e 0x2a401c84b3199a 0x4407680770522) (w 0x4639e804d0b86 0x2ae42ed806f151d 0x290c56183bb001e 0x170c66e8567002e)) (q (w 0x3e4b88291009a 0x3c6ab86bf151d 0x3e0088aad0022 0x4602683bd147d) (w 0x168c04180bb03d9 0x4043b384431652 0x170c36489af1cce 0x1f945c487450a7a))) (q (q (w 0x9c53c80750336 0x1a3200bc04d147e 0x1de53c806f80ea 0x1574763839501c1) (w 0x1dc054c5890bba 0x86c0848017156a 0x170c3a280111322 0x3c29e896d1552)) (q (w 0x36440418586802f 0x1d9c2218b2900b6 0x26bc73381011626 0x2e2402dc53d0d92) (w 0x7fc0cd89b30fca 0x86c0138a7900ea 0x31c6f540ad8212 0x1dc1d08589157e)))) (q (q (q (w 0x86c08480ad156a 0x5c51283bd1322 0x13451f8aa90b86 0x5e007853d12da) (w 0x1de3a2853d0151 0x399c0d5876700c9 0x2fa032c4af0552 0x32ac26140a98a7a)) (q (w 0x35f2056c109069e 0x30419c82010a52 0x251402f8235016f 0x4f43f583c10336) (w 0x29e41b78ec5108a 0x42410d80a905ce 0x26ca05dc4af0776 0x170c1a780bb015a))) (q (q (w 0x3ca056c04d147e 0x7441c8838f069a 0x2b4512874507d2 0x26440848aa90436) (w 0xeec4b680170022 0x1340078a3f095e 0x3292008c00f15a6 0x4454580178ba2)) (q (w 0x1340078a3f1552 0x3c569800f09de 0x46212821c801f 0xe0476380a701cd) (w 0x159c545853d04ae 0xef431d80ad8316 0x5a478040bb8b86 0x95c763855d1652))))) (q (q (q (q (w 0x1d9c4c885d11516 0x399c1de8b130e32 0x62c2e185670d92 0xd4c51240bf947e) (w 0x2afc028862d0cf6 0x484061803f083a 0xe04763855d01f6 0x159c545853d04ae)) (q (w 0x28fc007818b0b86 0x2fc55a8017009a 0x28fc0078ad10176 0x2aa46a58aa9009a) (w 0x122007c00f1cc2 0x38cc0da8d7d0c1a 0x12bc04e8d5e802f 0x144c28f8945046a))) (q (q (w 0x1e0c3fa88c10c52 0x65457a87e50fda 0x4240ff89b30436 0x1b2449888488093) (w 0x13615480650356 0x17c11a80b7095d 0x30541e0819b128a 0x1cdc0078049027a)) (q (w 0x86c08481ff1366 0x7fc4d985b914f2 0x389a024c9910212 0x177c0338e39185e) (w 0x3cbc07780a91afa 0x7fc4d980490b12 0x1c32024c9910212 0x1245458005069e)))) (q (q (q (w 0x2b14007856703fe 0x2644084821b14be 0xe3a002cb7d15a6 0x6041f780498066) (w 0x276075804880cb 0x375c42487770289 0x7441318031006a 0x338404382a9095e)) (q (w 0x7ec55a409d813a 0x99413181ab048e 0x12bc67081d1010e 0x2afc53c84050092) (w 0x19411e809d1516 0x202024c4fb0552 0x12407780950066 0x2df427d8065047a))) (q (q (w 0x2aa455f8005144a 0x3c4b689910212 0xc7c060852c800b 0x1b8c14b8cbb0dee) (w 0x16e425781af0412 0x6c0d340338552 0xd3c01980171516 0x3c2b38065144a)) (q (w 0x2aa410d8a5f158a 0x14569896d1322 0x8f403e829a802f 0x8e409884fb04b6) (w 0x289200dc1af0552 0x5c4d9801b03fe 0x25b44c881091552 0x2b4c71d800515a6))))))))) (q (q (q (q (q (q (q (q (w 0x31470183bd1552 0x31455440059552 0x35f4033857e802f 0x7fc16b89b3027a) (w 0x2ad42c48109069e 0x3f9a00dcf2f004e 0xce5c48b47183a 0x289413d82750459)) (q (w 0x20c55f826b0e5e 0x179442480f11afa 0x1b244d7805b0bbe 0x1f945c48a5f158a) (w 0x1d40cd87e315e2 0x2892024cad30a7a 0xd341a782730cda 0x12455a85a5191e))) (q (q (w 0x1d40cd87e91046 0x9340de87b28093 0x1fd415581db03ba 0x66c3f28b891026) (w 0x146428a851f0212 0x1244d985ff0c52 0x297c562800f15a6 0x1d40cd87ed1182)) (q (w 0x2a2a024c1090436 0x1f9400780490172 0x42410d80750336 0x1e2024ca7916fa) (w 0x3c04670843b0052 0x1dc2ef884901c6 0x2b4c00d8a250e8a 0x25b429e85891e5e)))) (q (q (q (w 0x6e4c880051552 0x1be405c852b061d 0xa635086c9135e 0x82a02dc235050d) (w 0x15340f584f10dfa 0x1ef444a81db0b5e 0x18a40848375108a 0x2ac48f879f0bfe)) (q (w 0x17c295805b1366 0x126c41b819b128a 0xcc3f288b7122e 0x2a2c0148ab5049e) (w 0x2b14007876b0036 0x124084821b14be 0x2aa40028991147e 0xec5548b7d12da))) (q (q (w 0x2df451f83bd1552 0x16554803b1552 0x46212803d0021 0x6e27c8ec70185) (w 0xfa014c12f054d 0x14f4053887d0136 0xce04b85911516 0x200445382530169)) (q (w 0xe34425884f15ba 0x98c11d8273128a 0x107401a81b7027a 0x32c400a833b0512) (w 0xf7c23f86791c86 0x26cc4248ab50bfe 0x29c08980ad009a 0x264452f8ac50552))))) (q (q (q (q (w 0x1cdc1a78a3f14f2 0x62c54582570a7a 0x1200ac567000a 0x10fc55a40358226) (w 0xf62f283a10aba 0x6c42bf811f0de9 0x11fc0b480831606 0x35c01489af0d92)) (q (w 0xf7c54c8c2d156a 0xf448680351366 0x28fc4c888ed002a 0x14f455f8a251552) (w 0x140c58a8b04ae 0x565548e3b0ace 0x13540508703076d 0x154c5f981bd0376))) (q (q (w 0x2d1c48981db03ba 0x230445b88b50ff6 0x83408b851f0c52 0xc405840298bfe) (w 0x10cc0d68263095e 0xaa411d809117d2 0x12bc0178cea8063 0x2fa4219816904c6)) (q (w 0xaa411d80910062 0xbc0148944805f 0x3c08989b307be 0x264439b8a3f14be) (w 0x2aa471d80051552 0x198422788e08053 0x109420f870703e6 0x211444a855317e6)))) (q (q (q (w 0x2e4121884b11a6 0x1a0408b8737069e 0x3c00a802904f6 0x2aa453c8991158a) (w 0x565698abf144a 0x11ac37b811f0509 0x2a2c05688490dc2 0x22da014c1af0552)) (q (w 0x3543148ab5038a 0x17fc28f8029022e 0xbc4d98945006e 0x2aa44c8800f0226) (w 0x38ec51f8ad3000a 0x6a014caa915a6 0x62c12b853d1092 0x23d4425401b8ace))) (q (q (w 0x26cc20e83df070e 0x11fc1c5813d1962 0x1ccc00d846b1e02 0xb045698107156a) (w 0x14f412b88ed01e2 0x140c585671516 0x6e3a0834f14f2 0x45c06a81e71569)) (q (w 0x28fc53c89910036 0x289400a802916fa 0x18fa00acaa914f2 0x62c2b3825700a2) (w 0x26cc30d8b7c8037 0x29e400d8a8b00e6 0x2f4a00dc00506fe 0x5d4554801b0992)))))) (q (q (q (q (q (w 0x388451f8015000a 0xbdc14e40159552 0x6cc3d7813b105e 0x4f40ab81510376) (w 0x1ff43de8b3703b6 0x211405080a3013e 0xd3c1b9836b107a 0xbc2a38117128a)) (q (w 0xf7c3c68ad10066 0x2b1452f800f144a 0xaa414a824704ca 0x17fc4c8820d01de) (w 0x25c1f389b315a6 0x6e00280150b22 0x1d140e881ef0081 0x99414a801b02ea))) (q (q (w 0x5404b80ef0552 0x2ad200dca3f000a 0x289400a80270742 0x4f410189b28053) (w 0x17b454c827f07be 0x20f47338af10b6e 0xc7418d82430ece 0x1bc405e82671c72)) (q (w 0x1a844d786c90df2 0x2a2c08b81d9156a 0x28fc00a89910052 0x289455f8ad30e5e) (w 0x2aa471d8aa90036 0x5dc530402995a6 0x5d42c88051081e 0xc2c811402f8e8a)))) (q (q (q (w 0x26bc36480bd080a 0xdca018c4fb0d42 0x16fc1a68583024e 0x5d416a83ed0132) (w 0xeec02040338e8a 0x5d42c882730066 0x19ec31681630e8a 0x13ec0188ab5049e)) (q (w 0x45c55f8ad30e5e 0xa40178a8b1322 0x5451f8aa90036 0x2aa45698e3b000a) (w 0xae200dcaa90076 0x25c14a8265046e 0x38da014c6950552 0x61c5aa8e3905ba))) (q (q (w 0x9143a0859102de 0x14f404d8a60805f 0x1682018c24506c2 0xe1c139813d052e) (w 0x3fa441e8af1070a 0x2a2c06a8117156a 0xf7c3c68ad10062 0x2644512834f0e66)) (q (w 0x26cc3a086950b22 0x2aa42328ad3005e 0x5400d8a3f0052 0x1c742304029800a) (w 0x16440ba83f30b42 0xa2018c4650e82 0x2aa456980310f2a 0x1400a801b005e))))) (q (q (q (q (w 0x141de8e3a800b 0x2aa401d8a3f15a6 0x14d422a9024800b 0x23042a68ddd0c52) (w 0x1fa43f68b4710ee 0x35440cd841f0fca 0x3872008c01100ea 0x2e942a681030e0e)) (q (w 0x1f943f18515168e 0x35440cd801108f6 0x154a008c72f00ea 0x9ec0f1401599be) (w 0x6e3df88510e5e 0x10aa014c14b0205 0x6c13d889711b2 0x2e45b3402f8e5e))) (q (q (w 0xce08882190063 0x2344558802f1505 0x1cf40d0403586fe 0x26ac12f8988806f) (w 0x1061488004807b 0x12612d82150529 0x3444c581090b49 0x1341de8356809b)) (q (w 0x337400e8ac3155e 0x1361a7869f0072 0x42400583a507c9 0x45447689890bca) (w 0x259455b8075077a 0x1041a780390e7a 0xe84002858b0a7a 0x14639b804104f6)))) (q (q (q (w 0x634662825d0b49 0x1cdc13d834f00ea 0xbfc435805b849e 0x1a7c01c804d00a2) (w 0x2a12026c041000a 0x74028caaf0bb6 0x1b64014401d99ba 0x6c01a83e5112e)) (q (w 0x2ae454180750222 0x23441a789651562 0xe8439b827b06fe 0x3c026801d0053) (w 0x1a7c33a80390082 0x355c0024035800a 0x86c1118854809b 0x2a0c45780110426))) (q (q (w 0x1964b28a551572 0x21941fe84211ba1 0x2b74643902b17f6 0x230445b87ed104e) (w 0x24dc2ff851f0c52 0x3fcc12f815b134a 0x13ec102806f021a 0x2924316824f003e)) (q (w 0x285c547878d0bb6 0xe40c780650bb6 0x22c0ad848c803f 0x257c4aa806903f6) (w 0x7e032824f003e 0xd40c7804d003a 0x3c2b386750d3e 0xd600280390082))))))) (q (q (q (q (q (q (w 0x6c36c88970205 0x1a041bf88d1005e 0xd3c03a83e50296 0x333200dc73704f6) (w 0x1a04014402f8e7a 0x300401c802f003a 0x74340801e8053 0x3004014818f199a)) (q (w 0x1cf40078567006a 0x7600280390082 0x2a8c50d83a11541 0x7e66e858b16ee) (w 0xa655085db1501 0x258c34f801f0072 0x286c60d801a803f 0x2a8c5568aa51502))) (q (q (w 0xa401c8cdd1eaa 0x7c4b18c010072 0x104002800f003a 0x24bc0478052803b) (w 0x84c1118c51133e 0x44400d8011141e 0x28ac007804d1462 0x10434089571476)) (q (w 0x7451c8a43145e 0x7451a800519ba 0x2a3c08880308023 0xdc03a82250f2a) (w 0x1bba00dce3d04c2 0x1f94372805d0502 0x17ac2f180b90016 0x1a7c36480cb07d6)))) (q (q (q (w 0x29bc03a8033130e 0x1124555401d9502 0x2ab45408c1b003a 0xdc1fd82610036) (w 0x39ac513401b96c6 0x7e3ca8010803b 0x28a44ca80071b99 0x2ae403a805b03fa)) (q (w 0x337400f8ac314fa 0x3c00282910036 0x176c55c40078022 0x1c00f8a7d151e) (w 0x1400882910036 0x6c0144007801e 0x1c0268a6f0522 0x1e008800f000a))) (q (q (w 0x1c4b180110cb6 0x1473080051a0a 0x1e0848426800b 0xada007c00501bd) (w 0x1982008c51f0446 0x1c2446987bf026a 0x3fc27b80b9112e 0x8429881110bb2)) (q (w 0xb34184816a8037 0x54c3f788e50dba 0x10bc17983f10f12 0x1f8c4008beb1236) (w 0x11347ce884f10a2 0x59c00383df0986 0x1e30487590292 0xdba007c00f1551))))) (q (q (q (q (w 0x1f8c5c48ae90286 0x12ba00fc1970fca 0xa62dc840b033a 0x25c2018c24d00d5) (w 0x2902019ca4300aa 0x28c201ac96f00aa 0x258201bc95f00aa 0x16454e4041815e)) (q (w 0x1560f88ac2809b 0x166547819f1559 0x3c002822b0099 0xa3c23c859e80b7) (w 0x1394560405d8072 0x1960078cdd000a 0x1b2033c14f003d 0x249c2fc80a5040a))) (q (q (w 0x16c49d8947125e 0x1efc816804280d3 0x244460488a304e6 0x8d401440438bf2) (w 0x2aac51a89a90053 0x1c403481c30086 0x240b3806700be 0x16c0328451001e)) (q (w 0x140448a268087 0x10e0218067801e 0x1c411185f915bd 0x2902034c925130e) (w 0x3c002806b8112 0x1fc1de89b480db 0x53c084806900da 0x1a602d845102ce)))) (q (q (q (w 0x1ac03f80291325 0x25ca014c00f000a 0x1a401489b51842 0x42402d845102ce) (w 0x3514021810906d2 0xa6032800f0012 0x53c02f827307c9 0x24c14a825b069e)) (q (w 0xaa456a80131452 0x337402d8e8f0012 0x140444043801e 0x10c0364065801e) (w 0x3c01480091a8a 0xa401c806a8053 0x262a014c00f000a 0x1c17d89ad00fe))) (q (q (w 0x62c0078cdd1546 0xc0a003c05b0e62 0x10e1a18c270792 0x1e344d4807f130d) (w 0x11440b380430212 0x8c4154805b000e 0x112400780091a8a 0x10e01c8448800f)) (q (w 0x1e014800f000e 0x2654570807f136d 0x114414a877b00be 0x3f3c55680131452) (w 0x3c00482a901ee 0x246a28a4300b6 0x290a014c007001e 0x1c014805f8072)))))) (q (q (q (q (q (w 0x1402e4007801e 0xa62a3800f0316 0xa402d8ea90041 0x14940e74007800e) (w 0x2c060807d0dca 0x5640e683eb008e 0x24ec2f88aab0386 0x15b43c789871352)) (q (w 0x114430e8cc30442 0x53c004800508f2 0x1e5466e8aa30fd6 0x16c1e3884f17d6) (w 0x261a005c00f000e 0xdbc07d8109170a 0x16546c287131c26 0x1e54540800b14de))) (q (q (w 0x3c1e3884b1712 0x2e02d834f000e 0xa600382eb00b5 0x1e6c033800b8016) (w 0x2e003800b1436 0x2a023c0651c25 0x2e00780091a8a 0x2c003815d00b5)) (q (w 0x22401140078052 0x1c0078cdd000a 0x28da005c78d00b6 0x67c0308a31004e) (w 0x28bc51c8a0f029e 0x3c66e800b0072 0x286a005c00700b6 0x2c5514029841e)))) (q (q (q (w 0x1c014800f19ba 0x28d202ec00b00b6 0x2c02e80618072 0x33745bc800b801e) (w 0x16c3ca8029001e 0x2a014c0070016 0x3994537405d8f2a 0x1743c78aab011a)) (q (w 0x14007800b0052 0xa60e0800e8017 0x83c514405d8016 0x2c003805b00ba) (w 0xe40058a4280cf 0x2ae2034c00f00ce 0x28a2035ca7d004e 0x2c02d806b0542))) (q (q (w 0x17602e800700ce 0x174005805900b5 0x2c2e3801c8017 0x2e02e8069000a) (w 0x3374551806506ad 0x1e344da401d801e 0x2b7c09e838f07de 0x9cc2288fb70bf2)) (q (w 0x25ca02cc07505ca 0x86c2d3892503d2 0x208402c82050446 0x3edc005800f1eaa) (w 0x194029805b000e 0x182456f4053803a 0x261c2d382c70292 0x1c03a806f0212))))) (q (q (q (q (w 0x3d54550805b08a2 0x34f202cc00f0016 0x81c00f89a9027a 0x8142d389870212) (w 0x2a84172827300b2 0x16c00e800b1eaa 0x3c029800700ea 0x11a00ec053146a)) (q (w 0x28ba029c01d0f2a 0xe4005873f1b0a 0x1e5402cc00f00a6 0x142023c059008e) (w 0x1c0078cdd1eaa 0xd1451840518016 0x14c01c805b008e 0x2ac2029c795001e))) (q (q (w 0x7403040599eaa 0xd8a00ec053001e 0x11c00280650f1e 0xa6014801d803a) (w 0x219c3eb85371669 0x21dc2a2804510be 0x1fa428c851515d2 0xc40cd82b70fc6)) (q (w 0x1d4084821b00de 0x2152018c4510d02 0x36c00f40459eaa 0x1d4008804505ca) (w 0x35d400784510d02 0xdfc02d80071f6e 0x20f2008c01d0016 0x2cc25e86df195e)))) (q (q (q (w 0xe6c09e834d11c6 0x9dc13e838f0722 0x4455c82e504e6 0xc45218f551aea) (w 0x74005873f06fe 0x3edc228868100ea 0x3c02d80070052 0x290c7aa803c8023)) (q (w 0x4423a8058803f 0x3c014873508a2 0x46005800700b6 0x2ab2014c01d14cd) (w 0xa40088031803a 0x28bc6c28a308023 0x2c39f80110072 0x52400f4011801e))) (q (q (w 0x11442ea814d0036 0x14402c87350d02 0x1c007802903ce 0x14c42a3801d0016) (w 0x17c008811100b6 0x16c072801d001e 0x22401a40078062 0x1c00780330f1a)) (q (w 0x1c02080e5000a 0x1e34019400b800a 0x1c005802c801f 0x1e6c0194005800a) (w 0x1600c8004800f 0x140018e610189 0x2e00c8e611552 0x2c025802501d1)))))))) (q (q (q (q (q (w 0xb4401f400b800a 0x96c14a804f0596 0xac40d582a90926 0xab2008ca41000a) (w 0x984568401b800a 0x6400b401d8032 0x7200fc261002f 0x41400ec01f0036)) (q (w 0x4200fc01915a2 0x351401140119dd2 0x3374013869f14f6 0x25bc00e801f009a) (w 0x222005c0110016 0x2e005801f003a 0x34a008c01915a5 0x2a00ec005027e))) (q (q (w 0x6455480191a96 0x124c027803e803f 0x6ac154829504b6 0x7600282b1003a) (w 0x2c1158261003d 0x1e3c12c800a804b 0x3c00540298016 0x349a007c01f0052)) (q (w 0xc6014800b003a 0xc4204820f0aa1 0x7c00580270d3e 0x3e012800f0052) (w 0x2a8a00ec01d1469 0x102400e802d041e 0x159c00f8cdd004e 0x3e0148025001e)))) (q (q (q (w 0x286c0078c190015 0x3d5400f400b801e 0x141da400b8016 0x28fc00d8b7c801f) (w 0x257a00ec0190076 0x3c7c020401f9936 0x1a9407e801f0042 0x1415987470016)) (q (w 0xacc00584ec803f 0x7e00e8005003e 0x96005879b006d 0x7c0128345000d) (w 0x7434f8ca301d2 0x25c43c6801e800f 0x1e540004007800e 0x2c5188a8d0ea6))) (q (q (w 0x132000c4790072 0x7400080210ea6 0x2c2768a8c8003 0x8478d804c803f) (w 0x74000869f003e 0x412a801c8003 0x1d3c39e8efa8003 0x62c34f8001003f)) (q (w 0x6005801d000e 0xdf2003c0210099 0x14092401d800a 0x9e0028136804b) (w 0xeba014c00506b9 0x141e14031800a 0xd600283e28067 0x7da01bc0050505))))) (q (q (q (q (w 0x1422b403b800a 0x106002845a807b 0x502022c00508c5 0x1423e4047800a) (w 0x13e00284848097 0xc1a028c0050795 0x141594053800a 0x16e002845c80b3)) (q (w 0xe8a02ec0050759 0x14256405f800a 0xe002800280c3 0x15a015c0050055) (w 0x140bf4057800a 0x6408c8aa8800b 0x44b18001005a 0x640178aa880cb))) (q (q (w 0x4656402f8002 0xe423c801e80cf 0xbc0038067146a 0x2a0400c8aa90d3e) (w 0x1940c580010016 0x94013803e8003 0x9600c84ee8017 0x2e9443b86790235)) (q (w 0x5c00d8024804f 0x132012c291002f 0x960128017021e 0xaba017c04717e9) (w 0x162c39e8029000a 0x4730802e800b 0x5a017c017004a 0x6c02c403f9cc2)))) (q (q (q (w 0x1e3402c404d8f1a 0x11c026802e80b3 0x2aaa017c001004a 0xbc51a878f0066) (w 0x175c2278d948067 0x3d410f824b0b96 0x108c0318cc51aa2 0x2a945288aa10f0a)) (q (w 0x258c03a827b130e 0x355c540404d8002 0x1e3c6828a6f009a 0x5c66e8aa30e5e) (w 0x28d401f803300f6 0x9a026c025005e 0x1f8c3f485cb0bae 0x1d43c7819b1aa2))) (q (q (w 0x29bc3c2842300c6 0x340028d051502 0x258c03d804d1436 0x28d40198987007e) (w 0x2a945288aa1004a 0x33740178aa30e5e 0x3c002c001002e 0x85c02e893a801b)) (w 0x258c0bc8d511352 0x278006 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,229),(1,1581209),(2,118210385928278),(3,136903559970901),(4,16712015912),(5,14295408774),(6,118208037118038),(7,1581213),(8,2031742),(9,11073994836),(10,257519336601517054287587475464),(11,2031743),(12,121),(13,2072769),(14,11946721428),(15,1121523864792793240),(16,8322211925),(17,623991299749632836744430034969),(18,8523530280),(19,32070201502043055168845103425627783176),(20,1499315),(21,8560127016499953066024),(22,14362083352),(23,118206023606358),(24,2072763),(26,12282265748),(27,1581230),(28,16711688264),(29,12953510048),(30,11946795156),(32,2072750),(33,136897721507912),(34,972894631594893445),(35,1026874047126118425),(36,70126183859674299409661992),(37,136901949841543),(39,1121523864859607193),(40,81922072674328),(41,117110270623897),(42,69520613892972046862065689),(43,135252883726376),(44,138546988720152),(45,118210453495967),(46,12953313425),(47,136903694516372),(48,16577233044),(66,69827109322839),(68,16980582614),(87,117658012811350),(108,136347965464663),(114,6510272577),(123,16712122408),(142,16644735060),(182,105561572778071),(184,3800484190580992712726),(209,16711753881),(228,11879702568),(233,96218475716648),(242,1135037413527888044),(263,3800421132487614603289),(296,107598235323386772274356229),(300,8456740929),(301,1044931881714614312),(310,1026915284114505769),(325,2743240775689569258957933770241651523994198039),(326,76170886951889318751567911),(328,16711868456),(340,12953460776),(403,14362329153),(419,136347898585185),(424,16711753921),(494,8322285655),(510,14647012049144898576388),(548,12885942397),(581,7261914762440218286556985017573444),(616,9187347844052699832470),(776,4989943235028163120981304092057673),(962,702645111196655637),(1014,3547417),(1023,1108016912255041711),(1083,3481929),(1125,3481957),(1323,1026930674659663941),(1396,3383639),(1425,272378244514564324466885181462),(1490,3383655),(1587,1135012667737473121),(1612,1121531562716471449),(1623,124825649627337670324174870),(1633,103367843513964111937658905),(1646,2040039),(1688,13208332683068834390054),(1702,102762421323924269040902169),(1707,16711868629),(1774,99135754491495030974652441),(1777,107599010100150317097787465),(1840,16711868569),(2008,31133566520765789206003734),(2021,13135149190774271000612)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2755963 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (q (w 0x9c2ec801b1555 0x2a84211896300ea 0x40018785130e 0xff44458520804f) (w 0x64c24582511bc6 0x1fb45d288771196 0x5444b888d1126 0x8f42ec80cd1a9a)) (q (w 0xec4d48aab040a 0x9c50d805b0036 0x108c00689870f0a 0x258c6ab80751502) (w 0x1cbc00280030072 0x2944551862d0cf6 0x5c66e802f1542 0x2582002c001004a))) (q (q (w 0x943a380af008e 0x400b80051522 0x222006c0d9000b 0x319c00280158ace) (w 0x9b2012c78d001a 0x13c38982ef008a 0x1aac00085951932 0x5600a8058804f)) (q (w 0x24017c28d1645 0x18b433c8fb10552 0x2adc560802308a2 0xdfc66e85670112) (w 0x542fc8001029e 0x940068039000a 0x19e40178fb08067 0xbe00084510c5a)))) (q (q (q (w 0x289a019c78d0065 0xfe07b873f0036 0x116000801b156d 0x1cfc01d84050c21) (w 0x22456080230052 0x33742fc8567008a 0x3400a8039007e 0x1e340198005004a)) (q (w 0x341ee8004801b 0x34c2011c449002b 0x11445d28caf051a 0x158a012c0010cf2) (w 0x107401e86f903ca 0x124424780fb0a26 0x943f188710326 0x17449d821700e2))) (q (q (w 0x3c30489871352 0x243898715005e 0x53c10780f70552 0x543b58567005a) (w 0x2a8c33c800508a2 0xe40068aa119ba 0x3e0008023002e 0x26a413983ef0721)) (q (w 0x2ba45d28cc31a62 0x159c006802d1542 0x560008029000a 0x4f40a484d11351) (w 0x960148567005a 0x1ffc1238fcb0de9 0x3ec01b8035066e 0x377428980250326))))) (q (q (q (q (w 0x543f18871118e 0xec07b820500ea 0x3c50d80290e7e 0x2a8c31684510cf2) (w 0x8c00b8cdd0072 0x2a840028567005a 0x12007c001001a 0x10a00ac00d010a)) (q (w 0x2aa466e8aa302e2 0x159c016814f002a 0x3c54080211542 0x560008005001a) (w 0x8c01c802502e1 0x645548cdd1546 0x2a8400280151436 0x4006800f1502))) (q (q (w 0xaa006c011000b 0x2c02080310392 0x2b5400480f700c2 0x4c12c8005001a) (w 0x1a007c005151e 0x1e6c006800f0522 0x3e0028aac800f 0x1e0028a43000e)) (q (w 0x5600383510019 0x12412d81d30015 0x2407b82a900c2 0x4c003800d19ba) (w 0x15a00bc005151e 0x1c00680170e7e 0x34004801e802f 0x151c00a80070006)))) (q (q (q (w 0x68c5354007802e 0x42004c11d12be 0x144b88a7d004e 0x5b2004c009000e) (w 0x11c00c8ad30072 0x400280070012 0x166402f4009801e 0x25c4028801915a6)) (q (w 0x11a007c0050026 0x2ab4007801581ca 0x3e0008007000a 0x11c02a8cdd0021) (w 0x3c521800312e2 0x455684791452 0x25c2007c007000a 0x40028053002a))) (q (q (w 0x12c1a34015800e 0x2b5401b800b07da 0x54521801b003a 0x4c556800f0052) (w 0x2a3a004c0050012 0x290a004c009000a 0x2e00289710006 0x159c0238e6112e1)) (q (w 0x2ab40008007000a 0xc9c007c00d000a 0x145218013800a 0x140078a9e802b) (w 0x5c4228828a801f 0x29f452b80290e7e 0x2400387351452 0x144b88001000a)))))) (q (q (w 0xe00180148013 0x5423c80390021 0x4c0054011800a 0x4402a800e8017) (w 0x1c0068cdd0016 0x33740064007800a 0x2ae40048ac28017 0x340038003001e)) (q (w 0xd4400080050016 0x15001a 0x0 0x0) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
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
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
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
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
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
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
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
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h58 h64 h81 h92 h94 h112 h120 h122 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2755963 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3465,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z775,Z4042,Z775,Z775⟩,(R (R Z1627 u28 28) u30 30),Z2394⟩,⟨⟨Z175,Z3665,Z175,Z175⟩,⟨Z956,(R Z4115 u112 112),Z956,Z956⟩,Z1824,Z2657⟩,⟨⟨Z463,Z3862,Z463,Z463⟩,(R u21 Z1140 21),(R u101 Z1986 101),(R u57 Z2923 57)⟩,⟨⟨Z557,Z3949,Z557,Z557⟩,Z1358,Z2219,(R u64 Z3220 64)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3510,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z794,Z4059,Z794,Z794⟩,Z1724,(R u64 Z2445 64)⟩,⟨⟨Z261,Z3722,Z261,Z261⟩,⟨Z990,(R Z4133 u112 112),Z990,Z990⟩,Z1865,(R u120 Z2685 120)⟩,⟨⟨Z489,Z3892,Z489,Z489⟩,Z1182,(R Z2035 u56 56),(R u121 Z2944 121)⟩,⟨⟨Z598,Z3968,Z598,Z598⟩,(R u21 Z1467 21),(R Z2272 u112 112),(R u64 (R Z3290 u56 56) 64)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3566,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4077,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1756,(R Z2563 u58 58)⟩,⟨⟨Z334,Z3764,Z334,Z334⟩,⟨(R Z1039 u92 92),Z4152,(R Z1039 u92 92),(R Z1039 u92 92)⟩,(R u101 Z1895 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z515,Z3912,Z515,Z515⟩,(R u120 Z1223 120),(R u121 Z2100 121),(R u121 Z3039 121)⟩,⟨⟨(R Z640 u5 5),Z3993,(R Z640 u5 5),(R Z640 u5 5)⟩,(R u94 Z1544 94),Z2325,Z3341⟩⟩,⟨⟨⟨Z149,Z3635,Z149,Z149⟩,⟨Z923,Z4098,Z923,Z923⟩,Z1797,Z2618⟩,⟨⟨Z406,Z3817,Z406,Z406⟩,Z1076,(R u101 Z1936 101),(R u120 Z2838 120)⟩,⟨⟨Z534,Z3930,Z534,Z534⟩,(R u121 Z1271 121),(R Z2167 u122 122),(R u57 Z3118 57)⟩,⟨⟨(R u94 Z707 94),Z4024,(R u94 Z707 94),(R u94 Z707 94)⟩,Z1573,Z2362,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3471,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z779,Z4047,Z779,Z779⟩,(R u94 Z1646 94),Z2401⟩,⟨⟨Z180,Z3690,Z180,Z180⟩,⟨Z967,Z4119,Z967,Z967⟩,Z1837,Z2667⟩,⟨⟨Z471,Z3868,Z471,Z471⟩,(R u21 Z1145 21),(R u101 Z1996 101),(R u57 Z2927 57)⟩,⟨⟨Z564,Z3953,Z564,Z564⟩,(R Z1365 u28 28),Z2251,Z3237⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3517,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z800,(R Z4064 u127 127),Z800,Z800⟩,Z1729,(R Z2457 u44 44)⟩,⟨⟨(R Z272 u5 5),Z3746,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R Z1011 u28 28),(R Z4138 u112 112),(R Z1011 u28 28),(R Z1011 u28 28)⟩,Z1869,Z2689⟩,⟨⟨Z497,Z3900,Z497,Z497⟩,Z1194,(R u120 Z2053 120),(R u57 Z3001 57)⟩,⟨⟨Z606,(R Z3972 u112 112),Z606,Z606⟩,(R u94 Z1529 94),(R u37 Z2285 37),Z3321⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3572,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z894,Z4081,Z894,Z894⟩,Z1763,Z2583⟩,⟨⟨(R Z348 u69 69),Z3776,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u21 Z1046 21),Z4158,(R u21 Z1046 21),(R u21 Z1046 21)⟩,(R u101 (R Z1904 u69 69) 101),(R u120 Z2790 120)⟩,⟨⟨Z519,(R Z3917 u127 127),Z519,Z519⟩,(R u120 Z1227 120),Z2135,(R (R (R Z3076 u28 28) u44 44) u58 58)⟩,⟨⟨Z645,Z4001,Z645,Z645⟩,Z1553,Z2335,Z3359⟩⟩,⟨⟨⟨Z154,Z3644,Z154,Z154⟩,⟨(R Z930 u81 81),(R Z4102 u127 127),(R Z930 u81 81),(R Z930 u81 81)⟩,Z1801,Z2641⟩,⟨⟨(R u1 Z421 1),Z3824,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u21 Z1083 21),(R u101 Z1940 101),(R u120 Z2886 120)⟩,⟨⟨Z542,Z3934,Z542,Z542⟩,Z1296,Z2188,(R u121 Z3138 121)⟩,⟨⟨Z734,Z4028,Z734,Z734⟩,Z1580,Z2374,Z3436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3495,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z783,Z4051,Z783,Z783⟩,(R u37 (R u1 Z1677 1) 37),(R (R Z2429 u112 112) u127 127)⟩,⟨⟨Z184,Z3710,Z184,Z184⟩,⟨Z971,(R Z4124 u112 112),Z971,Z971⟩,(R Z1843 u44 44),Z2677⟩,⟨⟨Z475,Z3876,Z475,Z475⟩,(R u85 Z1159 85),Z2009,(R u121 Z2936 121)⟩,⟨⟨Z570,Z3958,Z570,Z570⟩,(R Z1389 u92 92),Z2258,(R u64 Z3270 64)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3525,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z806,Z4068,Z806,Z806⟩,Z1735,(R u121 Z2516 121)⟩,⟨⟨(R Z298 u69 69),Z3756,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1015 u28 28),Z4142,(R Z1015 u28 28),(R Z1015 u28 28)⟩,(R u37 Z1879 37),Z2693⟩,⟨⟨Z501,Z3904,Z501,Z501⟩,Z1214,(R u57 Z2067 57),(R u57 Z3011 57)⟩,⟨⟨(R Z614 u92 92),Z3976,(R Z614 u92 92),(R Z614 u92 92)⟩,(R u94 Z1536 94),Z2299,Z3327⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3579,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z899,(R Z4085 u112 112),Z899,Z899⟩,Z1773,(R Z2591 u122 122)⟩,⟨⟨Z376,Z3784,Z376,Z376⟩,⟨(R u21 Z1057 21),Z4165,(R u21 Z1057 21),(R u21 Z1057 21)⟩,(R u37 Z1910 37),(R u120 Z2794 120)⟩,⟨⟨Z524,Z3922,Z524,Z524⟩,(R u57 Z1242 57),(R Z2142 u58 58),(R (R (R Z3101 u92 92) u122 122) u128 128)⟩,⟨⟨(R Z666 u69 69),(R Z4015 u127 127),(R Z666 u69 69),(R Z666 u69 69)⟩,Z1560,Z2342,Z3388⟩⟩,⟨⟨⟨Z159,Z3652,Z159,Z159⟩,⟨(R Z934 u81 81),Z4106,(R Z934 u81 81),(R Z934 u81 81)⟩,Z1813,Z2645⟩,⟨⟨(R u65 Z440 65),Z3835,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1109 85),(R u37 Z1961 37),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z546,(R Z3939 u127 127),Z546,Z546⟩,(R (R Z1312 u28 28) u58 58),(R Z2194 u44 44),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z749,(R Z4033 u127 127),Z749,Z749⟩,Z1587,Z2382,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3505,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z789,Z4055,Z789,Z789⟩,(R u101 (R u65 Z1703 65) 101),Z2437⟩,⟨⟨Z188,Z3716,Z188,Z188⟩,⟨(R Z983 u81 81),Z4128,(R Z983 u81 81),(R Z983 u81 81)⟩,Z1855,Z2681⟩,⟨⟨Z479,Z3885,Z479,Z479⟩,(R u85 Z1169 85),Z2022,(R u121 Z2940 121)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z3963,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,Z1393,Z2265,(R u64 Z3277 64)⟩⟩,⟨⟨⟨Z88,Z3559,Z88,Z88⟩,⟨Z817,Z4072,Z817,Z817⟩,Z1752,Z2548⟩,⟨⟨Z309,Z3760,Z309,Z309⟩,⟨Z1031,(R Z4147 u127 127),Z1031,Z1031⟩,(R u101 Z1890 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z506,Z3908,Z506,Z506⟩,(R u120 Z1218 120),(R u57 Z2080 57),(R u57 Z3015 57)⟩,⟨⟨Z619,Z3981,Z619,Z619⟩,(R u94 Z1540 94),(R u101 Z2313 101),Z3333⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3616,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z908,Z4089,Z908,Z908⟩,Z1785,Z2604⟩,⟨⟨Z402,Z3792,Z402,Z402⟩,(R u85 Z1064 85),(R u101 Z1932 101),Z2823⟩,⟨⟨Z530,Z3926,Z530,Z530⟩,(R u57 Z1254 57),Z2156,(R u57 Z3106 57)⟩,⟨⟨Z693,Z4020,Z693,Z693⟩,Z1569,Z2348,Z3410⟩⟩,⟨⟨⟨Z164,Z3658,Z164,Z164⟩,⟨Z944,Z4111,Z944,Z944⟩,Z1818,Z2650⟩,⟨⟨Z455,Z3858,Z455,Z455⟩,(R u21 Z1130 21),(R u37 Z1972 37),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z551,Z3944,Z551,Z551⟩,Z1322,Z2205,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z771,Z4038,Z771,Z771⟩,(R Z1605 u127 127),Z2388,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3467,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z776,Z4043,Z776,Z776⟩,(R u94 Z1634 94),Z2395⟩,⟨⟨Z176,Z3666,Z176,Z176⟩,⟨Z957,Z4116,Z957,Z957⟩,Z1825,Z2661⟩,⟨⟨Z466,Z3863,Z466,Z466⟩,(R u21 Z1141 21),(R u101 Z1987 101),(R u57 Z2924 57)⟩,⟨⟨Z558,Z3950,Z558,Z558⟩,(R Z1362 u28 28),Z2220,(R u64 Z3221 64)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3512,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z795,Z4060,Z795,Z795⟩,Z1726,(R u64 Z2449 64)⟩,⟨⟨Z262,Z3724,Z262,Z262⟩,⟨Z992,(R Z4134 u112 112),Z992,Z992⟩,Z1866,(R u120 Z2686 120)⟩,⟨⟨Z492,Z3895,Z492,Z492⟩,Z1187,(R u120 Z2043 120),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z600,Z3969,Z600,Z600⟩,(R Z1470 u30 30),(R Z2274 u112 112),Z3317⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3568,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z4078 u127 127),(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1758,(R Z2565 u58 58)⟩,⟨⟨Z335,Z3773,Z335,Z335⟩,⟨(R Z1040 u92 92),(R Z4153 u127 127),(R Z1040 u92 92),(R Z1040 u92 92)⟩,(R u101 Z1896 101),Z2753⟩,⟨⟨Z516,Z3913,Z516,Z516⟩,(R u120 Z1224 120),(R u121 Z2102 121),(R u121 Z3040 121)⟩,⟨⟨(R Z642 u5 5),Z3995,(R Z642 u5 5),(R Z642 u5 5)⟩,(R u94 Z1545 94),Z2329,Z3345⟩⟩,⟨⟨⟨Z150,Z3637,Z150,Z150⟩,⟨Z924,Z4099,Z924,Z924⟩,Z1798,Z2619⟩,⟨⟨(R u1 Z408 1),Z3820,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1077 21),(R u101 Z1937 101),(R u120 Z2839 120)⟩,⟨⟨Z538,(R Z3931 u112 112),Z538,Z538⟩,(R u121 Z1274 121),(R Z2168 u122 122),(R u57 Z3124 57)⟩,⟨⟨(R u94 Z716 94),(R Z4025 u112 112),(R u94 Z716 94),(R u94 Z716 94)⟩,Z1574,Z2365,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3488,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z780,Z4048,Z780,Z780⟩,(R (R Z1657 u92 92) u128 128),Z2406⟩,⟨⟨Z181,Z3691,Z181,Z181⟩,⟨Z968,Z4121,Z968,Z968⟩,(R Z1839 u44 44),(R u120 Z2674 120)⟩,⟨⟨Z472,Z3871,Z472,Z472⟩,(R u85 Z1156 85),(R u101 Z1997 101),(R u57 Z2928 57)⟩,⟨⟨Z565,Z3954,Z565,Z565⟩,(R Z1366 u28 28),Z2252,(R u64 Z3265 64)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3519,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z801,Z4065,Z801,Z801⟩,Z1730,Z2488⟩,⟨⟨Z284,Z3749,Z284,Z284⟩,⟨Z1012,(R Z4139 u112 112),Z1012,Z1012⟩,Z1870,(R u120 Z2690 120)⟩,⟨⟨Z498,Z3901,Z498,Z498⟩,Z1199,(R u120 Z2056 120),(R u57 Z3002 57)⟩,⟨⟨Z609,Z3973,Z609,Z609⟩,(R u94 Z1530 94),(R u37 Z2287 37),Z3322⟩⟩,⟨⟨⟨Z113,Z3574,Z113,Z113⟩,⟨Z896,Z4082,Z896,Z896⟩,Z1765,Z2586⟩,⟨⟨(R Z349 u69 69),Z3780,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u21 Z1048 21),Z4159,(R u21 Z1048 21),(R u21 Z1048 21)⟩,(R u37 Z1906 37),(R u120 Z2791 120)⟩,⟨⟨Z520,Z3918,Z520,Z520⟩,(R u120 Z1228 120),(R (R Z2138 u44 44) u58 58),Z3086⟩,⟨⟨Z647,Z4003,Z647,Z647⟩,Z1554,Z2336,Z3372⟩⟩,⟨⟨⟨Z155,Z3645,Z155,Z155⟩,⟨(R Z931 u81 81),Z4103,(R Z931 u81 81),(R Z931 u81 81)⟩,Z1808,Z2642⟩,⟨⟨Z429,Z3825,Z429,Z429⟩,(R u85 Z1103 85),Z1958,(R u120 Z2888 120)⟩,⟨⟨Z543,Z3935,Z543,Z543⟩,(R (R Z1309 u28 28) u30 30),(R Z2191 u44 44),Z3158⟩,⟨⟨Z736,Z4029,Z736,Z736⟩,Z1582,Z2375,Z3437⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3496,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z784,Z4052,Z784,Z784⟩,(R u37 (R u1 Z1678 1) 37),(R (R Z2431 u112 112) u127 127)⟩,⟨⟨Z185,Z3712,Z185,Z185⟩,⟨Z972,Z4125,Z972,Z972⟩,(R Z1844 u44 44),(R u120 Z2678 120)⟩,⟨⟨Z476,Z3880,Z476,Z476⟩,(R u85 Z1166 85),Z2011,(R u121 Z2937 121)⟩,⟨⟨(R Z587 u44 44),Z3959,(R Z587 u44 44),(R Z587 u44 44)⟩,(R Z1390 u92 92),Z2259,(R u64 Z3271 64)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3545,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z809,Z4069,Z809,Z809⟩,Z1737,(R Z2537 u81 81)⟩,⟨⟨Z300,Z3757,Z300,Z300⟩,⟨Z1018,Z4143,Z1018,Z1018⟩,(R u37 Z1885 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z503,Z3905,Z503,Z503⟩,(R u120 Z1215 120),(R u57 Z2070 57),(R u57 Z3012 57)⟩,⟨⟨(R Z615 u92 92),Z3978,(R Z615 u92 92),(R Z615 u92 92)⟩,(R u94 Z1537 94),(R u101 Z2304 101),Z3328⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3589,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z901,(R Z4086 u112 112),Z901,Z901⟩,Z1774,(R Z2592 u122 122)⟩,⟨⟨Z377,Z3786,Z377,Z377⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z4166 u127 127),(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,(R u37 Z1911 37),Z2797⟩,⟨⟨Z525,Z3923,Z525,Z525⟩,(R u57 Z1245 57),(R (R Z2143 u44 44) u58 58),(R (R Z3102 u92 92) u122 122)⟩,⟨⟨(R Z669 u69 69),Z4017,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1563,Z2345,Z3390⟩⟩,⟨⟨⟨Z160,Z3653,Z160,Z160⟩,⟨Z936,Z4107,Z936,Z936⟩,Z1814,Z2646⟩,⟨⟨(R u65 Z441 65),Z3840,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u94 (R u85 Z1110 85) 94),(R u37 Z1969 37),(R u120 Z2908 120)⟩,⟨⟨Z547,Z3940,Z547,Z547⟩,(R (R Z1313 u30 30) u58 58),(R Z2195 u44 44),(R u94 Z3193 94)⟩,⟨⟨Z750,Z4034,Z750,Z750⟩,Z1591,Z2383,Z3449⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3506,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z790,(R Z4056 u112 112),Z790,Z790⟩,(R u101 (R u65 Z1704 65) 101),(R u64 Z2438 64)⟩,⟨⟨Z190,Z3718,Z190,Z190⟩,⟨(R Z985 u81 81),Z4130,(R Z985 u81 81),(R Z985 u81 81)⟩,Z1858,Z2682⟩,⟨⟨Z480,Z3886,Z480,Z480⟩,(R u85 Z1170 85),Z2024,(R u121 Z2941 121)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z3964,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R u21 Z1461 21),Z2269,(R u64 Z3280 64)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3560,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z820,Z4073,Z820,Z820⟩,Z1753,Z2551⟩,⟨⟨(R Z323 u5 5),Z3761,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨(R Z1036 u92 92),Z4148,(R Z1036 u92 92),(R Z1036 u92 92)⟩,(R u101 Z1891 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z510,(R Z3909 u112 112),Z510,Z510⟩,Z1219,(R u57 Z2083 57),(R u121 Z3027 121)⟩,⟨⟨Z621,Z3983,Z621,Z621⟩,(R u94 Z1541 94),(R u101 Z2316 101),Z3335⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3619,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z920,Z4090,Z920,Z920⟩,Z1788,Z2607⟩,⟨⟨Z403,Z3810,Z403,Z403⟩,(R u85 Z1066 85),(R u101 Z1933 101),Z2824⟩,⟨⟨Z531,Z3927,Z531,Z531⟩,Z1256,Z2158,(R u57 Z3111 57)⟩,⟨⟨(R Z694 u30 30),Z4021,(R Z694 u30 30),(R Z694 u30 30)⟩,Z1570,Z2353,Z3412⟩⟩,⟨⟨⟨Z172,Z3660,Z172,Z172⟩,⟨Z945,Z4112,Z945,Z945⟩,Z1819,Z2651⟩,⟨⟨Z459,Z3859,Z459,Z459⟩,(R u21 Z1131 21),(R u37 Z1973 37),(R u57 Z2920 57)⟩,⟨⟨Z554,Z3945,Z554,Z554⟩,(R u94 Z1331 94),Z2206,(R u64 Z3213 64)⟩,⟨⟨Z772,Z4039,Z772,Z772⟩,Z1606,Z2389,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3469,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z777,Z4044,Z777,Z777⟩,(R u94 Z1635 94),Z2399⟩,⟨⟨Z177,Z3668,Z177,Z177⟩,⟨Z959,Z4117,Z959,Z959⟩,Z1830,Z2662⟩,⟨⟨Z469,Z3864,Z469,Z469⟩,(R u21 Z1142 21),(R u101 Z1988 101),(R u57 Z2925 57)⟩,⟨⟨Z559,Z3951,Z559,Z559⟩,(R Z1363 u28 28),Z2221,Z3227⟩⟩,⟨⟨⟨Z61,Z3514,Z61,Z61⟩,⟨Z796,Z4062,Z796,Z796⟩,Z1727,(R u64 Z2451 64)⟩,⟨⟨Z264,Z3733,Z264,Z264⟩,⟨Z993,(R Z4135 u112 112),Z993,Z993⟩,Z1867,Z2687⟩,⟨⟨Z495,Z3896,Z495,Z495⟩,Z1188,(R u120 Z2047 120),Z2999⟩,⟨⟨Z602,Z3970,Z602,Z602⟩,(R u94 (R u85 Z1475 85) 94),(R u37 Z2278 37),Z3318⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3569,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u21 (R u1 Z849 1) 21),Z4079,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1760,(R Z2567 u58 58)⟩,⟨⟨Z343,Z3774,Z343,Z343⟩,⟨(R Z1041 u92 92),Z4156,(R Z1041 u92 92),(R Z1041 u92 92)⟩,(R u101 Z1898 101),Z2770⟩,⟨⟨Z517,Z3915,Z517,Z517⟩,Z1225,(R u121 Z2106 121),(R u121 Z3041 121)⟩,⟨⟨(R Z643 u5 5),Z3997,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u94 Z1546 94),Z2330,Z3351⟩⟩,⟨⟨⟨Z151,Z3639,Z151,Z151⟩,⟨Z925,Z4100,Z925,Z925⟩,Z1799,Z2630⟩,⟨⟨(R u1 Z411 1),Z3821,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u21 Z1080 21),(R u101 Z1938 101),(R u120 Z2842 120)⟩,⟨⟨Z539,Z3932,Z539,Z539⟩,(R u121 Z1277 121),(R Z2169 u122 122),Z3129⟩,⟨⟨Z719,Z4026,Z719,Z719⟩,Z1577,Z2372,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3491,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z781,(R Z4049 u127 127),Z781,Z781⟩,(R u37 (R u1 Z1666 1) 37),Z2421⟩,⟨⟨Z182,Z3707,Z182,Z182⟩,⟨Z969,Z4122,Z969,Z969⟩,(R Z1840 u44 44),Z2675⟩,⟨⟨Z473,Z3872,Z473,Z473⟩,(R u85 Z1157 85),(R u101 Z1998 101),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z566,Z3955,Z566,Z566⟩,Z1367,Z2253,(R u64 Z3267 64)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3521,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z804,Z4066,Z804,Z804⟩,Z1732,(R u57 Z2490 57)⟩,⟨⟨Z288,Z3752,Z288,Z288⟩,⟨(R Z1013 u28 28),(R (R Z4140 u112 112) u127 127),(R Z1013 u28 28),(R Z1013 u28 28)⟩,(R u37 Z1873 37),(R u120 Z2691 120)⟩,⟨⟨Z499,Z3902,Z499,Z499⟩,(R Z1206 u56 56),(R Z2059 u112 112),(R u57 Z3003 57)⟩,⟨⟨(R Z612 u92 92),Z3974,(R Z612 u92 92),(R Z612 u92 92)⟩,(R u94 Z1532 94),(R u37 Z2290 37),Z3323⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3577,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z897,Z4083,Z897,Z897⟩,Z1770,(R Z2588 u122 122)⟩,⟨⟨Z353,Z3782,Z353,Z353⟩,⟨(R u21 Z1050 21),(R Z4160 u127 127),(R u21 Z1050 21),(R u21 Z1050 21)⟩,(R u37 Z1907 37),(R u120 Z2792 120)⟩,⟨⟨Z521,Z3919,Z521,Z521⟩,Z1235,(R (R Z2140 u44 44) u58 58),(R (R Z3099 u122 122) u128 128)⟩,⟨⟨Z648,Z4011,Z648,Z648⟩,Z1558,Z2340,Z3380⟩⟩,⟨⟨⟨Z156,Z3649,Z156,Z156⟩,⟨(R Z932 u81 81),Z4104,(R Z932 u81 81),(R Z932 u81 81)⟩,Z1809,Z2643⟩,⟨⟨(R u65 Z434 65),Z3830,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u94 (R u85 Z1104 85) 94),(R u37 Z1959 37),(R u120 Z2895 120)⟩,⟨⟨Z544,Z3937,Z544,Z544⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z2192 u44 44),Z3166⟩,⟨⟨Z747,Z4031,Z747,Z747⟩,Z1584,(R Z2377 u112 112),Z3439⟩⟩⟩,⟨⟨⟨⟨Z35,Z3500,Z35,Z35⟩,⟨Z786,Z4053,Z786,Z786⟩,(R u101 (R u65 Z1692 65) 101),(R (R Z2432 u112 112) u127 127)⟩,⟨⟨Z186,Z3713,Z186,Z186⟩,⟨Z979,Z4126,Z979,Z979⟩,Z1845,(R u120 Z2679 120)⟩,⟨⟨Z477,Z3881,Z477,Z477⟩,(R u85 Z1167 85),Z2016,(R u121 Z2938 121)⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z3960 u127 127),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,(R Z1391 u92 92),Z2263,(R u64 Z3274 64)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3546,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z811,(R Z4070 u112 112),Z811,Z811⟩,Z1749,Z2541⟩,⟨⟨Z305,Z3758,Z305,Z305⟩,⟨Z1019,Z4145,Z1019,Z1019⟩,(R u37 (R Z1888 u5 5) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z504,Z3906,Z504,Z504⟩,Z1216,(R u57 Z2074 57),(R u57 Z3013 57)⟩,⟨⟨(R Z616 u92 92),Z3979,(R Z616 u92 92),(R Z616 u92 92)⟩,(R u94 Z1538 94),(R u101 Z2310 101),Z3329⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3608,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z903,Z4087,Z903,Z903⟩,Z1775,(R Z2593 u122 122)⟩,⟨⟨Z378,Z3789,Z378,Z378⟩,⟨(R u85 Z1060 85),(R Z4167 u127 127),(R u85 Z1060 85),(R u85 Z1060 85)⟩,(R u37 Z1912 37),Z2804⟩,⟨⟨Z528,Z3924,Z528,Z528⟩,(R u57 Z1248 57),Z2144,(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨Z671,Z4018,Z671,Z671⟩,Z1565,Z2346,Z3399⟩⟩,⟨⟨⟨Z161,Z3654,Z161,Z161⟩,⟨Z941,Z4108,Z941,Z941⟩,Z1815,Z2647⟩,⟨⟨(R u65 Z446 65),Z3841,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u94 (R u85 Z1111 85) 94),(R u37 Z1970 37),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z548,Z3941,Z548,Z548⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2196,(R u94 Z3194 94)⟩,⟨⟨Z755,Z4035,Z755,Z755⟩,Z1596,Z2385,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3508,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z792,Z4057,Z792,Z792⟩,Z1712,Z2439⟩,⟨⟨Z247,Z3719,Z247,Z247⟩,⟨(R Z988 u81 81),Z4131,(R Z988 u81 81),(R Z988 u81 81)⟩,Z1859,Z2683⟩,⟨⟨Z484,Z3888,Z484,Z484⟩,(R u85 Z1171 85),Z2026,(R u121 Z2942 121)⟩,⟨⟨Z592,Z3965,Z592,Z592⟩,(R u21 Z1462 21),(R Z2270 u112 112),(R u64 Z3283 64)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3563,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z825 u112 112),Z4074,(R Z825 u112 112),(R Z825 u112 112)⟩,Z1754,Z2557⟩,⟨⟨(R Z326 u5 5),Z3762,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R Z1037 u92 92),Z4149,(R Z1037 u92 92),(R Z1037 u92 92)⟩,(R u101 Z1892 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z512,Z3910,Z512,Z512⟩,(R u120 Z1221 120),(R u121 Z2093 121),(R u121 Z3028 121)⟩,⟨⟨Z622,Z3985,Z622,Z622⟩,(R u94 Z1542 94),(R u101 Z2317 101),Z3337⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3620,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z921,Z4092,Z921,Z921⟩,Z1791,Z2615⟩,⟨⟨Z404,Z3811,Z404,Z404⟩,(R u85 Z1068 85),(R u101 Z1934 101),(R Z2829 u56 56)⟩,⟨⟨Z532,Z3928,Z532,Z532⟩,(R u121 Z1265 121),(R Z2164 u122 122),(R u57 Z3112 57)⟩,⟨⟨(R Z697 u30 30),Z4022,(R Z697 u30 30),(R Z697 u30 30)⟩,Z1571,Z2354,Z3417⟩⟩,⟨⟨⟨Z173,Z3661,Z173,Z173⟩,⟨Z946,(R Z4113 u127 127),Z946,Z946⟩,Z1821,Z2655⟩,⟨⟨Z460,Z3860,Z460,Z460⟩,(R u21 Z1132 21),(R u37 Z1974 37),(R u57 Z2921 57)⟩,⟨⟨Z555,Z3946,Z555,Z555⟩,(R (R Z1338 u92 92) u122 122),Z2217,(R u64 Z3214 64)⟩,⟨⟨Z773,Z4040,Z773,Z773⟩,(R u64 Z1615 64),Z2390,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3470,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z778,Z4045,Z778,Z778⟩,Z1640,Z2400⟩,⟨⟨Z179,Z3670,Z179,Z179⟩,⟨Z962,Z4118,Z962,Z962⟩,Z1831,Z2663⟩,⟨⟨Z470,Z3866,Z470,Z470⟩,(R u21 Z1144 21),(R u101 Z1995 101),(R u57 Z2926 57)⟩,⟨⟨Z560,(R Z3952 u112 112),Z560,Z560⟩,(R Z1364 u28 28),Z2222,Z3231⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3515,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z798,Z4063,Z798,Z798⟩,Z1728,(R u64 Z2455 64)⟩,⟨⟨(R Z270 u5 5),Z3742,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z995,(R Z4136 u112 112),Z995,Z995⟩,Z1868,Z2688⟩,⟨⟨Z496,Z3897,Z496,Z496⟩,Z1193,(R u120 Z2049 120),(R u57 Z3000 57)⟩,⟨⟨Z604,Z3971,Z604,Z604⟩,(R u94 Z1527 94),(R u37 Z2284 37),Z3319⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3570,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z883,Z4080,Z883,Z883⟩,Z1761,Z2577⟩,⟨⟨Z346,Z3775,Z346,Z346⟩,⟨(R u21 Z1044 21),Z4157,(R u21 Z1044 21),(R u21 Z1044 21)⟩,(R u101 Z1901 101),(R Z2777 u56 56)⟩,⟨⟨Z518,Z3916,Z518,Z518⟩,(R u120 Z1226 120),Z2117,Z3052⟩,⟨⟨(R Z644 u5 5),(R Z3999 u112 112),(R Z644 u5 5),(R Z644 u5 5)⟩,(R u94 Z1547 94),Z2333,Z3353⟩⟩,⟨⟨⟨Z153,Z3641,Z153,Z153⟩,⟨Z929,(R Z4101 u127 127),Z929,Z929⟩,Z1800,Z2639⟩,⟨⟨(R u1 Z417 1),Z3823,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u21 Z1082 21),(R u101 Z1939 101),(R Z2858 u127 127)⟩,⟨⟨Z541,Z3933,Z541,Z541⟩,Z1288,Z2170,(R u121 Z3137 121)⟩,⟨⟨Z724,Z4027,Z724,Z724⟩,Z1579,Z2373,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3493,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z782,Z4050,Z782,Z782⟩,(R u37 (R u1 Z1672 1) 37),Z2426⟩,⟨⟨Z183,Z3708,Z183,Z183⟩,⟨Z970,(R Z4123 u127 127),Z970,Z970⟩,(R Z1842 u44 44),Z2676⟩,⟨⟨Z474,Z3875,Z474,Z474⟩,(R u85 Z1158 85),(R u101 Z1999 101),(R u121 Z2935 121)⟩,⟨⟨Z567,Z3956,Z567,Z567⟩,(R Z1388 u92 92),Z2257,(R u64 Z3268 64)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3524,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z805,Z4067,Z805,Z805⟩,Z1734,Z2511⟩,⟨⟨(R Z297 u69 69),Z3754,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1014 u28 28),Z4141,(R Z1014 u28 28),(R Z1014 u28 28)⟩,(R u37 Z1875 37),(R u120 Z2692 120)⟩,⟨⟨Z500,Z3903,Z500,Z500⟩,Z1213,Z2064,(R u57 Z3010 57)⟩,⟨⟨Z613,Z3975,Z613,Z613⟩,(R u94 Z1533 94),(R u37 Z2291 37),Z3325⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3578,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z898,Z4084,Z898,Z898⟩,Z1771,(R Z2589 u122 122)⟩,⟨⟨Z370,Z3783,Z370,Z370⟩,⟨(R u21 Z1052 21),(R Z4161 u127 127),(R u21 Z1052 21),(R u21 Z1052 21)⟩,(R u37 Z1908 37),(R u120 Z2793 120)⟩,⟨⟨Z522,Z3920,Z522,Z522⟩,(R u57 Z1239 57),(R (R Z2141 u44 44) u58 58),(R (R (R Z3100 u92 92) u122 122) u128 128)⟩,⟨⟨(R Z665 u69 69),Z4013,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1559,Z2341,Z3384⟩⟩,⟨⟨⟨Z158,Z3651,Z158,Z158⟩,⟨(R Z933 u81 81),(R Z4105 u112 112),(R Z933 u81 81),(R Z933 u81 81)⟩,Z1811,Z2644⟩,⟨⟨(R u65 Z437 65),Z3833,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u94 (R u85 Z1107 85) 94),(R u37 Z1960 37),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z545,Z3938,Z545,Z545⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z2193 u44 44),(R u64 Z3172 64)⟩,⟨⟨Z748,Z4032,Z748,Z748⟩,Z1585,(R Z2379 u112 112),Z3445⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3501,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z788,Z4054,Z788,Z788⟩,(R u101 (R u65 Z1698 65) 101),(R (R Z2433 u112 112) u127 127)⟩,⟨⟨Z187,Z3715,Z187,Z187⟩,⟨Z980,Z4127,Z980,Z980⟩,Z1851,(R u120 Z2680 120)⟩,⟨⟨Z478,Z3882,Z478,Z478⟩,(R u85 Z1168 85),Z2020,(R u121 Z2939 121)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z3961,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R Z1392 u92 92),Z2264,(R u64 Z3276 64)⟩⟩,⟨⟨⟨Z87,Z3547,Z87,Z87⟩,⟨Z815,Z4071,Z815,Z815⟩,Z1750,Z2545⟩,⟨⟨Z308,Z3759,Z308,Z308⟩,⟨Z1027,Z4146,Z1027,Z1027⟩,(R u101 Z1889 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z505,Z3907,Z505,Z505⟩,(R u120 Z1217 120),(R u57 Z2076 57),(R u57 Z3014 57)⟩,⟨⟨(R Z617 u92 92),(R Z3980 u127 127),(R Z617 u92 92),(R Z617 u92 92)⟩,(R u94 Z1539 94),(R u101 Z2311 101),Z3331⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3613,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z906,Z4088,Z906,Z906⟩,Z1782,Z2594⟩,⟨⟨Z400,Z3791,Z400,Z400⟩,(R u85 Z1062 85),(R u37 Z1913 37),Z2806⟩,⟨⟨Z529,Z3925,Z529,Z529⟩,(R u57 Z1251 57),Z2154,Z3105⟩,⟨⟨Z678,Z4019,Z678,Z678⟩,Z1566,Z2347,Z3408⟩⟩,⟨⟨⟨Z163,Z3656,Z163,Z163⟩,⟨Z943,Z4109,Z943,Z943⟩,Z1817,Z2649⟩,⟨⟨(R u65 Z450 65),Z3854,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1129,(R u37 Z1971 37),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z550,Z3943,Z550,Z550⟩,(R u94 Z1319 94),Z2200,(R u94 Z3204 94)⟩,⟨⟨Z759,Z4036,Z759,Z759⟩,(R Z1603 u127 127),Z2387,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3509,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z793,Z4058,Z793,Z793⟩,Z1723,(R u64 Z2443 64)⟩,⟨⟨Z258,Z3721,Z258,Z258⟩,⟨Z989,(R Z4132 u127 127),Z989,Z989⟩,Z1862,(R u120 Z2684 120)⟩,⟨⟨Z488,Z3889,Z488,Z488⟩,Z1180,Z2029,(R u121 Z2943 121)⟩,⟨⟨Z596,Z3966,Z596,Z596⟩,(R u21 Z1464 21),(R Z2271 u112 112),(R u64 (R Z3286 u56 56) 64)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3564,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u21 (R u1 Z836 1) 21),Z4076,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1755,(R Z2562 u58 58)⟩,⟨⟨Z331,Z3763,Z331,Z331⟩,⟨Z1038,Z4151,Z1038,Z1038⟩,(R u101 Z1894 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z513,Z3911,Z513,Z513⟩,Z1222,(R u121 Z2096 121),(R u121 Z3029 121)⟩,⟨⟨Z625,Z3987,Z625,Z625⟩,(R u94 Z1543 94),(R u101 Z2320 101),Z3339⟩⟩,⟨⟨⟨Z141,Z3632,Z141,Z141⟩,⟨Z922,Z4097,Z922,Z922⟩,Z1796,Z2616⟩,⟨⟨Z405,Z3813,Z405,Z405⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1935 101),(R Z2830 u56 56)⟩,⟨⟨Z533,Z3929,Z533,Z533⟩,(R u121 Z1268 121),(R Z2166 u122 122),(R u57 Z3117 57)⟩,⟨⟨(R u94 Z705 94),Z4023,(R u94 Z705 94),(R u94 Z705 94)⟩,Z1572,Z2361,Z3424⟩⟩,⟨⟨⟨Z174,Z3663,Z174,Z174⟩,⟨Z954,Z4114,Z954,Z954⟩,Z1822,Z2656⟩,⟨⟨Z462,Z3861,Z462,Z462⟩,(R u21 Z1133 21),(R u101 Z1985 101),(R u57 Z2922 57)⟩,⟨⟨Z556,Z3947,Z556,Z556⟩,Z1341,Z2218,(R u64 Z3219 64)⟩,⟨⟨Z774,(R Z4041 u112 112),Z774,Z774⟩,(R u64 Z1626 64),Z2392,Z3463⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)

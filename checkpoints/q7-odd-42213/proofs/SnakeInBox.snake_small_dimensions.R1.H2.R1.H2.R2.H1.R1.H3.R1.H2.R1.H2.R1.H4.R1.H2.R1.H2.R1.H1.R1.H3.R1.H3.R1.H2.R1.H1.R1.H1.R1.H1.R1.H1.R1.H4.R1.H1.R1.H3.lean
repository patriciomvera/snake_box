import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2611128 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244315) (lf 57349) (lf 57349)) (lf 123708011454617) (lf 56630687948871) (lf 140202833862875)) (node (node (lf 110511187370117) (lf 3260747) (lf 110511187370117) (lf 110511187370117)) (lf 15906218149) (lf 13758931085) (lf 127008828350631)) (node (node (lf 46731190542357) (lf 3416479) (lf 46731190542357) (lf 46731190542357)) (lf 1564851) (lf 121510599237843) (lf 9224480056518695862450)) (node (node (lf 120409073868947) (lf 136351522422836) (lf 120409073868947) (lf 120409073868947)) (lf 139100906021021) (lf 16846135515) (lf 2089087))) (node (node (node (lf 10000343173) (lf 3309863) (lf 10000343173) (lf 10000343173)) (lf 1368103) (lf 1035945575462789254) (lf 1585320401323032608)) (node (node (lf 112710479093893) (lf 3473751) (lf 112710479093893) (lf 112710479093893)) (lf 11879702695) (lf 14027448519) (lf 128108608430249)) (node (node (lf 86321931657349) (lf 117657408552976) (lf 86321931657349) (lf 86321931657349)) (lf 1384601) (lf 122610110882003) (lf 2089207)) (node (node (lf 8117414157133615939732) (lf 1638472) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 8523358271) (lf 53332555767837) (lf 9445881518900173848766))) (node (node (node (lf 4764917767) (lf 3375413) (lf 4764917767) (lf 4764917767)) (lf 22542605918217) (lf 128107668906181) (lf 9445746397716005191840)) (node (node (lf 82209907429028706310520840) (lf 3162467) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 35737416572945) (lf 12396644407632502292496) (lf 69826438291503)) (node (node (lf 47830433718291) (lf 138548666662936) (lf 47830433718291) (lf 47830433718291)) (lf 8254890043) (lf 119311441764505) (lf 8389615707)) (node (node (lf 10551816850932691550222) (lf 139652339056726) (lf 10551816850932691550222) (lf 10551816850932691550222)) (lf 11806208975238779502624) (lf 139103053766813) (lf 3187075))) (node (node (node (lf 40133852209159) (lf 3506497) (lf 40133852209159) (lf 40133852209159)) (lf 1532079) (lf 5436448837) (lf 1062977070576468132)) (node (node (lf 12013707411) (lf 3359091) (lf 12013707411) (lf 12013707411)) (lf 1532083) (lf 5704933395) (lf 1666398938913718322)) (node (node (lf 13745439023113) (lf 109962437656616) (lf 13745439023113) (lf 13745439023113)) (lf 33539064504349) (lf 136903761928345) (lf 1711436586065559612)) (node (lf 53328528777241) (lf 117111747322053) (lf 69825498701915) (lf 3178765)))) (node (node (node (node (lf 1204357) (lf 3522845) (lf 1204357) (lf 1204357)) (lf 1351717) (lf 118211393167559) (lf 140202699612375)) (node (node (lf 110512261243017) (lf 3178833) (lf 110512261243017) (lf 110512261243017)) (lf 8707709976289488437388) (lf 8707854109071898083468) (lf 9076843046387410583718)) (node (node (lf 29139004465157) (lf 3383707) (lf 29139004465157) (lf 29139004465157)) (lf 1564823) (lf 9003002018649834406084) (lf 2072821)) (node (node (lf 119859250946194) (lf 116561118134336) (lf 119859250946194) (lf 119859250946194)) (lf 103915996946589) (lf 14967070875) (lf 1720444884026638398))) (node (node (node (lf 11074117765) (lf 3522857) (lf 11074117765) (lf 11074117765)) (lf 1324083581899038726) (lf 40136939708425) (lf 141302345490649)) (node (node (lf 918828892453707908) (lf 3178845) (lf 918828892453707908) (lf 918828892453707908)) (lf 11745419407) (lf 16040714439) (lf 136904835670185)) (node (node (lf 99516339626117) (lf 139647641436176) (lf 99516339626117) (lf 99516339626117)) (lf 12953493657) (lf 122609976631495) (lf 2039929)) (node (node (lf 2214813719) (lf 117661971955796) (lf 2214813719) (lf 2214813719)) (lf 12953575611) (lf 68725718556749) (lf 141304359002305))) (node (node (node (lf 11208302727) (lf 3522869) (lf 11208302727) (lf 11208302727)) (lf 10920940892388331929636) (lf 8560262138234951729288) (lf 1859683)) (node (node (lf 6493974569610265067656) (lf 3359079) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 97318390276241) (lf 123709085556937) (lf 140203773452495)) (node (node (lf 5838659603) (lf 105563585773596) (lf 5838659603) (lf 5838659603)) (lf 94905178124558541550665754) (lf 136903762043081) (lf 8255135803)) (node (node (lf 1318945) (lf 138553498501216) (lf 1318945) (lf 1318945)) (lf 1441187618913386528) (lf 139103322218701) (lf 3260675))) (node (node (node (lf 40134925950981) (lf 3260741) (lf 40134925950981) (lf 40134925950981)) (lf 4094042157) (lf 6241755205) (lf 1892455)) (node (node (lf 14161207443) (lf 3424633) (lf 14161207443) (lf 14161207443)) (lf 33538661834773) (lf 14698586323) (lf 2007251)) (node (node (lf 1261021641035644936) (lf 126455112319016) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 68723839311925) (lf 9150562459341049888920) (lf 141304224768221)) (node (lf 53328528744465) (lf 117111478853765) (lf 6510338135) (lf 3293455)))) (node (node (node (node (lf 1409359877) (lf 3326241) (lf 1409359877) (lf 1409359877)) (lf 1315079681447600132) (lf 118210990497927) (lf 1144036915530088654)) (node (node (lf 7379454317793767399558) (lf 3375445) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 3288719375) (lf 7449747535) (lf 66527500755017)) (node (node (lf 83417800140907063963435012) (lf 3539327) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1107989973884518550) (lf 9003002017000365523092) (lf 2007221)) (node (node (lf 85837127663781805736280084) (lf 1572928) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 7084401006900703232156) (lf 1810525) (lf 141304358887615))) (node (node (node (lf 13221798021) (lf 3309867) (lf 13221798021) (lf 13221798021)) (lf 15503532199) (lf 12101532526851584983048) (lf 123709890961617)) (node (node (lf 113809185431687) (lf 3342685) (lf 113809185431687) (lf 113809185431687)) (lf 8781505959783715618958) (lf 1712209) (lf 200118431744044)) (node (node (lf 6641530511650192507012) (lf 105563317338136) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 16711688361) (lf 8191327264458147414166) (lf 25233924200)) (node (node (lf 4228128791) (lf 136353669906516) (lf 4228128791) (lf 4228128791)) (lf 140200686117039) (lf 105180088500219139439820828) (lf 141304224751841))) (node (node (node (lf 13355835527) (lf 3178813) (lf 13355835527) (lf 13355835527)) (lf 11342766245) (lf 745549) (lf 15906660517)) (node (node (lf 7674638256168252850312) (lf 3309933) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 864788446778294416) (lf 1008921229322191048) (lf 131407076245678)) (node (node (lf 10268893319) (lf 123155772080156) (lf 10268893319) (lf 10268893319)) (lf 16845889723) (lf 136904298930389) (lf 16980598971)) (node (node (lf 2214797329) (lf 139653412798566) (lf 2214797329) (lf 2214797329)) (lf 17248559281) (lf 121510330736797) (lf 3375365))) (node (node (node (lf 40134926082057) (lf 3342663) (lf 40134926082057) (lf 40134926082057)) (lf 7315365933) (lf 6241755149) (lf 13208364209916567371846)) (node (node (lf 1220629) (lf 3539321) (lf 1220629) (lf 1220629)) (lf 1387141674136125460) (lf 14698569875) (lf 2023635)) (node (node (lf 10805780629) (lf 139649252048936) (lf 10805780629) (lf 10805780629)) (lf 33538661785629) (lf 6376104027) (lf 141304224653533)) (node (lf 88521223381137) (lf 14295801989) (lf 69825364451415) (lf 3277077)))) (node (node (node (node (lf 4630683653) (lf 3309861) (lf 4630683653) (lf 4630683653)) (lf 12148121765) (lf 127007486173319) (lf 12986944728738600452128)) (node (node (lf 9887797121271134789636) (lf 3539285) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 7449468967) (lf 5302181903) (lf 16712016103)) (node (node (lf 117108257235091) (lf 98965710602256) (lf 117108257235091) (lf 117108257235091)) (lf 2039989) (lf 1540282755446358086) (lf 16712130775)) (node (node (lf 103914654638235) (lf 116561655005256) (lf 103914654638235) (lf 103914654638235)) (lf 4362592315) (lf 68725718605909) (lf 9445881521099734106334))) (node (node (node (lf 4764803079) (lf 3522863) (lf 4764803079) (lf 4764803079)) (lf 15503515783) (lf 119310502125765) (lf 141302345441489)) (node (node (lf 26939175854089) (lf 3440993) (lf 26939175854089) (lf 26939175854089)) (lf 35737416622097) (lf 53331750363153) (lf 139104127393965)) (node (node (lf 7822230220957683957892) (lf 123155503644696) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1531963) (lf 9076798001593970114710) (lf 17249018073)) (node (node (lf 4228079639) (lf 126458199326806) (lf 4228079639) (lf 4228079639)) (lf 35738356260913) (lf 139103322218715) (lf 1157564759124213952))) (node (node (node (lf 7305658333200028598407) (lf 3350935) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 483375) (lf 1794253) (lf 15637979301)) (node (node (lf 1812111379) (lf 3285391) (lf 1812111379) (lf 1812111379)) (lf 1378133375302656018) (lf 1008921229187940496) (lf 1007667)) (node (node (lf 14429642887) (lf 138548935098396) (lf 14429642887) (lf 14429642887)) (lf 1548349) (lf 136903762026649) (lf 2072701)) (node (node (lf 6509830161) (lf 138555109113976) (lf 6509830161) (lf 6509830161)) (lf 46734412161093) (lf 8265136760400524181660) (lf 3547567))) (node (node (node (lf 110511187370119) (lf 3490121) (lf 110511187370119) (lf 110511187370119)) (lf 11879686285) (lf 15906513101) (lf 131407277777095)) (node (node (lf 29139004465171) (lf 3309947) (lf 29139004465171) (lf 29139004465171)) (lf 12685058213) (lf 1531274456545771588) (lf 2056371)) (node (node (lf 7969714099905612644488) (lf 117659824472116) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 95509714830349899919622172) (lf 8255168603) (lf 9445872513900345000124)) (node (lf 123705863938193) (lf 56630151028807) (lf 6376054863) (lf 3424537))))) (node (node (node (node (node (lf 155653) (lf 3277083) (lf 155653) (lf 155653)) (lf 123708011454609) (lf 56630687883271) (lf 123710025162959)) (node (node (lf 110512261111941) (lf 3293515) (lf 110512261111941) (lf 110512261111941)) (lf 12684992653) (lf 15906611405) (lf 131407143297191)) (node (node (lf 29138736029701) (lf 3441021) (lf 29138736029701) (lf 29138736029701)) (lf 1466535) (lf 119311307530389) (lf 16980582645)) (node (node (lf 102265051635858) (lf 138550545711156) (lf 102265051635858) (lf 102265051635858)) (lf 139101174472885) (lf 14832853147) (lf 1720444884832075870))) (node (node (node (lf 11074084997) (lf 3326247) (lf 11074084997) (lf 11074084997)) (lf 25841275035655) (lf 1035945575865442438) (lf 123710025212121)) (node (node (lf 112711552966797) (lf 3490135) (lf 112711552966797) (lf 112711552966797)) (lf 11879702671) (lf 14966989007) (lf 16712016073)) (node (node (lf 117108525703317) (lf 1179664) (lf 117108525703317) (lf 117108525703317)) (lf 2039977) (lf 119311441748167) (lf 16577781975)) (node (node (lf 8117414157133615939724) (lf 136352864600136) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 8523341883) (lf 68725987057741) (lf 9408965512754617893054))) (node (node (node (lf 4765048839) (lf 3391797) (lf 4765048839) (lf 4765048839)) (lf 26940786647049) (lf 8560262142083443769540) (lf 9445746397716005126304)) (node (node (lf 82209907429036952849072140) (lf 3228003) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 11215841098488869093392) (lf 123709085573321) (lf 61029808201775)) (node (node (lf 1677910023) (lf 139648178307096) (lf 1677910023) (lf 1677910023)) (lf 4228341811) (lf 123709622509769) (lf 8389615675)) (node (node (lf 10551960982613844508694) (lf 126458870415456) (lf 10551960982613844508694) (lf 10551960982613844508694)) (lf 1441187619047702576) (lf 123709890928845) (lf 3195139))) (node (node (node (lf 40134925950983) (lf 3522881) (lf 40134925950983) (lf 40134925950983)) (lf 12483674284) (lf 6241787981) (lf 1099005867595432100)) (node (node (lf 14161191059) (lf 3252619) (lf 14161191059) (lf 14161191059)) (lf 1466515) (lf 6107619411) (lf 2023669)) (node (node (lf 18143619751945) (lf 116559507521576) (lf 18143619751945) (lf 18143619751945)) (lf 68723570860085) (lf 9150593986187843240136) (lf 14020088513050138345532)) (node (lf 35736342732817) (lf 13758963909) (lf 6510338139) (lf 3244301)))) (node (node (node (node (lf 1204359) (lf 3359007) (lf 1204359) (lf 1204359)) (lf 29140078370853) (lf 127007486189767) (lf 140202699579599)) (node (node (lf 6198790635083801870468) (lf 3211601) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1433647) (lf 1695823) (lf 9076870068535266164902)) (node (node (lf 46731190509573) (lf 3408255) (lf 46731190509573) (lf 46731190509573)) (lf 1368215) (lf 8117540287063797563540) (lf 16980549845)) (node (node (lf 1286173) (lf 117660629778496) (lf 1286173) (lf 1286173)) (lf 139100905971885) (lf 14698569883) (lf 141304358985967))) (node (node (node (lf 13221601413) (lf 3162411) (lf 13221601413) (lf 13221601413)) (lf 1324114368627269638) (lf 44535120453641) (lf 123710025179297)) (node (node (lf 3154255887) (lf 3244381) (lf 3154255887) (lf 3154255887)) (lf 16040452263) (lf 13893165199) (lf 1117020816129196200)) (node (node (lf 117108525670533) (lf 85772107743256) (lf 117108525670533) (lf 117108525670533)) (lf 12148088985) (lf 118211661586583) (lf 25233924200)) (node (node (lf 4228128795) (lf 123159530176596) (lf 4228128795) (lf 4228128795)) (lf 140200686117051) (lf 51132995575837) (lf 141304358969569))) (node (node (node (lf 13355786375) (lf 3359035) (lf 13355786375) (lf 13355786375)) (lf 10920940888539839889416) (lf 8560262142083443769480) (lf 23757373539)) (node (node (lf 7674566190327676371080) (lf 3408231) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 106114751766673) (lf 114912724066449) (lf 140203773452463)) (node (node (lf 5838659591) (lf 109961632350236) (lf 5838659591) (lf 5838659591)) (lf 12819341499) (lf 119311441666201) (lf 13946306041455445753914)) (node (node (lf 2214830105) (lf 139653010145376) (lf 2214830105) (lf 2214830105)) (lf 12953575601) (lf 123709890863261) (lf 3293443))) (node (node (node (lf 22541666230281) (lf 3293509) (lf 22541666230281) (lf 22541666230281)) (lf 7315267629) (lf 7315497029) (lf 61029808365639)) (node (node (lf 12013756563) (lf 3449251) (lf 12013756563) (lf 12013756563)) (lf 29140480991253) (lf 14295916691) (lf 2007219)) (node (node (lf 1261025489527685128) (lf 1376296) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 35738221912093) (lf 9150593986187843141784) (lf 139105067180253)) (node (lf 53330676293657) (lf 13490495621) (lf 69825498701903) (lf 3522833)))) (node (node (node (node (lf 2483101701) (lf 3178789) (lf 2483101701) (lf 2483101701)) (lf 11611218085) (lf 127007083520135) (lf 1843297)) (node (node (lf 7379454317793767399556) (lf 3391829) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 7449485359) (lf 5436465167) (lf 66527500754985)) (node (node (lf 83418980840616371454885892) (lf 83572547584016) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 1581237) (lf 9003002018649834291348) (lf 16443416757)) (node (node (lf 85837127663781805736280076) (lf 136352327729216) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 9298023808194401697964) (lf 53332555817045) (lf 140204578824415))) (node (node (node (lf 7231862348606289805445) (lf 3326251) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 127004935774343) (lf 12101532530700077023240) (lf 141302345474265)) (node (node (lf 113261375783055) (lf 3318163) (lf 113261375783055) (lf 113261375783055)) (lf 1450033) (lf 53331750412361) (lf 16980484301)) (node (node (lf 7822122132367603810436) (lf 109961363914776) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 16711688345) (lf 9076798002144061571222) (lf 25233924200)) (node (node (lf 6375612439) (lf 138552693194836) (lf 6375612439) (lf 6375612439)) (lf 17114325179) (lf 105181121531399715726917660) (lf 141304224751809))) (node (node (node (lf 11208417415) (lf 3244349) (lf 11208417415) (lf 11208417415)) (lf 8560081976655523119240) (lf 745551) (lf 16443613417)) (node (node (lf 7674638256168252833928) (lf 3342701) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1466419) (lf 941365585509941392) (lf 139654017433774)) (node (node (lf 118207768879239) (lf 126454307012636) (lf 118207768879239) (lf 118207768879239)) (lf 12550824091) (lf 123709622493337) (lf 17114816731)) (node (node (lf 4362346521) (lf 2031736) (lf 4362346521) (lf 4362346521)) (lf 17248559265) (lf 139103053717661) (lf 3416479))) (node (node (node (lf 79791760533807327459983364) (lf 3408201) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 90673421238059478307602444) (lf 7315496973) (lf 13208364209916567371814)) (node (node (lf 15944596496403) (lf 3187075) (lf 15944596496403) (lf 15944596496403)) (lf 1387137825643986964) (lf 981902380739747986) (lf 2023603)) (node (node (lf 10268876937) (lf 105565196386356) (lf 10268876937) (lf 10268876937)) (lf 68723570810925) (lf 8255152219) (lf 139104127525053)) (node (lf 106113677893785) (lf 954875284611965060) (lf 6376087639) (lf 3293461)))) (node (node (node (node (lf 4630814725) (lf 3326245) (lf 4630814725) (lf 4630814725)) (lf 11611185285) (lf 127008023044231) (lf 1585320401457348640)) (node (node (lf 86321394720901) (lf 3359063) (lf 86321394720901) (lf 86321394720901)) (lf 7449600047) (lf 7449862223) (lf 15638257865)) (node (node (lf 99516339626131) (lf 105562780467216) (lf 99516339626131) (lf 99516339626131)) (lf 1581225) (lf 1540282755446358038) (lf 2040055)) (node (node (lf 103914654638229) (lf 117661166649416) (lf 103914654638229) (lf 103914654638229)) (lf 69823350956091) (lf 51133398294557) (lf 9445881521099734106302))) (node (node (node (lf 1543626759) (lf 3211569) (lf 1543626759) (lf 1543626759)) (lf 1035923583082487942) (lf 110514274869385) (lf 123709622460577)) (node (node (lf 18143082815497) (lf 3490145) (lf 18143082815497) (lf 18143082815497)) (lf 35737416605737) (lf 12396644407632502292552) (lf 138554371571884)) (node (node (lf 7822230220957885309060) (lf 126454038577176) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 4228358203) (lf 123709622509781) (lf 9445854497302812360920)) (node (node (lf 6375858203) (lf 1753174) (lf 6375858203) (lf 6375858203)) (lf 35738356260897) (lf 123709890977949) (lf 1157564758855778496))) (node (node (node (lf 1122313) (lf 3375425) (lf 1122313) (lf 1122313)) (lf 163831125229612) (lf 1794255) (lf 15906414757)) (node (node (lf 5570224147) (lf 3309935) (lf 5570224147) (lf 5570224147)) (lf 1482931) (lf 1728595) (lf 811091)) (node (node (lf 963853893275631750) (lf 139648446742556) (lf 963853893275631750) (lf 963853893275631750)) (lf 35738222026805) (lf 136904298930377) (lf 68727731888189)) (node (node (lf 6510092321) (lf 139654620758136) (lf 6510092321) (lf 6510092321)) (lf 46734143692805) (lf 9298167940976811278492) (lf 3383707))) (node (node (node (lf 110512261111943) (lf 3162443) (lf 110512261111943) (lf 110512261111943)) (lf 15906250925) (lf 14027432077) (lf 131407277777063)) (node (node (lf 46732801122323) (lf 3342715) (lf 46732801122323) (lf 46732801122323)) (lf 12685058197) (lf 1531274456545771540) (lf 1859795)) (node (node (lf 6107389979) (lf 123157382692916) (lf 6107389979) (lf 6107389979)) (lf 139101174472891) (lf 8255135771) (lf 9445872513899808129212)) (node (lf 123708011454621) (lf 56630687899719) (lf 8523604055) (lf 3473689))))) (node (node (node (node (node (lf 141838207991812) (lf 3326235) (lf 141838207991812) (lf 141838207991812)) (lf 1008911880453062808) (lf 12027736546106405347334) (lf 140202833862871)) (node (node (lf 110511187435657) (lf 3342667) (lf 110511187435657) (lf 110511187435657)) (lf 15906349229) (lf 14832738445) (lf 9076870068535266394310)) (node (node (lf 46730922074117) (lf 3506557) (lf 46730922074117) (lf 46730922074117)) (lf 1466519) (lf 121510330785941) (lf 2040053)) (node (node (lf 119857237680274) (lf 139650057355316) (lf 119857237680274) (lf 119857237680274)) (lf 139101174472877) (lf 14967070931) (lf 1720444884832075838))) (node (node (node (lf 13221568645) (lf 3424553) (lf 13221568645) (lf 13221568645)) (lf 56628003282983) (lf 1646665) (lf 141302345490653)) (node (node (lf 918828891648401540) (lf 3539287) (lf 918828891648401540) (lf 918828891648401540)) (lf 16040468655) (lf 16040730831) (lf 16712016041)) (node (node (lf 117108257235077) (lf 136349106503696) (lf 117108257235077) (lf 117108257235077)) (lf 2039961) (lf 122610110881991) (lf 2023655)) (node (node (lf 8117414155484147122316) (lf 138551887888456) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 8523341871) (lf 53332555702301) (lf 141304359002361))) (node (node (node (lf 9597689991) (lf 3424565) (lf 9597689991) (lf 9597689991)) (lf 57727112224777) (lf 7969930299079227113608) (lf 9445746397715736690848)) (node (node (lf 82209907429036952849055752) (lf 3309923) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 11215908654132681342992) (lf 114912858284177) (lf 1648378493358686254)) (node (node (lf 5838675991) (lf 92369446043676) (lf 5838675991) (lf 5838675991)) (lf 8254906427) (lf 136904298930391) (lf 8523833435)) (node (node (lf 10551960982613844508686) (lf 1835104) (lf 10551960982613844508686) (lf 10551960982613844508686)) (lf 1441187619047702560) (lf 139103322218709) (lf 3227907))) (node (node (node (lf 22541666164741) (lf 3547567) (lf 22541666164741) (lf 22541666164741)) (lf 1417261) (lf 7315529805) (lf 1099008066618687652)) (node (node (lf 10403111059) (lf 3375481) (lf 10403111059) (lf 10403111059)) (lf 1482805) (lf 5839151123) (lf 2056437)) (node (node (lf 10330320810210796666888) (lf 117659019165736) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 35738221977645) (lf 8265118743802991411352) (lf 1711436585126035516)) (node (lf 53330676293661) (lf 112713432342661) (lf 53332690001999) (lf 3293453)))) (node (node (node (node (lf 9798992004) (lf 3522847) (lf 9798992004) (lf 9798992004)) (lf 29139809902597) (lf 113812943986823) (lf 1008928926708973774)) (node (node (lf 7379454313395251101828) (lf 3293521) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 3288719399) (lf 5436465223) (lf 9076870067985174806694)) (node (node (lf 46732801187861) (lf 3441023) (lf 46732801187861) (lf 46732801187861)) (lf 12013854871) (lf 9003002018649834406036) (lf 16980549813)) (node (node (lf 33537051025429) (lf 123158187999296) (lf 33537051025429) (lf 33537051025429)) (lf 139100905971869) (lf 16846119067) (lf 141304358953199))) (node (node (node (lf 11074183301) (lf 3195179) (lf 11074183301) (lf 11074183301)) (lf 127005338443943) (lf 44535120437257) (lf 141302345490641)) (node (node (lf 9961593105863934074886) (lf 3277149) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 16040583343) (lf 16040845519) (lf 1941613)) (node (node (lf 117110136348821) (lf 92369177608216) (lf 117110136348821) (lf 117110136348821)) (lf 16711590041) (lf 122609976533143) (lf 25233924200)) (node (node (lf 6375612443) (lf 126458065109076) (lf 6375612443) (lf 6375612443)) (lf 12953575599) (lf 68725718556701) (lf 141304358969537))) (node (node (node (lf 10134610055) (lf 3440955) (lf 10134610055) (lf 10134610055)) (lf 10920940892388331929608) (lf 8560262142083443753096) (lf 1892579)) (node (node (lf 7674638247921714299016) (lf 3457383) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 864788446912544936) (lf 123709085556881) (lf 131407143362735)) (node (node (lf 10268893331) (lf 116558702215196) (lf 10268893331) (lf 10268893331)) (lf 12685107355) (lf 136903762043033) (lf 17114833147)) (node (node (lf 4362346525) (lf 1884262) (lf 4362346525) (lf 4362346525)) (lf 12953559201) (lf 139103322218653) (lf 3326211))) (node (node (node (lf 40133852274697) (lf 3342661) (lf 40133852274697) (lf 40133852274697)) (lf 4094009381) (lf 5167947789) (lf 56631493189671)) (node (node (lf 14161240211) (lf 3473785) (lf 14161240211) (lf 14161240211)) (lf 33538661720085) (lf 14698602707) (lf 2056439)) (node (node (lf 1261025489527668744) (lf 136350717116456) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 68723839311917) (lf 9150593986187708924056) (lf 139105067180221)) (node (lf 53330676293649) (lf 14295867589) (lf 6510338127) (lf 3178773)))) (node (node (node (node (lf 4630585349) (lf 3195173) (lf 4630585349) (lf 4630585349)) (lf 12148088997) (lf 127008023109831) (lf 53332689952801)) (node (node (lf 9887797121270329483268) (lf 3424597) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 4228243495) (lf 6375989319) (lf 57731273269289)) (node (node (lf 86321931657363) (lf 85771570872336) (lf 86321931657363) (lf 86321931657363)) (lf 1482921) (lf 1761367) (lf 17114800375)) (node (node (lf 85837127663781805736230924) (lf 138551351017536) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 9298023808194401632412) (lf 68725987057755) (lf 140204578824383))) (node (node (node (lf 1105927) (lf 3391789) (lf 1105927) (lf 1105927)) (lf 15503581351) (lf 12101532530700077006856) (lf 123709890961569)) (node (node (lf 113261375774854) (lf 3375457) (lf 113261375774854) (lf 113261375774854)) (lf 35737416622121) (lf 53331750395977) (lf 16980484269)) (node (node (lf 7822230220957885309074) (lf 116558433779736) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 16711491737) (lf 9076770979996205891734) (lf 25233924200)) (node (node (lf 6375858209) (lf 139652204838996) (lf 6375858209) (lf 6375858209)) (lf 17114325167) (lf 105181121517887267174711324) (lf 141304224555201))) (node (node (node (lf 13355901063) (lf 3326269) (lf 13355901063) (lf 13355901063)) (lf 385069) (lf 181425459019852) (lf 15906709701)) (node (node (lf 1204243) (lf 3211631) (lf 1204243) (lf 1204243)) (lf 3959857203) (lf 1008921229322190992) (lf 1007715)) (node (node (lf 14429659287) (lf 1277980) (lf 14429659287) (lf 14429659287)) (lf 16845856923) (lf 136903762026697) (lf 17114816699)) (node (node (lf 6509830169) (lf 2064508) (lf 6509830169) (lf 6509830169)) (lf 9445602264933595480224) (lf 139103053652125) (lf 3449251))) (node (node (node (lf 79791760605864921497911300) (lf 3424585) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 11879686309) (lf 14027432133) (lf 13208337187768711561254)) (node (node (lf 29138736029715) (lf 3219847) (lf 29138736029715) (lf 29138736029715)) (lf 1387141674136010772) (lf 1744981) (lf 2056419)) (node (node (lf 14563942553) (lf 109963242962996) (lf 14563942553) (lf 14563942553)) (lf 68723570810909) (lf 6241869851) (lf 9445872513900345131228)) (node (lf 123705863938201) (lf 1630279) (lf 8523604059) (lf 3375385)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3211559) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 12148056197) (lf 963883583378350214) (lf 12986944728738600452128)) (node (node (lf 95118293082253) (lf 3408215) (lf 95118293082253) (lf 95118293082253)) (lf 7449468943) (lf 7449731087) (lf 15638257833)) (node (node (lf 117108525670547) (lf 109960827043856) (lf 117108525670547) (lf 117108525670547)) (lf 1581209) (lf 1540278906820018198) (lf 17114783975)) (node (node (lf 121506572181645) (lf 123158724870216) (lf 121506572181645) (lf 121506572181645)) (lf 4362592303) (lf 53332555767885) (lf 9445881521099733975230))) (node (node (node (lf 4764852231) (lf 3244337) (lf 4764852231) (lf 4764852231)) (lf 1384489) (lf 128106595147913) (lf 9445746397716005191888)) (node (node (lf 26940249612297) (lf 3514795) (lf 26940249612297) (lf 26940249612297)) (lf 26941055115281) (lf 101553310987325458780586000) (lf 1957999)) (node (node (lf 1237015) (lf 1245208) (lf 1237015) (lf 1237015)) (lf 4094124083) (lf 119311441764553) (lf 2056315)) (node (node (lf 4228046863) (lf 136353804124246) (lf 4228046863) (lf 4228046863)) (lf 35738356162593) (lf 139103053766869) (lf 1157563659344150720))) (node (node (node (lf 13745036271623) (lf 3408193) (lf 13745036271623) (lf 13745036271623)) (lf 1433773) (lf 14631420108) (lf 1099008067021586628)) (node (node (lf 10134659219) (lf 3342703) (lf 10134659219) (lf 10134659219)) (lf 12550840499) (lf 5839167571) (lf 811059)) (node (node (lf 1253401) (lf 98967321215016) (lf 1253401) (lf 1253401)) (lf 35738222026781) (lf 123709622395033) (lf 1711436586065690716)) (node (node (lf 18143888220177) (lf 139654889193596) (lf 18143888220177) (lf 18143888220177)) (lf 1459208065542299652) (lf 1826911) (lf 3178761))) (node (node (node (lf 84122371432581) (lf 3195211) (lf 84122371432581) (lf 84122371432581)) (lf 12684992677) (lf 14832738501) (lf 128108608413863)) (node (node (lf 15944596496389) (lf 3375485) (lf 15944596496389) (lf 15944596496389)) (lf 12148056213) (lf 1531270608053633044) (lf 1859763)) (node (node (lf 10404369013426366930962) (lf 126455917625396) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 103916399665309) (lf 104576584825608357357961242) (lf 9335178535360133824700)) (node (lf 106113677861009) (lf 47833655336967) (lf 8523604047) (lf 3490073))))) (node (node (node (node (node (lf 1106053) (lf 3490077) (lf 1106053) (lf 1106053)) (lf 1008911880453062800) (lf 12027736550504854511622) (lf 140202833862863)) (node (node (lf 110512261177481) (lf 3359055) (lf 110512261177481) (lf 110512261177481)) (lf 15906218125) (lf 15906480269) (lf 9076870068535266394278)) (node (node (lf 46732801155093) (lf 3359103) (lf 46732801155093) (lf 46732801155093)) (lf 1564839) (lf 117112149942421) (lf 16712114389)) (node (node (lf 119859250954395) (lf 109964048269376) (lf 119859250954395) (lf 119859250954395)) (lf 139101174472861) (lf 16846151899) (lf 1720444884831944766))) (node (node (node (lf 10000375941) (lf 3457321) (lf 10000375941) (lf 10000375941)) (lf 56627600613383) (lf 44535120453701) (lf 123710025179345)) (node (node (lf 918828892453732493) (lf 3391835) (lf 918828892453732493) (lf 918828892453732493)) (lf 12819226791) (lf 14966972615) (lf 15638012073)) (node (node (lf 117110136316053) (lf 138548129792016) (lf 117110136316053) (lf 117110136316053)) (lf 12953493673) (lf 119311441649815) (lf 2023639)) (node (node (lf 8117414157133615890572) (lf 139651399532616) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 11732696719620923932718) (lf 68725987057693) (lf 141304359002337))) (node (node (node (lf 10134560903) (lf 3506485) (lf 10134560903) (lf 10134560903)) (lf 10920688686960707141640) (lf 8560226109437932765320) (lf 9445746396616225063072)) (node (node (lf 114909770817679) (lf 3342691) (lf 114909770817679) (lf 114909770817679)) (lf 106114751783057) (lf 123709085573265) (lf 1648386740299874350)) (node (node (lf 47830433718279) (lf 98966515908636) (lf 47830433718279) (lf 47830433718279)) (lf 8254873627) (lf 123709622509721) (lf 8523833403)) (node (node (lf 10551960982613844475918) (lf 136354475212896) (lf 10551960982613844475918) (lf 10551960982613844475918)) (lf 1441187619047604256) (lf 123709890928797) (lf 3252619))) (node (node (node (lf 40133852209157) (lf 3178821) (lf 40133852209157) (lf 40133852209157)) (lf 3288703013) (lf 5436448781) (lf 1099008067021340836)) (node (node (lf 12013723795) (lf 3408249) (lf 12013723795) (lf 12013723795)) (lf 33538661834789) (lf 14430150867) (lf 2007267)) (node (node (lf 1261025489527685140) (lf 123156577386536) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 35738221977629) (lf 9150593986187843240088) (lf 141304224768237)) (node (lf 35736342700049) (lf 14295834821) (lf 69825498701911) (lf 3244303)))) (node (node (node (node (lf 1089541) (lf 3244321) (lf 1089541) (lf 1089541)) (lf 1315075283132653572) (lf 127008023060679) (lf 1144037465621479630)) (node (node (lf 7379454317793297612932) (lf 3342673) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 4228259887) (lf 6376005711) (lf 1908841)) (node (node (lf 46732801122309) (lf 3506559) (lf 46732801122309) (lf 46732801122309)) (lf 12819161239) (lf 9002984002601856041108) (lf 2007253)) (node (node (lf 51129237069845) (lf 126456722931776) (lf 51129237069845) (lf 51129237069845)) (lf 139100905906333) (lf 9224371956933029675162) (lf 141304358887647))) (node (node (node (lf 13221666949) (lf 3244331) (lf 13221666949) (lf 13221666949)) (lf 11342766215) (lf 12101532530700077023300) (lf 141302345490593)) (node (node (lf 96216999387271) (lf 3293533) (lf 96216999387271) (lf 96216999387271)) (lf 16040452239) (lf 16040714383) (lf 200119438647372)) (node (node (lf 117110136283269) (lf 98966247473176) (lf 117110136283269) (lf 117110136283269)) (lf 12953395353) (lf 9076798002144061571270) (lf 3080313)) (node (node (lf 2214780943) (lf 1736788) (lf 2214780943) (lf 2214780943)) (lf 17114341567) (lf 68725718491165) (lf 141304358772929))) (node (node (node (lf 11208351879) (lf 3522875) (lf 11208351879) (lf 11208351879)) (lf 10920940892388331913224) (lf 647245) (lf 15906660549)) (node (node (lf 7674638256168252850316) (lf 3178861) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 864788446912512144) (lf 123709085524113) (lf 139654017630414)) (node (node (lf 118207768879251) (lf 117658213859356) (lf 118207768879251) (lf 118207768879251)) (lf 16845873339) (lf 123709622493385) (lf 16980599003)) (node (node (lf 6509830173) (lf 136354877866086) (lf 6509830173) (lf 6509830173)) (lf 17248559293) (lf 139103053717709) (lf 3350935))) (node (node (node (lf 40134926016521) (lf 3211591) (lf 40134926016521) (lf 40134926016521)) (lf 7315234853) (lf 7315628109) (lf 61029808136231)) (node (node (lf 7748434236364146507923) (lf 3506553) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1387141674136125476) (lf 14430134419) (lf 2023651)) (node (node (lf 10805780631) (lf 138549740404776) (lf 10805780631) (lf 10805780631)) (lf 68723839311901) (lf 1794139) (lf 141304224719037)) (node (lf 87046201075363972785569808) (lf 13758931077) (lf 8523620447) (lf 3227925)))) (node (node (node (node (lf 2483200005) (lf 3227941) (lf 2483200005) (lf 2483200005)) (lf 11342749829) (lf 118211393151111) (lf 1585320401457348688)) (node (node (lf 9887797121271134814221) (lf 3490133) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 3154436111) (lf 7449731143) (lf 66527500509225)) (node (node (lf 99516071190675) (lf 92368640737296) (lf 99516071190675) (lf 99516071190675)) (lf 1482905) (lf 52232641372183) (lf 16712130791)) (node (node (lf 88521223397525) (lf 139650862661696) (lf 88521223397525) (lf 88521223397525)) (lf 1564735) (lf 53332555816989) (lf 140203773386943))) (node (node (node (lf 1543577607) (lf 3522861) (lf 1543577607) (lf 1543577607)) (lf 127005338427527) (lf 114912455614661) (lf 123709890896033)) (node (node (lf 9346855575561) (lf 3408225) (lf 9346855575561) (lf 9346855575561)) (lf 26941189333009) (lf 53331750395921) (lf 15906480301)) (node (node (lf 7822230218758660702340) (lf 117657945423896) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1116998272785121432) (lf 9076798002144061472918) (lf 17249018089)) (node (node (lf 1812127759) (lf 123159664394326) (lf 1812127759) (lf 1812127759)) (lf 1581121) (lf 123709890978005) (lf 1157564759124410560))) (node (node (node (lf 13356032135) (lf 3244351) (lf 13356032135) (lf 13356032135)) (lf 483373) (lf 1695949) (lf 15906709669)) (node (node (lf 1543675923) (lf 3244399) (lf 1543675923) (lf 1543675923)) (lf 3557187603) (lf 1008921229322158224) (lf 1007699)) (node (node (lf 14429642899) (lf 136349911810076) (lf 14429642899) (lf 14429642899)) (lf 9224227824150620029082) (lf 119311307448473) (lf 1144052860663316666)) (node (node (lf 4362346513) (lf 2080894) (lf 4362346513) (lf 4362346513)) (lf 1613893) (lf 9298167940976811344076) (lf 3514795))) (node (node (node (lf 84122371432583) (lf 3457353) (lf 84122371432583) (lf 84122371432583)) (lf 12685025453) (lf 14832771277) (lf 13208364209916567142438)) (node (node (lf 46730922074131) (lf 3277179) (lf 46730922074131) (lf 46730922074131)) (lf 99517816152213) (lf 51132995510293) (lf 2056403)) (node (node (lf 14563877001) (lf 116560312827956) (lf 14563877001) (lf 14563877001)) (lf 95507501207548606221221916) (lf 6376087635) (lf 9445872513900345131196)) (node (lf 106113677893777) (lf 47834058006599) (lf 69825364418639) (lf 3408153)))) (node (node (node (node (lf 9463472261) (lf 3227943) (lf 9463472261) (lf 9463472261)) (lf 810742502202318980) (lf 1035941177416278150) (lf 1585320401457250336)) (node (node (lf 112710479126669) (lf 3424599) (lf 112710479126669) (lf 112710479126669)) (lf 91277957943850287122137102) (lf 100949364644900102929432590) (lf 136904835915977)) (node (node (lf 117110136283283) (lf 116557896908816) (lf 117110136283283) (lf 117110136283283)) (lf 2040001) (lf 1540282755446259734) (lf 17114783959)) (node (node (lf 8117288054694580748428) (lf 126457259802696) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 69823350956079) (lf 68725987057749) (lf 9445881521099197104318))) (node (node (node (lf 2617434119) (lf 3309875) (lf 2617434119) (lf 2617434119)) (lf 26940786663461) (lf 114912455598217) (lf 8302034753247350751392)) (node (node (lf 82209907356971112272592904) (lf 3539297) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 35737416605713) (lf 12396576851988690042896) (lf 69826438291535)) (node (node (lf 1677910035) (lf 136349643374616) (lf 1677910035) (lf 1677910035)) (lf 4094124059) (lf 136903762043093) (lf 8523849851)) (node (node (lf 6375858199) (lf 138552827412566) (lf 6375858199) (lf 6375858199)) (lf 35738221944865) (lf 121510733455517) (lf 3162371))) (node (node (node (lf 22541666164743) (lf 3440961) (lf 22541666164743) (lf 22541666164743)) (lf 1532077) (lf 1679437) (lf 1099008067021586596)) (node (node (lf 10403094675) (lf 3482023) (lf 10403094675) (lf 10403094675)) (lf 12148170899) (lf 6107603027) (lf 679987)) (node (node (lf 18143619768341) (lf 105564391079976) (lf 18143619768341) (lf 18143619768341)) (lf 68723839311931) (lf 136904298930329) (lf 1711436586065690684)) (node (lf 35736342732825) (lf 1459212463857246212) (lf 53332690034775) (lf 3211529))) (node (node (node (lf 110510650499205) (lf 3244363) (lf 110510650499205) (lf 110510650499205)) (lf 11611185293) (lf 15906480325) (lf 131407143526599)) (node (node (lf 29139004497941) (lf 3391869) (lf 29139004497941) (lf 29139004497941)) (lf 9002857884217955877012) (lf 1531274456545656852) (lf 1728691)) (node (node (lf 120407060603027) (lf 1474612) (lf 120407060603027) (lf 120407060603027)) (lf 139100906021045) (lf 14967087323) (lf 9445872510601273245884)) (node (lf 123705863905425) (lf 56629748359175) (lf 123710025195735) (lf 3522841))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x14624efc3fb0a31 0x22e24f0c4010bca 0x186c4f1c7f911d6 0x279e39f878693cb) (w 0x13e24f4c4dd0a35 0x98a4f5c75d0dae 0x1e1a1d5c3ab0762 0x1ebc32343b18dae)) (q (w 0x1f6c44d851e93db 0x17a44f7c16b0fea 0x27ce24080a493e3 0x1dee3bf86e50ef5) (w 0xbc23bfc5e90a3d 0x182c29749f5820e 0x242444d49f78e3e 0x27ee48088fe93f3))) (q (q (w 0x11f40d249fd916e 0x19400249ff8902 0xaac1884a0180be 0xe3c13183b50f36) (w 0x199a501c77b0702 0xbfa330c6610dce 0x199e37f8507042a 0x281637886f70f31)) (q (w 0x65e0cb80df0305 0x67c0d3834d0311 0x28264fc87f4940f 0x1b7c28d4a0b8a36) (w 0x283e08e800c941b 0x2846284850d005e 0x142e28986e90a15 0x1c2c3ba86f70a19)))) (q (q (q (w 0x284e3a687748a27 0x137427d4a158e16 0x286638f8532942f 0x14c42998723083d) (w 0x287648489069437 0x17ec3b0878711fa 0x1bc429b4a1f8e7e 0x180c20485318a62)) (q (w 0x4bc1f4850e8a6f 0x288e07f82f09443 0x1dfa512c6df06ce 0x1e94509477f828a) (w 0x15544c44a138e06 0x2672513c993130e 0x268a514c5610abe 0x28a651489c70aba))) (q (q (w 0x24fc499855b1271 0x24244724a299452 0x28b63978a2b920e 0x28be3a687a90ef1) (w 0x2242518c1270a19 0x2172519c89b1212 0x23d443e4a359202 0x28e63a68778946f)) (q (w 0x28ee1c1870d145d 0x241c51ec9091169 0x1b82520c61f147f 0x1cea370c7db11c2) (w 0xe2c3bc48e18e0e 0x26aa521c7a70e9a 0x2662522c99d0aae 0x2916522855d0aa6))))) (q (q (q (q (w 0x2112523c7a50e75 0x152c4db4a4991d6 0x15744cd4a4b933a 0x224a525ca4b0a8e) (w 0x293e45b8a4d9202 0x29464af86a7130d 0x257a529c6a70cb9 0x24c252ac31d0642)) (q (w 0x29544968a578636 0x28f651e889a94ab 0x103c3444a598a32 0x297645e88ba94b7) (w 0x298630f8a5f90c2 0x1872531ca351085 0x103c29a4a6594ba 0x29a6475889494cf))) (q (q (w 0x1464535c6d70f05 0x29be1f0850894db 0x28c2538c74d0eed 0x10442984a318e26) (w 0x242442d4a738c0a 0x29de3d38a3894eb 0x142a53cc75106ad 0x1f5c4034a7b87c2)) (q (w 0x1c0c38589b0900f 0x1de438589ae94fb 0x1c34385897694ff 0x25fc09389ae9503) (w 0x1cbc3eb88ee9507 0x22cc44148bb9176 0x2a1612d84551062 0x29b2543c11f0019)))) (q (q (q (w 0x3224ec499093a 0xe0c3bc4a6d8822 0x2a2e1ac87789513 0x20ce12d87cf1065) (w 0x2a36421890111cd 0x139c2864a8f8e5e 0xe3438687789523 0x2a563a882629527)) (q (w 0x2a5e2e9870b0a19 0x2a662df85d108b9 0x2a6e18b832112b9 0x2a7622484750895) (w 0x211a54fc9011085 0xbcc550c897117a 0x4742854aa389fa 0x32552c3e10ba2))) (q (q (w 0x1c943454aa785c6 0x2aa61d982628d17 0x23a2483ca75120d 0x2aae42f8a7591d6) (w 0x2abe1e38aad8e5a 0x13f4558ca4d11cd 0x5e2559c4dd0e5e 0x24244644ab583ea)) (q (w 0x2ade3a287869193 0x117255cc74f0b1d 0x1b7c27e4abb8b82 0x20c6418825a957b) (w 0x2a4a2c1c5830c81 0x11f422e4a938b9a 0x1bac3ba4abf8afe 0x5fc2c74a039406)))))) (q (q (q (q (q (w 0x2ac4395417f89e2 0x6562d381949583 0x2b0e0a8814d0019 0x39c562c3f10019) (w 0x11f422e85810e02 0x39e383850d0a1e 0x34017802d0cc5 0x139c50d80e701ba)) (q (w 0x292448140e78e0e 0x2b1e54c8a109493 0x2a1a564c8eb1205 0x11f432e4a87825e) (w 0x1c1c2bf845d0906 0x2b361f6845c9597 0x3407087010b0e 0x2b2c2868509005e))) (q (q (w 0x2664273870701ce 0x19f402b8717083a 0x120c22e40e18d02 0x143c28584e901cf) (w 0x944140821f005a 0x1c1c1f3865d0cc6 0x2b3e2c087009597 0x17441f0812b0a15)) (q (w 0x13a4275845d001a 0xf9c2874ad1958e 0x2b56042817895a7 0x2b5e258805b0899) (w 0x2afe2878abf0a19 0x11d456cc4790cb9 0xfb42844adb89a2 0x1da456fc45d15bb)))) (q (q (q (w 0xf1451a88fe95c3 0x2094475885e946b 0x2b8e23f86ba904b 0x1172572c3e70cc5) (w 0x4ac0064ae789d2 0x2b1c2e884eb0a16 0x2bae36f82f095d3 0x32576c3030e01)) (q (w 0x14cc0178aef81ba 0x16042c385090a1a 0x76c30d4af189ce 0x115451b88d495e7) (w 0x139c5634a378d8a 0x197a57ac057083a 0x23ac44f4af78412 0xe841e34af9921a))) (q (q (w 0x21d257ec1db15f7 0x10cc43ac8b911d6 0xc1c3d04aff8c3e 0x2c0e3a687989603) (w 0x1f12582c06f1225 0x144178b0791c6 0x1f0443383de9613 0x1aea585c45510f6)) (q (w 0x2c3632e86630502 0x1442587c38b04c5 0xdfc5874b118b22 0x14583887e961f) (w 0x23fc3b04b0788aa 0x27f43b04b138fa6 0x2c5e1f88b0c962b 0x197258cc5e70a31))))) (q (q (q (q (w 0x24044394b1b8d5a 0x17bc30f48739126 0x2c7e359865c963b 0x98a590c6b30cbd) (w 0x2aea1c0c381071e 0xaa405a4abb8baa 0x187c51f87868553 0x2c8e1d081db0bde)) (q (w 0x3ba3e6c7cf0f99 0x46c00642df85be 0x2c9617087008f9f 0xf72451c8bd1145) (w 0x21ec593c7c110ce 0xeec4f34b2988aa 0x23f4486861b0ec2 0x227c3ed87d5116a))) (q (q (w 0x1cfc26e85191136 0x1cfc3ae489f8b3e 0x24363a7870091fb 0x2cae2d0810d09f5) (w 0x1d4422e86b904c5 0xe043bd87790e9e 0x2c6c3ae4b2d9576 0x2cbe1eb86629637)) (q (w 0x1d82598c6b308b9 0xc1c3cd4b338e7e 0x14945804b358dca 0xf1259acb350e76) (w 0x186a59bc61b14be 0x293c30d4a5994b2 0x2cee382873a9673 0xf1259eca350ec1)))) (q (q (q (w 0x2cfe1788a6394c6 0x25cc4c58107142d 0x22dc44a861b03d6 0x23fc48187d30faa) (w 0x186a58dc59f1636 0x10e458d4b15962a 0x1cf439d85250aca 0x1e843cd85dd0dca)) (q (w 0x184c183831f0632 0x28f430d4b1b89ea 0x2d0e0ea877f1683 0x1a0c33e87171635) (w 0x2c0258dc93d0d02 0x1cec2aa841d094e 0x2c0602b89a90e0e 0x1cea5a2c5250f31))) (q (q (w 0x1e843cd85250dca 0x2c0659a8b008a4b 0x2d1e383853f0e75 0x1e6c25387530c19) (w 0x15544d74b498f42 0x14541838b489697 0x2d2634186130e2e 0x2c025a6c75504c5)) (q (w 0x19f438b8b1b1692 0x226c3bf4b018d06 0x5144f84b1b8fb6 0x1c45a4c1d513e3) (w 0x1ca4513895f169f 0x2682513c73b07ea 0x2d2c20e4b518816 0x27c25a8c05716a2))))))) (q (q (q (q (q (q (w 0x2d564ae8b5380e2 0x7ac5abcb5312d5 0xc7c1fa8a2716a2 0x19f438b873b1376) (w 0x21e645e8878944f 0xbba513c231144d 0x1f643ff4af795ee 0x26ba5a8c16d0fff)) (q (w 0x19f438b8a27168e 0x5aa513c93d0e0a 0x4044a34b59827a 0x2d76534890296b7) (w 0x1ab41eb875d09fe 0x13ea5afc65f0cc6 0x240c44b87610dae 0x211442387d50fae))) (q (q (w 0x1f1c3e280048faf 0x8243828b5e8f8b 0x1f5c17882f50db2 0x13ea3e3c59f06d2) (w 0x240c36f87d5112a 0x1f563eb876105e2 0x5b2422c7050cb9 0xc7c4cb48958fee)) (q (w 0x2c04340867d0f8e 0x1f1e513893d020e 0x2d7e35682090cc1 0x137427d8a331631) (w 0x2d8e18f899096c3 0x41c39f87d506d2 0x1b7c27d4b658b3e 0x210c4498b6785e6)))) (q (q (q (w 0xa9c15083d496d3 0x24f45b287c68543 0x27940b642a7944e 0x116412f87568f8f) (w 0xc641f98701043e 0x197c32e80310606 0x1d6439f875d0d5a 0x2d9618c898493cb)) (q (w 0x167c27a88ff13ca 0x7ac2f7861a93cb 0x2d9418f831912e6 0x27943e988b70b3e) (w 0x13d439d85650a46 0x8c415384250c26 0x1a045808a27127a 0x279638287170cfa))) (q (q (w 0x103c4bc85e71685 0x2dae2cf83f512ea 0x2daa5b6c06b02d5 0xa9c4f28b650632) (w 0xa9e49e8b01144e 0x279608383690fa9 0x59a513c83311b9 0x11ac3ae4b01827a)) (q (w 0x1f0446786b096cb 0x20a25b5c45510f6 0x8b413148298fb2 0x2dbe083897e845b) (w 0x96a3ecc7d91091 0xc7c3dc48499612 0xa9c30987810eb2 0x2dc623f83f29613))))) (q (q (q (q (w 0x2cba5b4c10716d1 0x224c5b484ff0412 0x7ac4c84b2f820e 0x2cbc3e987f702da) (w 0x167c038897f020e 0x1f5e3eb82f0965f 0xda40838b698db2 0x257c4ae89e593ca)) (q (w 0x25d44f2898696e7 0x275c3d68b73165e 0xc6411887050b3e 0x24f4340867d1612) (w 0x96a3d6c2a7081e 0x1b5c3ae482f905e 0x8c44b04b0989f6 0x2dce0388430965f))) (q (q (w 0x98a43fc87f08a9 0x25241bec38906fa 0x13e436b876096eb 0x224e3e9889311fe) (w 0x26845bbc07112d5 0x2dee3d289d496f3 0x2d1439d4b7d93ae 0x2cd25a2c7030e9a)) (q (w 0x19f438b89dd16fa 0x24043fb49dd8d06 0x2d144eb4b359086 0x19f438b89dd16fa) (w 0x9f410f49dd8d06 0x11f43bd82f9168b 0x13d4422803107e6 0x1d3c5764b7f84a2)))) (q (q (q (w 0x1c0c5bf86b308ba 0x19f438b873b0a46 0x1c0c20a840f0d02 0xc2c3078a1a8a47) (w 0x27743c080570c26 0x1d3c20a840f0f5a 0x1c0c34087170e02 0x277629183030e72)) (q (w 0x21125bfc10112a9 0x2774277800d0062 0x2776340867d00ae 0x1d9c38084ed1661) (w 0x1a0438b830313ba 0x148e2918703082a 0x21da4eec10705e5 0x2e063fd887791be))) (q (q (w 0xa225adc10716b5 0x2c8422e4289813a 0x2e0e43984fc9643 0x245a58ec1d51639) (w 0x2c825c2c07100da 0x1ad432f4b878e9e 0x2e2e1eb84fc9713 0x1c0c1818b870e01)) (q (w 0x1054340867d0e2e 0x1c0c2768b20970f 0x1054340867d170e 0x7ac0f089489643) (w 0x2e3636c8786970f 0x1fda291c5231641 0x1efc0024b21949a 0x148c4ea47c18f82)))))) (q (q (q (q (q (w 0x168427d45238f5a 0x209e46f88268f5b 0x2c9c3df4b8f8ff6 0x186a593c0050f7f) (w 0x179c44f4b918b42 0x2e4e09e851e913f 0x59a5a1c5e91685 0x2d0a5cac4fb1642)) (q (w 0x262a5cbc59f07ea 0x167c4f28b99863e 0x2e6e49e8523172e 0x2e5c5cd831912f1) (w 0x2e5e49e852313aa 0x5aa5cdc3d709f1 0x1ecc4c84b9d83aa 0x26ea5d0cb97173f))) (q (q (w 0x2e8e08383f516c2 0xfd45d18b431381 0x1d645be4ba38f4a 0x5040a38b26974b) (w 0x5b400a859d02ce 0x224427e81eb0fea 0x187c21684dd020e 0x224445a816d09fa)) (q (w 0x2c6444d87db0fea 0xfd426e8ba50bce 0x10b65d1810703d6 0x217c3fcc8eb0ff1) (w 0x26ea5d1c16711d7 0xc644bf442d885a 0x2e5c5d0842d174f 0x2c62216c93d0a46)))) (q (q (q (w 0x1e6a5a0c5e71682 0x137458c4ba18e9a 0xfd44dd89d71753 0x10b434183071742) (w 0x226c2918717172e 0x2cb4595895a9757 0x2e844e0898509ba 0x1c5c11a8319060e)) (q (w 0x16743df4bad8e06 0x5040328a0109fa 0x253c4a284dd1682 0x289459547bf96b6) (w 0x168430d85e712f2 0x2d6c0b3816d0f7e 0x8c411a8319165a 0x109434183f5175a))) (q (q (w 0x10b439d85650816 0x19f438b8b970e06 0x7ac30984f50a46 0x224442087f5127a) (w 0x1efe5d587db116a 0xc7c4cb83071741 0x25cc59589489403 0x1c0c11a8319165a)) (q (w 0x7240a28166965b 0x224418f8b2c9683 0x13745d4889b0fb6 0x1c5c3418a011732) (w 0x159420587bf07ea 0x2e5c381842d0e76 0x184c38b84f50a46 0xe6c513442d8cfa))))) (q (q (q (q (w 0x1e0c3c3829b0d8a 0x1efe5ab89a08a47 0x1cec21683f51696 0x7ac38b87030cfa) (w 0x28061188991127a 0x28044d7853f1375 0x19f438b873b085a 0x26ba500c31f0e06)) (q (w 0x139c50d4a27885a 0xc2c4dd840f082a 0x7ac3df4b2d80ae 0x14fc2aa89bb173e) (w 0x24f45008a2707ea 0x7ac4f847bf8462 0x26444d089f180e2 0x2b825a5c3f512d6))) (q (q (w 0x129c29487010e9e 0x1a045a58b2d1376 0x24f45008a270f66 0x1c5c3df83030462) (w 0x29bc22e45298e06 0x1da6380874f0ed2 0x3c40b68ad70c3d 0x173c574850b170e)) (q (w 0x1da256bc8b50fea 0x1c0c3d98ad715ce 0x136c3b447b387ce 0x1ecc3ed889b1632) (w 0x14a4207840b1376 0x1c5c1fa87bf0606 0x1c0c340867d00ae 0x24f45008a270bde)))) (q (q (q (w 0x1da61d083c48a53 0x2df23d9c5e91381 0x14a650087590a52 0x323dfc23112d5) (w 0xfc433147db843a 0x280603889a09137 0x2d0a123c825048d 0xd3c1ca4ad78b4e)) (q (w 0x40c0b64ae1850a 0x2b1e563894895d3 0x15c20e855515a1 0x2740674ad18e0e) (w 0x2d2e2f4861e965b 0x2d5e17886d90ec1 0x2e5e3e9884311fe 0x2b44207853f15e9))) (q (q (w 0x10544dd4ad18e0e 0x2e6603889ee95eb 0x2e7e28f8a3d0c3d 0x2bd61fa8b4315e9) (w 0x261a5a1cb8102d5 0x24f25d4c40b16a6 0xfd45d44bab83aa 0x2b5c4a44ba992be)) (q (w 0x262c5d58ba915a2 0xc7c513893d07ea 0x1cf45894ad78462 0xdd40b687010fee) (w 0x2e1c18180ff0b4e 0x261c5688ac700e2 0x103c20a853f09ce 0x1c5c18f895f15ae)))))))) (q (q (q (q (q (q (q (w 0x1c1c49e868100ae 0x14a44ea8231144e 0x2b5e1f8850a958f 0x2b72589c52913a9) (w 0x2bc422e8b150b22 0x14cc38085dd0e7a 0x14fc273830b0606 0x1a0402b8717082a)) (q (w 0x24f40f58a270e0e 0x2b765638b1306d2 0x23fc02d87d31129 0x11dc0788761089a) (w 0xf84284850f0b22 0x1422578c73d0dee 0x11742c08ba987ce 0x15c20e855515e2))) (q (q (w 0x1bdc1b481eb0e0e 0x252c5a9894495e3 0x15c1fa8a11129e 0x59c0df83c49423) (w 0x23fc3e987f710ba 0x7ac2c88761162a 0x7ac3838a1106d2 0x102c39e86f70e72)) (q (w 0x2b1c5898add15e2 0x19f449e8a270462 0x14342c88af48fa7 0x2bc43e980f10e72) (w 0x289c383867d0dee 0x2b745638b13127a 0x1ee418387a28fa7 0x1442508c3b70c26)))) (q (q (q (w 0x1422578c2f101e2 0x1f4c0c585db0e72 0x1a0c38b8a110dee 0x289c38385290c26) (w 0x2846253845b08ae 0x1f4c07f8b7902d9 0x129c34187170f46 0x1ee449e81eb0816)) (q (w 0x21743fb83c5072e 0x7ac1db85290c26 0x2bd65898369127a 0x1d9436c86ad15ed) (w 0x240442188ff0ec2 0x1c1c340867d15ea 0x210e5898369144e 0x23fe27582e30e01))) (q (q (w 0x210c2d387d3158a 0x15c38b8b131422 0x1f4e51387070d02 0x1f4c4bc8b5512e9) (w 0xc6449e83f503d6 0x25fa3e9c40b082a 0x8c418c87d3158e 0x25bc4f889948fa7)) (q (w 0x26fc4d28323063e 0x105420587d3054e 0xa9e294893d07ea 0x186c0788b51117d) (w 0x286c03885dd157e 0x1c1c191830b12ba 0x15c20e853f09ce 0x2b444a381e10b4e))))) (q (q (q (q (w 0x14fc0708add1306 0xc64294893d083a 0x15c51382a7085a 0x24144238b5681c3) (w 0xc643408aca885b 0x19f40708555054e 0x27c26840e1944e 0xa9e0f880c901a2)) (q (w 0x2552070c32501c1 0x174c28644d186ce 0xdd408687d68a53 0x1f5e53182ee8fa7) (w 0x1c02421c4e70a65 0x10b21a9c35506a6 0xe4a1aac897117a 0xb041e44847869a))) (q (q (w 0x24161ba8948912f 0x107421c86b71089 0x2d34253873b08ba 0x1e6c3d086e50ea6) (w 0x1c5c11a83070a4a 0x1a0c340867d00ae 0x3844e2452593ae 0x149629289d70f56)) (q (w 0xf22340c1d302d5 0x2e8c1e449f186d2 0x286e3d589c49423 0xf22513c4e70a1d) (w 0x1f4a531c36f03be 0xe843c347d38b5a 0x2d743b04abf8bf6 0xdd408685ad142e)))) (q (q (q (w 0x2b2e038824c958f 0x1474568c6db0ce1 0x4042d68a1695bb 0x2bde2d684fa95eb) (w 0x1a64589c64d0d11 0xeb41314b518e2e 0x1c0ad43a98752 0x1b2c131415b8012)) (q (w 0x2d4e4398434875b 0x14ba5aac6030a5d 0x14d25bcc4ed0bfe 0x2e8e393815709de) (w 0x1e725d6c1570019 0x2ebe39383af0c0a 0x2476038806b1239 0x69a5d8c4a90da5))) (q (q (w 0x1b045424bb384fe 0x1b6c33a46c18d7e 0x2ede3268686976b 0xfec50b8a330a39) (w 0x13243234a3389ba 0x1d8a5ddc5c91773 0x237c4664bbd96ba 0x17fc2dd8640919b)) (q (w 0x2efe32c850e91bf 0x1d84474cac911d1 0x1cfc5e0c72b1593 0x2f164fc88e49787) (w 0x2f1e1fd872b0a3e 0x146a5e4ca2b0e55 0x2f2e26e872b178a 0x210a5e6cbc913cd)))))) (q (q (q (q (q (w 0x1af43424bcf8a76 0x2ebe3d78bae97a3 0x13ea045c08b0895 0x267a558c72b1562) (w 0x26825e9c6970d26 0x1a225eac9bb07f6 0x2b0457b4bd78096 0x2f66093850e9583)) (q (w 0x2f625edc71d0d11 0x191a5eec71309ce 0x1f340024bdf88f2 0x2f8630285308f9b) (w 0x287a5f1c27b0cc9 0xed45544a1f8742 0x2f9648387889553 0x10c25f3c6051431))) (q (q (w 0xb044914b839706 0xdbc2d68a1e97d3 0x218e432886297d7 0x146a5f6c029034d) (w 0x1cfc2fd8abf15f2 0x2fbe13a82cc95f3 0x98a5f8c5c50a19 0x2f425f9c38506f6)) (q (w 0x43457b4bd187ea 0x2036432880c97eb 0x2afa5fbc6550ee9 0x2aac1e34bf98e7e) (w 0x2ff61d08bfb8e5e 0x2ffe4d2836f1295 0x1992600c6971341 0x30163ba8c038dea)))) (q (q (q (w 0x1e7e3cf86ed0f41 0x1e864aa8af713a9 0x27ca603c5fb13cd 0x13c15449f38056) (w 0xaa62a18536809f 0x2b8229bc719168d 0x15045ee4ae18eda 0x290e3868a42968f)) (q (w 0x2b92539c54314e5 0x1c245c44ae58e1e 0x226e387889a9713 0x30125ecc71317b1) (w 0x17dc24e4bdd8e12 0x2c5e3878b16893b 0x12501c74d1405 0x1f0c00247cb8f96))) (q (q (w 0x163e480048f87 0x96a00ec7d10039 0x20b412d47c99056 0x1f4641a827284b7) (w 0xa7a139c83704e5 0x20fc16c429f9072 0x20ae425834885b3 0xd22416c84d0691)) (q (w 0x21ec22a4349909e 0x20de43e8454906b 0x115241cc88108a9 0x221422a483f9106) (w 0x127e443849e88ab 0x192a2bec8a70af9 0x231c325484b9186 0x213e462864a909b))))) (q (q (q (q (w 0x1d2a325c8c10c95 0x23ec3a5487b91ee 0x1d2e47c874a90fb 0x20aa405c9091015) (w 0x242424f482b9212 0x1f4648087d0893f 0x1ff22bec9010af9 0x219440447fd917a)) (q (w 0x1fae43287ea9013 0xa7a139c86504e5 0x21941a4429f90ca 0x1f2647987c88693) (w 0x192a41ac8f31069 0x23d440a464b91e6 0x1f0e47a87c2902b 0x20da12dc8f504b5))) (q (q (w 0x238c3f7483791ea 0x205e47188168fdf 0x212a40fc8e3103d 0x2364434484b91c6) (w 0x1646c800490cb 0x1f9241cc8d91071 0x22cc3f447e59166 0x1fce45987f28fd3)) (q (w 0x2232434c8b310d5 0x22cc457486b9166 0x1f2e45987ca9103 0x206a41fc8b3107d) (w 0x2164402481b90b2 0x208e42c8822900b 0x204242ac85910a9 0x1ba4333481190b2)))) (q (q (q (w 0x21663488bc68ccf 0xf22441c7211405 0xe845574885955a 0x13ac1f4800c910f) (w 0x1714286850b111b 0xd545fa48a78e16 0x25621aac10d0b5a 0x2122457c36706d2)) (q (w 0x834459c2d705aa 0x1a2245ec2f505e2 0x230e11888c18e4a 0x2316300860708b9) (w 0xbc2463c2850ef1 0xf1246cc72d151a 0xe8439788e39556 0x23d61b3888491e7))) (q (q (w 0xe84471c8e30e59 0x464092800c91ef 0x23ee1b388f291f3 0x1394480c3fd0f89) (w 0x20fa484c51b0a3e 0x1cba501c5f90be6 0x137c5834aad9556 0x2c8427f4bc789c2)) (q (w 0x16840808b2182da 0x293455e82f0980b 0x9ec54a4abd953e 0x1f5254ac77b0ef2) (w 0x89c42447d596d2 0x1d343ce4849844a 0xb2c163826296d3 0x2ade2f08ab68597))))))) (q (q (q (q (q (q (w 0x5b2604c6f70a69 0x178c30d4c0b81fa 0x303e2c98454981b 0x178455b8a3f0c35) (w 0x209c4764a3f8b26 0x2c0239ac73511db 0x178430d4b018392 0x2da2609c5931823)) (q (w 0x164c6064c158e3e 0x3dc09f8166982f 0x28741d884fa9833 0x186c45b88b5149a) (w 0x3076304845c9837 0x1fc260fc7510ef1 0x165c60847f1800a 0x308624080a89823))) (q (q (w 0x1112611c5dd0f0d 0x120c3bc4c25881a 0x30a620489f6984f 0x1f2a615c5cf14dd) (w 0x1fc0694c2d81e6 0x1ea45b44c2f8136 0x30ce1d187869863 0x30d602f814302d5)) (q (w 0x2c4261bc07102d5 0x20340e14b1181e2 0x21441bb4c399222 0x30ee078850c86ef) (w 0x1d8261ec53d0a19 0x1c7c3d14c3f8e86 0x28863898a209883 0x1e125d6c1591759)))) (q (q (q (w 0x1e22621c28f0526 0x29c2622c28f0526 0xb6c17f4c478f52 0x12fc41a88889893) (w 0x1c8c207852e9897 0x313e1348764989b 0x44a628c35f187d 0x4140b647f18fe2)) (q (w 0x126c3384c5380ca 0x1ffc4784c55892a 0x31660be81c498af 0x1c3462dcb0f05fd) (w 0x256233809498bb 0x1de2233c4e71879 0x317e17f8c3d8df2 0x31861cd87470f0d))) (q (q (w 0x275c631c7a91321 0x1cca633c9d518cb 0x1c3462f4c6998ae 0x31ae207868498bf) (w 0xf12636c4e70a21 0x1de41cb8c6f86b2 0x31ce038843298e3 0x17ac30f84910f05)) (q (w 0x31de1cd83c498eb 0x3263cc0d70fe1 0xe641e24c7b8062 0xa4462c4c7d86be) (w 0x31fe11a831098b3 0x13ea640c0170495 0x313a06dc0f701b6 0x2e3c1274c4f84d6))))) (q (q (q (q (w 0x21e44774b8f82da 0x32161cb87869907 0x1e12643c39d078d 0x11944f54c898e8e) (w 0xc3c29c49eb88c2 0xd7c63b4c8b8f46 0xad415d883098ef 0x187c43a8434991b)) (q (w 0x323e37a87a290eb 0x32463938bad0a65 0x1c9c20881590a69 0x325643183c49927) (w 0x19d264bc4e70a71 0x31845424c99844e 0x327626f84f89937 0x327e3fc885f0789))) (q (q (w 0xf1a650c8eb02d9 0x1d443be4be597ca 0x1fec43b84349947 0x329e50e8786994b) (w 0x313629e84e71899 0x2cca654c6bd0f05 0x314c3e24a35946a 0x2c5261acc351832)) (q (w 0x2cf2655c5ef0e7e 0x20fa59ec5a706de 0x21fa656c5eb0bc2 0x1432657c5eb0bc2) (w 0x186a658c4e70a7e 0x1e945384a5f94be 0x32d62cf861a9967 0x186a25bc4b70c41)))) (q (q (q (w 0xfd429c4cb78b4e 0x187a65dc13d1973 0x32f60b689e393c6 0x288265fc40908b9) (w 0x103c2984a2189ce 0x112c54e84d49983 0x112c01284429987 0x331e1608990998b)) (q (w 0x13ea664c11f0a1d 0x332e30d8a4f949e 0x2c0c666c2ad0da1 0x309c6594c15982a) (w 0x333e0238444984f 0x1d5a668c12905fd 0x5642984cd38b02 0x13bc0064cd58822))) (q (q (w 0x336639f878299af 0x2f9266dc09f034d 0x1b4a5f2c5ef0742 0x125430f4cdd894a) (w 0x321a66fc4b3085e 0xfd429742b98572 0x315662a861e990f 0x1ac41ee886911a1)) (q (w 0x13ec138801919c3 0x1244246867099c7 0x186a62acc5519cb 0xafc1e44ce79176) (w 0x33ae2f6861e99d3 0x1cba676c6090a5d 0x33c65268cef91ce 0x1caa5e0c6d71781)))))) (q (q (q (q (q (w 0x186c679c8b914ea 0x1a14292868699eb 0x33e638a878119ef 0x107a67dc3690ebd) (w 0x16dc22e4cfd8952 0x14b420e4cff8b86 0x622296c055094e 0x29744774d0181ca)) (q (w 0x34400f80a89a07 0x7945c84d05819e 0x342626186449a0f 0x9c242819d0151) (w 0x67606580d104f2 0x2ac213cc7070a1d 0x1e40064d0b89ba 0x343e3908ba09a1b))) (q (q (w 0x142a688c6910e55 0x12c20f4d138b8a 0x2f5e0248bd69a2b 0x146a68bc6d70a35) (w 0x14ca51ec61b147a 0x169c67a4d1982aa 0x2c5636b8b149a37 0x15c15586830475)) (q (w 0x347e3d48ba09a3b 0x107a690c9f913bd 0x2e42691c533094e 0x2740694b9199e6) (w 0x2ed65da89de9a4b 0x1a1a693c65b0a21 0x2d2a694c68501c2 0x27e428d4b4b83b6)))) (q (q (q (w 0x1a6432688449a57 0x34be27385349a5b 0x1554698c3e70a15 0x34d611c8b509a67) (w 0x2c8c45a86d71a55 0x174c5174b238c3e 0x19346944d2b870e 0x1f3269bc7170d32)) (q (w 0x242469cc141028e 0x127a69dc87f08aa 0xf5c284449d893a 0x34f62738508893f) (w 0x2ea269fc71516d1 0x153c6984ba98a9e 0x350e29d8a909a83 0x2b764fc88c915b9))) (q (q (w 0x34ba6a2c5c50ef5 0x4a43e74d4782b2 0x177c2718a3c8253 0x313c1e447cf8b2a) (w 0x28b43c24c4f86da 0x15dc27d4d498e7e 0x2f1439745778ae2 0x353632687009a97)) (q (w 0xbc2864d4f8e0a 0x354e3838d518a12 0x59a602c1e11809 0x168427f4d5581fe) (w 0x1a8c39d4d578202 0x34da6adc5611ab3 0x179c6834d5d8d7a 0x357e55082f09a0f))))) (q (q (q (q (w 0x28c26b0c70f0a19 0x1c243bc4a318aa6 0x4ac1f4850a9ac7 0x14cc371850c9acb) (w 0x35a66a5851c9acf 0x1c74364840b0d09 0x14626b6c64d1ad7 0x2845034d6f9a96)) (q (w 0x35ce3918c6a9ae3 0x1e7a641cc830861 0x4341784d758c0e 0x35e6477872e9aef) (w 0x87a6bdc7230a69 0xe1c3bd4d7d8502 0x36062738d609aff 0x1de2533c72314cd))) (q (q (w 0x36163848d83870e 0x361e38585d30ef9 0x1c243a683850eed 0x1c2c5f84d898d6a) (w 0x3636359877c9b17 0x4840d3801f02f1 0x363e2638644803f 0x364629984a70a69)) (q (w 0x364e38c853f0a65 0x1cea69fc7a51a7d 0x15445f84d958e2e 0x11f42874d978e06) (w 0x182c6c94d998a1a 0x36760ea861a9b37 0x36526cfc2c1078d 0x1a6439d4d958d32)))) (q (q (q (w 0x368e0fd86429b43 0x369629780550a65 0x369220bc4170a61 0x369e38c84e70a7e) (w 0x368638b87051b41 0x36a625885dd0c79 0x36ae37886550e75 0x365e6cb85131a26)) (q (w 0x1e726d6c06d02d5 0x1c546d7c799199a 0x2b4e3878ad29b63 0x14f4615c70b1855) (w 0x48c2944db389ce 0x139c2a085298e16 0x2a762088a9c9b6b 0x281a6dbc6970e61))) (q (q (w 0x104c2244db9813e 0x36f61a68d629b77 0x36fe37686f71b49 0x35025efcbdf0ef5) (w 0x16242c14dc18b8e 0x370e264863e8b07 0x5ac6bcc7fd1af1 0x371e0e983c49b8b)) (q (w 0x14326e4c1271a61 0x2ab41e44dcb89d6 0x180c0a98416955b 0x373614386ba882f) (w 0x198a6e7c4eb15a5 0x17fc55c4dd18c9a 0x2a263da8a889573 0x163a695c70b1a55))))))))) (q (q (q (q (q (q (q (q (w 0x1e7a6e9c6010ea6 0x374a6eac4a3094a 0x36940064dd789d2 0x376e37b87749bb3) (w 0x1c2c23a84790a12 0x377e14286ba9bbb 0x353a6f0c4ed1b49 0x13bc5334d4f8e2e)) (q (w 0x290652087889bc7 0x379638381231961 0x11126f3c1e50789 0x54c29880790946) (w 0x37ae03c81789bd3 0x14ba6f6c5e90c35 0x155c6e44def883e 0x37c60ed83c49b93))) (q (q (w 0x2a4609385411521 0x221a69ec3e71a79 0x13b42994df383ae 0x37de0e78d1a9beb) (w 0x1bec3318d7d0cb9 0x4646e74df98dd2 0x37f639383109bf7 0x37fe2e2870b0a11)) (q (w 0x38062e287a71429 0x23ea421c7271085 0x9fc10f48fb839a 0x130443588209c07) (w 0x381e0a2851c9c0b 0x2c6e3978b1b11c9 0x335a704c3690789 0x1c8c29885330836)))) (q (q (q (w 0x172c04f819e99af 0x383615286d29c17 0x2ce26b4c4dd1ad1 0x2ce62d08b2b039e) (w 0x1152707c71d0d09 0x2c92708c46f0ae2 0x15444704b258e4a 0x384e018821e91c3)) (q (w 0x230a70ac38d1291 0xe046514e178c9a 0x43c3e64ca384c6 0x167c4494e1981f6) (w 0x13ac08f82de9c37 0x16e42768ab89c3b 0x130c264845c9573 0x388634889cc9c3f))) (q (q (w 0x98a687caa91a1d 0x1de43ba82850696 0x25542e989ae9c47 0x3552712c0ff020e) (w 0x1f347084d558396 0x1d84178875f002e 0x22cc1784e1185de 0x34f63878d3c9167)) (q (w 0x33b638f84ed19d9 0x146a713c3730ec1 0x38a626e81451a96 0x1a4c4e6840f1625) (w 0x14c2589c68f1802 0x1992715c1550a8e 0x86c1f78e2d8d6e 0x1b943a98b4d08ba))))) (q (q (q (q (w 0x385e34e8e169c5f 0x1d92537c5c314dd 0x12bc3684e3184de 0x38c41774e33855e) (w 0x38c64fd8a9f06e6 0xe4e12e82610725 0xec271ac48d0809 0xe846a5851b145a)) (q (w 0x31a40b34a2d8bf6 0x327e64f81669a97 0x38de03883fb1691 0x38e61b781cd11c5) (w 0x38aa510c53d1441 0x315c0b64e3b8c0a 0x35e40b34c578e5e 0x28b60a28a2c9c7b))) (q (q (w 0x2eda71fc1cd0789 0x29ac28d4bb7846a 0x3906035816c94d7 0x2b4a721c2191711) (w 0x14e2722c4e70a7a 0x31aa33fc7010cfe 0x11ac2174c6b8c9a 0x1cfc2f387829c8f)) (q (w 0x392e2cf8a169c93 0x185a726c6b10ebd 0x155c5694e4f884e 0x1a1c254841c9ca3) (w 0xf9c38785109ca7 0x394e72988c29cab 0x144272bc5cd0ef1 0x2a3c1774e598dee)))) (q (q (q (w 0x397625186469cb7 0x2c6272fc4630b69 0x398663a848d0dae 0x187a5dbc725176d) (w 0x378a731c5dd0962 0x152c5334de3829e 0x2f7e2e48bde9ccb 0x139c385853b17e1)) (q (w 0x36062e38d8097e3 0x30be0fc84cf185d 0x32ca6e6c4871b99 0x1c1c6584cb38e06) (w 0x364e2738d929963 0x34f26c4c7a91b11 0x155c6fd4d3d8a7a 0x2a463898a909bf7))) (q (q (w 0x34a26f1c54b1bc5 0x139c6cd4d298e2e 0x2ea63878ba89b37 0x351a6eec4771bb9) (w 0x1c345444d478e4e 0x382e0fc8e0a9513 0x309a453c54f114d 0x75c15c4c278e9a)) (q (w 0x2cf60f28b3c8573 0x2f9260ac71f1829 0x1bd47174be583b6 0xd561ba83549c5f) (w 0x19fa645c7271915 0x179c591467f8e46 0x24400380929647 0xb3c12e82d08123)))))) (q (q (q (q (q (w 0x136422b84d68127 0x4d4004813a859f 0x4ee3d28c26826b 0x68a168c5a913d5) (w 0x13e226bc47d0902 0x18c5e38e19181e 0x10bc21884b50966 0x167422a44d9821e)) (q (w 0x3f461649eb8b26 0x317c37b8d26981f 0x174c613c7790ef6 0x24ca616c12d071a) (w 0x239a48ec91d160a 0x92a582c731157a 0x2c0a62fc22700be 0x2a8417a4d278f4e))) (q (q (w 0x399e23f877a9543 0x1472734c4cf0c8d 0x39ae1fd84e50282 0x39b60b38a0913d1) (w 0x1b7c3b08b5d15ed 0xfec3384af78db2 0x1d34390870096bb 0x39c60a0851a9cdf)) (q (w 0x1d240bd81bd1059 0x54c0a7800c82f7 0x1cac6818620905b 0x39ce2008b069a07) (w 0x143273ac3fb0a39 0x39de54385110872 0x39e638f84ed0a71 0x39ee22a859909f1)))) (q (q (q (w 0x29342d48b6509f1 0x1fb40884e7d93f6 0x99c10841118f82 0x3a066e680329cff) (w 0x1c023d9c5ef0f65 0x24523c6c78d0f16 0x1a32741c1cf03b2 0x26821d6c71d075a)) (q (w 0x39743204e858972 0x3a1e3d28b029cbb 0x14e2744c5cd0ef9 0x37fa745c71f0c0a) (w 0x2b243974e8d8a76 0x3a3e1b687609593 0x14c2674c1e719d1 0x2de2748c0470096))) (q (q (w 0x1e0a749c723081e 0x29aa74ac7450be2 0x146a74bc1450bf6 0x101274cc1450be6) (w 0xb544fa4e9b90e2 0x3a76263845c93eb 0x1ad43ba4e9f899a 0x1b9c37d85109d43)) (q (w 0x3a960a286809d47 0x3a9e30f84630c35 0x371a754c4b31509 0x1afc4e64dc78742) (w 0x24f42ac89ae9d57 0x454090800c9d5b 0x3ac609e851a9d5f 0x17bc5c681db167d))))) (q (q (q (q (w 0xc844a04eb38742 0x3ade41c88ac9d6b 0xec3e64eb99cbe 0x63c07c81c3038a) (w 0xec0e2418f8212 0x3ec70c817d0386 0x2014454818f1cbe 0x3a9c2488455106a)) (q (w 0x216c405861b0c3e 0x31aa01dc86114ba 0xec1e2418f8d36 0x2adc4f3878903b6) (w 0xe842f787870e8e 0x3640e1403b9d66 0xafc54241c381ae 0x31ae05681c4857f))) (q (q (w 0x1a1a759c14b0a35 0x3aee32682310d3a 0xec64acc951221 0x69201dc1db0742) (w 0xb40148ebd8312 0x1f043ee4ebf8012 0x2062761c0751d83 0x3162762c20f0f96)) (q (w 0x1f2c3e288311002 0x177c2c98cca98b3 0x21ec2f387889d8f 0x274243dca1d0dc2) (w 0x32da764c7150e2e 0x12b422e4cb783ca 0x1ea468f8b690afe 0x1c346238a3b0906)))) (q (q (q (w 0x73c67a4a3b8706 0x28ee3908a3a9d97 0x28ec1d5cd890755 0x1c9c0ab85329477) (w 0x11f47334ecd89de 0x3b3e07f894c9ccf 0x2b1e56386d90fa5 0x3b461438285034d)) (q (w 0x3a460a98e9102f1 0x16c2421c1551085 0x3b12769c8351152 0x3b5617782f1002e) (w 0xfec1fe8e191099 0x3b660a28e6c9daf 0x9841c84edb83a6 0x50c3e24edd84ba))) (q (q (w 0x3b862a58ad49dbf 0x2d5a771c0d70221 0x27ec54f85ad021a 0x3b9655487a296af) (w 0x2c1a6bbc3671aed 0x155c2854ee787b2 0x3bae1f481251dd3 0xfa428580210889)) (q (w 0x1c4c09785109ddb 0x3bc60a2851a9ddf 0x239c3ec8a4d16cd 0x1c9475d4b6791e2) (w 0x3bce025841c9d77 0x93277ac84b10fd 0x1b02476c73111da 0x3bde3c289e70bea))))))) (q (q (q (q (q (q (w 0x93a77cc1d102d5 0x3bf60378efb8e6a 0x5a277fc10702d1 0x1c743cd4f018ffe) (w 0x3c161fa868a9e07 0x2e4a74dc7cd1d35 0x1c94346831107ea 0x197c709865c9727)) (q (w 0x3c1e38e8d1e9c27 0x3c2601780df0019 0x3c2e0f88eaf02f1 0x1072786c5c70c85) (w 0x3a32787c5450ab6 0x139c6a84e8d89ce 0x3b6a788c5c50e16 0xd944194f13820e))) (q (q (w 0xb5c4244f1586b6 0x167c4f24f1785aa 0x32be3e28cae9e33 0x93a78dcda51bdd) (w 0xfec5da4f1d841a 0x3b067608072976b 0xb3278fc26d1109 0x7ac1e34f21847a)) (q (w 0x1d042cc875c9e47 0x3c9e0388ea49e4b 0x93a794c2b317f5 0x34540bc4f2b80e2) (w 0x21241244d158a6a 0x27e44648bb49e5b 0x3cbe39f875e976b 0xbd2798c3690075)))) (q (q (q (w 0x179c30b4f338412 0x3cde0838abc9e6b 0xf2252fca5f0791 0x20941274f399942) (w 0x136c27d48258792 0x3cf6028841e9e77 0x2c1a79fc02d043d 0xb541774f4181ea)) (q (w 0x17ac35f87829e87 0x3d1e3e488ce9e8b 0x32327a4c8490ce9 0x32345654f4b8f96) (w 0x50407b81689e9b 0x17c42fb887e9e9f 0x11a43104f518f8a 0x119a7a9c4b5086a))) (q (q (w 0x1f0c41d44678e16 0x3d56161806700c2 0x3222582c1071609 0x30d44174c898736) (w 0x3d6603884349eaf 0x63a7adc4cf0c7d 0x15c43ae418f8e46 0x57c6854f5d8e82)) (q (w 0xd8c3af4f5f9796 0x1c3c6a84f618e86 0x3d961eb8ab29ec7 0x1882704c1eb1c11) (w 0xb4c46c4f678b3a 0xe6c4184f6986b2 0x125c22a4f6b873e 0x1ed42e68d7e9edb))))) (q (q (q (q (w 0x2b5e0958ad69edf 0x2a127b8c6d50ce5 0x168c25b4f738922 0x23c44318df0896f) (w 0x16847654df18e66 0x35dc36f8b2a9d97 0x3dde08787c49eeb 0x5a27bcc5e90a35)) (q (w 0x9327bdc05f028e 0x133c6924f7d8086 0x72449c81d71226 0x3b8e0208ee29a4b) (w 0x27e426e8bcb0a32 0x352a7bfc73111ca 0x2da27c0c1d3028a 0x3c7c1084f838f4e))) (q (q (w 0x58e126824902c6 0x34e43e684030a39 0xd0c19e83c29e3f 0xf7473d42d985b2) (w 0x125c66c433d90da 0x20e445685b28687 0x39ee22985b29073 0x1f3428e805f1ef9)) (q (w 0x1d045644f7d9a72 0x164c43f4f858b32 0x1464753861b091a 0x38527c3c4dd0c3e) (w 0xa341154e158706 0x11727c4c24b049e 0x92a7c5c5bb0b96 0x17c28e8f8d8086)))) (q (q (q (w 0x1d0c7264f8f828e 0x166441a8a85119e 0x3e4e3a1875e9f23 0x84412682550455) (w 0x3e227cacf891cfe 0x5145e548239046 0x31cc24784549f2f 0x145c0a08d39164e)) (q (w 0x1c40328b289f33 0x51428e8169092a 0x13ec27e857708d2 0x293447887ff09ba) (w 0x1cc447289f911ce 0x39fc7c74f9b9f2e 0x3df640d8f7d0f9a 0x265c388838d14ed))) (q (q (w 0x3e3e4a4898d132a 0xe641e2833f0381 0x3e7615a8c8d015a 0x19b43a5c74b0dc1) (w 0x2fec0b182d90676 0x3a6c40c8f9d110a 0x17c03587e70f96 0x3e3c0e98ea5186a)) (q (w 0x11542d484631eb2 0x21e440687ff10c6 0x3df428e810111de 0x23944fc810501ee) (w 0xb9439888f11052 0x17ec27b859109ba 0x147424a85710bd2 0x27e47cd81451f2e)))))) (q (q (q (q (q (w 0x3e3e26e873111ca 0x1f2c40e88191f29 0x313c43e4f958f86 0xcec33688490dc2) (w 0x22145fd816305b2 0x27ec40688631f3a 0x30d43f3806b1d32 0x20a47be88e703a6)) (q (w 0x17c74d87cb1032 0x137447289f90a3a 0x1c417280f7020a 0x1cc447887ff1d4a) (w 0x3e6c7c785fb1322 0x27e40a2851d092a 0x3e5c26e873111ca 0x92c73f824c82c7))) (q (q (w 0x58e189816285b3 0x39fe00a8429164d 0x125400a84291651 0x5b27bec51d02d2) (w 0x15dc7be4f8f802a 0x13ec27e846913d2 0x23c43ff814509ba 0x27e44738a4d1f37)) (q (w 0x25aa7cec73111ca 0x3e647be416382c6 0x11a42bb8f7b13f2 0x1ffc26e84fb09fa) (w 0x23944738a4d11e2 0x3e5c39888ef10f2 0x3df40b18b6e9efb 0x20743388f889efb)))) (q (q (q (w 0xa34542825b0936 0x5a27ccc24b049e 0x4140328c530366 0x23c43ff8f971efa) (w 0x15cc7b64f7d8e62 0x1f2c7b587870f12 0x2a5415083109edb 0x1ed43bc83d50dda)) (q (w 0x27e47cd42a18e12 0x3df44ae810711ca 0x58c39888e7149a 0x3df63658d0e82c7) (w 0x11727cdc313125d 0x208c4264f9f8c02 0x25fa411c24b0cda 0xfdc583484d862e))) (q (q (w 0x213449e4fa187b6 0x25fa7d2c1631f47 0x19345ed4fa78652 0x1f347b64bdb8d36) (w 0x10041128a849edb 0x3eae1a086e09f53 0x2d2c12782c1097d 0x2ca444480150036)) (q (w 0x22262c98469106a 0x2f6e4d08bdb1399 0x24bc4a08a3b1285 0x3eb611c86889477) (w 0x42c2cd85ab160d 0x2c1e0088c808217 0x93a640c1631279 0x24c27d7c011002e))))) (q (q (q (q (w 0xc5c49e4fb1862e 0x3ed63da89c49f67 0xbd27dbc2b7105d 0x2e327dcc20b06ca) (w 0xbcc17a824f0772 0x20ba7ddc0150036 0xbb41b282490532 0x32341d083c30f12)) (q (w 0x43c07d87c50f96 0x11a47dd8f6c8533 0xbd27b6c4fd1f72 0x30ca7ddc20b04d2) (w 0x31144174c338e8e 0x1d1422a4fbd9f76 0x3efe3c48787092e 0x20bc1058e7f049d))) (q (q (w 0x30cc7de8fbf074a 0x3efe135824e9f7b 0x23c43ec88291f79 0x13ec27e8469143a) (w 0x1f343e288e7149a 0x23944fc85190082 0x5245e584dd0e62 0x3db44c84fbd9796)) (q (w 0x20a427d8fbd0006 0x239c52688f10fb2 0x13744fc85190082 0x1cc44728a1d1796) (w 0x264463082989edb 0x2874478882910c6 0x23944fc85190082 0x3db45e584dd0e62)))) (q (q (q (w 0x647ca42999f4a 0xa843848c3c9edb 0x10a41fd8f88987b 0x3ef60618ec09f2b) (w 0xa6614c831d1901 0x20bc7d4881f1f11 0x277c5944fa98496 0x123430f4fc193c2)) (q (w 0xe0453b89c49f87 0x3f1638489d712aa 0xf0a7e3cf95164d 0xb9c4178c8d073a) (w 0x213c2b986e105aa 0x1f2c59383fb1f42 0x11a426e820d0f8a 0x3b041274fc98082))) (q (q (w 0x207464682b91f2a 0x1f143e187cb105e 0x15d46354fcb8082 0xefc7d487e908a6) (w 0xa3464682c10772 0x3f2c00a824b049e 0x3f2417982f505aa 0xefe02084691f72)) (q (w 0x3f144a0831d1329 0x1b8416a882f0516 0x213c2b9859b0b32 0x1f2c59383fb1f42) (w 0x1374106820b0f8a 0x3f1a7e2c4690b22 0x11a441487c3103a 0x239c52684fb09fa)))))))) (q (q (q (q (q (q (q (w 0x23944fc85190082 0x1cc44788bcb09ba 0x166c2cc83789f8f 0xa343e48fa910a2) (w 0x54125824f1f76 0xbcc17a82d51f8e 0x20a443183bf1f8a 0x11a447887d9101a)) (q (w 0x239c52684fb09fa 0x23944fc85190082 0x21465e584dd0e62 0x20d443283f707b9) (w 0x11a42d988a9115a 0xfdc1fd8ef4906b 0x219c200864a9153 0x1b8445483dd1652))) (q (q (w 0x20d623488350eb6 0x93403984bb0185 0x22a441f874a915b 0x524428474b87ee) (w 0xa640b18fa51796 0x3b040eb83c090a3 0x3234417824d073a 0x20aa77ac7cb0f8a)) (q (w 0x213c3368ef50732 0x15cc2ba86e11dae 0x43c07d87cb09ba 0x3f1617682eb0416) (w 0x21f277ac8491de9 0xbbc370835b0ae6 0x3f2639083109f8f 0x3f364a1831d132d)))) (q (q (q (w 0x3f3e2d4859910fd 0x3eda7e8caa91f91 0x1c2451c42bd857a 0x26742e6894a9f6f) (w 0x27142e689549fa7 0x32343e88ef49fab 0x3f5e3e582d505d2 0x92a7ecc1ef18d5)) (q (w 0x20bc15e828d1d82 0xd8c7a14fdb8f8a 0x3f767608f889e87 0x3f7e1cc839d105d) (w 0x2ac14b8ec10499 0xd740c6882f038a 0x1f147ef81cd0782 0xfec2148f6c831b))) (q (q (w 0x3db67d889728783 0xf0c23182430869 0xbb47e28fdf0b66 0x3864458810d0416) (w 0xe741154fb189ee 0xba464682490786 0x3ec47e38fe185aa 0x3b5c1fd8e1909ba)) (q (w 0x1b1c7b8882a9f63 0x32340d48e9b1f8f 0xf14227823f056a 0x3f147ef85b30786) (w 0x232410582eb05da 0x35c08787cb0f8a 0x10470c88b111ba 0x113c73d4fc5821a))))) (q (q (q (q (w 0x1b8417488849cf7 0x924760866d03ae 0xb544154fe3849e 0xaec6468fdf06b6) (w 0x1f142b985751fc6 0x32347964fe38f96 0x3f5c177836506b6 0x3f8c2d9847108de)) (q (w 0x3f1473d8e9b0f96 0x239447384dd1f62 0x23c43ec882910c6 0x43439588ef10f2) (w 0x386445887cb0f8a 0x10408787c3103a 0x3e4c6464f2d81ae 0x3e4e7ef86b10786))) (q (q (w 0x3e4c1058fe105dd 0x3e142d484550802 0x20a44318f2d06d2 0x239c4fd88f10fb2) (w 0x234c3e587c50e56 0x43c3e1881d1c32 0xf0a796c0d70082 0x3e847ef8749191a)) (q (w 0x82c17582ed0dc2 0x137476b83d91f2a 0x1f0c40e87cb0f8a 0x6a47e34f93821e) (w 0xf0c1e28259047e 0xbac1768fdf1dea 0x35c3e288c90416 0xd941ad8fca9deb)))) (q (q (q (w 0x3a6c77a8fd705de 0x2c9c227846b08da 0x237406b810f1f26 0x3cb427c80411c32) (w 0x20a443188e509ba 0x239c52688f10fb2 0x1bc7ec4ef58e56 0x9641a28463086a)) (q (w 0x15cc43e83470b66 0xa5c0e24f2d9162 0xa3c0e24f93852a 0x20a47c982490522) (w 0xe9c6354fb1901a 0x5f2635c80d1f62 0x1bc0f78c6b0aea 0x1b8416a82eb1f12))) (q (q (w 0xfec76b8fcf1e5a 0x1464406882907ee 0x215c70c84dd13f2 0x1f1440788010fce) (w 0x43408787c3103a 0x6c414f406f89ee 0x93476080ab115a 0x1f0c3ef87eb1052)) (q (w 0xa3c0f781c49e5b 0x3cb4148c2bd0522 0x264407880d105e 0xb12796c7c50fc6) (w 0x22b412184bb017e 0x9640bd882b0362 0x1b84336866b1e5a 0x16cc04c85730aea)))))) (q (q (q (q (q (w 0x20f43f187eb1052 0x3a6c3e187df0f8a 0x30a0bdc0411cf6 0x3b04055829f0362) (w 0x2ae3f58829049a 0x5f4370866b0522 0x203443e8849105e 0x1043e2880f1002)) (q (w 0x6a47de824c853f 0x1b84415866d036e 0x6bc06044bb8082 0x31405640c183de) (w 0x19cc12080c1038a 0x232425d86d5068e 0x3a6c3e2880f0fce 0x932062c2590082))) (q (q (w 0x30c3708ec10cda 0x3140d881bd068a 0x9640208e9b0d8e 0x23243638672818b) (w 0x6a441541af84b2 0x6dc41541a98362 0xb140d480bf037a 0x8fc12181af0daa)) (q (w 0x2fe14f8259018a 0x5ec228847108c6 0x20a410582eb05da 0x237444787eb101a) (w 0x39ec74d87c5107a 0x31606b80411162 0x5ee4248fdb0491 0x2ec0d4c6af0fa1)))) (q (q (q (w 0x71405b81a88177 0x2de1278ec10176 0x2ee15e81ef18d5 0x5ec12a83a7016e) (w 0x203441482d505d2 0x1f1440787e710ae 0xcec0e240b79d36 0x92405e80b9057a)) (q (w 0x1b84411866d1d82 0x15cc2ba80b705de 0x1f6440688290b66 0x2de73d8e9b0f8a) (w 0x5f40bd80bb04e5 0x215c41482d505d2 0x1f1440788010fce 0x1b8433682488177))) (q (q (w 0x6a61bc887d04d2 0x92405e80b90389 0x1b84411866d1d82 0x2e61a0833b067e) (w 0x11bc05d82ef0352 0x31405b845108e2 0x20344148e7b1d36 0x214c46988b10fb2)) (q (w 0x2de02080d70f8a 0x90405ec0c11f25 0x203c3f5880d0156 0x7bc62c40ab8f8a) (w 0x20bc05582bd051e 0x264370874302fa 0x1f8c406820b05d6 0x35c3e2880f1002))))) (q (q (q (q (w 0x9241108bda8157 0x3f343e283f5057a 0x1f0c40e8f891d82 0x146402088f11052) (w 0x137439588e513f2 0x213c0558f431796 0x3f3c24684970802 0x1bc05b85a90b32)) (q (w 0x23c43ec8a7511ce 0x1f1470c88ef10f2 0x10406b810f0f96 0x23944fc85191dea) (w 0x4345e584dd0e56 0xa4405e824c80df 0x1b842bd8749105e 0x3e8410582eb0132))) (q (q (w 0x109c76b83d91f2a 0x1f8c08684dd0852 0x1f0c40e87c5101e 0x26606b8041021e) (w 0xbac1768765017d 0x1fac40688290416 0x3a6c3e2883d11ba 0x6a2055c0d70082)) (q (w 0x1f14429817b06e6 0x2ac05d82ef0172 0x1184235846d1d36 0x264593844f08a2) (w 0x2034414806f09f2 0x293447887eb0fb2 0x43c70c88e713f6 0x146477a80d70082)))) (q (q (q (w 0x137439588e513f2 0xa640b1810d1796 0x118c702406f90a2 0x3ebc21a8f890582) (w 0x42c7bf8011002e 0xfdc1fd83c109f2 0xd741e2409989ba 0x1f140c68fdf191a)) (q (w 0x2212055c1cd0f96 0x73405582bb06d6 0x20a443180d71efe 0x146402088f1101a) (w 0x137439588e513f2 0x7fc56a40ab9796 0x24bc4ba89190aba 0x3ebc1608fb312f6))) (q (q (w 0x3c40b180990156 0x20a442880d7027a 0x21e44738a4d11e2 0x27e428c804111de) (w 0x2f2c26e872b11ca 0xc4c4bf409980de 0x1bc0b18f6d0157 0x11a4593406f8132)) (q (w 0x199204cc4fb09fa 0x1d9205bc7090ee6 0x393c27c40b988d6 0x1d2c7d582f08177) (w 0x13744548fa105ae 0x16744f58e1909fa 0x2f61fb84dd0b26 0x297447887d90176))))))) (q (q (q (q (q (q (w 0x1044738a4d11de 0x23944fc8bcb0a32 0x2ea05fc4dd0e62 0x239c52680bf0b3e) (w 0x27e428c88ef14ba 0x2ee26e873111ca 0xd6c1dd864b10f5 0xbc430f886710ca)) (q (w 0x2784246849707ba 0xefc444800305ae 0x1f64406882910c6 0x14644778a5d11e2) (w 0x137439888e513f2 0x13dc2ce85931796 0x39fc78e40bf8176 0x3f0442740c1964e))) (q (q (w 0x21541bc83410dc2 0xbcc43688690416 0xc16b83dd05e2 0xa347d440c593f2) (w 0x3eec179824b05aa 0x2c9c73f80c1041a 0x20a427b80bf018a 0x293459588f10fb2)) (q (w 0x27e428c804111ce 0x2f2c26e873111ca 0x2fe2ce85930176 0x2974060c1db1f0d) (w 0x35c08787c511de 0x23944fc85190082 0x3165e584dd0e62 0x35c08787c50181)))) (q (q (q (w 0x30626e85190082 0x137405f80c509f9 0x31639888e7149a 0x5f41248fb10455) (w 0x42e41482d505d6 0x21f41a383450389 0x42e406810b0dc2 0x8ac175825910f5)) (q (w 0x764760824d049e 0x14414810b0362 0x1f0c40e87c51002 0x125c24c884f01ae) (w 0x10406b87cb13c2 0x3f72085c9f90a32 0x1f1416a82eb057a 0xb120c6c7c3103a))) (q (q (w 0x95c12c81c503b2 0x1b8443e8347068a 0x213c3e2883d031a 0x126408580d70f96) (w 0x386406289eb13c2 0x164c05f84fd021e 0x2cac478880d1052 0x146402088e7149a)) (q (w 0x137439888e513f2 0x185a05fc0bb1796 0x35c0878b2708c2 0x297405f84fb09f2) (w 0x1044738a4d11de 0x1cc447289f90a32 0x1bc05d8bcb09ba 0xcf205fc1630532))))) (q (q (q (q (w 0x43c70c848d08c2 0x167c27d84f90c2e 0x146402080bb017e 0x23bc52689f914ba) (w 0x1cc45e588e711ca 0x3e94037829909ba 0x146400c8ee280df 0x239452689f909f2)) (q (w 0x13743958bcb11ce 0x31744ca40bb9d96 0x2aa45b440bf92e6 0x1d343ba86b50e42) (w 0x1e9c4e240c58e12 0x17740c6c0c50217 0x137427d89d50b22 0x17a439888e7149a))) (q (q (w 0x6be7998bdc8353 0x3e820d4c1a913ad 0x3120dbc3d907fa 0x4342ee810b1faa) (w 0x52c70c41bd8bd2 0xf640db84550a3a 0x17e42f980fb09ba 0x6a40de89d483b3)) (q (w 0x3e320d4c9d700de 0x6f60a5851d0072 0x17e42f984551c32 0x17ec037422b89ba) (w 0xc744c841a98352 0x9060148e02847f 0xebc61842438cca 0x52c28e42558e42)))) (q (q (q (w 0x9ce3da89ca84b3 0xa463d487a71319 0x9ce1488273132d 0xa66105837105e9) (w 0x115214fc2d70f99 0xb5c3e682bd8bf2 0x11540a487cc858b 0xbc441a851d0bf2)) (q (w 0x16a42cf8bf5058a 0x293427e857709f6 0x1f6447388e513f2 0xb1626e873111e2) (w 0x10cc12682b70981 0xff4031888b0446 0x18e5948837150a 0xf7443488d11c99))) (q (q (w 0x123c28e80370866 0xb541738063092a 0xb9e0de820b0db2 0x19dc1ee8869109d) (w 0x126c01b803f0866 0x18c370851d091e 0xbc41b1875b106a 0xb140de820b05ce)) (q (w 0x2fd447788791192 0x15dc27d85a90b3e 0x23944fc8a4d09fa 0x20a43ec88e713f6) (w 0x18e26e873111e2 0xdcc1468fa91f31 0x92c12786dd05aa 0x83400a82f305ea)))))) (q (q (q (q (q (w 0x15dc2d480630002 0x1f6441484fb09fa 0x293447288c911e2 0x18e26e873111ce) (w 0x13dc3b1846b0455 0xb1617582e90db2 0x13e4115c5a90455 0x23c441482eb058a)) (q (w 0x293447289f913f6 0x18c26e873111ce 0xb9e4fc81d8858b 0xba639083af0f39) (w 0x30a19fc2ed0ec9 0x1cc28e82970366 0x3f6c7c484050492 0xd8c1b9883102f6))) (q (q (w 0x1f743e5833f05de 0x11b43e1881d0f82 0xf74227846108d6 0x3864436887105ce) (w 0x23c43f587d91052 0x43c47389f913f6 0x1cc447282c501f6 0x1ce03184f709ba)) (q (w 0x30e08781d91651 0x21a446886b10ec9 0x147401b843307ba 0x43c0618495091e) (w 0x6f4176820b09ee 0x3e1405c84dd13f2 0x239c477887913f6 0x20a44fc81bd05da)))) (q (q (q (w 0x239427b807311e2 0x6a403184dd0e62 0xaf2039c16300de 0xad47c840b99c32) (w 0x6d4442417b8b52 0x218c2fc817b0786 0x1cc447389fb11e2 0xa3c0f781c082f7)) (q (w 0x1d0c542817d056e 0xf4126884b0dc2 0x147401c80430806 0x204440289f90296) (w 0x20344148fcf08aa 0x137439888e511e2 0x17e42d485710b3e 0x82c17680b902f6))) (q (q (w 0x13e42b885a90456 0x18c07d82c500e6 0x23c4414806f02c6 0x6a45fa88e513f2) (w 0x137439888e7149a 0x18e1fe8258807b 0x2da2037c0011652 0xf47d24073875e)) (q (w 0x1c743658d26807b 0x5ee35a821e82c7 0x342a01ec23d0079 0x1f241bb41a98b3e) (w 0x1c84554879c836b 0x16e42e4845c837b 0x7be3d789c483b3 0x24c4115c1071561))))) (q (q (q (q (w 0x8ac4a1425992e6 0xc6c6404297930a 0xc544af42b7863a 0xadc26e8259007a) (w 0x57401e8a5484b3 0x3c7a12cc259056f 0x1374497897d01ee 0xb1604d8032857b)) (q (w 0x1472173c3690ec9 0xd063e6833f8072 0x7ac07b8d3902d6 0x1b64177434589ba) (w 0xdde1b48760868f 0xde618b83151901 0xdde4a08377125d 0x3a921d3c1ed1251))) (q (q (w 0x137407b81450682 0xeee34e8dd08683 0xefe1ad83651061 0x25ea1a0c34108a9) (w 0x24ea1e0c939020e 0x82433886610d3a 0x1ab417784950936 0x1b5417383690186)) (q (w 0x342c1bb892f0db2 0x27e44fd88f10fb2 0x13e41eb88e51192 0x96439588e7149a) (w 0x1016640837909ba 0x5840a38433164d 0xd0424a848f0a3a 0x23c43ff840501ee)))) (q (q (q (w 0x23bc43c88e513f2 0x239c52684f90032 0x96468584dd0e56 0x1f7415c80748683) (w 0x1f143e08ea5105e 0xfd470b897d0806 0xdb4703892f01ee 0x11ac1738765125e)) (q (w 0x218c01e834107b2 0x23944fc88f10ffe 0x13e400c89fb18a2 0x137439588e7149a) (w 0x32041bc82591a16 0x25f473a833c80eb 0xfd428b8e17057a 0x234c35842bd89ba))) (q (q (w 0x41c15e851d1a72 0x15e47ae83771d1e 0x320403a845308a2 0x644fd88e513f2) (w 0x1cac4738a4d09f2 0xde412c8d0b09ba 0xaf61a3876080eb 0x25a434d843312c1)) (q (w 0x14743388661006e 0x1254247849b0412 0x1b6436a80c305de 0x11ac3b08f850172) (w 0x257417383690d5a 0xf5c47788791192 0x137452684f906f2 0x239c4fd88e513f2)))))))))) (q (q (q (w 0x342c39588f10fb2 0x1d4190803d04b2 0x13ec0838eb480eb 0x1cac4c188e7149a) (w 0x137403a896f06f2 0x2dbc49e4075807a 0x24ac086892e8187 0xe047db425996b6)) (q (w 0xed43d385cd067b 0xf041a0c7a716d2 0x10163908d0b04b2 0xf4214c32112d5) (w 0xde42f4840508a7 0xa5a03ac5dd00ea 0xde403a89710642 0xd1203ac03d09ba))) (q (q (w 0x72c6a54297820a 0x10161ac88e2868b 0x11b638882150775 0x29da19ec7a70679) (w 0x1740b544718e12 0x12661bc897e80bb 0x1d343ce83b50679 0x1c24711433d8f4e)) (q (w 0x1d343d3879d076a 0x24e41e08f9c8977 0x1d42cf849905ca 0x167c01e8967065e) (w 0x4c180ea 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,220453289377796),(14,124521868339641412000743429),(15,544758906216522944908151144581),(29,572010483352567861),(30,544992735355641897),(39,13825794191),(46,10330320810210796642311),(49,1540278906820042759),(55,846778190912244244068392542215),(57,9445881522749001416897),(58,38085627898353250938314837),(69,38551993393280761245843148327401603204),(72,900812294652559497),(73,105564995911824),(74,9887819639268466335748),(76,841824919413315696059228405764),(85,1581108),(91,9335070436322008604836),(92,235235811505279897966051762182),(93,20106683047034413124111658879782420501),(94,37728802559536495684855454559635075681311256911878),(95,475422778704764485921533329460),(96,58492968638809527867293528259784007701),(97,98966247743509),(98,1153061709319749852),(109,12544200348019135275027),(112,1121523314164293729),(115,130306960736462),(133,141304359002208),(136,15717068780756244143063044),(148,99516339626118),(154,954862087519273109),(157,9408979025203169960124),(173,117657945956485),(177,9408979015306290380975),(189,9335119953376042066052),(191,9224371956933029240979),(198,1148557008100360288),(199,130857387614409),(202,703187724824897537175839735820),(203,102265387180181),(206,66800826099900788803485832),(212,37783396443450692820705300),(215,6247616059698094550004262144221204),(218,19345063877848428137775132),(219,27204041057644087159070738),(222,1153061709118423212),(225,10551960982613844467731),(236,139103322218702),(247,141304358510688),(277,36573843380487764587225113),(278,1040433780048076967),(287,1253440),(288,98967322140813),(289,73753182877616450571665549),(291,11843025890646184722440),(298,140204712902849),(300,810733705034899477),(301,216057927548972),(313,1157564200911634496),(316,9187451443338951557268),(324,71333560125763489279221905),(328,1157565308946088000),(331,8296352363508790836736699847090197),(332,11363433064927097757716),(335,1842001388075270148),(336,5132006769239592416186710917120150),(339,4543769842966944693432111093366920),(340,1013428127551529110),(347,5645248679290478436416),(348,175926222905361),(350,114859316620739711664037924),(351,222852783929048799819505975313),(354,59243416400319521383055493),(357,106115355779217),(359,123159329702032),(360,14021056788617746849869),(364,732948758678933967724783665156),(367,7748447747163028619411),(371,14020088505352482988085),(372,1153061709118423233),(414,77078356160943125211873437),(415,12617964804666367746055),(416,9408979023552627589277),(417,14093884498192559104071),(418,4464580456143554527252),(419,1387176309222187044),(420,130870721258093759498174490),(425,9076897086833086128283),(426,562996688168853533),(443,940910598825037211316523638808),(444,815218059987574869),(446,103915996954781),(448,139100905914525),(457,1135012671898681519),(467,9371594577066536214561),(468,12953575596),(469,140204712665279),(470,77077544414117043620905126),(472,1720444882952806462),(477,1099005315826131108),(479,1819489987679658030),(480,8264952076524132671509),(514,6973414252596089569312),(523,8302007728900203028615),(532,1253416),(534,15790975927630359339028),(553,689117270421200981),(554,224306412503116),(563,9335043411426850447508),(566,127006747828393),(568,1148557008301686972),(588,544992735355641908),(590,68629144009654251201440942259461283910),(591,9003002018649834405957),(603,12987070831176427241489),(605,9408979023552627589340),(608,4543737634158913880622277633695829),(616,85766269542453),(619,7564052382712339865754),(620,462838519469914276700740816795513250979861),(645,990910679573102740),(649,77380587570808037050065044),(657,945824577910268267328631742508),(658,1121523314164293758),(660,9335025395928627650713),(662,122608969900183),(664,999917878962077846),(667,1153058409375523029),(699,1531276106215890964),(702,126035018123768025208995866),(705,9445746396066468855963),(816,129757942939812),(819,7859263343236157448361),(831,5071206587893929989214439466221718),(832,1261043631469543432),(837,1071984270166769830),(864,38387490413869084560539692),(922,19932323944),(948,1441221704109490208),(957,1153060608667254972),(959,1540284404713701401),(966,77682892848727232232439986),(975,1153061708313116862),(976,12544920962996204355604),(982,12544222866021097381908),(985,139652338819167),(991,15503515688),(992,213856219611140),(993,216055242866692),(994,218254266122244),(995,29319919527889374464344072),(996,213858904293420),(997,222652312633348),(998,224851335888900),(999,4612122917624860639254),(1001,562996686222671901),(1002,4612100396326377136148),(1003,19647332235247982129479712),(1004,3547445),(1005,99516876472454),(1010,3318029),(1012,3318031),(1015,3252501),(1016,25389360799403214108672004),(1017,3318037),(1020,3449113),(1022,3514649),(1023,3547417),(1027,3514653),(1028,3547421),(1029,3383583),(1030,3547423),(1034,3219749),(1035,3252517),(1037,3350821),(1039,3252519),(1042,257511175429753319072771342344),(1043,3481897),(1044,3547433),(1046,118207768879236),(1047,217707194990636),(1048,222105241501740),(1049,224854020571180),(1051,216060075294796),(1052,37480242601799905253621788),(1055,222657145061452),(1057,999917878962200729),(1058,1121526065158439108),(1059,9298023808193998979227),(1060,31131979875570177766735876),(1062,1253428),(1068,4464575988282216226838),(1073,3547457),(1076,3318085),(1077,3318097),(1081,2793801),(1082,257520848090832965900827885576),(1083,3481929),(1084,3514697),(1087,217709342736460),(1088,3318109),(1089,77380661434354321914568854),(1090,4464580475937112850464),(1091,4686017987456105054240),(1094,959382732597141638),(1097,15385147558010427047996),(1098,1873515038850056200),(1099,11806208974137992675345),(1101,1044959372659425413),(1103,38388006895679902000398401),(1105,3514711),(1107,9335065928324669931654),(1111,1134992872366907445),(1113,762589200042650530362150666244),(1117,2891897),(1118,762589200042650530363560067078),(1120,1044962122311188646),(1121,1044962122311188649),(1122,140202833862860),(1123,77380587633871627382128813),(1124,3383655),(1126,3481959),(1132,4464580473187864035348),(1135,77379554476576516559077533),(1136,9445854497302006997205),(1137,4464580475937247166496),(1140,3121529),(1141,2629913),(1142,4464580466589988864008),(1145,572023677492101152),(1146,36573843258872980180303901),(1147,4686017987456105152544),(1148,117108257235078),(1149,572023677492043805),(1150,1711437685778645084),(1151,9224480056518695886995),(1152,14647106647829904506884),(1154,7084252354570109820981),(1155,3137857),(1156,119998505593084561550655492),(1158,76473634987712128990462130),(1166,900803498021822473),(1262,11363577184513824161817),(1263,12618036868861838114889),(1264,12618036870511105556559),(1265,1265564827913945120),(1266,4612100396326712680473),(1267,1720444885033271358),(1268,1540282755446382614),(1269,1837521980522930254),(1270,77077323026176458423279776),(1271,28412966809682178847457288),(1272,11806479192865219412000),(1273,108313439240333),(1274,11363577188362718978073),(1275,9408812373322977894598),(1276,3383639),(1277,3416445),(1278,3121505),(1279,7564052382712138514580),(1280,109953914445833),(1281,222657480679500),(1282,1153061708313116883),(1283,66498963579883003948712076),(1284,2810137),(1285,1265563178176757782),(1286,1540282755446104086),(1287,959353042293014660),(1288,19647258394216945212899348),(1289,1148557009912430812),(1290,9445881522748330311893),(1291,1531274456680013844),(1292,9408839395470833500310),(1293,141304358969440),(1294,3383679),(1295,4686035995259021303868),(1296,968391031363379333),(1297,11363464594523139842073),(1298,11363568183911840456729),(1299,9002984003701568995476),(1300,977347096280104984),(1301,3137913),(1302,572023678968537113),(1303,9408979022452780179644),(1304,8302025742199402438809),(1305,31133234447846165530722324),(1306,38388006873149807692054560),(1307,4095636601008770613294),(1308,9445881522748867182780),(1309,7121127828872801714200),(1310,29319919527919614859411478),(1311,4685909893919564873760),(1312,38387453493361538668937248),(1313,9408979012007419617453),(1314,977365238222061640),(1315,77078356174465470442569944),(1316,3121461),(1317,977365238222078024),(1318,3416405),(1319,1589821251701587988),(1320,1049444271125954600),(1321,9003074081740625051817),(1322,4295295000),(1323,92918933618712),(1324,29319919527919614859722784),(1325,74357498236005668642955430),(1326,3514721),(1327,29319919527907518755242016),(1328,1445708813008764960),(1329,11806479192864883712025),(1330,15827743316089871400992),(1331,8523368657784919367830),(1332,3449173),(1333,115465033918161135642271766),(1334,968384434159108228),(1335,73752777004220180550230217),(1336,9445881522748867313852),(1337,9408852905719019782279),(1338,3449209),(1339,9408979022453115945148),(1340,9334908288592877338778),(1341,8117540287063462060180),(1342,139104663568468),(1343,9445872513898734125140),(1344,139104663273524),(1345,84122639433780),(1346,3320765255823988736044),(1347,117110136283270),(1348,9335178524913699397813),(1349,9445872513900344999997),(1350,3088693),(1351,2531449),(1352,990910129817165977),(1353,9445872513899069612189),(1354,77380587606836832189685934),(1355,9335025395928627650708),(1356,121510330744989),(1357,10268082216),(1358,70125667499474967975755911),(1359,3416373),(1360,1535760461839237140),(1361,25692699239112873404039188),(1362,7969952819276588228755),(1363,12013584516),(1364,17114325164),(1365,3088705),(1366,544971293066657824),(1367,4464580475937247068192),(1369,544983389372448788),(1370,68010047053911997807755400),(1371,1720444883154198590),(1372,1139534415481462938),(1373,139103053660317),(1374,15384967400829514850324),(1375,1720444884831887425),(1376,37783396443444095414935572),(1377,10268893316),(1378,117111210000518),(1379,562997787881807901),(1380,563017031751532604),(1381,89464347903039054343880729),(1382,119861063303365),(1383,74357940935342691024781490),(1384,13208364209916567248966),(1385,972894631594893460),(1387,990910679572783237),(1388,9003056067342652514500),(1389,73753035303679256004509896),(1390,124825649627337670324174870),(1391,73752592545788292178264270),(1392,1130533811484336284),(1393,138554371514540),(1394,1044959372659728548),(1395,117112150016204),(1396,10330415389651463372805),(1397,1387154318989631508),(1398,9224480056518695862439),(1399,83023128215684),(1400,6247586339162665093793586960834610),(1401,1585320401457348673),(1402,12544348967910376710169),(1403,37782326446705681365180436),(1404,4686035992509906690070),(1405,1441221704109391904),(1406,1441221706257014832),(1407,257520848090832965900962103304),(1408,1261096416483418132),(1409,9445881522749001547998),(1410,36573843348953219870400537),(1411,10920940888539839766533),(1412,114860497212369227316109332),(1413,3320792278522472734724),(1414,9298258019017209512132),(1415,139100905971886),(1416,9002970490152766119957),(1417,9076766449452570189865),(1418,37782510954696409440813088),(1419,9298203972522273767557),(1420,12618144956902162448454),(1421,544988887064821785),(1422,1585336894332993561),(1423,9335151507164628623556),(1424,27808430103891370167140360),(1425,38386973832971928358617110),(1426,9224471042172615540923),(1427,2804229396311381688324),(1428,3320765255824928448516),(1429,12544222866021097578525),(1430,62870636653085369849487502),(1431,1040441476293132328),(1432,139104127500494),(1433,1711437685778513980),(1434,2531609),(1435,29319919527907518889558048),(1436,3579091735399373381661),(1437,1153058410315186392),(1438,4612235510912603635741),(1439,19647332235247982129446932),(1440,1261096412188450836),(1441,1481701871268839432),(1442,851279296895164548),(1443,968391031027835033),(1444,436896997308571656),(1445,1585320400987488321),(1446,140204578291884),(1447,3579060203604106616857),(1448,136904701427878),(1449,12581147876616525348872),(1450,74357239914028594649227462),(1451,15385147554160458506269),(1452,1261090910939324424),(1453,810733700538114069),(1454,108202919607636519910301769),(1455,127556503052325),(1456,38386973855493776128655380),(1457,2039872),(1458,14020088513049064480837),(1459,13909259409475521249300),(1460,9445881522749001416894),(1461,490941842641748012),(1462,10330361346455935041553),(1464,1067469673342738564),(1465,99135754459968184181399577),(1466,7084401004151520624668),(1467,92363875885065),(1468,9076811514592278274246),(1469,141304358969468),(1470,141303955308668),(1471,85767611424789),(1472,2695449),(1473,257517220870620737397615394824),(1474,756683907134595081),(1475,864776896871931929),(1476,1139538264241578148),(1477,1531332180906229780),(1478,1720444882952634419),(1479,257506036793989633953746812936),(1480,36573843403010710727557149),(1481,6937173413731375992848760355668055),(1482,27808430166941764950343700),(1483,15385147558008749203476),(1484,232759024215768019143231741974),(1485,1531332181376016466),(1486,1261061223655587848),(1487,29319919505397767626555414),(1488,9445881522749001547966),(1489,118761685827731),(1490,141304224751742),(1491,2039860),(1492,1013430876733325513),(1493,10201341985),(1494,14429642884),(1495,1148555359034204353),(1496,139654017376430),(1497,66497856833789775383339156),(1498,124825428261900238379884582),(1499,130857454854319),(1500,77379554481080115515695264),(1501,77380587521266241387438240),(1502,12581242475300793319484),(1503,73753072152125359902728340),(1504,4612231011163079073852),(1505,4686036011203080978492),(1506,3088727),(1507,3136320334185749331972),(1508,25703686248),(1509,4464580491881843695638),(1510,4686036011203080994878),(1511,9076811516241478590614),(1512,9076843046387409870919),(1513,1035937873579024425),(1514,117661166788679),(1515,9076843046387410083975),(1516,7969952822025031950489),(1518,9445872506202152796324),(1519,77380587521266241387331744),(1520,9408852906269715513494),(1521,9003029029250066129060),(1522,572017632325673008),(1523,9408852906269715611798),(1524,79169199677481),(1525,4686035992510108016669),(1526,66497856797758229383905413),(1527,864788446912512165),(1528,1139534415213011092),(1529,139101174472878),(1530,12544348966810663952413),(1531,77380587633871627113693381),(1532,1720444885033214017),(1533,544971293200875552),(1534,572023677492002848),(1535,9298059818841827450941),(1536,109959283810345),(1537,1130537662727880868),(1538,3579051193653321211912),(1539,1720444885033214014),(1540,9261373529272213880982),(1541,10330320812410021150725),(1542,1585320401323122720),(1543,1823973793681547270),(1544,12987079838376621506589),(1545,12987079838376621940768),(1546,77380661434351023514378446),(1547,1585320401255964704),(1548,1261054627055607827),(1549,314466089898014508338383159316),(1550,1148540514956067020),(1551,9445872510600199241915),(1552,887303695062114436),(1553,1720497661725851710),(1554,65289669037080275546341511),(1555,633901773675207343042540773524),(1556,9408812373322977894601),(1557,9335025395928628043977),(1558,9445872510599729422493),(1559,8301940153461960220805),(1561,210015244501051),(1562,14647975849153043628057),(1563,10330505466592283009046),(1564,14130629332913497522198),(1565,9003002018649834405909),(1566,5192923324204900820964112870932630),(1567,1711436584052031547),(1568,9408965508355497582782),(1569,1720444884831576111),(1570,1720444882952527919),(1571,9408979022453853921468),(1572,1098981675319459988),(1573,3320778767723590647824),(1574,1040453574143418569),(1575,114859759342597481028755488),(1576,1711436584052072507),(1577,10330559509787811454981),(1578,886471457437845056170932953120),(1579,544953148775759880),(1581,76473560916982666328572052),(1583,89464348038143194538647559),(1584,1720444882952659003),(1585,141304359002176),(1586,141304223744064),(1587,141295700901952),(1588,18858582120),(1590,9003002018100078477460),(1591,1441255788969967648),(1592,6491004974942431212025287014883360),(1593,99135754491495030974652441),(1594,115465402853049207104331808),(1595,11806488233050628382752),(1596,25389360799404313821626372),(1597,108312969494662),(1598,1441220604597854240),(1599,9076838520244573429910),(1600,6198790622437203173461),(1601,13909313446075121041416),(1602,1720480069539807326),(1603,9076798002144061571143),(1604,1720444884026400827),(1605,631424986680919950936589779111),(1606,1819489987478298665),(1607,9408947493957323702462),(1608,999917878962176132),(1609,972895731106521223),(1610,1724914395572043808),(1611,9076798001594171441302),(1612,108202698242201285109817351),(1613,7748194933777994114737284432904236),(1614,1531274456948449348),(1615,19647332235236435579551764),(1616,1445673074249859080),(1617,76473561164703735578198173),(1618,10367538587771379154952),(1619,1860056473280430142),(1620,1720506457818873950),(1621,4686035998008135876640),(1622,1824027674583752780),(1623,38386973868998523199995908),(1624,1121517267924459668),(1625,1148557009912430780),(1626,12987070831177568526368),(1627,12987070831177568362525),(1628,9076798001593969721415),(1629,9076798001593969074199),(1630,29319919473846178935898120),(1631,981902929958609095),(1632,8523395679932774949014),(1633,574471886044236158666949132424),(1634,8560262142083443769477),(1635,105556404936721),(1636,73752444949314404689027219),(1637,29319919527918515347783700),(1638,131407076245695),(1639,65289669010057028514799751),(1640,73751411787513494544556165),(1641,1144052860663341242),(1642,999917878962102407),(1643,8523395679932774531204),(1644,1720444885033402462),(1645,66498484090639526938181777),(1646,139654017458350),(1647,871608923411475773052359835680),(1648,4021732521227411881988),(1649,6896289163978562324007950806982717),(1650,13208337187768711651407),(1651,544988887534764064),(1652,11806208974138261053457),(1653,1585320400517718048),(1654,1148538315999994054),(1655,3407993),(1656,2793593),(1657,23690420328),(1658,4464580493531580956704),(1659,75264709141079201391853694),(1660,9408961004756541432034),(1661,14020088513050138124341),(1662,1076486768202145926),(1663,123709890928846),(1664,119859250946199),(1665,4464580493531446640672),(1666,515044718053547161499015979150),(1667,106390158035979087915786269),(1668,77379554490087314904653984),(1669,4464580490782332067860),(1670,905307647540011140),(1671,1153061709319880876),(1672,206716307038281),(1673,9335065929974743072916),(1674,334876068736615116461166612390952561721492),(1675,1540298698834763798),(1676,9076798002144061571225),(1677,37783396443450693290033181),(1678,131404995559591),(1679,9408979023553499766974),(1680,15237474527328594444361),(1681,4990042280206309504225034221305990),(1682,33400423526560963540286957153920753688),(1683,9408979023553500029150),(1684,9187550532977523703905),(1685,1148557007496159389),(1686,136905037242564),(1687,9076770979996407218326),(1688,990910679573143700),(1689,1121517267790143636),(1690,136904701427847),(1691,136905171460193),(1692,1842020078028251140),(1693,6936816844380297962602180143947780),(1694,120960709206217),(1695,1148557009912316094),(1696,1013430876733251732),(1697,9003024538847128756372),(1698,9445872506202488479932),(1699,972895731307823239),(1700,572025880273862718),(1701,4464580457792821968916),(1702,9224480056519031406770),(1703,1126036811544150194),(1704,9003002018649834406021),(1705,9187469459386929922181),(1706,1261037034668236822),(1707,12544222866020157857817),(1708,9445854497302812229833),(1709,9445854497302812106905),(1710,136904700715105),(1711,1535760461839351828),(1712,990910679573217428),(1713,1153060609606779068),(1714,8117540287063193264261),(1715,549711876332749477534313398420),(1716,544983389372465174),(1717,9408884439714182586569),(1718,1148545463832142025),(1719,544987237797478470),(1720,544759511306622050728527675525),(1721,8781695141208057897161),(1722,9445881514501254799550),(1723,11363577191111095369757),(1724,2302073),(1725,8523368657784919343254),(1726,1067452079008948356),(1727,9445872506202152771741),(1728,8302007728900605714580),(1729,77380587633871626241056925),(1730,9445872513898734166173),(1731,9335178530960543547549),(1732,140204712665261),(1733,9335065929974743187604),(1734,9335178535359059959996),(1735,77379554490087314904318097),(1736,9076770979996205965462),(1737,1121518367436087446),(1738,1153058410180960472),(1739,5192923331459341326499108607402132),(1740,9002984002601856114836),(1741,9408960992110882447510),(1742,1585320401457348633),(1743,11806208975237504303121),(1744,140754200355032),(1745,77379554490089513994952861),(1746,9076798002144061571207),(1747,1121518367436087431),(1748,9445746396616224137297),(1749,77380440032893590241435845),(1750,10330505461644010897425),(1751,77380661420849021262217422),(1752,77380661420850670529659086),(1753,1139528917520589001),(1754,1139528917520195737),(1755,206716306792489),(1756,544759511306622050728527675537),(1757,70126220906298579530875015),(1758,9445872513898734117019),(1759,1130525566757953671),(1760,1013427027636887700),(1761,68010268698602297154412704),(1762,544953148775776264),(1763,1441221704109490201),(1764,990909029500231833),(1765,9003002018649833898131),(1766,16913375373),(1767,972894630990479507),(1769,9408852908469007302810),(1770,1153061706366836926),(1771,9408852908469007327386),(1772,74357129233564152391417988),(1773,9445872510601273245907),(1774,9445872495206566863053),(1775,138554371571901),(1776,9076798003793396162695),(1777,1040449724912705683),(1778,9187469458837173674137),(1779,11806353092076257116189),(1780,534855084371945943980223701127),(1781,65289410570967669760229511),(1782,1585320401323089952),(1783,4990042282019735149658621567631494),(1784,4464580493529634553916),(1785,4686017987456105054225),(1786,9076798003793396162710),(1787,4612231011163414708253),(1788,8560239617486827618436),(1789,117111478493331),(1790,968378385436033174),(1791,9335065929974743187652),(1792,1148557009039925461),(1796,96718677692073663508422681),(1797,8301958157414907936913),(1798,139654017433777),(1799,9408911461862038323398),(1800,517280375533267470266346813816649917022214),(1801,73753182904654541010337960),(1802,1139514621720789020),(1803,15503769769),(1804,1842018980395655174),(1805,15385147560759206117436),(1806,959366236768223379),(1807,123709689569481),(1808,126451958227017),(1809,77380587633871626241040558),(1810,1139532205316579349),(1811,14020088513049064284205),(1812,544987237797503001),(1813,1013431976379072665),(1814,9003029034199143522468),(1815,1148555907514613893),(1816,15385147558008279416877),(1817,16040902799),(1818,12027736547755672788998),(1819,3800466176181677662233),(1820,4612231011161266962461),(1821,1148541614467629209),(1822,544953148775776276),(1823,1441187619047702557),(1824,10330361346455935025169),(1825,1139538264241643693),(1826,118211795820692),(1827,99135939067026007887781958),(1828,14093884498193632993367),(1829,12544348973408069525524),(1832,959382182840967316),(1833,4990047236500344315685011329433734),(1834,990909030104375444),(1835,77380587633871626576560285),(1836,9261364524271848161428),(1837,544968543817842724),(1838,9445746396616225054880),(1839,105181121517887267174752284),(1840,7748752081750438496603893685411872),(1841,1585389678407458848),(1842,8523364151435908554902),(1843,1153060606586691772),(1844,77379554481080115246923921),(1845,12618036865012607426579),(1846,28412966877236173258014740),(1847,9408979022453182972082),(1848,12617996332616565071891),(1849,255042852133805447216663412740),(1850,12618036865013211799574),(1851,604181237950603220591672991878),(1852,9408839397120100843670),(1854,15385147574503101579341),(1855,2804224892711754342406),(1856,76171071275208273185276037),(1857,85771571437601),(1858,109957673000977),(1859,9408979025203304448222),(1860,76473782561670216627486877),(1861,9408852905719624155286),(1862,1139534415213011140),(1864,67103352950413652806238343),(1865,8523409192380991725769),(1866,1720444884026613847),(1867,14094852773213029195801),(1868,1540281106178916377),(1869,30830486416546749686530052),(1870,1013429776953213073),(1871,123709689569425),(1872,9445872513900345000109),(1873,1022438075987951764),(1874,1261055728781828104),(1875,1585320401457225760),(1876,240187571441019956135555612716),(1877,126452360929359),(1878,136903760969752),(1879,86321931657350),(1880,1540314091997552722),(1881,1540282755446358023),(1883,191870819483724),(1884,307037240588872628475169177628),(1885,15973802153),(1886,544759510679549845812714553484),(1887,66498963705999737574629509),(1889,21762140573662811898560516),(1890,1623493642813708484612),(1891,29319808824936074953621524),(1892,136905774579814),(1894,122060287959187),(1895,7822122094977765023765),(1896,8744747577974843482260),(1897,29017651170518961356374044),(1898,762589200042668544762002423814),(1900,3468379745756368805908),(1901,3468379745758583398420),(1902,864795044384989340),(1903,1787942797505085444),(1904,64987179116064012466552977),(1906,9408965512754617893036),(1907,222854899623056136557652131844),(1908,8117526769666905809044),(1909,990909029500002437),(1910,66498890031625530464845957),(1911,8117526774614708363397),(1912,1540282755446358041),(1913,963883583378350217),(1915,7748194943148349920961368431214636),(1916,1261021641035620360),(1917,4464580466589988847624),(1918,36573843294899027950469137),(1919,10330559516384411435016),(1920,1950072384023330824),(1921,9445881521099197178046),(1922,1071984270166507591),(1923,9408979019154983493822),(1924,108312298430598),(1925,65287787225962336325009542),(1926,77379554490085665703985309),(1927,9187491977934352736390),(1928,9335065929974877429893),(1929,3468379745758583627801),(1930,1842007985816510510),(1931,31131795439656287464644612),(1932,4612122914324849532953),(1933,609136020754362200886062203080),(1936,864788446912544809),(1937,11806353092076257017881),(1938,1711436585126027349),(1939,10330568534581466963993),(1940,797203658860642336),(1941,89464347903039054343864345),(1943,1711437685778645052),(1944,572025878662881333),(1946,12987079838376689066064),(1947,15384967400829514850329),(1948,19647258394216945212882952),(1949,1531339877957410836),(1950,1035941177416278159),(1951,810742502202318997),(1952,222852783928994738480156295172),(1953,1387177408666705956),(1954,14093884496543895789647),(1955,200664764760108),(1956,59485062437019034444343754795411193860),(1957,19647184611749197334495236),(1958,8194826371813296623778414306050073),(1959,10330568541175852195848),(1960,38386900045993431342825476),(1961,871608923411475771952847912968),(1962,1480737233094692327419541605974025),(1963,693272113813509267138646638617),(1964,99135754491495030840434713),(1965,68010268698602296885641361),(1966,1711436585126060123),(1967,299612925046774271741704544281),(1968,1711436585125765173),(1969,990910679573217413),(1970,887275652884635668),(1971,12986944723789992796192),(1972,6973675470722943066132),(1973,1819524072808636460),(1975,1139540463197888669),(1976,13208422760010325221414),(1977,33551012273072582468943916),(1978,102770058298488782395449373),(1979,14647097629632178044934),(1980,1540284404713799702),(1981,10330568516986596392967),(1982,9445881522747994398892),(1984,4464580488032076111892),(1985,9408979023552627589310),(1986,563016479982395452),(1988,732949363142068955020605325318),(1989,123709890871453),(1991,10330487447245501399045),(1995,4464580491881843695641),(1997,106113073053720),(1998,4464580488033418289172),(1999,1148541615004565708),(2001,426008),(2003,12953264180),(2006,9076843046387410583687),(2007,10920940892388331790341),(2010,141304224292960),(2012,11363487112520941248532),(2015,89464532510089730620424200),(2017,12986944728737727963168),(2020,1148522370530853014),(2023,1783494178157273166),(2024,1148515773058433174),(2025,9335047906772287815708),(2031,217707664891948)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2611128,get4 s2611128 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2611128 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfd42018e171385 0x137470c814b0a3a 0x145e01e859f12ce 0xb5c00d806f0f89) (w 0x1be27e82f105ea 0x13747e784550a2e 0x1f641b485a90ae2 0x27e44738a4d11e2)) (q (w 0x13044c6872b11ca 0x17e424c80750b3e 0x145e0a28d548983 0x17744e485910319) (w 0x130603a85e90982 0xb54133839d1509 0x35dc17a888511c6 0x43439588f10fb2))) (q (q (w 0x83a2b9c1cd06ce 0x1d7c3e0826f1026 0x236417a86d90036 0x41c0a38141160a) (w 0x41c7ce4579807a 0x24ea325c4990af7 0x14741fa84031c2e 0x15c426e80b90296)) (q (w 0x1cc447289f91902 0x3f3c1b4806f0b52 0x1d42b884dd0b52 0x293447887d90bf2) (w 0x1cc447289f911ce 0x1264640864b14ae 0x1bc19e894080df 0x1774325892b0e42)))) (q (q (q (w 0x1be26080750b22 0x192e4a082551261 0x192a1a2c1450689 0x16ac2fc83450ae6) (w 0x1774037810d0b5a 0x1be24c80750ae2 0xafc442464b856e 0x16a41b48c7d0572)) (q (w 0xafc0c68958857f 0x7d40ff89150bf2 0x15c42c885dd0392 0x1cc447888630c26) (w 0x19b66e9845c8cd7 0x3d6a15fc1d7057d 0xf6c14f46af8aba 0x18c05c84fd05e2))) (q (q (w 0x18e2fc845509ba 0xc8448b86af12c1 0x27e42d4836900c6 0x1f644738a4d11ca) (w 0x23c443185f9057e 0x17742c885710e62 0x192c031c66b007a 0x1d424c84c100de)) (q (w 0x1c8419e896e8173 0x177401e80b90642 0x1d4260806f0b22 0x18c25d89588173) (w 0x177432580b90e42 0x130424c80750b22 0x17e42b9406380de 0x25bc12a895e80df))))) (q (q (q (q (w 0x16ac037864a8173 0x126403a857100c6 0x25c418a898480c7 0x1be2bd8063007a) (w 0x25c403783211285 0x32d2031c063007a 0x28ec498406f99e6 0x1bc7af80ba80eb)) (q (w 0x3e5c03a406f8352 0x2bca037c06f00eb 0x2ee39588ef14ba 0x167c03a406f80de) (w 0x3e3c27e407580de 0x6a626e82971a72 0xa5e6408315125d 0x6a430f848d13d5))) (q (q (w 0x146414b81eb0353 0x1ffc52689f914ba 0x23c447388e511de 0x1bc03a872b1796) (w 0x2952037c06309ba 0x1d601e84dd0456 0x21c0b681e91235 0x261c528844900b6)) (q (w 0xf5c0db83f50636 0x29344fc84fd0a32 0x239c47281410ffe 0x1cc45e5810711e2) (w 0x137403a859314aa 0x159c6408063007a 0x184c27a87290a2a 0x1a9c221407580de)))) (q (q (q (w 0x2acc1eb84271266 0x12c424689eb1c32 0x1ca428a85670c3e 0x14641fa861309ea) (w 0x320405d81db09ba 0x146402088ef14ba 0x137439988e513f2 0x18c03780751796)) (q (w 0x7ac0d4822a8177 0x27e452e85190176 0x239447787ff149a 0x1ccc5e588f111ce) (w 0x18c26e806f00ea 0x1d6189898280df 0x2da45d084ad0c19 0x6a615b806e8177))) (q (q (w 0x2f2115c01b0131 0x109c59340bd8b3e 0x13e406b801908c2 0x239c5268d0b0c2e) (w 0x146402088ef14ba 0x137439588e513f2 0xf454d42979796 0x25aa15bc06f053f)) (q (w 0x1a9c22342bf807a 0x14641fa861f0962 0x293426e84fd07ae 0x3044d0808903b6) (w 0x293405e88ef14ba 0x10447887d911ce 0x23944fc85191796 0xa5c15b84dd0e56)))))) (q (q (q (q (q (w 0xafc03780630352 0x2f613e877a80df 0x1de2060c145125d 0x15f20d4c70d161e) (w 0xde406042978e82 0x2752060c0631796 0xa7c06042b78f4e 0x1f641b485788183)) (q (w 0x1cc447389fb11e2 0xafe7ef88e2853f 0xb5c00d81b70131 0x137417882f509fa) (w 0x8ac179433d9f0a 0x1bc4e2437989fa 0xf40a28a548933 0x3b5225dc0631796))) (q (q (w 0x1d6417283770db2 0x21c692437786d2 0xddc7e783f71266 0xf0c0eb82b31226) (w 0xf41328fdf11c6 0xd5449588631902 0xcf408787c509ba 0x23c43ec89fb06d2)) (q (w 0x21e39888e7149a 0xb9c0db846b07b9 0xda47c284dd09f2 0x230c37e8fc886ef) (w 0x24cc49d82310d42 0xddc7e783f70802 0x1f1443680871552 0xcf406b810f1c32)))) (q (q (q (w 0x4f46408369053e 0x29344fd88f10fb2 0x1041fa873111ce 0xa7e083893c810f) (w 0x19cc49d433d8182 0xc4435e82210462 0xb4c3908aa91a1e 0x220c35a83778dba)) (q (w 0xbc41ac847087bb 0x11c64a084fb0b22 0xbd400d87c5057d 0x9944958367039a) (w 0x524238837707ba 0x320424c89410f4e 0x232447887d9027a 0x27e428c80870082))) (q (q (w 0x1bc0318bcb11ca 0xcf427e84fb0b22 0x1cc44738a4d09ba 0x18c7cb80c10976) (w 0x1be3848ea080c7 0xbd2031c45300c5 0x18c4eb40878456 0x3e6c49840638bf6)) (q (w 0x34e424684548183 0x41430f8c131d4e 0x98a115c5e702be 0x15746f5426586ae) (w 0xcf61ed8ee6857f 0xdde07b81050f99 0x24f21eecc430785 0x18c5e58453828a))))) (q (q (q (q (w 0xf601e896b0642 0x2ef2031c463085d 0x11c65fa85ad06ea 0x12663448bb10d0d) (w 0x198225dc3b51c45 0x8ac28c44c19d02 0x13744518a5d13d2 0xa6c13881b48457)) (q (w 0x159e0a28af8836b 0x274a2b9c4691071 0x16845274579807a 0x28e22bdc4dd1a0e) (w 0x1ec472b457d8f4a 0x19ae1098b888c97 0x28f2350c4cd08b9 0x98a357c5e903b6))) (q (q (w 0x1e9c5d046e18d6a 0x198c571865e8e87 0x1d2e2d689548e93 0x2dc23b1cf011149) (w 0x1f06331865f005e 0x5aa3e8c7ff1d49 0x1eac39d47dd994a 0xfcc58647df8e2a)) (q (w 0x1b2438e8d268fc7 0x1fae206845c8fcf 0x59a1eec39f07b9 0xfd428c480183a6) (w 0x11342508422900b 0x1af4345480f8892 0x208e21480c29023 0x276a415c6c90839)))) (q (q (q (w 0xbc241ac9d90ace 0x17dc19e4839941a 0x6e00d8abc907b 0x15ea425c5e915e5) (w 0x1664542457b821a 0x3d1c358484f8b52 0x214e3e28fde90a3 0x28ca2b3c4dd0acd)) (q (w 0x100c7394855828a 0x20461fa88108807 0x1e24249829d1935 0x228c406890f038e) (w 0x1abc4f48463114a 0x28fc2f384dd1646 0xde20e3c3a103b6 0x5a21bcca9f149a))) (q (q (w 0x51c3fb889d067e 0x13f42b984fa867f 0x1abe0ef816c8927 0x71e01d8365038d) (w 0x5f442d880b0389 0x17341c08a7682fb 0x170455480ba838b 0x202e53887790d6a)) (q (w 0x2af242bc5fb1db5 0x21e54f8a4d010e 0xbd2432c3c910ba 0x9544ed48678026) (w 0x271243dc5dd0bf6 0x77c2b9487d8f62 0x1ffc526816709fa 0x39d451988a5113a))))))) (q (q (q (q (q (q (w 0x5142f985f909ba 0x5144004573820e 0x12ee25d8b688be7 0x34a2400c3810ef1) (w 0xccc49e48839952 0x2226192893c8667 0x2da2447c3ab0f39 0x22a63a6879b095a)) (q (w 0x7a45b648ad9552 0x5140ea8e6c9187 0x7a60f48e4091bb 0x3562494c76313d1) (w 0x1d8c73a497d8ab6 0x26161ac82f48ec7 0x22f246ec5e911b9 0x1f6417a49eb8532))) (q (q (w 0x120c2bf845c9467 0x19740bd86629473 0x2d8c4e9417b8e12 0xfac10e86629477) (w 0x293e6788b2a947b 0x24f2528cc0112c1 0x1b2c7834a55863a 0x1a1a1d5c3ab17e6)) (q (w 0x1acc5384a578d96 0x277416b80989537 0x17c12287d9149a 0x24a4452889d00ca) (w 0x41c01e84dd13d2 0x17ec122c0ab028a 0x275c38e80729253 0x9142ee8929139a)))) (q (q (q (w 0x38a2039c03d0d26 0x2e44b842458bf6 0x38a42ee80730eb2 0xc6c52a8a3b048a) (w 0x2e659a82f480e7 0x2372122c31b12d5 0x271447785e70456 0x1ed451d8a550e5e)) (q (w 0x3194039422b80e6 0x1a5c12240738456 0x1ce0398a3b007a 0x295a115c7ff0a2d) (w 0x8b638e8263045a 0x2642494c3e3163d 0xa740be407380e6 0x20c44018be515fa))) (q (q (w 0x52c3e58005191a 0x71c1b2835b147e 0x179c1d0803b03b6 0x1607d810f0af6) (w 0x332a0bec0811a19 0x2e3214ec10703d6 0x9d432f4803920e 0x17043be4a3f9c26)) (q (w 0x1c6c39d45c18e9e 0x2ac6192856494af 0x3d2256ac71b0e76 0x2b8e36e82d705aa) (w 0xe6c3604af385e2 0x2d7257cc7870f06 0x2be436a87470d82 0x1f64466890f1f72))))) (q (q (q (q (w 0x2284451859d0b26 0x14623a3cb61114a 0x27e419f8f4f1ea2 0x22644488a4d0ffe) (w 0x51c41e433f89ba 0x6dc26e851d0a32 0x2a7c4fc82f105ae 0x166c0b687f70fea)) (q (w 0x164c64d41b783be 0x179c5b08fb90b3a 0x224639e8abe907b 0x20f417886d91e89) (w 0x2c7e7dc88bc907b 0x1ffc5268c530131 0x220a04cc9111216 0x2e82441c6f50e7a))) (q (q (w 0xa8c166490b8da2 0x3b62591c0d30196 0x2e3a595c5150f66 0x24f259ac06b03ce) (w 0x25f42b089c511ba 0x275c35187150e76 0x1b8246ec7031342 0xc944a146e18ea2)) (q (w 0x2da6192893296bb 0x28440a3814110c9 0x7ac595486589ba 0x1cc3d887a51396) (w 0x237646e87a516ba 0x28464d08d5b0185 0x1dd2405c74d1015 0x2842595c6b30baa)))) (q (q (q (w 0x41c3818b5d0e2a 0x39747cf86409423 0x284650888dc96db 0x41c50887a516b9) (w 0x2be44e648dd91ba 0xd943bc873d1106 0x2c62441c70306b2 0x227445b8c9b1f86)) (q (w 0x219404382b50576 0x164476380991106 0x51c26e829d0b3a 0x1cc0f58e6d0282) (w 0x20fc7b540878bce 0x1dd437a8e128133 0x1a8c0438888853b 0x2196192892c810f))) (q (q (w 0x21e4d0808712d5 0x1ca441c39f1179 0x1a8c52b4a1190ae 0x28a65148b690e06) (w 0x21e46e80871422 0x41c432800500e5 0x237404381071452 0xc9442b893c810f)) (q (w 0x144b5485780e6 0xf02508c85700e6 0x1ec442b8a11064a 0x21e4bf88dd010e) (w 0x2b521e0c05f02d5 0x1c0c28a84f50d32 0x23763098857884a 0xf6c3bc835915e5)))))) (q (q (q (q (q (w 0x3ee450b84fd0b22 0x22843ec8a4d119a 0xfec4ef88a5113a 0x1d3446e89cd0d2a) (w 0x1374381807313ae 0x7ac0388cbc9423 0x19dc113833c9453 0x12cc05d86bd0ade)) (q (w 0xe3c30c83b51a1e 0x13dc40581db0702 0x21dc46688b509b2 0x227445089f9149a) (w 0x273434a83fb13be 0x275c4aa871511ba 0x1c0c03984dd0a2a 0x284407d810d0c26))) (q (q (w 0xb5454244d98bd2 0x136626c896a9017 0x157c46ecedb1279 0x284603987031b2a) (w 0x30c52bc55f1b29 0x7647114ad58e06 0x3a1c69f81630d92 0x1d3456a8a110bba)) (q (w 0x136438189d7138a 0x7d43234a118e2e 0x1b843bd4ad58abe 0x2372370c3810ef2) (w 0x17340c683250bba 0x2b8a0c6c073138a 0x23347dc8d7707b6 0x227445087d9157a)))) (q (q (q (w 0x24f244ec367114a 0x226419287ff0be6 0xab47118591142e 0x14642ee8e871a7e) (w 0x255434a83fb113a 0x1d343818073139a 0x242a44ec4dd0e2a 0x164471148a19152)) (q (w 0x23761a58390919b 0x3e7a0c6c18d1139 0x1c5469f889d9152 0x192c1c78b2b1552) (w 0x242e4e287030e9a 0x634485832504b1 0x63626c8a1113ae 0x1c0c0e2825d1ef9))) (q (q (w 0x34fc0b188cc9217 0x3c4c0a285dd172a 0x1d3438184dd03be 0x1cc4b3890b128a) (w 0x58c52b892c82c7 0x3c4a0b1c9670e06 0x1d64192892d0ae6 0x13640b1896900e6)) (q (w 0x21920b1c18d12e2 0x58e0c68163020e 0x2be441e873d1515 0x243c3708fb90516) (w 0x16442ce85930fb2 0x277c5b088a51146 0x179c26e89cd07f6 0x215c4aa80730e06))))) (q (q (q (q (w 0x58c4e280730af6 0x1c1f9817a831b 0x2d4436686b3083a 0x97411a8bb7053a) (w 0x13d434c864d0dc2 0x173421287030a2a 0x77c79c44d9831a 0x6dc50b457380e2)) (q (w 0x5b43fb8a4d157a 0x24f41b3807103be 0x2f45c441b792aa 0x157c0db40bd8d6a) (w 0x58c38184d91b2a 0x348226cc18d00e6 0x2c7c2d988410be2 0xcfc1df88ab142e))) (q (q (w 0xf641ed87cb0f8a 0x1d8c5c181470282 0x1a541fd80710516 0x13744e6893d0dc2) (w 0x1c0c0c580730eb2 0xcfe19286130b9a 0xcfc19281b700e5 0x58e0b1818d09b2)) (q (w 0x25ac0b183250185 0x8341ed801c82c7 0x1f943e5809700d2 0x1e24418859d143a) (w 0xd6c66582c1056a 0xe840a5814906ca 0xec0ed81c717ca 0x15ec2f38d370d7a)))) (q (q (q (w 0x7603989c509ba 0x1a541fd874713bd 0x1cc26e801d139a 0x271400289c50bce) (w 0x58c5d287b100e6 0x761d08788800b 0x1b82002c00512d5 0x144bf40978b9a)) (q (w 0x1b2c5db4005810e 0x132c04f8488810f 0x58e35983e30baa 0x2cfa0c6c20b05dd) (w 0x22743ce41b79006 0xcfe2c48188838f 0x132e076858b09e5 0x287454f8b8d05e1))) (q (q (w 0x13661e1885b10ba 0xb8459284cb06ad 0x16260158c208af7 0x3a4a09dc7030275) (w 0x182473c458b8a86 0x1d1e2a088428b67 0x30b23b1c53b1e21 0x1c0c32547e58e22)) (q (w 0x200e382897c8c97 0x2caa41ec7111479 0x138c74c48418e12 0x215e3908ee49087) (w 0x25a370c7090dc1 0x1c4c73b40978e12 0x22762d68af690cb 0x39fa1a2c0ff0689)))))))) (q (q (q (q (q (q (q (w 0xdd45ab48a38072 0x1618c80049157 0x12466c6951399 0x1b40b640058646) (w 0x1be4188490b83ce 0x144e949698dda 0x290c7be8b0e800b 0x77c0b3497d94ee)) (q (w 0x6de0db83c49423 0x2c9a50bcbd10f11 0x14b442b4a3d88c2 0x1b2c34d83110d1a) (w 0x15ec1318087046a 0x14b655487210c9a 0x33e203ec07d02f1 0x290e32686990d92))) (q (q (w 0x291a52bcb7f1279 0x14b2523c7030e2a 0x1a4c4b54a8b85c2 0x21c587852c95c7) (w 0xb6c38689d70e9a 0x2b8c4e6864d1c86 0x30044b5452d8d1e 0x10dc23a83f295e7)) (q (w 0x2a2e545826295ef 0x2a2c35a85c108b9 0x21c3a687090702 0x293e26e8a4e8b83) (w 0x117430085b90189 0x255452789c50f4e 0x13d428a8d6b0b82 0x1a3c579864d1252)))) (q (q (q (w 0x25fc57189cd0e12 0x1462062c005007a 0x1c941d085fb142e 0x27e434785c189ba) (w 0x275c39788e5143a 0x2b8c4e6864d018a 0x316002803d00e6 0x31250bc4130019)) (q (w 0xf428a84f50a5a 0x19342e040c5800a 0xf43478ae3139a 0x1cbc4728a1d13f2) (w 0x3160028073018a 0x1c345878c1f04c5 0x1bd437387788a5b 0x1b9e170822c8b83))) (q (q (w 0x3b52527c3971e51 0x17ca545c25706b6 0x2be639788f10ffe 0x24f2002c00500e6) (w 0x208c06280050642 0x312002c0c5047a 0x1cea002c005062a 0x10ac30f40738aaa)) (q (w 0x5045058166818b 0x51c28d482389ca 0x23863d888e09417 0x2c7e4e989af138a) (w 0x5ec3b8802d1a65 0xf9c5728073108a 0x1c5c3268005135e 0x12cc04c40738d32))))) (q (q (q (q (w 0x3a5451487891d4e 0x22fc3fa8a1d0bce 0x7ac038816d0ffe 0xce415a8a848133) (w 0xd6413185970ae6 0x1b8453f80bd12aa 0x186c75384b30b22 0x1d3404385e91452)) (q (w 0x3ee404c8b7d13ae 0x1fdc3ff8a9f117e 0x1d644d0807102da 0x7ac34c864d000a) (w 0x2c7c0398d370d7a 0x1a6438b800514fa 0x5ec0168d1280e7 0x1a6c1f38ae50a9e))) (q (q (w 0x1cc4e940998c9a 0x16f42e7845c80e7 0x25fc039896a8ae7 0x13ac54b4073927a) (w 0xebc45446e1823a 0x29fe18f89728f13 0x35fa039c07316c5 0xeac5174b1f8ba6)) (q (w 0x1ce03989d2964f 0x2b940bd802d17d9 0x19342e9869b07ce 0x226c016850a9657) (w 0xb1c54a4b5787e2 0x31a40b642c787aa 0x2d760388697152b 0x1c2c3a688c71429)))) (q (q (q (w 0x2d860a28e3c918f 0x34ec5b4c4e31631 0x2dbe03384b30856 0x2dc60ea8b6100e5) (w 0x319a5bfc35b1919 0x187a5c1c61b0bce 0x8d41314b8f9cc2 0x2dc65b8893c9743)) (q (w 0x2e964c68099130d 0x26225dec20d1f11 0x153c7344bcb8be6 0x2f2e0028bca97a3) (w 0x283428e84951d35 0x2e9228ec6df05ae 0x1c45b88bcb0be6 0x23c43ff814502d2))) (q (q (w 0x257a506c0730e5e 0x23c43ff8a0d0be6 0x26ba506c0730e5e 0x1a6c5724ba5800a) (w 0xfb43324bcb8c9a 0x2f2a5edc70b0d66 0x14744ce82f30412 0x19a40b4807100ca)) (q (w 0x259c4bd81451ef6 0x27e447887d90ffe 0x2dc45d2872f11ca 0x1c2c1634b7180e6) (w 0x24725f6c7b50b8a 0x1ad41d44c1f8132 0xd646a28c1f17da 0x1c4032851d05e2)))))) (q (q (q (q (q (w 0x1ed4334814502d2 0x2f4448c451d9ef6 0x5a4038806b12ea 0x1ed42e2851d028a) (w 0xec41cb82c68a3b 0x245c4a2851b070e 0x59c0e881cb0bf6 0x14745938971028a)) (q (w 0x27e447887d90ffe 0x1c2c39788e5143a 0x2dc45a087b50b8a 0x1cbc47887ff174a) (w 0x1ce49e8a0d00e6 0x147655f85fb1a2d 0x394a48bc7ff15d1 0x6da506c2310e4a))) (q (q (w 0xc8c4e941b78742 0x16446734b4180e6 0x226a5b8c1eb0bce 0x2d025e8c64d042e) (w 0x7545b04bed95f2 0x2fb65a08bed131a 0x307e2e285cd1299 0x1e9c0e288c71ef9)) (q (w 0x3c1428f41c58b8a 0x265c74b85fb0d7a 0x51428b8949038a 0x23943ff89f9143a) (w 0x26244b9872f11e2 0x8c45a0800515f2 0x25ce3848bed00e6 0x2be61ae836b1061)))) (q (q (q (w 0xd861b083711061 0xc6c039869d12e5 0xc42039c93d00e6 0xbc24b9caa905c2) (w 0x360c0984b4185aa 0x2ea428586f709d6 0xf9c3da854f0b8a 0xbd413383c897db)) (q (w 0x15446d04c2186ca 0x2f414e4c2d8f62 0x1c2c2e98800817b 0x1cf46548b929003) (w 0x287464286f50df2 0x2925c9c73d13f2 0x1ad432181a71d3a 0x2552618c5c51a8a))) (q (q (w 0x28b44c84c5981fe 0x238a634c9d318bb 0x2b342854c6b83d6 0x1841fe89ee9903) (w 0x326e51689b0990b 0x29ac24b80391d35 0x3d408181610a3e 0x2da472f4ca58bce)) (q (w 0x21c643888b11c6a 0x30c425384ad0d09 0x7ec56683f10caa 0x144454b8e670ad6) (w 0x1de42e086f70e9e 0x25541c385d3163e 0x22c6392870b0a2a 0x174c3bc86f71ca9))))) (q (q (q (q (w 0x1c2c04c8951070e 0x3fc078831b1162 0x1a12458cc6900e6 0x15ac35e84410872) (w 0x1cf42888a970f06 0x174c2e087790dee 0x14543928c59070e 0x1cbc4728a1d01e2)) (q (w 0x22c42f386130e16 0x144d7807318d2 0x27cc1d482c68883 0x17061c381a71da2) (w 0x17040fd8e550ad5 0x1de437b8511152e 0x255c1c385d3163e 0x14542208a7d1362))) (q (q (w 0x1cc07f80f1000a 0x31a47da844198d2 0x2a5c26d8ef09163 0x27ce2f385150ad6) (w 0x34e45c188710c3d 0x32945ce814702be 0x143ac89f3084a 0x40c07f80f10cd2)) (q (w 0x23c43ff87b5076e 0x29744728a1d13f2 0x57e2f3872f11de 0x3162438c4db0a35) (w 0x1445889af02be 0x274c634844100e6 0x1106230843082bf 0x32121e0c1470781)))) (q (q (q (w 0x138c62548b1828e 0x230c28d8a6b092e 0x396224bc5e70a3e 0x7ec7b787790b82) (w 0x17062e983870f6a 0xc8c0afc15f12fd 0x57c61689c493e7 0x179c6ae8a6a963f)) (q (w 0x29ae0a28a1d13f2 0x113428684131119 0x268434f85550896 0x16c5bb85910962) (w 0x7ac0b5861b0c3e 0x264445a87f501e2 0x51453585e70e06 0x2c7c4f9815f00e6))) (q (q (w 0x57e5d2815f063e 0x323234fc1e71b59 0x22361e483c50736 0x275c4aa81c51389) (w 0x1cc07f815f0e16 0x20020e2c005135e 0x1d342e988c71efa 0x57e0af89d69003)) (q (w 0x23944fc81451ef1 0x15ac54b84db0e5e 0x3c43098515084a 0x274c03981c518b2) (w 0x29ae3648acc93e7 0x395254bc0f11ca9 0x17a44384b1f8ba6 0x27e40a289a1163e))))))) (q (q (q (q (q (q (w 0x27cc078872f11ca 0x274c03981c518b2 0x5aa0e2c005135e 0x20044aa49e393c6) (w 0x1832400c7a501fe 0x57a4f9c45708b2 0x2e940e280731002 0x57e37d892880e7)) (q (w 0xe42039c07312fd 0x52c48441c5869a 0x1cc49e414b8f8a 0xe4600b82ee80e7) (w 0x13667dc888309b1 0xbc44f586d907b9 0x239443187d9143a 0x34397803511e2))) (q (q (w 0xc844e989d712d6 0x464078895506ce 0x38fa1eec123024a 0x200611c8311072e) (w 0x18fa1eec3dd00e5 0x1a342588acd095a 0x5e402d804b086a 0xf5c39281510472)) (q (w 0x281a441c5530a16 0x21e44414b1f8056 0x343978af311de 0x7d41908b1f13a6) (w 0x1bec285842512aa 0x171428684e909d6 0x25aa5b4c70b0aa6 0x7240ff88f517d2)))) (q (q (q (w 0x2ddc4418ac496ef 0x1cbc57988ef10f2 0x13ac19084e90a16 0x274c21285530df6) (w 0x17142a9850d16d2 0xf7403989c50e16 0x164257845c9107 0xf84562c2390d1a)) (q (w 0x252c00680790826 0x1b341c04b698e4a 0x2b3474482390d1a 0x1c2c5eb804b0caa) (w 0x7d40bc800d0e4a 0x1bec37b8d1316d2 0x2da66c584e909d6 0x3bac0128ab51295))) (q (q (w 0x2da668985c516d2 0x34775851d134d 0x28744fc813d02a2 0x1cbc4728b690a3b) (w 0x29146c584eb0b8a 0xf7403980051106 0x229c0a882be96d3 0x2da44ab89a303ea)) (q (w 0xafe44183dd00e6 0x1bfc39288010019 0x23c4431836709d6 0x2ddc0bc48018e5e) (w 0x2004775802514a2 0x1cbc472851d0642 0x13ac68985c500e6 0x54456240259b16))))) (q (q (q (q (w 0x229c20983e100f2 0x13a415f80251346 0x1c946c58d130df6 0x144418a4507ba) (w 0x174c698402580e6 0xafc47d8950857f 0x944e389cb133a 0x141ee8883148a)) (q (w 0xc744c9402580e6 0x1cc012823e857f 0x2bc064402592fe 0x11d4252845c87bb) (w 0x1cc19280248a3b 0x20062fd8b92804b 0x1422441c7210f11 0x23ee38585bd09d2))) (q (q (w 0x24f41a2831b15c5 0x26446958955139a 0x2a7c4fc8838948b 0x355441cc7f70fea) (w 0x59a528c14501fe 0x2b1607f88399072 0x27aa5b4c6db0a31 0x3fc6a580ff028e)) (q (w 0x2e0e39888f10fb2 0x1c021abc18506ad 0x2e40b64b9389d2 0x2e761b380ff0173) (w 0x2e9638585d31b05 0x14225a1cb430865 0x17ec5284bd78dee 0x199479f851094a3)))) (q (q (q (w 0x30c60ee8dac985b 0x95262cc5571855 0x31a67008b310c02 0x374c51885290389) (w 0x1c2c2e28a7709d2 0x1dc1ee41c58aa6 0x134c08c82cb001a 0x14342c4837b17e6)) (q (w 0x2e947508ba91aa2 0x1d3c27488fb0ef2 0x191c6ee870b08ba 0x4662a985c50402) (w 0xf762a982011cb9 0x37545028a3111b9 0x397431e81f5094a 0x25fa294c6070aa6))) (q (q (w 0xe1c1c1895514a2 0x4f4150458986b2 0xa860b681690392 0x3c407f85c112a9) (w 0x23c43ff83a90542 0x351435a897f0e62 0x26840388af30df2 0x1c2c3bc86f71752)) (q (w 0xa8649e896b0b8a 0x1b3411b84190d19 0x162418982a0846f 0xf74150c93d13ae) (w 0x38844d043dd8b8a 0x1706261863c8b13 0x14a422e4a518a9e 0x37409841c5838a)))))) (q (q (q (q (q (w 0x2e9634e822c8a53 0x29465d48a5115cd 0x93a642c6f71bfd 0x2382652cbe9123a) (w 0x1c2c6cb4ca98dda 0x23ea65ec5510b8a 0x2fde385874f17ee 0x35143bc86551909)) (q (w 0x37fa32ac5c50e16 0x1c2c5668b311bb6 0x210422e4c858b8a 0x1de432a8ca89997) (w 0x19562a885c50e16 0x1f9a466c8cd1341 0x1b7c73a46078c0e 0x12d42d286208fcf))) (q (q (w 0x33c615a83c69953 0x138c3a289df0a45 0x33ce07e8d388a47 0x14340bc84eb1a19) (w 0x7a2683c5571dd6 0x2e4c05d4cf399e6 0x1d34385872105b6 0x33c61cf8cf09a17)) (q (w 0x2522686c1cf19cd 0x29744254d0f839e 0x7f41634d1791de 0xb1e402844483fb) (w 0x20164bf87e512a9 0xeac4bf831d1489 0x29164c889d70706 0x37b2456c7211159)))) (q (q (q (w 0x348639788ef14ba 0x1d343bc88830ae5 0x16446908d0f0e16 0x1c2c3a687790ba6) (w 0x1f12522c9d7148a 0x42407c86df1d66 0x2a14105829905de 0x2fcc608828b10fe)) (q (w 0x3a9c1c3835912aa 0x23c43ec8c330bce 0x29742f3861f1cc2 0x23944fc8a1d11de) (w 0xe0c4b5897f0e5e 0x75418e892a81f3 0x291407c8387039e 0x42626d8eb081f3))) (q (q (w 0x142207cc0f91321 0x3a1414cc3e70aae 0x1e1c1cb81fd1246 0x16443bc86f70e7a) (w 0x287452e861b0c3e 0x1cbc38588e511de 0x15ac61d8b5c83fb 0x30ee49e87291342)) (q (w 0x30ec2128145092d 0x3a9c2c887790dee 0x287452e861b0c3e 0x239447787ff13f2) (w 0x1c2c28a872f11e2 0x179c0fe893d0bce 0x3e652280f912d6 0x1de20fec31d1755))))) (q (q (q (q (w 0x3e2522c70b17ae 0x268207cc99103fa 0xe6454284b30532 0x1c8405d856f09d2) (w 0xf1430f8ea7072e 0xad415d886314ba 0x1cbc55688f111de 0xd6407c870b0a2a)) (q (w 0x2b8c4e641fd92d6 0x29d438e873317af 0x117445c83971152 0x16f42e7861b166e) (w 0xd6407c81fd0b22 0x3ae20fec9d70bd2 0x2ec2b7877f091a 0x187c75383970e42))) (q (q (w 0x29744718b830c36 0x23bc57182b513f2 0x1cbc4e68aad11ca 0x14543ac897f00e6) (w 0x22e649e896b000a 0x342c274864f0a21 0x1c8455480bb05f6 0x14544638a151172)) (q (w 0x275c0ed81fd0e16 0x22a205dc0f906b2 0x2cdc22e83970e42 0x2ec2c885bd0b9e) (w 0x3e41ac89d703b6 0x148c25f40bb8bd2 0x3dac730886b107e 0x29741e2861f1d4e)))) (q (q (q (w 0xb0443189f9143a 0x23c447288ef0576 0x7f62f3872f155a 0x2ec0ed896b06b2) (w 0x345c39940bb81f2 0x275c3a687790b22 0x35b44e644bf8e16 0x12fc3478ae315e6)) (q (w 0x1de435985bd08ba 0x1c2c4eb874d14e2 0x239450e8890897f 0x186c2c887790e66) (w 0x2ec25f85e70e16 0x3e439988ef14ba 0x1342291c0f903b6 0x213452281fd0ba6))) (q (q (w 0x11720fec3e70aae 0x14b43a78bb70d9a 0x24f40398b710ef2 0x2f2c140892903fa) (w 0xf9c385864d0cba 0x25543f28b2a83fb 0x27340fe81c903ca 0x148c3478ae315e6)) (q (w 0x2ec07c896b097e 0x3e63858c268177 0x23d205dc0bb1389 0x302c69d41fd839a) (w 0x210c75c44bf96de 0x24240a4814a89a3 0x52e75b85b48293 0x115424b8cf31895))))))))) (q (q (q (q (q (q (q (q (w 0x3a9c30f8e61097e 0x125e2f381e11822 0x155c28681091a0d 0x319c24b893c8213) (w 0x12fe0328d38892f 0x2ba2291c0651815 0x27e45c7464f80ca 0x297447287e5943a)) (q (w 0xaec1e4486b91de 0x3bac0bd436b86d6 0x1ca0bdc3e71b92 0xe444f548918626) (w 0x1b7c27283610f8a 0x277c42c8225007e 0x27e447887d9176a 0x1b1201fc73311ca))) (q (q (w 0x1b5c1d887830536 0x3e24106814886c3 0xd8428c83fd0856 0x27e44788829007e) (w 0x319c39988e5143a 0xfe4c880ab0eb2 0x3426d8079058d 0x3bac6fd82c78a12)) (q (w 0xfc4d083e70aae 0x21fc41f881d11aa 0x1d64633886b106e 0x164447289f90e16) (w 0x187c258861b0b2e 0xfe39988ef14ba 0xfa1b0c7eb0889 0x1a6c226403f8bd2)))) (q (q (q (w 0x1ffc3ac84968723 0x239450e89f911e2 0xfc39988ef14ba 0x1e0418e87ba807f) (w 0x273444887290c26 0x1ca43c087bb13be 0x31944358eb909c6 0x23bc52e861f0c36)) (q (w 0x184c05d896b007e 0x23944fc8759000a 0x7cc68343b18e66 0x25544d084530246) (w 0x146c1d8813d0e16 0x21ac3dd8eb909c6 0x187c2c88c650f02 0x1ca400287590c36))) (q (q (w 0x23bc52e88e513f2 0x2ec4b5803f0e66 0x142a01fc5e90c26 0x17a475341f38246) (w 0x1ccc4778a5d007e 0x19743b8817a807f 0x2bcc4e683e70c9a 0x22441d8c68f0e16)) (q (w 0xfc3498991139a 0xfe30980bb12d6 0xfec26d849f0861 0x22444e643fd93be) (w 0x255403885d307fa 0x319c24b893d0bce 0x1ffc385875912d6 0x239450e89f911e2))))) (q (q (q (q (w 0x1ccc4778a5d10f2 0x1454394823f0ad6 0x264430980bb084a 0x174c091810887fb) (w 0x1c2c4d081cf12aa 0x1ccc47289f90392 0x2ec3ac8c670bce 0x2eac1fe803f0c26)) (q (w 0x7544984109807e 0x2b8c1d88baa87fb 0xfc08486130176 0x19c411286c6807f) (w 0x277c1fd8bb50db6 0x2132084c8c913f2 0x1a40848f89041a 0x208446d81490002))) (q (q (w 0x1e044b5883f10fe 0x12cc3dd85e913f2 0x1ca44258b4b0b2e 0x23c441483b70c26) (w 0x23bc52e8ca911ca 0xfc30980bb0e66 0x177c2cb861a8213 0x42608489a088a7)) (q (w 0x16442588eeb058d 0x23944fc861b0c3e 0x155c1f388ef14ba 0xad445e42c79bf6) (w 0xd41b388f51842 0x142c006897f01e2 0x155c1f38eeb1b92 0x17a416344979bf6)))) (q (q (q (w 0x1ccc3858109058f 0x2c411c80588213 0x27c006845d00ee 0x48c47f8a070136) (w 0x193438e813d03e2 0x277c28d83f5139a 0x248c2b784e30a32 0x3a9c25c84b31d72)) (q (w 0x143ac861b0c3e 0x297447289f90e16 0x174c4d0874d11de 0x42439985e912aa) (w 0x1ca401f83b70f76 0x1c2c16386130176 0x148c69d40b18e66 0x26844b5893d0966))) (q (q (w 0x23944fc88f10ffe 0x2974753861f08a6 0x3a6a084c73311de 0x3cc24680390806) (w 0x1ffc5b0877f1d4a 0x114c47289f911e2 0x24f429188ef14ba 0x187c47887ff12d6)) (q (w 0x1ccc4778a5d1d4e 0xfc0588109084a 0x12343bf41098bd2 0x143ac893d09a2) (w 0x27e475381090162 0x297430f861b11ca 0x2c62f4873311de 0x2c2084c3e71dd1)))))) (q (q (q (q (q (w 0xec2058c03f03b6 0x2c430980bb15c6 0x1c0417b8e54858f 0x19746b5877115ce) (w 0x1c745e580731252 0x27341f3874d0c9a 0xb1c5718af30f76 0x184c05d87290e16)) (q (w 0x2c4347803f076e 0x1132058c321007f 0xf9c2ab80890d4e 0x10bc00a83de858f) (w 0x5c10742f78866 0x40c07a87cc8763 0x127e058893c88a7 0x210c3bf84011d71))) (q (q (w 0x1cc447289f9068a 0x297430f861b1d4e 0x143ac873111de 0x1cc4e6897f093e) (w 0xefc44240b18162 0x2c62f480b08973 0xfa268c3131321 0x2b92058c0b1062a)) (q (w 0x754058456f8d4e 0x285c22440b1893e 0x155c0448dfb07ce 0x199c380449f97a2) (w 0x1c74116837f05ba 0x57c62c422d8e9a 0x23ec22484a108ba 0x1c2c2ab8089058e)))) (q (q (q (w 0x1a3c2c4893d07ce 0x1df407889848113 0x57e37a870b1d46 0x146a06fc0df0261) (w 0xb7672a84db0f66 0x3b12333c31b007d 0x308417a82d7028e 0xd9c07f82f102ce)) (q (w 0x23c43ec87ff10c6 0x4ac75142d78e5e 0x15bc16b89550ba6 0x25fc11e800f042e) (w 0x7ac2c483e7062a 0x2c404486671322 0x219c0b646c5807e 0x1ffc1b380ff05ae))) (q (q (w 0xb5e39788f10fb2 0xb4c37f8a9705e5 0x136c09e8f788fd7 0x1c8455487011f92) (w 0xc42410c70b0e9a 0x212e37886f718e2 0x395442cc0f10be5 0x1fac0f5870b1096)) (q (w 0x59c07882dc9097 0x20843dd884b027a 0x15bc10482510fd6 0x1ffc43186130e52) (w 0x23944fc88f10fb2 0xb5c4aa85d30e5e 0x25fc333899103d6 0x14540448589062a))))) (q (q (q (q (w 0x2c435a803f047a 0xc44527825284a3 0x3409e805b045e 0x3c408e816702da) (w 0x1bbc37e86511d46 0x94439788f10ffe 0x8f416b89550ba6 0x199c4c881eb0d8a)) (q (w 0x2241f3831512fe 0xfc05885890d1e 0x1984104815e845f 0x25542e9822f0cba) (w 0x199c4c881eb05ae 0x25fc39788f10fb2 0x162404483e7062a 0x1a3c01f823d0e16))) (q (q (w 0x85403940898162 0x1ca058cbcb093e 0x22418a815f8642 0xfec5b9403f807e) (w 0x7ce2ab81f28113 0x2afc2fd86d713bd 0x271210aca1d13f2 0x136c6ff422f807e)) (q (w 0x177421789df07ae 0x154c32386410962 0x8061fd85c50402 0x24f2128c88318d1) (w 0x23bc4fc88790402 0x2bcc4d0873311ca 0xa8612882a08403 0x712100c20102ba)))) (q (q (q (w 0x380453b88c70d66 0x264216bc5c50e16 0x80611789cd0402 0x80416ec7b51321) (w 0x8544eb4201845e 0x23941db82d7042b 0x2bcc4d0893d0e66 0x1ffc793896a893f)) (q (w 0x80424f873311e2 0x127e4d08af3045e 0x37e2328cd3910d9 0x8544724667824a) (w 0x26843d38af30e66 0x806100822f093e 0x87a10ac1231ac1 0xf5c5ee40298052))) (q (q (w 0x80610089cc893f 0x342362c8591a81 0x12c22146fd8956 0xf7408c47eb889a) (w 0x264449e87b504a2 0x94416b89308233 0x574150899085af 0x255208cc2dd0232)) (q (w 0x11740f98e5d16ee 0x142a7893d1506 0xf9c47d8d4115c6 0x1dd435981190a9e) (w 0x8045d486f70e16 0x2b8c7c0822f0b8a 0x4642e28d4101e2 0x2e32150c201045e))))))) (q (q (q (q (q (q (w 0x125c17884d9077a 0x218c3ec8a1d0bba 0x2ddc47888e50c7e 0x1cb401a8e1f06ce) (w 0x3bac0f9800d12aa 0x153c49e8a8313ae 0x3c45d484eb07ce 0x23ec57180051a82)) (q (w 0x4642e2854f07ce 0x46415087a71f02 0x8bc2e28d4101e2 0x27341008ae312d6) (w 0x8061b38e3e8233 0x39c2150c0190861 0x7e47ad43bd89ca 0x265c197894287bb))) (q (q (w 0xfc139822f05ae 0x29dc3d381c484e7 0x1ad435985c50e16 0x1c840e341c59c02) (w 0x1d3470087a70d66 0x275c70086b51552 0xc8408c41c7845e 0x28b44e5432f927a)) (q (w 0x46418d8990892f 0x136616a8a8a8233 0xcbc08c8a2d038d 0x5140e5816a8233) (w 0xcbe1cf83c2838f 0x25f21cfc23708b9 0x3a92272c9710f4e 0x42c01248219402)))) (q (q (q (w 0x42e01f80bb0232 0x212e3be865b05fd 0xfc08583131319 0x219e0e58b5c90b3) (w 0x24e2085c3170215 0x23c43ff810b1e4e 0x259c34b88590e66 0x9ca085c03f133a)) (q (w 0x1cc012815d0f02 0xfc08c898d064e 0x57e0af811884e7 0x24e424b870b0459) (w 0x9cc0af846d0656 0xfc085869d0cd6 0xb5a085c1190c9a 0x1cc012815d0522))) (q (q (w 0x1df20afc119007e 0x8dc58780bf0cb6 0xfb41f8800d08ba 0x1bdc37f84eb09d2) (w 0x28c41948d130de2 0x1c2c3ac8553024e 0x2fe17285c50c9a 0x1ccc47887ff038d)) (q (w 0x32116c69700e2 0x8b44af4273873e 0x171407c83831c2a 0xb9408c80bf0182) (w 0x1992060c10b02be 0xb74060422d87e2 0xc4c4af40c18216 0xb5e0a281688523))))) (q (q (q (q (w 0x1acc35a827304c5 0x1dec37687510e9e 0x9ce32683831512 0x24c44a48071038d) (w 0x1ccc47887ff04e6 0x2522139c2910d2e 0x1ed44af893110ce 0x47c097812d04e6)) (q (w 0x2fc2e280c101e2 0x2fe08c810b02be 0x3422e82370a59 0x47c09786b30d6a) (w 0x3e43bd86ed0e9e 0x261c3da83831512 0x464326815f017e 0x9205fc10b0b8a))) (q (q (w 0x46401f8073038a 0x3411b8b0e8183 0x13a41f88acd1096 0x1bc437b86ff09d6) (w 0x154c0938a311a26 0x3e62e2864d0e16 0x57e4968a2d09c9 0xedc06080f91279)) (q (w 0x208405f81190216 0x1ccc47887ff02be 0x3e42e2870b15e6 0x2fc1db80c10232) (w 0x87411640bf8216 0x3043d4825081f3 0x42c08c803f004a 0x2ea01fc0bf062a)))) (q (q (q (w 0x1cc04c817b0ee2 0x193438583e70cba 0xfc08c869b0162 0x387c20984428133) (w 0x350447d811f001a 0x87411785c50a9e 0x2f2c1f3869b0132 0x1f5a01fc119007e)) (q (w 0x245204cc36703ca 0x1b42058c1e503da 0x14e415586830952 0x1e743cf86f712d2) (w 0x55473240bb8e42 0x18142a1852e817f 0x42e474872c8183 0x14ba08cc7a71c45))) (q (q (w 0x33ea0afc4e70a76 0x1ec4401417b91d2 0x8b657584fa838b 0x33ea117c10702cd) (w 0x199c28442378d5a 0x11ac35842518a16 0x33942478b6884e7 0x4346af8bf48523)) (q (w 0xca63d38c1485bb 0x3941a681990305 0x134a195cd630333 0x2ea41c1c45908b6) (w 0x26ea1cfc4e90b72 0x1c9c2994497800a 0x13b455c86410656 0x13962dc874f092e)))))) (q (q (q (q (q (w 0x60c298800b083d 0x3c6a0ccc34d0332 0x6660cc87790dc6 0x116422d81ff09a5) (w 0x7fe2dc86410c7a 0x37d2296c30b0d0d 0x116c0cc87230656 0x13b42dc86410e9e)) (q (w 0x7e426941999572 0x116422d81990657 0x6662dc863d0c82 0x262a269c36711ed) (w 0x65a32dc989007e 0x362c4bc858f06fe 0x16e43a7803f09d2 0x1d3c5408779135e))) (q (q (w 0x13940cc85b90c82 0x354406f858e8333 0x26bc38584e91b16 0xe0c0fc819905ca) (w 0x190431e874f03fe 0x65a06fc4e50b72 0x13a46c5858f069a 0x1de44d785b90e9e)) (q (w 0x19043a780df14fa 0x26ba06fc4e50b72 0x18f406f84cf073e 0x10ca06fc4e50b72) (w 0x1ffc43c816b1976 0x1f320cbc8f111de 0x66622a813f0286 0x246a0ffc03f135d)))) (q (q (q (w 0x25721c1c1d303a2 0x72c54a80710636 0xc421cfc975128e 0x36f40c144e580ae) (w 0x98a341c74f0ccf 0x2a523ebc3a918fe 0xe146b1484b80d6 0x3ac29c841f0fae)) (q (w 0x1a0c00580e50302 0x2ae42dc845b03f6 0x150c276874f0e4e 0x1a0e3da85ff01be) (w 0x60407587d7083d 0x30f2075c45b0016 0xea40758183069a 0x1d3c393852700de))) (q (q (w 0x1ed455c80df0a86 0x199a037c5ff0b72 0x1d3c037853902ae 0x16e427687271572) (w 0x1d3c6c287b50bfe 0x1be34185b90f6a 0x26ea075c6930689 0x140ff406f80de)) (q (w 0xedc5b189b08303 0x274a1a2c0050307 0x140ff834d863e 0xfc4c0406f80de) (w 0xd120ffc97714fe 0x258c49a8c1f01d6 0x26b41db81ff0636 0x3ac0c1434580e6))))) (q (q (q (q (w 0xd143bc8387129a 0xedc03981ff135a 0xc6c4b189350e12 0x15444e940eb8f6a) (w 0x17143ba8b311cba 0x1c2418980eb007e 0x1aaa075c7b500de 0xc6c3b680bd063e)) (q (w 0x1ed418986f50dca 0x2f637b85c51752 0xfc05e865513a5 0x26bc3da831300e6) (w 0xc4c01240bd81d6 0x1b44f783fb139e 0x18ac2a782551346 0x51410189250392))) (q (q (w 0xfc309887b127e 0x129c7764025863e 0x1ed45288bed0986 0x3ae22b870b0b8a) (w 0x268c03683fb13dd 0x1cc64289cf01d6 0x24fc03787b50626 0x21ec012803f063e)) (q (w 0xc7c49f8925028a 0x2f410181c9007e 0x10242974025935e 0x2f741c28028817b) (w 0xf8c35984890ef6 0x1702014c7b50992 0x180c64240eb8c06 0x139c29d87631922)))) (q (q (q (w 0x26bc3da806f1376 0x11e422e4025804a 0x1cc44e941838942 0xd1624b802483ff) (w 0x9fe32f827f1c25 0x2f630185430179 0x33547668cc50019 0x180c2a184c30812)) (q (w 0x1acc037845c8753 0x9c05245279ede 0x14e468081a30342 0x180c32184c70942) (w 0x1ad437b87510a4e 0x3dbc0fd87790d66 0x1c9c03787b5070e 0x2452052c709068a))) (q (q (w 0x1ffc6a581d11aaa 0x4f449e873111e2 0x1de437b85278a72 0x2e8434645b98e4e) (w 0x37e429345c18c9a 0xbd41eb82090066 0x23c447387d9157a 0x29c2e086ab0e62)) (q (w 0x16e41ac837b070a 0x131c25284a10122 0x1c9c3da864315e6 0x13d409a834d063e) (w 0x1c2418980a504b2 0x180c22b80250636 0x24744b040a7868a 0xdee54a8135970a)))))))) (q (q (q (q (q (q (q (w 0x7241018af3127a 0x29412c834d014e 0x29e012831b0626 0xbd455e8209093d) (w 0x239c3bd87d906b2 0x11746db86b311e2 0x6ba24fc92d1266 0x2c1447883d70fb2)) (q (w 0xe1414e868f0e62 0x2cc4384877b06b2 0x1ed40538259093e 0xc4c052834d00de) (w 0xe7a053c0250636 0x24bc4ae89750d2e 0x29412c80a7035f 0x9418d8313069a))) (q (q (w 0x9640d7834c814b 0xc6c18980a50b9a 0xb2c48a40a7804a 0xc4417081cb03a2) (w 0xacc54a824d0442 0x23641ac83d51402 0x239c52684fb0dbe 0x83a0d7c7350e62)) (q (w 0x21fc46c881706e2 0xf6c1ec86df09be 0x2d9c52684ff09f6 0x2584245873111ce) (w 0x252a126c45d128a 0x1ffc0b480710396 0xa763988d4b11e2 0x1bf429c4371827a)))) (q (q (q (w 0xf2c22e8603098e 0x136c54a837b00b6 0x1cc44738a4d09f6 0x1ed43938371035e) (w 0x1bc2e480a7049a 0x173412c8591068a 0xd3418d8313014a 0x122c19e41af804a)) (q (w 0x72c0a18fd308ba 0x13ec06d84df035e 0xa744738a4d09fe 0x1bc309824d0e62) (w 0x9642e48591069a 0xc6c18980a50b9a 0xdea053c0a7004a 0x24f405381c90406))) (q (q (w 0x2942e6825915e6 0x941a6831b0626 0xa62e48028814b 0x164409e84db1729) (w 0x150c07582a9017a 0xc4c12c802908ba 0x1c9c18d806f0f6a 0x72401280a5068a)) (q (w 0x180c684402583f6 0x1ac77c40298a86 0x2eec014845c814f 0x150c03787b5004a) (w 0xc7449e8345014a 0x14bc37d868c804b 0x1c7c693406f8e46 0x36e250845c814b))))) (q (q (q (q (w 0x37a075c6031b1d 0x1c7c06041af8bfe 0x9363768c088183 0xa60148b010551) (w 0x14c429a85850c1d 0x197c10986e6853b 0x1b2420a8e0e868b 0x33644088518869b)) (q (w 0x5ac008816686e3 0xaec1b68824870b 0x3144417439f83d6 0x22bc4c143cb989e) (w 0x1c7c3028f82893f 0x1df43a687ba8a4f 0xdcc0c645858ef6 0x1cf46118532831b))) (q (q (w 0x36622dcc6ed0dee 0x2f1a333c6eb0dfe 0x13fc27d8037002a 0x350a341c16702da) (w 0x3ba355c713025a 0x3be27782e302ae 0x262a373c3e315e5 0x216a32dc65b007a)) (q (w 0xd9c01d46fd994e 0x1dd634c86628e6b 0x7342f485a7166d 0x1f5e0f388968f6b) (w 0x204627185f113bd 0x82436c82370cc1 0x8de1b482f505e2 0x2a7c4fc8a251ce9)))) (q (q (q (w 0x3fc50887f70fea 0x21661b48e5a904b 0x1e12433c60b1839 0x18a435c73f1792) (w 0x11bc769406388d2 0x29630280a490f7 0x1992448c3ed0d75 0x172c6e148a98d66)) (q (w 0x3ee07d8f769173 0x57a463c6930e61 0x177464348db883e 0x23d6250841e91d3) (w 0x13ea484c5c31771 0x28ac66c49159782 0x25862c88d3c928b 0x23624b3c7bd0f35))) (q (q (w 0x2c223adc6d90eb6 0x1cbc4738a4d13f6 0x26162e3850a92fb 0x2ec24e7c605179d) (w 0x1a645a886870fbe 0x34a500c7170e0a 0x28461f9848108ea 0x236e22d85ff11b5)) (q (w 0x285e2d68bc11581 0x1aaa512c1e71c81 0x17c450546ab8b8e 0x3d42d887cb09c6) (w 0x2204081810701fe 0x12a41d7879e8b63 0x17c63d78605083e 0x14ba505c3691b8d)))))) (q (q (q (q (q (w 0x1d82515c7190a8a 0x398c2224a318b32 0x1e9429b4a458a5e 0xb6c3868e6e949f) (w 0x3dc08287ca8e1b 0x1a1415586d294a3 0x14fc13c4a718d12 0x29f60388efe94ef)) (q (w 0x291253fc7130a11 0x1ffc52e816b00b6 0x14d447888ef027a 0x1a8c3828b0c948b) (w 0x2a0e2aa85089503 0x2f8a544c27d1765 0x1b645644a8b84ea 0x1f463e888f0952f))) (q (q (w 0x14662718f5d0a31 0x261255cc5e90c2d 0x17fc6d249858aa6 0x1c042c6845c957f) (w 0x3122560c64d082a 0x193410e80f91bbe 0xbe4570866495c7 0x3874275835295c3)) (q (w 0x2b9e3a98b9295cb 0x2c3206fc7a701bd 0x8c2234ad995b2 0x19741408479043e) (w 0x36dc4994447961a 0x496092850e95d7 0x1f0a580c0770019 0x7b444b4b0581ea)))) (q (q (q (w 0x2a7c4fd82bc83db 0xb040eb83c8857b 0xb761ba82dc912f 0x14342858dab0a25) (w 0x168c31045138e16 0x1c44f14b09896a 0x2cae0ef8b9c93c7 0x2e25a5c3e71bf1)) (q (w 0x22da5b0c1eb06d2 0x2d2c5694b67857a 0x17942598b9e9697 0xc40168a7696d3) (w 0x12b4297402d89ce 0x14c253bc7230d0a 0x65a5b7c4a9095a 0x10545aa4b7180e2))) (q (q (w 0x16dc6b34b558e46 0x33225b9c4e70bfe 0x9ac5564b778e26 0x19344604b8384e2) (w 0x3fc1ba82f4971f 0x2dde2758b769727 0xb0a438c8711751 0x1f2c41d814700ba)) (q (w 0xf14147883104b6 0x1a5c795405d8792 0x2e765618178972b 0x211e0cf8847034d) (w 0xf221efc46107bd 0x37d20f1c36f03c6 0x27ec11b4b9f8bfe 0x239c1eb8ba18fb2))))) (q (q (q (q (w 0x1cbc559868f11e2 0x19343ba4bab807a 0x2e8447347758e0a 0xfa40924ba191e2) (w 0xfa6091895a824b 0x26125d9c5bf0a19 0x47c28649858246 0x11c25dac71309d6)) (q (w 0x33da238c6d90dbe 0x108a5dcc64d1d92 0xe4600380810722 0xf1a5ddc1d71b3d) (w 0x22ec3104bc79fbe 0x20c245dc59f05a2 0x176a5e4ccf1195a 0x14c25e8c45708b6))) (q (q (w 0x397431e816f0942 0xf9c540416f8c06 0x1bc4377870514de 0x11642e58d7094df) (w 0x2f8e090817897bb 0x28d2157c2af0169 0x1c0984a358742 0x2fb663787768263)) (q (w 0x2bea5fac1f90c8d 0x6fc66c4afb83a6 0x7845ae4c099a92 0x33b46f0841e9817) (w 0x307e3938d90982b 0x1f12157c4af055d 0x3462611c06700c2 0xfe419e4c278e4e)))) (q (q (q (w 0x28144fb4c3b87fe 0x312625284a1187b 0x1c6429f84e70a5d 0xf9c37d8a809897) (w 0x175a62cc55515a6 0x11dc22d84a11896 0x762f7801c98cb 0x223a3c4c71f0f11)) (q (w 0x110a447c7a90e3e 0x14f46d983e7197e 0x31a63d487888887 0xc3637f830d0a71) (w 0x193434d82ab0d11 0x1b3c3698723081e 0xca630283288d9f 0x31be1f280a10911))) (q (q (w 0x28743ae81b519b1 0x239c472833b13f6 0x1cfc3958bcd1786 0xcee20d8d7a836b) (w 0x14cc1fa85dd15fd 0x178c54245338a6a 0x2ad60918ab498e3 0x364a507c12b141d)) (q (w 0x1172577cda715de 0x7840da4c7f8b86 0x7862f78d9c836b 0x297430d81eb0369) (w 0x4c20dac72b11de 0x3c242c741318016 0x9a41e3458f8a12 0x10cc1ef8430990f))))))) (q (q (w 0x32463878c6c87bf 0x31b2653c7531b5d 0x122265dc70f07e2 0x1c1c5414cc9859e) (w 0x12ee3a684ba9507 0x14fc6a98aef1961 0x7e431f4ce589ce 0x33ae2598cea99e7)) (w 0x1b4a67bccff1a79 0x4845ee4d07855a 0x5eec1f50012 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,16979255381),(13,126033652911562739270451205),(14,1720444884026662977),(15,544758906216522944908151144581),(18,16980385985),(20,693323801554271511112816205844),(22,1121514519010779269),(29,572010483352567861),(30,66527433515093),(31,139102516093015),(39,13825794191),(46,3568500362472524113080327141714204949563457540),(49,12101532537847171063878),(55,71939609662750368669941926),(57,1139537711398584407),(58,138551418126388),(62,65287897906426778783719557),(67,140203303690415),(68,812120101642940573180854870041),(69,38551993393280761245843148327401603204),(72,900812294652559497),(73,105564995911824),(74,9887819639268466335748),(75,1153060607928680605),(76,29318849481636657039179805),(82,1148557009174143191),(83,1261030437330010129),(85,1581108),(88,702640713217089569),(91,9335070436322008604836),(92,18135842811238431282331656),(93,9445881505704490549398),(94,9076811512392852299977),(95,1040449725517078681),(96,9408852905719624179910),(97,98966247743509),(98,106389051217816168939388937),(109,119860794851527),(111,9408979012007554146520),(112,1121523314164293729),(115,130306960736462),(117,77379554463065167384281233),(119,118207835963539),(124,9003074081741430235269),(125,1787975784867209222),(132,990909029500002452),(133,25569468520),(136,15717068780756244143063044),(140,631425893818105604367531368622),(146,73752444949314405024342149),(148,99516339626118),(152,810733705035423879),(154,7379454317793766481929),(157,1148557009912176828),(164,14648255077280830267396),(165,37480131907821365579317276),(173,117657945956485),(175,9076811516241478590662),(177,1139523419156750481),(183,77379554481080116186833049),(189,13909408048607880814645),(190,110511187443849),(191,9224371956933029240979),(192,16979533911),(193,130306759336135),(198,11363757328498919055401),(199,130857387614409),(202,703187724824897537175839735820),(203,513186687580872898765867060572174262935560),(204,3320765255821773955076),(206,66800826099900788803485832),(212,9445872513898734067886),(215,9445872500154771898583),(218,2576175541247426891920736891863065),(219,38386863053417298377572372),(222,1153061709118423212),(225,10551960982613844467731),(226,1139547611433017545),(227,1261055726365909000),(236,139103322218702),(240,1585336894333091865),(241,11806479192864883712017),(244,10330613552982870097937),(246,11806353092076122742801),(247,141304358510688),(249,8117526769666905841817),(254,4464580475936643088413),(255,25234964584),(256,1441187619047645213),(266,8117540287063797244057),(277,1950106470964240409),(278,102770058275970783923052564),(279,10330559516384881221654),(283,940927525705171359821822599188),(287,1253440),(288,98967322140813),(289,73753182877616450571665549),(290,1581096),(291,11843025890646184722440),(294,1130522268155822230),(296,4949482413968126031509614492975257),(298,140204712902849),(300,810733705034899477),(301,216057927548972),(306,75564874335436931207626906),(313,200118431686700),(316,9187451443338951557268),(319,73753182904654541010305165),(324,71333560125763489279221905),(328,886468435123296013549608493126),(331,126035128804232467466305562),(332,9003002017000365564057),(334,628947897159993720095716720790),(335,83568588398613),(336,99135754459968181027012613),(339,4543769842966944693432111093366920),(340,1013428127551529110),(343,16040190086),(347,141304358772860),(348,175926222905361),(350,15385147558008749203492),(351,136349710483520),(354,59243416400319521383055493),(355,959381083329470617),(357,106115355779217),(359,123159329702032),(360,14021056788617746849869),(363,1261055726097432584),(364,732948758678933967724783665156),(366,4612068869479248314397),(367,7748447747163028619411),(371,14020088505352482988085),(372,1153061709118423233),(379,812186592599899358982828531782),(390,9076798001593164652711),(404,9408979014756534509774),(405,68009789020199388517245085),(407,11806488200064943915055),(409,16711688216),(413,8523368657784918950023),(414,27203967239142594794635270),(415,122608030015634),(416,9408979023552627589277),(417,14093884498192559104071),(418,631423173218448597491429826729),(419,1387176309222187044),(420,130870721258093759498174490),(422,9408884439714182652111),(425,9076897086833086128283),(426,562996688168853533),(427,619035913110468662295442718866),(432,539807146797449369332682391687),(437,11806208965891655467037),(440,63477573957288181621832027826392064082),(443,1842018978516606982),(444,8457975279315060953397518277951494),(445,4056897914528028325203685016805396),(446,103915996954781),(448,139100905914525),(449,105562780213273),(450,1261025489527685125),(456,4381530375597318538182288185958533),(457,1135012671898681519),(463,2535558721303479567159450793091080),(467,9371594577066536214561),(468,1044958823038181577),(469,1148557008704118973),(470,77077544414117043620905126),(472,1315075283132653589),(477,1099005315826131108),(478,1540282755445891091),(479,1819489987679658030),(480,10330568516987066195975),(485,980563370873363775201135149088),(494,68010268698602296885616785),(495,812186592599899355134134648836),(500,9371905340287721914396),(510,864774697848930337),(513,31133160660864922755940356),(514,6973414252596089569312),(523,8302007728900203028615),(532,1253416),(534,15790975927630359339028),(544,99135754496000829826842632),(545,76473118361778427094761673),(547,41875631349640630957760977751388782757),(553,1842001386330562566),(554,224306412503116),(563,9335043411426850447508),(566,127006747828393),(568,4612172453919945285661),(585,6896326303388851185985661870243860),(587,16980295765),(588,76775866388575340004229286),(590,68629144009654251201440942259461283910),(591,9297969746852769701949),(603,12987070831176427241489),(604,1000292125585846135098672791584),(605,77380661434359821083853020),(607,15089828488003660734473),(608,76170886807767536089759877),(613,117661972979867),(616,1482816),(617,38387859353240412939878429),(619,7564052382712339865754),(620,93089686452797546451582982),(626,9076694405056497369223),(645,990910679573102740),(649,77380587629354832205881492),(651,1261055727976554521),(652,114860570999345522087223366),(654,131406270963909),(657,10330361346456203501573),(658,1121523314164293758),(659,1148557008301646014),(660,6641530511650326749316),(662,9076870068535266394263),(664,999917878962077846),(665,334873742567327685716693612576679005519880),(667,1153058409375523029),(691,4686035992510108016665),(695,1017930627264356516),(697,139103053717710),(699,1531276106215890964),(700,136346421878869),(701,5071206585475893846513996392792251),(702,9408979025203170083004),(705,9445746396066468855963),(706,626472622282292606750177099964),(708,126457259958377),(709,1040455223679312073),(711,41543324325933788479261859339272626310),(728,67299104185161602566683815973759426581),(729,1148538315932745878),(732,115461677011617815458734142),(736,9076870067983295660204),(760,631418941572174998429800865926),(761,1261055728781828116),(771,1148557008704381135),(805,9335178538108174434461),(807,10330415394599735599109),(808,1463717709329129476),(810,9445872513349314060476),(813,9335016377178527694912),(816,129757942939812),(819,972894631259168916),(821,1139538264241578153),(822,77077323026173159754268826),(831,5071206587893929989214439466221718),(832,1261043631469543432),(833,6896712539471997906047565113270292),(837,1071984270166769830),(847,10330505479785952755729),(848,1013429776953229457),(853,1013428127954018461),(855,10330469431197724475400),(864,38387490413869084560539692),(866,693314432194693046494177009689),(871,1144045711421718729),(880,1139529467276009619),(883,923346236781568105),(894,1445725307562344510),(902,1148557008368713909),(922,572010483352510493),(929,9408979023553500029118),(931,122060220833945),(932,9298258019017209249956),(933,85770296336469),(941,37783470306992030017298452),(945,1139534415213011077),(948,1441221704109490208),(954,136904701411492),(957,1153060608667254972),(959,1540284404713701401),(964,9445881522746920919233),(966,77682892848727232232439986),(975,1153061708313116862),(976,12544920962996204355604),(982,12544222866021097381908),(985,139652338819167),(986,37782510923156367232958493),(991,15503515688),(992,73753035303672658330419349),(993,216055242866692),(994,218254266122244),(995,29319919527889374464344072),(996,213858904293420),(997,222652312633348),(998,224851335888900),(999,4612122917624860639254),(1000,1697904892636766216),(1001,562996686222671901),(1002,4612100396326377136148),(1003,11806208974137992618001),(1004,3547445),(1005,99516876472454),(1006,257515709381282286892631638024),(1007,9408961008055076266200),(1009,623995532835135331207757758596),(1010,1022644862607760090003017424928),(1011,12618036865012607639574),(1012,3318031),(1013,8560262142083443753095),(1015,3252501),(1016,25389360799403214108672004),(1017,3318037),(1020,3449113),(1022,3514649),(1023,3547417),(1024,15238141135395293749335),(1025,1153058410315129033),(1026,1153060607122374684),(1027,3514653),(1028,3547421),(1029,27203708975707367282163756),(1030,3547423),(1031,574473699433001609407595872390),(1032,12618144960200965808201),(1034,3219749),(1035,3252517),(1037,3350821),(1039,3252519),(1040,10331077449035941224473),(1041,3468379716618840866835),(1042,255041944922882352690147565590),(1043,3481897),(1044,3547433),(1045,77077839584549018143350918),(1046,118207768879236),(1047,217707194990636),(1048,222105241501740),(1049,224854020571180),(1050,628949711433734441636242923545),(1051,216060075294796),(1052,232759023736076107084845989908),(1054,1044959371854258309),(1055,222657145061452),(1056,1153060609606656157),(1057,188022595969049),(1058,1121526065158439108),(1059,5111711971772587458231506138464396),(1060,31131979875570177766735876),(1061,36573843150775042707718161),(1062,1253428),(1063,37782363340203724858834988),(1064,490934144717930540),(1065,2398360480549229871108),(1066,31133234447846165530746900),(1067,1148555359906676908),(1068,4612230989719984816164),(1073,3547457),(1074,66498779337646440900370566),(1075,140202699579596),(1076,3318085),(1077,4686036011203483729982),(1080,846818997066080200582138355734),(1081,2793801),(1082,257520848090832965900827885576),(1083,3481929),(1084,3514697),(1085,32946770778245046251143196),(1086,141304224751712),(1087,217709342736460),(1088,3318109),(1089,1153061709319626945),(1090,4464580475937112850464),(1091,4686017987456105054240),(1092,2039832),(1094,122113314269277611589181472),(1095,9408979025751449460929),(1096,1135037412521058476),(1097,15385147558010427047996),(1098,1873515038850056200),(1099,1441187618913329169),(1101,1044959372659425413),(1102,4612068857384486019092),(1103,38388006895679902000398401),(1104,77380661434359820144066734),(1105,342312608973602825),(1107,9335065928324669931654),(1108,9335151503864684380324),(1109,1878069769794920477),(1110,1153061709319626924),(1111,1134992872366907445),(1112,3468379739159299039239),(1113,762589200042650530362150666244),(1116,68010268680581851062206621),(1117,940937193163787259717503000608),(1118,762589200042650530363560067078),(1120,1044962122311188646),(1121,10330613552982870114321),(1122,140202833862860),(1123,206716307038249),(1124,3383655),(1126,126457259827241),(1132,4464580473187864035348),(1133,609136020865056176127402901638),(1134,7084410015749225414812),(1135,77379554476576516559077533),(1136,9335174032859749687509),(1137,4464580475937247166496),(1140,9076770979996205047879),(1141,2629913),(1142,4464580466589988864008),(1145,572023677492101152),(1146,1035942826683719814),(1147,4686017987456105152544),(1148,117108257235078),(1149,1139531116745236676),(1150,1711437685778645084),(1151,9224480056518695886995),(1152,14647106647829904506884),(1154,7084252354570109820981),(1155,3137857),(1156,77379554463064067738771616),(1157,10330505479785952739345),(1158,76473634987712128990462130),(1162,841837010110502034875311685652),(1163,15975119076206586167301),(1166,900803498021822473),(1172,9335151507164628623561),(1186,1697926886896549982),(1200,118211795820637),(1203,5172638446277990208756346844086462),(1204,138001461330070),(1209,9408947465916085747862),(1214,4612231013362102345748),(1218,1013427027301343385),(1255,9408947486809692741782),(1262,11363577184513824161817),(1263,12618036868861838114889),(1264,12618036870511105556559),(1265,240188780329932554224498057238),(1266,4612100396326712680473),(1267,1720444885033271358),(1268,1540282755446382614),(1269,762589200042650528713487319046),(1270,77077323026176458423279776),(1271,28412966809682178847457288),(1272,11806479192865219412000),(1273,123160269340877),(1274,11363577188362718978073),(1275,9408812373322977894598),(1276,3383639),(1277,3416445),(1278,3121505),(1279,7564052382712138514580),(1280,75264155684709945279103142),(1281,222657480679500),(1282,1153061708313116883),(1283,66498963579883003948712076),(1284,2810137),(1285,11806488233050628333593),(1286,70126220951341722898866310),(1287,117108525670534),(1288,524947030216791854562606645380),(1289,1148557009912430812),(1290,9445881522748330311893),(1291,37783396443444093938540564),(1292,9408839395470833500310),(1293,141304358969440),(1294,3383679),(1295,4686035995259021303868),(1296,968391031363379333),(1297,11363464594523139842073),(1298,10330469437794794242065),(1299,9002984003701568995476),(1300,240188780329932567419241570324),(1301,9187491980683735875782),(1302,572023678968537113),(1303,9408979022452780179644),(1304,14020088513048997437500),(1305,1950091627557322772),(1306,4686035995257544867872),(1307,4095636601008770613294),(1308,130307094978766),(1309,983104),(1310,2988696837048477204484),(1311,73753182904654541010378920),(1312,38387453493361538668937248),(1313,140204444541135),(1314,513186687459178441147536237871170765193241),(1315,1148557009912398040),(1316,3121461),(1317,977365238222078024),(1318,3416405),(1319,9408979025202364735701),(1320,1824004580007124998),(1321,9003074081740625051817),(1322,1581080),(1323,85772108210197),(1324,29319919527919614859722784),(1325,74357498236005668642955430),(1326,3514721),(1327,29319919527907518755242016),(1328,1445708813008764960),(1329,11806479192864883712025),(1330,15827743316089871400992),(1331,8523368657784919367830),(1332,3449173),(1333,9408915964911037358277),(1334,968384434159108228),(1335,76171514226783162879090889),(1336,76775866388575340004491462),(1337,9408852905719019782279),(1338,3449209),(1339,574474002033400409435856822470),(1340,9334908288592877338778),(1341,8117540287063462060180),(1342,84627943648308485461057558),(1343,8117540287063797563573),(1344,9298280533715335061700),(1345,9187469457737461080260),(1346,3320765255823988736044),(1347,117110136283270),(1348,8117346605888185802900),(1349,1099002567047127213),(1350,3088693),(1351,2531449),(1352,990910129817165977),(1353,9445872513899069612189),(1354,4464580457792821952520),(1355,563016480049299507),(1356,121510330744989),(1357,9445881522748867059900),(1358,70125667499474967975755911),(1359,3416373),(1360,1535760461839237140),(1361,25692699239112873404039188),(1362,7969952819276588228755),(1363,12013584516),(1364,17114325164),(1365,3088705),(1366,544971293066657824),(1367,4464580475937247068192),(1368,9187487474335262343368),(1369,544983389372448788),(1370,68010047306115776165101704),(1371,1720444883154198590),(1372,1585320401323090000),(1373,139103053660317),(1374,15384967400829514850324),(1375,74357239927539943622721671),(1376,4990076947060881318429789825417371),(1377,10268893316),(1378,232759023736076107085114449942),(1379,562997787881807901),(1380,563017031751532604),(1381,89464347903039054343880729),(1382,119861063303365),(1383,74357940935342691024781490),(1384,13208364209916567248966),(1385,972894631594893460),(1386,77380439947315850935247001),(1387,990910679572783237),(1388,9298258019017209553092),(1389,73753035303679256004509896),(1390,124825649627337670324174870),(1391,73752592545788292178264270),(1392,621519652535068522788500709532),(1393,623995532798183291865592397957),(1394,609140252142291278483858571411),(1395,77078097897519443577839794),(1396,10330415389651463372805),(1397,13872852346926061133848),(1398,9224480056518695862439),(1399,9187478466036428349572),(1400,6247586339162665093793586960834610),(1401,109962438058089),(1402,12544348967910376710169),(1403,954878033323925636),(1404,1819489987679600669),(1405,1441221704109391897),(1406,1441221706257014832),(1407,257520848090832965900962103304),(1408,689131017068421252),(1409,9445881522749001547998),(1410,14499379546461262888964),(1411,10920940888539839766533),(1412,12987070831176427577376),(1413,3320792278522472734724),(1414,9298258019017209512132),(1415,139100905971886),(1416,9002970490152766119957),(1417,9076766449452570189865),(1418,37782510954696409440813088),(1419,9298203972522273767557),(1420,12618144956902162448454),(1421,544988887064821785),(1422,1585336894332993561),(1423,544759511011474145549174849669),(1424,27808430103891370167140360),(1425,515041091128496350622567727240),(1426,9224471042172615540923),(1427,9408979022453518598337),(1428,3320765255824928448516),(1429,2398315440155648008200),(1430,62870636653085369849487502),(1431,1040441476293132328),(1432,139104127500494),(1433,1711437685778513980),(1434,257511174986999933356833144849),(1435,29319919527907518889558048),(1436,3579091735399373381661),(1437,1153058410315186392),(1438,4612235510912603635741),(1439,19647332235247982129446932),(1440,1387141674538803220),(1441,257515709381291294091886379016),(1442,851279296895164548),(1443,968391031027835033),(1444,436896997308571656),(1445,574469468081893935421320233092),(1446,140204578291884),(1447,3579060203604106616857),(1448,136904701427878),(1449,12581147876616525348872),(1450,8523409190731657134287),(1451,8560307184677793996933),(1452,1261090910939324424),(1453,810733700538114069),(1454,4464440851152645595156),(1455,127556503052325),(1456,309514328670786163637647212552),(1457,2039872),(1458,14020088513049064480837),(1459,13023964316573926596644),(1460,29319661214948090383171606),(1461,490941842641748012),(1462,77380661308244735987122336),(1463,1076479072627450006),(1464,513186687580872898765867060572174866972697),(1465,68010158000122907168260244),(1466,7084401004151520624668),(1467,972894630655205523),(1468,9076811514592278274246),(1469,141304358969468),(1470,141303955308668),(1471,14905261979071758606377),(1472,2695449),(1473,544995482657988640),(1474,756683907134595081),(1475,864776896871931929),(1476,1139538264241578148),(1477,1531332180906229780),(1478,1720444882952634419),(1479,127558852591782),(1480,36573843403010710727557149),(1481,11363757328497979400217),(1482,89464975092337560468619289),(1483,15385147558008749203476),(1484,232759024215768019143231741974),(1485,1531332181376016466),(1486,7969714099905478328452),(1487,9076811514592278274198),(1488,113949818670703251751870484),(1489,118761685827731),(1490,9408879933363091505321),(1491,2039860),(1492,1013430876733325513),(1493,37783396366882900608983060),(1494,14429642884),(1495,1148555359034204353),(1496,139654017376430),(1497,73752555643291296035217556),(1498,990910679572979859),(1499,130857454854319),(1500,9187550532977522884710),(1501,1441187619047546897),(1502,6004321182859828933574743132520453),(1503,73753072152125359902728340),(1504,4612231011163079073852),(1505,4686036011203080978492),(1506,3088727),(1507,14611262493996072927264),(1508,53171695937605381092073609553877737504),(1509,127007888842916),(1510,4686036011203080994878),(1511,9076811516241478590614),(1512,1135030266232430748),(1513,1035937873579024425),(1514,117661166788679),(1515,126455112474729),(1516,7969952822025031950489),(1517,1139534964834541732),(1518,1013422626637553797),(1519,77380587521266241387331744),(1520,9408852906269715513494),(1521,65287897924442826694787205),(1522,572017632325673008),(1523,9408852906269715611798),(1524,79169199677481),(1525,4686035992510108016669),(1526,6491004974942431212034074652164128),(1527,864788446912512165),(1528,1139534415213011092),(1529,139101174472878),(1530,77379554481080115716661393),(1531,77380587557297238369304789),(1532,1720444885033214017),(1533,544971293200875552),(1534,572023677492002848),(1535,9298059818841827450941),(1536,109959283810345),(1537,1130537662727880868),(1538,3579051193653321211912),(1539,1720444885033214014),(1540,14093884498194371297303),(1541,36573585040478146920652820),(1542,1585320401323122720),(1543,1823973793681547270),(1544,12987079838376621506589),(1545,12987079838376621940768),(1546,5172623584951930333818784113606856),(1547,1585320401255964704),(1548,1261054627055607827),(1549,314466089898014508338383159316),(1550,1148540514956067020),(1551,972895731106570390),(1552,96725429056282854917668884),(1553,1787969185918369801),(1554,65289669037080275546341511),(1555,999917878962176153),(1556,9408812373322977894601),(1557,9335025395928628043977),(1558,40546241079721792454115694835104317608),(1559,8301940153461960220805),(1560,10330505459994743455761),(1561,210015244501051),(1562,14647975849153043628057),(1563,10330505466592283009046),(1564,14130629332913497522198),(1565,31133160651856074234175506),(1566,633902377916765230322947842246),(1567,1711436584052031547),(1568,9408965508355497582782),(1569,1720444884831576111),(1570,1720444882952527919),(1571,9408979022453853921468),(1572,77380661294731738014687439),(1573,1121518367436087494),(1574,1040453574143418569),(1575,114859759342597481028755488),(1576,1711436584052072507),(1577,10330559509787811454981),(1578,886471457437845056170932953120),(1579,544953148775759880),(1580,9298280526568509481108),(1581,76473560916982666328572052),(1582,864760955564384281),(1583,89464348038143194538647559),(1584,1720444882952659003),(1585,141304359002176),(1586,623997043697243934864904429775),(1587,141295700901952),(1588,1148557007630491841),(1589,36573843402994766265679897),(1590,9003002018100078477460),(1591,71334740861516989435453573),(1592,29319956358351318570876972),(1593,99135754491495030974652441),(1594,115465402853049207104331808),(1595,11806488233050628382752),(1596,25389360799404313821626372),(1597,108312969494662),(1598,1441220604597854240),(1599,1013431426824708302),(1600,8117549295912521154708),(1601,13909313446075121041416),(1602,77380587521267341637361870),(1603,11806208975238846586912),(1604,1720444884026400827),(1605,631424986680919950936589779111),(1606,1819489987478298665),(1607,9408947493957323702462),(1608,990910129817288852),(1609,972895731106521223),(1610,1724914395572043808),(1611,9076798001594171441302),(1612,108202698242201285109817351),(1613,74961222807599248751206425),(1614,1531274456948449348),(1615,19647332235236435579551764),(1616,1445673074249859080),(1617,76473561164703735578198173),(1618,732920955156384628132028948516),(1619,77380661402825826122817742),(1620,12986944719391476154397),(1621,4686035998008135876640),(1622,1824027674583752780),(1623,38386973868998523199995908),(1624,1121517267924459668),(1625,1148557009912430780),(1626,12987070831177568526368),(1627,12987070831177568362525),(1628,9076798001593969721415),(1629,990910129816895621),(1630,9445872513349314060436),(1631,981902929958609095),(1632,8523395679932774949014),(1633,574471886044236158666949132424),(1634,8560262142083443769477),(1635,105556404936721),(1636,584375406506088649306301137036),(1637,9445872513898600054941),(1638,131407076245695),(1639,65289669010057028514799751),(1640,73751411787513494544556165),(1641,1144052860663341242),(1642,999917878962102407),(1643,8523395679932774531204),(1644,1720444885033402462),(1645,66498484090639526938181777),(1646,139654017458350),(1647,871608923411475773052359835680),(1648,4021732521227411881988),(1649,6896289163978562324007950806982717),(1650,1121518367771648213),(1651,544988887534764064),(1652,11806208974138261053457),(1653,1585320400450560032),(1654,1148538315999994054),(1655,3407993),(1656,11806488200064071442464),(1657,68010268698602297355378833),(1658,4464580493531580956704),(1659,1013428127954223305),(1660,9408961004756541432034),(1661,14020088513050138124341),(1662,1076486768202145926),(1663,123709890928846),(1664,119859250946199),(1665,4464580493531446640672),(1666,515044718053547161499015979150),(1667,139654017433791),(1668,77379554490087314904653984),(1670,544988887534764061),(1671,864776896872185889),(1672,206716307038281),(1674,334876068736615116461166612390952561721492),(1677,37783396443450693290033181),(1678,131404995559591),(1679,9408979023553499766974),(1681,4990042280206309504225034221305990),(1684,9187550532977523703905),(1686,136905037242564),(1687,9076770979996407218326),(1690,136904701427847),(1692,1842020078028251140),(1693,6936816844380297962602180143947780),(1694,120960709206217),(1699,972895731307823239),(1700,572025880273862718),(1701,4464580457792821968916),(1702,9224480056519031406770),(1703,1126036811544150194),(1704,9003002018649834406021),(1705,9187469459386929922181),(1706,1261037034668236822),(1707,12544222866020157857817),(1714,8117540287063193264261),(1716,544983389372465174),(1717,9408884439714182586569),(1719,544987237797478470),(1721,8781695141208057897161),(1722,9445881514501254799550),(1723,11363577191111095369757),(1724,2302073),(1726,1067452079008948356),(1728,8302007728900605714580),(1731,9335178530960543547549),(1732,140204712665261),(1733,9335065929974743187604),(1734,9335178535359059959996),(1736,9076770979996205965462),(1740,9002984002601856114836),(1741,9408960992110882447510),(1744,140754200355032),(1745,77379554490089513994952861),(1746,9076798002144061571207),(1748,9445746396616224137297),(1752,77380661420850670529659086),(1753,1139528917520589001),(1754,1139528917520195737),(1755,206716306792489),(1756,544759511306622050728527675537),(1757,70126220906298579530875015),(1759,1130525566757953671),(1760,1013427027636887700),(1762,544953148775776264),(1763,1441221704109490201),(1764,990909029500231833),(1765,9003002018649833898131),(1766,16913375373),(1767,972894630990479507),(1771,9408852908469007327386),(1772,74357129233564152391417988),(1775,138554371571901),(1777,1040449724912705683),(1778,9187469458837173674137),(1779,11806353092076257116189),(1780,534855084371945943980223701127),(1782,1585320401323089952),(1783,4990042282019735149658621567631494),(1784,4464580493529634553916),(1785,4686017987456105054225),(1786,9076798003793396162710),(1787,4612231011163414708253),(1788,8560239617486827618436),(1789,117111478493331),(1790,968378385436033174),(1792,1148557009039925461),(1796,96718677692073663508422681),(1797,8301958157414907936913),(1798,139654017433777),(1800,517280375533267470266346813816649917022214),(1801,73753182904654541010337960),(1803,15503769769),(1804,1842018980395655174),(1805,15385147560759206117436),(1806,959366236768223379),(1807,123709689569481),(1810,1139532205316579349),(1811,14020088513049064284205),(1813,1013431976379072665),(1814,9003029034199143522468),(1815,1148555907514613893),(1816,15385147558008279416877),(1817,16040902799),(1819,3800466176181677662233),(1820,4612231011161266962461),(1821,1148541614467629209),(1822,544953148775776276),(1825,1139538264241643693),(1826,118211795820692),(1827,99135939067026007887781958),(1828,14093884498193632993367),(1829,12544348973408069525524),(1832,959382182840967316),(1836,9261364524271848161428),(1838,9445746396616225054880),(1843,1153060606586691772),(1845,12618036865012607426579),(1847,9408979022453182972082),(1850,12618036865013211799574),(1854,15385147574503101579341),(1857,85771571437601),(1858,109957673000977),(1861,9408852905719624155286),(1862,1139534415213011140),(1864,67103352950413652806238343),(1867,14094852773213029195801),(1869,30830486416546749686530052),(1871,123709689569425),(1875,1585320401457225760),(1876,240187571441019956135555612716),(1877,126452360929359),(1878,136903760969752),(1879,86321931657350),(1884,307037240588872628475169177628),(1885,15973802153),(1886,544759510679549845812714553484),(1887,66498963705999737574629509),(1889,21762140573662811898560516),(1894,122060287959187),(1895,7822122094977765023765),(1896,8744747577974843482260),(1900,3468379745756368805908),(1902,864795044384989340),(1903,1787942797505085444),(1904,64987179116064012466552977),(1911,8117526774614708363397),(1913,963883583378350217),(1915,7748194943148349920961368431214636),(1917,4464580466589988847624),(1918,36573843294899027950469137),(1919,10330559516384411435016),(1921,9445881521099197178046),(1925,65287787225962336325009542),(1926,77379554490085665703985309),(1927,9187491977934352736390),(1930,1842007985816510510),(1931,31131795439656287464644612),(1932,4612122914324849532953),(1936,864788446912544809),(1937,11806353092076257017881),(1938,1711436585126027349),(1939,10330568534581466963993),(1943,1711437685778645052),(1944,572025878662881333),(1946,12987079838376689066064),(1947,15384967400829514850329),(1949,1531339877957410836),(1950,1035941177416278159),(1952,222852783928994738480156295172),(1953,1387177408666705956),(1957,19647184611749197334495236),(1958,8194826371813296623778414306050073),(1961,871608923411475771952847912968),(1962,1480737233094692327419541605974025),(1963,693272113813509267138646638617),(1964,99135754491495030840434713),(1968,1711436585125765173),(1969,990910679573217413),(1970,887275652884635668),(1971,12986944723789992796192),(1972,6973675470722943066132),(1973,1819524072808636460),(1976,13208422760010325221414),(1977,33551012273072582468943916),(1978,102770058298488782395449373),(1986,563016479982395452),(1988,732949363142068955020605325318),(1989,123709890871453),(1999,1148541615004565708),(2001,426008),(2003,12953264180),(2006,9076843046387410583687),(2007,10920940892388331790341),(2012,11363487112520941248532),(2015,89464532510089730620424200),(2020,1148522370530853014),(2024,1148515773058433174),(2031,217707664891948)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2611128 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19ae326869d0cd5 0xa42582c1031609 0x179c3f24291891a 0xdd40ee88388fcb) (w 0x26f44bf893f01fe 0x77649289d912ae 0x5a2121c2430911 0x3fc4a74d0b826a)) (q (w 0x2462689c979126e 0x30c607f89751862 0x275268bc5531279 0x50c4294d19807e) (w 0x5ac15d8853827e 0x23c443187ff0792 0x1a5c0e98db711c6 0x349609f8ede9a43))) (q (q (w 0x349e1ce83990f91 0x34ae39284131f59 0x1a1a567c4f1159d 0x15ec1838aa91a0e) (w 0xc2c16f4d318e4a 0xab615683109a67 0x34de3928235176e 0xc44254834b1a61)) (q (w 0xb6c32687251182 0x13ac37b825f0e22 0x1d221a5c0e909de 0x19342bd837f05f2) (w 0x13ac37b825f0e22 0xd2c343457b89de 0x1934392857b060e 0x1c045a684988697)))) (q (q (q (w 0x1c9432682db0696 0x15ee12f82610e22 0x15ec69982fd0e91 0xd2c38083530ea2) (w 0xb6c326872504be 0x35ac3ab434b8e22 0x27ec47e457b88b6 0x25544e288e70b4e)) (q (w 0x18f44e9872f13ae 0x1edc5388439086e 0x11742c085870ea6 0x1f044ea87010af6) (w 0xc6408d811f01c6 0x1ab414282ff0626 0x390c331865f08fe 0x1c9411a82630432))) (q (q (w 0xd2c38882db0c9a 0x1c043ca8d068af7 0xb6c06e80e30622 0x1a1c46084a90e22) (w 0x1d26392864d0af6 0x86432f828505fd 0x1d3c22e4d318e22 0x1ecc4a24d339252)) (q (w 0x25164eb89c50e5e 0x271c4ed889f1379 0x227e4a289b11326 0x27644d98d69137d) (w 0x2bdc21c863d113e 0x11642c38865161a 0x34cc3db875719a6 0x55c074841d0e02))))) (q (q (q (q (w 0x34dc1898319027a 0x1d246988263010e 0x1a1c1fa84a90d7a 0x2c1a5857b1182) (w 0xb6c32687250012 0x247460240e98e22 0x24dc4d4894f136e 0x34dc369431992ca)) (q (w 0x230434380550832 0x193416d87250472 0x316a1a5c0e9001a 0x20f40ad87c11a6e) (w 0xb6c326834b043a 0x98a0adc3170e22 0x34c417f86bb06fe 0x198c32f87c107de))) (q (q (w 0x8e4006821d107a 0x19343928687176e 0xd2e074871105b6 0x2aa42658b0f04c9) (w 0x56c737874d0d96 0x1c4416d864d1c86 0x34ac1f9415b8696 0x2c3432f821d18f6)) (q (w 0x1c0427984590d76 0xb6c3268725169a 0x9960ad80e90e22 0xbc3e08d2b0019) (w 0x193410c8d310cc6 0x1066074871105b6 0x193411c8bb11181 0x994074800d0696)))) (q (q (q (w 0xfbc35d42658832 0x99410e86630cbe 0x10640ad87110c9a 0x3441e841c82b7) (w 0x1b3469b88c100aa 0xb6c326815b046a 0x320adc34b01d2 0x996006821d1136)) (q (w 0x3a432686870472 0x198a1a5c72502b6 0x1c0410c8d310a0e 0xc445d887951552) (w 0x8e446080551a6e 0x1c4416d864d04ca 0xd2c392815b01d2 0x1934074826482b7))) (q (q (w 0x1a5c6418db684cb 0x106c7d6434b80e2 0xdfc35d45078e4a 0x31ec1f782ff0cbe) (w 0x1c44326800d005e 0x15ec3ed86628af7 0x1a2411a841904c6 0x3a438882db0e4a)) (q (w 0x19340ad850704ca 0x1c043b686ba8af7 0xfbc17f845d09da 0x874331865f0f82) (w 0xb6c3928419001a 0x141c13280e90e22 0x15ec20a840f0c9a 0x1d2c4be40e982b6)))))) (q (q (q (q (q (w 0x3c408d86ad13aa 0x117407786650e9e 0x274c20a8ac107e6 0x1c0434d89af0d32) (w 0x3a420d800d09de 0x1c44392864d05b6 0x1acc554875682b7 0x99622c83510d6e)) (q (w 0xb7c244809f030d 0x82417e85c9194a 0x9942dc86650ada 0x1d3c737845d13ae) (w 0xd441cb831702ae 0x239450e88f11052 0x13bc18989911b6e 0x26844e982db0e22))) (q (q (w 0x56c17e80ee85bf 0x13bc38084590b1a 0x193416d841b001a 0x19920adc7110e4a) (w 0x9941da8b4d0432 0xb7c0ad845d0eae 0xf5c43c84330962 0x1c46db834b11de)) (q (w 0x37f4380893d06a2 0x340ab84ef062e 0x1c4416d864d0e4a 0x106c33e83f50d1e) (w 0x274c34e896b082a 0x3a434d89a10d32 0xc4409e868082b7 0x1c04276845c84cb)))) (q (q (q (w 0xed45548e2f0d6e 0xf5c3ff866504ca 0x1c946db834b11e2 0xfd438882db0c9a) (w 0x1c410e84150cfa 0xc5c49e869b1342 0x1a744b5869913a6 0x255216fc4d101d2)) (q (w 0x3cbc2d6835919a2 0x27ec33286ad11fa 0x1cbc1a588e707ae 0x19344ea82df13ae) (w 0x26841fa871105b6 0xc5c49e821d0d36 0x1a744b5869913a6 0x13b448642df81d2))) (q (q (w 0x11741f788a88833 0x87416f841909a3 0x193439289af02b6 0x56e20a871105b6) (w 0xb7e388821d09a1 0xdee49e838306f5 0x26ea268c69913a5 0x56c2bcc9af0af2)) (q (w 0x56e07486990d1e 0x15ee03887d10e61 0x1a744b58317127a 0x1a6c4d0869913a6) (w 0x26ec4c880e90d1e 0x2a459145c98626 0x3e42c080e68cfb 0x61a073c7111976))))) (q (q (q (q (w 0x16061f685110ba2 0x38745728ac10b1a 0x1c04073800d02ae 0x106c20a84e7150e) (w 0x1934392815b0b92 0x1602073c71105b6 0x16120adc58d09ce 0xe3c35a83130ba6)) (q (w 0x182c2e08757030e 0x14ec0ad845d095a 0x2b945d185390b1a 0x3a434c81571c3a) (w 0xb6c273870101ce 0x56e38887250c9a 0xbfc3b584831bbd 0x1c4465d821d01f2))) (q (q (w 0x12b43c98d068b03 0x8e429c868d1bfa 0x1602256c72502b2 0x47c0ad4581825e) (w 0x1c042568581001a 0xb6c326872509ce 0xbfa0adc0e70e22 0x12b638882190716)) (q (w 0x98c2e082350559 0xab607382db0e4a 0x25ac4c887d71245 0xbfc1c481868b03) (w 0x2b942c682ad0432 0x23fc08f82db1c3a 0x61e32687250e22 0x16022c2cb8502d5)))) (q (q (q (w 0x23c40ff458190c6 0x2aac44b41ff8b02 0x24b4498891315d6 0x26820ffc1ff127e) (w 0x7e478684b11eb2 0x14445da83d70ad6 0x1d5c66987b70b0e 0xd3c08f84eb072a)) (q (w 0x11722c0c8ef10f2 0x17263a7858d97b6 0x25944b78bf912e1 0x239450e85810e63) (w 0x262c74b89968b03 0x23944fc8a1d0b02 0x1c40e987dc8b03 0x1ccc4b689a31326))) (q (q (w 0x7e478684b10b02 0x14445da83d70ad6 0x1d5c66987b70b0e 0x1b3449e85c9072a) (w 0x1af42758263075a 0x7fc073830b0d1a 0x4f40a6811f0626 0x1a6434e815b030e)) (q (w 0xd3c074868f0d36 0x1934392871111fe 0x18dc336458185f2 0xfb466e84a5040a) (w 0xa0c57080cd0192 0x160412e838904ee 0x39438888ff09d6 0x1a341578009011e))))))) (q (q (q (q (q (q (w 0x39c32687250616 0x53418981ff0016 0x1a6c34c869d030e 0x19f2072c0e90d1e) (w 0x18d42e185c70c62 0x8645df85110ad6 0x7fc07282ff0cb2 0x1a64347871105b6)) (q (w 0x53404784eb02b6 0x1a6c005869d030e 0x47c189800901d2 0xe0c09a816a81cb) (w 0x2a43ff8b23127a 0x170c2e3863111e2 0x14442b587330c6a 0x196410c8bbf09a2))) (q (q (w 0xb6c072835905fe 0x56c34c868f0e22 0x534047813d09d6 0x1a6c005869d030e) (w 0x47c189800901d2 0x3963aa83ac8153 0x86417f81c716e9 0x262c38882db04ba)) (q (w 0x1a6c4c3807102b6 0x4d6074869d12be 0x4d42e0867b01c9 0x3a432687250eaa) (w 0xd3c17f413581ce 0x19ec12585c10412 0x1c4416d87250442 0x61e07380e90d1e)))) (q (q (q (w 0x8166db880111c9 0x97c1f88cd31ddd 0x81411c8187001a 0x1ffc4148135132e) (w 0x261c6db807111e2 0x1a6c4c5895f1262 0x2a40ad80e90d3a 0x1c9432682db0e02)) (q (w 0x116c36941358e22 0x1d4c53541878eae 0x3411c868d030e 0xe241428ae101f2) (w 0x97412f821905fe 0x1c4416d864d0e4a 0x269a102c0a901ce 0xa0e4d2899b17f2))) (q (q (w 0x1a0414180710e61 0x239449e87ff143a 0xab409e873311e2 0x56c34e869b0d1e) (w 0x2ffa141c0e9026a 0x345c1c187ff0b0a 0x1ccc68288f103fe 0x14442b586350b8e)) (q (w 0x12bc32c8bbf027a 0x337417f831108ae 0xd3c1a882cd0da6 0x1a34072828304c2) (w 0x1a7434c869b0d1e 0x1c040ad80e701d2 0x1c44392864d05b6 0x1f6c17f4135826a))))) (q (q (q (q (w 0x19ec11c85c1069e 0x39c0748205026a 0x193416d87010152 0x4d618b87110e4a) (w 0x2b3422e85cf0a21 0x12b42e082630d9a 0x39c09a874f0ea2 0x1c9432682db0e02)) (q (w 0x134407441358e22 0x7fa09ac135040b 0x142c2b58d011c16 0xd641ca8ddf0ba2) (w 0x1c4417c86650b1a 0x1df20ffc4e9159a 0x28b44a042838b9e 0xabe1d0886b137e))) (q (q (w 0xabc4c58e971261 0x1ccc4728a1d13f2 0x1174268828305f3 0x7fc17f865713ae) (w 0x1af436586cd062e 0x1c942e082ad04c6 0x1a3c38882db0c9a 0x3a434e86990d36)) (q (w 0x13a437b815b01ce 0x20844b541ff826a 0x1ccc47887ff1376 0x1a7434d868f127a) (w 0x36e21a7c15b01d2 0x72c4c689491f16 0x37140e481d50706 0x24c44c3814500e2)))) (q (q (q (w 0x1a6c1a7898b12be 0x2a40ad80e90d3a 0x134422b813509d2 0x864716413581d2) (w 0xc5c09a41cb8e22 0xbec1ab41358626 0x98436987551552 0xe0c6a542fb85b6)) (q (w 0x250c1578930869f 0x20d44c942af869e 0x136c15789bd127e 0x121c3ab80cd0e02) (w 0xbf43328bdb08f2 0x4f4023804d0626 0xbec1d682ad1c1a 0x3411c868d0d7a))) (q (q (w 0x3c40978127025a 0x1c4416d8725026a 0x39c07486990d1e 0x116422b80a902b6) (w 0x4d632683ed0396 0xabe4eb886b13a9 0xabc17dc03f1375 0x1af44e989d70742)) (q (w 0x39c326868d0d1e 0x8e4074869902b6 0xbe44cb42af8e4a 0x1a3c15789930cb6) (w 0x39c326868d0d7a 0xc4c074869902b6 0x11720adc7250472 0x1a340ad86c915ce)))))) (q (q (q (q (q (w 0x1c4409a80e70472 0xc5c392864d05b6 0x1ad41bf81fe82b7 0x3e4571831305fe) (w 0x56c006812f043a 0x1c4416d864d026a 0x74c0b640a98152 0x74c20282fe826b)) (q (w 0x21ac4eb8aa90432 0x1a346fe86bd072e 0x1c4416d864d0e4a 0x26ec189899101ce) (w 0x1a3c05489af007a 0x16b4628415b81d2 0xdf440989550f92 0xad400782ff05b2))) (q (q (w 0x2b2c006820904ce 0x88411a82390496 0x3e03882db05ca 0x3c132830902b5) (w 0x1a3c38882db0e4a 0x27ec47888290ffe 0xc4c4c88db711ce 0x24f403880a9135e)) (q (w 0x268434e896b062e 0x4d2007c0e90d36 0x24f4038800f01e2 0x23c43ff89d5062e) (w 0x25ac18989911b6e 0x3a434d89a10d3a 0x255403886ae801f 0x3c408b811b127a)))) (q (q (q (w 0xc5c302856c822f 0x45c07783530eae 0x2e8c38085390b0e 0x1ffc007815709de) (w 0xf44dd8db711e2 0x26bc4b589a11322 0x1c4416d864d0e4a 0x1a7434c869b0d1e)) (q (w 0xc4c05480e701d2 0x3be0e98b5c801f 0x3a434c800f13a5 0x1ad453c8262801f) (w 0xbc18481850cca 0x1b3458782ff0252 0x87416f830b0d1a 0x1c9420c8159001a))) (q (q (w 0x39c38882db0c9a 0x1449b4117801e 0x3c9c4d4411b926a 0x23c43ff84971332) (w 0x259208dc11b0e66 0x196c08d8963000a 0x1a3c18b81170237 0x2a4074869d0d36)) (q (w 0x45e102800f0626 0x45c0ab814d0235 0x3a434e869b0d1e 0x81400783130152) (w 0xe2c73381ca822f 0x18a430182ad08ba 0x1c0429c856d0ea2 0x46c20c84ef1746))))) (q (q (q (q (w 0xc4c1028117062e 0x1a6434e80e70152 0x3c074868f0d36 0x1c9432682db0e22) (w 0x1a346838310826b 0x106416f800d0472 0x81408b83170236 0x1a7407380a90626)) (q (w 0x3c074868f0d36 0x1c9432682db0e22 0x124c4d7414d826a 0x56e4eb87850e8a) (w 0x6163bb86330ef9 0x841bd80270199 0x3c40ad818b0266 0x195c35a82ff059a))) (q (q (w 0xc445878397030a 0x19ec36684af094a 0x4d43ac82db0d7a 0x136c37b86130916) (w 0x239c52687250a72 0x14c439988e5143a 0xc5c08d814d0c06 0x2a4189800f022e)) (q (w 0x1a3c07387110d36 0x8610280e90d3a 0xd5a013cbe91321 0xbfc18382ad0252) (w 0x340c2821d0d6a 0x1a3411a8239161e 0x14e429886f70042 0xc5c08d84190c06)))) (q (q (q (w 0x2a41898205022e 0x1a3c34d869d01ce 0xb6c388800f01d2 0x53409a87250c9a) (w 0x87409482fe8043 0x2c3c0d4800d0bb2 0x2dbc34682350472 0x843dd856d049a)) (q (w 0x46c20c814d08ae 0xc4c1028117062e 0x1a6434e80e70152 0x3c074868f0d36) (w 0x1c9432682db0e22 0x1e5c1884021826a 0x3411c814d8d1a 0x46c20c860b05be))) (q (q (w 0xc4c1028117062e 0x1a6c34e80e70152 0x1c4400780e90d1e 0x4d4392864d05b6) (w 0x4cc256415b8042 0x1e9c5498aa905be 0x14c42b685270c0e 0x4d4010874d02b6)) (q (w 0x45c18b811b0832 0x2a4189800f040a 0x1a6c34c869d01ce 0xb6c38880e90d1e) (w 0x2da007c64d0e4a 0x12ec3bb847d168a 0x1d3438487970f22 0x2d1414140218d66)))))))) (q (q (q (q (q (q (q (w 0x1a3420d84f317b6 0xc44554866b0042 0x3c32687251cde 0x1acc3a687090472) (w 0x61414185628153 0x158c23e8118816f 0x2dc5a28bdb0cca 0x19ac01086870d32)) (q (w 0x193439283b51552 0x1acc3a68709001e 0x19e43a185628043 0x193432f8bdb0d32) (w 0x2da073c6b30e12 0x2e92074c74d0276 0x39c0748b4504fa 0x1c9420d84130042))) (q (q (w 0x1c2411c800f0c9a 0x1e3c29c40218d66 0x2de3a68777016e 0x2f6c3328a110165) (w 0x16405b8b4504ee 0x362419b817502ee 0x1a341d6869b0d96 0x843448e1716a2)) (q (w 0x1c9405486ff05c2 0x1c2411c800f0c9a 0x15aa010c45d0d66 0x2d4434d85691c02) (w 0x1540a881590d12 0x193439286b30042 0x252a010c45d0472 0x1ffc618816b170a)))) (q (q (q (w 0xe0c399834f11e2 0x144437b82e909a2 0x340468b81a30a52 0x133431d86390c4e) (w 0x90410f848904be 0x2b342e18665168a 0x5642b4856b0e1e 0x1174007813d02a2)) (q (w 0x1a6c3478b511c2e 0x8e432687250d12 0x2440598058816f 0x2462e18489099a) (w 0x122409881f7059d 0x3fc4a840b398da 0x2974179861b1272 0x1ccc47888ef0fb2))) (q (q (w 0x16442e889d312fe 0xcdc1ea81c90166 0x1e5c3c7870105a6 0x139c29c85dd0f26) (w 0x1a3c5a880910ad6 0x1a3436586890d36 0x90410482390e4a 0x3c387864d0cca)) (q (w 0x24144ca40919c2e 0x1f644bf82ef115e 0xc42059c73311e2 0x2ca073c7010f2a) (w 0xc7407389d305a6 0x1a3c22e85010ba2 0x8e4392868d0d12 0x255c04c89c681d3))))) (q (q (q (q (w 0xe5c05989811326 0xb4c37c879d0133 0x17a46fb41178f7a 0x26544c5898d1292) (w 0x379c59e849e8233 0x2cc36c89c512aa 0x1ccc47888630232 0x271c45787b48167)) (q (w 0x264c4ec8957137a 0xc441cb80b31302 0x31c0d1831d022e 0x1dc02c818913e6) (w 0x154c0748489059e 0x97c54580910a82 0x8245a28241043e 0x3c3878acd0cca))) (q (q (w 0x1a3c5a88e1708ba 0x193439286890d36 0x3401080b70472 0x1f4c086889c80b3) (w 0x8e45a889d28123 0x15a4745856c8167 0xebc18886ff063a 0xf471d89ba818f)) (q (w 0x82c469827281d3 0x245415e87651c32 0x25ac4e2859f1c36 0x27ec526803506d2) (w 0x27544bf873311ce 0xcdc34780e91322 0x1c94344869b018e 0x8e470b8b510c9a)))) (q (q (q (w 0x2cc4d7800f001a 0x3401080b700b2 0x342c28d8d1280b3 0x23c447287ff13f2) (w 0x32c68b81dd0e66 0x6f42ee862b140e 0x15ac27987af0a06 0x564023804d066e)) (q (w 0xc4426d813d02a2 0x2aa407282e1164a 0x1adc241847904c6 0x1b2c02c86531b9a) (w 0x2d44346868f0d36 0x193439286891c2e 0x8422e8239001e 0x2b3432e404d801a))) (q (q (w 0x98c2b486b700b3 0xb8418f86790d96 0x25a4188879b0dd6 0x193439283af0f5e) (w 0x2de4b982628167 0x1a741dd80870426 0x2b3419b80c78e4a 0x2cc00785690e1e)) (q (w 0x117420d841300aa 0x1f4c4a740b38472 0x3964d48979137e 0x96426e8aa312fd) (w 0x43607280e9935e 0x25544dd84dd05b9 0x43208bc9af13aa 0x9fc50383d70412)))))) (q (q (q (q (q (w 0x18ac311865d0cbe 0xc04131879d0d6e 0x39c16986f905c2 0x33e42798137010e) (w 0x15443d583230d32 0x193439280b30e0a 0x8422e8239001e 0x3402680550836)) (q (w 0x1dd46be8d2c8167 0xc8c08dcacd021b 0x3c059856b0aca 0x3402684130836) (w 0x27cc04c879e8167 0x1ccc4ec40998f7a 0x217442f82bd14ea 0x80405889508267))) (q (q (w 0x2c64578133078a 0x251a08cc1191325 0x2c44c1897b167a 0x1e7c36c83970232) (w 0x12242c889f30132 0xc7406487bd059e 0x2662a9855902ea 0x2642e882a71991)) (q (w 0x1adc32e868f0cf2 0x824120821f04ea 0x8422e800f0c9a 0x14402584130836) (w 0x2b34387800d009a 0x259a04cc0b30aa6 0x19e45548969063a 0x26433286630d6e)))) (q (q (q (w 0x1c3c56685590aa6 0x117411c864d0e4a 0x3402680550042 0x2bcc4e940218166) (w 0x27643e989568133 0x26ba058c9b11302 0x4ce4dd8119807a 0x15e209ac03d1375)) (q (w 0x106c01081518132 0x13405983250826 0x860598321001a 0x25dc4c0803d12f1) (w 0x1663878058809b 0x106c192841302a1 0x1adc32680590642 0x21c05b800d08ba))) (q (q (w 0x3402a82390e4a 0x1204616813880b3 0x5e4065809f090e 0x1834317862d0c4a) (w 0xb8413182b10126 0x1e8c3cd86eb0dfe 0x1c9455489690622 0x8422e800f0c9a)) (q (w 0xc84028804b0836 0x3411c8055063a 0x26f2049c0590cf2 0x1832059c9b1000a) (w 0x1e6c3d1841b0f4e 0x3402a823912d2 0x2de02c86790e4a 0x135c1ac88d913a5))))) (q (q (q (q (w 0x90c1f6804d0272 0x18940c4817901e2 0x2dc3de862f0c5a 0x1e8c3cd82d30dd6) (w 0x193439289690622 0x12c20d8021001e 0x104c19283210132 0x19e411c8055063a)) (q (w 0x24c35b825f00b2 0x15e202cc00d08ba 0xc8404c841b07da 0x2de0068413064a) (w 0x27140e68ab512a9 0x27541b48df111c6 0x11dc0b8850a8273 0x3bf20adc0cd0192))) (q (q (w 0x261c48d8175998e 0x257209cc13912be 0x4e448c897502ea 0x82412089d302b6) (w 0x54438786651516 0x106c007864d0152 0xc8404c80510096 0x15418e8413064a)) (q (w 0x2dc18086b7001a 0x11740498059072e 0x1cc4dd40598042 0x3c08683368127) (w 0x27fc07483188153 0x2d1406683d70312 0x28fc59282d30412 0x1f7c3c5878d0cbe)))) (q (q (q (w 0x1c146d0869919f2 0x4dc279864d066e 0x120423f8475001e 0x3a609980b0816f) (w 0x8422e80b70151 0x14402584130836 0xba2054c059001a 0x2de1e982030c1a)) (q (w 0x2dc064847b01a1 0x11ec12140b78596 0x43624284870902 0x1b2c3cd83d10561) (w 0x4e633c8f028267 0x197c5a28ebd01d1 0x4dc3268f030cf2 0x104c04c82e105a6))) (q (q (w 0x3c4b4841b063e 0xebc18886eb164e 0x3402a87250472 0x2c408c831881d3) (w 0xf4c3d783cf034e 0x2c9c12183d701d2 0x26416981370836 0x1bac0868413063e)) (q (w 0x98c35b864d001e 0xb8402889690266 0x1c9411c83af0622 0x26ba058c00d00aa) (w 0x1f64179893d020e 0x264026873311e2 0x11f4332820913a6 0x1ebc09c404d8c9a))))))) (q (q (q (q (q (q (w 0x2c457b82cf0cba 0x4cc13186b7009a 0x1bac170831f016e 0xebc4b4831105a6) (w 0x3c32687250152 0x104c20d845d0472 0x3402880550096 0x1744098404d80b2)) (q (w 0x2a637f86670a12 0x2aa419b86b71a59 0x2b340548311075e 0x3c392804d0e1e) (w 0x154010845d0472 0x31a010c059001a 0xd12026c70f159a 0x1c9406380e708fe))) (q (q (w 0x2a675d869d0c9a 0x25dc4978af5128d 0x239c52681171306 0x1e82058c0e50e5e) (w 0x293405bc9af04b2 0x2c436f872f11ce 0x274c330827713fe 0x62435b821304a6)) (q (w 0x1c241888aa90766 0x13cc09b80a90dd6 0x8434e8323009a 0x106c025805500b2) (w 0x117411c800f0e4a 0x12046964021801a 0x9843ab404d890e 0x166414b40599762)))) (q (q (q (w 0x15c451b40a989be 0x1e1c3c282930936 0x287447888630786 0x1cfc67d846f11ca) (w 0x239c4fd83691666 0x31e16081e28163 0x1d9414784651509 0x313c62883c9078a)) (q (w 0x148c1e087c481cb 0x45e34c8bb881d3 0x3aa208cc71f139d 0x3a9c30d861f0b2a) (w 0x4de11486768267 0x4e61ac87091b19 0xdb41e1826b0ebd 0x23f42328e4682a3))) (q (q (w 0x21e447389fb00c6 0x33620adc72b11de 0x13f20bac9e70536 0x1ea444141779542) (w 0x45e3348116830b 0x24a206fc60101bd 0x1ec465e41a98e12 0x72e3d88654837b)) (q (w 0x3e20eec70f0531 0x13b455f40f98e22 0x7fe29d8b7283c7 0x2ad2101c60b1891) (w 0x16f45fb42058aa6 0x99620a8a768453 0x2220b7c54702dd 0x182c61e40898d2a))))) (q (q (q (q (w 0x9ce2518c6484d7 0x2802048c3750121 0x155453742758c9a 0xa5e1fb8b688507) (w 0x3ae214cc2c11669 0x1c3c12842a788c6 0xab66c88d1484a3 0x1082017c02f163d)) (q (w 0x1c469042af8be2 0xb2e08e8a7a8563 0x34c06582a30169 0xb3604889548547) (w 0x1ffc0b488a31ad1 0x293427d846911e2 0x2acc26e872f11ce 0xc24a8b28859f))) (q (q (w 0x27e46b482cf13d2 0xb4e0a2872f11ca 0xc24a85771651 0x5146b482cf13d2) (w 0x11a439788e513f2 0x24f426e84fd09f6 0xc9c0618a4d084a 0xb4a001ccef063a)) (q (w 0x293427d84690b32 0x41c3978ab311ce 0x275449e800f12fe 0x1418e800317ae) (w 0xe212803d09ba 0x1a3c0838f651741 0x25fa167c72f007a 0x275416782d3801e)))) (q (q (q (w 0xf44c88bd7000a 0xf41698bd685bf 0xb9c5af82bc85c3 0xda44fd83d709ee) (w 0x211c13e81a685df 0x3b4442342418482 0x10fc5ce42f39b9a 0x1edc6b58f9e85f3)) (q (w 0xfac17c86470c7e 0x90417986610dce 0x3c417784f90b22 0xd544aa81f51756) (w 0x24f42ae82e105ca 0x2754326899105be 0xf434784dd17ae 0xc39788e7149a))) (q (q (w 0xc84120c729000a 0xb8600289d485bf 0xb844c882cf1279 0x25fa001c00305be) (w 0xc12082cf862a 0x3c946718c9c8007 0x137422885991f0a 0x1cbc47389fb149a)) (q (w 0xb7e23882dc8483 0x8217cc36d19d1 0x385c506800b000e 0xbf622c84570c9a) (w 0x15a2180c7af1b45 0xc56321863d03ea 0x25fc5268b9b08d9 0x264397809111ce)))))) (q (q (q (q (q (w 0xc5e2d685890e52 0x264347851505f9 0xf400185890e52 0x385c1fa8d6e85fb) (w 0x1ca426e80990b12 0xc5218cc03d0006 0x3f243c886410656 0x15a42dd8b0d0dd6)) (q (w 0x1c190845d07e6 0x3aec50680550952 0x25543268e170462 0xbf418c85dd062e) (w 0x145404c858913aa 0x1374394800509ea 0x8c6001803d0d1e 0x1ca404c85151419))) (q (q (w 0xf42c4864d0d1e 0x8cc2fd837085fb 0x23944fc8a1d05fa 0x16244ea89d70e5e) (w 0x137439480050132 0xc118803d0d1e 0x1d042b887608007 0x2fe44838dc68133)) (q (w 0x8ce25a8f668463 0x97c13086d110ad 0x24005808e85fb 0x2624001898a811f) (w 0xdd451143159326 0x193434d8a5a862f 0x18146d243198e46 0x4746e543278e3e)))) (q (q (q (w 0x3ac35086468657 0xfc4d640eb91be 0x74c4794345800a 0x131c301863e869f) (w 0x18f406d8a2a86a3 0x1bdc359845d0c06 0x107a1a9c64b0ef6 0x18f46df852f0992)) (q (w 0xd5637b86ed08ae 0xd0a1abc6fd0ed1 0x165425e4343892a 0x33621b8c46308aa) (w 0x37f21bdc491091e 0xda4556437d82b2 0xa5414d867686ff 0x1eac38c8802852b))) (q (q (w 0x190423b86448537 0xe562418d2c8717 0x29f21d6c08117c5 0x51426e8e751412) (w 0xed620e8a708767 0x2a04004845909e5 0xeee35186fb1bf2 0x2ea21e7c8b9197d)) (q (w 0x33021e8c4e90b6e 0x22fc3f243d38a96 0x3b62202c7f50ffe 0x1ffc61a4413820e) (w 0x2f2c1f384468843 0xcf221fc70f0c9a 0x13fc27d84df09c2 0x114603887c6888f))))) (q (q (q (q (w 0x118e0b384bf02d9 0x10ca236c5e702e9 0x235c41b8c230882 0xd2a220c6c711aa) (w 0x30d45e3447187ae 0x11f661a8fde88f7 0x3c2a240ccf11ead 0x12162988411010a)) (q (w 0x216c4308a5d0fc9 0x167c26e84f88913 0x12563518b3a8927 0x125e25983f715fd) (w 0x127e2ef84e314b1 0x234c22a86b11e49 0x12fe34b8c72897b 0x131e20a86031c55))) (q (q (w 0x2c92268c9690f45 0x20ba26bc263169a 0x50c1bb44eb856a 0x21fc611816d02d6) (w 0x187a1bbcc1908aa 0x3dc43ae44f78966 0x2fec358828d0526 0x31f46278a85073a)) (q (w 0x1212280c83f11a2 0x33ac1bb44858a96 0x1f21bbcc170466 0xa4422a407d8242) (w 0x146e07286208a07 0x27ec47888630a01 0x1ccc47288c911ce 0xa3414986768a03)))) (q (q (q (w 0x2394464829517f6 0x2f467b455d8e66 0x1af411084d08ac7 0x134639086710cea) (w 0x100a2b5c1450a3d 0x2f1473a4403870a 0x11943ae456d9a22 0x100a2bbc5a30c2e)) (q (w 0x7543bf8145077a 0x7541bb44038bd2 0x10fe34d843e86ef 0x33ca2bcc0670869) (w 0x116c65345818b8e 0xf3e2a183ce8b0b 0x3cf22c6c69b1989 0x9a47b944ab8956))) (q (q (w 0x2adc6198ea70c3e 0x29743b4801d188a 0x23944778863143a 0xe840ed8bfb11e2) (w 0x16662348b6484d3 0x1e722ddcb070fe1 0x2ab22e0c71d0ea6 0xcec00645c983d6)) (q (w 0x2314684845c8677 0x17c630485848bbf 0x306a306c3730d81 0x212c49146258bde) (w 0x389423389ae8c53 0x2912233c0f1020e 0xb2c006841103aa 0x2a646b2871f07c2))))))))) (q (q (q (q (q (q (q (q (w 0xb2e29e84e71852 0x1d4c304817f14d9 0x11ae2358ce082ff 0x18b638f86091be9) (w 0x27140f789090bbd 0x160c2db8dd68bbf 0x160e30981ef0bbe 0x28e22dbce451375)) (q (w 0x1d344478c470f12 0x177e1db8c63145e 0x2a5a317c5a119cd 0x18c618b83750b4e) (w 0x41c4dd8e45135d 0x230c0f4814501e2 0x18c44aa81f71246 0x1ccc47887ff0fb2))) (q (q (w 0x274c4b589a113aa 0x1c242ef4633863e 0x7240fb86288bbf 0x177a314c9d312d6) (w 0x34f44d743cd879a 0x7845c886358b22 0x29741e689d70bde 0x18a44aa873311de)) (q (w 0x18cc0c089bb08ce 0x24f405581c91342 0xf364e2831f13a6 0x30d47538c1710fd) (w 0x110c3ff8a5d135e 0x116c24588f111de 0x29c466e85ef0e5e 0x8d45f985df13ae)))) (q (q (q (w 0x26ec207818f0632 0x1c9432689d30302 0x248c6bc81e8831f 0x41c048895503ee) (w 0x2c6c4dd41e992d6 0x26bc21f83f5081e 0x2f5c0c789d503d2 0x268449e83cd0d1e)) (q (w 0x25ac17281c9138a 0xc74055831f13a6 0x29744b0861a83d3 0x7a20fbc72f11de) (w 0x100c74d41e98636 0x187c753848d0072 0x27e42f487cf0efe 0x5ac4778a5d11ca))) (q (q (w 0x75447887ff070a 0x35945d6862c879b 0x139c6148a9908ba 0xf344dd82cb0a7a) (w 0x8bc0b389af01ea 0x25543ff81d51342 0x275447887d90c62 0x22ec2f686828597)) (q (w 0x754083859f196a 0x27ec52688f10ffe 0x100e4778a5d11ce 0x139c6c88a991a79) (w 0x5144dd87270a7a 0x12441b8443f827a 0x17bc66c81e1163a 0x1f0c3e689d71116))))) (q (q (q (q (w 0xe1416580f500be 0x10fc053816702d6 0xc6c4b58403135e 0x287452e863112aa) (w 0x239447787ff0fb2 0x27540ea89a111e2 0x1cbc18f89d3138a 0x26ea165c31f13a6)) (q (w 0xdc61c381810bbe 0x31d436c86d706f1 0x3a9c60c8c3510fe 0x59c0a18c170bde) (w 0x287452e824503aa 0x239c47288ef0ffe 0xdc44eb872f11e2 0x274c0c089bb08ce))) (q (q (w 0x18ba0b3c9a1063e 0xde663383718bde 0x177a1b8c1d506e1 0xe1e0c089bb17e6) (w 0x3f441ea8b131ed1 0xe1c12e82a50556 0x347c18d896b027a 0xebc0c089bb0e4e)) (q (w 0x1a3c0c78bd6854b 0xdc44eb82a51a96 0x25541bc831b12d6 0x1d640ea83b702ce) (w 0x274c0c089bb08ce 0x9520b3c9a1063e 0x7da0c2c185183a 0x36cc0c289d70bde)))) (q (q (q (w 0x6044dd8167135e 0x27144d081d50596 0x295418f89d303d2 0x2a3431841678156) (w 0x8ac47841858e5e 0x17ec438418f92fe 0x171c2c189d7028a 0x153c0c7895503f6)) (q (w 0x23944fc8003135e 0x15c0248444831f 0xc4c0c7872e80af 0x139c2b1418f93a6) (w 0x3c9430641e98e4e 0x1ab466c8f2f1ec2 0x22e42e58c6f0bba 0x117c455895503f6))) (q (q (w 0x27b44eb89fb0992 0x13242a181fb0b96 0x2dc36f831683ef 0xc4c4bf81f712aa) (w 0x23943ec8a4d143a 0x273446388f111ce 0x26bc0ae802513aa 0x2dc207858c816f)) (q (w 0x248a05bc5430992 0x16c03f8dc503a2 0x130c1548445027a 0xfac2a1845d197e) (w 0x133c04d82a283a3 0x72402d89551246 0x352c77f8d55014e 0x23c44bf80c30ffe)))))) (q (q (q (q (q (w 0x2f5c09e88c70626 0x116c2c58b9f139a 0x8f40ae80b703a2 0x1c4d787270a86) (w 0x13ea04dc9d303d2 0x1b7436d818d109e 0x30c66c86751d56 0x232450e822112fe)) (q (w 0x37f418987d9149a 0xe9447888e711ca 0x2f3439783970746 0xfd44eb89cd17ae) (w 0x2e8c5f38a670bba 0x275417184ef1d9a 0x2de2a1823d004a 0xc4c02b80c31715))) (q (q (w 0x28743c383971bfa 0x1cbc47388e5149a 0x136c4eb85dd0e7e 0x324c5398cd50dfe) (w 0x117426480b7001a 0x26c5d682a9173e 0x150c39381e9135e 0x944ea818f1376)) (q (w 0x24f4122815d13a6 0xc7c4d08167063a 0x2de0858f2e8137 0x42e4bf8b5b1d9d) (w 0x59e4e080031369 0x6364a780031299 0x22e11c8d1d0115 0x55c5d18b9f197d)))) (q (q (q (w 0x11720c7c7270a86 0x150c0ac81e30552 0x9bc17a41d18e4e 0x8ae1b98f2f03ef) (w 0xa8e2cf85a71299 0x92a152c3451371 0x13740bb42cb8416 0x1dd4448865e82ef)) (q (w 0xc4e34c864d0e0a 0xc4a18bc85d1b8d 0x40c7a04313843e 0xd1643984fe8637) (w 0x2f2454284b31451 0x27d21b8c1eb19e2 0x304c1b8837986b6 0x218445f8fb90466))) (q (q (w 0x1fdc3fe87ff153e 0x1c40f5810702da 0x33c41df888c86e3 0x3b3447f89a8870f) (w 0x193428389ba87ab 0xfc41ca443f8d32 0x1a643268b57162e 0x34233c9af072b)) (q (w 0x1c1438b83d5087e 0x1934694878b0f1e 0x184c6d087b90d32 0x3c4bf8f19076e) (w 0x25fc78c846687ab 0x3c644d74467801e 0x1236007897f0917 0xfd44b58b4f1341))))) (q (q (q (q (w 0x346958d350923 0xf54233848d11fe 0x1e2c19187050e2e 0x1ee434c864d1a52) (w 0xf561db86131b42 0x1c5c47f83950019 0x2752233c64d0e0a 0xbbc44943d587aa)) (q (w 0xc941ea893c85df 0xf5427a8eac87ab 0x12361ea86131562 0x61c3a98a430235) (w 0x1934382871711fe 0x3c189825f04ba 0x34d4248843e8237 0x5742b2811b001a))) (q (q (w 0x34a43098323091a 0x46e1ea86990c9a 0x5763a984f11a9d 0x1dd435b8323043d) (w 0x57422e83e31a5a 0x576171800f1486 0x186a189c6bb1c25 0x69415182e713fa)) (q (w 0xa163568dcd050a 0x6941518b670c35 0x197c13f820904fa 0x1ecc0ed8313050a) (w 0xeec07183e30bae 0xda434c864d01da 0xc8c1ea855513aa 0x3c4bf87050c26)))) (q (q (q (w 0x29c422b831281db 0x1c043ab805904be 0x34a4007871701da 0xc8c17186990c9a) (w 0x10e458640598e0a 0x16422d845914e2 0x46c695800d02ba 0x1a6432687050e2e)) (q (w 0x38429c405987aa 0x115c36980e70f26 0x13bc69b87010fc6 0x141c5d6800d05c6) (w 0x1c5c02c85490a7e 0x1a643268d290e0a 0x1ce43ce405987aa 0x135c5a68aa90a42))) (q (q (w 0x19343828717010e 0x122c4ea40e18d32 0x153429f80e7927a 0x3b6007897f07aa) (w 0x24745f4824703d9 0x27544b5892306d2 0x25fc3ba82170412 0x13cc2ac8221001e)) (q (w 0x1adc3828a7109ae 0x1a2411a83ef1a5a 0x1c5c0038457083a 0x3b422c864d0d32) (w 0x46e1ea80590012 0x2fbc08d804f0199 0x3b420e8689046a 0x2b6c3ba82170046))))))) (q (q (q (q (q (q (w 0x1c5c22b804d07de 0x184c34c864d0e0a 0x13e02c8007076e 0x19340278b1701cd) (w 0x3c4bf80590d32 0x13e426e89ba81db 0x167c173890314d2 0x3b42a689d5135e)) (q (w 0xf5c63d865f0d5a 0x1c140278b0d162e 0x1a64326800f12fe 0x164003800907aa) (w 0x16604384d6809f 0x13c2b0855501cd 0x13e007897f07aa 0x2e2435a827d1965))) (q (q (w 0x1a643268a4701c2 0x26841b8896a81db 0x46e007897f0646 0x1b3c0aec30b16dd) (w 0x275c08d85490632 0x26ec49e89af01da 0x1934694800f00e6 0x3b6192804f0d32)) (q (w 0x1dc447f8b570019 0x1b4c12e8e130ece 0x14dc28384e704ca 0x3c19187050a7e) (w 0x46e38b864d0d32 0x6960078093009d 0xc940d28a4f0235 0x1a643268d2901da)))) (q (q (q (w 0x13bc6a7404f809e 0x19342838c7b05c6 0x13c4c840ed8d32 0x2e1448e8b2e809f) (w 0x115c00383b48237 0x1dd45868281043e 0x193438287171a5a 0xc7c02741a58d32)) (q (w 0x91e2a289c4809f 0x1cfc17a8a490ebd 0x26bc4eb80c306d2 0xb44ea897f1322) (w 0x1dd41048281043e 0x3c1928d2d0d5a 0x15140d7402d863e 0x11744e281af8f62))) (q (q (w 0x99620a8d2d0d66 0x149437f852b1bf9 0x1e0404384d71552 0x19343828265005a) (w 0x34b43ba82810d32 0x1e3c1858530805b 0x1a1434480e11b42 0x38632686990e2e)) (q (w 0x384538824702b9 0xa0401686890d0a 0x193438b8d2d0eea 0x974189402d8d32) (w 0x11743c684191762 0xc2c5a884150a56 0x1c1438b8da1060a 0x14b400786990c9a))))) (q (q (q (q (w 0x1c5c5d683ef048e 0x38601686990c9a 0x57620c8b9f0f71 0x183a132c3ef08b9) (w 0x384c12f87570f62 0x335c277847f0e02 0x2b34132800d07e6 0x141c6d0830302ba)) (q (w 0xb4007831f0e0a 0x33e43438d7301c2 0x1a6438b8685082a 0x2ec20aec2470c9a) (w 0x3b412e824d0f16 0x1934382865f1c26 0x3b66d0800f0d32 0xc4c538825d1761))) (q (q (w 0x11fc4e287b10fbe 0x91c6d08b6f01da 0x1c5c01680e102ba 0x3c34c864d0e0a) (w 0xb7c4aa402d809e 0x33c0fc897f135e 0x13cc00487e30116 0x12bc233870109b6)) (q (w 0x61c69a830308b6 0x2ec413a86d319ba 0xc4c12e825f04f6 0x1c5c3d889d51b9a) (w 0x1a64192864d0e0a 0x3863568da1001e 0x3b64db80730f71 0x2522070c47f01c1)))) (q (q (q (w 0x2a7c5c982f506d2 0x25fc085816d0fee 0x7240fc893d0217 0x112c045805b019e) (w 0x115c25784670fc6 0x1b4c66e81871a6a 0x97412f8bb104ea 0x384c13f82090062)) (q (w 0x27540708a3f0cbe 0x193438280ed0f62 0xc7c34c83251b42 0x1b6467d4031801e) (w 0x368450d80308117 0x113402c81a48063 0xe5422c847909e6 0x1a643268705161a))) (q (q (w 0xa0410f80230012 0x8e3ba800f1a5a 0x16603987b1136d 0x3861b482311279) (w 0x24c44c485fb0825 0x161c31f81c901c2 0x117456784f11a9e 0xfac2058437001a)) (q (w 0x1c1438b83e707c6 0x1f8a070c97f0c9a 0x1c0423384f30012 0x116c189825f0eae) (w 0x26ec070841d08ae 0x8e418180ed13aa 0x1a1c3428cf9022e 0x368402c80230062)))))) (q (q (q (q (q (w 0x19343828717064a 0x8e18f800f0d32 0x97c279875715d9 0x116c1f983130012) (w 0x156c78781a508ae 0x1a1400787050aa2 0x1c5c34c86870472 0xc601189c50c9a)) (q (w 0x353a02cc4a91e1d 0x240c384f30606 0x116c18987e304be 0x1a24538823508ae) (w 0x1a6432687050e2e 0x3862ad8551001e 0x974709847f0625 0x156c0d280e11762))) (q (q (w 0x3c34c864d0e0a 0xc60118031138a 0x1c3f184590041 0x290c38280590016) (w 0x154434c864d19f2 0x18042e040598ab6 0x30c1b4817681c3 0x8244bf8991135e)) (q (w 0x1adc422865f07ae 0x1544382879d169a 0x2b1c49540c38f56 0x46c08540ed935e) (w 0x197c10480ed0706 0x37e4065819f08fe 0x13cc004808f01c6 0x18ac38080b50996)))) (q (q (q (w 0x30c31386230f26 0xc1c070845d009a 0x1643448d350606 0x27142a8855b0f56) (w 0xc45218cf9010e 0x1a6432687050e2e 0xc7c4ea802d0046 0x26ec007897f009e)) (q (w 0x157c4e24031805a 0x13c01680230062 0x8c19280928047 0x8c2007c00f005a) (w 0xc8c007402386d2 0xb61de80e8801f 0xc6364841504d5 0x20ca026c4cd0c8d))) (q (q (w 0x22c178404f86da 0xaec15a813280b3 0x17a40ed8c7d0792 0x23e5d6833a8117) (w 0x584611829710fd 0x23a45a1409381ea 0x1c4299813d13c6 0x17bc5308afc8187)) (q (w 0x3a60e981b681c7 0x3b60028e4b13a9 0x2c02085c5cd17e9 0x2b3208bc17900fa) (w 0x14fc284411b8bfe 0x112a0aec70709ce 0x5de224868b0a3a 0x167c1b482ef0fa9))))) (q (q (q (q (w 0x67e0a9800c830f 0x335a0d2c6c91ae9 0x53c66b419f833e 0x13a45d9414f833e) (w 0x38e0ed80e2833f 0x253a0dbc7a50975 0x387c66242318ba6 0x11c02981768473)) (q (w 0x1360fc804c808f 0x262a029c1f901d5 0x262a075c989000a 0x2c0a0bbc98d0a8a) (w 0x308a123c6c90c16 0x2db2126c16b01ea 0xf5c11b404d809a 0x9962e3832a84bb))) (q (q (w 0x9ae38187b10e75 0xcb440780071695 0x1a8c2b0800f02fa 0x2de2003cdfb07ce) (w 0x163c28642758e32 0x9ee3a785bd0e16 0x3c38a86010b09 0x15cc566815c84fb)) (q (w 0x27dc2548b0284ff 0x289a142c71f0c16 0x1684686429787e2 0x48c64042a38bba) (w 0x48c72842df8a82 0x1cbc0a283cc85df 0x1cbc47289f9077a 0x19c08181688607)))) (q (q (q (w 0xc1e6078830860b 0x2a12185c6e51cb1 0xe940d5837b0152 0x186c30b857704e2) (w 0x1cfc47e89e71592 0x297447389fb0b3e 0x239450e8c3311de 0x37a2054c5ef0e5e)) (q (w 0x162c11c41ab8812 0x32402588f48627 0x326255809d165a 0x392134c5ef04d1) (w 0xacc06440e58132 0xc0e2f483028193 0x9462ab83e704a1 0x25fa18cc6ab12fd))) (q (q (w 0x165424f412d825a 0xcb66118ae88657 0x142a19dc5e509ed 0xdc609185d107da) (w 0x30521cac3690fa9 0x29621dac45b0c12 0x24c41c43bb962a 0xeec2d18b49028a)) (q (w 0x308440582f08127 0xeee1e283c9051e 0x2cfa1dec6e51805 0xd9c59e81e50db2) (w 0x77c07f8c20879b 0x33ec133834687ab 0x99e1b28b830792 0x25fa1a3cb871a95)))))))) (q (q (q (q (q (w 0x49c4bf43898712 0xbfe17f897e824f 0x25fa1f1c71112fd 0x4bc4bf411f823e) (w 0xfbe389897e825f 0x25fa16dc2db12fd 0x8744bf42198432 0xcde1728336843b)) (q (w 0x25fa10fc2e5043d 0x2f644bf438d871a 0x102e5a3897e87e7 0x25fa209ca8712fd) (w 0x37244bf441d9526 0x4a6094897e886f 0x25fa1c9c2e50725 0x2a444bf44399442))) (q (q (w 0x11661728edc887f 0x237212cc2e504b1 0x3e44bf446785ca 0x1ce172807281f3) (w 0x211a245c2e50a51 0x29fc4bf448d85ca 0x127e5bb897e8923 0x432255c70d12fd)) (q (w 0xb94121410d85ca 0x12b6256897e8487 0xbca098c2e50261 0xb9412842f385ca) (w 0x13f436f89dc84a3 0x1cba00ac0150026 0x3c4d642e59742 0xd0c21944af9362)))) (q (q (q (w 0x6c17a434386f6 0x23c43ec88e7021e 0x6cc0d88bcc8037 0x130e10582f48867) (w 0x1bd437d8c8b0d15 0x1054305834d0d92 0x12bc00289b8869b 0x139c3878ade882b)) (q (w 0x1c7c64b44c98a76 0x362c06e8dd88997 0x181438f84e70ec6 0x13a06ec53b0232) (w 0xc3c3d1404f86be 0x1bdc29886c900de 0x1be20787230a5e 0xc3e273853d1851))) (q (q (w 0x217c4fc87f90059 0xdac7b5402d90b6 0x20fc43f802d1bce 0x16942cb85e703ca) (w 0x1f146078822805b 0xe6c7b5882f0782 0x379c1b58cf10a46 0x7940168489080a)) (q (w 0x3cc411402d8bce 0x2a7c4fd805881e7 0xd7e6678d2e80b3 0x2642202c73f1ded) (w 0xaf447344898136 0x2b32266c3750e5a 0x14ec7468d91173e 0x293411644cf89ce))))) (q (q (q (q (w 0x82c7df422d953e 0x13ce381857c89e3 0xda41b38231137d 0x13e623786b08463) (w 0x13f61b4876119f6 0x1cba284c7730d75 0x13e47b0451d84d2 0x95e47389fb04ae)) (q (w 0x86c33282870065 0x82415e89d48437 0x1c3c01f86bb0cca 0xa1e4dd872d11ce) (w 0x2722118c2311315 0x13e61b488af0b8e 0x2614266c4cd1291 0x82427c898d132a))) (q (q (w 0xfc58c86bb0cca 0x164438782870462 0x275c39688e513f2 0x27641b48a1e8463) (w 0x1cd44ab42878b22 0xa1c45385d3138e 0x8c44de899313b6 0x115c1fa868f09b6)) (q (w 0x1bec10d88570212 0x129c47c800d0e1e 0x113435184a9081a 0x37ec0be83e7088a) (w 0x26c2ab86f709ce 0x142417f4231884a 0x86c118821d01f2 0x103447c800d0212)))) (w 0x1bec37f870f08ae 0x37ec0be8557088a 0xf987ce 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,123703179010133),(2,16979255381),(3,75263528436851446637600916),(7,2040039),(10,841892317138354110433968857093),(13,1697903792789823493),(14,1720444884026662977),(15,544758906216522944908151144581),(16,77077544378092645520654468),(17,4686035992508765741081),(18,16980385985),(19,105562780344361),(20,693323801554271511112816205844),(22,2576106208142118839890548996939801),(23,66498963746517840032841861),(24,9445881510652360188111),(29,572010483352567861),(30,66527433515093),(31,139102516093015),(35,574474001738252496559116836999),(38,633902377437140877203553362065),(39,1842040971433844782),(41,77379554481080116186423441),(43,7969930299079092658311),(44,126035128867268016761905172),(46,3568500362472524113080327141714204949563457540),(49,12101532537847171063878),(55,77077544396112542662516937),(57,1139537709519003701),(58,138551418126388),(62,65287897924442826694860933),(67,140203303690415),(68,99135717629532080812924953),(69,7140200499893041555766133372977193),(71,8523368657784918917252),(72,68725181423645),(73,170157302256687482083804767214922434347033),(74,9887819639268466335748),(75,1153060607928680605),(76,1711436584253612092),(77,1581128),(82,1148557009174143191),(83,1261030437330010129),(84,572025880273756245),(85,1581108),(88,113945944534679554819080245),(89,1139547059529613432),(91,4686036011203349512252),(92,18135842811238431282331656),(93,9445881505704490549398),(94,9076811512392852299977),(95,1040449725517078681),(96,9408852905719624179910),(97,334873742567327671813788356026367459196953),(98,106389051217816168939388937),(99,11806479192864413949969),(100,569512871704839009955736592433),(109,119860794851527),(110,1148557008301646037),(111,1148557008301678808),(112,9445881510652964200638),(113,572010484359241776),(114,63144820480370397701593158669098778656),(115,9298113859840010362933),(116,38386863053417298377515028),(117,1139528367697559616),(118,1531277205459083284),(119,4464440864347389108244),(121,3468379716619109343251),(124,7859263349284746633369),(125,1787975784867209222),(132,990909029500002452),(133,77380587521266241588404369),(134,9003029034197264212021),(136,15717068780756244143063044),(139,534838459797035636284502196369),(140,1148541614467752086),(141,8302039254097997709509),(143,117107988783156),(146,73752444949314405024342149),(147,117108257234996),(148,86321663098932),(150,117108525670452),(151,117107988668468),(152,702645114753835061),(153,7139717694815128776633433838682144),(154,117655865196629),(155,7261830580099695241453638150062086),(156,1139548159443836989),(157,1148557009912176828),(164,14648255077280830267396),(165,37480131907821365579317276),(166,5172623585254309380679531505172630),(167,8523395679932774555780),(168,114859759342613973703311405),(173,38388007003775638369280070),(174,1121517267924459716),(175,9076811516241478590662),(177,1139523419156750481),(179,9371959417022582866041),(183,9445746396616157946009),(186,1720444885033271343),(187,9187455935386055524416),(189,13909408048607880814645),(190,110511187443849),(191,631415919036265033522105000068),(192,16979533911),(193,130306759336135),(194,4612231007312170688537),(195,126039076547078578135113781),(198,8301998720048258031644),(199,1013428127350202515),(202,703187724824897537175839735820),(203,513186687580872898765867060572174262935560),(204,3320765255821773955076),(206,66800826099900788803485832),(207,9002997515050206601364),(210,9445881510652964102334),(212,1139538264241840329),(213,65289927291497307480203399),(215,1139547610023682263),(218,2576175541247426891920736891863065),(219,77078356174465470442488028),(222,1139547610023633044),(225,10551960982613844467731),(226,1139547611433017545),(227,1261055726365909000),(229,1139547610023633084),(232,1013428127350202503),(236,139103322218702),(238,990909030104375449),(240,1585336894333091865),(241,9076811514592278274183),(244,123709488275657),(246,11806353092076122742801),(247,141304358510688),(249,8117526769666905841817),(251,11363685274753373151252),(254,4464580475936643088413),(255,8302021239699487768724),(256,1441187619047645213),(257,9445881502405955821775),(258,8301994186211859808392),(266,8117540287063797244057),(268,11611185204),(270,11074052148),(271,774711505958502453),(276,9445872504552818409685),(277,114859316629765052390809620),(278,15384998935372755279892),(279,10330559516384881221654),(281,12986944723789791436832),(283,940927525705171359821822599188),(284,70125999554385140944257157),(287,1253440),(288,4612231004015917965384),(289,4949492319301976595413297863655477),(290,1581096),(291,77380661434359820211380431),(294,983009018693428305447843184661),(296,70125815064418157159718965),(298,140204712902849),(299,13910484410567083122741),(300,702645110458195989),(301,216057927548972),(302,940927525704851573461953716244),(306,9003024536647970824339),(307,7708108024104677745792057365340192),(308,1697926886628008001),(309,9335174032859749687512),(313,76171514123198172359172303),(314,9187491979034535583942),(316,9187451443338951557268),(317,76472749431401102286930054),(318,1153061709051338971),(319,9335174017465445949646),(321,9298280545261616537801),(322,77380661434343326463181007),(324,71333560125763489279221905),(328,108211478896886720404004943),(330,13208337187766832455727),(331,9002984003701568602245),(332,31434469571377318393446417),(333,1148554809278390473),(334,628947897159993720095716720790),(335,83568588398613),(336,99135754459968181027012613),(337,1004369243867357213),(338,1139537163924217958),(339,37480131907821365780660252),(340,1013428127551529110),(342,40878426359450087458611458900663386260),(343,77077507516126396958646406),(344,36572699560744258008981508),(347,141304358772860),(348,175926222905361),(350,15385147558008749203492),(351,136349710483520),(354,59243416400319521383055493),(355,959381083329470617),(357,89464347812965412529029128),(358,85770296270901),(359,1384500),(360,14021056788617746849869),(361,1892404),(363,1261055726097432584),(364,732948758678933967724783665156),(365,1466420),(366,4612068869479248314397),(367,66498963827611773672071321),(368,8322211925),(370,70124929224341864514494484),(371,14020088505352482988085),(372,1153061709118423233),(375,959382182841000089),(377,623993416772075996859885322293),(379,812186592599899358982828531782),(380,11806479192864682352657),(381,139102583955577),(382,9408965503957450997947),(383,9002857882567748780084),(384,77077323035185856701276317),(385,4612231007314452742169),(386,10330505473188882989061),(387,17531121683041232512786438),(389,1130524467044843668),(390,9076798001593164652711),(391,1148536116775346377),(393,574474001996506921287833665669),(394,9150598488138068787264),(395,1873567268337057817),(396,1013428127953821748),(397,27203708975707365537128454),(403,9408852906269715611783),(404,9408979014756534509774),(405,4612122917624860950560),(406,983009018693428305447843151877),(407,11806488200064943915055),(409,16711688216),(411,1116998271979683893),(413,12986944724889437282336),(414,27203967239142594794635270),(415,122608030015634),(416,9408979023552627589277),(417,945885326617274931470811078664),(418,1481734860644581396),(419,475416127657131489626027114516),(420,130870721258093759498174490),(421,4464440867097980248089),(422,1148545463832207567),(423,572023677492101145),(424,68010194893611054184792209),(425,42540427931309181564561080287042699421),(426,5192918373956085552022920585994445),(427,38387896201692564689485856),(431,4990007617582904262690735348285575),(432,539807146797449369332682391687),(437,11806208965891655467037),(440,972894631258988697),(443,12987768889119206875161),(444,11363577191111498047513),(445,1720444885033164879),(446,968378385436033159),(447,4612230989719984799776),(448,139100905914525),(449,105562780213273),(450,1261025489527685125),(451,122113314269277611119419424),(452,103915459944500),(453,9445746397715736666272),(454,139100905775156),(456,4381530375597318538182288185958533),(457,1135012671898640437),(458,4612100396326712680468),(463,2535558721303479567159450793091080),(467,9371594577066536214561),(468,1044958823038181577),(469,1148557008704118973),(470,65289410570969868984828037),(472,1315075283132653589),(473,31133049971391630768676889),(474,77078097834465200302645448),(477,53175367036407343559691659083895799828),(478,138004548583588),(479,1819489987679658030),(480,10330568516987066195975),(485,980563370873363775201135149088),(486,37782510824075525559132180),(487,557140121105158536195325821085),(488,123709756711113),(489,8523395679382079217814),(490,96725429056282854917644313),(494,68010268698602296885616785),(495,812186592599899355134134648836),(497,2007092),(500,9371905340287721914396),(503,16443416628),(505,7969952822025031721012),(510,864774697848930337),(513,113945870729686114034425881),(514,945824578020953225473837973548),(517,968391031027605556),(521,117107988676660),(522,9335088446873300566118),(523,8302007728900203028615),(524,76473634987712128990503090),(526,9445872513899069415476),(528,15976668343616533692441),(532,1253416),(534,15790975927630359339028),(537,4686036011203080495127),(539,990909029500002356),(540,968391031362986036),(543,990910129816936500),(544,446471402992809861226161458272917132615698),(545,76473118361778427094761673),(547,102762089251001896586608646),(552,240188780772654411993527296020),(553,1842001386330562566),(554,224306412503116),(556,864795044049289269),(561,123622995624112820179902484),(563,7084410015748688412725),(565,490931946432856068),(566,14093884498192760496175),(568,7268562140733347536921),(573,6491064345282606308354490246627353),(574,693272114071840245364245659673),(576,53174799220548119434362350888550662169),(578,67103315993873461336522897),(580,589888),(581,5756068781163868618805),(582,5111711971772292256281481385705525),(584,8117540287063797563444),(585,12544348973408069525572),(586,1153058410315055305),(587,257520848090864494397089906696),(588,76775866388575340004229286),(590,68629144009654251201440942259461283910),(591,972894630654926900),(597,1148557008368713780),(598,1139508573870653492),(599,116556286443604),(603,12987070831176427241489),(604,1000292125585846135098672791584),(605,77380661434359821083853020),(606,123324453689184882979864620),(607,99136381680793537099407385),(608,76170886807767536089759877),(609,11363464594522804396052),(611,1040455223410811033),(612,8302025744948517314766),(613,9408839394920943370390),(614,3894608918976774203491583271542820),(615,9335160510514854535318),(616,7261734054629726982670368962789446),(617,38387859353240412939878429),(619,77078024051996352979517612),(620,93089686452797546451582982),(626,9076694405056497369223),(629,14610114072242869862441),(632,89464532510094128935411720),(633,1148557009912299708),(635,12986944728737727979552),(638,114861382656092460143779884),(640,20771641863224013772063733229627645984),(641,8276109586725004828985677803298892),(643,1044962122311327879),(645,990910679573102740),(649,77380587629354832205881492),(651,1261055727976554521),(652,114860570999345522087223366),(653,517287690242321588260938783469957032673312),(654,69827109331009),(657,10330361346456203501573),(659,1148557008301646014),(664,999917878962077846),(667,1153058409375523029),(686,36573843430019113010192416),(691,4686035992510108016665),(693,1540282755446259737),(694,4464575984433589985302),(695,1017930627264356516),(697,139103053717710),(699,114860939934234693262360653),(700,99135754491495030840303621),(701,36573843357963168239656985),(704,68010268680586249578455185),(708,126457259958377),(709,1040455223679312073),(716,1711436586065436741),(728,67299104185161602566683815973759426581),(729,1148538315932745878),(731,117111478452310),(732,115461677011617815458734142),(733,49183545422630311219567994331426078726),(740,4464548950739721256985),(760,9445881518899636953303),(761,1261055728781828116),(771,1148557008704381135),(786,38386973855492675073212436),(790,1148538315999994006),(794,118210989629524),(807,10330415394599735599109),(808,1463717709329129476),(816,129757942939812),(831,5071206587893929989214439466221718),(847,10330505479785952755729),(864,38387490413869084560539692),(866,693314432194693046494177009689),(880,1139529467276009619),(922,572010483352510493),(931,122060220833945),(933,85770296336469),(941,37783470306992030017298452),(945,1139534415213011077),(959,1540284404713701401),(975,1153061708313116862),(982,12544222866021097381908),(991,15503515688),(994,218254266122244),(997,222652312633348),(1004,3547445),(1007,9408961008055076266200),(1010,124834577955048838641868832),(1011,12618036865012607639574),(1012,3318031),(1013,8560262142083443753095),(1015,3252501),(1017,3318037),(1020,3449113),(1022,3514649),(1023,3547417),(1025,1153058410315129033),(1026,1153060607122374684),(1027,3514653),(1028,3547421),(1030,3547423),(1031,574473699433001609407595872390),(1032,12618144960200965808201),(1034,3219749),(1035,3252517),(1037,3350821),(1039,3252519),(1042,255041944922882352690147565590),(1043,3481897),(1044,3547433),(1045,77077839584549018143350918),(1046,118207768879236),(1047,217707194990636),(1048,222105241501740),(1049,224854020571180),(1052,232759023736076107084845989908),(1055,222657145061452),(1056,1153060609606656157),(1057,188022595969049),(1060,31131979875570177766735876),(1062,1253428),(1064,490934144717930540),(1065,2398360480549699772420),(1066,31133234447846165530746900),(1067,1148555359906676908),(1068,4612230989719984816164),(1073,3547457),(1075,140202699579596),(1076,3318085),(1077,4686036011203483729982),(1082,257520848090832965900827885576),(1083,3481929),(1084,3514697),(1085,32946770778245046251143196),(1086,141304224751712),(1087,217709342736460),(1088,3318109),(1090,4464580475937112850464),(1091,4686017987456105054240),(1092,2039832),(1095,9408979025751449460929),(1098,1873515038850056200),(1099,1441187618913329169),(1101,1044959372659425413),(1104,77380661434359820144066734),(1110,1153061709319626924),(1111,1134992872366907445),(1112,3468379739159299039239),(1113,762589200042650530362150666244),(1116,68010268680581851062206621),(1118,762589200042650530363560067078),(1122,140202833862860),(1123,206716307038249),(1124,3383655),(1126,126457259827241),(1132,4464580473187864035348),(1133,609136020865056176127402901638),(1136,9335174032859749687509),(1137,4464580475937247166496),(1141,2629913),(1142,4464580466589988864008),(1147,4686017987456105152544),(1149,1139531116745236676),(1150,1711437685778645084),(1152,14647106647829904506884),(1154,7084252354570109820981),(1157,10330505479785952739345),(1163,15975119076206586167301),(1218,1013427027301343385),(1263,12618036868861838114889),(1264,12618036870511105556559),(1265,240188780329932554224498057238),(1266,4612100396326712680473),(1267,1720444885033271358),(1269,762589200042650528713487319046),(1271,28412966809682178847457288),(1272,11806479192865219412000),(1275,9408812373322977894598),(1276,3383639),(1277,3416445),(1281,222657480679500),(1282,1153061708313116883),(1283,66498963579883003948712076),(1285,11806488233050628333593),(1287,117108525670534),(1289,1148557009912430812),(1290,9445881522748330311893),(1291,37783396443444093938540564),(1292,9408839395470833500310),(1294,3383679),(1298,10330469437794794242065),(1299,9002984003701568995476),(1302,572023678968537113),(1304,14020088513048997437500),(1305,1950091627557322772),(1306,4686035995257544867872),(1307,4095636601008770613294),(1309,983104),(1310,2988696837048477204484),(1312,38387453493361538668937248),(1317,977365238222078024),(1318,3416405),(1320,1824004580007124998),(1321,9003074081740625051817),(1323,85772108210197),(1326,3514721),(1327,29319919527907518755242016),(1329,11806479192864883712025),(1330,15827743316089871400992),(1334,968384434159108228),(1342,84627943648308485461057558),(1345,9187469457737461080260),(1346,3320765255823988736044),(1348,8117346605888185802900),(1349,1099002567047127213),(1351,2531449),(1354,4464580457792821952520),(1356,121510330744989),(1357,9445881522748867059900),(1358,70125667499474967975755911),(1359,3416373),(1362,7969952819276588228755),(1363,12013584516),(1364,17114325164),(1366,544971293066657824),(1367,4464580475937247068192),(1371,1720444883154198590),(1372,1585320401323090000),(1373,139103053660317),(1374,15384967400829514850324),(1377,10268893316),(1378,232759023736076107085114449942),(1380,563017031751532604),(1381,89464347903039054343880729),(1382,119861063303365),(1384,13208364209916567248966),(1385,972894631594893460),(1386,77380439947315850935247001),(1387,990910679572783237),(1388,9298258019017209553092),(1390,124825649627337670324174870),(1391,73752592545788292178264270),(1399,9187478466036428349572),(1400,6247586339162665093793586960834610),(1402,12544348967910376710169),(1404,1819489987679600669),(1405,1441221704109391897),(1407,257520848090832965900962103304),(1409,9445881522749001547998),(1410,1769943792292634630),(1411,10920940888539839766533),(1412,12987070831176427577376),(1413,3320792278522472734724),(1414,9298258019017209512132),(1416,9002970490152766119957),(1417,9076766449452570189865),(1420,12618144956902162448454),(1424,27808430103891370167140360),(1425,515041091128496350622567727240),(1427,9408979022453518598337),(1428,3320765255824928448516),(1429,2398315440155648008200),(1430,62870636653085369849487502),(1432,139104127500494),(1433,1711437685778513980),(1435,29319919527907518889558048),(1436,3579091735399373381661),(1440,1387141674538803220),(1441,257515709381291294091886379016),(1449,12581147876616525348872),(1450,8523409190731657134287),(1452,1261090910939324424),(1454,4464440851152645595156),(1456,309514328670786163637647212552),(1457,2039872),(1461,490941842641748012),(1463,1076479072627450006),(1464,513186687580872898765867060572174866972697),(1469,141304358969468),(1470,141303955308668),(1471,14905261979071758606377),(1472,2695449),(1478,1720444882952634419),(1479,127558852591782),(1482,89464975092337560468619289),(1483,15385147558008749203476),(1484,232759024215768019143231741974),(1487,9076811514592278274198),(1489,118761685827731),(1491,2039860),(1494,14429642884),(1495,1148555359034204353),(1501,1441187619047546897),(1502,6004321182859828933574743132520453),(1504,4612231011163079073852),(1505,4686036011203080978492),(1510,4686036011203080994878),(1511,9076811516241478590614),(1512,1135030266232430748),(1513,1035937873579024425),(1514,117661166788679),(1515,126455112474729),(1518,1013422626637553797),(1519,77380587521266241387331744),(1520,9408852906269715513494),(1522,572017632325673008),(1524,79169199677481),(1525,4686035992510108016669),(1526,6491004974942431212034074652164128),(1528,1139534415213011092),(1532,1720444885033214017),(1533,544971293200875552),(1534,572023677492002848),(1536,109959283810345),(1539,1720444885033214014),(1540,14093884498194371297303),(1541,36573585040478146920652820),(1542,1585320401323122720),(1544,12987079838376621506589),(1547,1585320401255964704),(1548,1261054627055607827),(1550,1148540514956067020),(1551,972895731106570390),(1552,96725429056282854917668884),(1553,1787969185918369801),(1554,65289669037080275546341511),(1555,999917878962176153),(1557,9335025395928628043977),(1559,8301940153461960220805),(1561,210015244501051),(1562,14647975849153043628057),(1563,10330505466592283009046),(1564,14130629332913497522198),(1565,31133160651856074234175506),(1567,1711436584052031547),(1568,9408965508355497582782),(1569,1720444884831576111),(1573,1121518367436087494),(1574,1040453574143418569),(1577,10330559509787811454981),(1578,886471457437845056170932953120),(1579,544953148775759880),(1580,9298280526568509481108),(1582,864760955564384281),(1583,89464348038143194538647559),(1584,1720444882952659003),(1588,1148557007630491841),(1589,36573843402994766265679897),(1590,9003002018100078477460),(1592,29319956358351318570876972),(1593,99135754491495030974652441),(1595,11806488233050628382752),(1596,25389360799404313821626372),(1598,1441220604597854240),(1599,1013431426824708302),(1602,77380587521267341637361870),(1603,11806208975238846586912),(1604,1720444884026400827),(1606,1819489987478298665),(1607,9408947493957323702462),(1608,990910129817288852),(1609,972895731106521223),(1610,1724914395572043808),(1612,108202698242201285109817351),(1613,74961222807599248751206425),(1615,19647332235236435579551764),(1616,1445673074249859080),(1617,76473561164703735578198173),(1620,12986944719391476154397),(1621,4686035998008135876640),(1622,1824027674583752780),(1623,38386973868998523199995908),(1624,1121517267924459668),(1626,12987070831177568526368),(1627,12987070831177568362525),(1628,9076798001593969721415),(1629,990910129816895621),(1631,981902929958609095),(1633,574471886044236158666949132424),(1637,9445872513898600054941),(1638,131407076245695),(1642,999917878962102407),(1645,66498484090639526938181777),(1647,871608923411475773052359835680),(1650,1121518367771648213),(1653,1585320400450560032),(1654,1148538315999994054),(1655,3407993),(1656,11806488200064071442464),(1658,4464580493531580956704),(1661,14020088513050138124341),(1662,1076486768202145926),(1663,123709890928846),(1665,4464580493531446640672),(1671,864776896872185889),(1672,206716307038281),(1676,117106310848599),(1677,37783396443450693290033181),(1681,4990042280206309504225034221305990),(1682,218254736023556),(1683,213859374194732),(1687,9076770979996407218326),(1692,1842020078028251140),(1693,6936816844380297962602180143947780),(1694,120960709206217),(1699,972895731307823239),(1700,572025880273862718),(1701,4464580457792821968916),(1702,9224480056519031406770),(1704,9003002018649834406021),(1705,9187469459386929922181),(1706,1261037034668236822),(1707,12544222866020157857817),(1714,8117540287063193264261),(1723,11363577191111095369757),(1728,8302007728900605714580),(1731,9335178530960543547549),(1733,9335065929974743187604),(1740,9002984002601856114836),(1741,9408960992110882447510),(1746,9076798002144061571207),(1748,9445746396616224137297),(1752,77380661420850670529659086),(1753,1139528917520589001),(1754,1139528917520195737),(1755,206716306792489),(1757,70126220906298579530875015),(1759,1130525566757953671),(1760,1013427027636887700),(1762,544953148775776264),(1763,1441221704109490201),(1767,972894630990479507),(1777,1040449724912705683),(1778,9187469458837173674137),(1782,1585320401323089952),(1783,4990042282019735149658621567631494),(1784,4464580493529634553916),(1785,4686017987456105054225),(1789,117111478493331),(1790,968378385436033174),(1796,96718677692073663508422681),(1800,517280375533267470266346813816649917022214),(1807,123709689569481),(1810,1139532205316579349),(1811,14020088513049064284205),(1816,15385147558008279416877),(1817,16040902799),(1819,3800466176181677662233),(1820,4612231011161266962461),(1821,1148541614467629209),(1822,544953148775776276),(1826,118211795820692),(1828,14093884498193632993367),(1838,9445746396616225054880),(1845,12618036865012607426579),(1854,15385147574503101579341),(1857,85771571437601),(1858,109957673000977),(1864,67103352950413652806238343),(1871,123709689569425),(1879,86321931657350),(1887,66498963705999737574629509),(1889,21762140573662811898560516),(1894,122060287959187),(1904,64987179116064012466552977),(1913,963883583378350217),(1917,4464580466589988847624),(1930,1842007985816510510),(1931,31131795439656287464644612),(1932,4612122914324849532953),(1936,864788446912544809),(1937,11806353092076257017881),(1939,10330568534581466963993),(1943,1711437685778645052),(1944,572025878662881333),(1946,12987079838376689066064),(1947,15384967400829514850329),(1949,1531339877957410836),(1953,1387177408666705956),(1957,19647184611749197334495236),(1958,8194826371813296623778414306050073),(1961,871608923411475771952847912968),(1962,1480737233094692327419541605974025),(1964,99135754491495030840434713),(1968,1711436585125765173),(1969,990910679573217413),(1973,1819524072808636460),(1976,13208422760010325221414),(1978,102770058298488782395449373),(1988,732949363142068955020605325318),(1989,123709890871453),(2001,426008),(2003,12953264180),(2007,10920940892388331790341),(2012,11363487112520941248532),(2020,1148522370530853014),(2024,1148515773058433174),(2031,217707664891948)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2611128 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc744c984cd1329 0x81a10dc2090b22 0x2a2c066821b076e 0x120c0bc8665043e) (w 0x14142e885cf0b86 0x1541c886a30d1e 0x1a6c273842300a2 0x155c1f38445089a)) (q (w 0x1c3c426810d02fa 0x37ec27480f908ba 0x2722066c2c70df6 0x1cb474188e700b2) (w 0xe2c4e988af11c6 0x2aa459186110f6e 0x1541888171072e 0x5c61db80f10846))) (q (q (w 0x2652103c6d90ebd 0xe5c4cb898b180e 0x28741888fd1063a 0x1bfc378872d11ca) (w 0x1acc0b882bf09ce 0x90c0f986ad0d6e 0x213408680cd0212 0x1174211805700aa)) (q (w 0x1a3c351869b01f2 0x1c3c163844d088a 0x1bfc378855707ce 0x5f427384e90df6) (w 0x11dc2ed40579bf6 0x17a4532842c819b 0x169c07cc375039e 0x1a8c4ec89c712ae)))) (q (q (q (w 0x139c4dd84b104a2 0x387c066810901e2 0x1aea086c4e900ae 0x15bc529821308f2) (w 0x15c37d83e70e1e 0x48c00389d282e3 0x4360b884e7021a 0x12244b5836903d9)) (q (w 0x5c639688f110c6 0x29740b88ab91241 0x27544e2872d11de 0x11742628b0d0d1e) (w 0x1c3c212859108ee 0x12c427386fb07ce 0x43427480571c3e 0xdd42d38b9682e3))) (q (q (w 0x1cb447389550437 0x1a3c118c9d5138a 0x42412881f301e2 0x15c70f83e702e2) (w 0x1122084c10d09d2 0x1c3c3538a530306 0x13a437d855707ce 0x43602b8dfb02fa)) (q (w 0x1bec22481a901b5 0x139c17d89d282e3 0xf9c08481710d46 0x13a402b817d0aae) (w 0x265a084c10d1bf6 0x23bc52e8f35074e 0x3e9c4e2872b1a06 0x5c64dd85910962))))) (q (q (q (q (w 0x26ec01f8fa70f79 0x1a3c4e981710f32 0x131425084a30892 0x11dc003845d094a) (w 0x4340848437024e 0x139c0be80571c3e 0xf9c37886f709d2 0x2f42003c5571bf6)) (q (w 0x15e23b84d505f6 0x26dc4a7821b137d 0x10342b982308213 0xd8202bc057088a) (w 0xf9c1e885c31c3e 0x37ec006807903ba 0x1c3c2ab8007024a 0x5c62628c24821b))) (q (q (w 0x6720c1c1c91bd9 0x2ae2028c44500a2 0x27140c180510962 0x29740b885730212) (w 0x15c39688e711de 0x1e42c880f10aae 0x15e34d8dba80a3 0x11142b9857f0199)) (q (w 0x54c20881ab0a62 0x142084c0790aae 0xfcc190810917ae 0x43403c805715a6) (w 0x155c0928dfb001a 0x1c17781dd0e1e 0x3e44ec405187ce 0x3c419289c712ae)))) (q (q (q (w 0xfcc25085731376 0x434084859115a6 0x155c0928dfb001a 0x1441f382ef0e1e) (w 0x15e00381dd0962 0x112407cc6a313a5 0x34028807900ae 0x1c3c2ab81251bf6)) (q (w 0x113202bc3e7000e 0x1e4028805701f2 0x4941f38dfb001a 0x1e00385570e1e) (w 0x323a028c05509c9 0x9a439940558dde 0x373a07cc69300af 0x47c0064109823a))) (q (q (w 0x324c086ce450872 0x27aa08ec4e70a7a 0xf04229411f844a 0x86417f412588c6) (w 0x60e2f78c3282e3 0x2eb20cec60b1599 0xa1413f41ab9976 0x7ce70f863c83bb)) (q (w 0x8965fc83a11929 0x15720dbc715036d 0x41c48542318856 0x41c12e8f368487) (w 0x33ba128c9fb06d2 0x151c6134187830e 0x9d40f1841e84bb 0x238a0f1c7190a8a)))))) (q (q (q (q (q (w 0xd5406d4269990e 0x36e37b852f0c7a 0x2dac428849b1911 0x17d42fe845484eb) (w 0x310c1468f70850b 0x178c0ed8500850f 0xafe5f582e0851b 0x78e007845b03c5)) (q (w 0x38c2163c21d05fd 0xda407242ef8db2 0x1c6413540e5891e 0x7ca190c5430d46) (w 0x150c30287a701be 0x228422c877881bf 0x1f2c1c341f38e9a 0x7ac4f843558c9e))) (q (q (w 0x264449e89c513aa 0x1afc2fb849c86c3 0xdee50e89f906f6 0xf721c3c3f11759) (w 0xb3c4b5438b8a86 0xe463a08a30859f 0x4ce0998ceb18e1 0x18141848a051431)) (q (w 0x33321d3c7ab0a8a 0x15141d3830916de 0xe40884309801e 0x4621a842f0022) (w 0x270201cc52b1f91 0x1a22088c9b5000a 0x26421d3c6871056 0x103c06043d181ce)))) (q (q (q (w 0x239c3ec82508183 0x2e2128c72f11e2 0x1e1a05cc10300ca 0x218c28d43f39872) (w 0x297447389fb11e2 0x11e4222441f91de 0x124c170442388fe 0x10d6349803c885f)) (q (w 0x2732191c32312d5 0x1a944b54437801e 0x11666f1800c88af 0x139c6d9827b197d) (w 0xaec419427b8822 0x3c541e283c90736 0xa3c459446399e2 0x218c3ec83c507aa))) (q (q (w 0x38f455688f1006e 0x3fc1b3872f18ae 0x4060808a1687ab 0x24aa23bc1d31f45) (w 0x24e223cc1cd03a6 0x247a241c1db03a6 0x124e49089250006 0x6364a7803f0319)) (q (w 0x3f65ae80fd0561 0x126e09e82211bf9 0x17a442183851a75 0x144224ec1d5028a) (w 0x129638580f10ae6 0xb8213ec7ab04f9 0xa9420a44c595ea 0xc36379830c854b))))) (q (q (q (q (w 0x17c203ec1f100f9 0x1c7412344158e3e 0xed638f83b4848f 0x6da037c60b00dd) (w 0x3c6d841b78e06 0x135665a82e0899b 0x223a272c1e911b5 0x90417044f98e9a)) (q (w 0x125e2f284968483 0x134a026c1f90099 0xa4c14341f9839a 0x1661b48058850f) (w 0xba149c71d074d 0x7c408b40098012 0x45e200837a805f 0x36a00ac1050029))) (q (q (w 0xcd44b540db8dda 0xb26164896a820b 0x25aa19ac6a912d5 0x1a9c4b5437b8d3a) (w 0xcc6198896a874f 0x25aa03dc07b12d5 0x85c4b542138426 0x20e041896a842f)) (q (w 0x8ea129c25312d5 0x8f410f423b847a 0x23611e808c843f 0x3cba11ec23d066d) (w 0x303219bc37309e2 0xa0410f44018b2a 0x5ea140c6630cba 0x5ee42c872f0db2)))) (q (q (q (w 0xaf615e8b1105e9 0x1d7c2c886d915e1 0x82433286ad0eca 0xaf64fd870f057a) (w 0x1c7c30282af02bd 0x95c1e542af83d2 0x3d43e587c5191a 0xf0432788d3117a)) (q (w 0x1ffc4318369024a 0x239c4fd88f10fb2 0x27ec04c841e824b 0x2974310848f11ce) (w 0x7ac442409991de 0x94e10982528797 0x315c47880131465 0x3fc1b3872f07aa))) (q (q (w 0x13021eac1df0027 0x2092260c21707d6 0x11406744d3828a 0xfc152404581a6) (w 0x2ef2039c51500e6 0x207c0a4800100d2 0x3d0c1d882f080d3 0x205412d836305aa)) (q (w 0x2c61d080b0819f 0x35920a4ccff1ec5 0x16fc0bf425b9532 0x5fe187825b19da) (w 0x1bfc37d814d0a61 0x55438f80bf081e 0x41c72289aa829b 0x174456f43b181e2))))))) (q (q (q (q (q (q (w 0xed46cd84f188ba 0x14062738707001e 0x139c383860b09e1 0x14160958aee89e3) (w 0x14143838387144d 0x140400783b509e2 0x139c0ee44f1938e 0x102e1f8840a83bb)) (q (w 0x226a280cd231a5d 0x85e1bd864d042e 0xa02282c5d31a79 0x139c28042818df6) (w 0x2c6058872e8a03 0x238a284c3631681 0x15b44ef81bf0366 0x6ce39788e513f2))) (q (q (w 0x6fe3df837b171d 0x308a28dc6d50ebd 0xa0454145219cd6 0xa0638386a307ce) (w 0x15cc3048b311429 0x37ba292cc6909f2 0x14a638f8605064e 0x3860d280e108b9)) (q (w 0x1c2435a82130cbd 0x14b61bb89a08a57 0x297447887ff127a 0x16244d7873311de) (w 0x26ea299c429138a 0x33f4297454d8302 0x1e743cf86f71b7e 0x26467a454f8e3e)))) (q (q (q (w 0x155e39983690b3e 0xa3c16180cf1075 0x7ac704837f04ce 0x27ec47887d910c6) (w 0x2dba2acc73311ce 0x151c19480a502aa 0xd0442088c4814b 0x1c7c4ea874d0f4e)) (q (w 0x1ad45f643418a66 0x1c24456839708f2 0x1e9c3a683290a4e 0x25041ea89588a4f) (w 0x23c443183410a4e 0x14cc2c484290e66 0x1e9c2e6804c8683 0x149c1ea818c8a4f))) (q (q (w 0x24dc4ea82430926 0xc39483410ad2 0x1ccc47887ff0a66 0x13f20c6c5890852) (w 0x9bc107881b11a6 0x279402c875b05ea 0x23c43ec893d020e 0x239c4fd83690036)) (q (w 0x1624214818d0e66 0x63616789a11322 0x26ba137c0031375 0x1cf427e418d831a) (w 0xe5c693879d119e 0xd061b481d311c6 0x11020ecc1d90975 0x210c56e855d0bf2))))) (q (q (q (q (w 0x1a440a281d30ad6 0x39ac477887907f6 0x110668888e513f2 0x24f20c6c2450319) (w 0xae441744938806 0x30640a18d251d86 0x29346108015802a 0x23c447388630ffe)) (q (w 0x7ac3978c571c7a 0x24f45478379020e 0x30841bc80148573 0x1ffc5268015820e) (w 0x38f447888e710c6 0x12ee083872f18ae 0x12ea15cc2b91321 0x1cbc47887d903a6))) (q (q (w 0xae44c689390977 0xae6214818d084a 0x2f42c882591e75 0x1c7c19480df0b9a) (w 0xfac0788236817b 0x341d380830982 0x27ec4a08cd51d9a 0x37c21284ba81bf)) (q (w 0x23c43ec85430c0a 0x1ccc4738a4d017a 0xfac17289d481bf 0x3b341d4800d0652) (w 0x1a3c2a1860519aa 0x37c0c6893d020e 0x26440c682b90852 0x214402c40df935e)))) (q (q (q (w 0x83c0bd42b98a12 0x31f47ef8851102e 0x239c4fd87d904ce 0x40c39788f110c6) (w 0x20ec16184b70572 0x17241e2828f019e 0x7ac13388ef14ba 0x218c47389fb0fb2)) (q (w 0x33e1b4872f11e2 0x27144dd818705c1 0x9bc06f81350d1e 0xb4455c413581be) (w 0x3b44f080191652 0x27ec4fc8a5d085e 0x239c47288ef149a 0x137421282410e5e))) (q (q (w 0x262c4c689d50b3e 0x4d44c7831501d6 0x37e06f818d0e52 0x26ba075c3eb0589) (w 0xdbc08040df81be 0x37e06f82ce8203 0x186c24782d10519 0x1d3420e41359a06)) (q (w 0x83e2d1841e82f7 0x1d3463484151995 0x307462042418f52 0x3440698e33013e) (w 0x34c3058c4081a7 0x37a068c0d11c66 0x34e0c684250136 0xe206fc4291279)))))) (q (q (q (q (q (w 0x14ac55484d70dfe 0x2e3c043864d0e12 0x275201cc7bf06f6 0x271406980391e32) (w 0x26ea0c6c0df1322 0x37c4e28f1905c2 0x27520c6c18d1322 0xe406f837b04a2)) (q (w 0x634137899101a6 0x13bc023800c831b 0x103c0608be10472 0x632023c5430b16) (w 0x2aec2ec40c1848a 0x13e45938a9b0c12 0x1ea412383ab0e12 0x30416980d2831b))) (q (q (w 0x18143d381d88183 0x30606089ae81a7 0x7665578b7f11c5 0xe641ce8c8d0971) (w 0x8cc675883f03b2 0x29740ed89a1182e 0x2714119c73311de 0xca11cc0c117a6)) (q (w 0xf9405083591d7e 0x3abc55685d505fa 0x32fc2048a6d02fa 0x3b342988cd517d2) (w 0x18b43a680c1090a 0x342019c1550a96 0xacc1cb808503e2 0x7b444283c51246)))) (q (q (q (w 0x117455d84b10272 0xcc2ee860b0c3e 0x1d342a581550c5a 0x297447888630d26) (w 0x3044e688c711de 0x3f7c15a8aae8067 0xde461a8fb9105e 0x2554019893d053e)) (q (w 0x1ffc3ec8a4d1eea 0x1a4c46388f111ce 0x8e406081db139a 0x216241847a8067) (w 0x144dd80331389 0x275434985568067 0xcc06081db139a 0xa8c4aa4033938a))) (q (q (w 0x26ec4c8824109f2 0x124a002c033000a 0x27544638991063a 0xcc06089cd000a) (w 0xaac11d4005938a 0xce02887a31f92 0xf3c1e180c91245 0x2aa40fa83691776)) (q (w 0xcc4aa8991072e 0x1bfc2768091175e 0x9740aa89d50dee 0x181438f80a51c76) (w 0x2f407789a08067 0x14614f893d13aa 0x3c5c15c86c30ce5 0x23642d48b6b0dba))))) (q (q (q (q (w 0x279402c801b0722 0x1a4c7dc805106d2 0x27ec52688f10fb2 0x231c47288c911ce) (w 0x2ea028c29f127a 0x7bc1d78a7d027a 0x144050c9910912 0x23c43ff86050c26)) (q (w 0x218c019893d118e 0x1406088c711e2 0x9bc0024033939a 0x7c466d40058066) (w 0x14607d88b28067 0x1df2052cc010465 0x108c4aa83811576 0x177422e82351672))) (q (q (w 0x53437484db02fa 0x2fc1e985b300de 0x1d34207854b1bc6 0x6344c8406f82aa) (w 0x14060806f014a 0x762037c9d5138a 0x1f143e58c211fbe 0x50c03288630fb2)) (q (w 0x352c54a88f1027e 0x106205dc1d50e66 0x6a422e8609061a 0x2c4c1a6864d0e12) (w 0x122420780bb0d1e 0x1c740ea8b5d1342 0x2754037829f127a 0x1be4e280050182)))) (q (q (q (w 0xbc0be868f1985 0x152c6f185570062 0x76c3de80f1081e 0x1ca41db8395014a) (w 0x27142cf8759000a 0x304037809112aa 0x36da018c23f02aa 0x24f407384890806)) (q (w 0x271403787590062 0x1c2406940318182 0xb32037c71d0c0e 0x554316845d17ba) (w 0x151c0a789d5098e 0x11c60040918c0a 0x242023c0c10d1e 0x246002803100de))) (q (q (w 0x6c55e8b5d08d5 0xda402c8fb903a6 0x28447887d911ce 0x23c43ff829f127a) (w 0x275402380910e66 0xc4309860500de 0x1222002c0050182 0x27143478697030e)) (q (w 0x26ec001803d05c2 0x1172002c0c1000a 0xdb47ef403196aa 0xf8c1c48170808f) (w 0x2463d3817a80df 0x2712050c0051099 0x297447887ff0a5a 0x2964e688c711de)))))))) (q (q (q (q (q (q (q (w 0x1ac042826d1df5 0x2714491802703da 0xb1a013c93d1322 0x3f241be8bad0252) (w 0x9b41cb82490442 0xb6c1e580851e46 0xaac6fe406b87c6 0x216554885704c6)) (q (w 0xe3410c86b50511 0x27542cf81348177 0x27540b18026817b 0x27142ee8867196a) (w 0x87403f80ea817f 0x2140ac8bad0252 0xaec05d882f0672 0x9c03582b3056a))) (q (q (w 0x264423b82db186a 0x1d3406089c5127a 0x2fc4148005071a 0x23bc52e893d014a) (w 0x231c47888630ffe 0x264423b89cd0d26 0x2712013c0c1000a 0x1882035c991017a)) (q (w 0x355c2708037147a 0x1eb41a38a950b42 0x1ac0138a5712aa 0x24f462980a5084a) (w 0x29344fd8a5d0142 0x23c447388ef0ffe 0x27144e68693118e 0x144c884770182)))) (q (q (q (w 0x14055800505a6 0x21245288f4c804f 0xac463e814306da 0x314c41488630d26) (w 0x23c43ff807102d6 0xde5ae80f7118e 0x11e442804717f5 0x11c1598c2f17d1)) (q (w 0x150c66a8ecd001a 0x275461a80371342 0x1a4c23b86050122 0x273446388f10ffe) (w 0xca201bc84d127a 0x26844ea82b70052 0x295c4aa8b5d0202 0x231c47887ff006e))) (q (q (w 0x213449e89cd0d26 0x9c06082d308ee 0x2ac4c84027800a 0x2732013c005004e) (w 0x26ec01e869305a6 0x160608005004e 0x4ca013c05f0f89 0x144d740299612)) (q (w 0x1d7c2d48850800b 0x9c43ae40378ec2 0xd8c61f40479592 0x3f7c0138dc480bf) (w 0x214a013c0f510a6 0x194429406b9f5e 0xdf203fc16d1c7a 0x354124800d0442))))) (q (q (q (q (w 0xbfc0898211043a 0x20a455683591f5e 0xb6c1f1873311e2 0x146c62a408581e2) (w 0x83a048ca8510a2 0x2141dc8091089e 0x349c3f6881300fe 0x239c4fd88f10ffe)) (q (w 0x10041cc88e51192 0x1ccc4778a5d03d6 0xdb45564085873a 0x19469240918576) (w 0x2b2050c16d1c7a 0x70c06c81c10bda 0xe12052c1131a4a 0x317c0528b070936))) (q (q (w 0x28407882ff0412 0x23c440688290ffe 0x1fcc16d83e30e66 0x9a050c82f0fd2) (w 0xe5c042807f0c9e 0x24439988f10ffe 0xad4092402783b6 0x2161cc813280ff)) (q (w 0x2eec512806b014d 0x2c240cc406b8582 0x23c43ff8c3719d6 0x23bc52e81d50802) (w 0x23c40388917014b 0x2b3425240a783aa 0x10ac5ac84ca815b 0x1b47aa40bb87ea)))) (q (q (q (w 0x219c13d852e80db 0x14f4273871f1b66 0x3403d8444817b 0x127c54c80cd14da) (w 0x14f427384390922 0x18a05fc45d07c2 0x4ac0a58bad1972 0x30627384f50316)) (q (w 0x3261fa81ab0a71 0x34600287471279 0x52c06080c900c5 0x13d430f8d030ae2) (w 0x23bc52e887909ce 0x22ca031c9550e66 0x4fc03387cb077e 0x30846a58c570286))) (q (q (w 0x1ccc47887d910c6 0x2074363813680cf 0x1846118b0511ae 0x3d463683d70862) (w 0x2ec2ae806701e2 0x143c08ceb00c6 0x232447887ff0e3e 0x23bc52e887911ca)) (q (w 0x174c0f580130e66 0x27344d0801312aa 0x143ac870b059e 0x4e06f81eb0b12) (w 0x1f6443182670681 0x1ccc47389fb11e2 0x4c3de89d5059e 0x7ac2c4871f0e52)))))) (q (q (q (q (q (w 0x8c4033401381be 0x1ccc47887ff02da 0xb3c4e689a1015a 0x1824305800509ce) (w 0x23bc52e85dd0c3e 0x1860f585890e66 0x1844ea8559059d 0x4c2ee861f1d0a)) (q (w 0x1ccc4778a5d03d6 0x26444e280df0b12 0x34f454c89548027 0x24f4030c9d5030a) (w 0x1ef420a80bf0852 0x4c05e830f0e52 0x262009c9c5000a 0x29741b78cb70b4e))) (q (q (w 0x2ec150406391de 0x5ac54a819718f2 0x14273871f09ea 0x23bc43c88f10ffe) (w 0x248c2c089548133 0x26444d0869f1aaa 0x162439988f10ffe 0x128408c813d01a2)) (q (w 0x14ec273852902be 0xb3c38f8013000a 0x26c00940ad848a 0x2b4212800503d2) (w 0x18e0f28062815b 0x14e47e4841b154d 0x2fe3df871f175a 0x3064ea80390159)))) (q (q (q (w 0xa2064c217017d 0x38241478c7d04ce 0x26444d0836103d6 0x1f6443180ad189a) (w 0x297447389fb11e2 0x1d1c068873311de 0x3044e28759000a 0xa41d780c88053)) (q (w 0xa600280ad09ce 0xa408c82171759 0x19fa014c005015a 0x1a1c006879505c6) (w 0x19345d680bf0a0e 0xa434782170e1e 0x2b4273871f0f7e 0x32fa014c2cf000a))) (q (q (w 0x96c0bf8a6d154a 0x3712056c30f0a7a 0x40c07a885300da 0x1f644fd806704ce) (w 0x23c4473828f10c6 0xda4397837f11c6 0x3063878296817f 0x389405d847118d9)) (q (w 0x7ac5ae8b7101e2 0x24f412a870b1322 0x139c38f89d51342 0x1d1c39988f10ffe) (w 0x3260148c01000a 0x2f600280bd13a9 0x2f605e80c91389 0x1ccc4d080a71279))))) (q (q (q (q (w 0x143a380291802 0x6144aa40c9817a 0x14f429780ad127a 0x1d1c273871f0192) (w 0x2b64e280bd000a 0x2f4c4cf802718d5 0x2f63a3893309ea 0x4f42568aa909a1)) (q (w 0x2dc40b580f10176 0x12ac23b864916ba 0x23244ea8991139a 0x36dc47888e50ffe) (w 0x1c7c49e807105a6 0xb6c002874709ce 0x2b44d080290d2e 0x2ec27c80748177))) (q (q (w 0x36940864075815a 0x1c7c03a80bb8a7a 0x1d6056800509ce 0x29400085230131) (w 0x23c43ff807103aa 0x26601486970e66 0x2ee273871f0175 0x22141e3839d009d)) (q (w 0x33ac22a883f191a 0x218c34b840118fa 0x23bc52e8b0911e2 0x24c423b80c99b6e) (w 0x1405687470052 0x26405680ab00ea 0x323204cc0ad00ea 0xd6479182b50142)))) (q (q (q (w 0x31f403580bd004e 0x20a43ff886309ea 0x2f4c399806311e2 0xb4c4cf84770122) (w 0x1bc55487471266 0xb6c031894b025a 0xa41698bd30e66 0x2ac4c34027800a)) (q (w 0x1d405d8099004e 0x9e4e280ad000a 0xa2031c36f01f9 0x1401381e91802) (w 0x1d65aa814880d7 0x252204cc4130181 0x171c1f7847901fe 0x191431f850f0f5e))) (q (q (w 0x12fc0e480f10962 0x1ffc43c816b02d2 0xf5c6db88f111de 0x139c068834b00e2) (w 0x46409e853b0052 0x1d1c38f815f07ea 0x1d2014c027000a 0xaf203ac53b09ce)) (q (w 0xe5c3ec83f100aa 0x1cb447188f111ce 0x74c03a85290952 0x1ac38f815f06d2) (w 0xc9c08c8157001a 0x1d1c499853b09ce 0x7a406e8029134a 0x354202ac005004e))))))) (q (q (q (q (q (q (w 0xabc0d286e519fe 0x343d78baf075e 0x139c193811902ae 0x15404c406b8a76) (w 0x34014806b130e 0x46429d832702ae 0x14273802703d2 0xa63d48524804f)) (q (w 0x1401480390025 0x324201cc0270c0a 0xe44ea4055959a 0x297413381328073) (w 0xe6443187d913f6 0x23c447388ef073a 0x1ae1b487331be2 0x2b34331821309ad))) (q (q (w 0x1a3c043870f0c9a 0x1ac4c84075800a 0x139c009807503aa 0x182c304845d08be) (w 0x9c30280df0072 0x18144e28245000a 0x74c05f4013804e 0x15040938d988073)) (q (w 0xb3a035c3ef09ce 0x165c1dd40138026 0x14344aa80f106ce 0x12cc2c8870b1b6a) (w 0x187c30d89d51322 0x117422f85dd09ce 0x218c013860b0c12 0x23bc52e88f10fb2)))) (q (q (q (w 0x150400986970e66 0x36d44a44075800a 0x1d40ed81cf132a 0x3244c84075800a) (w 0x73c1b889488133 0x150403a809903b6 0x182c304845d000a 0x361a03ac013004e)) (q (w 0x1d34252835908fe 0x27544c882b112aa 0x145ae864f01fe 0x1a5c39988f10ffe) (w 0x2b60f583fc8143 0x24f405680990141 0x117400284e700ea 0x4c013860b0c12))) (q (q (w 0x27542e7805480eb 0x2b45ae809901e2 0x1403a806b127a 0x9c305860908ba) (w 0xa44ea406b8026 0x2552014c06b000a 0x346c49e859105be 0x18242ee80050c36)) (q (w 0x23bc52e80270c16 0xa400986970e66 0x139c54c82148053 0x142a080270c16) (w 0x24f401481cf12aa 0x3c42c880548053 0x17740028b5d0c36 0x297401386090c16))))) (q (q (q (q (w 0x1a5c014873311de 0x271401481d50026 0x4e4d080270c0a 0x4a014c3691209) (w 0x15649e8005000e 0xd7a035c1db1a1d 0x4b42098a6d019a 0xf846cc849f0922)) (q (w 0x1d629e84391b66 0x11746d9806100a9 0x14013860b0c12 0x1d400940558026) (w 0x139c38f805507de 0x182422e8605000a 0x18144e280270c16 0x9e4eb8013804e))) (q (q (w 0xddc49e405580ae 0x23c43ff8991063a 0x15439988ef14ba 0x118c22a40559342) (w 0x1862f084b50c2a 0x219a03ac32313a5 0x1e9404cc74d1082 0x1afc52040a1836e)) (q (w 0x21ba056c5eb0966 0x26205dc407160a 0x33943ac89d716fa 0x2f669e89a08133) (w 0x219c0f986b908cd 0x284c0db84f30f4a 0x2fe3818719001e 0x122c0988d3d0a01)))) (q (q (q (w 0x3461268c9e819b 0x34409f832d1a49 0x1fe452e8ceb10fe 0xda4704885f10c2) (w 0xdec32f40d183d6 0x3561da819c81a7 0x214a06cc59f135d 0x17b43ff89e30c9e)) (q (w 0x21454288bf0966 0x3441cc839d03d6 0x346105839e810b 0x1c45b0820b0109) (w 0x37406a89a681bb 0x3c429f800f1e62 0x356672815d1962 0x1a5403880d10109))) (q (q (w 0x274c06a84af1332 0x1d42cf85a30b2a 0x167c31a40858b22 0xfa44a14085810a) (w 0x32c41f688671e62 0x2144d78ce502ba 0x16442cf85a713a6 0x220464680e2810b)) (q (w 0x3460a585b50966 0x344153846910e9 0x218c3ff835481a3 0x24440a1813f01ab) (w 0x1d142ba8ab707e6 0xe841ad80ad01a2 0x1a5403881eb0076 0x108441740ad8bde)))))) (q (q (q (q (q (w 0x7415a891101a3 0xd941ad86c117ca 0x87a00ec1eb0076 0x7c4770403b871e) (w 0x37e21b89d281bb 0x26604c80a11369 0x36d449e80ad0179 0x16444ea80990316)) (q (w 0x1cd44aa4099935e 0x16441db80bf13ae 0x21403a809913aa 0x275a04cc0df13a6) (w 0x2862c889d50142 0x22242ce85930039 0x2642d089550142 0x37c4e9808500ea))) (q (q (w 0x32c46a980cc803b 0x1c6400784e70a7e 0x9fc2538d46810b 0x21f429f85370452) (w 0x26bc6728cb1141e 0x2866f289ae8133 0x26600e85910131 0x17741b480e91271)) (q (w 0x34f427889ca815b 0x180c08d40ad815a 0x3c40ae8ce5015a 0x2b64ea853f1962) (w 0x18f410180db0999 0x2f63d5827d0c0a 0x26405080ad135d 0x271204cc01d0b22)))) (q (q (q (w 0xd641a940a1803a 0x2b2c417822700a2 0x83454f882706f2 0xa643fb87fb0416) (w 0x25c4d0828b0486 0x9ac34781af0642 0x14c4918be90e32 0x24f4028c7b10a8a)) (q (w 0xec1de4053853e 0x1acc420847517be 0x2b540b7845d17ba 0x1ec40d7805303ea) (w 0x151413584570a8a 0x3c2c889cd0142 0x3a201dc0990e32 0xda42ee893d020e))) (q (q (w 0x371c0388ca080a7 0x8da04bc9a103a6 0x3454f89fb07d6 0xf247668cd510ba) (w 0xf743518be903a6 0xda449e8107012e 0x2f2029c0530a8a 0x14c4eb8545001e)) (q (w 0x26401d89d50b22 0xee19183250142 0x19ca029c085135d 0xde436e8f170d82) (w 0x1fd454f88c91aee 0x5b4105820d0fee 0x2682042c0711656 0x166c2d580850642))))) (q (q (q (q (w 0x3c4e6893d12aa 0x1514135868f04b2 0x2fc4eb84790e32 0x27141db859113aa) (w 0x164402983230e96 0x76192803b003a 0x1d8c3938bad099d 0x2d8c00e89d28077)) (q (w 0x14e06c89d4803b 0xc6a042c3730985 0x274a04bc3f907fe 0x180c264401d803a) (w 0xf6c2bc40998bfe 0x138426f8c3a8143 0xd8c1b9882e815b 0x2fe1d08624817b))) (q (q (w 0x56117801502d9 0x22fc30d80e50c41 0x1ff43ff89fb10c2 0x2c245b540cd8fee) (w 0x27ec45f80850eba 0x17ac3fb87ff153e 0x1c4228816d0bc2 0x5d405e40858e7e)) (q (w 0x1ffc50e8c371a4a 0x78465588bf116a 0x2f60ea81030bde 0x1d7426f83d916d5) (w 0x29344fd84fb09fe 0xf6c1a280a081b3 0xaa45cf845c8143 0x103c18940db8a86)))) (q (q (q (w 0x38e4168c1e81bf 0x39615684ef005d 0x2e5a074c547082d 0xcc44c840eb81e2) (w 0x12cc475806081f7 0x32ba030c45102da 0x31cc30c84e107fe 0x293443b88bf09f6)) (q (w 0xf643fb87fb0ffe 0x2840388b2102da 0x111c36d8c988143 0x12cc52688c909f6) (w 0x28421387f70fea 0x7540388b2102da 0x27344d0829f0143 0x233429f89af127a))) (q (q (w 0x2d4c27f40fd801e 0x232456884fa8203 0x109c3fb87f5149a 0x31ca086cb2102da) (w 0x293443b84fb015a 0x1c408087f70ff6 0x151407e89c4815b 0x274c00e807513ae)) (q (w 0x1af408680ac81fb 0xd6409d88671606 0x1c640b687f7045a 0x2b608380710f4a) (w 0x23344d789cd03aa 0x14fc49e8101801e 0x43418f83d0821b 0x2b2086c9a10a7e))))))))) (q (q (q (q (q (q (q (q (w 0x27944e440ad8906 0x270c18f8177015a 0x43449c899d1356 0x151407e8075119a) (w 0x3c00e85150a7e 0x389465840ad93a6 0x1e940ee40fd81e2 0x7ac03080c2821b)) (q (w 0x1c438c831f1322 0x18607e89d709ce 0x233403083b50219 0x2844e64061801e) (w 0x275a050c107001e 0x1844d780a10202 0x212030c00f119a 0x2d8a042c0bd03aa))) (q (q (w 0x2754038816d019a 0x2e0461b40a183aa 0x366c1fa813d0862 0x9e41eb8acd13ee) (w 0xed40ea80a101e2 0x3c466808513ae 0x21627389d500e2 0x2144d781070141)) (q (w 0x7403a893d00c2 0x1864d080ad13a6 0x2bba042c9e51321 0x362c3b185c50132) (w 0x262050c4e7138a 0x28d204cc60318fe 0x275c4aa899103be 0x33942e3831f0052)))) (q (q (q (w 0x27544e281e30132 0x184056801d0142 0x2252014c93d13a6 0x41c1b381df045a) (w 0x25542e680508143 0x41c18f89910142 0x1c400789cd135e 0x18403a8029138a)) (q (w 0x212028c9d3003a 0x1444ea89af063e 0x24f401489d3003a 0x1844e240299342) (w 0x1eac184854e80a3 0xa4028800f0c0a 0x274c19289d3015a 0x32fc2518c4a8053))) (q (q (w 0x34f447d85730886 0x15242738c2b07ce 0x1865cb831680a3 0x2a6450782730fd5) (w 0x2862128488810b 0x391435185490109 0xa2042cd3d07ce 0xa7c05f40ad8142)) (q (w 0x1a8c3dc8051135e 0x184c2a48719092a 0x7449e81eb076e 0x275c05689d30052) (w 0x27541b4806080a3 0x26bc14f89c50642 0x7449e89c503d2 0x1444e98029015a))))) (q (q (q (q (w 0x19404a405193ae 0x349c0b2861d0fc2 0xdac06381b90376 0x21741e681950322) (w 0x25543fe880714ba 0x22bc4ea842d172e 0x184c722808501e2 0x1c642a484950f4a)) (q (w 0x12543d283d103d6 0x2841db85490e32 0x18414d89c480c3 0x7403a8051127a) (w 0x274c19289d30052 0x20bc2fd8068803b 0xc0423a830a8053 0x1c3c069405185d2))) (q (q (w 0x18610486ad0c9a 0x1960f583671589 0x19343df837b0d0d 0x1f6408f8674810b) (w 0x8b444c86dd1196 0xdd42d684c505ba 0x25617084dd020e 0xa9c22a845308a1)) (q (w 0x35445240ad896a 0x2bfc0a080ad1022 0xb842f388b113de 0x1c434a849707f6) (w 0x1f9c17840ad83d6 0x1fdc3fa8a9f13f2 0x21ec3af40bd82d2 0x3d2a05fc73f1666)))) (q (q (q (w 0x87c33040c38736 0x2cb402280b4818f 0x12341c98277013a 0x734112409d834e) (w 0x2b0c132802e816b 0x7d422d80090e1e 0x2609189850aa6 0x24f418f84d31321)) (q (w 0x274c4dd800f139a 0xc944d08955003a 0x744dd402f93a6 0x2e610680b8819b) (w 0x2cdc52f81470185 0x179c016806501e6 0xd9c03a80b913ae 0x1c49e402d8142))) (q (q (w 0xb6170802d135e 0x2dec4d785550929 0x274c01682e10e36 0xb418f806a805b) (w 0xb6066802f13a6 0x3fc10d87f70a2d 0xb406689d31112 0x2642016c9c512aa)) (q (w 0x2f2017c9d5004a 0x261c4c78071028a 0xdd40078075063e 0x274c07f80cd005e) (w 0xccc4c8402f805a 0xbe01789d300cb 0x1fec436887707bd 0x2e404a816d1a72)))))) (q (q (q (q (q (w 0x51c19188cd00e2 0x26ec4d08bd5104a 0x7407f81df139a 0xbc1b389d3001e) (w 0x24f419289d2805f 0x712017c02f00d7 0xb44e989d50e36 0xa0c24a4095805e)) (q (w 0x28401740b98ab6 0x2f63d584948143 0x275a05cc7ab0171 0x1d6405c8375016a) (w 0x2f415f89d6816b 0x1c6c4dd80b5135e 0xbc2ad80950142 0x255401689d3003a))) (q (q (w 0x2a0c37d8ad8805b 0x155438383e7089a 0x2566b28280805f 0x62c05689a10aaa) (w 0x27542e9800f139a 0x2682050c2e1135e 0x144c2aa8bd51732 0xd642ee883901e2)) (q (w 0x275c5be84f3036e 0x174c00789cd0142 0xb417089af13aa 0x7ac00e89d31376) (w 0x51403a89c51476 0x2682050c01d1376 0x28444440ad800e 0x397464240a193a6)))) (q (q (q (w 0x17340e582290336 0x1c6c47085510f62 0x2844d789d5037a 0x274c00e89bb05c2) (w 0x1ec00640a1805a 0x103454c407b8106 0x1ec0178449101e 0xcd400783e70212)) (q (w 0x17a44dd402f8aaa 0xcac049807b803a 0x268407d836903d6 0x3c4e680a117aa) (w 0x271400e89bb13a6 0xb44e9801d005e 0x2682017c0a10eb2 0x274c00789cd1c6e))) (q (q (w 0x22da041c01d1376 0x174430d8c5901d6 0x15543ac80950b22 0x12241b481eb00f6) (w 0xbc4e28083084a 0x1ac050802d13a6 0x197c544821e805f 0x2b5c5668e5d0e6e)) (q (w 0x171c28686fb033e 0x261417987070aa2 0x27ba035c12303ea 0xe0c0a28b431b52) (w 0x171c2a887ab009a 0x1ee01189d6809b 0x1361db8071009a 0x2334026806b1279))))) (q (q (q (q (w 0x26845b183b700ea 0x171c050875917aa 0x3c4e6802d005e 0x13600e89bb13a6) (w 0x4143ef807b1279 0x12242a88707066a 0x26ec0268095084a 0x7401785510b8e)) (q (w 0xb6050802d13a6 0x1224032810710a9 0x26ec4e9800f139a 0x271402989af003a) (w 0xbe01680a10eb2 0x2714017832501cd 0xb4050875913a6 0x26ec0118b62805f))) (q (q (w 0x8e4e980a1003a 0x1d440183b31341 0x8c4eb87150f56 0x273401689af005e) (w 0x744dd89d3001e 0xf7a007c9d31112 0x9144c8401d8086 0xb628e800e8047)) (q (w 0x8e4e289d70046 0xbe0078055135d 0xd2c66f80410175 0x3c47128c6d07ae) (w 0x23c43ff8b5d186e 0x36dc4778a5d10f2 0x6044dd802f0e16 0x754212800f0d2e)))) (q (q (q (w 0x8c6db80a713aa 0x3fc6054041801e 0xb2c4174043801e 0x60c3c183a50cde) (w 0x1f142f18745156e 0xf5c1a583ff012e 0x3d4c07880f518da 0x20a43ff864f16ba)) (q (w 0x21e44728a1d11e2 0x1c46db88ef14ba 0x174c0ea800f0d2e 0x6044dd802f0e16) (w 0x2554212800f0d2e 0x29c4ea402f8086 0x36dc02089d7005e 0x92a011c00f0046))) (q (q (w 0xbb443487cb003a 0x1a5c02f8ac91062 0x239c4fd88f11052 0x3c6db88ef10f2) (w 0x24f401189c4803b 0x2c2419d849c8047 0x23944fc88f10ffe 0x26ec39788ef14ba)) (q (w 0x3c4ea80230026 0x4c4dd807303aa 0x26ea017c00f0046 0xfec3bf40419a32) (w 0x27e401180131376 0x3c0178d1111ca 0xbe0a2856c8047 0xc142b684e31615))))))) (q (q (q (q (q (q (w 0x8c4e24043801e 0xfd46974023927a 0x14341eb86e30696 0x254a026c4e70a16) (w 0x1342e385c30062 0xc629d84e703fe 0x30cc1d181ad0691 0x2874478836305aa)) (q (w 0x3602029c73f11ca 0x240421840558a76 0xf7a02fcb0b10fe 0x18417a40658ca2) (w 0xb24129405980b2 0x2c01084e909ae 0xa4c04386c91de6 0x85c1bd8085037e))) (q (q (w 0x1efc38e864d0e1e 0x18610382f08043 0x1ae47887ff05ad 0x3a032c16100c9) (w 0x74c033407387aa 0xdec3df84990516 0x944c887230c9a 0x23a03ac00f0026)) (q (w 0x14ec27387630dc2 0x275403a89cc80f7 0x2fc44d740758046 0x1b2041c0f1020e) (w 0x2bec610816d1832 0x12644d7828b03a6 0x1a3c32687bf00f6 0x1cc4aa808300ea)))) (q (q (q (w 0x8c4ea80251322 0x1ffc43189cd0e46 0x275c39788f10fb2 0x2642036c00f0026) (w 0x218c03682451416 0x4c4eb872f11e2 0x10cc0b4406d801e 0x23c43ff8b5d00eb)) (q (w 0x1a5c00989d70e5e 0x944ea8071001e 0x26bc02a895480f7 0x1ec078810701fe) (w 0x1ee077800e80ab 0x171c01883870a15 0x3c408389af0a76 0x2644039895500f6))) (q (q (w 0x3c011806d00aa 0x26bc02c89cc8063 0x1cbc47388f10fb2 0x3c0c089d506d2) (w 0x3c62e89ba80ab 0xbe426c805c80b3 0xa4c491803503ce 0x218c326837b0042)) (q (w 0x1cbc47887d90ffe 0x26ec0c089d506d2 0x1644eb87bf001e 0x264402a810301ea) (w 0x26bc4e68425048a 0xc44dd80230006 0x1ac3974021801e 0x384202ac00f00e2))))) (q (q (q (q (w 0x23b417682eb0446 0x5d462185f7172a 0x27ec47887d91052 0x1cbc4728a1d11ce) (w 0x3d4038800f0d2e 0x16c446840598e7e 0x27ec7b0825708de 0x1cbc47289f911ce)) (q (w 0x20a400e8029001e 0x1cbc47289f911e2 0x40c038800f0d2e 0xcdc02c873f01ea) (w 0x239c4fd88f11052 0x1c400786970e5e 0x34ec1fb856a803b 0x117c02888430bba))) (q (q (w 0x275c3d783af01c2 0x3fc4aa85c7003a 0x184c02a80f10206 0x27e400189af139a) (w 0x6044ea872f11ca 0x3c9c4c8401d801e 0x23c43ff8021003a 0x8c01889bb0e5e)) (q (w 0x1d40b6401d801e 0x2bec14380668043 0x218c348808303a6 0x239450e88c911e2) (w 0x264400989d71a22 0x7401189bb048a 0xe44ea4029801e 0x1a4412289910052)))) (q (q (q (w 0x3522014c00f003a 0x8ac3608a85052a 0x1a4408b881102b6 0x14241fd88c913f2) (w 0x148402f4031801e 0x56c018887f0206 0x1f6434881171022 0x21e447389fb11e2)) (q (w 0x27e473583fb11de 0xc60078d1111ca 0xc412284411321 0xa40c0800313aa) (w 0xa6007801d0046 0x26ec4c8808301dd 0x3c0118181004a 0x844eb40258052))) (q (q (w 0x23c43ff86910026 0x8600780711a22 0x5a401081451375 0x1c468888f10ffe) (w 0x281a010c9d5001e 0x55c371802b09ca 0x142c2868bad02b2 0x19a429d84e7009a)) (q (w 0x171c0fd80f1001e 0x41c4d780ff12aa 0x194021402b8042 0x22425f829108c2) (w 0x40c01589bb17aa 0x1a442128021020e 0x23244fc88f10ffe 0x3444477887911ca)))))) (q (q (q (q (q (w 0x40c1584021801e 0x844c8836900f6 0x74014802513aa 0x7649e8023001e) (w 0x864e880131371 0x8e4cb80131315 0x964db80131395 0x17a40ea80c502d5)) (q (w 0x272014c1450efe 0x182015c45d013e 0x20fa018c37303ee 0x32a46088cad09ee) (w 0x1464281403983ca 0x27ec01e885105ee 0x239446489f911ce 0x3c39688ef10f2))) (q (q (w 0x10e419886d07f6 0x1222026c057001d 0x9c4dd4051803a 0x26840f489ae80ab) (w 0x1661a7800e80af 0x3a02fc1d30901 0xb40284061804e 0x26d40838014805b)) (q (w 0x269c039895b0a0a 0x218c00e8013005a 0x293447887d90ffe 0x7ac007872f11ce) (w 0xbec007401580a2 0x194002811080cb 0x8f40078015005a 0x3c3948051076e)))) (q (q (q (w 0xb60fc800e802b 0x2712032c3b11339 0x12ec00e801500ae 0x1534007801d0912) (w 0x28b44dd4015801e 0x1ca411e801480af 0x740078489076e 0x171c362401593aa)) (q (w 0x266c00989a680cf 0x256c009894e80d7 0x1ce00289b480db 0x3c00a80cf00a1) (w 0x23c43ec803080eb 0x389a018c8e713f6 0x17203dc9fb05de 0xda40e98c7d04ce))) (q (q (w 0x23c43ec87ff10c6 0x3c39788e713f6 0x1ffc2f980f50206 0x144007872f11e2) (w 0x3704039405d802a 0x2fa041c06b00da 0xd5c4fd85f50bfa 0x74c6e383a110ba)) (q (w 0x1cfc07f810706d2 0x20c0288075002a 0x3c402e800f003a 0x26da041c0ff020e) (w 0x1d400e808300ca 0xda402c406580ba 0x26ea02cc01500a2 0x214c1e2408383d2))))) (q (q (q (q (w 0x23c4018801b10c6 0xda4007872f1c7a 0x20c00289b503a6 0x19402c806b004a) (w 0x7403a805100ba 0x15200dc015001e 0x2552018c00f00b2 0x1ffc28b848900ce)) (q (w 0xc039872f11e2 0xc400e89a1001e 0xaec03f405180b2 0xedc4e2836103d6) (w 0x218c00d80150eb2 0x3c018872f11e2 0x24f400e848900a2 0x10a00dc429002b))) (q (q (w 0xa3c5e082670b5e 0x8040d981cd18fa 0x1f64431836903fa 0x1cb447389fb11e2) (w 0x6044ea401d801e 0x14c0a888328063 0x1cfc1d088f7050a 0x23c44318369001e)) (q (w 0xe845e688e713f6 0xda467d8bc308de 0x239c4fd800f0e7e 0xb601689548087) (w 0x1364e2804d1321 0x14600d82b5065d 0x22f2026c04d00c1 0x14e00d8fb900a2)))) (q (q (q (w 0x69c0518487018d 0x6c00a81f506b2 0xe845c640598b96 0x10ec21e805905e2) (w 0x22e400685dd1746 0x1c9c06d8079075a 0x7d42a3815502f2 0x23c43ec8015009a)) (q (w 0x3c39688e5143a 0xd44019845c80b3 0xce00a81f50a8e 0x98424386e91945) (w 0xcfc22e853504be 0x2c0748e910096 0x69c0d08033011a 0x93a005c5cd003e))) (q (q (w 0x7e00d82ed17d2 0x2fa444281d71245 0x5e402d80dd003e 0x23c441481f50a8e) (w 0x554007801b0e5a 0x7e02c804d002a 0x39401984c71f15 0x6c1d08bbb124e)) (q (w 0x151c0aa8727173e 0xda41ac801503ea 0x2e7c00d83590016 0x151c0aa81790e4e) (w 0xaa005c01503ea 0x3a7c07284c71f16 0x2e7c44b8043124e 0x7d42a381550e4e)))))))) (q (q (q (q (q (w 0x7c0058051002a 0x1cb44788863009a 0x6a015c00f0036 0x13bc6a6404397d2) (w 0x42c006876f05c6 0x1f407280770066 0x16e41e180431d3e 0x151c0bc8b9f0742)) (q (w 0x5544728a1d03ea 0x7c0058727002a 0x3c39688f110c6 0x184026802b0b9a) (w 0x2fa46f989228017 0x3c8200fc00f0036 0x68c057818904be 0x3a7c04f80cb008a))) (q (q (w 0x5cc22e85cb003e 0x14c1ac8727173e 0x1cb447888630fb2 0x7d42a3800f0036) (w 0x134074803501e2 0x454090800d02a6 0xb403080150016 0x2644007851500aa)) (q (w 0x3c03c8c008017 0x274200fc01b002a 0x1c8c015c9c30a3a 0x14c422584a3053a) (w 0x1a4c34780130822 0x540a9801b001e 0x3c00d8c01003e 0xae015800e805b)))) (q (q (q (w 0x54040800d1bc6 0x6c00786930026 0xd606f84588067 0x6c00786930055) (w 0x112c251829c8057 0xcc015840f07a6 0x3c0098015005a 0x7c54e402b8d1e)) (q (w 0xd44e6401f8d1e 0x1a4c34780db003e 0x554393801b001e 0x554393802b002a) (w 0x6c0078c01002a 0x1474035401f8016 0x5400f854b1496 0x6c00586970a2a))) (q (q (w 0x262005c991001e 0x28741a1401f973e 0xae477887911ca 0x2e00a831d0015) (w 0x3c68c802d9376 0x262e380088067 0x22c01ac0ad0029 0x23bc52e88f110c6)) (q (w 0x1cb44e2803306d2 0x10e007801b005a 0xc441cb8be90785 0x1bc437f82050092) (w 0x1434561800d0012 0x9940cf83f1159a 0x218c09189850b8e 0x3c00d872d11e2))))) (q (q (q (q (w 0x10c2a9803306d2 0x264aa870f002a 0x26004823f0029 0x16bc0c9847305cd) (w 0x20bc0348a030376 0xe641ce82bb191a 0x7471c81fd039a 0x27e447888091052)) (q (w 0x241ba803511ca 0x6c39688e713f6 0x8fc019800f005a 0xb401e89af002a) (w 0x1c6004009801e 0x5400d800f0012 0x26a405489c0800f 0xb4018800e802b))) (q (q (w 0x1c0028015003b 0x1f9200ac00b001e 0x147c2718a370362 0x1af434283f51632) (w 0x193439289e70aee 0x1cfc2f3846d1c92 0x1a4c34789b5135a 0x239c4fd801d0012)) (q (w 0x29744728a1d13f2 0x1400d872f11de 0xb600a800f000e 0x43c23588fd13ad) (w 0x167c076842f00f6 0x29344fd8015005a 0x2434b872f11ce 0x3c00380050036)))) (q (q (w 0x2c40b34015803a 0x1a5c04d8315000a 0x544e2801d0e52 0x3c349800b000e) (w 0x15ca003c0090036 0x139c21f840b01c6 0x10400389d50a82 0x2e003884c8013)) (q (w 0x274c007c007174d 0x1c16740098012 0x2684003811c802b 0x26004893c8037) (w 0xdac57c8f6b18d5 0x33c44778a5d0072 0x1ccc478886303d6 0x1d8d2e)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,123703179010133),(2,17114497145),(3,53),(4,14295203864),(5,153),(7,249),(8,54500457395872802253640387551821996050),(9,17114521721),(10,40),(13,14430150728),(14,314473343563527081166243078169),(15,74357239945554342132228246),(16,1035897191648772182),(17,864760405808562240),(18,1008875593884500054),(19,14429438073),(20,106398090960095012524204057),(21,113945944534680655270322184),(23,4464575984433589985305),(27,940872213290140359027742588972),(29,139103322169557),(31,139102516093015),(32,117662039375993),(35,14020088513051010760749),(39,1842040971433844782),(42,8456708182),(43,963840147366354969),(47,6491064357977065360639935411200025),(49,309521582520905802536825626649),(54,702630819223224348),(55,801735851965055028),(57,116556689252436),(68,99135717629532080812924953),(72,4612230989719447871520),(82,113945870621586525884981252),(85,1581108),(89,1139547059529613432),(91,4686036011203349512252),(96,972895731307413637),(100,37783396411912299812823072),(104,1072081765834835631257778651161),(108,8458074326608199993859335132643348),(124,4686017986908496863273),(142,118211795820596),(150,117108525670452),(151,117107988668468),(168,114859759342613973703311405),(199,1013428127350202515),(218,2576175541247426891920736891863065),(227,1261055726365909000),(232,1013428127350202503),(308,96718530149646271223537696),(314,7748194938311650459776076462014508),(338,1139537163924963430),(360,14021056788617746849869),(361,1892404),(364,732948758678933967724783665156),(365,1466420),(368,8322211925),(385,4612231007314452742169),(387,17531121683041232512786438),(396,1013428127953821748),(414,27203967239142594794635270),(421,4464440867097980248089),(453,68010268698601747129802897),(456,1711436583985127484),(480,10330568516987066195975),(497,2007092),(514,945824578020953225473837973548),(538,544992185599828009),(571,4362502177),(574,693272114071840245364245659673),(580,589888),(606,123324453689184882979864620),(618,12986944728738264948768),(629,14610114072242869862441),(654,69827109331009),(691,4686035992510108016665),(701,36573843357963168239656985),(716,1711436586065436741),(731,117111478452310),(733,49183545422630311219567994331426078726),(761,1261055728781828116),(997,222652312633348),(1015,3252501),(1023,3547417),(1026,1153060607122374684),(1039,3252519),(1044,3547433),(1047,217707194990636),(1073,3547457),(1077,4686036011203483729982),(1084,3514697),(1091,4686017987456105054240),(1092,2039832),(1147,4686017987456105152544),(1150,1711437685778645084),(1276,3383639),(1277,3416445),(1294,3383679),(1318,3416405),(1326,3514721),(1329,11806479192864883712025),(1364,17114325164),(1411,10920940888539839766533),(1454,4464440851152645595156),(1461,490941842641748012),(1491,2039860),(1494,14429642884),(1501,1441187619047546897),(1510,4686036011203080994878),(1511,9076811516241478590614),(1524,79169199677481),(1532,1720444885033214017),(1534,572023677492002848),(1540,14093884498194371297303),(1559,8301940153461960220805),(1562,14647975849153043628057),(1563,10330505466592283009046),(1577,10330559509787811454981),(1584,1720444882952659003),(1595,11806488233050628382752),(1598,1441220604597854240),(1604,1720444884026400827),(1613,74961222807599248751206425),(1656,11806488200064071442464),(1760,1013427027636887700),(1762,544953148775776264),(1854,15385147574503101579341),(1964,99135754491495030840434713),(1988,732949363142068955020605325318),(2020,1148522370530853014)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2611128 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0xedc00e87bb1009 0x1c30980130e52 0x264400380aa8027 0xfc02a8013003b) (w 0x5400d800913aa 0x2401d89c48013 0x302004c04113aa 0x244e94013825e)) (q (w 0x4a004c007174e 0x7c5e74013800e 0x16647ac401b8a76 0x23f40238b6b08ca) (w 0xa200fc6970e7e 0x23bc52e88e513f2 0x16ea014c8f10ffe 0x2c49e402d800e))) (q (q (w 0x1c9c5d6801a8063 0x322009c53b0026 0x4b46e0401b83b6 0x19bc1a54033800e) (w 0x30240528b070032 0x1a5c4728a1d1052 0x23c43ff8c3716ba 0x178400f40358e5e)) (q (w 0x21e447389fb036a 0x1cbc038802b11de 0x268200fc0070d2e 0xae003812d0b6e) (w 0xd2c7c4866f1811 0x400c8017160e 0x35c3f7881f0226 0x33c463b8dc5105e)))) (q (q (q (w 0x218c23b8b5d0122 0x239450e88f11052 0x600380710e66 0xc644c681d50069) (w 0x13d4000898b131e 0x2ac0c582d30012 0x5e003802b002a 0x2ac011801b0049)) (q (w 0x5401580170012 0xb200cc0070062 0x2aa47e481430442 0x35c00c83191382) (w 0x11dc5ae8dc5027a 0x62c27a80170046 0x4b416d806f0156 0x1c439988f11052))) (q (q (w 0x1c01880150056 0x268408e89ba802f 0x40364019800e 0x6003847700c6) (w 0x6e00380ab1291 0x169c00f80ab0045 0x2ac4c6401f800e 0x7c4dd80070026)) (q (w 0x5c00c80010036 0xc400a800909ea 0x418180088003 0xcc4e240138062) (w 0xc1a009c0131342 0x298c15a85f318fa 0x1ffc1e0886312aa 0x24396809111e2))))) (q (q (q (q (w 0x1224003801508ee 0x2600080310026 0x400480290e59 0x136c01740138062) (w 0x2242e383d70a22 0x2ac096898f131a 0x23bc43c82d307c6 0x255200bc0070e5a)) (q (w 0x1cb447887ff038e 0x15ec009801700e2 0xc400a80010012 0x2634989cc8003) (w 0x1c16980150002 0x60038ba713a6 0xb4a009c00705b1 0x1c0084017800e))) (q (q (w 0x1e00384768023 0x13c05b839104e9 0x287447389fb097a 0x3200cc72d11ca) (w 0x1384008400d985e 0x39f42cc82d101b2 0x54435f80190b52 0x27ec526886b179a)) (q (w 0x31f402f40118e7e 0x218c1d081d302a2 0x239c4fd88f10ffe 0x26c200cc73f0e5e) (w 0x144e0401b80e6 0x144a1401f937a 0x44d74023927e 0xa628e89c4804b)))) (q (q (q (w 0x274c28a805513a6 0x19bc19e834a8057 0x318400986bf0bea 0x1f2c02f88191912) (w 0x1a4c1d0814304d2 0x239450e882910c6 0x1cbc47887ff18a6 0x2d7407b80711b8a)) (q (w 0x4e0128015000e 0x17744aa85cd0715 0x268402f8c6106ba 0x23dc009826917d2) (w 0x218c00383a1110e 0x2c49e88f10ffe 0x1a4c39688e5143a 0x9400a8017139a))) (q (q (w 0x9c4e9802b13aa 0x5c004401393a6 0x7440064009802a 0x117c4998913031e) (w 0x10140088bbb0566 0x239450e83a117fa 0x24ac49d88ef10f2 0x1cfc048803706de)) (q (w 0x33c447389fb18ee 0x5c39688f110c6 0x240058007004a 0x342004c0150052) (w 0x218c63b809119e2 0x94004872f11e2 0xf1a004c015000e 0x11f461a8c7d09d6)))))) (q (q (q (w 0x1ffc00580230122 0x1a4c39688f110c6 0x5c00080090042 0x4c28a8007002a) (w 0x2600789d3004a 0xa9405980f90035 0x5c00089d505c2 0x244e289bb002a)) (q (w 0x297426a89ae801b 0x1c0008bf9121e 0x244e289bb0bd2 0x274421a89da800f) (w 0x400d8015002e 0x1c00580228023 0x1e0078001001a 0x2e000800b1269))) (q (q (w 0x26ec005800313a5 0xe44480070012 0x44ea80570165 0x26f2003c0030012) (w 0x5400180090032 0x3664d89a88017 0x400480030016 0x4003800d0ace)) (q (w 0x274a001c0030012 0xc00f8011000a 0x7400780090002 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h28 h44 h56 h58 h59 h64 h91 h92 h114 h120
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u53 := (R (R Z4154 u56 56) u120 120)
  have u117 := (R (R Z4155 u56 56) u120 120)
  have good : Claims4 f s2611128 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3445,(R u1 Z3 1),(R u1 Z3 1)⟩,Z822,Z1782,Z2411⟩,⟨⟨Z182,Z3666,Z182,Z182⟩,(R u85 Z1109 85),(R u101 Z1938 101),Z2636⟩,⟨⟨Z472,Z3875,Z472,Z472⟩,(R u92 (R u91 Z1368 91) 92),Z2144,(R u121 Z2945 121)⟩,⟨⟨Z663,Z4047,Z663,Z663⟩,Z1536,(R u101 Z2310 101),Z3211⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3505,(R u65 Z63 65),(R u65 Z63 65)⟩,Z936,(R Z1815 u97 97),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z291,Z3721,Z291,Z291⟩,(R u85 Z1156 85),(R u101 Z1985 101),Z2683⟩,⟨⟨Z496,Z3908,Z496,Z496⟩,(R u92 (R u91 Z1428 91) 92),Z2197,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z720,(R (R Z4110 u56 56) u120 120),Z720,Z720⟩,(R u15 Z1563 15),Z2342,Z3262⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3563,(R u1 Z103 1),(R u1 Z103 1)⟩,Z992,Z1858,Z2484⟩,⟨⟨Z376,Z3765,Z376,Z376⟩,Z1199,(R Z2035 u56 56),Z2824⟩,⟨⟨Z516,Z3938,Z516,Z516⟩,(R u21 Z1456 21),Z2253,(R u57 Z3111 57)⟩,⟨⟨(R u15 Z745 15),Z4132,(R u15 Z745 15),(R u15 Z745 15)⟩,(R Z1627 u28 28),Z2365,Z3318⟩⟩,⟨⟨⟨Z150,Z3618,Z150,Z150⟩,(R u85 Z1066 85),(R u37 Z1906 37),(R u114 Z2590 114)⟩,⟨⟨(R u65 Z440 65),Z3833,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u121 (R u91 Z1274 91) 121),(R u57 Z2074 57),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z567,Z4022,Z567,Z567⟩,Z1506,Z2269,(R (R Z3181 u58 58) u64 64)⟩,⟨Z790,Z1749,Z2385,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3458,(R u65 Z21 65),(R u65 Z21 65)⟩,Z883,Z1796,Z2420⟩,⟨⟨Z187,Z3689,Z187,Z187⟩,Z1128,Z1957,Z2644⟩,⟨⟨Z476,Z3881,Z476,Z476⟩,(R u92 (R u91 Z1373 91) 92),Z2164,(R u121 (R u114 Z2977 114) 121)⟩,⟨⟨(R (R Z670 u69 69) u79 79),Z4068,(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,Z1543,(R u101 Z2317 101),(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3515,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z957 u17 17) u27 27),Z1822,Z2467⟩,⟨⟨(R Z298 u69 69),Z3742,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1167 85),(R u101 Z1996 101),Z2693⟩,⟨⟨Z502,Z3917,Z502,Z502⟩,(R u92 Z1432 92),Z2207,Z3052⟩,⟨⟨(R u15 Z725 15),Z4114,(R u15 Z725 15),(R u15 Z725 15)⟩,(R u91 Z1580 91),Z2346,Z3294⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3570,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1011 u28 28),Z1868,Z2488⟩,⟨⟨Z400,Z3784,Z400,Z400⟩,Z1220,Z2048,Z2849⟩,⟨⟨(R u15 Z525 15),Z3946,(R u15 Z525 15),(R u15 Z525 15)⟩,Z1470,Z2257,(R u57 Z3124 57)⟩,⟨⟨Z777,Z4139,Z777,Z777⟩,(R (R Z1632 u28 28) u64 64),Z2369,Z3323⟩⟩,⟨⟨⟨Z157,Z3637,Z157,Z157⟩,(R u21 Z1078 21),(R u37 Z1910 37),Z2594⟩,⟨⟨(R u65 Z447 65),Z3860,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1294,(R u121 Z2096 121),(R u121 Z2933 121)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4027,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1513,Z2273,Z3187⟩,⟨Z795,Z1753,(R u15 Z2389 15),Z3388⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3475,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z908 u17 17) u50 50),Z1800,(R Z2434 u79 79)⟩,⟨⟨Z192,Z3707,Z192,Z192⟩,(R u21 Z1132 21),(R u37 Z1961 37),Z2655⟩,⟨⟨Z480,Z3886,Z480,Z480⟩,(R u91 Z1393 91),Z2168,(R u121 (R u114 Z2981 114) 121)⟩,⟨⟨Z694,(R (R Z4075 u56 56) u120 120),Z694,Z694⟩,Z1547,Z2329,Z3246⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3524,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u91 Z971 91),(R Z1842 u44 44),Z2472⟩,⟨⟨Z333,Z3749,Z333,Z333⟩,Z1180,Z2011,(R (R (R Z2776 u50 50) u53 53) u56 56)⟩,⟨⟨Z506,Z3925,Z506,Z506⟩,(R u92 Z1438 92),Z2218,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨(R u15 Z730 15),Z4121,(R u15 Z730 15),(R u15 Z730 15)⟩,Z1588,Z2351,Z3302⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3598,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u92 Z1017 92),(R u37 Z1875 37),(R u114 Z2574 114)⟩,⟨⟨Z404,Z3816,Z404,Z404⟩,(R Z1234 u120 120),(R Z2058 u120 120),(R (R Z2855 u117 117) u120 120)⟩,⟨⟨(R u91 Z546 91),Z3952,(R u91 Z546 91),(R u91 Z546 91)⟩,(R u85 Z1488 85),Z2261,(R u121 Z3138 121)⟩,⟨⟨(R u15 Z782 15),Z4153,(R u15 Z782 15),(R u15 Z782 15)⟩,(R u92 Z1650 92),Z2373,Z3329⟩⟩,⟨⟨⟨Z161,Z3651,Z161,Z161⟩,(R u21 Z1085 21),(R u37 Z1914 37),(R Z2615 u59 59)⟩,⟨⟨Z459,Z3864,Z459,Z459⟩,(R (R Z1311 u28 28) u58 58),(R u121 Z2109 121),(R u121 Z2937 121)⟩,⟨⟨(R u92 Z603 92),Z4033,(R u92 Z603 92),(R u92 Z603 92)⟩,Z1517,(R u37 Z2278 37),Z3198⟩,⟨Z814,(R u114 Z1758 114),Z2394,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3495,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u114 Z927 114),Z1810,(R Z2457 u44 44)⟩,⟨⟨(R Z272 u5 5),Z3715,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1142 21),(R u37 Z1971 37),(R u114 Z2675 114)⟩,⟨⟨Z489,Z3901,Z489,Z489⟩,(R u92 (R u91 Z1424 91) 92),(R (R Z2191 u44 44) u59 59),(R u121 Z3028 121)⟩,⟨⟨Z700,Z4103,Z700,Z700⟩,(R u15 Z1556 15),Z2335,Z3258⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3543,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u91 Z982 91),Z1846,Z2478⟩,⟨⟨Z359,Z3760,Z359,Z359⟩,Z1190,Z2029,Z2799⟩,⟨⟨Z510,Z3931,Z510,Z510⟩,Z1447,Z2222,(R u92 Z3097 92)⟩,⟨⟨(R u15 Z736 15),Z4126,(R u15 Z736 15),(R u15 Z736 15)⟩,Z1608,Z2358,(R Z3314 u120 120)⟩⟩,⟨⟨⟨Z139,Z3613,Z139,Z139⟩,(R u21 Z1050 21),(R u101 Z1891 101),(R u114 Z2583 114)⟩,⟨⟨(R u1 Z411 1),Z3823,(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R Z1256 u17 17) u27 27),(R Z2063 u120 120),(R u57 Z2925 57)⟩,⟨⟨(R u91 Z558 91),Z3959,(R u91 Z558 91),(R u91 Z558 91)⟩,Z1500,Z2265,Z3158⟩,⟨⟨(R u15 Z786 15),Z4165,(R u15 Z786 15),(R u15 Z786 15)⟩,Z1723,Z2377,Z3339⟩⟩,⟨⟨⟨Z176,Z3658,Z176,Z176⟩,(R u85 Z1105 85),(R u101 Z1934 101),Z2626⟩,⟨⟨Z465,Z3871,Z465,Z465⟩,(R u92 Z1325 92),(R (R Z2138 u44 44) u58 58),(R u121 Z2941 121)⟩,⟨⟨Z613,Z4040,Z613,Z613⟩,Z1524,(R u37 Z2290 37),Z3207⟩,⟨Z818,Z1771,(R u15 Z2400 15),Z3434⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3446,(R u1 Z5 1),(R u1 Z5 1)⟩,Z823,Z1785,Z2413⟩,⟨⟨Z183,Z3668,Z183,Z183⟩,(R u85 Z1110 85),(R u101 Z1939 101),Z2639⟩,⟨⟨Z473,Z3876,Z473,Z473⟩,(R u92 (R u91 Z1369 91) 92),Z2147,(R u121 Z2973 121)⟩,⟨⟨(R (R Z665 u69 69) u79 79),Z4048,(R (R Z665 u69 69) u79 79),(R (R Z665 u69 69) u79 79)⟩,Z1539,(R u101 Z2311 101),(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3506,(R u65 Z64 65),(R u65 Z64 65)⟩,Z942,(R Z1817 u97 97),Z2462⟩,⟨⟨Z293,Z3722,Z293,Z293⟩,(R u85 Z1158 85),(R u101 Z1986 101),(R u114 Z2687 114)⟩,⟨⟨Z498,(R (R Z3914 u56 56) u120 120),Z498,Z498⟩,(R u92 (R u91 Z1429 91) 92),Z2198,(R u121 Z3039 121)⟩,⟨⟨Z721,Z4111,Z721,Z721⟩,(R u15 Z1569 15),Z2343,Z3263⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3564,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1001,Z1865,Z2485⟩,⟨⟨Z377,Z3769,Z377,Z377⟩,(R Z1205 u56 56),Z2042,Z2825⟩,⟨⟨(R u15 Z517 15),Z3939,(R u15 Z517 15),(R u15 Z517 15)⟩,(R u21 Z1458 21),Z2254,(R u57 Z3112 57)⟩,⟨⟨(R u15 Z747 15),Z4134,(R u15 Z747 15),(R u15 Z747 15)⟩,(R (R Z1628 u28 28) u64 64),Z2366,Z3319⟩⟩,⟨⟨⟨Z151,Z3619,Z151,Z151⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1907 37),(R u114 Z2591 114)⟩,⟨⟨(R u65 Z441 65),Z3854,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u121 (R u91 Z1277 91) 121),(R u57 Z2076 57),(R u121 Z2930 121)⟩,⟨⟨Z576,Z4023,Z576,Z576⟩,Z1507,Z2270,(R Z3183 u58 58)⟩,⟨Z791,(R u114 Z1750 114),(R u15 Z2386 15),Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3460,(R u65 Z25 65),(R u65 Z25 65)⟩,Z894,Z1797,Z2425⟩,⟨⟨Z188,Z3690,Z188,Z188⟩,Z1129,Z1958,Z2645⟩,⟨⟨Z477,Z3882,Z477,Z477⟩,(R u92 (R u91 Z1375 91) 92),Z2165,(R u121 Z2978 121)⟩,⟨⟨Z671,Z4069,Z671,Z671⟩,Z1544,(R u101 Z2320 101),Z3239⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3517,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z962 u17 17) u27 27),Z1825,Z2468⟩,⟨⟨(R u15 Z308 15),Z3745,(R u15 Z308 15),(R u15 Z308 15)⟩,(R u85 Z1168 85),(R u101 Z1997 101),(R Z2698 u120 120)⟩,⟨⟨Z503,Z3918,Z503,Z503⟩,(R u92 Z1434 92),Z2211,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u15 Z727 15),Z4115,(R u15 Z727 15),(R u15 Z727 15)⟩,Z1583,Z2347,Z3296⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3589,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1013 u28 28),Z1869,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53)⟩,⟨⟨Z401,Z3786,Z401,Z401⟩,Z1222,Z2050,Z2850⟩,⟨⟨(R u15 Z530 15),Z3949,(R u15 Z530 15),(R u15 Z530 15)⟩,(R u85 Z1475 85),Z2258,(R Z3129 u53 53)⟩,⟨⟨(R u15 Z778 15),Z4140,(R u15 Z778 15),(R u15 Z778 15)⟩,(R u92 Z1637 92),Z2370,Z3325⟩⟩,⟨⟨⟨Z158,Z3639,Z158,Z158⟩,(R u21 Z1080 21),(R u37 Z1911 37),Z2606⟩,⟨⟨(R u65 Z449 65),Z3861,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1296,(R u121 Z2100 121),(R u121 Z2934 121)⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R (R Z4030 u56 56) u120 120),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,Z1514,Z2274,Z3192⟩,⟨Z796,(R u114 Z1754 114),Z2390,Z3399⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3488,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u114 Z922 114),Z1801,Z2435⟩,⟨⟨Z193,Z3708,Z193,Z193⟩,(R u21 Z1133 21),(R u37 Z1962 37),Z2656⟩,⟨⟨Z484,Z3895,Z484,Z484⟩,(R u92 (R u91 Z1421 91) 92),Z2169,(R u121 Z2982 121)⟩,⟨⟨Z695,Z4076,Z695,Z695⟩,Z1548,Z2330,Z3251⟩⟩,⟨⟨⟨Z87,Z3525,Z87,Z87⟩,Z972,(R Z1843 u44 44),Z2473⟩,⟨⟨(R (R Z350 u69 69) u79 79),Z3756,(R (R Z350 u69 69) u79 79),(R (R Z350 u69 69) u79 79)⟩,Z1182,Z2016,(R u114 Z2796 114)⟩,⟨⟨Z507,Z3928,Z507,Z507⟩,(R u92 Z1439 92),Z2219,(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64)⟩,⟨⟨(R u15 Z731 15),Z4122,(R u15 Z731 15),(R u15 Z731 15)⟩,(R u91 Z1592 91),Z2353,Z3303⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3601,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1038,(R u37 Z1879 37),(R u114 Z2578 114)⟩,⟨⟨Z405,Z3817,Z405,Z405⟩,Z1235,(R Z2060 u120 120),(R (R Z2856 u117 117) u120 120)⟩,⟨⟨Z547,Z3954,Z547,Z547⟩,(R u85 Z1490 85),Z2262,(R u121 Z3143 121)⟩,⟨⟨(R u15 Z783 15),(R (R Z4162 u56 56) u120 120),(R u15 Z783 15),(R u15 Z783 15)⟩,(R u92 Z1651 92),Z2374,Z3331⟩⟩,⟨⟨⟨Z163,Z3653,Z163,Z163⟩,Z1102,(R u37 Z1915 37),(R Z2616 u59 59)⟩,⟨⟨Z460,Z3866,Z460,Z460⟩,(R (R Z1312 u28 28) u58 58),(R Z2112 u97 97),(R u121 Z2938 121)⟩,⟨⟨(R u92 Z605 92),Z4035,(R u92 Z605 92),(R u92 Z605 92)⟩,Z1518,(R u37 Z2284 37),Z3204⟩,⟨Z815,(R Z1760 u97 97),(R u15 Z2395 15),Z3418⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3496,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u114 Z928 114),Z1811,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z284,Z3716,Z284,Z284⟩,(R u21 Z1144 21),(R u37 Z1972 37),(R u114 Z2676 114)⟩,⟨⟨Z491,Z3903,Z491,Z491⟩,(R u92 (R u91 Z1425 91) 92),(R (R Z2193 u44 44) u59 59),(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z709,Z4104,Z709,Z709⟩,Z1557,Z2336,Z3259⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3546,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z985 u81 81),Z1848,Z2479⟩,⟨⟨Z364,Z3762,Z364,Z364⟩,Z1193,(R Z2032 u56 56),(R (R Z2803 u117 117) u120 120)⟩,⟨⟨Z511,Z3933,Z511,Z511⟩,(R u21 Z1449 21),Z2250,Z3099⟩,⟨⟨(R u15 Z740 15),(R (R Z4129 u56 56) u120 120),(R u15 Z740 15),(R u15 Z740 15)⟩,Z1609,Z2359,(R Z3315 u120 120)⟩⟩,⟨⟨⟨Z141,Z3614,Z141,Z141⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1895 101),(R u114 Z2586 114)⟩,⟨⟨(R u1 Z421 1),Z3824,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u121 (R u91 Z1265 91) 121),Z2064,(R u57 Z2926 57)⟩,⟨⟨(R Z560 u79 79),Z3960,(R Z560 u79 79),(R Z560 u79 79)⟩,Z1501,Z2266,Z3168⟩,⟨⟨(R u15 Z787 15),Z4166,(R u15 Z787 15),(R u15 Z787 15)⟩,Z1727,Z2379,Z3341⟩⟩,⟨⟨⟨Z177,Z3661,Z177,Z177⟩,(R u85 Z1106 85),(R u101 Z1935 101),Z2627⟩,⟨⟨Z469,Z3872,Z469,Z469⟩,(R u92 Z1326 92),(R (R Z2140 u44 44) u58 58),(R u121 Z2942 121)⟩,⟨⟨(R u15 Z634 15),Z4041,(R u15 Z634 15),(R u15 Z634 15)⟩,Z1530,(R u37 Z2296 37),Z3208⟩,⟨Z819,Z1773,(R u15 Z2401 15),Z3436⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3449,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R Z826 u79 79),(R Z1788 u33 33),Z2414⟩,⟨⟨Z185,Z3670,Z185,Z185⟩,(R u85 Z1111 85),(R u101 Z1940 101),Z2641⟩,⟨⟨Z474,Z3878,Z474,Z474⟩,(R u92 (R u91 Z1370 91) 92),Z2150,(R u121 (R u114 Z2974 114) 121)⟩,⟨⟨(R (R Z666 u69 69) u79 79),Z4049,(R (R Z666 u69 69) u79 79),(R (R Z666 u69 69) u79 79)⟩,Z1541,(R u101 Z2313 101),(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3510,(R u65 Z65 65),(R u65 Z65 65)⟩,Z943,Z1818,Z2464⟩,⟨⟨(R Z296 u69 69),Z3724,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1159 85),(R u101 Z1987 101),(R u114 Z2688 114)⟩,⟨⟨Z500,Z3915,Z500,Z500⟩,(R u92 (R u91 Z1430 91) 92),Z2201,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z722,Z4112,Z722,Z722⟩,(R u15 Z1573 15),Z2344,Z3291⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3566,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1005,Z1866,Z2486⟩,⟨⟨Z379,Z3773,Z379,Z379⟩,(R Z1206 u56 56),Z2044,(R (R Z2829 u53 53) u56 56)⟩,⟨⟨(R u15 Z519 15),Z3943,(R u15 Z519 15),(R u15 Z519 15)⟩,(R u21 Z1462 21),Z2255,(R u57 Z3117 57)⟩,⟨⟨(R u15 Z748 15),(R (R Z4137 u56 56) u120 120),(R u15 Z748 15),(R u15 Z748 15)⟩,(R (R Z1629 u28 28) u64 64),Z2367,Z3321⟩⟩,⟨⟨⟨Z155,Z3620,Z155,Z155⟩,Z1076,(R u37 Z1908 37),(R u114 Z2592 114)⟩,⟨⟨(R u65 Z443 65),Z3858,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1288,(R u57 Z2080 57),(R u121 Z2931 121)⟩,⟨⟨(R Z586 u28 28),Z4024,(R Z586 u28 28),(R Z586 u28 28)⟩,Z1511,Z2271,(R (R Z3184 u58 58) u64 64)⟩,⟨Z793,Z1751,Z2387,Z3378⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3467,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z897,Z1798,(R Z2430 u79 79)⟩,⟨⟨Z190,Z3694,Z190,Z190⟩,(R u21 Z1130 21),(R u37 Z1959 37),Z2646⟩,⟨⟨Z478,Z3883,Z478,Z478⟩,(R u91 Z1381 91),Z2166,(R u121 Z2979 121)⟩,⟨⟨Z677,Z4070,Z677,Z677⟩,Z1545,(R u101 Z2322 101),Z3242⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3519,(R u65 Z69 65),(R u65 Z69 65)⟩,Z969,Z1831,Z2469⟩,⟨⟨(R Z323 u5 5),Z3746,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1170 85),(R u101 Z1998 101),Z2753⟩,⟨⟨Z504,Z3922,Z504,Z504⟩,(R u92 Z1436 92),Z2214,(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨(R u15 Z728 15),Z4117,(R u15 Z728 15),(R u15 Z728 15)⟩,(R u91 Z1584 91),Z2348,Z3297⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3593,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1014 u28 28),Z1870,(R u121 (R u114 Z2516 114) 121)⟩,⟨⟨Z402,Z3789,Z402,Z402⟩,(R Z1230 u120 120),Z2052,Z2851⟩,⟨⟨(R u91 Z541 91),Z3950,(R u91 Z541 91),(R u91 Z541 91)⟩,(R u85 Z1481 85),Z2259,(R u121 Z3132 121)⟩,⟨⟨(R u15 Z780 15),(R (R Z4150 u56 56) u120 120),(R u15 Z780 15),(R u15 Z780 15)⟩,(R u92 Z1644 92),Z2371,Z3327⟩⟩,⟨⟨⟨Z159,Z3641,Z159,Z159⟩,(R u21 Z1081 21),(R u37 Z1912 37),Z2610⟩,⟨⟨(R u65 Z450 65),Z3862,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1305,(R u121 Z2102 121),(R u121 Z2935 121)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4031,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,Z1515,Z2275,Z3193⟩,⟨Z797,(R u114 Z1755 114),(R u15 Z2391 15),Z3412⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3489,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u114 Z924 114),Z1808,Z2444⟩,⟨⟨(R Z270 u5 5),Z3710,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1140 21),(R u37 Z1969 37),Z2657⟩,⟨⟨Z486,Z3896,Z486,Z486⟩,(R u92 (R u91 Z1422 91) 92),Z2170,(R u121 Z3026 121)⟩,⟨⟨Z697,Z4077,Z697,Z697⟩,Z1550,Z2332,Z3252⟩⟩,⟨⟨⟨Z88,Z3528,Z88,Z88⟩,(R u91 Z980 91),(R Z1844 u44 44),Z2474⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z3758,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1187,Z2022,(R u114 Z2797 114)⟩,⟨⟨Z508,Z3929,Z508,Z508⟩,(R u92 Z1440 92),Z2220,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u15 Z734 15),Z4123,(R u15 Z734 15),(R u15 Z734 15)⟩,(R u91 Z1597 91),Z2354,Z3306⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3604,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1044 21),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u114 Z2579 114)⟩,⟨⟨Z406,Z3820,Z406,Z406⟩,(R u57 Z1242 57),(R Z2061 u120 120),(R u57 Z2923 57)⟩,⟨⟨(R u91 Z548 91),(R (R Z3957 u56 56) u120 120),(R u91 Z548 91),(R u91 Z548 91)⟩,(R u85 Z1493 85),Z2263,(R u121 Z3144 121)⟩,⟨⟨(R u15 Z784 15),(R (R Z4163 u56 56) u120 120),(R u15 Z784 15),(R u15 Z784 15)⟩,Z1656,Z2375,Z3333⟩⟩,⟨⟨⟨Z164,Z3654,Z164,Z164⟩,(R u85 Z1103 85),(R u101 Z1932 101),(R Z2618 u59 59)⟩,⟨⟨Z462,Z3868,Z462,Z462⟩,(R (R Z1314 u28 28) u58 58),Z2117,(R u121 Z2939 121)⟩,⟨⟨(R u92 Z610 92),Z4038,(R u92 Z610 92),(R u92 Z610 92)⟩,Z1519,(R u37 Z2285 37),Z3205⟩,⟨Z816,Z1765,(R u15 Z2398 15),Z3432⟩⟩⟩,⟨⟨⟨⟨Z61,Z3500,Z61,Z61⟩,(R u114 Z929 114),(R Z1813 u97 97),(R Z2459 u64 64)⟩,⟨⟨Z287,Z3718,Z287,Z287⟩,(R u21 Z1145 21),(R u37 Z1974 37),(R u114 Z2677 114)⟩,⟨⟨Z492,Z3906,Z492,Z492⟩,(R u92 (R u91 Z1426 91) 92),(R (R Z2194 u44 44) u59 59),(R u121 Z3036 121)⟩,⟨⟨Z715,Z4105,Z715,Z715⟩,(R u15 Z1561 15),Z2340,Z3260⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3547,(R u1 Z101 1),(R u1 Z101 1)⟩,Z989,Z1854,Z2482⟩,⟨⟨Z370,Z3763,Z370,Z370⟩,Z1194,Z2033,Z2806⟩,⟨⟨Z512,(R (R Z3936 u56 56) u120 120),Z512,Z512⟩,(R u21 Z1452 21),Z2251,Z3105⟩,⟨⟨(R u15 Z741 15),Z4130,(R u15 Z741 15),(R u15 Z741 15)⟩,Z1614,Z2361,(R Z3316 u120 120)⟩⟩,⟨⟨⟨Z146,Z3615,Z146,Z146⟩,(R u85 Z1060 85),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u114 Z2588 114)⟩,⟨⟨(R u65 Z434 65),Z3825,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u121 Z1268 121),(R u57 Z2067 57),(R u57 Z2927 57)⟩,⟨⟨Z565,Z4017,Z565,Z565⟩,Z1503,Z2267,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z788,Z4167,Z788,Z788⟩,(R (R Z1735 u33 33) u50 50),Z2382,Z3351⟩⟩,⟨⟨⟨Z178,Z3663,Z178,Z178⟩,(R u85 Z1107 85),(R u101 Z1936 101),Z2630⟩,⟨⟨Z470,Z3873,Z470,Z470⟩,(R u92 Z1328 92),(R (R Z2141 u44 44) u58 58),(R u121 Z2943 121)⟩,⟨⟨(R Z643 u5 5),Z4043,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1532,Z2299,Z3209⟩,⟨Z820,Z1774,(R u15 Z2402 15),Z3437⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3456,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z827 u79 79),(R Z1791 u33 33),Z2416⟩,⟨⟨Z186,Z3680,Z186,Z186⟩,(R u85 Z1112 85),(R u101 Z1941 101),Z2642⟩,⟨⟨Z475,Z3880,Z475,Z475⟩,(R u92 (R u91 Z1372 91) 92),Z2152,(R u121 Z2975 121)⟩,⟨⟨(R (R Z668 u69 69) u79 79),Z4067,(R (R Z668 u69 69) u79 79),(R (R Z668 u69 69) u79 79)⟩,Z1542,(R u101 Z2316 101),(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3512,(R u65 Z66 65),(R u65 Z66 65)⟩,Z946,Z1819,Z2466⟩,⟨⟨(R Z297 u69 69),Z3735,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u85 Z1166 85),(R u101 Z1995 101),(R u114 Z2689 114)⟩,⟨⟨Z501,Z3916,Z501,Z501⟩,(R u92 Z1431 92),Z2205,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z723,Z4113,Z723,Z723⟩,(R Z1575 u27 27),Z2345,Z3293⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3569,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1010 u28 28),Z1867,Z2487⟩,⟨⟨Z388,Z3774,Z388,Z388⟩,Z1216,Z2046,(R (R Z2830 u53 53) u56 56)⟩,⟨⟨Z521,Z3944,Z521,Z521⟩,(R u21 Z1467 21),Z2256,(R u57 Z3118 57)⟩,⟨⟨(R u15 Z749 15),Z4138,(R u15 Z749 15),(R u15 Z749 15)⟩,(R (R Z1631 u28 28) u64 64),Z2368,Z3322⟩⟩,⟨⟨⟨Z156,Z3632,Z156,Z156⟩,(R u21 Z1077 21),(R u37 Z1909 37),(R u114 Z2593 114)⟩,⟨⟨(R u65 Z446 65),Z3859,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1293,(R u121 Z2093 121),(R u121 Z2932 121)⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4025,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,Z1512,Z2272,Z3186⟩,⟨Z794,(R u114 Z1752 114),Z2388,Z3385⟩⟩⟩,⟨⟨⟨⟨Z35,Z3471,Z35,Z35⟩,(R (R Z906 u17 17) u50 50),Z1799,(R Z2432 u79 79)⟩,⟨⟨Z191,Z3696,Z191,Z191⟩,(R u21 Z1131 21),(R u37 Z1960 37),Z2647⟩,⟨⟨Z479,Z3885,Z479,Z479⟩,(R u91 Z1384 91),Z2167,(R u121 (R u114 Z2980 114) 121)⟩,⟨⟨Z678,Z4072,Z678,Z678⟩,Z1546,Z2325,Z3245⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3521,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u91 Z970 91),(R Z1839 u44 44),Z2471⟩,⟨⟨Z332,Z3747,Z332,Z332⟩,(R u85 Z1171 85),(R u101 Z2000 101),(R (R (R Z2774 u50 50) u53 53) u56 56)⟩,⟨⟨Z505,Z3923,Z505,Z505⟩,(R u92 Z1437 92),Z2217,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u15 Z729 15),(R (R Z4120 u56 56) u120 120),(R u15 Z729 15),(R u15 Z729 15)⟩,(R u91 Z1586 91),Z2349,Z3300⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3596,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1015 u28 28),(R u37 Z1873 37),(R u114 Z2573 114)⟩,⟨⟨Z403,Z3810,Z403,Z403⟩,(R Z1233 u120 120),Z2055,(R (R Z2853 u117 117) u120 120)⟩,⟨⟨Z542,Z3951,Z542,Z542⟩,(R u85 Z1482 85),Z2260,(R u121 Z3137 121)⟩,⟨⟨(R u15 Z781 15),Z4151,(R u15 Z781 15),(R u15 Z781 15)⟩,(R u92 Z1645 92),Z2372,Z3328⟩⟩,⟨⟨⟨Z160,Z3644,Z160,Z160⟩,(R u21 Z1083 21),(R u37 Z1913 37),Z2613⟩,⟨⟨Z455,Z3863,Z455,Z455⟩,(R (R Z1310 u28 28) u58 58),(R u121 Z2106 121),(R u121 Z2936 121)⟩,⟨⟨(R u92 Z597 92),Z4032,(R u92 Z597 92),(R u92 Z597 92)⟩,Z1516,Z2276,Z3197⟩,⟨Z803,(R u114 Z1757 114),(R u15 Z2392 15),Z3415⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3491,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u114 Z925 114),Z1809,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R Z271 u5 5),Z3713,(R Z271 u5 5),(R Z271 u5 5)⟩,(R u21 Z1141 21),(R u37 Z1970 37),Z2667⟩,⟨⟨Z488,Z3900,Z488,Z488⟩,(R u92 (R u91 Z1423 91) 92),Z2188,(R u121 Z3027 121)⟩,⟨⟨Z698,Z4078,Z698,Z698⟩,Z1553,Z2333,Z3257⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3534,(R u1 Z90 1),(R u1 Z90 1)⟩,Z981,Z1845,Z2476⟩,⟨⟨Z354,Z3759,Z354,Z354⟩,Z1188,Z2026,(R u114 Z2798 114)⟩,⟨⟨Z509,Z3930,Z509,Z509⟩,(R u92 Z1446 92),Z2221,(R u92 Z3096 92)⟩,⟨⟨(R u15 Z735 15),Z4124,(R u15 Z735 15),(R u15 Z735 15)⟩,Z1606,Z2356,(R Z3312 u120 120)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3609,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1046 21),(R u101 Z1889 101),(R u114 Z2580 114)⟩,⟨⟨(R u1 Z408 1),Z3821,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u57 Z1245 57),(R Z2062 u120 120),(R u57 Z2924 57)⟩,⟨⟨(R u91 Z554 91),Z3958,(R u91 Z554 91),(R u91 Z554 91)⟩,Z1496,Z2264,(R Z3155 u117 117)⟩,⟨⟨(R u15 Z785 15),(R (R Z4164 u56 56) u120 120),(R u15 Z785 15),(R u15 Z785 15)⟩,Z1712,Z2376,Z3337⟩⟩,⟨⟨⟨Z172,Z3656,Z172,Z172⟩,(R u85 Z1104 85),(R u101 Z1933 101),(R Z2619 u59 59)⟩,⟨⟨Z463,Z3870,Z463,Z463⟩,Z1322,Z2135,(R u121 Z2940 121)⟩,⟨⟨(R u92 Z611 92),Z4039,(R u92 Z611 92),(R u92 Z611 92)⟩,Z1521,(R u37 Z2287 37),Z3206⟩,⟨Z817,Z1770,Z2399,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3501,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z930 u81 81),(R Z1814 u97 97),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z288,Z3719,Z288,Z288⟩,Z1154,Z1983,Z2681⟩,⟨⟨Z495,Z3907,Z495,Z495⟩,(R u92 (R u91 Z1427 91) 92),(R (R Z2195 u44 44) u59 59),(R u121 Z3037 121)⟩,⟨⟨Z719,Z4107,Z719,Z719⟩,Z1562,Z2341,Z3261⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3560,(R u1 Z102 1),(R u1 Z102 1)⟩,Z990,Z1857,Z2483⟩,⟨⟨Z375,Z3764,Z375,Z375⟩,Z1196,(R Z2034 u56 56),Z2823⟩,⟨⟨(R u15 Z513 15),Z3937,(R u15 Z513 15),(R u15 Z513 15)⟩,(R u21 Z1455 21),Z2252,(R u57 Z3106 57)⟩,⟨⟨(R u15 Z743 15),Z4131,(R u15 Z743 15),(R u15 Z743 15)⟩,Z1620,Z2362,Z3317⟩⟩,⟨⟨⟨Z149,Z3616,Z149,Z149⟩,(R u85 Z1062 85),Z1905,(R u114 Z2589 114)⟩,⟨⟨(R u65 Z437 65),Z3830,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u121 Z1271 121),(R u57 Z2070 57),(R u57 Z2928 57)⟩,⟨⟨Z566,Z4019,Z566,Z566⟩,Z1504,Z2268,(R (R Z3180 u58 58) u64 64)⟩,⟨Z789,(R (R Z1737 u33 33) u50 50),Z2383,Z3352⟩⟩,⟨⟨⟨Z180,Z3665,Z180,Z180⟩,(R u85 Z1108 85),(R u101 Z1937 101),Z2632⟩,⟨⟨Z471,Z3874,Z471,Z471⟩,Z1339,(R (R Z2143 u44 44) u58 58),(R u121 Z2944 121)⟩,⟨⟨Z651,(R (R Z4046 u56 56) u120 120),Z651,Z651⟩,Z1533,(R u101 Z2304 101),Z3210⟩,⟨Z821,Z1775,Z2409,Z3439⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2743073 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 140200686117039) (lf 17181909224) (lf 15033204832)) (node (lf 1253523) (lf 15906611405) (lf 3195211) (lf 1253523)) (node (lf 1351843) (lf 69825498701911) (lf 138548666662936) (lf 1351843)) (node (lf 97318524493969) (lf 128108608430249) (lf 136350717116456) (lf 97318524493969))) (node (node (lf 10134560903) (lf 1153027620231151792) (lf 1720444884026638398) (lf 136354877866086)) (node (lf 47830433718291) (lf 62128917192721) (lf 3375473) (lf 47830433718291)) (node (lf 96218610196615) (lf 122610245099679) (lf 131951865233436) (lf 96218610196615)) (node (lf 12148170899) (lf 62129722662989) (lf 117659958689846) (lf 12148170899))) (node (node (lf 84122371432583) (lf 56630687883271) (lf 141304224751841) (lf 84122371432583)) (node (lf 118208171532423) (lf 1761491) (lf 85771570872336) (lf 118208171532423)) (node (lf 1044928033423917192) (lf 1892455) (lf 138549069316126) (lf 1044928033423917192)) (node (lf 9224227824150620029082) (lf 1974385) (lf 136352327729216) (lf 9224227824150620029082))) (node (node (lf 112710479126669) (lf 1695949) (lf 3383707) (lf 112710479126669)) (node (lf 6509813789) (lf 9224371956933029675162) (lf 10200834072) (lf 6509813789)) (node (lf 15906218149) (lf 66527500755017) (lf 16107462768) (lf 15906218149)) (node (lf 139100905971885) (lf 1859795) (lf 123158724870216) (lf 139100905971885)))) (node (node (node (lf 1204359) (lf 140200551866527) (lf 17114816731) (lf 136354475212896)) (node (lf 10537345157) (lf 5302181903) (lf 3211601) (lf 10537345157)) (node (lf 55528357437477) (lf 69825364418639) (lf 92369446043676) (lf 55528357437477)) (node (lf 132503030849681) (lf 136904835670185) (lf 105565196386356) (lf 132503030849681))) (node (node (lf 11208351879) (lf 140750441906352) (lf 1153061709118554302) (lf 16108052592)) (node (lf 47832447000599) (lf 132506252353743) (lf 3375481) (lf 47832447000599)) (node (lf 127004935774343) (lf 140202699579551) (lf 92369580261406) (lf 127004935774343)) (node (lf 12685058213) (lf 1080994218401956012) (lf 136351656640566) (lf 12685058213))) (node (node (lf 110511187370119) (lf 127008023109831) (lf 141304224555201) (lf 110511187370119)) (node (lf 1253401) (lf 1810643) (lf 109960827043856) (lf 1253401)) (node (lf 1433773) (lf 1071984270166999206) (lf 12080930868) (lf 1433773)) (node (lf 106115557187741) (lf 13577312604388730732592) (lf 14362894422) (lf 106115557187741))) (node (node (lf 113809185431687) (lf 1794255) (lf 3375401) (lf 113809185431687)) (node (lf 6510092319) (lf 16980353243) (lf 100065759117336) (lf 6510092319)) (node (lf 11879702695) (lf 62129454227529) (lf 16912769148) (lf 11879702695)) (node (lf 69823350956091) (lf 1024121) (lf 131954818023496) (lf 69823350956091)))) (node (node (node (lf 1597587) (lf 140200551768223) (lf 1153060609606910140) (lf 876644)) (node (lf 1253509) (lf 14966972615) (lf 3318163) (lf 1253509)) (node (lf 774711505958748292) (lf 123710025195679) (lf 10469531676) (lf 774711505958748292)) (node (lf 106114751766673) (lf 1117020816129196200) (lf 123157382692916) (lf 106114751766673))) (node (node (lf 7305658333200028598407) (lf 1859779) (lf 141304359002361) (lf 17047576702)) (node (lf 87421443301511) (lf 132506252353741) (lf 3539321) (lf 87421443301511)) (node (lf 8486285992611741450374) (lf 1843297) (lf 109961766567966) (lf 8486285992611741450374)) (node (lf 170428463505430) (lf 140203907735783) (lf 13087801408) (lf 170428463505430))) (node (node (lf 92919001325701) (lf 1646665) (lf 9482770506746634698944) (lf 92919001325701)) (node (lf 120407194837147) (lf 188022797295638) (lf 126453501706256) (lf 120407194837147)) (node (lf 1532067) (lf 1908841) (lf 13423108168) (lf 1532067)) (node (lf 139100906021021) (lf 141303419347153) (lf 1597540) (lf 139100906021021))) (node (node (lf 936828446616682632) (lf 5436448837) (lf 3359031) (lf 936828446616682632)) (node (lf 4362313745) (lf 16980386013) (lf 109961363914776) (lf 4362313745)) (node (lf 16040583343) (lf 57731139051561) (lf 13087604776) (lf 16040583343)) (node (lf 69823216672799) (lf 1024053) (lf 123159664394326) (lf 69823216672799)))) (node (node (node (lf 11074084997) (lf 1441187619047702576) (lf 2089087) (lf 16912449636)) (node (lf 1482909) (lf 1712209) (lf 3424615) (lf 1482909)) (node (lf 56628540153895) (lf 140202833862863) (lf 123155772080156) (lf 56628540153895)) (node (lf 132503030800529) (lf 1958123) (lf 136351522422836) (lf 132503030800529))) (node (node (lf 40133852209157) (lf 918844288368394372) (lf 141304358969569) (lf 138555109113976)) (node (lf 118207768879239) (lf 123709085524113) (lf 3441023) (lf 118207768879239)) (node (lf 10920940892388331913224) (lf 140752589668572) (lf 126454441230366) (lf 10920940892388331913224)) (node (lf 100617260679318) (lf 140203773452495) (lf 12885721152) (lf 100617260679318))) (node (node (lf 110512261177481) (lf 936859236700815496) (lf 3350935) (lf 110512261177481)) (node (lf 999886538786652302) (lf 118211594469526) (lf 138548129792016) (lf 999886538786652302)) (node (lf 12685025453) (lf 57731273498665) (lf 819235) (lf 12685025453)) (node (lf 106115557073053) (lf 9445818463007429755056) (lf 16644595832) (lf 106115557073053))) (node (node (lf 1237139) (lf 15906513101) (lf 3375425) (lf 1237139)) (node (lf 6509764625) (lf 14832738461) (lf 126454038577176) (lf 6509764625)) (node (lf 35737416605737) (lf 136905372803303) (lf 11275108392) (lf 35737416605737)) (node (lf 106115691372719) (lf 17181909224) (lf 131955757547606) (lf 106115691372719))))) (node (node (node (node (lf 1106053) (lf 140200686117023) (lf 17114833147) (lf 126458870415456)) (node (lf 12147990675) (lf 5436465223) (lf 3293515) (lf 12147990675)) (node (lf 1368227) (lf 53332690001951) (lf 139648178307096) (lf 1368227)) (node (lf 132503030849705) (lf 136905372803273) (lf 138549740404776) (lf 132503030849705))) (node (node (lf 11208302727) (lf 140750441922748) (lf 1720444884026638398) (lf 138553901154406)) (node (lf 30238650343447) (lf 101553310987325458780586000) (lf 3457393) (lf 30238650343447)) (node (lf 127005338443943) (lf 140202699612319) (lf 136349911810076) (lf 127005338443943)) (node (lf 12550856883) (lf 110016824868412175078228012) (lf 123157516910646) (lf 12550856883))) (node (node (lf 92918464454791) (lf 118211393167559) (lf 141304224751809) (lf 92918464454791)) (node (lf 118209782210711) (lf 1794259) (lf 92368640737296) (lf 118209782210711)) (node (lf 1044931881915957384) (lf 1612349146718330950) (lf 139648580960286) (lf 1044931881915957384)) (node (lf 1548349) (lf 13577312605488510992464) (lf 138551351017536) (lf 1548349))) (node (node (lf 112711552868493) (lf 1679555) (lf 3375385) (lf 112711552868493)) (node (lf 4362330137) (lf 1810525) (lf 10939990040) (lf 4362330137)) (node (lf 12684992653) (lf 66527500754985) (lf 16643981347) (lf 12684992653)) (node (lf 139100905971869) (lf 1859763) (lf 13422592072) (lf 139100905971869)))) (node (node (node (lf 1335431) (lf 105015642808479) (lf 17114816699) (lf 138553498501216)) (node (lf 12147990681) (lf 100949364644900102929432590) (lf 3359063) (lf 12147990681)) (node (lf 55528894308389) (lf 69825364418591) (lf 98966515908636) (lf 55528894308389)) (node (lf 106114751766697) (lf 1117024664621465800) (lf 12080144436) (lf 106114751766697))) (node (node (lf 11208417415) (lf 1614019) (lf 1153061709118423230) (lf 16644923512)) (node (lf 47832447049751) (lf 123709085573265) (lf 3449251) (lf 47832447049751)) (node (lf 127005875364007) (lf 140202699514015) (lf 98966650126366) (lf 127005875364007)) (node (lf 103366241173668) (lf 1957999) (lf 138550679928886) (lf 103366241173668))) (node (node (lf 110512261111943) (lf 127008023044231) (lf 141303956250849) (lf 110512261111943)) (node (lf 153933305790472) (lf 14765670596) (lf 117657408552976) (lf 153933305790472)) (node (lf 1532077) (lf 1044962122311188646) (lf 12885426211) (lf 1532077)) (node (lf 139101174472891) (lf 132507192107185) (lf 15033172035) (lf 139101174472891))) (node (node (lf 96217938927759) (lf 1925327) (lf 3457321) (lf 96217938927759)) (node (lf 1946361873) (lf 14832853149) (lf 105563317338136) (lf 1946361873)) (node (lf 12819243183) (lf 62129454227497) (lf 17046986878) (lf 12819243183)) (node (lf 35738356211743) (lf 991333) (lf 136352864600136) (lf 35738356211743)))) (node (node (node (lf 873787397950718084) (lf 9371810785588751548590) (lf 1153060609606779068) (lf 1925220)) (node (lf 1482905) (lf 16040714439) (lf 3375457) (lf 1482905)) (node (lf 810742502000967812) (lf 123710025162959) (lf 13087506460) (lf 810742502000967812)) (node (lf 132504104607917) (lf 893035) (lf 12080414772) (lf 132504104607917))) (node (node (lf 1122313) (lf 55530236715013) (lf 141304359002353) (lf 136355548954736)) (node (lf 100615985504407) (lf 123709085556881) (lf 3219847) (lf 100615985504407)) (node (lf 8486322024707295297670) (lf 1585320401457348688) (lf 117658348077086) (lf 8486322024707295297670)) (node (lf 170427993604118) (lf 132507192058031) (lf 109964048269376) (lf 170427993604118))) (node (node (lf 110511187370117) (lf 12101532526851584983048) (lf 3227907) (lf 110511187370117)) (node (lf 837756402579759250) (lf 188022327394326) (lf 15771762704) (lf 837756402579759250)) (node (lf 1053944579064430754) (lf 62129454243941) (lf 14362632278) (lf 1053944579064430754)) (node (lf 106115557138605) (lf 9445818464107210014896) (lf 1925315) (lf 106115557138605))) (node (node (lf 936845489248256140) (lf 7315529805) (lf 3424567) (lf 936845489248256140)) (node (lf 6509797393) (lf 15101304989) (lf 117657945423896) (lf 6509797393)) (node (lf 16040452239) (lf 66528037642313) (lf 109962437656616) (lf 16040452239)) (node (lf 106115691405495) (lf 827445) (lf 14362116182) (lf 106115691405495)))) (node (node (node (lf 1351813) (lf 106115691421873) (lf 210015244632158) (lf 17046683748)) (node (lf 1482885) (lf 62127843434569) (lf 3457383) (lf 1482885)) (node (lf 56627600613383) (lf 123710025097375) (lf 10469802012) (lf 56627600613383)) (node (lf 132504104607889) (lf 1925347) (lf 138550545711156) (lf 132504104607889))) (node (node (lf 22541666230281) (lf 1630279) (lf 141304358969537) (lf 139654620758136)) (node (lf 100615985488019) (lf 132505178546321) (lf 3473791) (lf 100615985488019)) (node (lf 128104447402121) (lf 140752589668560) (lf 15771877406) (lf 128104447402121)) (node (lf 104465886920854) (lf 140203773452463) (lf 126456722931776) (lf 104465886920854))) (node (node (lf 110512261243017) (lf 1044949476249747592) (lf 3449251) (lf 110512261243017)) (node (lf 999903581552459918) (lf 122060220711062) (lf 139647641436176) (lf 999903581552459918)) (node (lf 11879686285) (lf 66528037642343) (lf 1335396) (lf 11879686285)) (node (lf 139101174472877) (lf 2056419) (lf 16912449603) (lf 139101174472877))) (node (node (lf 1269907) (lf 14027432077) (lf 3522881) (lf 1269907)) (node (lf 6510092313) (lf 16980353181) (lf 15771828248) (lf 6510092313)) (node (lf 62126769446953) (lf 132506789404841) (lf 126455112319016) (lf 62126769446953)) (node (lf 106115691372703) (lf 17181909224) (lf 136353804124246) (lf 106115691372703))))) (node (node (node (node (lf 1335429) (lf 105015911309471) (lf 16980599003) (lf 15772418144)) (node (lf 1286291) (lf 6376005711) (lf 3342667) (lf 1286291)) (node (lf 1466531) (lf 69825498701855) (lf 86871887822876) (lf 1466531)) (node (lf 106114751783057) (lf 136905372803241) (lf 139649252048936) (lf 106114751783057))) (node (node (lf 13355786375) (lf 1153027620231151792) (lf 141304358887647) (lf 139653412798566)) (node (lf 47830836387863) (lf 123709085573321) (lf 3482023) (lf 47830836387863)) (node (lf 100616656707719) (lf 140202699579599) (lf 138548935098396) (lf 100616656707719)) (node (lf 12282388627) (lf 139104396091597) (lf 12214632502) (lf 12282388627))) (node (node (lf 110510650499207) (lf 118210990497927) (lf 141304224686305) (lf 110510650499207)) (node (lf 118209782145159) (lf 14698602707) (lf 98965710602256) (lf 118209782145159)) (node (lf 1044931881915941000) (lf 1612349146718330918) (lf 11275624488) (lf 1044931881915941000)) (node (lf 68723839311901) (lf 13577312605488510992432) (lf 139650862661696) (lf 68723839311901))) (node (node (lf 918828892453707908) (lf 1794253) (lf 3522841) (lf 918828892453707908)) (node (lf 6509813785) (lf 15101305051) (lf 92369177608216) (lf 6509813785)) (node (lf 15906349229) (lf 57731273269289) (lf 16644333688) (lf 15906349229)) (node (lf 139100905906333) (lf 1728691) (lf 126457259802696) (lf 139100905906333)))) (node (node (node (lf 1597575) (lf 140200551833775) (lf 2072701) (lf 139653010145376)) (node (lf 1286297) (lf 14966989007) (lf 3424599) (lf 1286297)) (node (lf 55528088969221) (lf 123710025195735) (lf 100066027552796) (lf 55528088969221)) (node (lf 97318390276241) (lf 1117024664621465768) (lf 13087703092) (lf 97318390276241))) (node (node (lf 13355901063) (lf 1630403) (lf 1153061708313116862) (lf 16912449643)) (node (lf 100615582834835) (lf 123709085556937) (lf 3473785) (lf 100615582834835)) (node (lf 127005875298439) (lf 8265145767599913156766) (lf 100066161770526) (lf 127005875298439)) (node (lf 1499191) (lf 69826572574823) (lf 139650191573046) (lf 1499191))) (node (node (lf 92918464454789) (lf 7896134315035445444742) (lf 141303956250817) (lf 92918464454789)) (node (lf 10268885128) (lf 1761367) (lf 123154966773776) (lf 10268885128)) (node (lf 1532079) (lf 1071984270166769830) (lf 12886237248) (lf 1532079)) (node (lf 103916399665309) (lf 141303419363505) (lf 15033983072) (lf 103916399665309))) (node (node (lf 5435957257) (lf 1794243) (lf 3522857) (lf 5435957257)) (node (lf 4362313753) (lf 139103053766813) (lf 10201096216) (lf 4362313753)) (node (lf 16040468655) (lf 66527500738633) (lf 100066832859176) (lf 16040468655)) (node (lf 69823350956087) (lf 991285) (lf 138551887888456) (lf 69823350956087)))) (node (node (node (lf 9463472261) (lf 9371810785588751483038) (lf 1139548160517701820) (lf 16107044964)) (node (lf 12147990661) (lf 16040845519) (lf 3514795) (lf 12147990661)) (node (lf 1368103) (lf 140202833862871) (lf 109961632350236) (lf 1368103)) (node (lf 106114751733905) (lf 909419) (lf 126455917625396) (lf 106114751733905))) (node (node (lf 22541666164743) (lf 13758963909) (lf 141304359002337) (lf 138554572243056)) (node (lf 118208171548823) (lf 132505178579089) (lf 3359103) (lf 118208171548823)) (node (lf 1384489) (lf 141302345490653) (lf 123155906297886) (lf 1384489)) (node (lf 104465887019174) (lf 140203907735759) (lf 117660629778496) (lf 104465887019174))) (node (node (lf 92919001391241) (lf 12101532530700077023240) (lf 3293443) (lf 92919001391241)) (node (lf 981886983818403986) (lf 122060220809414) (lf 131951059927056) (lf 981886983818403986)) (node (lf 7315234853) (lf 66527500755045) (lf 15033172003) (lf 7315234853)) (node (lf 106115557138589) (lf 9445818464107209818288) (lf 16107724912) (lf 106115557138589))) (node (node (lf 936845489248256136) (lf 14027432133) (lf 3473719) (lf 936845489248256136)) (node (lf 6510092317) (lf 139103322218701) (lf 123155503644696) (lf 6510092317)) (node (lf 8781505959783715618958) (lf 66528037642281) (lf 117659019165736) (lf 8781505959783715618958)) (node (lf 106115691405471) (lf 2039929) (lf 126458199326806) (lf 106115691405471)))) (node (node (node (lf 1613957) (lf 141300197728433) (lf 210015244632126) (lf 15435915366)) (node (lf 810733705035399300) (lf 62127843418185) (lf 3506535) (lf 810733705035399300)) (node (lf 88859811120685952352403462) (lf 140202833862815) (lf 126454307012636) (lf 88859811120685952352403462)) (node (lf 12282405043) (lf 2056427) (lf 139650057355316) (lf 12282405043))) (node (node (lf 40133852274697) (lf 47834058006599) (lf 141304358904001) (lf 139654889193596)) (node (lf 118209782145171) (lf 132506252353681) (lf 3539327) (lf 118209782145171)) (node (lf 792726454291169416) (lf 140752589652176) (lf 131951999451166) (lf 792726454291169416)) (node (lf 12819341499) (lf 8855513644349823500462) (lf 15772155968) (lf 12819341499))) (node (node (lf 86321394720901) (lf 1044949476249731208) (lf 3482023) (lf 86321394720901)) (node (lf 999903581552427150) (lf 999917328870719638) (lf 85772107743256) (lf 999903581552427150)) (node (lf 15906250925) (lf 62129454243913) (lf 15436374118) (lf 15906250925)) (node (lf 139101174472861) (lf 2056403) (lf 16913031292) (lf 139101174472861))) (node (node (lf 10537345171) (lf 15906480325) (lf 3547567) (lf 10537345171)) (node (lf 6510092305) (lf 9298167940976811278492) (lf 131951596797976) (lf 6510092305)) (node (lf 62125695639569) (lf 136904835915977) (lf 15771959336) (lf 62125695639569)) (node (lf 140200686117047) (lf 2097401) (lf 138552827412566) (lf 140200686117047))))) (node (node (node (node (lf 1597573) (lf 140200551866551) (lf 16980598971) (lf 131956428636256)) (node (lf 1482899) (lf 7449747535) (lf 3359055) (lf 1482899)) (node (lf 1859747) (lf 69825364451415) (lf 10940022812) (lf 1859747)) (node (lf 132504104607919) (lf 132506789159081) (lf 100067638165556) (lf 132504104607919))) (node (node (lf 10134610055) (lf 140750441922736) (lf 1153061709118554334) (lf 16107044971)) (node (lf 47830433718279) (lf 114912858284177) (lf 3252619) (lf 47830433718279)) (node (lf 127005875314855) (lf 122609976598687) (lf 139648446742556) (lf 127005875314855)) (node (lf 1482805) (lf 139104396091565) (lf 126456051843126) (lf 1482805))) (node (node (lf 92919001325703) (lf 127007083520135) (lf 141304224686273) (lf 92919001325703)) (node (lf 6715326495144419672198) (lf 14430134419) (lf 105562780467216) (lf 6715326495144419672198)) (node (lf 10994736881380318609442) (lf 1612345848116068390) (lf 12080021539) (lf 10994736881380318609442)) (node (lf 106115557187765) (lf 13577312605488242360368) (lf 13423370312) (lf 106115557187765))) (node (node (lf 87420906365063) (lf 1695939) (lf 3309863) (lf 87420906365063)) (node (lf 4362330129) (lf 139103322218715) (lf 98966247473176) (lf 4362330129)) (node (lf 7449468967) (lf 66528037642341) (lf 16912449571) (lf 7449468967)) (node (lf 1564735) (lf 137454121795762) (lf 15772221512) (lf 1564735)))) (node (node (node (lf 1335443) (lf 140200551833759) (lf 1153060609606910172) (lf 15435874404)) (node (lf 12147957893) (lf 16040730831) (lf 3473751) (lf 12147957893)) (node (lf 99517413531813) (lf 140202833862875) (lf 105563585773596) (lf 99517413531813)) (node (lf 132503030833321) (lf 1080992019110232232) (lf 109963242962996) (lf 132503030833321))) (node (node (lf 13356032135) (lf 1728707) (lf 1148555359906676926) (lf 16913358972)) (node (lf 118207768879251) (lf 114912724066449) (lf 3506553) (lf 118207768879251)) (node (lf 6715398561535624495238) (lf 9371954918371161129118) (lf 105563719991326) (lf 6715398561535624495238)) (node (lf 170428463505446) (lf 69826572574799) (lf 12885450816) (lf 170428463505446))) (node (node (lf 110510650499205) (lf 8486430125394151096454) (lf 141303956119745) (lf 110510650499205)) (node (lf 102815008792731) (lf 188022797295686) (lf 9664495632) (lf 102815008792731)) (node (lf 1925295) (lf 1071983720075411622) (lf 1597603) (lf 1925295)) (node (lf 139100906021045) (lf 132507057856721) (lf 819267) (lf 139100906021045))) (node (node (lf 792713258540826760) (lf 1053962173398220994) (lf 3244331) (lf 792713258540826760)) (node (lf 6509797401) (lf 15101305037) (lf 13087473688) (lf 6509797401)) (node (lf 12819226791) (lf 66527500738601) (lf 105564391079976) (lf 12819226791)) (node (lf 69823350956063) (lf 1024101) (lf 139651399532616) (lf 69823350956063)))) (node (node (node (lf 1122437) (lf 1581121) (lf 1153060608667254972) (lf 16643981412)) (node (lf 1286277) (lf 16040714383) (lf 3359079) (lf 1286277)) (node (lf 56628003282983) (lf 123710025162911) (lf 117658213859356) (lf 56628003282983)) (node (lf 132504104607913) (lf 1941739) (lf 131953475846196) (lf 132504104607913))) (node (node (lf 22541666164741) (lf 13490495621) (lf 141304359002305) (lf 139654083887216)) (node (lf 100615582834823) (lf 132506252353737) (lf 3383707) (lf 100615582834823)) (node (lf 10920940892388331929608) (lf 1153045214564942032) (lf 10604019742) (lf 10920940892388331929608)) (node (lf 104465887019158) (lf 140203907735727) (lf 123158187999296) (lf 104465887019158))) (node (node (lf 110511187435657) (lf 1044949476249747652) (lf 3326211) (lf 110511187435657)) (node (lf 1286173) (lf 122060220809366) (lf 136349106503696) (lf 1286173)) (node (lf 11879686309) (lf 57731273498697) (lf 15033720928) (lf 11879686309)) (node (lf 139101174472885) (lf 9445818464106941382832) (lf 16643981379) (lf 139101174472885))) (node (node (lf 936845489248239752) (lf 14832771277) (lf 3522871) (lf 936845489248239752)) (node (lf 4362280977) (lf 16980353229) (lf 10201366552) (lf 4362280977)) (node (lf 1450033) (lf 66527500509225) (lf 123156577386536) (lf 1450033)) (node (lf 140200686117051) (lf 25233924200) (lf 15772336214) (lf 140200686117051)))) (node (node (node (lf 9597689991) (lf 106115624304816) (lf 210015244501054) (lf 131956831289446)) (node (lf 1237015) (lf 62128917192777) (lf 3309933) (lf 1237015)) (node (lf 100617059377319) (lf 140202699612375) (lf 15771861020) (lf 100617059377319)) (node (lf 12550840499) (lf 1941613) (lf 105565330604086) (lf 12550840499))) (node (node (lf 40134926082057) (lf 56630687899719) (lf 141304224751857) (lf 40134926082057)) (node (lf 100615985488007) (lf 8855446076609906966728) (lf 83572547584016) (lf 100615985488007)) (node (lf 1044931881915957412) (lf 1053968771877191842) (lf 136350046027806) (lf 1044931881915957412)) (node (lf 12819325083) (lf 9372026984762365821102) (lf 131954281152576) (lf 12819325083))) (node (node (lf 95118293082253) (lf 12175328519692063703106) (lf 3547567) (lf 95118293082253)) (node (lf 4362330141) (lf 14967087323) (lf 86871619387416) (lf 4362330141)) (node (lf 11611185293) (lf 62129454243881) (lf 1925283) (lf 11611185293)) (node (lf 103915996946589) (lf 2056371) (lf 17047249022) (lf 103915996946589))) (node (node (lf 12147957907) (lf 13758931085) (lf 3490121) (lf 12147957907)) (node (lf 319523) (lf 1826911) (lf 136349643374616) (lf 319523)) (node (lf 106114751783081) (lf 136904835915945) (lf 131952670539816) (lf 106114751783081)) (node (lf 106115691307167) (lf 2040040) (lf 139652339056726) (lf 106115691307167))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x6da31fc23f059d 0x7c420f4641833a 0x7dc10081528c87 0x191619282d483ef) (w 0xd1a323c4b70915 0x1176247845d0936 0x190a238c4b708e1 0xf8c1a44649860a)) (q (w 0x19361d6841c8c97 0xb0c165801d0471 0x116c25c841e8c9f 0x100c207445b891a) (w 0x194e25b84b48ca3 0xb6a22dc45b05a1 0x16da32ac3130486 0x170a32bc4430882))) (q (q (w 0x196632b860b089e 0x7d60fa81ff02a5 0x196e20184370825 0x197621d84310b85) (w 0x197431e84430b89 0x197e20184128cbb 0xffa330c1d70cb5 0x784209466386fa)) (q (w 0x1702332c4350806 0x197431c863b086e 0x126c252848e8ccf 0x19a610781b6891f) (w 0xb5a335c1270695 0x8d4165466d862e 0x19c620184108cdf 0x107a339c24505b5)))) (q (q (q (w 0x12dc23c467583da 0x19e621a865e8cef 0x142a33dc3830801 0x62c0a9467d8126) (w 0x1a060cb82288cff 0x163a341c2b70679 0x12dc25046858126 0x1a261c483fe8d0f)) (q (w 0x1672345c0930b35 0x24c2cb468d8126 0x1a4604380128d1f 0x882144c289059d) (w 0x9140094693832e 0x7ec09281ba8d2b 0x1a5e20381528377 0x54a33ec08d0cf9))) (q (q (w 0x1764009469982ae 0x91416c45d98aca 0x13f41b384f68d37 0x81e10381528d3b) (w 0x1a5233bc6770969 0x40c0a04695845a 0x111c114469f8202 0x12dc24b46a1832e)) (q (w 0x12d634384b4892f 0x1a1e1c081290285 0x1186230848b05a1 0x122e1c381970285) (w 0x1a8e2f683ef0bc5 0x1a42352c3f30bc5 0xfcc2f946918136 0x1aa616082d68d4f))))) (q (q (q (q (w 0x1404355c3ef09ed 0x1abe0f681ae8d5b 0x139c358c3f309ed 0x1ad607484de8d67) (w 0x123625c84ab0919 0x100c21346b7859e 0x12e42558472884f 0x11bc253845288e7)) (q (w 0x7840a944538002 0xbb417041cf839e 0x7940a9446f81a2 0x6fc10941d183a2) (w 0x115a0f2c0dd01b2 0x10141f3421388b2 0x102e205815288af 0x119222cc49508fd))) (q (q (w 0x7640fa446588be 0x14520ecc229044e 0x6aa23fc509007e 0x117c2364495833a) (w 0x117e22f847688db 0x87a23bc12302a5 0x114c0a344a7832a 0x114e01f8252828f)) (q (w 0x54a0e3c1c702a5 0x128a0e6c1df039a 0x34417044a3894a 0x3ec077850e81a3) (w 0x1aee0fd821e8d73 0x102a235c4a508d5 0xec265439d873a 0x1af620184288817)))) (q (q (q (w 0x15e235fc3f30b71 0x17c03946c187de 0x1b161f986188d87 0x71a363c3ef0b25) (w 0x7bc20f41c783a6 0xfc09b46c98616 0x88c0c281c68d97 0x55c0d546cd844e)) (q (w 0x1b3e0ae841107be 0x106a368c06b00e9 0x12d41e346d3875a 0x1b5625584b8896b) (w 0xfea36bc44f07f9 0x85236cc3790896 0x125210ac1490296 0xb1c16c46db8036))) (q (q (w 0xb0416c46dd817a 0xfc01d84c88dbf 0x67c08881aa8dc3 0xbc0dc414b8296) (w 0x8b434846e3805a 0x1b9618586428d23 0x126425584b90845 0x7c41858423868a)) (q (w 0x12e6156833c8957 0x126a24cc6d50931 0xc4c19d449b894a 0x5c06644a58552) (w 0x10061bc8400802f 0x71c0fa8169044d 0x6440fa46d583a6 0x5d2373c2230452)))))) (q (q (q (q (q (w 0x1b540fa818500d6 0x1b5637381d3038e 0x7cc0fc819302a5 0x6d2374c2230452) (w 0x191c25446eb8256 0x1bbe0f981528ddb 0x105a0e0c0cf0381 0xd8c2f246f185e2)) (q (w 0x5ac34c45e586ee 0x84e10980008d33 0x1bce1ba836f0c29 0x12aa37ac12d0371) (w 0x83410344ab875a 0x19040b781b8840f 0xeb41e2420d833a 0x11ee23e847a8def))) (q (q (w 0xb4223ec23f068d 0x123618586c9091a 0x1b2625f817d09f9 0x1ba37cc39d0851) (w 0x133a014c0230052 0x6d20bec61502fa 0x72c0a946fb8056 0x5b435e46fd83b6)) (q (w 0xedc1ce46ff8dfa 0x17a2380c42d0856 0x19a2381c37706ea 0xef2334c19d0166) (w 0x8b412743bd8732 0xcfe118833e849f 0x8e2126c22d0499 0x40c09742398456)))) (q (q (q (w 0x4ce0818132825f 0xefa098c1030261 0xe5c1d443bf8732 0x4460808110872f) (w 0x1a62089c1010225 0x112c33d43a98202 0xe8e1c983a28d33 0x6ea07fc0ff0239)) (q (w 0x12c343411d817e 0x11f61ab847c8377 0x52a343c1e10d9d 0x9b4327414b82a2) (w 0xa26184828882a3 0x210ec21d0dfd 0x120412f400188aa 0x1206241825e88ab))) (q (q (w 0xa2a12fc48504bd 0x1152145c4b7090e 0x124400044558966 0x120624884808003) (w 0x4a241c5d30025 0x8bc009426784ce 0x8ae1158012845f 0x4a116c22d0025)) (q (w 0x98c00942318462 0x9b6136801284c7 0x4a242c5710025 0x171c00944878ba2) (w 0x12ce2d880128923 0x4a25bc5dd0025 0x175400945718bbe 0x171e2e480128b63))))) (q (q (q (q (w 0x4a277c4ef0025 0x163400945c98b9a 0x4e28980128b1b 0x9ba008c01104dd) (w 0x1c13745138a9e 0x36006826e800f 0x120a137c55f0a25 0x41c19f44838abe)) (q (w 0x8c60838230867f 0x121a242c5450909 0x154424844878ab6 0x12ce2a684b28923) (w 0x15c225bc569096d 0x15842d845138ad6 0x157e2a985c68a9f 0x1722277c4e309dd))) (q (q (w 0x15242c645718aae 0x4e28380128b1b 0x8720a8c26502a1 0xdbc2f1421b8436) (w 0x442ec421d86ee 0xdde3158007001a 0x12f42d8c45f0361 0x171e05581f10dca)) (q (w 0x17261cb81650825 0x6ec0a081570225 0x164a089c1290702 0x178a0a0c59706ce) (w 0x187a2e6c36706e6 0x103a2e8c35506ce 0xfac30c45c98b92 0xaa419b45d387d2)))) (q (q (q (w 0xfac1f685928bab 0xb2c13e85c88bbb 0x177e17886510806 0x163e2c7836d0b25) (w 0x187e1d881270691 0x1bf410d8201044d 0x6140c886ee8403 0x89a10dc2290446)) (q (w 0x804111464f83f2 0xd3c1d5841c8403 0x6c0d546cf87b6 0x52e0a5819f0dcb) (w 0x88c343816b02a6 0x57434b46ef8452 0x51a34bc4170826 0x10aa08bc1170236))) (q (q (w 0x75c37741478806 0x6c0b081108ddf 0x105c20983df0356 0x6440c281528037) (w 0x64608c834482c3 0x67c0e046ff875a 0xe4c1ca83c48383 0xc84162846e8e0b)) (q (w 0x127c1d1446f880a 0xdac30b43a38902 0x80c296436b86ea 0x7f42a144818b5a) (w 0x104a240c48103f6 0x26428d449f880e 0x16b604c85268a5b 0x14b607783eb0a59))))))) (q (q (q (q (q (q (w 0x1692383c3eb0c35 0xfac2dc470987d6 0x1c361f585ce8e17 0x148a387c3eb0be5) (w 0x1912388c0ef0132 0xba41bb47138486 0x100c33884130502 0x1c5617b866e86ef)) (q (w 0x12ca38bc3ad0685 0x1c66003800d0022 0x18c4003800d0a25 0x17402780768e37) (w 0x1c7621b8146809f 0x17e033805f00dd 0x19ca38fc0a30361 0x194c20f46738182))) (q (q (w 0x1c8e04c850e8e43 0xb6a34dc0c10d35 0xfbc30b4725864e 0x19c2394c6390e4f) (w 0x7d4112472b886e 0x3bc391472d874e 0x10cc213472381f6 0x1cc610781468e5f)) (q (w 0x1cce29783290b89 0x1cd60eb81d50a49 0x88239bc1d70929 0xe9c0fa473983fa) (w 0x1cb639684168e77 0x16fa0f4c1e9083d 0x18da39ec433086e 0x1cf639e85c5088e)))) (q (q (q (w 0x18d42e1843d0c79 0x12b41fb473d8e7a 0xfc12a473f88d6 0x1d06043848684ab) (w 0x1c008800d090d 0x43401b81388e87 0x43604d84b6806f 0x14c4223819b0e59)) (q (w 0x17a42a885e70992 0x16f438c44c98bda 0x1c661da84268bcf 0x19c60f083a70ce1) (w 0x8b232fc4330cbd 0x1cec1ec472d8022 0x4ac1a443d9844a 0x342af412b8766))) (q (q (w 0xd262fb8011000e 0x157e12280c505b1 0x6c22fbc4070829 0x7dc37c473b88e2) (w 0x1be621e8193030e 0x94a3a2c3dd0595 0xaec1ec42538466 0xb521ecc4470336)) (q (w 0xf2c20847478486 0x192623986488797 0x442388c52d0e21 0x10423a4c4950db6) (w 0x1d2e0a981cf074e 0xb5c16a802d018d 0x1d3e1f785aa8e9b 0x6c23a8c43f07f9))))) (q (q (q (q (w 0x4438d475383da 0x5c40e346318c62 0x1b3637386d50d9a 0x61e0c9818702a5) (w 0x64e08281010355 0xff2338c67103ed 0x92c16c46d5889a 0x26404d80128e37)) (q (w 0x1d5e043824b0eab 0x2643aa80c10a09 0xe3c3ab82d90eb3 0x113416083ff010e) (w 0x3bc38881350e46 0x1b34267444d81ca 0x11341fe47578c26 0x914396444d8e22))) (q (q (w 0xfbc2a0472d8486 0x44006854e8eb7 0x264292454f8c52 0x1d7e1f7860e8ebb) (w 0xfbc24347618c46 0x1d5604387548ec7 0x8b4082845704dd 0x7b439d44578462)) (q (w 0xcfe1cd833e8e77 0x51c21381710779 0xb1e163822e8ecb 0x1d9e30d83ef0c79) (w 0x1d523adc75b0a6d 0x110c3ad82c10d36 0x3bc072872307fa 0x1942226c711089a)))) (q (q (q (w 0x1baa34dc3a505ee 0xfbc2f946eb8416 0x10fc1fd475b889a 0x1dae22883fc8ed3) (w 0x1db622680fb0b69 0xff23b7c0a30a65 0x1d6c2fe87718886 0x113622687110eda)) (q (w 0x7ae05181eb0361 0xd0a13ec27d0471 0x12ca143c2870506 0x1d403b806700ba) (w 0x10c02684b280bb 0x1d6e08f81b48e23 0x19230fc37b0c3d 0x560398075002a))) (q (q (w 0xff23b6c44107f9 0x111420744398872 0x8060fe82008ee7 0x72c37e81870c9d) (w 0xec437c464f8dd2 0x1be621d83fc8dd3 0x1dd62bc83670afd 0x1af2100c4370401)) (q (w 0x111c3274777886e 0x2c605880cc8c9f 0xeb421040418082 0x15cc1b0857a8ef3) (w 0x1dee1b9857e86c3 0x1bee0ce86fb0c81 0x7623bec4990689 0x196a0e4c1c902c2)))))) (q (q (q (q (q (w 0xa2a0ecc1dd05f6 0x191c1d7823d0512 0xa2616082ca847b 0x4c20e4c1c90dcd) (w 0x126420e428b82d2 0x1b9e06286de875f 0xb2a3bfc0a905a5 0xfbc2e74781803a)) (q (w 0x1e161db842c8f07 0x1bb63bf86ed07ed 0x10b23c3c1dd082d 0x1dfa195c3b50656) (w 0xb623c4c4a90c8e 0x51a148c2d70522 0xdf41fc478b8862 0x1e363c185da86fb))) (q (q (w 0xd0a3c7c2490c89 0xff23c8c6d30932 0x113c1fc47938896 0x1e5e0f8871e8f2b) (w 0xb5a3ccc2c105a9 0xb043cdc2d5005a 0xb7606082dc8f3b 0x1e32015c02b05b1)) (q (w 0xbfc19b478d8882 0xc0433a479f8532 0x1e8638685d68ceb 0x19ca3d1c2c10e29) (w 0x102417047a5862e 0xa3c21647a7861e 0xf7420747a9851a 0x9e613a82790596)))) (q (q (q (w 0x175a3d5c0a90ea5 0x175c3c6870d07fa 0xe141fc45d78e1a 0xdfc1ff470d8896) (w 0x9e613b82788f1b 0x10723d6c17b078d 0x22c288441d83da 0x162c07d80f509da)) (q (w 0x175c2e585cf07e6 0x1e0c2ed84430b5e 0x10fc33d408b87fa 0x22e04587a089db) (w 0xb5a127c24f05a9 0x6940dc4511858a 0x16be02480cc8b17 0xb2a218c43107f9))) (q (q (w 0x10d432845cb85e2 0x49c0dc45d785e2 0xcbe132832e8ca3 0x70233dc3190e31) (w 0x92c16341c18412 0xefa104c2db05ae 0x5fc33f416d82da 0x48c0c18142858f)) (q (w 0x78e0f1850e8247 0x17da16dc0fb0d69 0xfda1dfc15303a2 0x44277437386e6) (w 0x17de27d8007001a 0x1af206ac1bf01a9 0x2a40d841bf840e 0x54a33fc4710363))))) (q (q (q (q (w 0x104c2078165037a 0x18a4003854e837b 0x19be177866e8a9f 0x5ce0b982970779) (w 0x156214bc30105a1 0x15521dec56707de 0x24c27080fb0eda 0xef61de87710a96)) (q (w 0x1562270c1f90eb5 0xef61de856307d6 0xb42052c0a50919 0x126c1a2448d85fe) (w 0xe5c208434588ea 0xec435e454b85ea 0x19341d6877c8aab 0x4a4123834a8ac7))) (q (q (w 0x159e0d181b48697 0x151a35ac44107f1 0xef62ac83bd07e6 0xcf20c0c1810da1) (w 0x5741cb4547851a 0x13e15c804e82bb 0xd1a2aac4330aa9 0xdec091434786aa)) (q (w 0x54617481508247 0x1c5a2acc35f0dfd 0x1e43ac46d186a6 0x44e00181128dff) (w 0xe8a2efc4350bbd 0x156c3ab43938726 0x19c621e86708747 0x64211ec3090479)))) (q (q (q (w 0x12c089419186b2 0x8f614d823c8227 0xa6e1b1836f0c1d 0xd8238bc10f0e6d) (w 0x10d421343618bca 0x1c661c287688bcb 0xb4a3abc2b90679 0xd0a3acc23f0142)) (q (w 0x2a40654769847e 0x1d0e30987428efb 0x105a3c1c40307cd 0x1d0a3d0c3a703c2) (w 0x1c0217ac2e705ea 0x109c1db8165037a 0x103c1d28743061e 0x184c33d82f50cf2))) (q (q (w 0xb4a0b2c4030ab6 0xfbc30542d3847e 0x19ee1f7861285eb 0x18ba380c5d30c71) (w 0xc0c2ff47af87de 0xc042a14303860a 0x17a2181c3030a66 0x150e2e6861506da)) (q (w 0x17a624383eb0bb1 0x18ae30983eb0c55 0xb423d8c3eb0c01 0x1822168c0ab0616) (w 0xfa430547b38f62 0x1ede1f485fc8f6b 0x10822a3c5470671 0xc1c20d4421896a)))))))) (q (q (q (q (q (q (q (w 0x12d621a87308837 0x84a08bc3bd022d 0xef40004213877a 0x16941aa85a68003) (w 0xeb41a98422877b 0x1c006857086a7 0x13d2211c6050022 0xa542fb45a785e2)) (q (w 0x10dc3bb814705be 0x75c39586610502 0x3840ec84dc85bf 0x169c16f820309be) (w 0x38426f42df8cc2 0x50c00c813e8b4f 0xd3408184768033 0x11de012824c8207))) (q (q (w 0xb722fbc10b0271 0x1e406642dd8496 0x6be08c81ae8f73 0x1eee3ce82c1049d) (w 0x4da3dec1310369 0x6743de41378232 0xfac3a147bd8df6 0x19ec3b8862e8f7f)) (q (w 0x7403d822c8c5f 0x1ee1608780803b 0x464357467b85e2 0x120a357c4b108be) (w 0x224241407d80fa 0x4e2044c7b90082 0x1b940884483807e 0x1f0635783f68f73)))) (q (q (q (w 0x222015c02f0055 0x134c29d851f00aa 0x3f407480f509f6 0x181431785bd01f6) (w 0x1ebc2be83fd0882 0x10fc3d7402f8c26 0x156314861307fa 0x14ec28f80570111)) (q (w 0x3f407480f509a6 0x18bc07d85bc80af 0x22402b84fa8113 0x1f202bc62f0b7a) (w 0x4bc0598017802e 0xe64020824d069e 0x4d41cd826b029e 0x22427d8057005e))) (q (q (w 0x3a429d80fd09a6 0x18bc2de80f50a3e 0x2d4020801680fb 0x3f4269808909f6) (w 0x3d428f80e90a76 0xe3a00bc62f0b7a 0xbc09a83ff00fa 0x5c02a80570782)) (q (w 0x18143b687ae802f 0x1b4a00bc613002e 0x862017c23f0d6e 0x4e2020c64d0cee) (w 0xd1a02ac10902f2 0x18aa02bc11b0482 0xa0c1674017802e 0x22601d82a280fb))))) (q (q (q (q (w 0x84a07ec17b0431 0x1aa2084c0a1014e 0x89a061c0c3062e 0x194c369411b83f6) (w 0xfdc0a7c4a9025f 0x90614f833282f3 0xd601a80a70195 0x186a053c31d0969)) (q (w 0x596300861902ca 0x7a612f830703d1 0x6a0f1c1d703c5 0x1712126c1d70892) (w 0x9ae2cf852f0e62 0xa0e0eb84490451 0x140a14fc17b0e09 0xb3e273850105be))) (q (q (w 0xc216fc19d0371 0x29c29b403180ce 0xc1e2d286010c36 0x1af40df81fd0a99) (w 0x19843054333802e 0x18c21ccc60d0b22 0x111c2db439b880a 0x7f438e44b5888a)) (q (w 0x13ee224860c89a7 0x147e21b84350b6d 0x13ee28f84fb0b89 0x7da28fc3bb0bc9) (w 0x5c0a941f7802e 0x7d600b81f482a7 0x7320e8c01703a1 0x5c0e341cd802e)))) (q (q (q (w 0xea600b83a8838f 0x1bf2103c017040d 0x5c0e7453b802e 0x1e00b8006839f) (w 0x86a2bec0170ddd 0x5c34b421b802e 0x58600b81608b7b 0x42006c0170019)) (q (w 0x5c1ec4011802e 0x181600b874a87b3 0x61a309c0170d99 0x5c3384187802e) (w 0x18ae00b86e88c53 0x802317c0170c9d 0x5c3964201802e 0x72600b81c88c9f))) (q (q (w 0x6fa0dec0170379 0x5c16341bf802e 0xefe00b83be858f 0x163200bc0170205) (w 0x19a42934103800e 0xf22334c50d0a0a 0xe642db43c982f6 0x19c600884b68733)) (q (w 0x40e008800d0205 0x1a4a33bc1cb058d 0x4424246978c52 0x10dc34b4485800e) (w 0x152a34bc1d70326 0x1a1c16385bd080e 0x75c141868102fe 0x88c0f982c68507)))))) (q (q (q (q (q (w 0x8443c242238452 0x19c22a5c1cf0423 0x121a338c007001a 0x1302340c0bf0176) (w 0x152c32f468781ee 0x81c3ad454b8866 0x60c0c781528cbf 0x33e06781528d6f)) (q (w 0x82e105820502a5 0x13aa08dc6770235 0xa541964677859e 0x4a196c1470d7a) (w 0x4e0038011001a 0x1374041809509dd 0x1b360d286508d7b 0xdec1d8818f07a5))) (q (q (w 0xf4e0068484831f 0x1942242c1f302a5 0xf8c33546e9833a 0x112414143e38ca2) (w 0x40439b85688507 0x112408d82228ddf 0x7e60fc84848237 0x15c20c9c1930505)) (q (w 0x4f2111c0bb017e 0x40a141c1cf02d6 0x1752242c3110636 0xdec1f145d5888a) (w 0x1bf60c3822487c7 0x71a247c48f05a5 0x6a414144e189c2 0xa0e0ce84e08353)))) (q (q (q (w 0xfea270c4770285 0xe740e043fb86fe 0x11743bf41c182a6 0x17e021805e873b) (w 0x17a0b5c16b01b9 0x7742c4405f831a 0x1bbc2a6418d8a16 0xa4c35b84e088bb)) (q (w 0x19441f181a30c96 0x8fc36841a3824e 0x3740b9842e87c7 0x5ce371822c81bb) (w 0x10be05d80bf096d 0xcf2270c301005d 0xa841e3464b8562 0x112418086088543))) (q (q (w 0x194620685c10cce 0x1de235bc1950d75 0x5fc2de46bb83de 0x10a414a81468ddf) (w 0x72428d42958806 0x10a62ad84cf0a6e 0x86c11381cb02c1 0x1640c0416183f6)) (q (w 0x8841d381f480b3 0xdbc2ad41818822 0x1bcc3ba41fb8a8a 0x89e38185728437) (w 0xb1e34f82c70285 0x1a7a1ddc3bb0eed 0x6d2267c55100b6 0x49c38b869f83f2))))) (q (q (q (q (w 0x7dc1dd46f3833a 0x6ca1ddc53b03b6 0x1c5c0fc4345868a 0x1bf60fa86fc83f3) (w 0x44003800d0921 0x1bbe37782248923 0x46e300811b0a6d 0x1c1630a835b0c1d)) (q (w 0x54a0c7c3a7031d 0x3b428c4717874e 0x101417684148e3b 0x101c095815285db) (w 0x10141e9412b87b6 0xf6e18d833687a7 0xf4c2e44415854a 0x6bc239877887a7))) (q (q (w 0xa7e1ba829e835f 0x4da1bac35b0ded 0x7340e0413786c6 0x46e2ad811a8383) (w 0x1f20d1c37b0345 0xd5c3b4407d850a 0x64e0eb8192850b 0x6f21abc44106f9)) (q (w 0x1df20a3c1470a3e 0xb9c19b4473807e 0x101c38b43378622 0x7460e88413082e) (w 0x576208815d0451 0x1372208c31d0a95 0x79228fc0f501f6 0xaec02c416b82d6)))) (q (q (q (w 0x79610e857280b3 0xa6c2bc83550af5 0xd6c1b1857e8537 0x7941b685788577) (w 0x1dec11341e5843a 0xcdc3a1421d8e06 0xb9c1888338844f 0x15540c7820685cf)) (q (w 0x41c30f418f8866 0xd543124107831e 0xd542ca418f8c36 0xd5427c42078b26) (w 0x127c0a9433789ee 0xd542ae435b839e 0x11dc00b43638ab6 0x5e0a683b30246))) (q (q (w 0xd442ad836d099d 0x11de2e887048247 0x127e28d83670a41 0x133e2b083670ab5) (w 0x16642a5c3f30c2d 0x16561f986008aab 0x15e22e8c3f30c35 0x1ad4300461f87e6)) (q (w 0x15da37bc3f30c2e 0x1d0a381c5810d6a 0x151c29b827905ce 0xbc407182e7867a) (w 0x152c1f986010882 0x9e4242470581f6 0x38c19e83390a56 0x16642c8844105e2))))))) (q (q (q (q (q (q (w 0x121635980fb0e0a 0x91c05f80450061 0xfcc2144045825a 0x3e407786bf0886) (w 0x584262442981ca 0x110c07280f90a56 0x10a42a485870b12 0x1db42ca4161890a)) (q (w 0x12163b685908853 0x5860b084298852 0x196a2c3c2fb0f0d 0x58435943bb8776) (w 0x1c161d983d682c3 0x16f20b0c1610aa9 0x5820c2c225030a 0xfb42c441618bba))) (q (q (w 0x1c5e1f984868b7b 0x1cb622284330c19 0x1bda398c3ed0b21 0x3b4291474b8662) (w 0xa7614e83c28eb7 0x12ca1e1c44307f5 0x2ee05f80bb012e 0x8c6118822d0cd5)) (q (w 0x106c12f83a10539 0xa76323829684bf 0xe9438a83dd0ee5 0x10d418e81468743) (w 0xf7617881478806 0x17743a5837f0a95 0x18241bf86f68cd7 0x2a423046f781f6)))) (q (q (q (w 0x19ac37b86be88c3 0x3ec304466b8bba 0x1236246878a8def 0xc0423047158c1a) (w 0x117c25e841e8e97 0x11241fd854a883f 0x5d406780da87f7 0xbb2067c28f051a)) (q (w 0x111c067800d072e 0x1bc03a86ef00c2 0x4a402f806703ea 0x25c04281950bb2) (w 0x135c29f81dd05f6 0x3bc07c80e50a46 0x159405480cb0066 0x118a019c3fb0c12))) (q (q (w 0x182401980db8e96 0x3bc304403387f6 0x7641dd852305e2 0xf0c2b280330c76) (w 0xce0b085dd0cd6 0x16240bac0fb0b21 0x16641bf83c30d6a 0x1c52019c5dd0066)) (q (w 0x191c0d8875303ce 0xa36054846308e2 0xa3423986630bc1 0x152c3b680fb0aee) (w 0x1afc2ee803302c2 0xa3e2ee854a851b 0xcf42a382b307a5 0x1c0c26182f106f2))))) (q (q (q (q (w 0x2a40658473007a 0xfcc17342ed8662 0xa34168844305e2 0x5842318647051e) (w 0x186c2ad83ba85cf 0xa3417383f305e2 0xb9c17686a485cf 0x110c01985dd02c2)) (q (w 0xb9e1478357051a 0x6140f3841f0361 0x130c28481dd05f6 0x2a4065803d01de) (w 0x110c06d83010a8a 0x7640778508807b 0xf62bb803d0b0a 0x180414b848d0c35))) (q (q (w 0x191c1f981b103ce 0xf4239846308e2 0xa340b080330152 0x15ca01ec2e7051e) (w 0xdf42f040db86fa 0x14540e4853085db 0x110c1be85510dc2 0x72606580ef01ca)) (q (w 0xa7423143578152 0x124214ec0a906ae 0xeec14a82e905ee 0x110c1be85510bde) (w 0x118c23881b103ce 0x36c176829d0392 0x58401980a9007a 0xb9c146828f0886)))) (q (q (q (w 0x16243b681748067 0x1dc401985dd0b32 0xce2ee80330b32 0x1aca01ec6750a05) (w 0xfb430b40338066 0xfcc28d40db87e6 0x36c2ee859882c3 0x101416180d081b7)) (q (w 0x2a414b40d185f6 0x1464053850482eb 0x14120e4c50d0a4e 0x33c15f4147828e) (w 0xe7c14c83c8819f 0x1b32146c40f067a 0x2ac22d428f815a 0x8ac2e540ab83e2))) (q (q (w 0x1c008826f045e 0x151c0a882b1001a 0x11141788683067a 0x101c1d386fc82a3) (w 0x36a14bc413082e 0xba43a140db8852 0x122a14ec69b0cb6 0xc0405542bf80b6)) (q (w 0xa5e17d82968157 0xcb2173c1d70bb9 0xe9c32d82e903ee 0xb3419882e70e56) (w 0xb9e1f5855a83ef 0xfac30741f783ee 0xcb61f5853685db 0x40c0a983230421)))))) (q (q (q (q (q (w 0x75c0ed81cb0a92 0xa72081c2030656 0x1a6c195810307d6 0xa542a741038406) (w 0x165c33082e905ee 0x6aa081c2030206 0x7d41ef8153821e 0x75c0cb86930302)) (q (w 0x72e05585388303 0x153a055c0ab0a6d 0x46423e41db880a 0x6743dc87368423) (w 0xfac2bc429d83ae 0x32c01d84c88657 0x59201dc0a908e6 0x13c20b2c40d07d6))) (q (q (w 0x6aa1abc4f9050a 0x406080810503ae 0xb0c3d3808701a5 0x26434d84110f7e) (w 0xbc43d0835b029a 0xc642ea40d38e0e 0x1772082c2f10e0e 0xe720a6c2f10cc2)) (q (w 0x1722161c119047e 0xfac30a41db83b6 0x54c1cb86f086f3 0xbc42e483df03ae) (w 0xe5e15483da82a7 0xb0a1adc7a106b5 0x40c0fb436586ca 0x7de0ee82968207)))) (q (q (q (w 0x560a481890029 0x62628e80ef09f1 0x15f214bc0ef09ed 0x16e21cec5930ab6) (w 0x26428d839d01ea 0xfb41f586010b26 0x1c2c1e08102873b 0x3bc2834103834e)) (q (w 0x75c00d43a789c6 0x13dc046851a8787 0xf261f580fb01ea 0x3ce26e80f3097d) (w 0xfb40c6c1e30319 0xf4e3a2841283c7 0x1b3a1edc12d0369 0x111c38543fb83ce))) (q (q (w 0x1a3a203c331073a 0x1622207c61507e6 0x10462dc83f30126 0xfac1f680930b25) (w 0x16e421b861a882f 0xa5a20fc30107d6 0x4bc307429787d6 0x10dc04c861b0066)) (q (w 0xfac30a85b90a36 0xa5c10d83f70952 0xcc41ce8407082e 0xa5e198839d083e) (w 0x5214fc29f0c4d 0x2642ce401580d6 0x3ec27b406b8216 0x42e1f58297082e))))) (q (q (q (q (w 0xa5e15782a70c61 0x178a153c0910965 0x79c39042af87d6 0xbec2874407843e) (w 0xe54142861c883f 0x3bc0ec8504872b 0x1e22214c4df0a5e 0x654260445b847e)) (q (w 0x80c21b81d9044a 0x143c04c858888c7 0x3e40c6842908c6 0xfb433b80ef01ca) (w 0x106420b810b081a 0x139c04c84dc831b 0xfb407d80f508c7 0x6020c6c417031a))) (q (q (w 0x6542034181888e 0x16429d83d8880f 0x111c1c381f701e6 0x101c07941f789c6) (w 0xfb427381d70132 0x13ac08583f70952 0x105c0c685030602 0xfdc23084a881e7)) (q (w 0x9ec067438781e6 0x1d40378447052e 0x17c0338115030a 0x144c0d981e70086) (w 0x3440ca80970362 0x136c0ee82fb010a 0xc0c2b585c50a4e 0x117c1c382ff0602)))) (q (q (q (w 0x3bc07c83f70962 0xcc416680f30152 0xf2037c18d0216 0xfdc2548653031a) (w 0x1c1a01ec41700de 0x12a4323803d02ea 0x13da01ec18d07ee 0x33e20b806f87d6)) (q (w 0x6740f0865f039d 0x143c283820081a3 0x7e4223869281e7 0x4bc249417583ae) (w 0x61601e8708825f 0x3ec07981d90b79 0x6360c280cf01de 0x73e1d3862f0a41))) (q (q (w 0x1a8429e86b709a9 0x16ca0e7c1cf03ba 0xefa02cc0590c7e 0x1c4402e805f07a2) (w 0x74404b80850966 0x664254864700b2 0x131c2df83f705f6 0x73c2a6850f0a5e)) (q (w 0x3bc07d84170216 0x61406780f901ca 0x136c24084a680b3 0x14ac35b84c480bb) (w 0x171202fc1e307da 0x63402c805f02f2 0x39407780fb0216 0x1660c280cf01f2))))))))) (q (q (q (q (q (q (q (q (w 0x10340e7873d04d5 0x83c05d80dc80bf 0x100c21480f309a6 0x17140ee805c8177) (w 0x17c1e080bb0a4e 0x1ada02ec2ff0602 0x16ec268853903ba 0xcc02e80590312)) (q (w 0x3ec01e84170216 0x33c07c80e501de 0x4743aa403d830a 0xf404c86b90a0a) (w 0x33c07780e5030a 0xd9c2dc403d8216 0x1761f6820680b3 0x40a02fc3ed0281))) (q (q (w 0x24c27b40bb8866 0x186c0c080aa81bb 0xef408585b90ab6 0xf41aa83410176) (w 0x3ce34284f08157 0x157431281810395 0x1642df41038b76 0x16ec1aa85b880b3)) (q (w 0x17602e803c823b 0x17405d80ab0205 0x17601e83bd0216 0x2ae2dc836d0b65) (w 0x13ac0fb85a709b9 0xdb404c80f30126 0xf42ee81a701ba 0x156c0c040bb8216)))) (q (q (q (w 0xfac06ec5370b72 0x2ec064803301ca 0x1761e4810b00ba 0x17405dc4770079) (w 0xcc296869c81e7 0x3cc02e803d082e 0x4740ba85dc80bb 0x17401e810b06c6)) (q (w 0x640cb80aa81e7 0xd440d180b70462 0x66091828f024e 0x24c15f8113054d) (w 0x66093828f0032 0x2ae1ad81830e09 0x40e28780ef09d5 0xcc04c845d02ea))) (q (q (w 0xf4166840d0032 0x66085805d01e6 0x3443c182c90825 0x3460ce84030866) (w 0x3ce04d81250e81 0x14dc07986810371 0x2941f5819d0136 0xcdc2ee80d1031e)) (q (w 0x42c19f8363082e 0x34600c805d007a 0x8c2079c3ed0b1d 0x48c07981130122) (w 0xf41a88033051e 0x3ce085805d01a2 0x6a409583cd0795 0x8410a834d0286))))) (q (q (q (q (w 0x41c11880bf005a 0x49c0ce81b50dd2 0x3cc173809b010e 0x6410b803d06a2) (w 0x66085805d01a2 0x7cc2b3402d8176 0x1a7402c805b058e 0x16e2a1812706a2)) (q (w 0x32401986f300b1 0xb402e810b00b6 0xb600c803d099e 0x6401e809300bd) (w 0x16c07d869c80b7 0x6600c803d005a 0x6425a81510739 0x168c3e0872c805b))) (q (q (w 0x64301839d0aee 0x13e410884f6807b 0x16e27884e509d2 0x15ec2b6845b0ae5) (w 0x1abc076851c80bb 0x59402e870907ee 0x12a424b809300b6 0x111404c801907ee)) (q (w 0xb42ee829b007a 0xf600c87b0805b 0x1761f58397044d 0xf417884450d05) (w 0x54401e402d805a 0x2ee11f845280bf 0x1c2a068c0190e61 0x11143d080f3853a)))) (q (q (q (w 0xf401685dd05e2 0x45c10981e8805b 0xe5402a8233050e 0x156138805708fa) (w 0x15402bc0ed0a35 0xfc3ac80bb04aa 0x12c4236808b047e 0x12a432984970c8e)) (q (w 0x41e1fb84af08b2 0x33c0b282ed055e 0x26401680190656 0xd8401e85dd088a) (w 0x44e17883a08217 0x59402e80a50659 0x1774049811300de 0x111408582b7005a))) (q (q (w 0xb600c803d05e2 0xb7a02ec4970ed1 0x168c08a82d3013e 0x8fc3008211068e) (w 0x191c24b80d10c06 0x15dc2f083f70952 0x346016821d0032 0x172085c3ad0ed1)) (q (w 0x16cc1fb84a9075a 0x112427d85bb0b7e 0x34417883c280bb 0x199419941138bba) (w 0xa142e2859f0756 0x125c2dc83e30422 0x16fc2d983f70952 0x874089856f0b76)))))) (q (q (q (q (q (w 0x177406882f1005a 0xb410e801900ba 0x19940df405d81a2 0xd5c1f183ab0a06) (w 0x13f427184f100b6 0xfac183405b89ee 0x41e08382c301c6 0x12a424b805b055e)) (q (w 0x264195809307ee 0xb410e80190bba 0x16e02e80d105e2 0xe6a089c4030519) (w 0x151c19e828d04f2 0xc7426f411585e2 0xeac0f380df085a 0xe7c0e183c50432))) (q (q (w 0x137428185d70cf2 0x11ec04c82f10126 0x5ec25684a30962 0x15e43688584822f) (w 0x15412a411d8afe 0x13f43ac803f0176 0x11b430a86370126 0x116432986470962)) (q (w 0x125c08e808b095e 0x15611f83f70952 0xfc083806b0271 0x6430d80930a06) (w 0x1540bd84b108da 0x125c08e805d0bba 0x8fc10e83f70952 0xb4068805b086a)))) (q (q (q (w 0x55424184f680d7 0x106c13983930126 0xf8c11e83750f5a 0x1540bd806b075a) (w 0x194c251811d0116 0x12a4256846d092e 0x103411f83f70962 0x10d402e802d043a)) (q (w 0xabc2ee80d100b6 0xa8c036813880ab 0x11541c9848902aa 0xdd43d6827300fa) (w 0x191c32984a30836 0x12c425484ad08da 0x16e1d6817b07ee 0x4e202ac05505d9))) (q (q (w 0x11540aa84890112 0xf1c139807d0726 0x191c258846d06ea 0xeb420d84ad0946) (w 0x1761fb84a90ca6 0xf1a035c4490e15 0x12b4251814f0f3e 0x1d5c0be406d875a)) (q (w 0x16e40a6861b00ba 0xde41f585cf0c22 0x1541288019081a 0xf406782f10656) (w 0xf4035802d0576 0x974012825680bb 0x26c156823504c6 0x10542cb81db010e))))) (q (q (q (q (w 0x158430a853d07e6 0x1b408a406b85e2 0x38c035817b0226 0xfdc25684a305e2) (w 0x1b6016837880d7 0xfac2e7805b0c35 0xa7c035843500da 0xfdc25684a300ba)) (q (w 0xfd4206838d019e 0xaec02a82510032 0xb601e832b005a 0xbb202ac68d0a05) (w 0x8d41e9402d805a 0x152202dc15303ae 0x171c30d405d8202 0x5d433080dd0b4a))) (q (q (w 0xfb402e83eb0b26 0x1c2c01e82f1005a 0x46c37685a480bb 0x186c017823f0616) (w 0x5341f586150bc6 0x16a035c019007a 0x177402dc44905e2 0x33c016806b007a)) (q (w 0xb6385805d08ee 0x1774222810501a5 0x1ae04d84ee80bb 0xf41f5855b00b9) (w 0xe601c825280bb 0x15a036c0ed0391 0xfac1f685930132 0xbb4016807d819e)))) (q (q (q (w 0x2260f6867e805b 0x2ee1f083810695 0x1432068c0f30e11 0x12fa069c4e901da) (w 0x37c07884df002a 0x5626e83a5079e 0x75c1f5803b0af1 0xf41e082f1081a)) (q (w 0x15bc23985b28077 0x34402e82d10076 0x191c258846500de 0x1e8420b83f70952) (w 0xf417885dd088a 0x3b423f877c8077 0xfdc258846500de 0xec2ee8099082e))) (q (q (w 0x674371834c81a3 0x3761ad83b3025a 0xf6c37183fb0ee5 0xfdc2548653002a) (w 0x3741ad812d033a 0x56277844509c6 0x67407686eb0a09 0x3b428340dd86b6)) (q (w 0x34c00a80a501ba 0x26c01d80d100ba 0xb42228099010e 0xf420b85dd05e2) (w 0x14a41ee8584802b 0x1760a385268077 0x13f42818435022d 0x151401d40a589ca))))))) (q (q (q (q (q (q (w 0x34607685148077 0x38c01d806d08e6 0x11940168019014a 0x142201dc3f70962) (w 0x3fa036c09901da 0x84c233825f02ce 0x8f401b86cb0002 0x28428d852102f6)) (q (w 0x11b401f80cb01da 0x128c14f84a90ca6 0x12c42328035095a 0x934385400187ee) (w 0xd62ee803d05e2 0x105c2ee80990075 0xde00a8035007a 0x264036800101a1))) (q (q (w 0xd0406780370112 0x17741fb84a9005a 0x60458015006a 0x3b4283873b00b9) (w 0x130200ac0e30152 0x1d542868505008a 0x38c00a80ed01ee 0x1bc1fb84a90132)) (q (w 0x105c2ee82f1005a 0x601a803d0002 0x177401e81930e15 0xadc05540018002) (w 0x5a00ac381088a 0x5e1ad80ab0552 0x1e841bd809309c6 0x5a01ac44505e2)))) (q (q (q (w 0x5e22287a106f6 0x6ea000c07d0001 0xd3415285df02da 0x4a402580bb04b6) (w 0x138c2778015048e 0xbc404980870136 0x6406d40158702 0xf401682cd006a)) (q (w 0x6600081e50a86 0x5c2ad836d0aa1 0x79400c80c90066 0xbc401682cd0a86) (w 0x1a4200bc001007a 0xf5c0b4834d048e 0x111415b835b0766 0xd4417881fb0436))) (q (q (w 0x16c07680588033 0x5404c805f093e 0x177400b80010032 0x1702000c02d007a) (w 0x16fa00ac43f088e 0x42aa4017805e 0x18cc328802e8033 0x103433385eb0c42)) (q (w 0x5c2d9402d802a 0x110c00bc3010b76 0x1034333802d0cae 0x7b40d74015802a) (w 0x661ff8018805b 0x641c88751071d 0xd63b6854a8033 0x400c809309fd))))) (q (q (q (q (w 0x3bc29140378ea2 0x6404c80010c12 0x13fa01bc751006e 0xf6049803b81de) (w 0x26400086090a46 0x13fa022c01907fa 0x64304809301f6 0xffc0008045002a)) (q (w 0x170200ac037071e 0x13fc126803781da 0xbc400085230126 0x1db400c8099002a) (w 0x2340194015802a 0xf42cc40198132 0x5400c852307e6 0x6600086170c12))) (q (q (w 0x146a01ec0f50a15 0x24c06d404581ea 0x3b404c851880b3 0x5402c803309ea) (w 0xcc04c851e80b3 0xfcc022405b802a 0x16c049808d007a 0x110c208405980b2)) (q (w 0x13aa02dc0590032 0x110c02d80330e46 0xff402c8019002a 0x1dc42db405b8032) (w 0x6600c805900b6 0x24c2aa40598eda 0xdc27f405b8002 0xcc00080990a46)))) (q (q (q (w 0x93402c801500b6 0xbc400a805b0066 0x1aa200ac0590032 0x112c31a4019862a) (w 0xfac2fd40338c16 0x1661898746806f 0x15d42fd836f0be5 0x31405e822a80b7)) (q (w 0x8b411782d480bb 0x1060bd804080bf 0x1d8a036c44d0ae9 0x1f60058005001e) (w 0x1404983f30b19 0x138c2ad800f0016 0x22e17784b88113 0x15a2050c0fb0111))) (q (q (w 0x1dc42b2407d80fa 0x2842a6807d05ce 0x155c3b6807c8143 0x3c00585e90142) (w 0xb9419c4005800a 0x1b4a050c30d00fb 0x108a052c45f097a 0x172c3aa84ef01de)) (q (w 0x8ac3b184b70126 0x98c133826d045e 0x2ae38b858d000a 0x1e6a05dc3130f35) (w 0xfa428040cb861a 0xfbc33340d18002 0x140c07785ac81a7 0x1d9a06dc59d0d1a)))))) (q (q (q (q (q (w 0x18ec06d860d0eda 0x192a06dc7070ba2 0xc3428840dd85de 0x10c421c860a81e3) (w 0x3fe32c83fc81e7 0x1db4345876d0d89 0x98413482fc8203 0x193c1218006820b)) (q (w 0x44e1d78190820f 0x6ca08ac3ad03da 0xf2052c119014a 0x162407d84e7011a) (w 0x166c242859b0ee2 0x45e2cc86c7007b 0x45a06bc0d70cf9 0x2d428841178bba))) (q (q (w 0x9a418687ba8237 0x48e329864c823b 0xcba093c23704b1 0xc94397412b84c2) (w 0x10cc34d412d876a 0x69405e81b88273 0x1aa403c822c8283 0xb820a1c7990f3a)) (q (w 0x12c200ec2cb003a 0x109a0a3c3f70b62 0x100c21581bd02e2 0xb043c08142829b) (w 0x536219814c829f 0x1b420a8c1ed0ac5 0x18620a9c6bb0932 0x13ca0aac3eb0002)))) (q (q (q (w 0x38c28240d181a2 0x1ae043806a82cb 0x1aa08dc3210235 0xb14065406b8126) (w 0x42e1ae810a8197 0x2aa0b3c36904bd 0xc543cd4007800e 0x1f6188807c82d3)) (q (w 0x15020b6c6c50b35 0x1eac3cb85fd062e 0x188c3bc84bd08be 0x1c3431a81ed0f1a) (w 0x19b42a0417185fe 0x424184816682eb 0x128425d8039005e 0x127424b849b08b2))) (q (q (w 0x140431e83e3075a 0x176c316810101e6 0x17b411f86190662 0x42608085008073) (w 0xe1431180390c69 0xffc1a8838906fe 0xa1201cc5fd0b06 0xeb42fe8619091e)) (q (w 0x1e3431180f30c7a 0x126c25d841c82cf 0x59c34485ec82f3 0x160c198870d0c6a) (w 0x5e41a140398072 0xeb40b882d50476 0x1c3431a84390c7a 0x37c29241678582))))) (q (q (q (q (w 0x1504160878105e6 0x5c619886590186 0xb2c11d805d05b1 0x50c17f833502a6) (w 0x16ac061854102e2 0x18f42b482c102ce 0x196438686350872 0x188c1a8833107fa)) (q (w 0xe41ff86190f1a 0x17da01cc1090b06 0x3b43ae405d86e2 0x172084c1010a02) (w 0x11ac30c863502f6 0x6c431184750db2 0x14042cd8365007e 0x7b401c81010212))) (q (q (w 0x50e08c81508213 0x140404f80a302e9 0x474338409f8202 0x100406e84a50d32) (w 0x28e19880330c6a 0x188c1d681130c31 0xe434c86630c6a 0x44e21c863d03da)) (q (w 0x3b401e86ff0cd9 0x11a4071805d0a82 0x140401c85ed007e 0x186439d82c10202) (w 0xb04051809f02f6 0x44c2f681090bfa 0x3fc01c84390c7a 0x38c2a0403f8662)))) (q (q (q (w 0xce01983fc80bb 0x12dc37a80bf00b9 0x21c1ff809b071e 0xf041f9803d033a) (w 0x4042808039026a 0xfc2d580ff0c32 0xce19880330662 0x40428080ed0a49)) (q (w 0x13a02ec33101fe 0x6d421784d90516 0x82c10680f70df6 0x4d42b481df039a) (w 0x198c0718541033a 0x404280833101fe 0xe401f85ab0066 0xce362803d00ba))) (q (q (w 0x6e401480f709b1 0x10bc25b815f02ae 0x1b6c24a87490106 0x38c2a0805d0066) (w 0x1b1401e819d01fe 0x140401c81350662 0xa601f85ab0202 0xce05483010149)) (q (w 0x4ca01cc0b90b5d 0x9bc083403d8046 0x75c0a58186807f 0x1c7c299404f832e) (w 0x4da02ec1e70406 0x27e0bb819b0816 0x45a051c1c7022d 0xfc408b40a583ae)))))))) (q (q (q (q (q (q (q (w 0xc3c18c83488203 0x44e1f981168213 0x43208ec0010ba5 0x3bc305410d810e) (w 0x14042e986390052 0x4ce04c85250126 0x2ee06580bb0019 0x16e209bc0b90e35)) (q (w 0x124058414b87de 0x18d41f786148163 0x8a20a8c7710daa 0x2aa027c1d7009e) (w 0x1e5a0afc097010a 0xe405541678c92 0x18ca01cc08f00fe 0x45a047c15106f2))) (q (q (w 0xb0433741718136 0x1b74078810682eb 0x19540064177817a 0x26408b40cb8196) (w 0x606302811682fb 0x17c20c1c0930a01 0x42f941858002 0x626014860a830f)) (q (w 0x30438d418d87e2 0x26e04d80aa831f 0x520c8c76d0051 0xfbc2c141998cc6) (w 0x113408b419b8af2 0x6a607d85c28347 0x146a0d7c3ef0c01 0x113408941b187de)))) (q (q (q (w 0x6ce329841c8227 0x1ab20dac0b90155 0x6f627a81bb8eda 0x18040dfc3ef0311) (w 0x7260498116838f 0x6f430081cb87e6 0x7343b6818c839b 0x6d60da8208831b)) (q (w 0x6360de818d0391 0x8aa070c0e10a5d 0xa243c08081026e 0x6642da41378582) (w 0x170c3c68089026e 0xa4405a80e0837b 0x542f385b50582 0x198c3c682e905ee))) (q (q (w 0x170c0de841f031a 0x2bc10440e18296 0x2d439240af836a 0x4060498100816b) (w 0x404049c09302d9 0x1dc4049416d8ee2 0x1402049c10101c2 0x38604984eb0ee2)) (q (w 0x3820dac4430785 0x24e04984f707de 0x45a070c1010d55 0x3a429b41bd810e) (w 0x17cc12480b5039b 0x3843c68619002a 0x2d627b818d0126 0x542f982f7026d))))) (q (q (q (q (w 0x2243c686190e86 0x198c05a84f701c2 0x63408d81cc816b 0x2d604984f7016a) (w 0x186405a81990be5 0x2d60e580e10f1a 0x4ac28f818f02bd 0x53c14487810472)) (q (w 0x24c044818d0662 0x1e3400a84f30582 0x46e05a80e10a02 0x24c08d82fb0a3d) (w 0x2d40c680e10a02 0x38405a85010862 0x2a43b740938cc6 0x21e043809a8153))) (q (q (w 0x17c43008015037d 0x8e4212812a802b 0xac0c78289069e 0xae00182c10f32) (w 0x4cc04dc0ef0361 0x1e3404986b9036a 0x26400ac78d002a 0xae04383fd0056)) (q (w 0x14d42db80e70999 0x2d4226819a816b 0x4ac21d843100e2 0xb640c78021004e) (w 0x24c00a82cd0f32 0x9fc13a80990f1a 0xac1f082cb0472 0x9e1fe80870006)))) (q (q (q (w 0x21c013824b0029 0x3b40d840158132 0x264015c14b004f 0xcc40c483fd089e) (w 0x45c00a80930eda 0xac04940158cc6 0xbc417983310312 0x1c40ad80648057)) (q (w 0x34003406580ea 0x3636b802a800f 0x24a015c06d0be1 0x1dc409981af0136) (w 0x16da036c00d0132 0x24c35c851901da 0x45c00a806d001a 0x1a006c1170132))) (q (q (w 0xc9421340078022 0xfcc00640158772 0xf4c04b827c80db 0x110c0ee837d0b0e) (w 0xbdc003407185f6 0x2661dd808785d2 0x26e1fe84410c01 0x1c405ac0ef0a35)) (q (w 0x26a038c09b0126 0x1c42dc809301f6 0xfc4006407180da 0x340368618801b) (w 0xab4003400d80e2 0x1c61f7802880db 0x72049c0ed0d0d 0x45a00ec40505d2)))))) (q (q (q (q (q (w 0x1dc42c1409b83aa 0xa4c21340e78d82 0x45a08dc3250c8a 0x6cc25441338dca) (w 0x56e1c18450826f 0x45a0c6c641022d 0x43c08b41998342 0x6860d58116821f)) (q (w 0x45a04ac095022d 0x20c08b41ab83a6 0x2760d3809c8107 0x45a03fc07f022d) (w 0x67c08b419d833a 0x69e24a8116833f 0x45a0d9c661022d 0x1d5408b41b58e6a))) (q (q (w 0x73630981168397 0x45a0e7c6fb022d 0x18a408b41d18746 0x756348811683a7) (w 0x45a0ebc7bd022d 0xa0c08b41d985be 0x77635e811683b7 0x45a0e0c1c1022d)) (q (w 0x19a408b41938326 0x78634b811683bf 0x45a035c06b022d 0x13c08b41838306) (w 0xe601c8116809f 0x45a086c10d022d 0xac08b401b8036 0xbac17c80068057)))) (q (q (q (w 0x1b6152806c822f 0x19ec03c879b00bd 0x6600c83150582 0x5da02fc2c10e25) (w 0x2aa007c00f02ea 0x3c160855f00f6 0x1ee1d68136801f 0x31c078803f05b1)) (q (w 0x3c16080590176 0x3c4008400f82ea 0x460ba80790caa 0x43201fc3e90219) (w 0x5c422b848707de 0xb0402c87a502ea 0x27203cc3170f32 0x4400780790f02))) (q (q (w 0x2e4065400f8582 0x20404482cb0456 0x5d416080c90122 0x1be03784fe8023) (w 0x25c04280bb0155 0x5d41608011001e 0xb0402c8006801f 0x3e00782ef05ca)) (q (w 0x4618281f106a5 0x1660cb843d0e71 0x16a03cc6a70391 0x7843db405b87ea) (w 0xc8c29940898bf2 0xad43d4834901ca 0x16d41f68088813b 0xfb4198802a8113))))) (q (q (q (q (w 0xe942e9402b89e6 0x10f41ea842d0212 0x117c02e802b0be2 0x13cc2d083f70962) (w 0xae21e83d706a2 0x17604e80f90995 0x1742f882b10211 0x16c0a3405d885a)) (q (w 0x1740f382030152 0x17627985a1087a 0x16c2fa873f013d 0x15d42d085530c56) (w 0x27402e802a813b 0x28c112402b89e6 0xd14054820307da 0xedc2fa805b0232))) (q (q (w 0x27401583ab0762 0x154c2d080890aea 0x13cc2fc85b5087a 0xfb40eb402b80f2) (w 0x1eda02dc1fd0762 0x16e0fe805b0eee 0x5241db83330f6d 0x16d42fc843d00b6)) (q (w 0xfb40ed405b8056 0x154c015805b00b2 0x17ea015c5f90b6a 0x16d421e802b07fa) (w 0x1c3c2fd402b8bf2 0x16e13b82fc80b3 0xf9a02ec1850f69 0x3d42b740898332)))) (q (q (q (w 0x1424195858101ce 0x15da04ec61f02fa 0xcac2c0809d0eda 0xfb401a409d8336) (w 0x11240c9801a813f 0x6e178809f014a 0x724279800109fd 0x1d6c2e0409f8eda)) (q (w 0x6c02c817d0002 0xd402cc09f0eda 0x54a01ac05907da 0xfa427f40598616) (w 0x12fc36482a0813f 0x44c2f940a989fa 0x2ee38c809c8173 0x2e603c80b909e5))) (q (q (w 0x5f42f880ef0a2d 0x1a9c03c84f30eda 0x9601286de80f3 0x1caa063c1450139) (w 0x32e05281b30502 0x12aa027c447009d 0xfa429140e78232 0x39e1af80e681e3)) (q (w 0x152a023c0470139 0x4260b681c9082e 0xb043d1801d020d 0x35c0ef401d848a) (w 0x77206bc419035a 0x35c16d820f039e 0x27a06bc0f501d2 0x13d405381830872))))))) (q (q (q (q (q (q (w 0x37c231409f81ae 0x27e0e4809f09be 0x38c282820f0319 0x35e0be809f01da) (w 0x146429a80950445 0x149421c80f0812b 0x2540be8505014e 0x3ec07180ed01ae)) (q (w 0xfa40c14095813e 0x3b406f84de813f 0x29c0b284dc814f 0x14d407184f4814f) (w 0x1c7427a40d785b6 0xc2c01740df8a3e 0x148c07684fe805f 0x1cc1d481a681d3))) (q (q (w 0x36418d801300c6 0x82c05f800901aa 0x4e03382050016 0x99403280230371) (w 0x2fc001819d0026 0x48c254400380ce 0xae4290851506e6 0x58c0394013857a)) (q (w 0x19c009800302b2 0x3b404985270a3a 0x2c10581e701be 0x2fc0ce86f5012a) (w 0xe0e4817d014e 0xc005c0c301a1 0x7240be80a701be 0x13f40e280408007)))) (q (q (q (w 0x9c28184dd09f2 0x1db404e844b0052 0x3a40dc812507fa 0x37c04a81e70006) (w 0x29c05f819d0dea 0x2fc0c681c902fa 0xe0e4817d014e 0x2c00180ed0395)) (q (w 0x7240be80df014e 0xe001806a8017 0x3b43b681b10051 0x37c00580e90006) (w 0x68a001c1c902fa 0xc94003400b859a 0x1a2404e4013863e 0x9e0e482ce8047))) (q (q (w 0x1a7a014c00d0f75 0x140574041833a 0x1961c2809c80c7 0x272049c18b0139) (w 0x5fc04e4095821e 0x2be0ca809c814f 0x27205fc1970139 0x14404e40c38712)) (q (w 0x136026809c80a3 0x272021c0430139 0x4ec04e404b8096 0x35608f809c81a3) (w 0x27206cc1210139 0x49404e40f18252 0x43609f809c820f 0x4c204ec13d0139))))) (q (q (q (q (w 0x4d4088410f826a 0x44e09a838e8223 0x3427c816d0b75 0x3442c580aa823f) (w 0x1ca068c051008e 0x140200fc077003e 0xfbc07940738002 0x1b5408983fe80ef)) (q (w 0x16611f80588243 0x48e0b986e70155 0x43a010c0210049 0x2f40a081b702de) (w 0x3441ff4025834a 0x11c0288571015a 0x1dc3064047819a 0x2cc29a805900a3))) (q (q (w 0xffc0328607008e 0x16dc00686030c02 0xeb40bc404782da 0x16dc03b860d0216) (w 0x178402385a302da 0xbd2023c00d0c06 0x180402386070176 0x10c417a40478046)) (q (w 0x181c08a805080b3 0x11c0b685b70706 0x14600686030c02 0x54c14c823b024d) (w 0xeb418581ef0842 0x15c429a80590c1a 0x168c05b80ad0166 0xd44006860300a2)))) (q (q (q (w 0xe0c303817b0c02 0x11c0b685b707fe 0xfcc03f4051819a 0x12402980ab0c02) (w 0x10fc089404980a2 0x182c028c3fd07fe 0x3402380490202 0x1824166805c808f)) (q (w 0x3540204047808e 0x272020c1ab0146 0x2ac0c080d90042 0x6840b883df033e) (w 0x8605f80a5037a 0x93a00ac0150131 0x752024c31502d2 0x14e160879902d2))) (q (q (w 0x3740034059862a 0x1a02ec4a50142 0x1b203bc07d0636 0x1b619d833905ca) (w 0x1f608380c503b1 0x13a2023c0470be1 0x1a03fc0fb0006 0x7c03a806100d2)) (q (w 0x24c05381c0803f 0x18604d8203043e 0xc2023c04709e9 0x92c07880430182) (w 0x1ccc07284ea8063 0x1d60ab86c280d3 0x1e62049c1c909ed 0x143d18013003a)))))) (q (q (q (q (q (w 0x760be80de8027 0x1ae204cc41707da 0x2642db84eb02fa 0x2aa04cc41707da) (w 0x962021c043009a 0x16c34a80ab0096 0x5c416581bd022e 0x1c11a80050582)) (q (w 0x53417480068097 0x27a026c139025a 0xa4c2f2805b87da 0xb0404c80490f32) (w 0x26e21b87648093 0xfb4013c3e9004d 0x162024c4190092 0xfb40ea4059800a))) (q (q (w 0x26404ec1690f32 0x12204cc0050582 0x46c04d40a181ca 0x150204dc2c1086e) (w 0x26c02c860b0142 0x2861f4809907da 0x182c051c0ef0a49 0x18404d80590092)) (q (w 0x1404c83ed0142 0xcfc044404987d2 0x5c402586950812 0x17c00982d507da) (w 0x141608049001e 0x1e3c04387808027 0x52024c2c100c6 0x13aa00ac005086e)))) (q (q (q (w 0xb74035404b81ae 0x4c16080490096 0x9c1f6809f07da 0x35a013c3ed0832) (w 0x2aa024c0270192 0x12e16e81bd02e2 0xfb400982c10092 0x394025852e8093)) (q (w 0x4c16080490b6e 0x5f2024c02707da 0x3bc282404b87da 0x9c3da804b01ca) (w 0x9e0248013002a 0xb7400a83ed007d 0x12401382c10026 0x4c00280528027))) (q (q (w 0x1342e9401387da 0x19da009c0050026 0xfb420c81c9003a 0x540058012802b) (w 0x2e3d883e907da 0x1400582c10139 0x4e00280188017 0x35a00ac0910155)) (q (w 0x660058329062a 0x72400c80690731 0xc5420c80cb05ee 0x2c192831f000e) (w 0x2e1f483ed0ba6 0x9200cc321000d 0x1a004c00d0012 0x172003c2ab0566))))) (q (q (q (q (w 0x140a7401d888a 0x9e00281f4804b 0x13a01fc00503a5 0x140e64049800a) (w 0x13600281228097 0x102010c0050041 0x3d426e4005800a 0x18643b885b88083)) (q (w 0xbfc3c8404f87e6 0xeb416c82d70476 0x16603283fe80a7 0xf6086803d018d) (w 0x5202ec29506ed 0x6c2e040158102 0x30c1fc405f8c72 0x13dc0b685b880c3))) (q (q (w 0x152c07780f507e6 0x13e027854a80c7 0x18e2ca806302c1 0x18a032c76d0311) (w 0x18e1f8854b0322 0x17f2030c44f00c1 0x3ec027406980f2 0x234358404f8b2a)) (q (w 0x152c0c8804f00c6 0x5b426f404f87e2 0x1942d140638a5e 0xae01585fe80cb) (w 0x1ae2f8800b0c19 0x17ca03cc0010c15 0x1da040c61b0016 0x62036c06d0116)))) (q (q (q (w 0xfb40274019864e 0x8203bc1c9009f 0x1ec28e4021888e 0x72c2908505031e) (w 0x117c07681eb02fa 0x13c16083f70962 0x1fe027807e80f7 0x82043c04f02f9)) (q (w 0x5c2db4021809e 0x22602781bc802f 0x682045c0f50a39 0x13c0b8408d809e) (w 0x266027819c8123 0x20a04dc04f0149 0x13c0da4083809e 0x27e02781a2813b))) (q (q (w 0x4ca050c04f03a1 0x13c01f40a5809e 0x1560278054807f 0x122053c04f0305) (w 0x13c01c4049809e 0x2b602781ca8073 0x32a025c04f0095 0x13c00140b3809e)) (q (w 0x25602780948007 0x1203ec04f00f9 0x13c0494005809e 0x560588014809f) (w 0x2340af83e505b9 0x24e033816a811b 0x1822058c1890c71 0x24c00f406b80d6)))))))))) (q (q (q (q (q (w 0x1c04b80ab0182 0xc5c041804308de 0x16e41f585c0803f 0x1be03b806e8087) (w 0x1c22041c3e90e4d 0x2aa049c32d02ce 0x13fa05bc0910ce6 0x6405b40bd80ee)) (q (w 0x662e987a30112 0x2de07780870a45 0x1ecc02180fb00dd 0x22405280aa8087) (w 0x22404880aa814b 0x31604f80ce8187 0x26c05f84470441 0x2fc04a8026817f))) (q (q (w 0x1405240218042 0x24c002c09900fa 0x24e043852480fb 0x7fc01380950079) (w 0x2bc018821f0716 0x8405680f90982 0x1404e8093010e 0x33c03e801901de)) (q (w 0x3143d883e90086 0xea002c70f0f62 0x148c02186090212 0x1a2002c005010e) (w 0x147a00cc5f307de 0x40c010c077010e 0x37a013c08700ee 0xee03b8031810e)))) (q (q (q (w 0xa2013c0270b6e 0x14a012c025020a 0x30c11c812b0182 0xb0420c87810512) (w 0x4bc1204029804a 0x9417f802905c6 0xffc1a886a30ec2 0x9c0a88023001a)) (q (w 0x140e38087000a 0x6401380050ee2 0x56c1ff4019800a 0x13aa012c41907fa) (w 0x12013c09f0082 0x27c27e4025804a 0x64012807709da 0x13c2012c00502a2))) (q (q (w 0x64012809f00ee 0xa6048804c804b 0x21c00c8077004d 0x3401282510242) (w 0xa2012c019000a 0x182a004c0990012 0x181c30083ef0ea2 0x13e2012c025000a)) (q (w 0x9e27584f7022a 0x44a014c00909d1 0x3401383ff0072 0x1dc01440398782) (w 0x1400c80250072 0x29a014c019013e 0x2a4025844307de 0x125c00884a109be))))) (q (q (q (w 0xd642ac83ad0232 0xf0404f804f023e 0x169201cc109042e 0x6401480390012) (w 0x1d3a01ec025000a 0x1dc401c803d0012 0x1400c80250052 0x45400185a28013)) (q (w 0x180c30080250032 0x96002800d0012 0x942db8771037d 0x1600280090c02) (w 0x142f880b90031 0x185c000805a800b 0x29c00080bc8013 0x1400483ef000a))) (w 0x55407d85c08013 0xfa4004c0050012 0x13f2004c0090e4e 0x6605380bb081e))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16979533911),(1,1499201),(2,15033426006),(3,123709689569425),(4,1117015865776136289),(5,17114521721),(6,2040039),(7,15101255881),(8,314470925933374899175100301343),(9,140204712927447),(10,13490184345),(11,594280740356652543638118260800),(12,1121464484452696088),(13,16980385985),(14,139104395993303),(15,42208120872938807362908009699583598632),(16,794689),(17,16711753768),(19,569510452118998646340461076504),(21,963839597006733376),(22,38387564200847577683779625),(23,4685981958110806876191),(24,15033630785),(25,314470925933356879279032705049),(26,16980386006),(27,136353803968598),(29,1835073),(31,1148557009375207615),(34,85768618647617),(35,123159664394264),(36,16980517057),(40,1139547610359070761),(42,17046683672),(43,85768618385433),(44,16712081448),(46,77380661434360916971323512),(47,1117016410968490048),(48,1121520015763841064),(49,1121483172929060888),(50,1121496371095666742),(52,136903559970902),(53,1117015861346697302),(54,140752589496479),(55,2031640),(56,138555177050213),(57,684615321202122776),(58,7674624748118955139214),(59,153),(60,1008874494372872279),(61,594276203305804805725825196057),(63,83569393803318),(64,69277353541718),(65,2031741),(67,157),(68,147),(69,1035913683048079425),(70,69823657405490846865023133),(71,16107708528),(77,16980123837),(79,53332085645337),(80,1153027618150055952),(81,1134992876326625305),(83,16912449560),(85,9798992004),(88,138546787582048),(89,140204712763585),(90,85768618647577),(91,136347495702553),(93,139104932995112),(94,16643981336),(95,1139543209829449768),(97,134),(105,1157494381520658496),(109,2080894),(112,1024024),(115,38387564200843728721879071),(116,1116978479696379969),(121,140204443664480),(126,11806425149670295044137),(127,136897519943744),(132,1581209),(136,94569074032681),(137,1080992019110232105),(138,38387564200851425974476841),(142,991319),(161,38387564205356125113475113),(165,12885925952),(168,16711688304),(174,77380587633869426144059580),(195,139102583201892),(200,16711950460),(212,1135012667535925273),(215,15033409632),(221,136904298397720),(366,8523395679382683246727),(437,136347026006057),(536,17114833145),(540,17114800353),(559,3547447),(567,1139531116677685405),(624,4685981958111478079561),(630,139104932995273),(742,109959283875945),(801,1720444882952577055),(806,1720444884228038718),(809,3383679),(814,1157562001888608320),(819,1157494381789249600),(854,16912678936),(860,105563586043929),(875,16711950529),(891,1117015860943790105),(892,17114800321),(896,16913465468),(899,17046683769),(915,16644022392),(916,16913465464),(934,67103316034419602213765266),(936,16980582641),(943,15436062822),(949,9372081033455855206592),(950,16980582625),(952,16980582593),(969,16712081633),(970,136904768757953),(981,11437553330685716389913)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2743073,get4 s2743073 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2743073 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x16fa012c0bb0351 0x2400c802501f6 0x106402c876a8033 0x6600c840d0012) (w 0x13f2012c3ef0089 0x142014c07709da 0x640538029001a 0x170a00cc0fb0012)) (q (w 0x2400c85bf0ea2 0x6404380248033 0x13fa00cc0190296 0x124380402580e6) (w 0x600080b68053 0xa600c8029011d 0x601280010e01 0x640a880830051))) (q (q (w 0x185c0c386188033 0x178c0168022804b 0xa600685b90c1e 0x18a016c1150115) (w 0x5c08c8011002a 0xa2008c02d0b76 0x34180860f09c2 0xec0118016802b)) (q (w 0x3400c83c1000a 0x21c35c40178012 0x21c00880148047 0x641e08005004e) (w 0x4600b8009001a 0x4407d80330b75 0x3400c8005002e 0x1fc27540098012)))) (q (q (q (w 0x26004802300ee 0x2408480010009 0x463b880a68003 0x1dc400880870145) (w 0x2d2000c0090002 0x407083ef010e 0xb3407680468003 0x400280870a32)) (q (w 0x1403c860901fe 0x430083ef0002 0x400e85f28003 0x92002c6190c2a) (w 0x186400282cd0eda 0x1e4c30b83e90002 0x190a002c0010c2a 0x3c000400985fe))) (q (q (w 0x461f58004801f 0x1d3200ac3ef0009 0x30a00bc2c10112 0x66160831705ba) (w 0x16002876d00e1 0x3a200ec0110179 0x6c2e08023810e 0x32400083310162)) (q (w 0x4600e8011002a 0x1600880050001 0x12008c6d70001 0x1dc0dd40158286) (w 0x1ea00ec00100de 0xf042d2800f0b9a 0x3e00e83eb000a 0x1c088806700e9))))) (q (q (q (q (w 0x25c237808d0156 0x7c0744007810a 0x3dc26b80e30a7e 0x2c406482170832) (w 0x3c00e80010662 0x5c004853e803f 0x16a406480010032 0x1a004c4790ca6)) (q (w 0x135c0e180e9062e 0x38c07b80fd0a7e 0x18840f680c90002 0x24002836b002a) (w 0x7c1b580150c42 0xcc400785a90162 0x1e00e80050002 0xc003872707d2))) (q (q (w 0x260c88000800f 0xfbc04380570039 0xda003c0070012 0xfbc00385f300d2) (w 0x16e2003c0070be6 0x17a007c6190036 0x1c000800f07d6 0x17a007c0010322)) (q (w 0x3a00ac0b10eda 0x1b5c2dc401787d2 0x400383ef0c2e 0x92003c00f002e) (w 0xfd400382cd07d6 0x1eac27b400f87d2 0x193425e845f00ee 0x169400681ed0c1e)))) (q (q (q (w 0x3c00380050c2e 0x3c3b680bc802f 0x32401140198002 0x400c876d001e) (w 0x2c41f780168033 0x3c00083310032 0x41988014802f 0x3c3934015801e)) (q (w 0x6e00b80150033 0x5200ec0e10029 0x28200fc0170296 0x146c017853701d6) (w 0xfbc00380050bc6 0x7c030844f010e 0x6c00e8001002a 0x5c00a875f002e))) (q (q (w 0x5200ec01b001a 0x39c29b4015802e 0xfbc00380050c1e 0xf043ca811300da) (w 0x400f844f000a 0x7400a801b001a 0x16941f78064800b 0x419880050b52)) (q (w 0x17c001c003001e 0x600c8001001e 0x4400040058012 0x600280030296) (w 0x430b811d0101 0x1aa002c3eb0007 0x18e4037801301f6 0x4002863b0bf6)))))) (q (q (q (q (w 0xb3401a86f6800f 0x1bc0028639000e 0x202001c00307de 0x1e08e800107d6) (w 0xa004c00100a9 0x2403b86ad0862 0x18f43b680308013 0x400480c90006)) (q (w 0x26000861b07de 0xc004802101e5 0x8421c81ae801b 0xe00680030012) (w 0x2600087070c75 0x24005811d0055 0x572005c0010006 0x18e404d84030166))) (q (q (w 0xc2e080090cce 0x3630b83ef0002 0x18cc394803f017d 0x24001800b0b82) (w 0xf04003800c8013 0x19741fe40078012 0xfbc0008003000e 0x18f2004c0030b72)) (q (w 0x400480070ee2 0x2e000861b07de 0x2c00486f9000d 0x2600080da800f) (w 0x1c000809f00d5 0x172003c06f023a 0x170433386390136 0x80c1f780010c76)))) (q (w 0x182430b80e50a7e 0xc00385c10c76 0x17a003c00100de 0x1400380030e4e) (w 0xfd406983fc800b 0x400180050b72 0x480050df2 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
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
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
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
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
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
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h28 h44 h58 h59 h64 h74 h92 h106 h108 h114 h123
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2743073 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1588,(R (R (R Z3104 u92 92) u108 108) u122 122),(R Z4133 u114 114)⟩,⟨(R u106 (R u74 Z489 74) 106),(R u101 Z1939 101),Z3663,(R u106 (R u74 Z489 74) 106)⟩,⟨(R u85 (R u65 Z862 65) 85),Z2388,Z3938,(R u85 (R u65 Z862 65) 85)⟩,⟨Z1214,Z2683,Z4031,Z1214⟩⟩,⟨⟨(R u65 Z116 65),(R Z1654 u92 92),(R (R Z3236 u59 59) u64 64),Z4151⟩,⟨Z516,Z2031,Z3826,Z516⟩,⟨Z968,Z2421,Z3957,Z968⟩,⟨(R u121 Z1271 121),Z2765,Z4055,(R u121 Z1271 121)⟩⟩,⟨⟨Z172,Z1785,Z3302,Z172⟩,⟨Z556,(R u121 (R u106 Z2093 106) 121),Z3896,Z556⟩,⟨(R Z1039 u92 92),Z2594,Z3979,(R Z1039 u92 92)⟩,⟨Z1496,Z2859,Z4076,Z1496⟩⟩,⟨⟨Z288,(R u101 Z1889 101),Z3341,Z288⟩,⟨(R u16 Z781 16),Z2325,Z3920,(R u16 Z781 16)⟩,⟨(R u85 Z1109 85),Z2655,Z4010,(R u85 Z1109 85)⟩,⟨Z1544,(R u121 Z2942 121),Z4105,Z1544⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1595,(R u121 Z3143 121),Z4138⟩,⟨(R u74 Z496 74),(R u37 Z1971 37),Z3690,(R u74 Z496 74)⟩,⟨Z896,Z2399,Z3943,Z896⟩,⟨Z1218,Z2693,Z4035,Z1218⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1658 u80 80) u92 92),(R Z3259 u123 123),Z4155⟩,⟨Z522,Z2045,Z3858,Z522⟩,⟨Z972,Z2427,Z3963,Z972⟩,⟨(R u74 Z1331 74),(R Z2802 u114 114),Z4062,(R u74 Z1331 74)⟩⟩,⟨⟨Z176,Z1808,Z3306,Z176⟩,⟨Z565,(R u106 (R u74 Z2150 74) 106),Z3906,Z565⟩,⟨(R u85 Z1060 85),(R Z2642 u123 123),Z3984,(R u85 Z1060 85)⟩,⟨Z1529,(R Z2885 u64 64),Z4084,Z1529⟩⟩,⟨⟨Z333,(R u101 Z1895 101),Z3508,Z333⟩,⟨(R u16 Z787 16),(R u106 Z2361 106),Z3924,(R u16 Z787 16)⟩,⟨(R u85 Z1156 85),Z2659,Z4014,(R u85 Z1156 85)⟩,⟨Z1557,(R u58 (R u57 Z2947 57) 58),Z4110,Z1557⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1599,(R Z3206 u122 122),(R Z4142 u114 114)⟩,⟨(R u106 (R u74 Z500 74) 106),(R u101 Z1995 101),Z3756,(R u106 (R u74 Z500 74) 106)⟩,⟨(R Z932 u114 114),Z2412,Z3947,(R Z932 u114 114)⟩,⟨Z1222,(R Z2697 u114 114),Z4041,Z1222⟩⟩,⟨⟨Z139,(R u101 (R u65 Z1704 65) 101),Z3291,Z4161⟩,⟨Z543,Z2051,Z3864,Z543⟩,⟨Z985,Z2435,Z3969,Z985⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),Z2837,Z4066,(R (R (R Z1364 u25 25) u28 28) u59 59)⟩⟩,⟨⟨Z181,Z1818,Z3314,Z181⟩,⟨Z648,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3911,Z648⟩,⟨(R u85 Z1069 85),Z2647,Z3994,(R u85 Z1069 85)⟩,⟨Z1536,Z2899,(R Z4088 u114 114),Z1536⟩⟩,⟨⟨(R Z401 u80 80),(R u37 Z1906 37),Z3572,(R Z401 u80 80)⟩,⟨(R u16 Z791 16),(R u106 Z2367 106),Z3928,(R u16 Z791 16)⟩,⟨(R u85 Z1170 85),Z2663,Z4021,(R u85 Z1170 85)⟩,⟨Z1572,(R u58 (R u57 Z2953 57) 58),Z4124,Z1572⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z1628 u28 28) u64 64),Z3211,(R Z4146 u114 114)⟩,⟨(R u106 (R u74 Z504 74) 106),Z2011,Z3787,(R u106 (R u74 Z504 74) 106)⟩,⟨Z945,Z2416,Z3952,Z945⟩,⟨Z1227,(R u101 (R u85 Z2742 85) 101),Z4047,Z1227⟩⟩,⟨⟨Z156,(R Z1761 u114 114),Z3296,Z4165⟩,⟨Z547,Z2055,Z3883,Z547⟩,⟨(R Z1015 u28 28),(R (R Z2484 u80 80) u108 108),Z3974,(R Z1015 u28 28)⟩,⟨(R (R Z1391 u92 92) u123 123),Z2849,(R Z4071 u114 114),(R (R Z1391 u92 92) u123 123)⟩⟩,⟨⟨Z186,(R Z1866 u108 108),Z3328,Z186⟩,⟨(R Z772 u80 80),(R (R Z2220 u108 108) u123 123),Z3916,(R Z772 u80 80)⟩,⟨(R u85 Z1104 85),Z2651,(R Z4001 u114 114),(R u85 Z1104 85)⟩,⟨Z1540,Z2911,Z4098,Z1540⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R u101 Z1934 101),Z3614,(R u74 (R u65 Z434 65) 74)⟩,⟨(R u16 Z795 16),(R u106 Z2373 106),Z3933,(R u16 Z795 16)⟩,⟨Z1193,Z2678,(R Z4026 u114 114),Z1193⟩,⟨Z1584,(R (R (R Z3099 u108 108) u122 122) u123 123),Z4129,Z1584⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1589,(R u121 Z3132 121),Z4134⟩,⟨(R u74 Z491 74),(R u37 Z1959 37),Z3668,(R u74 Z491 74)⟩,⟨(R u85 (R u65 Z868 65) 85),Z2389,Z3939,(R u85 (R u65 Z868 65) 85)⟩,⟨Z1215,Z2690,Z4032,Z1215⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1655 u80 80) u92 92),(R (R Z3237 u59 59) u61 61),Z4152⟩,⟨Z518,Z2033,Z3829,Z518⟩,⟨Z969,Z2424,Z3958,Z969⟩,⟨(R u121 Z1274 121),Z2778,Z4056,(R u121 Z1274 121)⟩⟩,⟨⟨Z173,Z1796,Z3303,Z173⟩,⟨Z557,(R u121 (R u106 Z2096 106) 121),Z3900,Z557⟩,⟨(R Z1040 u92 92),(R (R Z2615 u49 49) u59 59),Z3980,(R Z1040 u92 92)⟩,⟨Z1500,(R Z2880 u64 64),Z4077,Z1500⟩⟩,⟨⟨Z289,(R u101 Z1890 101),Z3432,Z289⟩,⟨(R u16 Z783 16),Z2329,Z3921,(R u16 Z783 16)⟩,⟨(R u85 Z1110 85),Z2656,Z4011,(R u85 Z1110 85)⟩,⟨Z1545,(R u121 Z2943 121),(R Z4106 u114 114),Z1545⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1596,(R u121 Z3144 121),Z4139⟩,⟨(R u74 Z497 74),Z1983,Z3716,(R u74 Z497 74)⟩,⟨Z898,Z2401,Z3944,Z898⟩,⟨Z1219,(R Z2694 u114 114),Z4036,Z1219⟩⟩,⟨⟨(R u65 Z128 65),(R u101 (R u65 Z1692 65) 101),(R Z3260 u123 123),Z4157⟩,⟨Z531,Z2046,Z3861,Z531⟩,⟨Z980,Z2428,Z3964,Z980⟩,⟨(R (R Z1336 u92 92) u122 122),Z2806,Z4063,(R (R Z1336 u92 92) u122 122)⟩⟩,⟨⟨Z177,Z1811,Z3307,Z177⟩,⟨(R (R (R Z589 u10 10) u28 28) u44 44),(R (R (R u106 Z2164 106) u108 108) u122 122),Z3908,(R (R (R Z589 u10 10) u28 28) u44 44)⟩,⟨(R u85 Z1062 85),(R Z2644 u123 123),Z3987,(R u85 Z1062 85)⟩,⟨Z1530,Z2889,Z4085,Z1530⟩⟩,⟨⟨Z334,(R u101 Z1896 101),Z3512,Z334⟩,⟨(R u16 Z788 16),(R u106 Z2362 106),Z3925,(R u16 Z788 16)⟩,⟨(R u85 Z1157 85),Z2660,Z4016,(R u85 Z1157 85)⟩,⟨Z1559,(R u58 (R u57 Z2948 57) 58),Z4111,Z1559⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1601,(R Z3207 u122 122),(R Z4143 u114 114)⟩,⟨(R u106 (R u74 Z501 74) 106),(R u101 Z1996 101),Z3758,(R u106 (R u74 Z501 74) 106)⟩,⟨(R Z934 u114 114),Z2413,Z3948,(R Z934 u114 114)⟩,⟨Z1223,(R u37 (R u21 Z2710 21) 37),(R Z4042 u114 114),Z1223⟩⟩,⟨⟨Z141,Z1728,Z3292,Z4162⟩,⟨Z544,Z2052,Z3868,Z544⟩,⟨Z988,(R (R Z2456 u44 44) u64 64),Z3971,Z988⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),Z2839,Z4067,(R (R (R Z1365 u25 25) u28 28) u59 59)⟩⟩,⟨⟨Z182,(R Z1842 u44 44),Z3321,Z182⟩,⟨(R Z665 u69 69),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3913,(R Z665 u69 69)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2648,Z3998,(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1537,Z2907,Z4094,Z1537⟩⟩,⟨⟨(R Z403 u80 80),(R u37 Z1908 37),Z3575,(R Z403 u80 80)⟩,⟨(R u16 Z792 16),(R u106 Z2368 106),Z3930,(R u16 Z792 16)⟩,⟨(R u85 Z1171 85),Z2664,Z4022,(R u85 Z1171 85)⟩,⟨Z1580,(R u58 (R u57 Z2955 57) 58),(R Z4125 u114 114),Z1580⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z1634,(R (R (R Z3232 u59 59) u61 61) u64 64),(R Z4147 u114 114)⟩,⟨(R u106 (R u74 Z505 74) 106),Z2017,Z3789,(R u106 (R u74 Z505 74) 106)⟩,⟨Z946,Z2417,(R Z3953 u114 114),Z946⟩,⟨Z1228,(R u101 (R u85 Z2745 85) 101),Z4048,Z1228⟩⟩,⟨⟨Z158,Z1765,Z3297,Z4166⟩,⟨Z550,Z2056,Z3884,Z550⟩,⟨Z1025,(R (R Z2486 u80 80) u108 108),Z3976,Z1025⟩,⟨(R (R Z1392 u92 92) u123 123),Z2850,Z4072,(R (R Z1392 u92 92) u123 123)⟩⟩,⟨⟨Z187,(R Z1869 u108 108),Z3333,Z187⟩,⟨(R Z774 u80 80),(R (R Z2221 u108 108) u123 123),Z3917,(R Z774 u80 80)⟩,⟨(R u85 Z1105 85),Z2652,(R Z4002 u114 114),(R u85 Z1105 85)⟩,⟨Z1541,(R u121 Z2939 121),Z4099,Z1541⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R u101 Z1935 101),Z3619,(R u74 (R u65 Z437 65) 74)⟩,⟨(R u16 Z796 16),(R u106 Z2374 106),Z3935,(R u16 Z796 16)⟩,⟨Z1200,Z2680,Z4027,Z1200⟩,⟨Z1585,(R (R (R Z3100 u92 92) u122 122) u123 123),Z4130,Z1585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1591,(R u121 Z3137 121),Z4136⟩,⟨(R u106 (R u74 Z492 74) 106),(R u37 Z1960 37),Z3670,(R u106 (R u74 Z492 74) 106)⟩,⟨(R u85 (R u65 Z873 65) 85),Z2392,Z3940,(R u85 (R u65 Z873 65) 85)⟩,⟨Z1216,Z2691,Z4033,Z1216⟩⟩,⟨⟨(R u65 Z118 65),(R Z1656 u80 80),Z3245,Z4153⟩,⟨Z519,Z2042,Z3830,Z519⟩,⟨Z970,Z2425,Z3959,Z970⟩,⟨(R u121 Z1277 121),Z2793,(R Z4057 u114 114),(R u121 Z1277 121)⟩⟩,⟨⟨Z174,Z1800,Z3304,Z174⟩,⟨Z558,(R u121 Z2102 121),Z3901,Z558⟩,⟨(R Z1041 u92 92),(R (R Z2616 u49 49) u59 59),Z3982,(R Z1041 u92 92)⟩,⟨Z1516,(R Z2881 u64 64),Z4078,Z1516⟩⟩,⟨⟨(R Z298 u69 69),(R u101 Z1891 101),Z3439,(R Z298 u69 69)⟩,⟨(R u16 Z784 16),(R u106 Z2356 106),Z3922,(R u16 Z784 16)⟩,⟨(R u85 Z1111 85),Z2657,Z4012,(R u85 Z1111 85)⟩,⟨Z1546,(R u121 Z2944 121),Z4107,Z1546⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1597,Z3158,Z4140⟩,⟨(R u106 (R u74 Z498 74) 106),(R u101 Z1986 101),Z3719,(R u106 (R u74 Z498 74) 106)⟩,⟨Z899,Z2409,Z3945,Z899⟩,⟨Z1220,(R Z2695 u114 114),Z4037,Z1220⟩⟩,⟨⟨(R u65 Z129 65),(R u101 (R u65 Z1698 65) 101),(R Z3262 u123 123),Z4158⟩,⟨Z541,Z2048,Z3862,Z541⟩,⟨Z982,Z2430,Z3965,Z982⟩,⟨Z1341,Z2811,Z4064,Z1341⟩⟩,⟨⟨Z179,Z1813,Z3308,Z179⟩,⟨(R (R (R Z616 u80 80) u92 92) u108 108),Z2170,Z3909,(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨(R u85 Z1066 85),(R Z2645 u123 123),Z3988,(R u85 Z1066 85)⟩,⟨Z1532,Z2894,Z4086,Z1532⟩⟩,⟨⟨(R u16 Z371 16),(R u101 Z1898 101),Z3515,(R u16 Z371 16)⟩,⟨(R u16 Z789 16),Z2365,Z3926,(R u16 Z789 16)⟩,⟨(R u85 Z1159 85),Z2661,Z4018,(R u85 Z1159 85)⟩,⟨Z1560,(R u58 (R u57 Z2950 57) 58),Z4112,Z1560⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1603,(R Z3209 u122 122),(R Z4144 u114 114)⟩,⟨(R u74 Z502 74),(R u101 Z1998 101),Z3763,(R u74 Z502 74)⟩,⟨Z936,Z2414,Z3949,Z936⟩,⟨Z1225,(R u37 (R u21 Z2716 21) 37),Z4043,Z1225⟩⟩,⟨⟨Z149,(R u106 Z1749 106),Z3293,Z4163⟩,⟨Z545,Z2053,Z3880,Z545⟩,⟨Z989,Z2464,Z3972,Z989⟩,⟨(R (R Z1389 u92 92) u123 123),Z2840,Z4069,(R (R Z1389 u92 92) u123 123)⟩⟩,⟨⟨Z184,(R Z1843 u44 44),Z3325,Z184⟩,⟨(R Z669 u69 69),(R (R Z2217 u108 108) u123 123),Z3914,(R Z669 u69 69)⟩,⟨(R u21 Z1083 21),Z2649,Z3999,(R u21 Z1083 21)⟩,⟨Z1538,Z2909,Z4096,Z1538⟩⟩,⟨⟨(R Z404 u80 80),(R u101 Z1932 101),Z3577,(R Z404 u80 80)⟩,⟨(R u16 Z793 16),Z2369,Z3931,(R u16 Z793 16)⟩,⟨Z1180,Z2665,Z4024,Z1180⟩,⟨Z1582,Z3052,Z4126,Z1582⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z1647,(R (R (R Z3233 u59 59) u61 61) u64 64),Z4148⟩,⟨(R u74 Z506 74),Z2023,Z3791,(R u74 Z506 74)⟩,⟨Z962,Z2418,Z3954,Z962⟩,⟨(R u121 Z1265 121),(R u101 (R u85 Z2746 85) 101),Z4049,(R u121 Z1265 121)⟩⟩,⟨⟨Z159,Z1770,Z3299,Z4167⟩,⟨Z554,Z2057,Z3886,Z554⟩,⟨(R Z1036 u92 92),(R (R Z2487 u80 80) u108 108),Z3977,(R Z1036 u92 92)⟩,⟨(R u85 Z1475 85),Z2855,Z4074,(R u85 Z1475 85)⟩⟩,⟨⟨Z284,(R Z1870 u108 108),Z3335,Z284⟩,⟨(R Z775 u80 80),(R Z2222 u123 123),Z3918,(R Z775 u80 80)⟩,⟨(R u85 Z1106 85),Z2653,Z4004,(R u85 Z1106 85)⟩,⟨Z1542,(R u121 Z2940 121),Z4100,Z1542⟩⟩,⟨⟨(R u74 Z486 74),(R u101 Z1937 101),Z3620,(R u74 Z486 74)⟩,⟨(R u16 Z797 16),Z2379,Z3936,(R u16 Z797 16)⟩,⟨Z1201,Z2681,Z4029,Z1201⟩,⟨Z1586,(R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123),Z4131,Z1586⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1592,(R u121 Z3138 121),Z4137⟩,⟨(R u106 (R u74 Z495 74) 106),(R u37 Z1961 37),Z3680,(R u106 (R u74 Z495 74) 106)⟩,⟨(R u85 (R u65 Z875 65) 85),Z2394,Z3942,(R u85 (R u65 Z875 65) 85)⟩,⟨Z1217,Z2692,Z4034,Z1217⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1657 u80 80) u92 92),(R Z3258 u123 123),Z4154⟩,⟨Z521,Z2044,Z3854,Z521⟩,⟨Z971,Z2426,Z3960,Z971⟩,⟨Z1288,Z2794,Z4058,Z1288⟩⟩,⟨⟨Z175,Z1801,Z3305,Z175⟩,⟨Z559,(R u121 Z2106 121),Z3903,Z559⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R Z2618 u49 49) u59 59),Z3983,(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1527,(R Z2884 u64 64),Z4080,Z1527⟩⟩,⟨⟨Z331,(R u101 Z1894 101),Z3505,Z331⟩,⟨(R u16 Z785 16),Z2358,Z3923,(R u16 Z785 16)⟩,⟨(R u21 Z1142 21),Z2658,Z4013,(R u21 Z1142 21)⟩,⟨Z1553,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4109,Z1553⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1598,(R Z3205 u122 122),(R Z4141 u114 114)⟩,⟨(R u74 Z499 74),(R u101 Z1987 101),Z3721,(R u74 Z499 74)⟩,⟨Z920,Z2411,Z3946,Z920⟩,⟨Z1221,(R Z2696 u114 114),Z4038,Z1221⟩⟩,⟨⟨(R u65 Z130 65),(R u101 (R u65 Z1703 65) 101),(R Z3263 u123 123),Z4159⟩,⟨Z542,Z2050,Z3863,Z542⟩,⟨Z983,Z2432,Z3966,Z983⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),Z2814,Z4065,(R (R (R Z1363 u25 25) u28 28) u59 59)⟩⟩,⟨⟨Z180,Z1814,Z3309,Z180⟩,⟨Z647,(R (R (R Z2191 u41 41) u44 44) u59 59),(R Z3910 u114 114),Z647⟩,⟨(R u85 Z1068 85),(R Z2646 u123 123),Z3992,(R u85 Z1068 85)⟩,⟨Z1533,Z2897,(R Z4087 u114 114),Z1533⟩⟩,⟨⟨(R Z400 u80 80),(R u101 (R Z1904 u69 69) 101),Z3521,(R Z400 u80 80)⟩,⟨(R u16 Z790 16),(R u106 Z2366 106),Z3927,(R u16 Z790 16)⟩,⟨(R u85 Z1166 85),Z2662,Z4019,(R u85 Z1166 85)⟩,⟨Z1563,(R u58 (R u57 Z2951 57) 58),Z4113,Z1563⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z1606,(R Z3210 u122 122),(R Z4145 u114 114)⟩,⟨(R u106 (R u74 Z503 74) 106),(R u101 Z2000 101),Z3784,(R u106 (R u74 Z503 74) 106)⟩,⟨Z943,Z2415,Z3951,Z943⟩,⟨Z1226,(R u101 (R u85 Z2736 85) 101),Z4046,Z1226⟩⟩,⟨⟨Z155,(R u106 Z1753 106),Z3294,Z4164⟩,⟨Z546,Z2054,Z3881,Z546⟩,⟨(R Z1014 u28 28),(R Z2482 u108 108),(R Z3973 u114 114),(R Z1014 u28 28)⟩,⟨(R (R Z1390 u92 92) u123 123),Z2841,Z4070,(R (R Z1390 u92 92) u123 123)⟩⟩,⟨⟨Z185,(R Z1865 u108 108),Z3327,Z185⟩,⟨Z671,(R (R Z2219 u108 108) u123 123),Z3915,Z671⟩,⟨(R u85 Z1103 85),Z2650,Z4000,(R u85 Z1103 85)⟩,⟨Z1539,Z2910,Z4097,Z1539⟩⟩,⟨⟨(R Z405 u80 80),(R u101 Z1933 101),Z3579,(R Z405 u80 80)⟩,⟨(R u16 Z794 16),(R u106 Z2372 106),(R Z3932 u114 114),(R u16 Z794 16)⟩,⟨Z1182,Z2667,Z4025,Z1182⟩,⟨Z1583,(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64),Z4128,Z1583⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z1653 u80 80) u92 92),(R (R (R Z3234 u59 59) u61 61) u64 64),Z4150⟩,⟨Z512,Z2028,Z3816,Z512⟩,⟨Z967,Z2420,Z3956,Z967⟩,⟨(R u121 Z1268 121),Z2753,Z4050,(R u121 Z1268 121)⟩⟩,⟨⟨Z161,Z1773,Z3301,Z161⟩,⟨Z555,Z2058,Z3895,Z555⟩,⟨(R Z1037 u92 92),(R Z2537 u114 114),Z3978,(R Z1037 u92 92)⟩,⟨(R u85 Z1487 85),Z2856,Z4075,(R u85 Z1487 85)⟩⟩,⟨⟨Z287,(R u37 (R Z1888 u5 5) 37),Z3339,Z287⟩,⟨(R u16 Z780 16),(R u101 Z2304 101),Z3919,(R u16 Z780 16)⟩,⟨(R u85 Z1108 85),Z2654,Z4008,(R u85 Z1108 85)⟩,⟨Z1543,(R u121 Z2941 121),Z4102,Z1543⟩⟩,⟨⟨(R u74 Z488 74),(R u101 Z1938 101),Z3658,(R u74 Z488 74)⟩,⟨(R u21 (R u1 Z842 1) 21),Z2382,Z3937,(R u21 (R u1 Z842 1) 21)⟩,⟨Z1213,Z2682,Z4030,Z1213⟩,⟨Z1587,(R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123),Z4132,Z1587⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)

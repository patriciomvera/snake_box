import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2756100 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178821) (lf 57349) (lf 57349)) (node (lf 53330676293649) (lf 136354743648356) (lf 53330676293649) (lf 53330676293649)) (lf 1441187618913386528) (lf 1585320401457348640)) (node (node (lf 84122371432581) (lf 3187075) (lf 84122371432581) (lf 84122371432581)) (lf 8486285992611741450374) (lf 12101532530700077006856) (lf 15638241481)) (node (node (lf 46730922074131) (lf 138548935098396) (lf 46730922074131) (lf 46730922074131)) (lf 12819243183) (lf 8781650092566125265038) (lf 1040487)) (node (node (lf 837756402579759250) (lf 125357211287616) (lf 837756402579759250) (lf 837756402579759250)) (lf 12685107355) (lf 1810525) (lf 3440913))) (node (node (node (lf 1409392645) (lf 3178833) (lf 1409392645) (lf 1409392645)) (node (lf 123708011454621) (lf 16912466044) (lf 123708011454621) (lf 123708011454621)) (lf 1728707) (lf 59930430971973)) (node (node (lf 86321394720901) (lf 105562780467216) (lf 86321394720901) (lf 86321394720901)) (lf 8560081976655523119240) (lf 876623) (lf 1941613)) (node (node (lf 117108257235091) (lf 11275624488) (lf 117108257235091) (lf 117108257235091)) (lf 106114751783081) (lf 123709085556937) (lf 208915598770268)) (node (node (lf 103914654638229) (lf 15302418532) (lf 103914654638229) (lf 103914654638229)) (lf 68723839311917) (lf 105181121517887267174711324) (lf 3244315))) (node (node (node (lf 1543577607) (lf 3162463) (lf 1543577607) (lf 1543577607)) (lf 55528894308389) (lf 125907571875973) (lf 131407277777063)) (node (node (lf 96217938927759) (lf 98966247473176) (lf 96217938927759) (lf 96217938927759)) (lf 1532067) (lf 7315497029) (lf 69826438291535)) (node (node (lf 7822230220957885309074) (lf 15436374118) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 1482931) (lf 1744981) (lf 17249050817)) (node (node (lf 86441664234464075638292494) (lf 13422649416) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 139101174472877) (lf 139103053717661) (lf 3457321))) (node (node (node (lf 40133852209159) (lf 3195245) (lf 40133852209159) (lf 40133852209159)) (lf 8412526037914533249156) (lf 127007083520135) (lf 66527500738601)) (node (node (lf 7674566190327676371080) (lf 10469269532) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12684992677) (lf 5436465223) (lf 1153052362330144976)) (node (node (lf 10738671764) (lf 11275321384) (lf 10738671764) (lf 10738671764)) (lf 103366241173668) (lf 14899929298) (lf 3326211)) (node (node (lf 53328528793629) (lf 126458199326806) (lf 53328528793629) (lf 53328528793629)) (lf 11732696719620923932718) (lf 105785658223678075989245982) (lf 3506485)))) (node (node (node (node (lf 1204357) (lf 3342663) (lf 1204357) (lf 1204357)) (node (lf 123705863954589) (lf 15772467302) (lf 123705863954589) (lf 123705863954589)) (lf 141300197728417) (lf 123710025212065)) (node (node (lf 110511187370117) (lf 3441021) (lf 110511187370117) (lf 110511187370117)) (lf 57727649128457) (lf 114912455614601) (lf 128108474212521)) (node (node (lf 29139004497941) (lf 105563719991326) (lf 29139004497941) (lf 29139004497941)) (lf 16040452263) (lf 53331750412305) (lf 25233924200)) (node (node (lf 1286173) (lf 136352327729216) (lf 1286173) (lf 1286173)) (lf 12550824091) (lf 68725718605909) (lf 3277077))) (node (node (node (lf 9463472261) (lf 3293521) (lf 9463472261) (lf 9463472261)) (lf 123708011454609) (lf 55530505183301) (lf 1603340847951945764)) (node (node (lf 112711552868493) (lf 117657408552976) (lf 112711552868493) (lf 112711552868493)) (lf 385069) (lf 1794253) (lf 13429788191944845393964)) (node (node (lf 86321931657349) (lf 1335363) (lf 86321931657349) (lf 86321931657349)) (lf 11879702673) (lf 123709085556881) (lf 1711436585126035516)) (node (node (lf 121506572181645) (lf 1597547) (lf 121506572181645) (lf 121506572181645)) (lf 95507501207548606221221916) (lf 123709890977949) (lf 3440925))) (node (node (node (lf 4764917767) (lf 3408225) (lf 4764917767) (lf 4764917767)) (lf 99517413531813) (lf 125908377182341) (lf 1071984270166999206)) (node (node (lf 783713206245908614) (lf 109961363914776) (lf 783713206245908614) (lf 783713206245908614)) (lf 4094042157) (lf 14027432133) (lf 16040911055)) (node (node (lf 17044108140551) (lf 16644333688) (lf 17044108140551) (lf 17044108140551)) (lf 1466515) (lf 186923151433748) (lf 141303956119745)) (node (node (lf 105014166282395) (lf 13422805064) (lf 105014166282395) (lf 105014166282395)) (lf 139100905971869) (lf 1826911) (lf 3195179))) (node (node (node (lf 40133852209157) (lf 3211631) (lf 40133852209157) (lf 40133852209157)) (lf 56628003282983) (lf 127008023044231) (lf 13282196222757367775272)) (node (node (lf 7674638256168252833928) (lf 105563585773596) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 15906349229) (lf 6375989319) (lf 1153052362061512880)) (node (node (lf 1269787) (lf 117659824472116) (lf 1269787) (lf 1269787)) (lf 103366241058964) (lf 1794139) (lf 3457285)) (node (node (lf 35736342749201) (lf 138552827412566) (lf 35736342749201) (lf 35736342749201)) (lf 12953575599) (lf 123710025162911) (lf 3162431)))) (node (node (node (node (lf 1335431) (lf 3490121) (lf 1335431) (lf 1335431)) (node (lf 106113677910161) (lf 16643981419) (lf 106113677910161) (lf 106113677910161)) (lf 9445602264933595480224) (lf 1013431976714698912)) (node (node (lf 110512261177481) (lf 3383707) (lf 110512261177481) (lf 110512261177481)) (lf 10920940892388331929608) (lf 8560226109437932765320) (lf 136904835670185)) (node (node (lf 46732801155093) (lf 116558836432926) (lf 46732801155093) (lf 46732801155093)) (lf 1450033) (lf 12396576851988690042896) (lf 2040040)) (node (node (lf 51129237020685) (lf 13423370312) (lf 51129237020685) (lf 51129237020685)) (lf 35738222026805) (lf 53332555767837) (lf 3293463))) (node (node (node (lf 10000375941) (lf 3490133) (lf 10000375941) (lf 10000375941)) (lf 319523) (lf 55531042086981) (lf 130307497681093)) (node (node (lf 774704907479523460) (lf 9664552976) (lf 774704907479523460) (lf 774704907479523460)) (lf 876591) (lf 1925339) (lf 16980484301)) (node (node (lf 117108257235077) (lf 14227767331) (lf 117108257235077) (lf 117108257235077)) (lf 106114751766673) (lf 14027399313) (lf 1153060609606910140)) (node (node (lf 8117414157133615939732) (lf 16913031292) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139101174472891) (lf 123709890928845) (lf 3522847))) (node (node (node (lf 13355786375) (lf 3539297) (lf 13355786375) (lf 13355786375)) (lf 125906229469349) (lf 8412670172895966150788) (lf 1908841)) (node (node (lf 26939175837705) (lf 125354526933016) (lf 26939175837705) (lf 26939175837705)) (lf 3020201997) (lf 14832738501) (lf 17248936173)) (node (node (lf 13745439023113) (lf 11274838056) (lf 13745439023113) (lf 13745439023113)) (lf 169328817643556) (lf 117112149942421) (lf 3187075)) (node (node (lf 122608365592719) (lf 126458065109076) (lf 122608365592719) (lf 122608365592719)) (lf 9298010295745849426076) (lf 53332690001999) (lf 3326251))) (node (node (node (lf 40134926082057) (lf 3482023) (lf 40134926082057) (lf 40134926082057)) (lf 96218610196615) (lf 1646665) (lf 128108608659625)) (node (node (lf 1812127763) (lf 116558702215196) (lf 1812127763) (lf 1812127763)) (lf 3288719399) (lf 7449731087) (lf 2056371)) (node (node (lf 10404369013426366930962) (lf 138550545711156) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 1458342) (lf 14967087323) (lf 3178765)) (node (node (lf 35736342732825) (lf 15033262176) (lf 35736342732825) (lf 35736342732825)) (lf 12819226783) (lf 1008928926708908190) (lf 3350935)))) (node (node (node (node (lf 873787397950718084) (lf 3244363) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 106113677893785) (lf 1032299) (lf 106113677893785) (lf 106113677893785)) (lf 565315) (lf 1153045214430625952)) (node (node (lf 7379454317793297612932) (lf 83572547584016) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 97318121808009) (lf 647245) (lf 1941739)) (node (node (lf 83418980732527781374738436) (lf 10604077086) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 35737416605713) (lf 114912858284177) (lf 16846119099)) (node (node (lf 85837127663781805736230924) (lf 14362894422) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 35738221977645) (lf 68725718556749) (lf 3424537))) (node (node (node (lf 13221666949) (lf 3244381) (lf 13221666949) (lf 13221666949)) (lf 1859747) (lf 125907840344261) (lf 1044961022799544484)) (node (node (lf 9961593105863934074886) (lf 85772107743256) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1532077) (lf 6241787981) (lf 139104127590573)) (node (node (lf 117110136348821) (lf 15033720928) (lf 117110136348821) (lf 117110136348821)) (lf 12953460905) (lf 14295916691) (lf 1720444884026638398)) (node (node (lf 1302559) (lf 117661166649416) (lf 1302559) (lf 1302559)) (lf 106115557138605) (lf 123709890863261) (lf 3260711))) (node (node (node (lf 891803995215036551) (lf 3539301) (lf 891803995215036551) (lf 891803995215036551)) (lf 125905692565637) (lf 127007486189767) (lf 66527500755017)) (node (node (lf 82209907356971112272592904) (lf 136349643374616) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 11879686309) (lf 14832738445) (lf 17248919761)) (node (node (lf 1261025489527668744) (lf 126455112319016) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 1387141674136010772) (lf 990909030104334484) (lf 3260675)) (node (node (lf 999903581619609742) (lf 138552693194836) (lf 999903581619609742) (lf 999903581619609742)) (lf 35738356146207) (lf 69825498701855) (lf 3309873))) (node (node (node (lf 110510650499207) (lf 3449251) (lf 110510650499207) (lf 110510650499207)) (lf 127004935774343) (lf 12101532530700077023300) (lf 136904835915977)) (node (node (lf 945853788618653843) (lf 126454307012636) (lf 945853788618653843) (lf 945853788618653843)) (lf 4228243495) (lf 16040714439) (lf 137454121795762)) (node (node (lf 102814874558611) (lf 109964048269376) (lf 102814874558611) (lf 102814874558611)) (lf 4228358203) (lf 16846151899) (lf 3162383)) (node (node (lf 53330676293661) (lf 15033417824) (lf 53330676293661) (lf 53330676293661)) (lf 11806208975238779502624) (lf 53332689952801) (lf 3473729))))) (node (node (node (node (node (lf 548869) (lf 3195205) (lf 548869) (lf 548869)) (node (lf 88521357631641) (lf 138553766936676) (lf 88521357631641) (lf 88521357631641)) (lf 106115691421857) (lf 12986944728738600452128)) (node (node (lf 92918464454789) (lf 3219847) (lf 92918464454789) (lf 92918464454789)) (lf 1384489) (lf 114912455614661) (lf 15638241449)) (node (node (lf 29139004465171) (lf 10470015004) (lf 29139004465171) (lf 29139004465171)) (lf 16040468655) (lf 1712209) (lf 1040471)) (node (node (lf 981886983952629915) (lf 126456722931776) (lf 981886983952629915) (lf 981886983952629915)) (lf 16845873339) (lf 53332555817045) (lf 3490065))) (node (node (node (lf 2483134469) (lf 3211601) (lf 2483134469) (lf 2483134469)) (lf 106113677861009) (lf 1859779) (lf 59930430971941)) (node (node (lf 95117487743109) (lf 9664225296) (lf 95117487743109) (lf 95117487743109)) (lf 1044928033423917192) (lf 12175328519692063703106) (lf 68726792429645)) (node (node (lf 99516339626131) (lf 12080930868) (lf 99516339626131) (lf 99516339626131)) (lf 11879702697) (lf 14027432137) (lf 208915598770236)) (node (node (lf 121506840682645) (lf 15435874371) (lf 121506840682645) (lf 121506840682645)) (lf 68723839311901) (lf 105181121531399715324264476) (lf 3277083))) (node (node (node (lf 4764803079) (lf 3211615) (lf 4764803079) (lf 4764803079)) (lf 55528088969221) (lf 125908377247941) (lf 128108608413863)) (node (node (lf 113810124972175) (lf 105563317338136) (lf 113810124972175) (lf 113810124972175)) (lf 1053944579064430754) (lf 5167947789) (lf 69826438291503)) (node (node (lf 7822230220957683957892) (lf 1335403) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12550840499) (lf 51132995510293) (lf 141304224555201)) (node (node (lf 86441664369572614550798358) (lf 15772221512) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 139101174472861) (lf 139103053652125) (lf 3506473))) (node (node (node (lf 40134925950983) (lf 3244397) (lf 40134925950983) (lf 40134925950983)) (lf 8412526040113556504708) (lf 127008023109831) (lf 57731139051561)) (node (node (lf 7674638247921714299016) (lf 10940022812) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11611185293) (lf 6376005711) (lf 1153052362330144944)) (node (node (lf 10268868744) (lf 12080144436) (lf 10268868744) (lf 10268868744)) (lf 103366241173652) (lf 14430126278) (lf 3350935)) (node (node (lf 18144022437905) (lf 14362173526) (lf 18144022437905) (lf 18144022437905)) (lf 11732696719070832476190) (lf 123710025195735) (lf 3522869)))) (node (node (node (node (lf 1335429) (lf 3408201) (lf 1335429) (lf 1335429)) (node (lf 88521357598865) (lf 136354877866086) (lf 88521357598865) (lf 88521357598865)) (lf 869299194305052832) (lf 123710025113761)) (node (node (lf 110512261111941) (lf 3506557) (lf 110512261111941) (lf 110512261111941)) (lf 10920688686960707141640) (lf 128106595147913) (lf 16712016073)) (node (node (lf 46731190542357) (lf 10603749406) (lf 46731190542357) (lf 46731190542357)) (lf 12819226767) (lf 53331750395977) (lf 17181909224)) (node (node (lf 33537051025429) (lf 138551351017536) (lf 33537051025429) (lf 33537051025429)) (lf 16845856923) (lf 68725718605853) (lf 3162391))) (node (node (node (lf 10000343173) (lf 3391829) (lf 10000343173) (lf 10000343173)) (lf 7084274890716363292816) (lf 55531042054213) (lf 1603338648727093284)) (node (node (lf 95118293049477) (lf 123154966773776) (lf 95118293049477) (lf 95118293049477)) (lf 483373) (lf 1695939) (lf 16980484325)) (node (node (lf 99516339658901) (lf 1597603) (lf 99516339658901) (lf 99516339658901)) (lf 106114751766697) (lf 14027432081) (lf 141304224653501)) (node (node (lf 121508719730829) (lf 16643981379) (lf 121508719730829) (lf 121508719730829)) (lf 95509714816837451367415836) (lf 139103053766869) (lf 3490077))) (node (node (node (lf 4765048839) (lf 3440993) (lf 4765048839) (lf 4765048839)) (lf 95119098552453) (lf 7822338331541218279556) (lf 1044962122311188646)) (node (node (lf 927837190414786694) (lf 116558433779736) (lf 927837190414786694) (lf 927837190414786694)) (lf 3288702989) (lf 14832771277) (lf 16040911023)) (node (node (lf 47830433718279) (lf 16912769148) (lf 47830433718279) (lf 47830433718279)) (lf 12550824083) (lf 186922681532436) (lf 17248821441)) (node (node (lf 122608365609119) (lf 117661971955796) (lf 122608365609119) (lf 122608365609119)) (lf 139100905906333) (lf 53332690034775) (lf 3244331))) (node (node (node (lf 22541666230281) (lf 3285391) (lf 22541666230281) (lf 22541666230281)) (lf 56627600613383) (lf 7896134315035445444742) (lf 15638257893)) (node (node (lf 1204243) (lf 10469531676) (lf 1204243) (lf 1204243)) (lf 15906218125) (lf 7449731143) (lf 1153051262549885104)) (node (node (lf 32437673631771) (lf 126455917625396) (lf 32437673631771) (lf 32437673631771)) (lf 12819259559) (lf 6376104027) (lf 3514795)) (node (node (lf 53328528793617) (lf 14362329174) (lf 53328528793617) (lf 53328528793617)) (lf 12953575583) (lf 123710025097375) (lf 3211583)))) (node (node (node (node (lf 1597575) (lf 3539273) (lf 1597575) (lf 1597575)) (node (lf 123705863954577) (lf 16644923512) (lf 123705863954577) (lf 123705863954577)) (lf 1153027620231053472) (lf 1153045214564941984)) (node (node (lf 110512261243017) (lf 3408255) (lf 110512261243017) (lf 110512261243017)) (lf 10920940892388331913224) (lf 1044945627757707400) (lf 9150634525732254580904)) (node (node (lf 29139004465157) (lf 123155906297886) (lf 29139004465157) (lf 29139004465157)) (lf 35737416622121) (lf 12396644407632502292496) (lf 17181909224)) (node (node (lf 85835946946058649289785356) (lf 14227767363) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 35738222026781) (lf 68725987057741) (lf 3326231))) (node (node (node (lf 11074117765) (lf 3539285) (lf 11074117765) (lf 11074117765)) (lf 1351843) (lf 55531042021381) (lf 128108474179749)) (node (node (lf 918828892453707908) (lf 136349106503696) (lf 918828892453707908) (lf 918828892453707908)) (lf 876603) (lf 1053962173398220994) (lf 16980484269)) (node (node (lf 117110136316053) (lf 14228414548) (lf 117110136316053) (lf 117110136316053)) (lf 12953460909) (lf 15101206673) (lf 1153060609606779068)) (node (node (lf 8117414157133615939724) (lf 1032259) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 103916399665309) (lf 139103322218709) (lf 3227941))) (node (node (node (lf 11208351879) (lf 3391845) (lf 11208351879) (lf 11208351879)) (lf 125905424130181) (lf 1630279) (lf 66527500755045)) (node (node (lf 44533509398541) (lf 126454038577176) (lf 44533509398541) (lf 44533509398541)) (lf 4094009357) (lf 15906480325) (lf 16040960209)) (node (node (lf 10330320810210796666888) (lf 13087604776) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 169328817643540) (lf 120960574963908) (lf 3195139)) (node (node (lf 855771900802187406) (lf 14227955796) (lf 855771900802187406) (lf 855771900802187406)) (lf 1564735) (lf 69825498701911) (lf 3178801))) (node (node (node (lf 79791760605864921497911300) (lf 3252619) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 127005338443943) (lf 44535120437257) (lf 16712016103)) (node (node (lf 10403094675) (lf 117658213859356) (lf 10403094675) (lf 10403094675)) (lf 4228259887) (lf 14027448519) (lf 1859795)) (node (node (lf 87421711769747) (lf 12080627764) (lf 87421711769747) (lf 87421711769747)) (lf 1556646) (lf 16846135515) (lf 3195149)) (node (node (lf 53328528777241) (lf 15772418144) (lf 53328528777241) (lf 53328528777241)) (lf 864796144299262110) (lf 1843297) (lf 3375425)))) (node (node (node (node (lf 1089541) (lf 3260747) (lf 1089541) (lf 1089541)) (node (lf 123705863938201) (lf 1925246) (lf 123705863938201) (lf 123705863938201)) (lf 581699) (lf 15504023779)) (node (node (lf 15944059559941) (lf 85771570872336) (lf 15944059559941) (lf 15944059559941)) (lf 128104447385737) (lf 630851) (lf 1958123)) (node (node (lf 83418980840616371454885892) (lf 136350046027806) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 35737416572945) (lf 15101206735) (lf 1135045110511911098)) (node (node (lf 88521223397525) (lf 15033172035) (lf 88521223397525) (lf 88521223397525)) (lf 35738221977629) (lf 68725718556701) (lf 3473689))) (node (node (node (lf 13221798021) (lf 3277149) (lf 13221798021) (lf 13221798021)) (lf 1351717) (lf 112713432342661) (lf 1062975421309026468)) (node (node (lf 9961593105864873598982) (lf 86871619387416) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 1925293) (lf 7315529805) (lf 139104127393965)) (node (node (lf 117110136283269) (lf 15301640227) (lf 117110136283269) (lf 117110136283269)) (lf 11879653521) (lf 14698602707) (lf 17249050873)) (node (node (lf 34636696870935) (lf 123158724870216) (lf 34636696870935) (lf 34636696870935)) (lf 106115557138589) (lf 139103322218653) (lf 3326247))) (node (node (node (lf 1122313) (lf 3228009) (lf 1122313) (lf 1122313)) (lf 125906229436549) (lf 113812943986823) (lf 66527500754985)) (node (node (lf 82209907429036952849072136) (lf 138548666662936) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 12685025453) (lf 15906480269) (lf 17248919729)) (node (node (lf 88520954912905) (lf 11275165736) (lf 88520954912905) (lf 88520954912905)) (lf 103915996995749) (lf 120960574849172) (lf 3285391)) (node (node (lf 1318945) (lf 14228111444) (lf 1318945) (lf 1318945)) (lf 69823350956079) (lf 69825364451359) (lf 3391797))) (node (node (node (lf 92919001325703) (lf 3473785) (lf 92919001325703) (lf 92919001325703)) (lf 11745419399) (lf 12101424440460528091144) (lf 136904835915945)) (node (node (lf 1220629) (lf 10469859356) (lf 1220629) (lf 1220629)) (lf 7449468967) (lf 13893165199) (lf 1040505)) (node (node (lf 120407060603027) (lf 116561118134336) (lf 120407060603027) (lf 120407060603027)) (lf 4094124059) (lf 14967070875) (lf 3211535)) (node (node (lf 35736342700049) (lf 126459138850916) (lf 35736342700049) (lf 35736342700049)) (lf 1441187619047702576) (lf 53332555735073) (lf 3506497))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3227973) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88521357631633) (lf 15301853284) (lf 88521357631633) (lf 88521357631633)) (lf 141300197744801) (lf 1585320401457250336)) (node (node (lf 110510650499205) (lf 3391869) (lf 110510650499205) (lf 110510650499205)) (lf 26940786663433) (lf 128106595147973) (lf 136904835899593)) (node (node (lf 46732801122323) (lf 10940039198) (lf 46732801122323) (lf 46732801122323)) (lf 12819226791) (lf 53331750412361) (lf 843863)) (node (node (lf 981886983818403986) (lf 12885778496) (lf 981886983818403986) (lf 981886983818403986)) (lf 12819325083) (lf 68725987057755) (lf 3522833))) (node (node (node (lf 4630683653) (lf 3244369) (lf 4630683653) (lf 4630683653)) (lf 123705863905425) (lf 1613893) (lf 59930162274341)) (node (node (lf 95118293082253) (lf 109960827043856) (lf 95118293082253) (lf 95118293082253)) (lf 1044931881915957384) (lf 1695949) (lf 68726792429613)) (node (node (lf 117108525670547) (lf 12885426211) (lf 117108525670547) (lf 117108525670547)) (lf 106114751783057) (lf 114912724066449) (lf 208915598639164)) (node (node (lf 103914654638221) (lf 15436636262) (lf 103914654638221) (lf 103914654638221)) (lf 68723570810925) (lf 123709890978005) (lf 3293467))) (node (node (node (lf 1543626759) (lf 3318163) (lf 1543626759) (lf 1543626759)) (lf 55528894275589) (lf 117111747289221) (lf 131407143297191)) (node (node (lf 96217938911367) (lf 10201096216) (lf 96217938911367) (lf 96217938911367)) (lf 1417261) (lf 7315628109) (lf 69826438094895)) (node (node (lf 7822230220957885309060) (lf 1925283) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 12148170899) (lf 186923151433796) (lf 17249018081)) (node (node (lf 86441664369572614550798350) (lf 136352864600136) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 103915996946589) (lf 8265136760400524181660) (lf 3522857))) (node (node (node (lf 13745036271621) (lf 3309933) (lf 13745036271621) (lf 13745036271621)) (lf 1368103) (lf 118211393151111) (lf 66527500509225)) (node (node (lf 7674638256168252850316) (lf 92369446043676) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 15906218149) (lf 7449747535) (lf 1071986469257216176)) (node (node (lf 10738671752) (lf 13087703092) (lf 10738671752) (lf 10738671752)) (lf 99517749035156) (lf 14899929286) (lf 3416479)) (node (node (lf 35736342749209) (lf 15772336214) (lf 35736342749209) (lf 35736342749209)) (lf 12953575611) (lf 123710025195679) (lf 3178813)))) (node (node (node (node (lf 1597573) (lf 3424585) (lf 1597573) (lf 1597573)) (node (lf 106113677910169) (lf 138553901154406) (lf 106113677910169) (lf 106113677910169)) (lf 1153027620231151792) (lf 141302345490593)) (node (node (lf 92919001391241) (lf 3539325) (lf 92919001391241) (lf 92919001391241)) (lf 10920940892388331929636) (lf 1044949476249747652) (lf 16712016041)) (node (node (lf 29138736029701) (lf 13087522846) (lf 29138736029701) (lf 29138736029701)) (lf 16040583343) (lf 53331750395921) (lf 17181909224)) (node (node (lf 51129237069845) (lf 12885934144) (lf 51129237069845) (lf 51129237069845)) (lf 9224227824150620029082) (lf 53332555767885) (lf 3227927))) (node (node (node (lf 11074084997) (lf 3424597) (lf 11074084997) (lf 11074084997)) (lf 8264866511433774596240) (lf 46734143692805) (lf 13134568226422339960868)) (node (node (lf 112710479093893) (lf 125353990062096) (lf 112710479093893) (lf 112710479093893)) (lf 876589) (lf 1794255) (lf 15906676941)) (node (node (lf 117108525703317) (lf 13422362659) (lf 117108525703317) (lf 117108525703317)) (lf 97318390276241) (lf 15101206729) (lf 139104127525053)) (node (node (lf 6936696433977169445004) (lf 16644595832) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 106115557187765) (lf 121510733455517) (lf 3522845))) (node (node (node (lf 9597689991) (lf 3490145) (lf 9597689991) (lf 9597689991)) (lf 125905692598437) (lf 8412634141899923931268) (lf 1071984270166769830)) (node (node (lf 927837191354310790) (lf 117657945423896) (lf 927837191354310790) (lf 927837191354310790)) (lf 7315267629) (lf 15906513101) (lf 16040714415)) (node (node (lf 10256777031044682629126) (lf 1032227) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 1482805) (lf 1531274456545656852) (lf 1157563659344150720)) (node (node (lf 122606218076303) (lf 123159530176596) (lf 122606218076303) (lf 122606218076303)) (lf 7084401006900703232156) (lf 69825498701915) (lf 3260715))) (node (node (node (lf 40133852274697) (lf 3309935) (lf 40133852274697) (lf 40133852274697)) (lf 10847144907794593103878) (lf 8486430125394151096454) (lf 136904835916005)) (node (node (lf 1543675923) (lf 13087506460) (lf 1543675923) (lf 1543675923)) (lf 8707709976289488437388) (lf 5302181903) (lf 2056419)) (node (node (lf 50029859676187) (lf 12080472116) (lf 50029859676187) (lf 50029859676187)) (lf 12752142502) (lf 6241869851) (lf 3547567)) (node (node (lf 53330676293663) (lf 125359358771296) (lf 53330676293663) (lf 53330676293663)) (lf 106115691307167) (lf 122610245099679) (lf 3244351)))) (node (node (node (node (lf 1335443) (lf 3162443) (lf 1335443) (lf 1335443)) (node (lf 123708011454623) (lf 16912449643) (lf 123708011454623) (lf 123708011454623)) (lf 1153027620096835744) (lf 9445746397716005126304)) (node (node (lf 6198790635083801870468) (lf 3506559) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 92919941079177) (lf 1044949476249747592) (lf 893035)) (node (node (lf 46732801187861) (lf 125354929586206) (lf 46732801187861) (lf 46732801187861)) (lf 35737416622097) (lf 123709085573321) (lf 16980599003)) (node (node (lf 85837127537679366701088780) (lf 14228676692) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 68723839311931) (lf 53332555702301) (lf 3375385))) (node (node (node (lf 13221601413) (lf 3359067) (lf 13221601413) (lf 13221601413)) (lf 1368227) (lf 97926090784102505085681668) (lf 1062977070778040516)) (node (node (lf 17043571204103) (lf 138548129792016) (lf 17043571204103) (lf 17043571204103)) (lf 10994736881380318609442) (lf 1679437) (lf 15906480301)) (node (node (lf 99516339626117) (lf 14362001443) (lf 99516339626117) (lf 99516339626117)) (lf 11879686289) (lf 14430150867) (lf 1139548160517701820)) (node (node (lf 8117414155484147122316) (lf 1597566) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 139100906021045) (lf 123709890928797) (lf 3162407))) (node (node (node (lf 13355835527) (lf 3424613) (lf 13355835527) (lf 13355835527)) (lf 99517413499013) (lf 98531217821735768159698950) (lf 57731273498697)) (node (node (lf 44533509398537) (lf 10201423896) (lf 44533509398537) (lf 44533509398537)) (lf 7315365933) (lf 13758931085) (lf 16040960177)) (node (node (lf 1261025489527685140) (lf 116559507521576) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 169328347742228) (lf 120960574963860) (lf 3227907)) (node (node (lf 999887088878043278) (lf 15772319828) (lf 999887088878043278) (lf 999887088878043278)) (lf 35738356244511) (lf 69825498701903) (lf 3211569))) (node (node (node (lf 84122371432583) (lf 3408249) (lf 84122371432583) (lf 84122371432583)) (lf 11342766215) (lf 57729259970569) (lf 15638257865)) (node (node (lf 12013707411) (lf 123155772080156) (lf 12013707411) (lf 12013707411)) (lf 3288719375) (lf 14966989007) (lf 1859763)) (node (node (lf 102815008792731) (lf 12885450816) (lf 102815008792731) (lf 102815008792731)) (lf 12752142502) (lf 14832853147) (lf 3244301)) (node (node (lf 35736342732817) (lf 136354475212896) (lf 35736342732817) (lf 35736342732817)) (lf 1581121) (lf 53332690051153) (lf 3408193)))) (node (node (node (node (lf 872488965) (lf 3293515) (lf 872488965) (lf 872488965)) (node (lf 106113677893777) (lf 138555109113976) (lf 106113677893777) (lf 106113677893777)) (lf 1614019) (lf 8634112179769926238370)) (node (node (lf 9887797121270329483268) (lf 86871082516496) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 792726454291169416) (lf 745549) (lf 1925347)) (node (node (lf 86321931657363) (lf 138549069316126) (lf 86321931657363) (lf 86321931657363)) (lf 11215841098488869093392) (lf 123709085573265) (lf 2072701)) (node (node (lf 121506840682651) (lf 15033983072) (lf 121506840682651) (lf 121506840682651)) (lf 68723839311925) (lf 68725718491165) (lf 3490073))) (node (node (node (lf 7231862348606289805445) (lf 3293533) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 29140078370853) (lf 125908377215173) (lf 1062977070777794724)) (node (node (lf 87420906365063) (lf 10939990040) (lf 87420906365063) (lf 87420906365063)) (lf 1532079) (lf 5436448781) (lf 9298226494919463764140)) (node (node (lf 6641530511650192507012) (lf 15302156388) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12953460881) (lf 14430134419) (lf 141304224751841)) (node (node (lf 52231030431767) (lf 125357748158536) (lf 52231030431767) (lf 52231030431767)) (lf 139101174472885) (lf 139103053717709) (lf 3408169))) (node (node (node (lf 13745036271623) (lf 3342697) (lf 13745036271623) (lf 13745036271623)) (lf 6641602578041397330052) (lf 127008023060679) (lf 57731273269289)) (node (node (lf 82209907429036952849055752) (lf 10201579544) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 11879686285) (lf 8707854109071898083468) (lf 17248886993)) (node (node (lf 87971199090824) (lf 136350717116456) (lf 87971199090824) (lf 87971199090824)) (lf 99517816152213) (lf 1761367) (lf 3293443)) (node (node (lf 18144022470681) (lf 123159664394326) (lf 18144022470681) (lf 18144022470681)) (lf 69823350956063) (lf 69825364353055) (lf 3424565))) (node (node (node (lf 110511187370119) (lf 3506553) (lf 110511187370119) (lf 110511187370119)) (lf 15503581351) (lf 12101532526851584983048) (lf 128108608430249)) (node (node (lf 15944596496403) (lf 15771861020) (lf 15944596496403) (lf 15944596496403)) (lf 4228243471) (lf 16040845519) (lf 991335)) (node (node (lf 120409073885339) (lf 117660629778496) (lf 120409073885339) (lf 120409073885339)) (lf 4228341787) (lf 16846119067) (lf 3244303)) (node (node (lf 53328528744465) (lf 15301697636) (lf 53328528744465) (lf 53328528744465)) (lf 1441187619047702560) (lf 1585320401457348688) (lf 3522881))))) (node (node (node (node (node (lf 1106053) (lf 3342661) (lf 1106053) (lf 1106053)) (node (lf 106113677910173) (lf 15435915366) (lf 106113677910173) (lf 106113677910173)) (lf 106115557105825) (lf 1585320401323032608)) (node (node (lf 92919001325701) (lf 3416479) (lf 92919001325701) (lf 92919001325701)) (lf 26940786647049) (lf 110514274869385) (lf 136904835899561)) (node (node (lf 15944596496389) (lf 92369580261406) (lf 15944596496389) (lf 15944596496389)) (lf 11745419407) (lf 44535523123217) (lf 2039929)) (node (node (lf 981886983952621714) (lf 15772155968) (lf 981886983952621714) (lf 981886983952621714)) (lf 16845889723) (lf 53332555816989) (lf 3178773))) (node (node (node (lf 78582687194285503361908741) (lf 3260753) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 123708011454617) (lf 46734412161093) (lf 1603340847951945796)) (node (node (lf 112710479126669) (lf 116557896908816) (lf 112710479126669) (lf 112710479126669)) (lf 1044931881915941000) (lf 1679555) (lf 13429720636300764741676)) (node (node (lf 117110136283283) (lf 12886237248) (lf 117110136283283) (lf 117110136283283)) (lf 12953460911) (lf 15101206733) (lf 1711436585126035516)) (node (node (lf 121506840682637) (lf 1925187) (lf 121506840682637) (lf 121506840682637)) (lf 68723570810909) (lf 139103322218715) (lf 3326235))) (node (node (node (lf 2617434119) (lf 3375457) (lf 2617434119) (lf 2617434119)) (lf 88255274378863047984037892) (lf 125907840311429) (lf 1071984270166999238)) (node (node (lf 113810124955783) (lf 13087473688) (lf 113810124955783) (lf 113810124955783)) (lf 3288703013) (lf 7315496973) (lf 13503516619794991923246)) (node (node (lf 17044108140563) (lf 16643981347) (lf 17044108140563) (lf 17044108140563)) (lf 1532083) (lf 1531274456545656852) (lf 17249018049)) (node (node (lf 86441664369572614550765582) (lf 138551887888456) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 139100905971885) (lf 9298167940976811278492) (lf 3162411))) (node (node (node (lf 22541666164741) (lf 3342701) (lf 22541666164741) (lf 22541666164741)) (lf 25841275035655) (lf 127007486173319) (lf 13282196222757368004680)) (node (node (lf 7674638256168252850312) (lf 98966515908636) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12684992653) (lf 5436465167) (lf 1153052362329948336)) (node (node (lf 87971199090824) (lf 116560312827956) (lf 87971199090824) (lf 87971199090824)) (lf 846776247694688404) (lf 122060220809414) (lf 3449251)) (node (node (lf 53328528793625) (lf 136353804124246) (lf 53328528793625) (lf 53328528793625)) (lf 106115691405471) (lf 123710025162959) (lf 3277117)))) (node (node (node (node (lf 1204359) (lf 3457353) (lf 1204359) (lf 1204359)) (node (lf 123705863954585) (lf 15436071014) (lf 123705863954585) (lf 123705863954585)) (lf 1153027620231151776) (lf 1153045214564942032)) (node (node (lf 110511187435657) (lf 3359103) (lf 110511187435657) (lf 110511187435657)) (lf 10920940888539839889416) (lf 936859236700815496) (lf 15638012073)) (node (node (lf 46730922074117) (lf 109961766567966) (lf 46730922074117) (lf 46730922074117)) (lf 8781505959783715618958) (lf 53331750363153) (lf 2097401)) (node (node (lf 33537050976269) (lf 13422362691) (lf 33537050976269) (lf 33537050976269)) (lf 1548349) (lf 68725987057749) (lf 3277079))) (node (node (node (lf 13221568645) (lf 3473749) (lf 13221568645) (lf 13221568645)) (lf 303139) (lf 55530236715013) (lf 128108474425541)) (node (node (lf 112711552966797) (lf 126453501706256) (lf 112711552966797) (lf 112711552966797)) (lf 483375) (lf 1794243) (lf 15906676909)) (node (node (lf 99516071190661) (lf 13423108168) (lf 99516071190661) (lf 99516071190661)) (lf 11879686313) (lf 123709085524113) (lf 1153060609606910172)) (node (node (lf 8117288054694580748428) (lf 16912449603) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 106115557187741) (lf 139103053766813) (lf 3359007))) (node (node (node (lf 11208302727) (lf 3514795) (lf 11208302727) (lf 11208302727)) (lf 99517145063557) (lf 8412670170696942895236) (lf 1071983720075411622)) (node (node (lf 1187857) (lf 123155503644696) (lf 1187857) (lf 1187857)) (lf 4094009381) (lf 14027432077) (lf 1076488969238724782)) (node (node (lf 1253401) (lf 1335422) (lf 1253401) (lf 1253401)) (lf 33538661720085) (lf 1531274456545656852) (lf 3162371)) (node (node (lf 122608365592731) (lf 125358553464916) (lf 122608365592731) (lf 122608365592731)) (lf 9298023808194401697964) (lf 53332690034719) (lf 3309867))) (node (node (node (lf 40134926016521) (lf 3342703) (lf 40134926016521) (lf 40134926016521)) (lf 11745435815) (lf 8486466157489704943750) (lf 128108608659657)) (node (node (lf 1812111379) (lf 109961632350236) (lf 1812111379) (lf 1812111379)) (lf 1433647) (lf 6375989263) (lf 2056403)) (node (node (lf 10404224882845128286226) (lf 136351522422836) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1556658) (lf 1558297154291458074) (lf 3178761)) (node (node (lf 18143888220177) (lf 126458870415456) (lf 18143888220177) (lf 18143888220177)) (lf 12819325087) (lf 122609976598687) (lf 3277119)))) (node (node (node (node (lf 1597587) (lf 3195211) (lf 1597587) (lf 1597587)) (node (lf 88521223381137) (lf 16913358972) (lf 88521223381137) (lf 88521223381137)) (lf 1597507) (lf 1153045214564843680)) (node (node (lf 7379454313395251101828) (lf 3539327) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 128104447402149) (lf 1044949476249731208) (lf 909419)) (node (node (lf 46732801122309) (lf 126454441230366) (lf 46732801122309) (lf 46732801122309)) (lf 35737416605737) (lf 14027448521) (lf 16980598971)) (node (node (lf 85837127663781805736280084) (lf 14362001475) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 68723570860085) (lf 68725987057693) (lf 3408153))) (node (node (node (lf 11074183301) (lf 3178845) (lf 11074183301) (lf 11074183301)) (lf 1466531) (lf 117111747322053) (lf 1062977070778040484)) (node (node (lf 25840603766799) (lf 9664708624) (lf 25840603766799) (lf 25840603766799)) (lf 1433773) (lf 5436448837) (lf 139104127590605)) (node (node (lf 117108525670533) (lf 14362632278) (lf 117108525670533) (lf 117108525670533)) (lf 106114751733905) (lf 14698586323) (lf 1153060608667254972)) (node (node (lf 8117414157133615890572) (lf 116561655005256) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 139100906021021) (lf 139103322218701) (lf 3211559))) (node (node (node (lf 13356032135) (lf 3457381) (lf 13356032135) (lf 13356032135)) (lf 125906229502117) (lf 118211393167559) (lf 57731273498665)) (node (node (lf 82208726765350394861289480) (lf 15771828248) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 7315234829) (lf 15906611405) (lf 15906709713)) (node (node (lf 1261025489527685128) (lf 117659019165736) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 1387141674136010772) (lf 117112082825364) (lf 3252619)) (node (node (lf 999903581619609754) (lf 136353669906516) (lf 999903581619609754) (lf 999903581619609754)) (lf 69823350956091) (lf 53332689936415) (lf 3244337))) (node (node (node (lf 92918464454791) (lf 3424633) (lf 92918464454791) (lf 92918464454791)) (lf 15503532199) (lf 57729796874249) (lf 15638257833)) (node (node (lf 14161191059) (lf 125354795368476) (lf 14161191059) (lf 14161191059)) (lf 7449485359) (lf 14966972615) (lf 1728691)) (node (node (lf 120407194837147) (lf 13087801408) (lf 120407194837147) (lf 120407194837147)) (lf 1531963) (lf 14967070931) (lf 3326221)) (node (node (lf 53328528777233) (lf 138553498501216) (lf 53328528777233) (lf 53328528777233)) (lf 35738356260913) (lf 53332690051105) (lf 3440961)))) (node (node (node (node (lf 4630585349) (lf 3342667) (lf 4630585349) (lf 4630585349)) (node (lf 123705863938193) (lf 16644030584) (lf 123705863938193) (lf 123705863938193)) (lf 1630403) (lf 1876069)) (node (node (lf 9887797121271134789636) (lf 10939924496) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 1044931881915957412) (lf 745551) (lf 2056427)) (node (node (lf 99516071190675) (lf 10604232734) (lf 99516071190675) (lf 99516071190675)) (lf 11215908654132681342992) (lf 14027448465) (lf 68726792364093)) (node (node (lf 103914386186381) (lf 15301640259) (lf 103914386186381) (lf 103914386186381)) (lf 35738221912093) (lf 105181121531399715726983196) (lf 3522841))) (node (node (node (lf 1105927) (lf 3342685) (lf 1105927) (lf 1105927)) (lf 55528357437477) (lf 117111478853765) (lf 1892455)) (node (node (lf 96216999387271) (lf 92369177608216) (lf 96216999387271) (lf 96216999387271)) (lf 1925295) (lf 6241755205) (lf 1957999)) (node (node (lf 7822122132367603810436) (lf 15435874339) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 7084346957107568115856) (lf 14698569875) (lf 17249050849)) (node (node (lf 86440483642843358226989070) (lf 126457259802696) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 106115557073053) (lf 121510330736797) (lf 3424553))) (node (node (node (lf 22541666164743) (lf 3178861) (lf 22541666164743) (lf 22541666164743)) (lf 8412490009117514285188) (lf 118210990497927) (lf 66527500738633)) (node (node (lf 6493974569610265067656) (lf 86871887822876) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 15906250925) (lf 1695823) (lf 17248886961)) (node (node (lf 87971199090824) (lf 138549740404776) (lf 87971199090824) (lf 87971199090824)) (lf 103915996881045) (lf 122060220809414) (lf 3318163)) (node (node (lf 35736342749213) (lf 125358687682646) (lf 35736342749213) (lf 35736342749213)) (lf 69823216607263) (lf 105784551419033653416149022) (lf 3473717))) (node (node (node (lf 110512261111943) (lf 3539321) (lf 110512261111943) (lf 110512261111943)) (lf 15503515783) (lf 12101532530700077023240) (lf 16712016101)) (node (node (lf 29138736029715) (lf 136349911810076) (lf 29138736029715) (lf 29138736029715)) (lf 11879702695) (lf 14966972559) (lf 991319)) (node (node (lf 102815008776339) (lf 123158187999296) (lf 102815008776339) (lf 102815008776339)) (lf 12819341499) (lf 9224371956933029675162) (lf 3260687)) (node (node (lf 53330676293657) (lf 15772450916) (lf 53330676293657) (lf 53330676293657)) (lf 1441187619047604256) (lf 12986944728738600452128) (lf 3547567))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe6c39a85c111fd 0x21e44254a23871e 0x289e3008a258f32 0x4d412a83c506d1) (w 0x28ae1a0836e9453 0x28b617082e30359 0xd4a429c88710a5 0x221c4424a2f8222)) (q (w 0x1c84519c8491463 0x192251bc601146b 0xe42264a398dea 0x1cbc2a985550d56) (w 0x60251dc5370e2a 0x61a0c0c19b01e6 0x66e0d781b70702 0x159251ec891111d))) (q (q (w 0x155a51fc5e708ae 0x290e09d8a41887e 0xe6c522c10906a5 0x1ee643587b8948f) (w 0xf9e1f383ed0585 0x1ea2524c20d02c9 0x1fd23d4c7dd10f2 0x220c40b4a4b910e)) (q (w 0x2ec251877b149b 0x211a000c0030002 0xe302888f1122 0x16205dc8790fb9) (w 0x221c41547dd88be 0x151c528c849149f 0x294e34486348a8f 0x213252ac2770c95)))) (q (q (q (w 0x295e3fd884d909e 0x292c3ed4a598c0a 0xd5252ec3f914b7 0x29863b28a5f8fb6) (w 0x20b2531c45d0ac5 0x17a42b04a6590f2 0x29a621b855294cf 0x1dfa535c45f0ac9)) (q (w 0x22443f9475b8eb6 0x1fdc05d83588eff 0x1c4a537c3f914db 0x4cc4784a718d16) (w 0xcac1614a7391ce 0x29de21b855a94eb 0x1c4253cc52d0c31 0x1aac39b4a7b8d22))) (q (q (w 0x1d7e3af879094fb 0x1eaa3c8c6f10e61 0x4cc4ed476b8ed6 0x211440e47ab92e6) (w 0x29fe15a84a30f9e 0xdc2540c70f1389 0xd141b14a8384ea 0x62543c127150b)) (q (w 0xef43994a8988be 0xad43b187d09517 0x2a3629a85548fa3 0x2a3e1f5827506e5) (w 0x287a548c3c90e65 0x1c5c1614a938e06 0x1e36439878c952b 0x29cc095812d12cd))))) (q (q (q (q (w 0x2a5e2e0855494e7 0xd8a54cc2031235 0x132424a4a9b8682 0x1d8c3c94a9d8926) (w 0x2a7e16c82c28f27 0x62550c8870fb5 0x1cda4d6c949135a 0x2a962e18aa38d62)) (q (w 0x20c4553c84f0fc1 0x2aae2a583551553 0x2ab642b8871105d 0x181a557c62b0a96) (w 0x117c2b14ab194a2 0x2ad61a480189567 0xdca55bc3c906c5 0x1dfc4474ab984de))) (q (q (w 0x223e558854e8eff 0x2a22418c84f1061 0xce41534a89883e 0x183630687329563) (w 0x2aee10d82031225 0x1fdc43bc87910ed 0x2afe2f48564957b 0xdc2560c6ab0dc1)) (q (w 0x3cc0e94ac38dee 0x2b1e2db860e958b 0x1b3a3e7c7cf0569 0x1d2c3744ac989f2) (w 0x118455a83709597 0x5ec2bf4ab584ee 0x4ac0b34acd8a7e 0x243400c4acf8432)))) (q (q (q (w 0x8dc1b84905920a 0xd0455b490d846a 0x2b4619c82a4956f 0xf0c20a4ad38d1e) (w 0x2ec4444ad58432 0x1c9456bc3530177 0x2b6e2cb83a715b3 0x21e44444add8212)) (q (w 0x2b8605d872495bf 0x2b961208ae386b2 0x1c92573c6430e21 0x15cc37c4ae98b2e) (w 0x2bb62df8a7695d7 0x57a577ca5b06a5 0x76c2004af1811e 0x23c0b24af38622))) (q (q (w 0xaf42bc871a811f 0x292c44242bf857e 0x1ef257ac3fd1497 0x2be63ed8af7910e) (w 0x1fda57dc0fb02c5 0x18e257ec7bf10f2 0x1c6437c4aff887a 0x2c0e29184969603)) (q (w 0x1cec3854b05886e 0x1c9407d8ad6960f 0x7b445d4ad78aaa 0x2c2e1ee83fe9613) (w 0x21e44064b0d83da 0x11fc587c84b101b 0x2262589c6051623 0x21cc3aa4b1580de)))))) (q (q (q (q (q (w 0x2c6600287cb162f 0x1efa58dc3c70585 0x16042ac47bf90f2 0xed61da8b1a963b) (w 0x128c0028b171031 0x2c6e3508722962f 0x1c9251aca350bf9 0x1c92442c765110a)) (q (w 0x2c863038b1f9466 0x202a591c34106c9 0x1512592c82b110e 0x16bc2bf4a5194a2) (w 0x1adc31a4b2782ee 0xedc1e582c29653 0x2cb6120862a9657 0x20523b0c7630ec1))) (q (q (w 0x1d8e25187711102 0x2cbe3b2882b0a89 0xb841614b319016 0x28ac1b2836307de) (w 0xd1c37c4b338682 0x2a1259ac53b0e32 0x48c55b4a858246 0x2ce6120828c966f)) (q (w 0x2ada59dc3470585 0x4542a44b3d826a 0x8ec1aa4b3f8b22 0x1d9c41685449683) (w 0x18aa3b3c7251112 0x103a416c2410cc6 0x10ac4bc4b4387ca 0x1ab431a4b459302)))) (q (q (q (w 0x2bd657a8724968f 0xd4c5a4ca5b07f9 0x2c7e58f86009697 0x20425a6ca4b0e45) (w 0x1db43cf4811909e 0xf9a5a7c1590f3f 0x81c20a8413077e 0x2d4e215854496a3)) (q (w 0x2222473c10b11cd 0x2b845174a6594ca 0x20c42a44b55873a 0x1c94445c88b16af) (w 0x2d66088858f073a 0x1d563ab87550009 0x1f823abc39d15b1 0x2d6e1aa8b5796ae))) (q (q (w 0x153c1478af71055 0x105257bc42b0cc6 0x10325aec33d043a 0x5625afc30505fe) (w 0x198c23e4a27944e 0x2d8e598847c96c3 0x1c925b2c17503ad 0x1ac0ab4b67871e)) (q (w 0x2c0629d8b0096d3 0x23ba5b0c07116c1 0xdba472c8e500e2 0x2cee11a827d1676) (w 0x1f125b5c34106c1 0x5d40d947c58eda 0x2dbe088835496db 0x1f8a5b8c1750585))))) (q (q (q (q (w 0x2c6415a476d8eda 0x2dce12b8b6a9633 0xad25bacb0f0c0d 0x222c39047cb8f96) (w 0x206640c84a29117 0xb0a5bbc3ad0585 0x23a41d9c3c50766 0x1cec5104b79930e)) (q (w 0x2a44378836696f7 0x16c0ac4b7d8792 0x2e06355863696ff 0x1f6c443c8870f2d) (w 0x2e16429880a9707 0xd8a5c3c8530f79 0xb841b14b89806e 0x203e438880e9717))) (q (q (w 0x4444734b8d8f36 0x2e3e3fb83fe91cf 0x5645c8ca250c0d 0x2e5635c86369727) (w 0x23a25cbc4250a95 0x1e5a5ccc1ff03e6 0x2e762a58b9b949e 0x1d3e3a8874f0009)) (q (w 0x9040ac888714bd 0x1d9441585488ea3 0x1f0643887c09057 0x1c0c51048878f36) (w 0x2e7e2c8860094bf 0x28aa5d0c3d31455 0x2e9648f8ba387d6 0x1e625d3cb9b0a91)))) (q (q (q (w 0x2ea63fb879990f2 0xd1c1c64bab82aa 0x2ebe11d828a975b 0x276a5d8c2e90799) (w 0x112431c4bb38e06 0x2ede57e828a976b 0x5625dcc07102ad 0x198c1474bbb821a)) (q (w 0x5cc0d84bbd8482 0x2f0605280e4977f 0x1d963b287db06a5 0xd4a3edc3d31695) (w 0x55a553c79d154e 0xcd40724b8d971a 0x2f16224855a9787 0x241e4878071120d))) (q (q (w 0x2ef25e3c23b06a1 0xd2437c4bc980e2 0x5cc07c4bcb8a72 0xd4a5e7c125179b) (w 0x295c3034bd18fc2 0x2f4e0bb81b094af 0x2b625eac20b02c9 0xd425ebc3a7022a)) (q (w 0x2f660f68b499692 0x2f6e1d381e1163d 0x1be25eec5350ac1 0x210a1c4c38b0712) (w 0x1784421c4a3149a 0xe061c083ce949b 0x10025efc3070195 0x29443004be18636))))))) (q (q (q (q (q (q (w 0x2dde1dc8b7694a3 0x18da5f1c5e90c21 0x18425f2c63909a6 0x14d42ab4be789e6) (w 0x2f5e2cd8bd697d3 0x1f8e3ff87e306a9 0x1c425f5c3070199 0x166c2a44bed8d16)) (q (w 0x2fc633f870c97df 0x1cc437882d906c1 0xc9c2094bf385be 0x5ac0b68a7e97eb) (w 0x2fe63a2870c97ef 0x2fee15b82b907e5 0x12025fec61b0c95 0x2b7c42a4b25964a))) (q (q (w 0x2e265c48b6a95bf 0x1d143874bff8682 0x14ec2f1855e9803 0x301629e85629807) (w 0x1baa603c42b0a95 0x2292320c6e70c82 0x2dda604c07100d6 0xb0a605c3bd142e)) (q (w 0xb0a1dfc3af077e 0xccc20a4c0d8666 0x200e4418802981f 0xd82608c6850e21) (w 0x304e15c834304be 0x6da60ac05706e1 0x1b0c53f4c1785c6 0x19e43884c198d82)))) (q (q (q (w 0x307618282809837 0x307260fc04f02c9 0x158c1b8836f182a 0x30861d38356983b) (w 0xfa41df4c23822a 0x2d0a612c413082a 0xccc19382c3077e 0xc9c5bb4b43984a)) (q (w 0x303e1dc8c0e984f 0x30a62db85210c31 0xf9a42ac87910a9 0x21e620784150666) (w 0x3072615c5e90c2d 0x179c30b4c1d921a 0x16e430c4c2d8a36 0x178c2d48612985f))) (q (q (w 0x18b456f87269863 0x2b7e3ef8c228e4f 0x308e2b1864306e1 0x215a619c26506e1) (w 0xac0b04c3590e2 0x19b43884c3782ca 0x105419883e69873 0x3041874c3b881e)) (q (w 0xf941f48c0c861f 0x20b2606c40f082a 0x10ac56f887110ae 0x9f41b648578482) (w 0x30f621284dc95bf 0xe3261fc3e50585 0xb41b44c4182ea 0x196c4df4c438056))))) (q (q (q (q (w 0x1aac3984c458cca 0x2a7e1808a9e988f 0x2a7a624c0510c95 0x10541b183690686) (w 0x313609985569897 0x29962a28a650e41 0x12627c5351899 0x19ac32547618ec2)) (q (w 0x1bc2404c518c36 0x3156027837098a7 0x2dda62bc27f06e1 0x316620a841307d2) (w 0x39a62dc0c103b1 0xdfc1f94c5d817a 0x318612d836498bf 0xdc2184c30906d9))) (q (q (w 0x318e1a08a2b060a 0x317a632c7170586 0xd9262fca2b18c6 0x1ffc3fe4b8b9716) (w 0xdcc18381d88ffb 0x14cc0744c6787e2 0x318c5998c5e98d3 0x97a635c34106c6)) (q (w 0x31b61b28557087a 0x12523a4c7490e1d 0x37a637c52d0cea 0x104a638c04f00a6) (w 0x1552639c21507ce 0xfa45fa4c758b66 0x2fd61e083b10586 0x31de1e083b10585)))) (q (q (q (w 0xf4263cc11517dd 0x191a63dc2b7057a 0x1ffc3d84c7d8c36 0x2a4e37f8a928f63) (w 0xffa63fc46118dd 0xe8c47c4c81957a 0xe8c4774c83941a 0x309c6064c85938e)) (q (w 0x1bb431d4c2798b2 0x1cc2643c72f18b3 0xd8c62586f10d32 0x280a625c3bd081e) (w 0x97a644c9c70856 0x2faa645c03305c6 0x14c5ef4beb80a6 0x322e1198c8a97bf))) (q (q (w 0x1b3a38dc69f0e35 0x107c23746cf8d36 0x11b620f846c88df 0x11aa30ec4230c39) (w 0x1074228446b883e 0x112e20e844a88a3 0x113a226c41d0899 0x8d4140444f883a)) (q (w 0x1af634c86bc8503 0x97212fc23304bd 0x8cc130425d8466 0x98e119826284c3) (w 0x2a7a564c69b1591 0x1d145384a9f8466 0x1aa634a86a8991b 0x9b2353c6950d4d)))))) (q (q (q (q (q (w 0x106c22a426d8462 0x10d620c843488ab 0x91a363c6970d8d 0x249c5bc4247845e) (w 0x2fce1e38bf296f3 0x30ea609c2c11825 0x12bc51d4c3b8422 0x2ad620f8ab49477)) (q (w 0x30625edc59717b5 0x318c5994c198d2e 0x1d763ae80049667 0x123a9c7530009) (w 0x1da401340058eb2 0x1d663e382b4804f 0xad23b4c7c90569 0x205425142b58f9a))) (q (q (w 0x1f2640b84a28f8f 0x128a3e6c81b0945 0x207c2514815903a 0x15be41a856e8947) (w 0x15ba3d7c8910f5d 0x21c4013456f9122 0x1e0e4278782804f 0x1eb23cec84f0f39)) (q (w 0x1ffc3c247ad8ffe 0x1fa644087e88f0b 0x1e2a3bcc8810ef1 0x22043da478b9102) (w 0x1ffe44088408f6b 0x1f1a3acc8810eb1 0x220c3b947c79102 0x205e44188608ee7)))) (q (q (q (w 0x1da23a9c8830ea5 0x220c3e447699106 0x1ece43987b28f93 0x216a402c8731009) (w 0x21ac413481b90e6 0x164358004903b 0x1f3215ac86b0569 0x21143d247cd90d6)) (q (w 0x207e42288288f4b 0x1d72413c8451079 0x211440a475d908a 0x1e9e3f887a6902b) (w 0x1dda3ddc7f10f75 0x12ac00c47778fe2 0x108621080188957 0x6220ec41d0031))) (q (q (w 0x105c00c47f19352 0x107e20f8018882f 0x62211c4230031 0x12bc00c44a7894e) (w 0x20a64a98018895f 0x6241ac9a10031 0x265400c483d9322 0x21164bb80189083)) (q (w 0x62427c9b10031 0x266400c485b936a 0x21ae4d2801890c3 0x62438c8c70031) (w 0x259400c4873933a 0x6647680189103 0x12ca00bc0170965 0x3425948839256))))) (q (q (q (q (w 0x4e00984b2801b 0x1872259c9451105 0x250c3f8461d8472 0x105e49484168fe3) (w 0x20a2211c2390845 0x24f441a48299242 0x20f6497883c906b 0x2112420c9331081)) (q (w 0x252c4274845924e 0x216e4a7885a909f 0x21aa430c93710c1 0x22f4438486b9282) (w 0x21ce49c887290e3 0x62440c9231101 0x2cec1b9401991c6 0x22462548a3a9107))) (q (q (w 0x18b2463c24106a9 0x9041a848ed8482 0x24ae03e8c7e9243 0x251633286611379) (w 0x254e340843d092d 0xb412f49658a5a 0x24824bbc3651716 0x5c4d649919542)) (q (w 0x2656509800d0026 0xd924ccc8530c51 0xff24cec251068a 0x130453f49a1957a) (w 0x18a43158695059a 0x281421589c8934b 0x26c612783649353 0x26d64e4865f1409)))) (q (q (q (w 0x30fa51dc51b0c1d 0x105420783250662 0x30fe1f484129677 0x2cee59d8c77064a) (w 0xdc263fc4250ab1 0xe3c2004c8f98e2 0xd0c01b83609923 0xc041618c139826)) (q (w 0x312c20a840f17e6 0xda464581b69927 0x325e085854e992b 0x153a64cc10b111d) (w 0x32760ac8c9b9736 0x120264fc5910216 0x2e9c0ac4ca196ea 0x1ccc16f8a949947))) (q (q (w 0x9ac58c42df8e6e 0xef4649426984d2 0xdc172825e9927 0x1ccc378836106c6) (w 0x9941464ca58e6e 0xd045b5836d0476 0xd0c6098362994f 0xcc419282c29953)) (q (w 0x32b637785629957 0x3102657c5cf0c01 0x104465587170686 0x8c4117828c9963) (w 0xd1438a838c9967 0x26b44ca82c302e6 0x29405e80c30182 0x3a407380a1014e)))))))) (q (q (q (q (q (q (q (w 0x2c9a1c6ca131292 0x2c9e38a85ed0a76 0x271428c85251329 0xe3602d8071071a) (w 0xd1428cc53d01f1 0x32de0918173196b 0x5343c7c0050f1d 0x40465dc0471973)) (q (w 0x5640ab8291021e 0x32f63e28cb30f3e 0x164465fc10b0a91 0x330e1f5836e9983) (w 0x21ea662cba31235 0x32cc663c7090f82 0x17343004cc9928e 0xa32666c5831997))) (q (q (w 0xfac48f4ccf9866 0x240c10e88b699a3 0x33562c18cae99a7 0x40466bc14702a9) (w 0x1804415884899b3 0xd9a66ec58119b7 0x338607d8cdf8476 0x152c3158ce38682)) (q (w 0x1cca672c419133e 0xad43f34ce78e2e 0x33841494ce98756 0x33ae3df879902b2) (w 0x1e22676c0bd0839 0x161c6654cef800a 0x33c616c825e9997 0x33ce22f81270839)))) (q (q (q (w 0xa4407e81071975 0x1f143cf815902ae 0x18a412184349977 0x8ec6674cf58c4e) (w 0x1552667c34116d6 0x14d42e08cf78272 0x33ee268899499f3 0x155267ec5bd14d1)) (q (w 0x17b44ca4cff8276 0x33f42b08d018bde 0x5c4224d038a6a 0x1202682c00d0026) (w 0x216a683c0710856 0x342650d800d0026 0x342e050808501d1 0x37a62ec07918b9))) (q (q (w 0x2e62686c0bd014a 0x323c4824d0f9746 0x2dac59e8b371916 0x2cde46f889d0682) (w 0x9a688c3eb0815 0x90c033810f0866 0x17c0a481569a27 0x8bc314893a9a2b)) (q (w 0x18ac11d8b6a9a2f 0x2c7268cc419133e 0x343c46f4b1d81f6 0x181a687c1f303ce) (w 0x1c8c50a4d1b8b1e 0x1bf45064d1d8d2a 0x135401a844c9a3f 0x348609c81b70ab2))))) (q (q (q (q (w 0x348e29a8cf711d1 0xa4c31680670869 0x349e2f785649a4b 0x34a66858c5d1359) (w 0x1512695c5bf1329 0x344459b4d2d8832 0x1f740528c70966f 0x216c1f38079017a)) (q (w 0x1d042988d0b1962 0xf244a78a1b116e 0x32c637d891f196e 0x7f40f381db0622) (w 0x32dc62e88449a23 0x228448485311a16 0x76c1888d111a5f 0x343c0fe81e703fe))) (q (q (w 0x8c4023874e9a23 0x4043128157051e 0x15242a2806b021e 0x217c432881f0a22) (w 0x180425d84e30d52 0x213a698cd2d0c0e 0x32dc2988d0b18ba 0x34ce480891d116a)) (q (w 0x7cc0f381fd1a22 0xc441668d3103b6 0x293c43f87c50f3e 0x1c2443e884d10ea) (w 0x76c6584d1188e2 0x76c69781fd03ce 0x343c0fe81e703fe 0x2c5e0a48b169963)))) (q (q (q (w 0xd9c697c0fb02b1 0x26941a0823b050e 0x208c3e482b30562 0x21d4429887f0f3e) (w 0xa3c1a08cde8567 0x4042518761008e 0x5640ab898501f6 0xacc288806b0636)) (q (w 0x337e43f87c50f3e 0xa3a698c34106cd 0x1e7c02f8157008e 0x8ec3144d358f8a) (w 0x152407d8d379a62 0x34444298a4f0792 0x240a69cc70910ea 0xacc69dcccd1982))) (q (q (w 0x21f44268875149e 0x2e8c46f42b3877a 0x56408589030bb2 0x1e7c159851100d6) (w 0x662159c4e310fe 0xab447d809d0216 0x144441187730f92 0x56408588e88ee7)) (q (w 0x1dca69ec06b0636 0x34b43d68cdf071e 0x1e7c69e8875149e 0x34e41598d3b10fe) (w 0x32c4303860109c6 0x34b443e884d0622 0x214c68b8471149e 0x344459784330862)))))) (q (q (q (q (q (w 0x34ca159c70910ea 0x76c0f981e703fa 0x32c65d1891c8ee7 0x288266fca210bb2) (w 0x144441187c9199a 0x138c66f898b0636 0x28543b986070c02 0x11c459784310566)) (q (w 0x34b443e884d0622 0xace3848875149e 0xc7c35488170fa9 0x1bec4d48b2e99bf) (w 0x1aa2688c70910ea 0x12ec699c7c710be 0x344269cc695059a 0x19c14742b38566))) (q (q (w 0x34ce34a8d329a23 0x244259bc3bd166d 0x76c59b4d3b99f2 0x34f60fe81e703e6) (w 0x34fe35983e70821 0x25ec5cc85c11a45 0x1dcc69e81ff03e6 0x343c5d18d3a9a7b)) (q (w 0xf246904d3b83ce 0x25ec5cc85350b82 0x34860ff81db1a76 0x1f4a69dc2cd1a65) (w 0x18b26a0c31f0eb2 0x32c44c54d43804a 0x7fc0f38d3d1a42 0x348615983110506)))) (q (q (q (w 0x1444410c7c71041 0x208c4018cf49a7b 0x11742af4d458a22 0x352616686a89a8f) (w 0x144441188171a8a 0x214c23884e31a8b 0x12ec3134d4b90ea 0x21d44298d4b096e)) (q (w 0x1d844034d4b8e12 0x353620c8025086a 0x1ac0ac80fb1535 0x21fc3cf83bd1a96) (w 0x21f442686070c02 0xfc41874d4f8e12 0x1b2c13e8911061f 0x24cc4ea89d10586))) (q (q (w 0x276a6a8cbdd114e 0x940ac4d5397ba 0xc6c5ee897a804b 0x181c1598d4f1a96) (w 0x213469086010b92 0x34ba6a5c70910fa 0x353e5d18a9b120e 0x18b403884b71a89)) (q (w 0x173c11d81591a72 0x2a6c6a78b6b01f6 0x21fc3cf82831a32 0xef4271887510a6) (w 0x106c20c8b609a33 0x346428789c89a8b 0x213430086070df6 0xed268cc70910fa))))) (q (q (q (q (w 0x18945b04d4f84fa 0x1e2c0a68d350092 0x1aa4699885f0b9e 0x21f44088d45059a) (w 0x1c40ab815901da 0x29323c5c87f0f3e 0xe3c69b4d559432 0x34de6aa81bd07fa)) (q (w 0x18b40a6842f0f1d 0x351443a88531a6a 0x564076887d1022 0x21fc3cf807102ae) (w 0x286c6a78a0e8f1f 0xdd437e8d4f846a 0xe3c1fe83d30682 0x173c3c7823b1a62))) (q (q (w 0x1e2c68b898d1a6e 0x35140ac815701f6 0x1ff44e480710a16 0x21d4429887f0f3e) (w 0x138c384887d1022 0xacc6a58d190df6 0x213469086070c02 0x2932159c70910fa)) (q (w 0x1bec51045cf962e 0x102a159c2b30f17 0x343c4c68cd10776 0x1e3e0f381ff03b6) (w 0x345e1888b178df6 0xa3a68cc6950e41 0x1442118c231045e 0x207c39086a316a6)))) (q (q (q (w 0x1f66271831f0fb2 0x1a94690c2c90e51 0x10ac40e85109a6f 0x33041d485450fce) (w 0x181c2718a310e4a 0x21d4527887d109a 0x10c459743a98e12 0x1f6415783a88fcf)) (q (w 0x181c5188d37149e 0x21d43f3887d109a 0x10ac59743a98e12 0x10ac40f85108fb3) (w 0x1c941ca85450f9e 0x1c92660c4e31a32 0x33043034d45872a 0x293c1d48313129a))) (q (q (w 0x21f44268a311a6e 0xea638488750fce 0x15143128d351971 0x4042e7872119aa) (w 0x5640ab82311a26 0x1f9c1d4806b01a6 0x1f143cf887b1a5a 0x28c468c8a4f10fe)) (q (w 0x213430384e310ea 0x1c82069c70910fa 0x33bc08d42318d46 0x34c2e48d528753) (w 0xacc1a68d170df6 0x34c58b860081a7 0xc44384887d109a 0xace5d2898c81a7))))))) (q (q (q (q (q (q (w 0x21ee033810f02b1 0x1d82012c0670049 0x90c0ac815701da 0xeec4804b17850e) (w 0xef454d4cc1877a 0x344e3cf887e99df 0x71269bc75510c5 0x90c6a14d4b82e2)) (q (w 0x1d3c58b8d109a87 0x1d4a58bc85f10ce 0x344668a8157028e 0x28846a9c3bd16d5) (w 0x71c27380b89aab 0x1f5c18f82ab07c2 0xf826abc7ed0efa 0x1f4c3f7831f0556))) (q (q (w 0x139c05c87790eb6 0x1d5407781c30382 0x55c0aa80671aae 0x35544c6475b9a2a) (w 0x35561a083708ef3 0xdf415a87ef07c1 0x34ca15ac1c70382 0x269431482ab098a)) (q (w 0x12fc262862c86fb 0x40407e85a0897f 0x1f343aa883b134b 0xb3466f4d339032) (w 0x6460c8809e99bf 0x355e67a85430c4d 0x34ea69fcd3f0e6d 0x1f444334d59898a)))) (q (q (q (w 0x357634a8d491ab7 0x13bc3bb819101b1 0x352469d8cdf10ce 0x26320c8c56b098a) (w 0x8ec3bc44c58e82 0x35646a185ce9a77 0x3622e7c0ed0ad6 0x6460c88cdf0042)) (q (w 0x6426a1c5431a99 0x11fc6a1862d059a 0x3b42e784e909de 0x64625f815702b2) (w 0x128c6998cd70ec1 0x2882277c56b149a 0x337c31444c5898a 0x17d450c819100d6))) (q (q (w 0x21f440887850f3e 0x12fc43f85f71a6a 0x1c2443a88531a76 0x13bc2eb82b28323) (w 0x644178828f00ce 0x286469d8d35097e 0x21fc3e2879f0bee 0x26cc384887510a6)) (q (w 0x348c4bd4191929a 0x173e660836889df 0x348e17982f5038d 0x2a6a689cd130e11) (w 0x161c6a6c4ef1982 0x35326acc5810b06 0x3564699858d0b2a 0x554033805f01f6))))) (q (q (q (q (w 0xa3a6a6c58102ae 0x1ed403580b504da 0x348c42f82b519be 0x18a415982cd1a92) (w 0x1ebc3e084bf0dfa 0x1e5c3ca879b10a6 0x33bc65840b59432 0x20e42d042b5931a)) (q (w 0x350c21a80fd100a 0x5c40e147b58a86 0x1f5c18f82ab07c2 0x4043aa87ed0f42) (w 0x27621f0cd230b22 0x2a344bd47d7951a 0x1ec41f087d719de 0xad43da862b10b2))) (q (q (w 0x1ac07d8499093e 0x3534038806700be 0x286405a815702aa 0x331c14740b58b02) (w 0x33046698414856b 0x160c2c383e189de 0x16541f047d78b02 0x1d843eb84a30b1a)) (q (w 0x286415a806700d6 0xacc68a81470b02 0x9469b8d48856b 0x1ef4429862b0c52) (w 0x22dc29880e287c3 0x16c038806b1392 0x12645f583e1051e 0xc4468a82b509be)))) (q (q (q (w 0x51c0dc8d5504ca 0x352215ac4c50566 0x19c3aa862910c6 0x214c3e084bf051e) (w 0xad40a487970f36 0x355413282b3028e 0xa0c05a87791916 0x1bec68b81911a76)) (q (w 0x1bec4a689b301a6 0x64622e8646816b 0x200c40b8d491aad 0xdd2159c5111046) (w 0xff41e983411a9e 0x156215acd31071e 0xad451043e18a6a 0x71215ac0fb0dfa))) (q (q (w 0x1f2c1ea83fd06f6 0xad21bdcd150eaa 0x56411d87fd0df6 0x1c2443f879f050e) (w 0xdf215ac0b503fe 0xacc302437d8ad6 0x12fc43e884d06fa 0x1c40aa887510a6)) (q (w 0x1c2443f879f02ae 0x2c5c41389a48567 0x1ed43168d4910ca 0x19c14282b3093e) (w 0x1e7c0ab815500e2 0x12fc43f8d350f8a 0xa16384887510a6 0x208c40b8d490c51)))))) (q (q (q (q (q (w 0x9b2159c4bf0a22 0x1d4c3db87798dfa 0x1ed6147815901da 0xace1be82b30c09) (w 0x19d422e85310921 0x10944e48a0f116e 0x64a3ebc54b06fb 0x2743eb85a10726)) (q (w 0x219c4328777104e 0x18b20c9cd491aba 0x64e25f819306fa 0x175c65c80f10dfa) (w 0x214c527887f0f5a 0xdf624f870910ea 0x64a3f6c37b1971 0x139c37e87ed01e2))) (q (q (w 0x127c250837d0c0a 0x16c03881510566 0x1e7c3fe83170f6a 0x293c3d687b10f8a) (w 0x21fc69a887d109a 0xa14384887510a6 0x5460ff831b0626 0x544012c0250c55)) (q (w 0x7fc37d80d3056a 0x21d4429887f0f3e 0x25344d980b50e12 0x1c423f40b58df6) (w 0x10d4352862c82a3 0x64e3e98801063e 0x1c8a142c6950c51 0xff2159c6a50592)))) (q (q (q (w 0x14d467b42b587ae 0xc7e4c988eb0593 0xdf629a813918fd 0x8bc49888e10c56) (w 0x16045d284ee845f 0x56407683a90292 0x1e7c1a68d1702ae 0x214c11786fb10fe)) (q (w 0x165c384831f10ea 0x90c14385810b1e 0x178428886048f6b 0x200e1e28d508bc3) (w 0x34c2402cbdd11e1 0x190240bc8051006 0x140c1ba8a0f0e9a 0x19062e486050682))) (q (q (w 0x1c8c1e986a1102e 0x1d641bb839507fa 0x1c742f985e10942 0x165c11785850b26) (w 0xfd411d85810b1e 0xf844e944a18ffe 0x2d8428284250f8e 0x1bf440e84a108fe)) (q (w 0x1e1c3c481490092 0x3ec076811b0752 0xc6c189815702b2 0xa1c12187b503fe) (w 0x164c188834d058e 0x21fc3cf87fd0b0a 0x8bc37d884d1462 0x204418f887510a6))))) (q (q (q (q (w 0x163c2cb870910fa 0x3b41d4411b8b02 0xdec2738604850f 0x1d8465c84a30bae) (w 0x81445344a183fe 0x322c0db83e11222 0x17864028803102e 0x10723c4c0570ac9)) (q (w 0x205c2f087b58076 0xd041ba8789046a 0x4e409a88408bc3 0xf4c1ba87890bc2) (w 0x20141bb839507fa 0x1c7c31643778682 0x20041f1843507fa 0xa143b487590fd6))) (q (q (w 0x244416488de886b 0x17cc32083768bc3 0xff41e983f50e3a 0x1a8437e8377872a) (w 0x51c21a83950e46 0x164c14184a101d6 0x1ec43cf87fd0b0a 0x21f418f884d1462)) (q (w 0x16042c78597045e 0x34d443a8853050a 0x1286384887f03fe 0x1284320c07102b1) (w 0x1e7c1a68025050e 0x21d4429822f063e 0x34d42c0858f0b2e 0x1286384887f03fe)))) (q (q (q (w 0xe5439186a106ed 0x165c1178593086a 0xff21bbc5810b1e 0x70221ac39507aa) (w 0x29fc2eb860509ce 0x1bf41bb41c1886a 0xea407580ef0382 0x55c0aa807100ce)) (q (w 0x164c141834d0942 0x1ec43cf87fd0b0a 0x21f418f884d1462 0x16042c78597045e) (w 0x34d443a8853050a 0xc5c384887f03fe 0x1bec188831b0626 0x70606980b50236))) (q (q (w 0x352a1bbcba30bc1 0xabc17984a185ea 0x1e8c25181930bae 0x51c00287610e9e) (w 0x56403884ef06ee 0xa14117834d050e 0x941d44005804a 0x14035815901da)) (q (w 0x1812002c22f069a 0x64c3e385d70eb6 0x1ac0338071050a 0xbd40df402582ae) (w 0xddc077802505e6 0x55403384ef0752 0x1e3c69a800502ae 0x1ec43cf8311069a))))))))) (q (q (q (q (q (q (q (q (w 0x143c2404005845e 0x46c0e08004804b 0x214c426831f0df6 0x1c2443f887510fa) (w 0x163c2c985850b2e 0x160698581016a 0x56205ac6fb1409 0x1e7c02f8d3519c2)) (q (w 0x1600280b481a7 0x20d2077c1010a91 0x46e00680170026 0xf8a0c9c2cd1a41) (w 0x33d20dec5d5037a 0x1fac0de86050a0a 0x29fc3ac87691002 0x21f4426887510a6))) (q (q (w 0xffc1bc87c51966 0x1c2443f87fd0802 0x276c09c8d30837b 0xbe4146823b1206) (w 0x1f140de81bf87b6 0x1ff41ff8401071e 0x33d20dec70910fe 0x21d442987591002)) (q (w 0x55c03881bf0e12 0x1f14659879f037a 0xe841ff8379071e 0x1c2443f87fd0802) (w 0x6fe21283e0837b 0x274c47d837d0c4d 0x16142cb871f037a 0x21d442985810b26)))) (q (q (q (w 0x1c2443f87fd0802 0xa3469a8778837b 0x1fbc3b487b9047e 0x7063e28cb30fd6) (w 0x704117c6fb07c5 0x1ff41ff840106f2 0x201a0e0c70910fe 0xa16692826d0f76)) (q (w 0xdde12180670525 0x16042cb831f0379 0xeac07e8cd6837b 0x1d643e787e50eba) (w 0x1bf4038828481fb 0xb541468293097e 0x70468a80fd047e 0x32cc43a88530f3e))) (q (q (w 0x1ff420083ff06f2 0x1c2443f87c506ee 0x14d4212855281fb 0x70634a89d30c4e) (w 0x2724142c53514c5 0x1c437e89db141e 0x1f141ed82f90522 0x1c2443f87fd07fe)) (q (w 0xe7c6ad86a886fb 0x106424d831f0c4e 0x6f40e0837d01fa 0x21d44298581069a) (w 0xffc1bc87c51966 0x1c2443f87fd0802 0x8fc16a862881fb 0x32cc43a885319d2))))) (q (q (q (q (w 0x1c2443f87c506f2 0x8ba0dec5910b1e 0x1fa43a78155028e 0xd043f2854301a6) (w 0x1a5415683ab0c4e 0x214c3cf834d037a 0xde41c78cb310ea 0x1c2443f87c506ee)) (q (w 0x1f5a0dec5910b1e 0x17c035874f0202 0x1bf43f2805b00e2 0xf6c1ec83ab197a) (w 0xd3467281bd0552 0x32cc43a8853149e 0x10041ff8379071e 0x21fc3e283770ffa))) (q (q (w 0x3f42c8858f0e12 0x11c14340fd800a 0x32cc148815702b2 0x240c16489da837b) (w 0x7062c085970df6 0x15542a98cf30ac5 0x25ec4bc85351486 0x1f14667422f924e)) (q (w 0x3304156c70910fe 0xa4a1bcc4ef063f 0x21f21bec159110e 0x1c2424083a99022) (w 0x34cc1f08505084a 0x55c0ac804701f6 0xddc1488d130b02 0x1c44c2892512ea)))) (q (q (q (w 0x16044bd822f198e 0x252c605422f8382 0x28ac1f482ad077a 0x161c2ca81c1045e) (w 0x160400281c106f2 0x2f442041c181fa 0x338c149422f996e 0x1bec4c642ad82b2)) (q (w 0x3f4002831f06f3 0x3f60e085910b1e 0xb0a0e0c207030d 0xc7e19e8327113e) (w 0xf8e0ff81f309dd 0xcf4685822f01cd 0xb2445389b70a62 0x39c0938cec845f))) (q (q (w 0x14d452185550aa6 0x226c4788531067a 0x178411788ef11c6 0x2daa117c05b00e2) (w 0xa4c11d8d0f0776 0x79c0fe83e3045e 0x1f142c081db03e6 0x3f4002870910fe)) (q (w 0x114436f8490845f 0x39c17f80a705be 0x117c29887dd01c2 0x4d442280bd00f2) (w 0x25e465b83c9192a 0x261c48488a11316 0x7fc0ed8b99124e 0x34fa17fc1fd03ce)))))) (q (q (q (q (q (w 0x22944878741067a 0xf8e4e3892f1386 0x7f445a833d0ee5 0x1c5c18f8b368937) (w 0x1cdc54886990d66 0x76c1418cc10e82 0x33041f1849b1a1e 0x76c0f381fd03e6)) (q (w 0x15042c78d0705fe 0x1c2443e8811045e 0xa0c2c080fd0bf6 0x8be11987b481fb) (w 0xbfe2008abd0e11 0x180418fc5c917b9 0x1c2443e884d07c7 0x12fe2e485648937))) (q (q (w 0xab63cf87c50559 0x2722277c9871a09 0x1bec4ed45e18df6 0x159a24dc49b0bf7) (w 0x3f424d469988a6 0x4043aa88248937 0x17c03585490a22 0x2d9c156475b9a5a)) (q (w 0x21ec51887e70eb6 0x21d4527887f0f3e 0x2cba3b9c4e30e12 0xf244c54779896e) (w 0xab41c782ff11d2 0x32fc3cf887b0eb6 0x180427187730ef2 0x21f4527884d0c0e)))) (q (q (q (w 0x1c24664887f10ea 0x180422984be8ee7 0x10ac408884d08fa 0x1c243b9887d00e2) (w 0x1dce24d80fd000a 0xa4c2a286250e41 0x1e3e271887b0eb6 0x8ec07d810b0b9d)) (q (w 0x1e3c3ad829302b2 0x181c300877909c6 0x293c518884d10f6 0x21d443e879f0f8a) (w 0x143848cc910fe 0x173e3b9849b01fa 0x10ac3848b2f10e9 0x3f607e849b0b9e))) (q (q (w 0xffa24dc33d116d 0x1e340a645cf87b2 0xffc6a282f90f96 0x11c68c8cb30ffa) (w 0x56407687c50522 0x189a17cc79f02ae 0x13442e3475b8d2a 0x7fc4c647738aae)) (q (w 0x1e3e65482c28f1b 0x1e3607e86fb0f19 0x343c66883bb194d 0x1c2443f87c503ce) (w 0x16002878d01fa 0x147c36484630a01 0x1207ec5ef0186 0x5c20f40058df6))))) (q (q (q (q (w 0x1e8e25d87208f1b 0x1ed640a88650d4d 0x2d23dcc86f0d8d 0x336458c4005800a) (w 0x1e7c21a887b1a2a 0x1eee18b83130ffa 0x35143d184e314fd 0x2234303860119aa)) (q (w 0xc5c18987bb10a2 0x198405a47a38b1e 0xf641d08b188f77 0x10d443d8d1519b2) (w 0x1ff43cf83ff0802 0x1f5e2c7860110a2 0x55a002c7bb0009 0x332c25147bb944a))) (q (q (w 0xa1e07682870ec2 0x27823eec6fb13d5 0xe5415a47e98dfa 0xc4c18b87ce856b) (w 0xe841ed8a7e8fd7 0x9f432447ef87fe 0x143ee47ff8d96 0xeec09c8a9a800b)) (q (w 0x3400988609003 0x1032401c9e5002e 0x2c3c240480587d2 0x1c0436348078c0a) (w 0x1fcc51e88178e72 0x275c16488fe903b 0x208e2c0858f0b2e 0x34a241cc00513ce)))) (q (q (q (w 0x227e65b8845840a 0xca45b848e19236 0x81469481d7066a 0x32dc03588b30a62) (w 0x284c4a4891b05f2 0xe844248a3113ce 0xe8c47f83ff07a6 0x238e42887fd0802)) (q (w 0x34a40eb833516e1 0x24965098949040a 0x29fa498c005143d 0x1ff43f389a5856a) (w 0x299255ec8511092 0x181c69e86a3096e 0x251c5ee89d7157a 0x2692532c9ab1422))) (q (q (w 0x328442884290ffa 0x26962e685d50c0e 0x2af66a28a4b0569 0x29fc038850b1349) (w 0xc6c189831714ca 0x2af44d58a11128e 0x26962e685d50b92 0x2c3e1ff8afd0521)) (q (w 0xe8453f83db04ce 0x40408787250eaa 0x1ac65e8ca3111a 0x99e55e88191a7a) (w 0xffc1d083db14c9 0x14343f387f50802 0x2f7430389d704ce 0x28444a389c511c6))))))) (q (q (q (q (q (q (w 0x17342ea85c91356 0x99e4f385d9134a 0x1e7c3e28cbb0379 0x3284428842f0856) (w 0x33aa0dec0710c0e 0x1fd43fb8a3116ce 0x1fbe3f784008fcf 0x1c40de850b0fce)) (q (w 0x17342ec89a504ce 0x28444a3834d0baa 0x2af41a089e71356 0x14c40a889c484cf) (w 0x1b1c37384e509d6 0x1ce443787010d7e 0xc4c1fb88b30fa2 0x28444a383110636))) (q (q (w 0x4d40d643f78742 0x38405e81cd135a 0x14c41028d01014e 0x1ac4e288b311c6) (w 0xbe465b805b00e2 0xfdc1ff83dd1236 0x203447f87210d42 0xe843fe8a31147a)) (q (w 0x211c425838f0746 0x180458f88511092 0x24c43a68abd04ce 0x1c744f385f31072) (w 0x73600289891402 0x34c43fa838f1109 0x1fac016802b0fde 0x148c21d88150922)))) (q (q (q (w 0x9fc4ca89ad096a 0x14ec323864b0d92 0x17342b386f30a7a 0x172450f8abd0baa) (w 0x26244d58a11128e 0x22ca133c82308ba 0xc4418d86eb0a62 0x340426881b685f3)) (q (w 0x28449282050922 0x1ac09a88b30a62 0x9fc14589ad00b6 0x32dc1ba826504fa) (w 0xffc1e983dd1236 0x1a8431188ff05f2 0x1d34390838f0746 0x1f145188a1f0e4a))) (q (q (w 0x180442888490ffa 0x1c742f9834104ce 0x282c22e86511312 0x198c4e288230cae) (w 0x144f381cd1402 0x49c5c58c6c839b 0x33ea133ca43068a 0x15542ab857b08ae)) (q (w 0x26b409380f9180a 0x290c1a085611566 0x1ff41fe42f98a6a 0x204c1eb839307ef) (w 0x114c2ca847f14fe 0x14d467c856711fe 0x13ae4d58a11128e 0x293c2a580fb1929))))) (q (q (q (q (w 0x23fc40583c9040a 0x275c2c8842b1a0e 0xc4c18b88b309d6 0x198c4c482830636) (w 0x16044e280711402 0x1ff464882ac89d7 0x275c29a8566855b 0x204c23f8d0708a6)) (q (w 0x198c2fa84eb055a 0x17244e280711402 0x246c2e685d51312 0x2c4430344eb8bb2) (w 0x1fbe3808a0a8fcf 0x16f42d5899508c6 0x11f407d842507c2 0x1fdc3cc880d02b2))) (q (q (w 0x33e447f839307fa 0x1f9c2858a7f07ae 0x251c29a856708a6 0x280433189ab1422) (w 0x20e618b831300e2 0x10ac2b2845316c5 0x1f3a437c9c513ae 0x10041eb83db073e)) (q (w 0x11c143439f87fe 0x1efc0ab81590522 0x23fc1cf87f70f32 0x205423e8cf9085e) (w 0x114c285881310a2 0x20e42b381bd055a 0x13ac43785410a6a 0x287c2ea85cd0bb2)))) (q (q (q (w 0x28444a3834d0b92 0x73450e89891356 0x27140388a010cc6 0xff20dec00513ce) (w 0xf5c2d08393103a 0x1f1c53f8869106e 0x99414742878f92 0x161c67c88fe8727)) (q (w 0x12e4282828709d7 0x1e7c69783e0850f 0x18144038851084a 0x251c2a082870b0f) (w 0x198c50e89ab1422 0xc4c18b85811402 0x26244e28071143e 0x56443d8d32850f))) (q (q (w 0x189a40ec79f01a6 0x141469c881d10b2 0x10ac47f88070792 0x275c2c685910b06) (w 0x26ac5088947050e 0x1c45008663143a 0x34ca143c341138a 0x5641bb8291008e)) (q (w 0x1fdc3cc87bf02ae 0x205441b85a1073e 0x13ac03886630f8e 0x26ac50889470a82) (w 0x18b21bbca01143a 0xf5c1d5823f05aa 0x33ac3fb83ff0802 0x23fc3e383c90fca)))))) (q (q (q (q (q (w 0x275c2c885830856 0x181425c850506ee 0xa1c156885110b2 0x28744d58a11069a) (w 0x27140388a010cc6 0xa1e4c48a1f0682 0x1fb43bd84ed0171 0x1f9c21780490ea6)) (q (w 0x1ec43fe86631942 0x1e7c0ab815901da 0xdde038860110a2 0x29fc43483d7102d) (w 0x5a42b743ab8f92 0x17041b38c8b036a 0x9f43f741698792 0xdd465c80d3076a))) (q (q (w 0x251c4a483d307ba 0xd0433189ab1426 0x1e7c0ab815901da 0x62c2b740d380e2) (w 0x1ff408380d307fa 0x34e038879f02b2 0x23fc0b48b5313ad 0x141428583ab01a6)) (q (w 0xc4c18b80fb06ee 0x293c51e81590636 0x2124423879f055a 0x287c143860110a2) (w 0x251c1418341037a 0x26244f389ab1422 0x280433181cd143a 0x34e00289c500e2)))) (q (q (q (w 0xb0a076c3b50f1d 0xcd4194892507de 0x252429882051a52 0x404f41079426) (w 0x37406d83db05a6 0x1fdc3c083ff0802 0xd9c0238bae8003 0x56443d80fb1a66)) (q (w 0x3763cc87bf02ae 0x22cc035831b0002 0x1dc41e48cb7020e 0x16342c887c711fe) (w 0x26ac50889470bea 0x17342ea85c90682 0x176448d8d0313ae 0x32dc0834001943a))) (q (q (w 0x3c425e8194820f 0x5543038cb91a7a 0x293c3cf87ad1092 0x23fc08585491066) (w 0x17c03588b3020e 0x26ac508894700ce 0x5a648d847113ce 0x41c459831b01b5)) (q (w 0x42c65c88ff008a 0x55c0ac887b01de 0x21243cf8785149e 0x26ac4a3860710a2) (w 0x23fa0c5c91b13ce 0x34f40838431193e 0x11c44d58a111166 0x1e740228156832b))))) (q (q (q (q (w 0xa4c16987c301ae 0xf5c1ed823b19d2 0xffc20083670eaa 0x1e0407d8101021e) (w 0xd346758ca30fee 0x170c26e41bd8636 0x26b4358843b015a 0x192c364827f132a)) (q (w 0x11742b386f30c8e 0x6f432886571416 0x23fc1e48cb7164e 0xd044d58a11128e) (w 0x6f650e8d0313ae 0xe7c143cba902b1 0x206440a81bd0216 0x140c0ca831b0a1a))) (q (q (w 0x275c00081690316 0x17342ec891b1a06 0x28444a385c90baa 0x650e89e71356) (w 0x33641bd84f10e71 0x1ec43cf87fd07ba 0xc4c4238a3d10a2 0x251c18888e1062e)) (q (w 0x5a647f89ab1422 0xca40c5ca950e69 0x34041c686b1032b 0x41c5938205058a) (w 0xf5c1ed891b19d2 0xffc20083d307ba 0xd3442887fd02d2 0x284c50889471292)))) (q (q (q (w 0x14c403382f913ae 0x23fc1e4806b1166 0x1ec41bd41bd943a 0x336439c88970ffa) (w 0xf7418b831300ce 0xdde51e8738855b 0x23841ee82ad0f2a 0x26ac50889470622)) (q (w 0x1ce2156c06b1166 0x6521cfc3ff0efe 0x34041c686b1066a 0x246c0838b27040a) (w 0x284c4a483d307ba 0x6561e4806b1166 0x139427382ad073d 0x22cc29881bd0c0a))) (q (q (w 0x164447f819500d6 0x28742c082f913ae 0xc4c18b83aa855b 0x211c3fe8a3d07fe) (w 0xab469e860510a2 0x16342c888ff032a 0x28444a385810b06 0x275c2388a1d1356)) (q (w 0x2652156c06b05f2 0x6f41c6c5c30b5e 0x6f647f8a1d09be 0x2e4102837b1235) (w 0xc44189831701d2 0x1d543be88b31422 0x41a275c9471356 0x65448d85c31a02)))))))) (q (q (q (q (q (q (q (w 0x322c27583ff07ba 0x23fc1e48367037a 0x336c07d81010216 0x21443fe879f0f62) (w 0x22cc29882ad0c02 0x16c033805f00d6 0x287c0008341143a 0x275c4c481cd0506)) (q (w 0x28044f380d305f2 0x1e7c43d4107800a 0xc6c459885102d2 0x21ec66c837a82d3) (w 0x225c3fe879f0f62 0x227c48d83dd0e72 0x5a430284e509ce 0xc4c18b88b30a62))) (q (q (w 0x28444a383110636 0xa2a0b4c8ff1356 0xdd46748265047e 0x10041e983d707b6) (w 0x6563fe87c507fe 0x62a0dec7170e69 0xcd419482df0db6 0x22cc1ee891b113e)) (q (w 0x140c2728509073e 0x5a40ca88510c0a 0x16042c888ff0792 0x28444a38949069a) (w 0x275c1a08a1d1426 0x5a40ca418b85f2 0x21443cf81590216 0x251c1a6818b0c02)))) (q (q (q (w 0xbe44eb83411422 0x34f400183aa82d3 0x62e18d8313062e 0x34cc169804501ad) (w 0x55c0ac887b0802 0x1f043c1879d0ff2 0x99411f828b0f86 0xf5c1ed83750fa2)) (q (w 0x1fdc1ff84a307a6 0x21443028d3d01ba 0x23fc1e4818b032a 0xd342c1858d0b22) (w 0x28744d58a11128e 0x1dec05c40d78682 0x246c68a8d1106f6 0xc5c4598531113e))) (q (q (w 0x654188831b0626 0x21ec077810b11fe 0x1e7c3d88a4f02b2 0x180442888490ffa) (w 0x275c083816901ae 0xd341a0800105f2 0x28044d58a11128e 0x26244f381cd143e)) (q (w 0x60698471000a 0x120205ccd010ac9 0x193a069c79b101e 0x2e1c14740d788c6) (w 0x42ec8cc481bb 0x23fa083c931000a 0x163c2cb89d71002 0xdc411d839282d3))))) (q (q (q (q (w 0x1f140ac80fb06d2 0x2c7c428838f0f3e 0x5a61a081690c02 0x28043318001020e) (w 0x62e00289c500e2 0x1e6c3e08c33051d 0x354c07d823b02b2 0x65650e834119de)) (q (w 0x271433180710316 0x62e00080051402 0x73619e82110821 0x1d0450e882314a1) (w 0xe401d8368855b 0x134c365845116ee 0x109415686eb0dd2 0x252433a845d0922))) (q (q (w 0xbe43f789d71426 0x22cc298833d00b6 0xab44eb42d380d6 0x5a40ca42ad85f2) (w 0x1c8431082ac82d3 0x208c30088491462 0x15120cac741143a 0x293c51887210c42)) (q (w 0xab641186011092 0x212c28185810bfd 0x1acc3cc86eb0e6e 0xdc12f81590666) (w 0xef46778d5301f6 0x19440ca82ad143a 0xbe44eb82d302d2 0x351a0b4ca010506)))) (q (q (q (w 0x41c0b441958a6a 0x14000893113ce 0x42c66d40018316 0x117424a41078b22) (w 0x26520c5c67502d3 0x2622156c5170a46 0x40ff81e7198a 0x1e8c3eb4001800a)) (q (w 0x1c42169c5d9000b 0xb4c4e442f98ce6 0x1c44c789c1125a 0x3ec66e873686f7) (w 0x2ffc1b1825f05ca 0x317c273c34116d6 0x1cec4e485d909d7 0xa0c483837b138e))) (q (q (w 0x323a1bdc07112f2 0xcd409f8205014a 0xa04161800f000e 0x318c599837107de) (w 0x2f744db837b1456 0x3024141814f05f2 0xd0403889c3125e 0x1c6c1c18ca886f7)) (q (w 0x19cc30e86f90af2 0x1c3c29a87110e76 0x318c5fd80ec89db 0x241c00289c71456) (w 0x24bc4e0892d12f2 0x13b44db85c9131e 0xa0c4e1834106f6 0x294472400580e2)))))) (q (q (q (q (q (w 0x336c19a859101be 0x72c0e880fb0586 0x28ac6318b3307de 0x172427689b7000a) (w 0x16c141834106f6 0x1c44e1892f1812 0x155c268844c800b 0x2409380ed8aaa)) (q (w 0x188638b873086f7 0x2f72002c0050001 0x13aa316c34109da 0x176416989c70e76) (w 0x24b44bc890f1392 0x18b44db898f1382 0x20f2275c2831386 0x1cec13f8c85196e))) (q (q (w 0x194432b870d137e 0x2dac5ff823b051e 0x1f043fb83fd071e 0x9940ac879b0f32) (w 0x2ccc1b883d301f6 0xd044e1892f1456 0x13ae4de897909d6 0xff4316cb2f0fe9)) (q (w 0x327407d8363071e 0x176451046db8b1e 0x97c5b5477b923a 0xfca3becb3d0792) (w 0x318c6358c5f1826 0x1dfe4ea89331456 0x317c5b58bff04bd 0xa0c3c0ca2b17f6)))) (q (q (q (w 0x1e3e14383fe8f07 0x2daa3d1c7011409 0xa3c1fe823b071e 0x1e6c3cc87c10fee) (w 0x198c59980fb02b2 0x28ac1e989cf13aa 0x1f261a0837104ca 0x8ec0ac8887051d)) (q (w 0x2ccc5b587d781f6 0x318c4808a170766 0x1f961a0837104ca 0xb0c1da86b30e61) (w 0xaec3be88fc8fcf 0x30542b386ef0fce 0x1cec38686730502 0x10ac64f86db0fca))) (q (q (w 0xd041b88c630cc6 0x1f2451583ef07a6 0x159a15dc28317ba 0x2b9c41a87e78a7a) (w 0xa3c32e89fb04fe 0xe3c5b58bff0476 0x1e643e087f707fa 0x2ccc07d81590f36)) (q (w 0xf4c13282bb13fe 0x1e0c515890d06e2 0x21ec3aa42bb8682 0x1c9a3f6cd1519b2) (w 0x1c9e11f83a10d4a 0x33340b7856f108d 0x1f3c53f87a50b9a 0x1c9c08085050a16))))) (q (q (q (q (w 0x198c2c78c9d1942 0x20cc2a2416f993e 0x2af40b78313197a 0x15120b7c6630b1e) (w 0x13aa2b7c1571736 0xaee00080050576 0x2634393c5d9163d 0x327407d8363071e)) (q (w 0x1df23d2c3410b1e 0x24243d2898b17f6 0x1f5a3becc9f11d2 0xdc45998b6b04ca) (w 0x28ac3be83f116f2 0xd044bd8b45193e 0x249c4c3866317ba 0x13ac14182bb1302))) (q (q (w 0x1be215dc001000a 0x14d4276869f0d3a 0x1f243bf84ed8682 0xa0c276897b1266) (w 0xed41e488fc89db 0x327c3f2873b09ce 0xa0c331842b0db6 0x28ac1e9834118c6)) (q (w 0xc4c28583aa89cf 0xffc3028ccd09ca 0x28f43fb884b0e72 0xb140ac87950f32) (w 0x281459982c301f6 0x27fc4fe893b133e 0x318c1e983ef09ce 0x17243c18a2b121a)))) (q (q (q (w 0x16040d944e789da 0xb0c07d80af193a 0x73c59984ef16f2 0x17bc1f883ef0396) (w 0x23a4515877d0bda 0x249c4c38b45193e 0x13ac14184ed09ce 0x139e009822e839f)) (q (w 0x1344275c00d0899 0xaea276c5550aae 0x160028001039e 0x73e2cb83a315e9) (w 0x205215dcb4d07f9 0x206234fc5d50b9a 0x152a36dc5d50b9a 0x2bf41fc477d949e))) (q (q (w 0x286c00b8d088eff 0x1e961bb88468f07 0x1f2639d83c91549 0x1f5e2f685ef09dd) (w 0x1c3a3f2c58f0c01 0x400288018e8e 0x205e5ce8158800b 0x207619983270585)) (q (w 0xd82411c50f100d 0x181241cc2370466 0x192a41ec159144a 0x158a423c5670de6) (w 0x13cc070486988d2 0x157c050802f0186 0x16b43eb844d09de 0x4e42ab8a8d09a2))))))) (q (q (q (q (q (w 0x2cc424044ef8a6a 0x2dac11d8af68faf 0x2ccc5bc826501f6 0x249c1a08c6306e2) (w 0x7fc48481f3130e 0x262c2c7807103ce 0x13bc4bd81ff0e76 0x26044bc89091142)) (q (w 0x79c0ff81db1732 0x14000874703fa 0x1e32002c0010e1e 0x290a277c45708be) (w 0x10ec24b478d8a6a 0x292c200486f8a4a 0x227e22e8564910f 0x238622b85ef0abd))) (q (q (w 0x238e54e84510925 0x21ba472c799171d 0x1a7430e486f810a 0x1254017848c8c3b) (w 0x241e228848c91fb 0x12492c1270aad 0x1c6a002c00117da 0x14f421049278ae6)) (q (w 0x24c605381b6925b 0x24ee19480c101c9 0xd8a4bcc3f115bd 0x73a4c3c1390766) (w 0x5ba0e7c1ff1742 0x1c40ff842b05a6 0x272c631898682df 0x27940e788f302de)))) (q (q (q (w 0x278c4cb8935126e 0x27ac4ef89b912fa 0x1c3a0b7c0050682 0x5bc4f481cf8e76) (w 0x20b7c0050002 0x40b7868b0e22 0xb4e05e80de82df 0x24d62ec83dd073d)) (q (w 0x27aa4bec70d0001 0x19cc4c3c9e10e02 0x40b7874712fa 0x1b40124001800a) (w 0x11e42748604800b 0xc542e740258a0a 0x173e696899282df 0x8c24bec4d30899))) (q (q (w 0x11e44c742319462 0x3924c5c41b0832 0x10024d2c0e70052 0x175c30249b98632) (w 0x2796137836c9387 0x1c6a50bc39d0e45 0x1d1c3894a25870e 0x7f428786049497)) (q (w 0x29960fc8b9e94a3 0x32a54ac5150c2d 0xc2e0eb81d50616 0x2ca55ec73d0e1d) (w 0xb7401884d90352 0x3012018c0e101ce 0x182430641a988ba 0x183639f872e89b3))))) (q (q (q (q (w 0x303257bc6ab0e5d 0x10ac3b34afd97ea 0x1536418854c8ecf 0x11b2588c42b08f9) (w 0x1a8431e4b1780a2 0x2cc60278c489633 0x1baa599c6ad0c79 0x28cc3014b378d5a)) (q (w 0x165c1d38b1e8c07 0x2cf62ec8bda9467 0x2bf25a2c6b30e6d 0x2040b34afd8e82) (w 0x2d865618562969b 0x11b25b1c07d0841 0x158c2b08b6789ee 0x1d45ea4b718a7a))) (q (q (w 0x2e1e33f871096f3 0xd945c7cb8b04bd 0x32e06581d8973b 0x2e7e35782570c6d) (w 0x2e863238ae70c91 0x18aa5d2c61b0c6d 0xc225d7c82f186a 0x14d42b14309861a)) (q (w 0x302e39d8bf097eb 0x2d42606c42b192d 0x2e825a8c3af1956 0x154a609c66d0c36) (w 0x2d4461d4c338a6a 0x19542158aae96a3 0x30ee21e8552955f 0x1baa624c5b30e6d)))) (q (w 0x8a459d4c5f8a5a 0x31b61e28b729677 0x100263fc42b0a9d 0x15220c9c3a10326) (w 0x186c37c4c858ad6 0x1923 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8412530502476195242009),(1,1724931989905735712),(2,99135754568056224505602065),(6,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,702641815212294172),(18,871608923411475773052359835680),(19,128450877253388956818538501),(24,66800826099900788803485832),(71,110511657263249),(90,15301812324),(92,9150553446643297149048),(93,3121461),(101,549707644132965457774102315142),(105,10367538587771379154952),(107,8781690634858913194150),(110,13171443665532405186568),(118,8412674679794329354372),(119,1531274456545304595),(126,1040449725315408017),(131,3579091735396017741849),(141,8634103167071704154212),(168,99135754491495030974652441),(180,8560329699926614810760),(183,11806208966990563106833),(192,837758051981418645),(197,1040449725382860936),(200,8781695141208057897161),(201,114859759342597481028755488),(202,1040453574143418569),(205,544759509646406076895413289100),(212,127008023060627),(222,1139540462862303419),(223,990910129816895557),(224,65893578449967793822720146),(230,9445602264933595340945),(231,2072825),(279,108312969494662),(280,1878069770868981837),(291,10773348923201055662084),(302,810742502202318980),(303,1026915284316102788),(304,1026919682362613892),(305,1026919682631049348),(307,64383048432313003744182419),(308,17614360195764927671581866039235985412),(310,1324114368627269638),(320,1035923583082487942),(322,127008023158985),(323,1445673074249859080),(342,1117012568382709880),(345,1711436584655921197),(346,11806488233050628382752),(349,4612172442925433061408),(351,138555311251631),(356,990910129817165981),(361,53198639737299335484866695),(367,633901773306272447823716139170),(380,2040039),(383,4464580475937112850464),(388,16040476847),(389,67102983767833649421090950),(391,8781442908838572581009),(399,14430150751),(443,1860056472475123774),(444,12885893184),(445,8412674679794329624723),(446,257506036793989633953746812936),(448,9298023808193998979227),(452,124258908332187),(454,9335169515514481582200),(457,10921224649951181832200),(463,38387453479834795660148768),(468,3088713),(469,4259615213975922570278424086425014243451830306),(473,8633927506343123763357),(474,9335106447525834768546),(479,8633945525139679756445),(496,990910129817288852),(497,12987476218915907665952),(499,8633945526239057166495),(507,1950094376940568608),(523,80273342496835),(526,887298196832829572),(527,896305396087570564),(528,950348591616016516),(529,124804368744580),(538,11806479192865621934111),(549,954875284611965060),(550,1026932878649892996),(551,1026937276696404100),(552,1026937276964839556),(554,12027736550504854511622),(565,963883583378350214),(566,1035941177416278150),(567,1035945575865442438),(589,106114751381520),(592,3189390417520020448685580660267959151621275666),(593,15053020595190753755202),(595,923326993851793540),(597,932334193106534532),(599,986377388634980484),(601,119860593524899),(607,14430027871),(610,141295700901952),(620,9335178524913900683425),(627,70730204155725630730969234),(629,70730573144651400432124101),(630,579424855201015800836289790100),(631,579421832775745762476176982148),(652,968371786755506323),(675,1589821251701473300),(678,1932094823381630996),(695,27808430103891370167156744),(707,299484210213223333887750577621363996172296),(743,186931204554819),(752,13422764104),(765,14228070484),(769,14056855885013754445856),(774,1139548160517742812),(782,15436906723),(784,1153060608666992827),(790,176477790969924),(800,10330505466592283009044),(844,122060220809287),(847,122408425186410819356295234),(851,1639370194458083372),(852,1639378441399271468),(862,1135037413527748780),(867,1648378493358686254),(871,131407076245678),(877,119688342092277903713206338),(909,138555311210682),(915,38388006895682649101434911),(932,16711950529),(935,14351864145614343290884),(936,30527332484806378459922440),(937,14499438098204019703812),(938,14647012050793696116740),(939,563000535318700052),(940,14352044302795457003554),(941,1603340298196131908),(942,14942159955973048942596),(943,3318039),(944,15089733908562725355524),(945,9924825742699498405954),(946,229252201357332),(947,4612140932572992053308),(948,14499618255385133416482),(949,3514653),(950,3547445),(953,623989487800172860193413234836),(955,3350797),(956,1878051627853291597),(957,1134993975838253151),(958,229253879201812),(959,10957658747848140128288),(960,1026926280304820382),(961,119860593524862),(962,3547409),(964,122060220457095),(965,16912449657),(966,968391031363379333),(967,19647332181193240051089416),(968,1153060608666992819),(969,3350807),(972,3449113),(974,3514649),(975,3547417),(977,15301664868),(978,1589840494832894014),(979,3350811),(980,2531613),(981,689132665060360244),(982,3547421),(983,3383583),(984,3547423),(985,3252517),(986,269902968788186869195566759980),(988,1837529677708247086),(989,1589788262325731336),(991,3449129),(992,3481897),(994,3547433),(995,14352044320389790793794),(996,1139547608681193629),(997,14610298719827390726178),(998,14794766178158820032578),(999,14905446625006743552034),(1000,15089914065743839068194),(1003,31435465893739874790965256),(1004,1878056576125411401),(1005,7046949003121733664788),(1006,14362288214),(1009,238047824478228),(1010,12987070831177568526368),(1011,122060220711059),(1012,126458199482454),(1013,122105418783587037975224354),(1014,8052809884763821792955880461033497),(1015,136354877923448),(1016,80273342496875),(1022,3547457),(1023,127558852821167),(1024,2040001),(1025,981902380337037398),(1026,1153027620096835759),(1027,257520848090832965900827885576),(1030,3449161),(1031,3481929),(1032,3514697),(1034,14942340130748496445506),(1035,3136252754899148898312),(1036,14610298737421724516418),(1037,3252585),(1038,1053948428160475298),(1039,3318097),(1040,12433582936723997425730),(1041,257520848090801437952241180680),(1043,3318109),(1044,756685010740740136),(1045,229254349103124),(1046,13134536684180303421481),(1048,3514709),(1050,1026900988382969956),(1052,12617949347),(1054,29319919473846178935898120),(1056,954843394345042004),(1057,12950091770787864870978),(1058,5030552625516973389041000359534712),(1059,8560329703775375245478),(1062,3514721),(1063,1134987379439861884),(1065,3416421),(1066,3449189),(1067,37782658488106155097006109),(1069,80273342496894),(1072,963850593599782998),(1076,127008023134343),(1077,1035908187637710950),(1079,1044947826981871749),(1080,684627416702812184),(1081,1008886589873487968),(1083,3449209),(1084,77379886400860856299815071),(1085,10330559509787811454981),(1088,810728206269186100),(1089,128658364154028),(1090,229256563753020),(1091,1715907196182986784),(1093,563009333223923732),(1095,29319845709414273399390228),(1096,9445872497405992804552),(1103,127008492937417),(1123,1387164214124421140),(1136,968389382498754719),(1137,70126110207819738898301060),(1138,1265547233580154912),(1139,810733700538114069),(1142,107598382910851808959569961),(1150,1044949476249747589),(1154,711649014467035166),(1155,574473094822490829555171377284),(1158,163),(1168,1387164214594281513),(1170,959382182505652371),(1171,138555311235258),(1173,1040455222470844551),(1174,968389929234120836),(1176,66498484090639526938181777),(1178,38387453493345593602605087),(1181,7674633752569565028492),(1186,1026930674324283433),(1193,1031441426616492168),(1202,1031448024021803144),(1211,8412530547011919970441),(1212,127005539819679),(1214,1067478469435760772),(1219,15436791894),(1221,1477290635920277571),(1224,1878056573977665577),(1226,1117012568181407864),(1228,1878060425221546020),(1230,1031423831812767891),(1232,1697892797807820832),(1234,7674638256168252850309),(1236,1026930674659663941),(1238,1116972980930379896),(1240,815249400431542405),(1242,1026930674659958889),(1244,11806208974138261110801),(1249,12986944721041146249247),(1266,104465551450281),(1291,1711436585125814325),(1297,5132068674705623946038599567777845),(1298,138555311210687),(1299,29319919527889374464344072),(1300,99517413433477),(1301,1556661),(1302,6383316631413488566420),(1303,1387155418501259289),(1304,3416445),(1305,4612122919271846379549),(1306,4612172460519766851664),(1307,4612172460519766851616),(1308,1071984270166614182),(1309,1153045214564942031),(1310,3383679),(1311,123709488226505),(1312,959382182840926341),(1313,959382182841196677),(1314,1387141674135953433),(1315,1387144422915022873),(1316,106113543643272),(1317,16712007873),(1318,2555846082063747991168796903096350),(1319,3416405),(1320,12986944728737324933137),(1321,8707894651363880632489),(1322,1044962122311188649),(1323,1445708812874547232),(1324,1445708813008764960),(1325,2629941),(1326,11400380605617169367072),(1327,16912449623),(1328,229251731456020),(1329,127008023134409),(1330,12986944728738130567197),(1331,123709488251039),(1332,990909030104408265),(1333,122060220735623),(1334,1445688469291827220),(1335,160950945671151468505186172948),(1336,17181909193),(1337,689132662241525788),(1338,70729281728435107755532450),(1339,990909029768831124),(1340,1153045214430568608),(1341,16711753897),(1342,1153060608197492924),(1343,2150158270771006118241827568320546),(1344,140750911111240),(1345,11946762375),(1346,103366241001619),(1347,117110606307475),(1348,7933005284632488460420),(1349,9445872513898734166197),(1350,120960709206164),(1351,106114214781063),(1352,9445872513898734067869),(1353,2031703),(1354,9445746397715132653728),(1355,1139527817807241364),(1356,9150310226421875671070),(1357,12617949332),(1358,1044947826982305928),(1359,1053947328648847525),(1360,3416373),(1361,1153060607593390268),(1362,1153060606586618013),(1363,154485410668564),(1364,2793781),(1365,382843355278901268),(1366,2924885),(1367,3800484189480675475476),(1368,1044941227764777096),(1369,118211594494087),(1370,8523301094991664005252),(1371,139100368904340),(1372,12752117929),(1373,725165861937872926),(1374,16980582625),(1375,123709488152735),(1376,9445872507302470000848),(1377,1728678),(1378,7010483411371183726734),(1379,9445872500154973159629),(1380,131407076188334),(1381,8781695137908314874032),(1382,9224371956933029240979),(1383,869294244422164616),(1384,1044941227764793480),(1385,905329639316308104),(1386,9445872482559699689625),(1387,66498779337604652276875317),(1388,563000534983155732),(1389,563003283292266516),(1390,563003283292266521),(1391,127006345150639),(1392,169882935853116),(1393,4612100382582011887636),(1394,37782658519624205663019028),(1395,136904701436071),(1396,1711436584387575837),(1397,1017935026519163058),(1398,959379434061930644),(1399,176475643224084),(1400,905311496300560529),(1401,1441249198342676540),(1402,4612100385331395133472),(1403,1153060609606852828),(1404,2531625),(1405,10268770325),(1406,1139539361538523296),(1407,8560320698775009566884),(1408,1017933926738911410),(1409,1044947826982289544),(1410,1044952225297277064),(1411,16980582632),(1412,5829855727766254919704),(1413,11806488200064138477599),(1414,11806488217657465503775),(1415,257511175503540295367743766536),(1416,99135754586077220420763656),(1417,257520848090832965900962103304),(1418,5608458756888971116553),(1419,1035941177416278153),(1420,1044961020786016365),(1421,208923115102268),(1422,959382182504931349),(1423,4612122919274463854624),(1424,4612122918174146920480),(1425,12148048020),(1426,12581147876616525348872),(1427,1139531116677685405),(1428,9335097462319832735940),(1429,9335106447525364908189),(1430,13134550210372348321833),(1431,229254349103172),(1432,1044962122310688903),(1433,1044961021390258340),(1434,124259512541371),(1435,9445777926760882086064),(1436,89464348029142593159110694),(1437,77380587561803585030471825),(1438,4686035998005518393373),(1439,1531277205324603421),(1440,169335864074260),(1441,9445786914165840150685),(1442,1153060607593250989),(1443,1044961022799618244),(1444,2398355985748044578848),(1445,2398355985748044546068),(1446,720660062952104069),(1447,1950076232515354632),(1448,77379886400846562447302801),(1449,1531279404817883209),(1450,4612100396326712680473),(1451,169880721203220),(1452,4612122914324849532953),(1453,414377898519330836),(1454,1153027620096680081),(1455,1153027620096827559),(1456,14430027942),(1457,63778253305456582278062212),(1458,8191210155471317229725),(1459,1035950523265114246),(1460,10330361346455935041553),(1461,12617949348),(1462,66497856896837421320347788),(1463,1387155418031357977),(1464,1035946125218177158),(1465,125906699329709),(1466,1481737609893511200),(1467,8633945525140149616802),(1468,87421443252359),(1469,141303955308668),(1470,77380587498728999045275796),(1471,1261083214357930004),(1472,1139538264443338916),(1473,2531609),(1474,2924873),(1475,2040037),(1476,103366241173637),(1477,99517749108884),(1478,1481701871268839432),(1479,68915450241121649538793604),(1480,1265564827779727392),(1481,29319845686869884097691656),(1482,9335097462319832473764),(1483,186930197864468),(1484,864776896871931929),(1485,2793753),(1486,8412530547011919970436),(1487,1044961022799421613),(1488,1121527164670107874),(1489,12953493663),(1490,1062977070912282788),(1491,154487558414356),(1492,2629913),(1493,1445673074249875476),(1494,1126004373065261210),(1495,1535784654316535844),(1496,8744621485983115149468),(1497,14227791956),(1498,8560320698775009263749),(1499,11843025890646184722440),(1500,10330505466592283009046),(1501,10330415389651463372805),(1502,89464237222577360865640456),(1503,66497856775239681491239059),(1504,62870636653085369849487502),(1505,7674624745369370738828),(1506,1031445275242299525),(1507,169335864131637),(1508,89464237222577360865640473),(1509,137454121820307),(1510,7748434239113395339411),(1511,7859258829189223260307),(1512,235299515310100),(1513,66499000599473590939918484),(1514,87421443252360),(1515,68725181423645),(1516,29318849481640505531203615),(1517,4612122919271846371357),(1518,14899929301),(1519,113260906021007),(1520,11806208974137992675345),(1521,8302025743298779676831),(1522,1044961022799618212),(1523,8302034753246746697888),(1524,118211795779732),(1525,113260906135695),(1526,2040009),(1527,1531292598487195668),(1528,17181909221),(1529,1153060604975915181),(1530,14430150854),(1531,17613853160286055090968586459025743899),(1532,16712007905),(1533,105565935476894),(1534,1044962122512515238),(1535,12617949317),(1536,2040033),(1537,123709756727494),(1538,14430027923),(1539,1531279404348022804),(1540,900799093062967305),(1541,16980582629),(1542,102762421323924269040902169),(1543,1153027619627049120),(1544,16711983305),(1545,136905171460325),(1546,13356122247),(1547,66497856833789775383339156),(1548,2576140873485644109582156943425570),(1549,16711999689),(1550,1035946125889519784),(1551,91819959591047),(1552,11363757328497979400212),(1553,1049465721200459954),(1554,77379886400854259230048413),(1555,9445786914167115235488),(1556,9445872500153832251552),(1557,9445746393866908729503),(1558,1153045214095073440),(1559,9445746390018416705693),(1560,9445746396066401747101),(1561,120960709206212),(1562,3481957),(1563,10738671749),(1564,16711999717),(1565,1031445275242807497),(1566,8707854109071897624645),(1567,1153027619291521184),(1568,75564874335441879278280861),(1569,103366240837765),(1570,1035937873579024425),(1571,1153060609606852796),(1572,9445872506202488479932),(1573,77380587377131808972079252),(1574,959382182505652377),(1575,968391031027835033),(1576,127008962560166),(1577,99135754491495030840434705),(1578,11946500231),(1579,15503605895),(1580,1130533264211607716),(1581,8191210148874247463057),(1582,62871559003799854343397511),(1583,9445795942809799827632),(1584,1031423832416747653),(1585,1482927),(1586,9335183033458511675554),(1587,122057536045215),(1588,8301827554674377588872),(1589,1053947878068994196),(1590,125906229502109),(1591,1040455222471213192),(1592,6494006103054195196039),(1593,633896030576466281221019943071),(1594,1139534415078768788),(1595,9335106449725394895010),(1596,1531292598487392285),(1597,1135011022027219100),(1598,1071984270167023814),(1599,12544240884268099248148),(1600,1697892797807722528),(1601,9298194926832661831741),(1602,1531276106215890964),(1603,77380587570812985120686244),(1604,9298185943824139460677),(1605,125355601207437),(1606,16711950537),(1607,6567833611745679736967),(1608,1126026915805282482),(1609,5192923326925279062997258722361504),(1610,564567155771003225575670390932),(1612,240188176051521727687804821529),(1613,1265562078530797588),(1614,27808430103891370167140360),(1616,257520848017045989605989679112),(1617,3394583733124747919368),(1618,77380587534779238151790760),(1621,8633945523490613641361),(1622,16846086342),(1623,12986944727639021322271),(1626,968373436022947987),(1627,968373436358566035),(1628,212945635287622766310694371332),(1633,12953469087),(1634,1116998822607650846),(1638,12987079838376621940768),(1640,106115690905630),(1642,12986944727088862855199),(1644,10330559504839942021139),(1645,3579091739247865233428),(1651,1153060607593251003),(1655,139101174407316),(1656,1026918033095172228),(1662,1139527817807634633),(1663,990909030104211589),(1664,9150589481488032718968),(1665,76473708644076886600966264),(1667,812120101569144593535388164121),(1669,62871559003799854209179781),(1670,435807185773826451725500874887),(1673,18858582120),(1676,208915598762076),(1677,12987070831176964505632),(1678,208924121587772),(1679,138553901154425),(1683,118211393142943),(1685,74961555258889419034435704),(1686,186923151433795),(1694,262470492148165809933201719312),(1696,262462633281657466569179283472),(1698,1711436584052072507),(1705,139101174407332),(1706,1482918)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2756100,get4 s2756100 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2756100 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x325e2a980390aa9 0x11b264fc61b08d9 0x34b2653c6910cf6 0xd141174ca98b1e) (w 0x183a658c36906c6 0x1c0c4d94cb38e8a 0x15362a68bd09977 0x265a5e8c12f082d)) (q (w 0x14b43074cbd8dfe 0x4dc21f855a997f 0x1cfc29986149983 0xe8c2cd8af4998f) (w 0x332e3b8809c9993 0x18aa667c4590c8d 0x179c5f34cd38cc2 0x335e056819a97cf))) (q (q (w 0xd4a66ec3a908f9 0x199423e4cdf822a 0x334a670c4190836 0x972669c4190482) (w 0xf0c39b4ce385ca 0x33a6106816099cb 0x1cca675c09302c5 0xea43844ced8786)) (q (w 0x1c43328ce119e7 0x33d621e855699c3 0x33de22e852d11f9 0x263a67cc6fd1345) (w 0x1cd267dc9a314c6 0x23f44834d058b82 0x317c29686b1120f 0x2cb620c8b2c9a13)))) (q (q (q (w 0x30d4596867f133d 0x194420c8545105e 0x6dc014815e9a1f 0x1db442c40298252) (w 0x158a68ac3551a23 0x65a68bc56109ee 0x1baa3d4c3530f52 0x13442ab4d218a56)) (q (w 0x1dcc2aa4d238aaa 0x349618d83fe8ee7 0x34a612086570c55 0x3452696c5b10ab5) (w 0x1a344a84d158482 0x119623285649a5f 0x1862698c44b0c71 0x8243094d338a4e))) (q (q (w 0x1064088854a9a6b 0x1aac358844c9a6f 0x34ee03681569a73 0x33f269fc07b0549) (w 0x4b454b4cfd8a6a 0x125a6a3c5351a87 0x117c54e4d498a2e 0x35360f386009a97)) (q (w 0x124a6a7c38f1549 0x1bbc2b04d5188c2 0x35662f48a6a9aaf 0xff26adc5210c21) (w 0x10f42ad4d5d83ca 0x47c65a4d5f8266 0x358629c8554996b 0x33d2310c6ab0c41))))) (q (q (q (q (w 0x1bbc3974d638a72 0x132426685531acb 0x35a622e864c9acf 0x35ae2dc82090c21) (w 0x1c426b6c121082d 0xc39c4d6f8cf6 0x35b60988d6c8007 0x2a326b8c73b14e1)) (q (w 0x29c0744d73825a 0x12326bbc52b1aeb 0x115c28b8681087a 0x1a4e14186929af3) (w 0x123a6bdc1f907f9 0x35f62b2807d09ea 0x35fe03d8087082d 0x30ca6c0c1331519))) (q (q (w 0xf4c1ba4d83887a 0x361e29d85609b0b 0x26ac6c4c6fb1365 0x2a7a6c6c7111b17) (w 0xa941b88373068e 0x268c4a882770546 0x363e4d386590cca 0x11f26c8c6f30c69)) (q (w 0x33ce20c841b19e6 0x35fc6c9c34906e1 0x19944d1895104ee 0x338c31a4d7f8cb2) (w 0x36563798ce38c72 0x5926b1c1211ac5 0x2dd44c54d9780fa 0x2dd610d81609317)))) (q (q (q (w 0x33e26ccc67f1b19 0x26ac6c68d9b8cd6 0x366c4d54d8d9b32 0x366e65d89969b33) (w 0x363a6cec6af0c79 0x1cfc53e4d7f9afe 0x367e13b8cf89b1f 0x214c6d0c8750e11)) (q (w 0x265a6d1c66119a6 0x17c26d2ccbb17d2 0x154c0e58da78ae2 0x15c028837302ca) (w 0x158c27b8da51ada 0x265c2f985350ac2 0x194c67d4da59976 0x293c6d04cfb8cbe))) (q (q (w 0x24c66989509b53 0x33cc43a898f10a6 0x2adc02d89630e12 0x3ec4d788eb02c6) (w 0x173c2a58ca90b22 0x264c20c8cfb1b52 0x1cd459588ea99a7 0x16042c889af0d42)) (q (w 0x214c2e78ca90c4e 0x10644d38929149e 0x25422e7cda11326 0x194c33089a304ee) (w 0xdbc18285cf1953 0x334c37786f71586 0x267c65d89971b4a 0x164447545cf9b1a)))))) (q (q (q (q (q (w 0x25440b18d0f0252 0x11b465384170916 0x158c27b864300ae 0xd244b187110ac2) (w 0xdcc1b78a2b0dee 0x72c27a85f0994f 0x365c535845f091e 0x3074140853b00fa)) (q (w 0xc141b5867914f6 0x163c4d746798e22 0x1a344a88d0f039e 0x173c4d5871119a7) (w 0x2dc45e88b229a1f 0xa5e13b8275052e 0x15945e8c1cb02c9 0x1d1c60a804f0f02))) (q (q (w 0x19cc182836b0502 0x19e46878963052e 0x329c2f9870f0e22 0x36342e789ab1326) (w 0x258a14bccbb132e 0xdc41a0871119a6 0x173c4d58993052e 0x30044cd42979b4a)) (q (w 0x2cb46974297852e 0x362a2e7c651133e 0x16cc2a94297852e 0x32ee13b83708cf3) (w 0x58a669c13306c9 0x2d82687c02f0072 0x17c2697c04f00a2 0x12143884d8d8952)))) (q (q (q (w 0x34bc65e4485980a 0x32f60b081651ada 0x1db402d8afb06b1 0x263c42c880b08fa) (w 0x194434585cf1322 0x9046d189ab0e22 0x106e30f84190836 0x33e22e7c68d0e21)) (q (w 0xc441fd4afb8cee 0x367c1b9829f07a6 0x1ff4429862b0476 0x1064384887f10ea) (w 0x295437a837099f3 0x263c4d1843f156a 0x33e432f8ca90ca6 0x25442e789ab15f6))) (q (q (w 0x106e14b89290836 0x106c4b1813318d5 0x106e4d3892912ea 0x5840b2807b1ad9) (w 0x2f6c4854653844e 0x4b44b18a8f11d6 0x228a494c1331ada 0x2340ed898f1046)) (q (w 0x58c0b0805b0126 0x158467d85c91252 0x266c37f89970a6a 0x10642e789ab0ca6) (w 0x2c7c18f89968ca7 0x23ac2cb81db0dfe 0x106c113899b0432 0x106c40089ab197a))))) (q (q (q (q (w 0x121c1118096863f 0x343c0b181611a5e 0x4cc6d189628837 0xa5c32989510836) (w 0x2a6a20dc5350ac6 0xe741d1896314e6 0x265a243c38f0a82 0x20044d586ff0836)) (q (w 0xc7e18f848712ea 0xc7c4cf8b871b31 0x4cc1a989628837 0x16c3b6816301f6) (w 0x263c3848cf310fe 0x263c6bf8297087a 0x2e1c4d58297087a 0x106c18f899f090e))) (q (q (w 0x165c287898a8837 0x88c4cd88eb1146 0x32f40ed82270432 0x26ac14b843d131e) (w 0x25d418f899f170e 0x19446bf441b8836 0x263c5c389ab0836 0xa5c18f899f087a)) (q (w 0x36240e789aa863f 0x113a18fc31f135e 0x2c1a20dcd0f170e 0x106c14b44878ce6) (w 0x12942f8441b863e 0x1a1429d81cb08a2 0x1c445598d9714d6 0x266c2428ca7082e)))) (q (q (q (w 0xa5c687831f1326 0x362c6cd841b191a 0x14fc0bd80f8852f 0xa5c67088c482f7) (w 0x3400b8840863f 0x210220bc9d50026 0x24b220dc11f025e 0x12162b2856108d2)) (q (w 0xd0e128834306c1 0x28da329c32114e9 0xec12e48238b1e 0x18dc451c63505c2) (w 0x1aac53e872f0dda 0x7fc58448eb8e76 0xf0c3a087369253 0xb0c59581bc925b))) (q (q (w 0x41408b8760837b 0x258e2c78b2e92a3 0x34009801710e1 0xe140c248d791ae) (w 0xba41bf82c2830b 0xdca4bac7330e5e 0x6140ea498b97be 0x266e1d38ae8932f)) (q (w 0x269e37683c30e61 0xf3a4eac5b114d1 0x27a1e7c2b7057a 0x176466d409f898e) (w 0x27961f489e494ab 0x24fe49f87011299 0x1e3e035831b0f1d 0x24fa539c5d90c01))))))) (q (q (q (q (q (q (w 0x4ec4d8493f85f2 0x24fc37d89469363 0x10ac315493f929a 0x25360ef83fc928f) (w 0x29d62ec81e119b5 0x1ac0ac4a8f8b22 0x2ba66978164956b 0x33d257dc6f706c9)) (q (w 0x186c0c84b098a6a 0x329e269844a97b7 0x181a654c58f0a91 0x14e41334cbd8a1e) (w 0xd0e1d6834284cf 0x338632484f908d5 0x1cca556caad16a5 0x13d430c4cf38b76))) (q (q (w 0x33ee25c85a099f3 0x2bce62f8af30c31 0x1d1c62fc68d0e19 0x2b662c78ad89a1f) (w 0x30aa6b6c3e906e5 0xec2254d7f8a66 0x1ac429386ea9b13 0x89429986169b17)) (q (w 0x366629a8c748c2f 0xdca6cdc3c31549 0x23126cfc165080a 0x231669b8297852e) (w 0x366a20dc1330835 0x132c6b34d378e82 0x22462d588909acf 0x8c2133c01504cd)))) (q (q (q (w 0x3c5b842318b32 0x5be0f4816e96e3 0x24d2683c6631a0d 0x1d0c59d493583da) (w 0x1e3e0fd878e9677 0x3422083c1f3020d 0x240a24d098e7e 0x14e41bd41418282)) (q (w 0xdee25c8778828b 0x27ea3bcc67f11d5 0x22ca475c65b0cc2 0x26b2048c95d0122) (w 0x354a6cdc95d00fe 0x16342514da38492 0x5c2734da58b06 0x302458a88c889cf))) (q (q (w 0x9161228354962b 0x17e135805f051d 0x9ae38a85af1521 0x1be2548c68d160d) (w 0x207c4324c098c3a 0x260c380898c903f 0x1cda6d4c67310cb 0x36a43864dab89a6)) (q (w 0x13446c44da98e76 0xd54688862a9b5b 0xec319844c9b5f 0x25dc03d84209b63) (w 0x25de11986f7005a 0x36ce37f87051415 0x1cda08dc9ff0235 0x124a4ffc6b3078e))))) (q (q (q (q (w 0x1c0a14db58cea 0x16242a24db7801e 0x36ee0978b4c9b73 0x334a6dec11f02c1) (w 0x26c25c7c133171e 0x1bec50d49b18682 0x171c2ac4a139426 0x36fe25384af083a)) (q (w 0x36fa6e0c6fb123d 0x25de119813312ee 0xa726e1c6fb13f1 0x1bfc4ee427184e2) (w 0xa9469f897693bb 0x9441dd83bd1362 0x101c14c816692ef 0x25dc049814482cf))) (q (q (w 0x4cc0b38251054a 0x194c13882c282cf 0x1dcc6df84b100f6 0xeec11b86f7068a) (w 0xd941dc83bd075a 0x9c64d8813306d2 0x4cc138829502c5 0x113403d8ad28533)) (q (w 0xd146918557083a 0x26c409983630dee 0xa6413882510466 0x59c14d81628963) (w 0x4cc13882990962 0x22740fb88de82cf 0x7840f5889a84e3 0x33e430941eb84e2)))) (q (q (q (w 0x149c2dc861484e3 0xa6e0fd89b88533 0x12c6093899d0289 0x300a4bbc0510ac9) (w 0x1474006499d88ba 0x12e430049b18a52 0x24fc5fb44b98c0a 0x2fde49f8c189373)) (q (w 0x1d3a134c93f04d1 0x24fc3a9474f927e 0x1d8649f87608ea7 0x1d723aac93f0ea9) (w 0x24fc3e7475d927e 0x1f4649f87d08f9f 0x1d623e5c93f0f95 0x24fc3b44759927e))) (q (q (w 0x300e49f8cb88ed3 0x29fa1d5c93f0755 0x24fc3f54a7f927e 0x306649f8d408fd7) (w 0x25423f6c93f0fd9 0x141453f493f927e 0x32e61ee8d5c92a3 0x33e608e81291359)) (q (w 0x1d823e6c7cd1075 0x40c0e181c5008a 0x71241dc113031a 0x5c4022c1c3008a) (w 0x20ec67d8105127e 0x128c3e387a7106e 0x180430284b909ca 0x21343f987af0d2e)))))) (q (q (q (q (q (w 0x19bc5ed41c38ff6 0x20ee3408afe906f 0x29fa5edc75d0f9d 0xdc218ccd3d0632) (w 0x9dc33d8a399472 0x304c4e7824112aa 0x2c1a67dca8d13a2 0x277c12089570cf6)) (q (w 0x33ec4f489e11826 0x1fec42686010b02 0x7b45a480fb07fa 0x17641ee87390d7e) (w 0x2f6267dc7010e06 0x11f44db4bd987ba 0xa8c229845d00b6 0x9dc33d880d0c9a))) (q (q (w 0x25543fb86250c46 0x8ec12083fd0576 0x274460989cf17b2 0xf7439c86bf151a) (w 0x2c7c2c080fb0e02 0xaee0f685d919f6 0x2d241208d6f12ad 0xaec4f08c1313be)) (q (w 0xf7439c86bf03da 0xaee38087030bb2 0x18042c08a8d13cd 0x275c1fe87fb109a) (w 0xf740f680fb0576 0x2d2c37d87030bb2 0x2d2a15dc3dd03da 0xabc1d546238222)))) (q (q (q (w 0x163c27281c30556 0x335430086050972 0xff45a587fb109a 0x188c14b87390d2e) (w 0xf740f685d90576 0x277c12089568387 0x271c28788b48557 0x70c1fb88968577)) (q (w 0x6d20e1c1ed07ba 0x2401b8033030e 0xb9416c86e487ef 0x1cc3a7876e8c4b) (w 0x1f3c3d084a080e7 0x21ca250c75d0eaa 0x27cc00b800d0026 0x1dbe3b084a28cf7))) (q (q (w 0x15823d0c21d0821 0x13446d549f38a7a 0x1cdc38a85c497b3 0xb414f4c138e62) (w 0x1bc43974cfb854a 0x78c0f788de9a7f 0x357637e8a0e9a83 0x4244784d6f8df6)) (q (w 0x89c30c4dab8222 0xbac17481b69b7f 0x37164bb815e85d7 0x371e242846d0ac9) (w 0xf3212cc2590c79 0x192a6e4c2b7057a 0x20626e5c27908d2 0x1b1a2e5c5d10b96))))) (q (q (q (q (w 0xe6c66f45d185ee 0x109e213876e8d8f 0x1dbe21f81310ab5 0xa4a3f1c7e310fd) (w 0x11a42b34cdf8482 0x286e3808a1a9b9b 0x18626e7c24106b1 0x19cc5044dd18452)) (q (w 0x1a7434d8ba11436 0x1ee234dca1b1412 0x1a6c509469d8fa2 0x1ee609081628d37) (w 0x3ce01c80f3083d 0x2e3a504cc810e11 0x14d433c4a138682 0x2e3e29a8c969437))) (q (q (w 0x2b0c2b04ba18b66 0xe441cc87d09903 0xfea6eacda51ba7 0x1c45874a5b94b6) (w 0x7fc1ff4dd783fe 0x2b0e56185669bb3 0x376e2b18b1702bd 0x2fd243bc8770e11)) (q (w 0x158a6eec28100ae 0x15c2364ddf80ae 0x378e1a784009bc3 0xd4a6f2c23b06b1) (w 0x11342a94b5796ae 0x37a608887649bcf 0x2e163138b8508f1 0x5926f5c12d02c1)))) (q (q (q (w 0x1542364ded80ea 0x37c62158c9c9bdf 0x2f6a6f9c111180d 0x10ac6dc4bdb8566) (w 0x37d63ae87ea9b73 0x8fe11f83170525 0x2f3a410c8210a25 0x1f525e7c5390692)) (q (w 0xc7403480610ea6 0x37e60778c029bef 0x1f3a6fdc58d0c0d 0x104a6fec3db07ae) (w 0xbc2ad4dff87d6 0x1d0c2dd8ce49c03 0x2f1609b8bc499cb 0x1c22701c2c706a1))) (q (q (w 0x10ac41649a19342 0x29fa702c853105b 0x38260b78e078a12 0x37aa705c503091d) (w 0x163c3ec4deb8432 0x2f361a48bcc9c1b 0x2cfa707c2011a49 0x45c3aa4e11949e)) (q (w 0x1cfc2dd8b7c9c27 0x1c8e352872296fb 0xa3c14982f104d9 0x354c01b813e84db) (w 0x1d0c652413f99de 0x285c4c24e15877a 0xe6c1ac4e178d2a 0xe843914e198482)))))))) (q (q (q (q (q (q (q (w 0x19d4296848c8e47 0xf161e28c949c37 0x325270ec07d109d 0x1baa64ac12b0776) (w 0x2ada70fc6ab0d02 0x325255bc9030256 0x1a6c6324c958432 0x388613f864a98cb)) (q (w 0xf941f482350585 0x388e34d836f06e2 0x2372712c8210901 0x1edc1364ab7956e) (w 0x16605e80589c4f 0x206253cc21b14f1 0x23da714c5990b12 0xd42715c9ed0b76))) (q (q (w 0xf643e54e2d872e 0x16ec46f4e2f87aa 0x8645a14e31923a 0x1a6c46e894f1206) (w 0xe3c6f28c869c67 0x29e26f2c6ab14fa 0x83c46f4a798b76 0x130626086a69c6b)) (q (w 0x18d271bc73f13f1 0x1ae412e4e398cd6 0x38e630d8e389c77 0xf9a161c69b0585) (w 0x1a6c44143e78d36 0x2cae34d8b2a9107 0x2dda1d9c69b0765 0x1a6c1df4b778d36)))) (q (q (q (w 0x309634d8c24877f 0x309a43cc69b10f1 0x1a6c54f4c278d36 0x31ce34d8c72953f) (w 0xed263bc69b18ed 0x1a6c63543b58d36 0x3634d800c98d7 0xb7a649c69b1925)) (q (w 0x1a6c65542df8d36 0x4e34d80129957 0x13b200bc69b002d 0x1a6c27544ed8d36) (w 0x207634d881c89d7 0x2d0a57ec69b15f9 0x1a6c2774b438d36 0x2d4634d8b5089df))) (q (q (w 0x25d259dc69b1675 0x1a6c32949758d36 0x6f634d81bc8ca7 0x139a4d8c69b1361) (w 0x2ddc1b444e78d36 0x38f63a58c268d37 0x220271fc3110815 0x1b2c1874881801a)) (q (w 0x21aa187c27d0652 0x390600680170026 0x220600b80131101 0x3676341824d1b39) (w 0x20a2721c3b10ca5 0x194a722c00d002e 0x391e20a840f07ca 0xec463b8653187d))))) (q (q (q (q (w 0x28401e4c3f9c8e 0xe441cc87ce807b 0x392e0fd889a9c93 0x393611b823306c9) (w 0x239c45c81151181 0x394608888d09c9f 0x2aee55d8e3511e9 0x38d6101820b1135)) (q (w 0x38d446f82171139 0xf1663683c49c6b 0x6c405281750585 0x29fa729cb2b036e) (w 0x86c4744e5587b2 0xfbc1614e57844e 0x390c6ff4e5987e2 0x181402d8e0a9bff))) (q (q (w 0x4c00c4e0b82b2 0x1cda721c00d002e 0x4d44384e5b85c2 0x32ea72ec8b90246) (w 0x4c7224e5f8692 0x39861f282c29c8b 0x32ea731c5911205 0x397c42d4e658682)) (q (w 0x8cc6a9894a9ccf 0x8546ff8e469297 0x194c1534dff8e86 0xd0e12883430d12) (w 0x109a329c3e91cc1 0x43c3b04427885a 0x146c30a442d8202 0x1d2c5a14e618e7e)))) (q (q (q (w 0x39645b282c29cd3 0x39ae28b86ce96cb 0x1042123c2cf048d 0x88473442cf903a) (w 0x309419083be9cd3 0x33843254c259c8e 0x23fc08588d899c3 0x240c08588dc9c8f)) (q (w 0x2e2c7118c6a8217 0x27945bb4b8b8682 0x39b6381885a93cb 0x283a737c74518bd) (w 0xd044f24e718e0a 0x33ce39e8cf293cb 0x2652739c6cb0c91 0x80465e4e758b52))) (q (q (w 0x39de2998618997b 0x17ac4ca4e798e7e 0x39f636686e69cf7 0x102a686c0771a19) (w 0x1ec4274e7f843a 0xecc1b44e81810e 0xe46534e838256 0x3432653c6390c6e)) (q (w 0x16e400b4d0d865a 0x23940ab4e858b52 0x34e069815691cb 0x34d2663c21f198d) (w 0x8846124d358b76 0x39d62dc8e74984b 0x3a1e35684390c79 0x11ba744c5710b89)))))) (q (q (q (q (q (w 0x3a2e249849709e6 0x2c6650b84251631 0x1b1a746cc15083d 0x3a3e59f8aa99552) (w 0x2dba748c39917ed 0x162453f4e938476 0x1d547174e958b32 0x3a661f883749d2f)) (q (w 0x1baa74dcde90f2d 0xa1c1fe4e9d8a46 0x3a7e5a78832850f 0x1d9a750c177035d) (w 0x166c45c4ea3873a 0x20cc3b68a2e9d4b 0x262263ccc79074e 0x16dc4ca4ea78e82))) (q (q (w 0x1acc1614ea98b4e 0xd1c73982c29d57 0x3ab672c83750dea 0x1acc757c6530819) (w 0x4544814eb18672 0x3ad618082de9d67 0x3ade120842b1555 0x2cfa5adc24116b5)) (q (w 0x1de259fc7e11062 0x314a75cc5490b02 0x19fc4fd4ebb8a1e 0x19cc7384ebd8ce6) (w 0x19ce39d87030e1a 0x2ad25b4c1fd16d1 0x10642134ebf83fa 0x109e36486e88833)))) (q (q (q (w 0x2a4a062c0c50585 0x164447f46738ce6 0x18d471d86389d83 0x110412d86389c77) (w 0x139c28b86ea8883 0x18d438a881d0872 0x311c31086ed0c6e 0x18f45004ec38d56)) (q (w 0x3b1e55088c69d8b 0x982764c65306d9 0x1a047614ecb806e 0x368e6d186529d87) (w 0xb3a70fc52d1c3d 0x164466d4ecd87ce 0x2e0e5c183589d9f 0x3b4637186cb18ed))) (q (q (w 0x1034310c6211039 0x2ca2769c2570ca6 0x145c2134b298872 0x3b562d78732884f) (w 0x281276bc6c90f05 0x1b141cf4ed98e06 0x5dc05789949db7 0x333a76ec1b1036e)) (q (w 0x195c3144ccf8d92 0x29ba76fcc350c53 0x7c447a4ee18636 0x1c542d787349dc7) (w 0x1a842298b849dcb 0x1ffc1614b858a06 0x3ba637687171dcf 0x3a7e2a481f11d3d))))) (q (q (q (q (w 0x18d431b8bd91b11 0x1aac39d8c470dda 0x39640ec4c478cfe 0x2e963358ba49dd7) (w 0xdf2776ce591105 0xfea1bec06b03f6 0x170c3974eef8fea 0x86c30c4ef18d6e)) (q (w 0xf361bf83cc9de7 0x2e5635c8e5b1729 0xfea72dc57b030d 0x1a047434ef595de) (w 0x362e39f8d8a9d0f 0x387a53cc73f14f1 0x19d46674e1f8e7e 0x3ac63a08eb0999f))) (q (q (w 0x3422635ce4d18d5 0x8146864d099c3e 0xf242dd8ca49a1b 0x1cdc38b8eaa9def) (w 0x3be65958eab8e66 0x3bee0fd806d02b1 0x1f7a77ec5bb1df1 0x1bc41ba4edf9dbe)) (q (w 0x39ee2f28e7a9dff 0x316e72c8c5b16c9 0x3c0629085150019 0x5525cbcb970c69) (w 0x5dc0eb4f0383e2 0x3c1e67c81609e0b 0x3c260fc81ff1171 0x239603581fb11c9)))) (q (q (q (w 0x23da785c05b0921 0x1aec0064f0d822a 0x120c264844a8d77 0x3c3e37a836e8907) (w 0x228e30d88a31749 0x339e1da8ce70585 0x4c00b800d0845 0x3c4e37687329e23)) (q (w 0x1d4278acec70f2d 0xc4c53f4f1780e2 0x1aac4518d8e9e33 0x14e454b48a38cd6) (w 0x1b2c3744d8f824a 0x3c7601b855a9e37 0x56278fc449176a 0x1c43328d139a26))) (q (q (w 0x3c8e0608c769e43 0xf0c77c83270821 0x3c9e1c887ea9e4b 0x3bb2794ccab01c9) (w 0x4dc0db4eed921a 0x30c0ec4f2b8142 0x16dc20b4f2d8bd6 0x19bc57f4f2f8b4e)) (q (w 0x13d40734f318c36 0x103c75a84149e67 0x16ac2de8994881f 0xc0618082c2882b) (w 0x2d2a75ac79f1775 0x3ac43754f3587ba 0x16f47214f378672 0x23c2721c5c10b56))))))) (q (q (q (q (q (q (w 0x113279cc5b30b76 0x4945df4f3b8992 0x3cf609289ac977f 0xe641ac82c70801) (w 0x3cfe18d8292858f 0x12cc00980170839 0x15627a0c4490886 0x3427580170842)) (q (w 0x3be2275c4b30026 0x26827a1c23504fa 0x37f46ec4f4583fe 0x3d26110840e9e8f) (w 0x3d223a9c7531c4d 0xa4a713c3c30e86 0x7ec69d4de39bc6 0xff41eb87ea9e93))) (q (q (w 0x1f146f14f4b8802 0x1e1c08c4de38ffa 0x394a08cc2970e9e 0xd1c5d84787840a) (w 0x3bfc1ba87330e5e 0x394e05e80e09763 0x3b327a6c6531105 0x1ccc39b87170d66)) (q (w 0x3d3e22686789d9b 0x248257ccaf906b1 0xe3c4904a5b94b6 0x1cb42038e7c9ea3) (w 0x364467a472d98ee 0x3646355843d0d02 0x3d4e2d585370aa5 0x562569c09315a5)))) (q (q (q (w 0x3d560388aa7954e 0x3b327abc20d15f9 0x1032766c5c1040e 0x9241b04f598672) (w 0x22cc03689c49eb7 0x3d7e004897c9ebb 0x3d8635982db0dcd 0x4c210813d0ab1)) (q (w 0x3d042598017001a 0xbc460c4f638d6e 0x2e0e5c181589ecb 0x33b27b3c39b0212) (w 0x2e3423f4ced8b82 0x34466888358971b 0x39f27b4c4fd0dcd 0xec61d88c77103a))) (q (q (w 0x97a73ec06b02a5 0xef41a08d531712 0x3db609983629ed7 0x198c121842f0c55) (w 0x18ae63b8eaa8487 0x3aae15b86531571 0x3d3e2d98c971e9d 0x6d27b7c5150c1d)) (q (w 0x9047b341c18382 0x1b3c3734f7183e2 0x3d8c6b286789ee7 0x10826b2c5b31e82) (w 0x3bc40098f638966 0x19e46c78bc50dde 0x19e62d98f411aca 0x339a6b2c22715f9))))) (q (q (q (q (w 0x1540ec49ff93fe 0x3b361e18ecc99cf 0x172e300850b0b95 0x165628585950c0d) (w 0x3cfa778c31307fd 0x19d42134f3f80de 0x3bc61ed8ef0884f 0x248a7bac3290585)) (q (w 0x1f342d048399072 0x19e0338bba8f9b 0xb0a7bbcd950aa5 0x2b4c4974f7985ce) (w 0xf7c39c4ad3846a 0x43407f876087bf 0x1a2421e84909ef7 0x368c3a08f589efb))) (q (q (w 0x132431a4da3877a 0x380c2004f59899a 0x283c32c89c89c07 0x3dfe0988d948cb3) (w 0x12327c0c03304b9 0x23727c1c49700a2 0xe6c4a64f858f56 0x145c291800c929b)) (q (w 0x3e26086875c9f0f 0xdd25d6c3e51759 0xaf44ff4f8b84fe 0x1cec75342bd8582) (w 0xc743ac87d29d4f 0xc3e18787869f1b 0x3e3e0fc82011135 0x222a30ac21f0c29)))) (q (q (q (w 0x3e46088888b8b1e 0xdca7c9c1ff1e41 0x1a2c2364f959bc2 0x274c6b988fa9f2f) (w 0x3e662c0858f0b2e 0x59408e8d2f0fe1 0x23ec72b8161186e 0x395e34a8a17074e)) (q (w 0x32041e985c90e71 0x190c7cb4c8186e6 0x15842b18ddf09ee 0x3e5e1b786f70e22) (w 0x14d43ad842b13a5 0x306c61189fd1382 0x19443808a071872 0x1a5c39c889310a6))) (q (q (w 0x3e5c1b583d30e22 0x1d6e3808a0686d7 0x17242b287110c86 0x3e644f8436b86d6) (w 0x28c468e87211cae 0xd044b68c811126 0x73c50a836b06e2 0x28421b5c6970d2a)) (q (w 0xdae1b586438df6 0x732184c3090dcd 0x214e1f581d91e46 0x34fc63b84070611) (w 0x2862184c6b10e6e 0x1b2463e4c238df6 0x1bec6008a1098fb 0x1a1c6ee4c819432)))))) (q (q (q (q (q (w 0x1c4463183711872 0x302c32146878682 0x256c65d875a8c87 0xd043218c0b8002) (w 0x302a321c8d513e2 0x3ec4454c0b8682 0x28443438b8b13a6 0x302c4a186950df6)) (q (w 0x278c4f88643142a 0x293c75c464391aa 0x1d1c5a846878f2e 0x246445888fb130a) (w 0x79c0fe81f303fe 0x1de450a4b519286 0x293c2a485810b1e 0x27f45a881590f2e))) (q (q (w 0x2fd44e981111d6e 0x25b42e7895b00e2 0x1a544454b519422 0x1a1c4fe488b8222) (w 0x256c0388eb702b2 0x274c08889c11522 0x274c4458a1512da 0x1a1e4b685c917ba)) (q (w 0x49420e84690eb5 0x14d45468c970aa6 0x165c2c089d311f6 0x250c34a8a371046) (w 0x1c042438a068eb7 0x121e343875b142a 0x32ac27d84f31349 0x2b9c02b8de10fe2)))) (q (q (q (w 0x330c1b98349068e 0x2464458898507d6 0x76c0f381fd03fe 0x250c4e08b51090e) (w 0x4440aa40579422 0x1c0460d8a06890f 0x190c6118a1100ae 0xdac46a8c8113e2)) (q (w 0x18921b5c9e31432 0xadc25285230d9e 0x38a42c581188c87 0x46614b87551032) (w 0x154a2c5c74513ed 0x272343c55b1efe 0x80430244c7898e 0x158c2f7846c8eb7))) (q (q (w 0xeb440e47f18ac2 0x208e607887918e6 0x21e63398d8713cd 0x169c39786d7160d) (w 0x169c30788790e2a 0x1bfc6c387dc8daf 0x1a6423f46d78dae 0x1d8234cc87d1022)) (q (w 0x1d8625181470292 0x253a43cc6ff0fb9 0x79444e488b8df6 0xf045a248b183f6) (w 0x1b5e2f186d691ab 0x2ae463b48fb8e86 0x2af44f349198806 0x19cc47d89eb0df6))))) (q (q (q (q (w 0x250e37d89e691f7 0x18aa4adcc3f1925 0x25b62d987431d56 0x317a4c2cabd1525) (w 0x1c144e849a58e86 0xef43a18ed293c7 0x27c638e894b1aa6 0x272c4fec9f3027d)) (q (w 0x3bdc70a85b30c12 0x1c744a589f112b6 0x275a4adc9850e86 0xa144be4a078bf6) (w 0xa045038a1b1892 0x388c1b882b70782 0x3c00487430e1e 0x35b43154a158692))) (q (q (w 0x3b1c3de828f04ca 0x23cc55cc6610212 0x2af40358e2713ce 0x22a44ef82ab0b66) (w 0x25a44e588cd12ae 0x256c4c28743142a 0x115c2af4a159676 0x1d0c3878a0695cf)) (q (w 0x2e8409e8c74968b 0x1ac55c4b518a6a 0x277c4f388f30556 0x25a446689571152) (w 0x16cc55e8e2716a2 0x1d0c59d8a15168a 0x12ca155c95b130a 0xf0c1108bd904e2)))) (q (q (q (w 0x24cc50d8b510b66 0x255e3a18015126e 0x39824b4c7dd13cd 0xbc41494a158bce) (w 0xbc61208071177a 0x26144ad89570555 0xf047c042ab91f6 0x1adc26e8737190e)) (q (w 0xf063a185210872 0x19e235bc5e71edd 0x19e629a85610bce 0x179c2b04ab993ce) (w 0x2af43ee8ab89817 0x2d143a188fb0cf2 0xaae4c2895b0556 0x2614155893712d9))) (q (q (w 0x1c744a58da28cf3 0x100c5ec80168fbb 0xd244f9836f0bce 0x255c6128c3f16a2) (w 0x1d0c33c8a1b0fba 0xaae155898511f6 0xaae1558abd140d 0xdbc07c83e50305)) (q (w 0x1cda33cc3490a7a 0x158c304841f0d76 0x378235dca3f0ac2 0x23ec35d85631816) (w 0x1cc235dc743187e 0x100c35d86ef1d62 0x32ec1b78e2306e2 0x37fc33c8c3f1506))))))))) (q (q (q (q (q (q (q (q (w 0x19e647d8743184a 0x1bdc48c84d90ac1 0x1d0c61f86790de2 0x19e637d878289b3) (w 0x189a35dc6fb116d 0x50426c46278856 0x15043a18c250fba 0x222c4a441418556)) (q (w 0x1b9a0a0cabd0282 0x26944a144d989f2 0x5060a0867313d6 0x1c3a48cc1ef154d) (w 0x19cc4b489438e86 0x7bc718840e9297 0x1d0c38e81db03c6 0x103e1f48c7707d6))) (q (q (w 0x18aa4abc7431df9 0x25ba4adc3e90e86 0xb945008d531d8e 0x179c573496d8d72) (w 0x18ec5a0896e930b 0x27142158a0113e2 0x1cc437686ef130a 0x3aa464e842512da)) (q (w 0x1e5c550895b0b02 0x1c3c4ab8e4702b2 0x252c1558743081e 0x1ac1f48c770ca6) (w 0x23fc0f78ca2881f 0x44403585810b76 0xb7c5af836c92af 0xb7e399840d0de2)))) (q (q (q (w 0x25ba48cc06b1231 0xb7c1c78919077a 0x1d0c71388ff1c8e 0xb7e20789430556) (w 0x27c47b58bf30819 0xb7c4ab896f077a 0x103c0a082ab0e86 0x3ada16fc9431166)) (q (w 0x2cec16f440f8222 0x5044ae89431292 0x23f421042df9286 0x115c4c28a6b13e6) (w 0x236248cc5e70a2a 0x25ca16fc94305be 0x20cc3b686fb118e 0x27f2463c8e70a9e))) (q (q (w 0x250e4a582ab0a82 0x231e46386fb1351 0x1bec4b04957816a 0x23724abc95712b7) (w 0x250c4ab896d8df6 0x252c0a082ab0bce 0x250e2dd858105be 0x46c00b813f118d)) (q (w 0x16ec4a18e4511ae 0x150447d85810b6e 0x231e0a082df0556 0x1bec4b98eb71391) (w 0xaac72782df1287 0x2d40a088c71c2a 0x50416f895b05be 0x2854552811a816b))))) (q (q (q (q (w 0x2d41e1822111f6 0x250c3a1894b118e 0x385416f82ab12b6 0x22024a1c141118e) (w 0x136c50a88d70222 0x8844a180fb036e 0x385405a83c319ca 0x50415588fb118e)) (q (w 0x228c6b740b59296 0x50405a89f105be 0x220637d897289b7 0x7bc48f8f2d116d) (w 0x1c43cf815903ba 0x240c4e487831066 0x2d3a0f7c6fb0a92 0x247c419807103ba))) (q (q (w 0x1bec2a489031392 0x256c0f783eb1147 0x16dc2c082df11f6 0x27c426d85bb1c9e) (w 0x7be1558141016a 0x7bc4ad82151145 0x16042dd8e4f12da 0x50405a89f109b6)) (q (w 0xf0205ac2ab05be 0x28fc33c41ef8b6e 0x23ec4f881ef0783 0xb7c05a894b0282) (w 0x3ec67788e683df 0x25cc7638a0489b7 0x1ac0ac86fb0f2e 0x16dc70a895b0d76)))) (q (q (q (w 0x8840f784db0782 0x50447d81db0452 0xb7c155894b016a 0xf062f38a9483df) (w 0x1d0c0f78c290cf2 0xb7c4a580b511f6 0x10742778e1a83df 0x4c00b800d1c82)) (q (w 0x30a4290830885bf 0x22f405a87430b6e 0x3454314430983de 0x19d439888d30d42) (w 0x136e45e82410e5a 0x230426d868111a1 0x16ec377813f1c9e 0x26141e0891913e6))) (q (q (w 0x235c2f386b70a2a 0x7bc45e88bf0612 0x15040a0894b016a 0x359447d87430556) (w 0x1bcc32740b5921a 0x4c236413f8abe 0x107450d414189e6 0x105c00980170966)) (q (w 0x36fa0f7c5291362 0x1a0422842ab8a4e 0x1c43dd4309892a 0x158c2bb85f08783) (w 0x7c2a744db8aca 0x21443cf810f02b2 0x18f228ac849149e 0x29122bbc43d0d12)))))) (q (q (q (q (q (w 0x1bdc691464f874e 0x1aee0fb8a328cf3 0x3e2396c3151a79 0x35fa3a1c53d0692) (w 0x1d3437548a38426 0x72c5c38780917f 0x1e2413a8c1f080a 0xdc4515870f0836)) (q (w 0x24cc4e58b8b0682 0xe6c0e1441b9766 0x220c1868a388f13 0x70a186c2b704fa) (w 0x1dfc14948c1873a 0x278a3bfc31b00de 0x143c58948c785f2 0x239e0e789d891af))) (q (q (w 0x30dc0b28d2f1081 0xc6c443899a9083 0x82c10188a711e2 0x70c488884103b6) (w 0x25ec4ed8b71073a 0x1c3c38887470d16 0x2734473896712aa 0x272c20d82f91802)) (q (w 0x2f8220dc5cf118e 0xe741a9484183f6 0x27947ad8652918f 0x192a473ca2b0682) (w 0x117447dc2350472 0x19fc6714933926e 0x252e3558ba49287 0x8e411a801119c1)))) (q (q (q (w 0x255637d885a8023 0x24ca2efc8430bbd 0x8cc31b48438cea 0x2d9c2b149578472) (w 0x356a4b3c53517ba 0x41470949a58b72 0x27962858a7e93c7 0x159418584fb03a9)) (q (w 0x8e4119883a8617 0x2ee05d899a9077 0x20e649183bd1071 0x248e11c823317c9) (w 0x17f24f8c69f1bf9 0x3b1c6d045478a8e 0x24ce499894093fb 0x1862503c4cb0c25))) (q (q (w 0x184a50acbd90342 0x2a9e2f18a958b4a 0x8de119823719a5 0xb2255ac1fb1569) (w 0xfac1ba42c98b6a 0x14be2978be29573 0x305a573cb9b180d 0xbae175863b05c2)) (q (w 0x2c4e3a585331ba1 0x218259dc1310aad 0x394a5a0c11f025e 0x28c43944b4580f2) (w 0x36c42ab4b518fea 0x2f825afc3691a46 0x7a42004b678402 0x14a43c14b9b8636))))) (q (q (q (q (w 0x163c5104bb38a3a 0x1c443458b5e97b3 0x39c25afcf6d0dee 0x2f964f58be185f2) (w 0xd6c5ce803b189e 0x1eac2e78b8716be 0x287a1adc97313b6 0x253c5c547ab8b9e)) (q (w 0x164c3034b5f86be 0x118c63e4bf38a16 0x13c02980e2981f 0x322c3c78371116e) (w 0x19fc36e86df131a 0x3ec51583d31002 0x1c3c388836310b6 0x258446e834117fe))) (q (q (w 0xd6c3d58b5f150e 0xd6e4ed8a1f12e6 0x98236fc8011319 0x3d9a3d5c03b0c66) (w 0x10f41304b5f83e2 0x2f7427b878297ff 0x240c2d685bf0ac6 0x1c436f853516be)) (q (w 0x306e07d8354982f 0x2884611c39d1109 0x30965af89030b82 0x27244b0823b182d) (w 0x305e50f88dd17da 0x8ec36f85811849 0x2fb44e4896100e2 0x181a612ca1f11ba)))) (q (q (q (w 0x3fc0a587550b96 0x7fc0ac81571776 0x1e5c4248801131a 0x286460b89eb184a) (w 0x258403885811366 0x27e446e8bed1392 0x2dc20a5ca1f1802 0x325c5ff45cb8cda)) (q (w 0x3b2c2ad466d8aa6 0x3c72342c7ab0d0a 0x10f46ca47ab8076 0x98433686851777) (w 0x9945db466d8f56 0x22dc1ba88410636 0x6dc0c382050392 0x2d7c1ce8903036a))) (q (q (w 0x15443858747131a 0x258437b85390a6e 0xe745c1418791ba 0x292c4c641c983fe) (w 0x61c2aa80fb0392 0x1de433f8a211eee 0xb8417189c900e2 0x98412e866d0572)) (q (w 0xd3411d814b0f56 0x30044fc88dd12c2 0x14d45f2414b943e 0x61e098803b0aae) (w 0x9820e4cbbb19e9 0x1c441a681870cfe 0x15462f68d86830f 0x19b62878a5716cd))))))) (q (q (q (q (q (q (w 0x52a342cf87092d 0x155a0a5ca1f030e 0x61e29a803b006e 0x287c1ad85cf0295) (w 0xd1c161414b93b6 0x1bfc4f5435b9c46 0x16944c287828ef3 0x35ba4eac53513aa)) (q (w 0x372c4b04a4b850a 0x194432c86650c36 0x21a46b74a579392 0x2584129885a96bf) (w 0x94e4e4866514ae 0x9dc161838706e9 0x9343ff83491796 0x94c332861b12c2))) (q (q (w 0x19444a789c90cb2 0x52c4ed87091496 0x7cc25f8e0a94af 0x8ec1aa8f84897f) (w 0x2ede4ed8b0901f6 0x240c42d845f097d 0x306c4b98139024e 0x21345db89d513f2)) (q (w 0x21fc43e879f0eda 0x360c21e823b14ae 0x276c584803701f6 0xa4c1f38e3e897f) (w 0x7c43e2891f131a 0x3c8443f81db03ba 0x52c11d894f14ae 0x94c25f89c900e2)))) (q (q (q (w 0x49c1af89611206 0x276c12882570272 0x9460a584bf01f6 0x9444b987e314ad) (w 0x94607d823b11ba 0x48442d853516bd 0x52c4ed803704a2 0x15c427b8f4084a3)) (q (w 0x94e29a84850ac6 0x155c2aa803b1ade 0x9444ed8535129e 0x11c0ab42518296) (w 0x16b4006435f80c2 0x169400644bf8b7e 0x23724eac7ab0b62 0x157413080011426))) (q (q (w 0x61c4ed825112c2 0x302c4ea4a1393b6 0x179c23249d58a6a 0x1694093878310b6) (w 0x9842a985570b62 0x216a4eac53513aa 0x98429a812716be 0x284c4fc89d50076)) (q (w 0x295e4ed82510296 0x3b42d28a3f09cd 0xec52b85551a46 0x14d450989f913aa) (w 0x3b2273c25113b6 0x275601d85351496 0x11a442d80f51975 0x275401d85350ac6))))) (q (q (q (q (w 0x52c12884e71ade 0x16c469949d593b6 0x16f468b87829427 0x16f629a8f530aa6) (w 0x135c26582d9117d 0x15c43c182630b62 0xdc2b08d171cca 0x19dc29a85570aa6)) (q (w 0x399a16cc7070b7a 0xb6419c886919f6 0x14d46b7867704ee 0x52c12884e713aa) (w 0x424610425193b6 0x135e29c892485b3 0x52e0a582510ef1 0x9460d78381036d))) (q (q (w 0xe061d181f50801 0x361a273c2411b5d 0x146c65945bd8bc6 0x21fc3b688c68f07) (w 0x231e2f68f40917f 0x2cea492c45d1c35 0x4b448149d5887e 0x295e2d685549497)) (q (w 0xde01b80f5083d 0x25ba584c1e91a49 0x1ad474e48819102 0x129425685c692df) (w 0x13bc22b800c9677 0xf061e0860489df 0x335a5dbc4431a59 0x57a5ddc4a90b72)))) (q (q (q (w 0xf7457a4bff8252 0x305e380896a9817 0x39da60dc3a31815 0x14ac49d4c21844a) (w 0x30a6003813c984b 0x1b3a585c1e51615 0x251a61cc6e1064e 0x2fd262fcc350476)) (q (w 0xefc2084c7388d2 0x30e661c86ea8823 0xe2437c857d0e35 0xc9c63b86208713) (w 0x188628485fc864f 0x1be207cc34b01f1 0x31d607a85610af2 0x31d42aa82530aad))) (q (q (w 0x38e2129c61b0a6a 0x321e7a08c818d5a 0x1d52129c00904a5 0x75a030c06900c2) (w 0x31dc7614c93840e 0x1b443994ca38e82 0x64437787338e6a 0xf7439c41918de6)) (q (w 0x1d041934cb38bb2 0x2d8e0448b62864f 0x137266bc4a51b19 0x1e82056c43b015a) (w 0x19ac607443b867a 0x303e03a8e528f43 0x11e4240804308a9 0x316e1028c5a8087)))))) (q (q (q (q (q (w 0x17f62ea85050bf9 0x338603f845b1ef9 0x158a671c1311c01 0x305a672c53500a2) (w 0x5fc28c4c1785f2 0x14662ec8d4c82ff 0x15fa614c00f1851 0x3a822bfc55301e6)) (q (w 0x7f469d4cfb8b5a 0x347605e80e49a2b 0xc9465583bf16d9 0x2db622483e0864b) (w 0x21224e1c5051385 0x4a45dd4cab9c22 0x112a5ddc21b0012 0xc02692c03509aa))) (q (q (w 0x2c5a180c37f05b6 0x122e68b85630916 0x1c22292c5251689 0x52474b4b178cca) (w 0x10040ab8317028e 0x268443f87fd0f3e 0x2d1633281e5162e 0x34b60a381490ea9)) (q (w 0x1d661ec83d50eb1 0x12762d1849d0b3d 0x2baa230c4611c41 0xdfc1b1453f8a7e) (w 0xdfe07b8a2b0682 0xdfc37c83871455 0xb0a1bfc3410c36 0x5430d827d173e)))) (q (q (q (w 0xd9a1bfcd5506fe 0x167e12b863705d2 0x168e50f870313cd 0x96c2208ca718c1) (w 0x3186736886095d7 0x252a699c6ff13d1 0x25544d64d3b8466 0x354e37f89ac9a9b)) (q (w 0x118420e4d5b90c2 0x167c31c8039194e 0xdfc1a0861b04ae 0x9fc60a864a8073) (w 0xdfc63083410c36 0x95e1a0861b15d6 0x4a008c83b0021 0x1be429b8f41168e))) (q (q (w 0x19142358375070e 0x1ffc5cf82c30682 0x1b2412b80110c36 0x9fc12d8d5a870f) (w 0x18e45da841c88d7 0x1b44386846a8b3f 0xe1c325827f0b3e 0x95c008861b06fe)) (q (w 0x9fc2cf822f0c6a 0xdfc30d83870c96 0x167a1c3c2570022 0x191c13f841f04b6) (w 0x441bf861b0c92 0x1c346a9401184ae 0x10f443086350da2 0x441c384610882))))) (q (q (q (q (w 0x461bf861b04ae 0x1bec4d64257850a 0x3b5c368870d04ff 0x12bc31a8647070f) (w 0x96c117841f094e 0x8be30d837f0b3e 0x1c43328cdd162d 0x118414f882888c3)) (q (w 0x360438688bd1292 0x1b4436a8453084a 0x24bc31c8649124e 0xb044ab88fb1a76) (w 0x8bc0058233046a 0x4429a86f906fe 0x8be12b861b0682 0x3212bc4691c41))) (q (q (w 0x11ae20e84470d92 0x18d412d84a7070d 0xb0c580846b0c72 0x191c47d827d0072) (w 0x8bc1bf83410c96 0xe1e30d801104ae 0x111c0068b011dcd 0xe420f825b0c72)) (q (w 0x95c117837f0682 0x441c384630c36 0x8cc4918d308073 0xe1c22e80390016) (w 0x186c0088257045e 0x2ddc5b9400b8cd6 0x79446f40118ca6 0x8be7a086348073)))) (q (q (q (w 0x30a212dcbd711fd 0x14dc2ab85530b5a 0xe1e1a38a9e86ff 0x36d21c0c31b0701) (w 0x29fa235c41f083a 0xff439482f30976 0x64e0c98d450802 0x1aac71c8dad1295)) (q (w 0x1aac34086368b3f 0x250211cc2390466 0x14cc30a46458dfa 0x18142c289508c2b) (w 0x158a324c4b90c02 0x1b465418cbb08da 0x59236ac5bd1361 0x16c44ca470d841e))) (q (q (w 0x16cc79747298b4a 0x131e16b84c69053 0xda45ec5e917b9 0xd2c0bf40378466) (w 0x23ee2dd8cc682ff 0x14ba491c66b18f9 0xfa4008452f8426 0x249e3a08ec28023)) (q (w 0x3b32315c7410c55 0x197c588492f8e82 0x7be28e81ee9283 0x324a4a8cb5f10f1) (w 0x1a5c34e495787d6 0x1a767268b8a8d2f 0x208a1d8c7410761 0x12cc16f48238e96)))))))) (q (q (q (q (q (q (q (w 0x12ce32b84e685bf 0xdf2192c21d0649 0xc6c472437d8636 0x23963a08f3689cf) (w 0x27f24d8c7411e49 0xac439649fd8cc2 0x1cb668b8dda8563 0xc62336c2010cd9)) (q (w 0x1c45a242b18562 0x1df6088877c8633 0x29da0c9cd190325 0x4444b84a77824a) (w 0x5f45d6497191b6 0x32020bec719077e 0xd240bd4aeb8872 0x2c062128f0a82f7))) (q (q (w 0xb7a280c51b0a01 0x24943d0899d0872 0x10842b14b118c7e 0x15ac3924b45883e) (w 0x2d1e2858dfa8ad7 0x172e3888c110b95 0x14925afc12f06d1 0x1cfc6244525814e)) (q (w 0x2e2e0928d6096e7 0x30aa5cfc67f17f1 0x7ba503c5e9140e 0x87c2dd86191862) (w 0x16ec10f8e7883df 0x2ed637d8a0e975b 0x179c3084c159416 0x19cc4f04c498a3a)))) (q (q (q (w 0x39046b38a1498c3 0x286c5ee8a8d0bce 0x318439e86d70b76 0x183c0a0855e942b) (w 0x1ac472085e70d6e 0x1ade67987370dde 0x318436b85bb0342 0x149c7204c7d8e7a)) (q (w 0x16ec63e861904e2 0x9c6630873d0dae 0x17a43058b710335 0x133c290872f1aae) (w 0x1cf436b85bb099a 0x3af41208ee08337 0x283c1ee868d12b2 0x76c1048111122e))) (q (q (w 0x16ec779861911a6 0x1cf43858bad115e 0x25ac1e18983071e 0x133e50a89d10792) (w 0x3904290c5e70f05 0x1b5c2dd84cf0336 0x1adc1388c610e7a 0x31842dd873d0dae)) (q (w 0x179c51d419b982a 0x133e5958d0484e3 0x2a5235bc2031e09 0x1c0451045e58bca) (w 0x25ae3318cde8f07 0x241a50ac08917fd 0x280a51dc48d09a2 0x162c3874a95881e))))) (q (q (q (q (w 0x30ea5d6c5f30b17 0x213a60ac5370b4a 0x387263ec12f023e 0xc6c5874c818112) (w 0x20403a884e9927 0x28746c08d32994f 0x58265dc9f7175a 0x2f744f44cc78266)) (q (w 0x287466386090dfe 0x32ee65d89f7175a 0x3202247cf87091d 0x4cc0b18ceb04ce) (w 0x25c2b8897684cf 0x313c29a802f0ee6 0x86452f89e91b02 0x331c65d85f30446))) (q (q (w 0x58a65dc13302c6 0x12c609984b11d02 0x99c2588cbb18d5 0x47c74642678266) (w 0x60a258c341025e 0x173c50e4cbb8af6 0x1bcc2b145cf8f16 0x213e016884e998f)) (q (w 0x151c644c67f1911 0x25dc15d85910b92 0x31f403a8c811202 0x5840b280fb0256) (w 0x1c446de8bad13ee 0x297c4f4878b143a 0x2bea2a3c26713b2 0x15844bb853d109e)))) (q (q (q (w 0xaec6448806909f 0x19445d689f703b6 0x172402d89c70e22 0x27a42a3815b109e) (w 0x201e13389d914be 0x2041a285cb1739 0x27a40ad8807194e 0x28742a385cf14be)) (q (w 0x21243bd860082b7 0x27dc5018c7f149e 0x82c33f89c7175a 0x2eb44fb859103b6) (w 0x1bc6448ca08b97 0x16442e588b50576 0x58c07d812b1202 0x151c0ed85cf12be))) (q (q (w 0x1c443288bad13ee 0x56c4e3826713b2 0x2874388868b143a 0x2b9c0ac415b8f16) (w 0x16242cc882084cf 0x99e03882668577 0x289a2a3c27715a1 0x2d4420045cb80e2)) (q (w 0x173e18b83a10d4a 0x1a9639288771111 0x38ba047c223011d 0x78c3f648078fda) (w 0x213e222855a8fdb 0x30ba43bc3351ee9 0xb457f495f8412 0x1c8a4bbc6f31b2a)))))) (q (q (q (q (q (w 0x1c8e1d08317110e 0x2f0a443cc1712e5 0x221c4404973814a 0x221e2f385649103) (w 0xbc12c4a2788c6 0x55c0a4842c95a3 0x128c40c806102b2 0x33545a389c319b2)) (q (w 0x2d360948b4c96a3 0xb3a5a8c1e716a1 0x14c462e42cf8e82 0x13ec6f74b9d867a) (w 0xd1408f83629787 0xd8e53e8ca4868b 0x2b0260bc6531455 0x2ddc4404ac18e7e))) (q (q (w 0xe6c52e8352985f 0xef44404a5d822a 0x31f62c889d898bb 0x46a563c73f158d) (w 0x277a640c5ef0bda 0x16b45e94c899db2 0x29c6408c8897a7 0xd2c0d58c409903)) (q (w 0xb0c41a8719159a 0x30c06080bd0236 0x28405380a5127a 0x320410281d91902) (w 0x6ae17d86968237 0x24f40528e590235 0xd2e11d82ec8237 0x13721f6c3ed077d)))) (q (q (q (w 0x27a38cc52b0d62 0x8616a818f0042 0x334a04fc5b1109d 0x32ac303418f8682) (w 0x1c3c2028a2a85ab 0x24f609b8a40906b 0x2b62520ccab0bfd 0x1c044df4acd8222)) (q (w 0x1a8476f82d895b3 0x320638089e09883 0x32263758e6b0dc5 0x29c43a387071501) (w 0x2ec16c4a818e8e 0x116e22d848c8177 0x33aa650ccb117d1 0x13fc0e94ca5823e))) (q (q (w 0x19d46b74ca783ae 0x19d422e88fc99a7 0x337e2968d6f19bb 0x234a675c6fd11f1) (w 0x1bfc3f44cf38dfa 0x3416199896e8fd3 0x386a66fccdf10f1 0x4443f1445988b2)) (q (w 0x346637f88f28fc7 0xdca613cc271101 0x10742464d31809e 0x16f42778013002e) (w 0x1bf44994d3b9232 0x24ce2ae852d1a76 0x351660285bd09dd 0x354e2de8a3f0025))))) (q (q (q (q (w 0x19d46abc6fd10d5 0x354c2968d3b1a8a 0x24cc33a86449a77 0x24ce66f88791a76) (w 0x19162ae88430c89 0xfa440e86b51ee5 0x34ee25283e50ca6 0x1bdc20e804f06e9)) (q (w 0x298c492818b180a 0x34143298d6f08ba 0x1914296874b19a6 0x178466f893310f2) (w 0x3bb4199840a8c8b 0xef41b1492587d6 0x7021b1c7410fba 0x15f41c585591ebe))) (q (q (w 0x1a9a0dac1b50dde 0x70625d8511103e 0xa021c5c15b11b5 0x9545af43bd8352) (w 0x163c2cb88f08977 0xef61de8b448a23 0x2ddc3298adf1add 0x8d61dc8341046a)) (q (w 0xee411a894f1d91 0x12ec1de42358682 0x315c4b0800111ba 0x1bfc6b788791cca) (w 0x441f486530682 0x27e46aa8a2b129e 0x1bec32285e1046a 0x19d469d42359102)))) (q (q (q (w 0x200a2bec52312de 0x1bac28b85f117ba 0x20742be83eb19a6 0x1bfc398871507ca) (w 0x1f763a086530d66 0x98400684271add 0x304c57e81a705da 0x328c39887150fba)) (q (w 0xf9440e857d07d2 0x1d0432986b30e6e 0x293c0888548884f 0xd3432284268afb) (w 0x8b2213c5e1046a 0x24c244864b134e 0x3224298854704ee 0x109c3478c3f11ca))) (q (q (w 0x1914329881d0d66 0xfac1f287410bc2 0xfa44458c7707d2 0x1034199888287cb) (w 0x109e1f28d6f0e82 0x1ffc13e86f506e9 0xf942f08d6f0cea 0xf96445842718ee)) (q (w 0x3d2a213c391145d 0x232a2a3cef11c92 0x1cf436b47318836 0x111e223800c8fbb) (w 0x266240fcbab1bb1 0x14a430c48838482 0x3aec6f188129117 0x1f42472c06f0402))))))) (q (q (q (q (q (q (w 0xf7477a43a18742 0x17a436a86109267 0x253e2f48d348dab 0x2a324b7c21702c1) (w 0x103c47b49998b82 0x296458648ef91de 0x444049a78bb2 0xe441eb8a5a8003)) (q (w 0x444536884094b3 0x16e42d4800c94b7 0x29b61ee877e8b53 0x2b7e4e4840f11b9) (w 0x285c2c086a115e5 0x1db43fa888d0e4a 0x2bce1ce852d1542 0x172a5afc1e51e69))) (q (q (w 0x23044884b778bb2 0x170c20b4bab93b6 0xd7c3a944178b5e 0x322625f8c96987f) (w 0x328e36484630c99 0x216a35ec2e90d79 0x108203cc08500f2 0x2160af8b4d00ea)) (q (w 0x213a644cc8901d9 0x2202427c00d097e 0x1f644054ca19942 0x295e29b8a568fb3) (w 0x269a105c20b181d 0x3c0447e49a783da 0x303e0068f6291fb 0x33fc09d87ab15f5)))) (q (q (q (w 0x38416e80b28f57 0x87c44540b381ce 0xb760098c0e81c3 0x1802445c7fd1bb1) (w 0x1b1400147a58f4a 0x2d2a607c50515f7 0x1e5c77d4cd38722 0x17a44ef4cdf8222)) (q (w 0x1c044e449df922a 0x2b843274cff937e 0x7c4725464f874e 0x34d638089829a0b) (w 0x2fbc52f4d3b85f2 0x16e40704a5f8ce6 0x16ac2bf855481c3 0xeec440457f8e2a))) (q (q (w 0x4541d3854c8777 0x256438089608a9b 0x3d042a9495985f2 0x261629a898492c3) (w 0x2fbe10e833d1ae9 0x220253bc5bf14ed 0x256c4ae4b899712 0x115c693495992b2)) (q (w 0x349e33a8d6892b7 0x3a26a9c4571af9 0x33ec2754d5b8a56 0x2841f08b6d088a) (w 0x64a275c205097e 0x10f434341938ad6 0xb2616488808ad7 0x2b1a09cc1391101))))) (q (q (q (q (w 0x163c61146878a4e 0x4ae0958880958f 0x27a515ca2b1101 0x1d0446a4c238262) (w 0x7c408482c691ab 0x29c49d8b2a99f7 0x95612a88809ac3 0x2202124c2491101)) (q (w 0xd94440436186c2 0x28a6514888086cb 0x22021d6c3ad1101 0x4cc44043b98772) (w 0xd9e1b388808267 0x4f21b4c3691101 0x4d4440413d869a 0x50e1a68142826b))) (q (q (w 0x2202091c1231101 0x49c440411f823e 0x4be0978880824f 0x220209dc13b1101) (w 0xd04440424f849e 0xf461a683d08683 0x9721aec35d1101 0xd34130425d869a)) (q (w 0x98e1a6826284c3 0x22021e4c3c91101 0x2b3c44043c7878e 0x2dae5b58880959f) (w 0x22021d9c3b31101 0x310c4404b239646 0x313662688809887 0x2202627cc4f1101)))) (q (q (q (w 0x31ac44043b5876a 0x318e631888098d7 0x220263dc34d18f5 0x32dc4404cc5998a) (w 0x312e6258880996f 0x2202677ccef1101 0x1f244404a9b9536 0x5160a288808f93)) (q (w 0x22025d1cba31101 0x1e044404a439486 0x357e6af88808f03 0x2202636cc6d1101) (w 0x2a2c4404cb19962 0x32d665a88809517 0x36521e7c34d079d 0x1e344404d65869a))) (q (q (w 0x359e6c088808f1b 0x2202135c26b1101 0x36f4440416782ce 0x35b66dd88809ad3) (w 0x37226bac34d1b6d 0x2adc4404d7d869a 0x31966328880956f 0x22025becb7d1101)) (q (w 0x1a744404c95992a 0xd0e1a188808d3b 0x22026bfc34d1c9d 0x1a6c4404d819cba) (w 0x2a1654288808d37 0x22026c6ce3d1101 0x3a0c44043c5878a 0x368e1a68e3a9b2b)))))) (q (q (q (q (q (w 0x2202220c4411101 0xd345d84dad9eda 0xf361a683cc9763 0x220215ec2bd1101) (w 0x239c44049ff93fe 0x208e411888091cf 0x15a4a1c34d1285 0x8dc4404057869a)) (q (w 0x9461a68250846f 0x220226bc4d71101 0x2c4404a87950e 0x4600888808017) (w 0xdfa4b8c34d12e1 0xd34614437f869a 0x35566aa88809853 0x25da0adc15b1101))) (q (q (w 0x12c44404977869a 0x63e0c788808963 0x220241ac8351101 0x2d04440438b8716) (w 0x12ee25d88809683 0x22021b1c3631101 0xd144404c17982e 0x7261a681c8868b)) (q (w 0x2202652cca51101 0xd342b547ab8f56 0x7e00f854a869b 0x15ae4eb82f913a1) (w 0xf2440cd7502c1 0x8f41ac403d8252 0x36be0ee8f20847b 0x60a6d8c22111fd)))) (q (q (q (w 0x14d44b04db58aea 0x190632089c492c3 0x26221d0c3950741 0x180c4cd4db798ba) (w 0x330479e46038b2e 0x29a629a8a689b77 0x287c48d8b5f11b1 0x545348d449b7b)) (q (w 0x29a64868b44802b 0x2e3c42d8c8d04fd 0x5600a85351566 0x261439486fd05bd) (w 0x542d285b1191a 0x169c2db84ee802b 0xb7e104829884ff 0x2dcc5d08d391435))) (q (q (w 0x8946b64729802a 0x2dce64a88fe930b 0x28aa5c7c5810b36 0x239a64ac9490022) (w 0x251a473c95d1292 0x198c03880dd81ba 0x251c11d8360928f 0x35541328e230772)) (q (w 0x239c64a8a010682 0x41e2ec810691cf 0x287405a8a8f13e9 0x166c53a4947943e) (w 0x27d41138d8c94eb 0x287c4a4894714ea 0x8ec02d80dc928f 0x8640958d9502ba))))) (q (q (q (q (w 0x2524631894711fe 0x198c46c8d5504ca 0x8640b040dd9402 0x29ce0f08a72928f) (w 0x29cc4fa822702c1 0x2cbc424894711fe 0x3ec677838b171e 0x2804215828301ba)) (q (w 0x239c46c8a1f192a 0x26b408f869a81bb 0x3744ae8a830492 0x318c7118c2f0976) (w 0xd044a488e711b2 0x14a40548f2881bb 0x3343688995012e 0x89c2de81651a2e))) (q (q (w 0xae415b853d1292 0x12ee4d683491c46 0x33e447f81e11d9d 0x27d42ec816101f6) (w 0x11c450f81b90976 0x367471c8c1c8da3 0x153c63f84251402 0x28744248a4f0d66)) (q (w 0x45459e85910bfe 0x86445988ff0a1e 0x176436881db0446 0x388c50f84bb13ea) (w 0x11c44d6853d0692 0x176452044bb8372 0x76c50f85910a1e 0x86447f82231166)))) (q (q (q (w 0x2ba42ffc22713ea 0x2cf450f44bb8976 0x17fc61b84ba8da3 0x186225dca9313ce) (w 0x3c622ffcc2d1d52 0x21241ff802519aa 0x960f687f51016 0x10e435686810c69)) (q (w 0x251e03e815e91cf 0x2576094811d094d 0x19224c3c2f9130d 0xbe44b446498d3e) (w 0x1a124f0c70113c2 0xbe464046858d02 0x314a53ac9e71483 0x1f66287842b0fb2))) (q (q (w 0x27aa4f0c9e113d5 0x8544114a8394ea 0x2a3e0968cf49047 0x358c41d8b6312a5) (w 0xd36340834c92a7 0x2cf6265851705b9 0x2e3e6b1853712a6 0xd3260ec3a70ec9)) (q (w 0x13cc16e434d971e 0x1a245298493099a 0x2d8c29b86f3087a 0xd344a98d631076) (w 0xd3459e8d5e869b 0xd366b1853712a6 0x107a266c66f1aa1 0x19be24b848d00fa)))))))))) (q (q (q (q (q (w 0x108c24980931285 0x358c41d841f135a 0xd344ea843d189a 0x36cc54149438d02) (w 0x1334249845f1822 0x10f4340894300fa 0x124c22f87e89287 0x250c340807d099a)) (q (w 0x24c6d144cd887a 0x12bc21184930b8e 0x132c29684cd083e 0x30ec4ea86810cde) (w 0x358c1a68c4d151e 0x8ba1a6c43d1076 0x8be2e38f110d56 0x23cc4f48add1199))) (q (q (w 0x22cc2e986ba899b 0x29c450f8a1d11fe 0xdc22e9c5310db2 0x15de2e98577052a) (w 0x2a0c2bb8a7b13e9 0x1be430d87e90a5a 0x4f404a80f50aca 0x16ac2b98cf50056)) (q (w 0x145c11785370ae2 0x1234265852d0a62 0x1a041a6843d0926 0x33d401b8c908997) (w 0x2bac2e385370ae6 0xde59d846f1e62 0x15de1a68add19e5 0x10f467e8f53045d)))) (q (q (q (w 0x347c2d5cd790d02 0x17cc22e8ceb0aee 0x1aac71c87e88aef 0x10f437f8577099a) (w 0x2772266c4cb069a 0xdc26545778b66 0x1fa201bc4cd0aee 0x305421e880308b2)) (q (w 0xde01b85b10dfe 0x22c015897719e9 0x1bf44f74459887a 0x133401b801508ba) (w 0x8ec05d40378996 0x16ac2b885c71d0e 0x287447f89f5002a 0x16ac5ee8c1111b2))) (q (q (w 0x2ee01b834d002a 0xde05d80370b45 0x2cec355873b0dc1 0x11bc24484f9191a) (w 0x2ec01b82f91d16 0xde340843d0996 0x1fc47389650b8d 0x33d46c881c90de6)) (q (w 0xdc0038c2906fe 0xde340834d087a 0x1bcc29c8f1f0279 0x10f401b85530ab6) (w 0x4a01bc681069a 0x1084473807f1a92 0x2e2c37985371aca 0x10f441d8553178a))))) (q (q (q (q (w 0x338205dc0370d02 0xb746b284210a2e 0x1a0421e883b0a72 0x4c28b845a8393) (w 0x19346ab89ac86ff 0x1b6404a829514e2 0x2bfc31a85310da6 0x107c2118493091a)) (q (w 0x20ec0e48cf5024a 0x16fc2d6837f069a 0x10f434080370176 0x25422c8684812b) (w 0x10f401b80bb0b5a 0x110425540378d02 0x295c37982dd06fe 0x20ec09c8aed19ea))) (q (q (w 0x10f401b84d70d02 0x154c296822e812b 0x129c2558421091a 0x135c340883b083e) (w 0x2ee04a843d006e 0x7261bf85231f05 0x8be22086f31485 0x8bc21e81c90175)) (q (w 0x3a3205dc681006e 0x20ec340822f0dea 0x72621e803709ae 0x7546a081eb1155) (w 0x2e4475f41eb83b6 0x23644fa88b303d6 0x124c02687e91b36 0x186c2b087110392)))) (q (q (w 0x3ec60a8095069a 0x15d42b8858119ea 0x14c428185370aa6 0x8bc05d84af1f06) (w 0x1a0401b84d71076 0xd7437c4095887a 0x154c2b9809515fe 0xdc05d853719ea)) (q (w 0x1d6a01bc681087a 0xb3450b40958a1e 0x24c205dc39d0802 0xea400241c98b7e) (w 0x28bc1e440058e12 0x1eb871e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8412152194057900466201),(1,38387453493361538668937248),(2,36573843402999164714557457),(5,15504023604),(6,119860593524869),(8,1031430430359044148),(9,119860593524871),(10,123709488275657),(11,119860593524883),(12,702641815212294172),(15,1531270603892400133),(16,1207024627612819469),(18,2550151908118542627573097806970986694574772724819879600159),(19,128450877253388956818538501),(20,8117414157133615931525),(24,66800826099900788803485832),(27,15369674953),(28,5829873724570430832665),(30,59243416400322270162124933),(33,6653437518339196800118881595760708),(34,86441664369572614550798343),(43,532374667869707735173251375129),(44,7305658338148032249991),(47,89464348038143194538647559),(48,14647043593583743614985),(51,10330415394599735599109),(57,178283314408939000453610389508),(60,905303799182205054),(66,522459663977790121340132540561),(71,110513871855761),(72,9150490359409638965264),(74,12986944728737325260817),(79,1013427027905249413),(86,71334740861516989435453573),(89,515044717463179285298995593348),(90,16980385985),(92,9150553446643297149048),(93,114859759342582636816474144),(98,6862963503626974257287),(101,549707644132965457774102315142),(105,257515709381282286892631638024),(107,8781690634858913194150),(110,74960521799798150146719775),(112,1153045213423575185),(118,8412674679794329354372),(119,1531274456545304595),(121,7342691439533838475398),(124,945858736420978835),(126,1040449725315408017),(131,4685909890617405841433),(133,702645113209921557),(140,20771337599837721755763337266649415684),(141,8412431456273702166628),(143,84122639949876),(145,86321663205428),(147,117107988783156),(149,86321931657268),(151,84122639835188),(153,117108257234996),(154,86321663090740),(156,117108525670452),(157,117107988668468),(158,5756068780064155664437),(159,8781690632659889864870),(160,8486484173537817460935),(161,7822122130718134927413),(162,1026937826451808308),(165,11073994836),(168,99135754491495030974652441),(173,138548733771828),(179,8265100717856723771444),(180,8560329699926614810760),(183,1441187618040832017),(189,120407060545683),(190,8080543201828881580189),(191,968376734893375635),(192,837758051981418645),(194,981889732597473426),(195,118211795525765),(197,1040449725382860936),(199,117108995465268),(200,626467786099326739774585774268),(201,517282369375194297971451155817807286337568),(202,1040453574143418569),(205,1139537164662710374),(212,127008023060627),(213,4095636594410358407207),(218,2799066147986894791331911815439690567355891852),(222,76473265944715673285705885),(223,990910129816895557),(224,32946918298147842523758608),(225,4685909879624235917343),(228,64382863906313925882445969),(230,9445602264933595340945),(231,2072825),(245,11364333864025194143769),(247,77380587521265688409940052),(261,7674561691126296838279),(280,1878069770868924493),(282,106110992842804),(283,117108928356404),(284,139103590490275),(286,11363464594522804396052),(287,89464348029149190027550728),(289,1603336997580382213),(290,1387164214124249093),(291,10773348932546904498180),(292,95119098552372),(295,92919806599220),(296,5111711971772292256281481385705525),(297,69823915677937124003561619),(298,95118829854772),(299,1044962122311327879),(300,8707908163811694452869),(301,9150287690829337894965),(302,774711505958502453),(303,1026915284316102788),(304,1026913085091250229),(305,1026915284114505781),(307,30528513220547232219209748),(308,2150190453584585897409895756611588),(309,1153060607525888052),(310,732949363142068955020605325318),(312,1153045214430683343),(319,76472860120872193237770402),(320,1035923583082487942),(322,127008023158985),(323,19647332235236435579535368),(331,548888),(332,9445746397714998100125),(333,11806208974138261053457),(341,9445746396615486742681),(342,1117012568382709880),(344,17614096561584327188257083269163991089),(345,1711436584655921197),(346,11806488233050628382752),(349,2535563672762438451610998977085456),(350,1153060607593242676),(351,138555311251631),(353,102266259734690),(355,96725429056282854917668884),(356,1013428127953821748),(359,76471679389625042964070560),(361,53198639737299335484866695),(362,29319845709414272392757277),(364,11363757328497979400217),(367,9445746397714998091933),(373,567044850418962585529831628948),(376,732891939054826197901163962393),(380,2040039),(383,4464580475937112850464),(384,105016045478050),(388,524949448326798111737784631428),(389,67103315809226976193020038),(390,15571148975),(391,626467483461782226927344582801),(396,20106723552424035064771149813984206852),(399,66525352976425),(402,544751954487240799467821211788),(403,1139536612759576738),(416,1466420),(417,69218419633342799179481140),(418,103364361871412),(421,8707709976289488240677),(429,106114550431906),(431,10330505465492771381255),(432,103366039732276),(433,139102986444852),(434,97867541938228),(435,846774597487591476),(436,103365100077108),(437,876630),(443,1860056472475123774),(444,12885893184),(445,229253879308365),(446,31434469571377318393446417),(448,11806479192864413949969),(451,105015374389413),(452,1135031365005623451),(453,138546787024920),(454,9335169515514481582200),(457,10921224649951181832200),(463,38387453479834795660148768),(464,15089999660526313381934),(469,519972560299795235629690440237428496515116),(470,106115557187636),(472,76473265890690621108625570),(473,851275997957562420),(474,1139514621251829812),(476,106115557072948),(477,106115556941876),(478,532374971835372787531068260484),(479,869298643609600157),(480,240188780329932554224498057238),(482,66497303408946816979468340),(483,139100905906228),(484,139100905775156),(486,7084410015748688412725),(487,1135012671898640437),(488,9298010295745312423989),(495,14093884489946221633567),(496,990910129817288852),(497,12987476218915907665952),(498,139101173915720),(499,869299742987010207),(502,7121303503895436451997),(507,544759510679549850211432243333),(519,3726625148993387438105),(520,633883637795466583818462560413),(522,9335169515514951745656),(523,9335047913376740253780),(524,262470492295739760873408970758),(525,136903425990740),(526,887298196832829572),(528,950348591616016516),(531,11363577191111498047513),(534,15089819494548301324294),(538,11806479192865621934111),(541,9445602264933595324561),(547,1031444175261311109),(549,954875284611965060),(550,1026932878649892996),(551,1026937276696404100),(552,1026937276964839556),(554,12027736550504854511622),(560,4464440867097980248089),(562,122060220784775),(565,69822882403525879189782660),(566,1035941177416278150),(577,954878033323925636),(578,1040453574143000708),(579,10330559516384881221654),(581,1049465171444646025),(583,8043685748527271575685),(589,106114751381520),(590,12839492374438441811996),(592,1753254225954763819422961832527388271059811970501207703556),(593,15053020595190753755202),(595,923326993851793540),(597,932334193106534532),(599,986377388634980484),(600,896305396557455412),(601,3800484180133484503060),(604,1585320401457225760),(605,614076595801589187452196003871),(607,995412629462950021),(608,1639370194458026028),(610,141295700901952),(611,1207024624592855044),(615,76473782525628771802038429),(620,9445795929614452318384),(621,1008924527857025182),(627,2398355975300804952081),(629,4361245489508903837087314719416453),(630,68916815457832183499653268),(631,8043748802220925706402),(640,8781663611061588770958),(648,954848891298914397),(650,13023815693936053395461),(652,12987079838376688607257),(656,1121520017039089871),(658,61964864567030738534408327),(663,8302025743298309906577),(671,1017935026518900883),(675,1000352270494106844472881258528),(678,4612100396326914007069),(680,14698602655),(693,116556286443604),(695,27808430103891370167156744),(702,1878051627853062169),(703,626464763342024317485643481222),(707,299484210213223333887750577621363996172296),(709,138555176222816),(714,12986944719391476154397),(719,9335092958719869878472),(721,16644751480),(724,1013431426018943109),(734,15101288663),(741,240188780772654411993527296020),(743,37782658519626953905217568),(744,1648378493358686257),(751,2150173131189928875084353894891550),(752,13422764104),(754,9445746396066267529375),(765,14228070484),(766,12987079838376689000521),(767,633901773822803814731207671928),(769,37782510954689810357551133),(774,1139548160517742812),(778,9445746397716004708497),(779,1153045214564393105),(782,15436906723),(784,12986944728738600443921),(785,25692072022796618007052313),(786,1071984268623061157),(787,13134568226422340100169),(788,13134568225872583925796),(789,1139531664957227170),(790,176477790969924),(800,693321382779867144933582512148),(801,8560325190828959309989),(802,123708011126856),(804,36998185298977635240150162691437845901240288247840),(807,563000534513197081),(809,106115691282594),(812,1035937873914699881),(822,29319845655362830996938769),(825,2072663),(828,117111747141780),(829,1008926177124515936),(835,139103322226893),(841,9150634525732254580777),(843,4095636594410358423596),(844,933473892937211103989964808200),(845,7121226928957875716148),(846,1212468),(847,122408425186410819356295234),(850,563016480854868028),(851,1639370194458083372),(852,1639378441399271468),(859,8191340761509711290521),(861,4612122919271846354961),(862,1135037413527748797),(867,1387155418836803613),(871,131407076245678),(872,74958013042610721375117341),(874,68010194889077214766309509),(875,1153060607929049303),(877,119688342092277903713206338),(879,16711139392),(902,123705729687688),(908,9335043405928150999180),(909,138555311210682),(913,4612140917726900461600),(915,38388006895682649101434911),(916,1139534415213011132),(918,69521167673658756302053524),(920,136903425425432),(921,1139548160719028412),(929,118207835963539),(932,16711950529),(935,1751936540138848260),(936,30527332484806378459922440),(937,49183545467200383874201322732220628996),(938,1787965337157812228),(939,563000535318700052),(940,14352044306644888551455),(942,1823994134176776196),(943,3318039),(944,2150158270771006118226982751887364),(945,9924825742699498405954),(946,229252201357332),(947,4612140932572992053308),(948,1769972931565568044),(949,3514653),(950,3547445),(951,990909029500002437),(953,76170591758968490734878868),(955,3350797),(956,14362329209),(957,1134993975838253151),(958,1878047778421514265),(959,2109551357672841624852033526038545),(960,1026926279432323124),(961,16912449639),(962,3547409),(963,626464157218677831915835392145),(964,4685909879623765975069),(965,16912449657),(966,968391031362986036),(967,2398355975300804935697),(968,1153060608666992819),(969,3350807),(972,3449113),(974,3514649),(975,3547417),(976,127008962699471),(977,15301664868),(978,38387453493361539474243616),(979,3350811),(980,27807507699133690547486740),(981,120960574332980),(982,3547421),(983,3383583),(984,3547423),(985,3252517),(986,269902968788186869195566759980),(988,117108257218696),(989,1589788262325731336),(991,3449129),(992,3481897),(994,3547433),(995,14352044320389790793794),(996,1139547608680996916),(997,1783483730447679532),(998,2515281262251981731506388558430236),(999,1819512527466643500),(1000,1842030525603495980),(1003,31435465893739874790965256),(1004,257522057127387094765193732113),(1005,7046949003121733664788),(1006,1139547610023682263),(1009,1697903792319922201),(1010,12987070831177568526368),(1011,122060220711059),(1013,14905446628855839596585),(1014,983009019136208714960233242641),(1015,136354877923448),(1016,8486470663288422391942),(1022,3547457),(1023,127558852821167),(1024,2040001),(1026,1153027620096835759),(1027,381133864946563473257242248670869387993113),(1030,3449161),(1031,3481929),(1032,3514697),(1034,14942340130748496445506),(1035,3136252754899148898312),(1036,14610298737421724516418),(1037,3252585),(1038,106115355779234),(1039,240180014953544966570481205268),(1040,262472305868950137102397882384),(1041,1013416029903380532),(1043,3318109),(1044,1139534415615606868),(1045,229254349103124),(1046,13134536690777708732457),(1048,3514709),(1050,136902150987828),(1051,1071983720276877513),(1052,139101174259764),(1054,29319919473846178935898120),(1056,11806208974137992618001),(1057,127007083225174),(1058,5030552625516973389041000359534712),(1059,8560329703775375245478),(1062,3514721),(1063,8043739796118229385349),(1065,633901772863428978569955762321),(1066,3449189),(1067,37782658488106155097006109),(1069,80273342496894),(1072,963850593599782998),(1074,15436611648),(1076,127008023134343),(1077,1035908187637710950),(1079,1044947826981871749),(1080,684627416702812184),(1081,1008886589873487968),(1083,102266460979345),(1084,1753209),(1085,10330559509787811454981),(1088,7822140148965404893237),(1089,15385071003414905135145),(1090,229256563753020),(1091,123709488226502),(1093,15975317252734615683097),(1095,29319845709414273399390228),(1096,1153060607526346952),(1103,127008492937417),(1105,1153045214094680209),(1112,711647910324084761),(1118,123709488275615),(1119,1697925783357923348),(1120,4686035998006323879967),(1122,186922681524277),(1123,69219231389185426411004063),(1130,139102986444973),(1131,257520848090801439051752808456),(1136,968389382498754719),(1137,70126110207819738898301060),(1138,17281931519695260432695030251784413201),(1141,1035953266741813289),(1142,107598382910851808959569961),(1143,564561109960881122918252380185),(1149,1139534415682314385),(1150,8560302679977648242821),(1154,711649014467035166),(1155,70126110207823587592184006),(1158,163),(1164,8560302678328783478946),(1168,1387164214594281513),(1169,127008962633926),(1170,1040437629412442271),(1171,9335083936125573103778),(1172,711652310518341665),(1173,1040455222470844551),(1174,1139540462862344349),(1175,9335011874131408052381),(1176,66498484090639526938181777),(1177,38385793119739176460476436),(1178,4685968444011913281567),(1181,7674633752569565028492),(1182,959382182841000069),(1183,15089819494550180372486),(1184,99136381775375726545518600),(1186,1026930674324283433),(1187,905311496300560519),(1189,139103724937380),(1190,11806208975238309601309),(1191,9445872500154502996125),(1192,14093967481),(1194,80273342496889),(1195,999905230819926170),(1196,1376296),(1197,118211393167519),(1198,7563894739682481840262),(1199,9445746390018416697501),(1200,8449599697538193727694),(1201,1878069770600489028),(1203,1035946126091026566),(1204,16644751446),(1205,89464237222577361335427080),(1206,10201538584),(1207,86321931649169),(1208,9297843628468399939605),(1209,7674624745370176069774),(1210,77380587633858430155210914),(1212,127005539819679),(1214,1067478469435760772),(1218,1013394038529761332),(1219,16711860310),(1221,113262449524879),(1224,1878056573977665577),(1226,1117012568181407864),(1227,549711270947254738864305225870),(1228,1139528917520195732),(1229,1711436584387518493),(1230,1040455223679312073),(1232,4464580475937247166496),(1234,8302034745000006516893),(1235,4685909887870908629023),(1236,1026930674659663941),(1238,1116972980930379896),(1240,76472675527316920062967965),(1242,1026930674659958889),(1244,2150128559605231334346751075393563),(1249,12986944720490987782175),(1262,123159664599136),(1263,8412728730129971986462),(1264,1753174),(1265,14647097636781151133702),(1266,17614238560735380225243086713983975468),(1272,2576128492272046993798201755557932),(1273,14899929235),(1278,544991083806138388),(1279,9445872497402972487732),(1283,9445746393866707402911),(1284,4464580475937247068192),(1289,1153045213960839328),(1290,905311496569036933),(1293,1139534415213011140),(1297,5132068674705623946038599567777845),(1298,138555311210687),(1299,127008694264015),(1300,95118292983860),(1301,1556532),(1302,6383316631413488566420),(1303,1387155418501259289),(1304,3416445),(1305,4612122919271846379549),(1306,4612172460519766851664),(1307,4612172460519766851616),(1308,130857454854310),(1309,70126110248358183530209478),(1310,3383679),(1311,123709488226505),(1312,136903559995478),(1314,1387141674135953433),(1315,1387144422915022873),(1316,106113543643272),(1317,959350843269693468),(1318,2555846082063747991168796903096350),(1319,3416405),(1320,12986944728737324933137),(1322,38386973855492673059938324),(1324,38387121307833780555612201),(1325,210469453936931386624741416977),(1326,25692072022792769380810781),(1327,1531271707766267924),(1328,229251731456020),(1329,127008023134409),(1330,12986944728738130567197),(1331,123709488251039),(1332,118207298977924),(1333,122060220735623),(1334,21103603984443212250100241678670749713),(1335,160950945671151468505186172948),(1337,12987079838376688607261),(1338,117656267980886),(1339,959379434061930643),(1340,1139534414273028249),(1342,1153060608197492924),(1343,262470492037476332793191841836),(1344,16711688264),(1345,14362280022),(1346,103364630306868),(1347,117110606028852),(1348,7933005284632488460420),(1349,9445872513898734166068),(1350,120960709206164),(1352,16980582569),(1353,2031703),(1354,623990693146725068796143673369),(1355,1139527817807241364),(1356,9150310226421875671070),(1357,12617678900),(1358,1044947826982305928),(1359,105015844151461),(1360,3416373),(1361,1153060607593390268),(1362,1153060606586618013),(1363,9445746396066402181280),(1364,1535774206540029981),(1365,382843355278901268),(1366,1607840598483181641),(1367,3800484189480675475476),(1368,1044941227764777096),(1369,118211594494087),(1370,10330469437794794242065),(1371,1139479978447175704),(1372,106114818818207),(1373,725163659088871452),(1374,16980582625),(1375,123709488152735),(1376,9335124485567065891024),(1377,122060220711078),(1378,7010483411371183726734),(1379,15385147560759206092853),(1380,131407076188334),(1381,8781695137908314874032),(1382,4612122914324513988633),(1383,869281050014056500),(1384,8707908163810150654085),(1385,869287647755051080),(1386,9445872482559699689625),(1387,66498779337604652276875317),(1388,126457260007496),(1389,563003283292266516),(1390,563003283292266521),(1391,60451899358438950529572905),(1392,169882935853116),(1393,4612100382582011887636),(1394,37782658519624205663019028),(1395,1265567026333163540),(1396,118208238657671),(1397,127008962617545),(1399,176475643224084),(1400,905311496300560529),(1401,765124324091123016781538009141),(1402,4612100385331395133472),(1403,1153060609606852828),(1404,1337602078234935316),(1405,314466089897960461844319952928),(1406,139101174251680),(1408,8560226109437931724809),(1409,1044947826982289544),(1410,1044952225297277064),(1411,16980582632),(1412,11806208975237504294929),(1413,11806488200064138469401),(1414,11806488217657465503775),(1415,257511175503540295367743766536),(1416,1040457423105220809),(1417,123709823656081),(1418,900803498021822473),(1419,206716306792489),(1420,940904556003774102237438550069),(1421,208923115102268),(1422,959382182504931349),(1423,4612122919274463854624),(1424,4612122918174146920480),(1425,11007066164),(1426,12581147876616525348872),(1427,1139531116677685405),(1428,9335097462319832735945),(1429,1139514621251829917),(1430,13134550210372281212969),(1431,229254349103172),(1432,1044962122310688903),(1433,1044961021390258340),(1434,124259512541371),(1435,9445777926760882086064),(1436,89464348029142593159110694),(1439,1391665616876118045),(1440,7895895596213285339188),(1441,1153027618351874205),(1442,968362990125498500),(1443,12986944723789791436832),(1444,2398355985748044578848),(1445,2398355985748044546068),(1446,720662262310903941),(1447,1950076232515354632),(1448,7140101458947501073167453675315225),(1449,1531279404817883209),(1450,4612100396326712680473),(1451,414377898989232148),(1452,4612122914324849532953),(1453,3726656680787848798228),(1454,1153027620096680081),(1455,38385793119739175319576596),(1456,14430027942),(1457,7785431311701242953865),(1458,67101803230257777208451229),(1459,11806353092076122742801),(1460,10330613552982870114321),(1461,12617809972),(1462,8449599695888791535749),(1463,1387155418031357977),(1464,126458267238547),(1465,5030602148861569677250186906599452),(1466,123705595469972),(1467,2576106207839370768051042945015828),(1468,87421443252359),(1469,141303955308668),(1470,9335065901383682261044),(1471,1261083214357930004),(1472,1139538264443338916),(1473,18135842811238431282331656),(1474,71636566447463096423882820),(1475,2040037),(1476,103366039478324),(1477,120960574529683),(1478,257515709381291294091886379016),(1481,29319845686869884097691656),(1482,77380587552798587014054061),(1483,102767402575407293557022740),(1484,864776896871931929),(1485,11806208974137992667153),(1486,7416460400330923974791),(1487,16711983329),(1488,1139534415213011077),(1489,12953313332),(1490,129757876101284),(1491,154487558414356),(1492,2629913),(1493,64078898173705923850674229),(1494,138555177050236),(1495,1535784654316535844),(1496,633901772789637514069055602741),(1497,1013429776952729726),(1498,15436030054),(1499,1031448024021835924),(1500,10330505466592283009046),(1501,8301958157964865118341),(1502,89464237222577360865640456),(1503,66498779238544706425299091),(1504,62870636653085369849487502),(1505,126457260597391),(1507,169335864131637),(1508,89464237222577360865640473),(1509,137454121820307),(1510,945843343459516563),(1511,117108659953811),(1512,1004407730935636104),(1513,66196547783641049131622548),(1514,87421443252360),(1515,68725181423645),(1516,1134976381840236629),(1517,517249969057446105599272303691146228449284),(1518,14899929301),(1519,113260906021007),(1520,16711139415),(1521,8302025743298779676831),(1522,16711860350),(1523,8302025743298712887456),(1524,118211795779732),(1525,113260906135695),(1526,2040009),(1527,7674768878700193783944),(1528,17181909221),(1529,12987070831176427577376),(1530,14430150854),(1531,314470321470415540720478142508),(1532,16712007905),(1533,105565935476894),(1534,1044962122512515238),(1535,720662262310830213),(1536,2040033),(1537,25994340227052891329839108),(1538,14430027923),(1539,1531279404348022804),(1540,1126026365982359730),(1541,38388006873149807557607455),(1542,102762421323924269040902169),(1543,314466089897955954946157699104),(1545,633901773380077451713015414940),(1547,106114416132148),(1548,32038895664264827462058000),(1549,38388006873149805678551069),(1550,1878069767647240212),(1551,91819959591047),(1552,1153045214430175377),(1553,1013427027905290373),(1554,7563953288127307718796),(1555,1153027618351874100),(1556,702645114753835061),(1557,9445746393866908729503),(1558,1153045214095073440),(1559,869298643609600052),(1560,9445746396066401747101),(1561,120960709206212),(1562,3481957),(1563,10738671749),(1564,77379960363500629437038785),(1566,8707854109071897624645),(1567,221519073579203887520513756599410993112634187405393924),(1568,4807240592208833571637136569114649),(1569,103363288014900),(1570,1035937873579024425),(1571,9335174023512558469308),(1572,8302025743298712567953),(1573,77380587377121363477299252),(1575,968391031027605556),(1576,127008962560166),(1578,11946500231),(1579,15503605895),(1580,1130533264211607716),(1581,8191129076934062088337),(1582,139101174472756),(1583,15680475613773018341449),(1584,139103657705574),(1585,1433652),(1586,1139548705978073140),(1587,122057536045215),(1588,8301827554674377588872),(1589,12886114356),(1590,125905692500020),(1591,1040455222471213192),(1592,6494006103054195196039),(1593,127008023158919),(1594,8338914727846705537171),(1595,1139516821281816738),(1596,562996686222499865),(1597,1135011021691519029),(1598,9298113844446847803421),(1599,12544240884268099248148),(1601,9298194926832661831741),(1602,1531276106215890964),(1603,8523427206229543993549),(1604,68916630976878448095764628),(1605,125355601207437),(1606,16711950537),(1607,6567833611745679736967),(1609,257511175503508768520681955336),(1610,1117018614622257204),(1611,120960574963845),(1612,240188176051521727687804821529),(1613,1265562078530797588),(1614,27808430103891370167140360),(1615,8449631216137508806790),(1616,7933059321779763331124),(1617,1044962121573064870),(1618,905316444102877236),(1619,932349587209052314),(1620,1531292599292960788),(1621,1589824000480419869),(1622,16846086342),(1623,12986944727639021322271),(1624,887312490618208308),(1625,14093884489946423107615),(1626,968358592548855860),(1627,968361341596360756),(1628,11806488200064943775769),(1629,1004404982089482395),(1630,12986944727637813633041),(1631,1153045214564942025),(1632,990909029500035205),(1633,12953469087),(1634,1116998818513453086),(1635,15235473606),(1636,4612068860134003310621),(1637,14315015698960621871108),(1638,12987079838376621940768),(1639,127008761307337),(1640,106115690905630),(1641,2398355985198288732180),(1642,12986944727088862855199),(1643,123160269267102),(1644,10330559504839942021139),(1645,3579091739247865233428),(1646,1040449725382860933),(1647,125731421515212475276140561),(1649,990909026278645893),(1650,118211795296391),(1651,8191250689517231005831),(1652,106113543643284),(1654,9445872513898264404125),(1655,139101174136884),(1656,1026918033095172228),(1659,8560329705424642711685),(1660,9150292209824074612856),(1661,96725429056282854917644313),(1662,1139528917520589001),(1663,15436677192),(1664,9150589481488032718968),(1665,76473708644076886600966264),(1666,702640711069343769),(1667,99135643833552435346219033),(1668,76473118393301974413525168),(1669,62871559003799854209179781),(1670,6383334645262242160775),(1671,16711688361),(1672,1607818055877165076),(1673,4464580457792821952520),(1674,10330613570575056158737),(1675,14430126287),(1676,117658214146076),(1677,12987070831176964505632),(1678,62870636594538024132509831),(1680,9445795942808457445521),(1681,117112082899092),(1682,116561655931021),(1683,1071983719337238694),(1684,13134545706772720951337),(1685,74961555258889419034435704),(1686,14647012049144898576388),(1687,14429528199),(1688,12751806599),(1689,138552827412601),(1690,126456723136576),(1691,139101979811997),(1693,136902083600448),(1694,262470492148165809933201719312),(1695,1153060608667254963),(1697,1139527817807241369),(1699,1139528917520195737),(1701,8560257636834548449415),(1702,136349240836228),(1703,1153060606586363965),(1705,7933032307332046069895),(1706,1359924),(1708,1013428127148531847),(1709,7563957791725995524232),(1710,15436071033),(1712,5131964674744637189633731261079697),(1715,990910129816936500),(1716,87971199082548),(1717,8302034746649542385821),(1719,1884281),(1720,16980582601),(1721,990910129816969369),(1722,954848892909838389),(1723,7563957791726800871560),(1725,11806353092076257116189),(1726,864795044049289269),(1727,702645110458195989),(1728,5608481308422950846488),(1729,1031445275377049801),(1730,11946737727),(1731,14899962071),(1732,954875284611965093),(1733,1139538264174731440),(1734,1013416029903388724),(1735,139102516387987),(1737,1360019),(1738,6420205617060791918644),(1739,110511657263239),(1740,1139534415213011092),(1741,74960817064825511073480744),(1743,1157531218247622792),(1744,27918278760),(1746,123314344747336099095494722),(1747,1008928926910234782),(1748,139104932593728),(1749,954848886466486293),(1750,959370086669557812),(1751,36572699452641923228180500),(1752,9150598476589773553692),(1754,995397782834741403),(1755,9335169497916523413556),(1756,12544348975607361216585),(1757,614084758264845706201608011896),(1758,614066017663774060303509528596),(1760,10604191774),(1761,15033376864),(1762,8191322730618124664967),(1763,67103316016415099577221252),(1765,8560329705974398263431),(1766,1040453574143393927),(1767,11363649245956354154516),(1769,15089914069593136472110),(1770,17614238568164229386743457245607403566),(1771,2109610781212689651809977171755033),(1772,11806353092076257017881),(1775,118211594215559),(1777,8782540869556344792471200375939080),(1778,762648444787333532176175505428),(1779,68916889244808478203641988),(1780,1878047777884643353),(1781,117110941655193),(1782,87971199066247),(1784,250091696365773224897927086088),(1785,12544240880419003080729),(1786,2150098845719447346883892655210500),(1787,12130544221903226470881691335905116169),(1788,56494056015493839417948360825565659140),(1790,14905541226988472623148),(1793,96725429056286703745343520),(1794,15385039467770274029609),(1795,17614238560735380151424580822902341649),(1796,3568263527607189246879915393821370851401130001),(1798,15385147562959034818633),(1799,11806353092076256960529),(1803,1711473419906539573),(1804,93091014645392451370721300),(1807,1139536614907257008),(1809,12953469100),(1810,3657466509564507952499007104742907191694065672),(1812,119688268305299409180672066),(1813,9335079443514820132892),(1814,1387177408666705956),(1815,14610298723676822274079),(1817,1153027615934873624),(1818,725163654659670032),(1819,141304223744096),(1820,129757876101316),(1825,1139532216055480348),(1827,9150287705672744869909),(1828,14905446628856040955950),(1832,8412399899736201928725),(1833,62870046294216368882516103),(1834,17614096554156082120668585983861948447),(1836,105014904504479),(1837,1004404982089474194),(1839,15503532179),(1840,9335065933273747808416),(1841,702630817612669013),(1844,123708011462813),(1846,80273342496855),(1847,16711950505),(1848,15436070999),(1849,1044962122311000230),(1850,9150598491985956544632),(1852,1139534415548121233),(1853,9150598493085333971064),(1854,84626320150167019860426769),(1855,7121298999746992775313),(1858,1013431426018943123),(1859,125907840344228),(1860,8265145769249046364316),(1862,896314193254432900),(1863,436895897461628957),(1864,21103746035594396545697033529974014005),(1865,1387199400644091929),(1866,2535563671855448907461402672087084),(1868,97868280283295),(1869,1265558228562255897),(1870,9445795942808457650352),(1871,27808430090378922017587208),(1873,37782658519637950900740149),(1874,5756068766866458976280),(1875,141304223694912),(1876,9335169517714511872120),(1878,8560329676284295921823),(1879,9445602263833278513314),(1881,702630816807034901),(1882,15975119076206586167301),(1883,3726625148993387438100),(1885,99135754568056224505733137),(1887,10330613552982870097937),(1888,9150287688079015387221),(1890,74962108724252676436459620),(1891,1878056573507805204),(1892,869292596161462434),(1896,5192923327529889717900547305373858),(1898,9445872513898667016349),(1901,314465182650125865319953457184),(1902,41210530509533317509903960959219826808),(1905,8264843959344669401113),(1906,1139540462795194525),(1908,9335183032362355490978),(1909,8191129076934129213582),(1910,15503556767),(1911,1873533183275270192),(1912,11806488200064071442464),(1913,9445746396615687774361),(1916,9445872497402972487837),(1917,10330505479785952739345),(1919,16845881510),(1921,10330469431197724491796),(1923,9150305722822248415352),(1924,702645111263600673),(1926,8412417914134711410709),(1927,1859774),(1929,1153060608063275196),(1930,1265567024185417748),(1931,30528070408617470642561044),(1933,9445777927860393476271),(1936,4464440851152645595156),(1939,122105418783588687511167017),(1941,66498779238544706290983045),(1945,67405252188283597323616392),(1948,1139534415614607388),(1949,1026935627428962436),(1951,89464347903048400192700433),(1952,1031444175731146949),(1953,9445872503453373489309),(1954,36573843402994766265679897),(1955,8194885799887723414043628885344281),(1956,10330505479785952755729),(1958,127006546428066),(1959,76472970819349935096955080),(1960,1387212595857367081),(1962,22065110055969149971275796),(1963,1139516819469754521),(1964,1044961022799651021),(1966,9150485859658302169097),(1968,9445872507300859060397),(1970,32038895664264827327799312),(1972,9445795937860856701104),(1976,30527775260712291088408584),(1980,851282595832676493),(1981,15089733919008555704326),(1988,122406174444903459155230726),(1989,127006345150599),(1990,32038674262801896899411984),(1991,702640713217089569),(1992,4612172460519162552345),(1993,36573585040491341865492500),(1994,1035941177416278206)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2756100 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x37a2117c1111df5 0x4445cb4295873a 0xb7639f8cbe859b 0x64a1a6c82b10e9) (w 0x9120c9c4e3073a 0x13844a04245822e 0xf2439b435d8902 0x16dc551437f8e7e)) (q (w 0x107e2f189948753 0x31fc2158655175d 0x10f653589c48847 0x19443318dcb12b1) (w 0x19c3ae85468883 0x116e09b84ea88b3 0x234a237c27b1d31 0x122617c84818e02))) (q (q (w 0x123646e896d11b2 0x124e33a85310c49 0x189a265c06f1925 0x31f448044cd8caa) (w 0x19cc4f544d78a22 0xa5614a887489c3 0x20c44468b190a95 0x4441a987e10eda)) (q (w 0x12460144eb873a 0x1f1402f845889f3 0x2562288c7fd0f3e 0x12b42e245179522) (w 0x12c23e4523894a 0x1754310404b80c6 0xeb46da8cb48a6f 0x8dc658841d0776)))) (q (q (q (w 0x4cc6748c4f1ace 0x4cc6728162846f 0x10760978162875b 0x2c8a153c2a712b1) (w 0x1076097841d005a 0x1d241138d691a99 0x156e3a08c4a8a73 0x15ce20e85391b85)) (q (w 0x1c3c1a284091ad1 0x14e4439857313ea 0xc246a94345883a 0x125431984508613) (w 0x159400384f51aa6 0x1bec4fa440980fa 0x2a2a228c801083b 0x15946568cd71d12))) (q (q (w 0x114622889f88a73 0x2ba219cc33912b1 0x31446224573844e 0x15cc2284575928a) (w 0xda21a2c9e1068a 0x8d2228c12b0776 0x317c41745738cca 0x281408f8b530d36)) (q (w 0x15cc37d885b13b6 0x16ae08f8b448aef 0x15dc2c083c509ad 0x25c11182350b56) (w 0x441dc8c431b5a 0xd04515865307d2 0xf1638e8959121a 0xf142bbc04f1aa9))))) (q (q (q (q (w 0x28ac1f483bc878b 0x22403e890d1aaa 0xef61a289e1078a 0x11aa1e2c4710469) (w 0x4bc42d446b9086 0x315c6b745ab823e 0x16aa2e3c3410b8b 0x2f722d5c5c70df6)) (q (w 0x14d456787730ae2 0x1c742f985fb1ace 0x171e106815c8ae3 0x26a4287806f0fad) (w 0x178437d858f116e 0x28ac0ae80110446 0x16ac2b88573121a 0xd144f083bd078a))) (q (q (w 0x101429c401192b2 0x317454d84b11456 0x17cc4f08afd1072 0x1504008815b1072) (w 0x56c41c8f57068a 0x8642ad43bd8022 0x56c41c83bd0256 0xeb465043bd8022)) (q (w 0x31742fd83c58266 0xef4008815b13c2 0x93c54488e28023 0x1a3c5698ab10686) (w 0xd0e2388ca50126 0x4455886771add 0x8cc1248c16877b 0x35ba119c011077a)))) (q (q (q (w 0x21c03d89551cbe 0x246a008c0110466 0x374662423381ba 0x27142f9816713ae) (w 0x444f083431a1e 0x59e1a285f302ce 0xd0e6cb8d691359 0xef60088c951401)) (q (w 0x58a11bc3ad046d 0x318c61743ad8112 0x271229cc949080b 0x171c48d80dd075a) (w 0x14e41e28c4313ae 0x376097801113c2 0x25244e28a890ac5 0x10ac287888e875b))) (q (q (w 0xeb437b8360878b 0x47c2c881f7078a 0x11441b488ff01f6 0x278411b89d7068a) (w 0x102426d43618022 0x10f45448a4919ae 0x16440fb83c5138a 0x4ac08f88ff135a)) (q (w 0x25241a285f301f6 0x22cc4f0823713ae 0x58c1de801101ba 0x4406e88b306c2) (w 0x16445b943c5877a 0x198c3ec44098b02 0x33a465d8560887b 0x1144106818088a3)))))) (q (q (q (q (q (w 0x8644d6853d196a 0x10f44e2834300fa 0xd8412f82b9078a 0x8dc4eb840912b2) (w 0xef430f89e101ba 0x44459834502ce 0x59e0088949080a 0x8cc00881b91989)) (q (w 0x59c1118343138a 0x278406e823713ae 0x37b2008c8010022 0x2a4c00840dd8446) (w 0x6060b0883502cf 0x42119c73113ad 0x1ec4ac42378e0a 0xae63a4816680f7))) (q (q (w 0x166c5398ba3122d 0x3ec52f8a4f1092 0x4cc630815b13a2 0x60409588f90aba) (w 0x8dc15c89ef0022 0xbe4507816705f2 0x2562008c23702ce 0x39bc4ac415b8d1a)) (q (w 0x6062dc82aa82cf 0x25aa11bc2f916e1 0x2872155c24115f2 0xdcc30183e912ea) (w 0x22cc4fa850f1b3e 0x15e44a888ff075a 0x345c2e485f11b4e 0x200400885611bbe)))) (q (q (q (w 0x76c1138deb01ba 0x1ee44868b4502ca 0xa8c4ac40dd9492 0xae65448bf48547) (w 0xd0e2ae81a908d5 0x19ea1a2c6cb1a4d 0x13ba1b0c5ef0bda 0x117c29a8cfd0afe)) (q (w 0xf5c18b87d0875b 0x3bc46e983fd0802 0xcce19982ec877b 0xf160f881df1175) (w 0xe61e280391171 0x24a448981e5119d 0x21cc0fc8018878b 0x7e40f688de880b))) (q (q (w 0x3c2477188ce8813 0x11ae0958c6a88a3 0x47c00c81df1209 0x76c0b04019825e) (w 0x6460f83708a73 0x660ed83410a72 0x14e645486ff1165 0x6600c85770e19)) (q (w 0x30045a086ff1329 0x129c2558a69095e 0x31ac486812f023e 0x31aa00cc3f50032) (w 0x6600c812b07ea 0x3e3c45581f511e9 0x2040168c631b2a 0x24340ed812f02ba))))) (q (q (q (q (w 0x1c044f7412f8032 0x47c2028c5703eb 0xd044fc846b0d3a 0x11ae097801907ea) (w 0x10247c78b790809 0x4bc00c812b023e 0x47e37d89028033 0x6623580190d39)) (q (w 0x4be6e081e512da 0x24dc5148e591455 0x10260278e52880b 0xecc0528a8510c2) (w 0x28ac1b88c631cb2 0xd0437f8937080a 0x1c1c0ed85390a66 0x644b681fb025e))) (q (q (w 0x159c2e28420880b 0x28ac72c8a291d1a 0x10142f48cb7121a 0x22aa097c341025e) (w 0x233a202c89903fe 0x323a235c1fb0402 0xd0443884a7866a 0x7fc25388728957)) (q (w 0x396451480a50956 0xd0465b890d1456 0x11ac20283c503b6 0x2772253c019025e) (w 0x4bc253896d03fe 0x2a7c638412f8032 0xecc052887316d6 0x39641f781350246)))) (q (q (q (w 0x28ac34e837118c6 0x2daa1f7c3411272 0x2946868c7119e2 0x4d46c083b318da) (w 0x1a741b88c631cb2 0xfbc0ff890d1456 0xf140c481db0682 0xfbe00c846b080a)) (q (w 0x101648d81e511b1 0x8ec5578c8d1149 0x31b44538b6b115a 0x396407d81390766) (w 0x1a74457890d18c6 0x22c445982f91456 0x11ae1f7812f03f6 0x293c6468c071191))) (q (q (w 0x234432b828d0f7a 0x2564636823b0636 0x1cc413a8e5916d6 0x360445d82650766) (w 0xdc463180fb0272 0x28ac34e81e911a6 0x243446c889905f2 0x62400c834108d6)) (q (w 0x33c209cc3ef025e 0x14cc3a280e717e2 0x13c029827516d6 0x318c09a8d810766) (w 0x243446c869d06e2 0x62400c81db0682 0xa3609c83ef025e 0xa043c08c8b0811))))))) (q (q (q (q (q (q (w 0x14cc3a28e6f17e2 0xdc463183b316d6 0xfd41a082f9121a 0x102609c83ef03b6) (w 0x34c473d80a71ca5 0x2f44b98e5918b6 0x26b2235c5331292 0x39641d98a29150a)) (q (w 0x25242358a2b07e2 0xa340f284091236 0x76c09783ef0272 0x23fc0f888d8825f) (w 0x7542f48d188273 0x75605e800f030a 0x7542548c550165 0x14cc05e80070682))) (q (q (w 0x11440ed81f11a0a 0x25b400c812f0072 0x300409c40398032 0x6409784510072) (w 0x7c408f40399456 0x2ce00c896d025e 0xdc46318e6f0501 0xe422882f90682)) (q (w 0x6409780b30272 0xe619a82ec8033 0x2ce2dd86b306fd 0xea208fc31f131d) (w 0x316439a412f8e7e 0x7c62e0841683ab 0xbe4435870110b5 0xc7e78a8ebe851b)))) (q (q (q (w 0x155c2a985c10279 0x424721855886ff 0x11cc30243a981f6 0xd361a6870887df) (w 0x1df2204c68f12b1 0x17a41b044178856 0x8e611c892686c3 0x2d320bec2c102f9)) (q (w 0x8445ce42c1842e 0x11ce102852488a3 0x321a253c137109d 0x14ac5f744a9894a) (w 0xf6040803c8957 0x3b22178c66305e1 0x83449244af8682 0xd6e486835a8a4b))) (q (q (w 0x342229cc59714e5 0x3dc63a4557802a 0x156e34a87b481ef 0x21215dc58f0575) (w 0x197c1ae4085842e 0x15c60ff881e86bb 0x6da00fc10f003d 0xc6c47241b5836a)) (q (w 0xcae19589588ae7 0x2562196c32d12b1 0x92c4ac432f865e 0x92612489588497) (w 0x2562190c32112b1 0x1a444ac4337866e 0x15e634189588aef 0x25622bfc67112b1))))) (q (q (q (q (w 0x19dc4ac45ab8d12 0x171633e89588b73 0x256219dc33b12b1 0x2344ac43238646) (w 0x24e0498958811b 0x2562043c08712b1 0x1dc4ac40838106 0x1fe03f895880ef)) (q (w 0x2562127c24f12b1 0x9cc4ac426f84de 0x9e613c895884e7 0x256213bc27712b1) (w 0x22c4ac424d849a 0x9d613a89588117 0x256214fc29f12b1 0xa944ac429d853a))) (q (q (w 0xa861508958854b 0x97a140c2830501 0xa0c12e425f8506 0x986141826084bb) (w 0x25a19fc283067d 0xa0c04c40978506 0xa0e2c28cae8133 0x18d431c82e504b9)) (q (w 0x171e19c82a485cb 0xd622e9c2770c95 0x2182301c885163a 0x2c6c31d4621968a) (w 0x180e51886030476 0x1882313c0631be9 0x1c22310c90d1cda 0x18ce12086610fc6)))) (q (q (q (w 0x2f6a325c15b0e21 0xbc44b58e2d008e 0x197e03882411792 0xa4c14782b31ec9) (w 0x102c13783be8567 0xefe1f5890d06e6 0xa344d6466f867a 0x19c60f98f20851b)) (q (w 0xa8233bc21f18d1 0xcec150c2770b72 0x19f66c986208cf7 0x21c33e4683805a) (w 0xdb412586528cfb 0x20c07446858546 0x356a051c0a3065a 0x15e437246898676))) (q (q (w 0x7ae3b681ea8d1b 0x66425e84c31931 0x300a25ec38f0b1a 0x3c40cc801d0ce6) (w 0x16441c787ad032e 0x5540ac804111fe 0x1e7c0a781eb1c8e 0x31dc1fc89888987)) (q (w 0x1f3c04e82ef01a2 0x744a48a11071e 0xfe41ac8db681a3 0x12f406882cb05a2) (w 0x1dc426181bb02d6 0x74078874f0eba 0x1042c88199032e 0x23fc723815902aa)))))) (q (q (q (q (q (w 0x1e7c3b687ad03d6 0x761c7814f0ffa 0x3b52068cb3f145d 0x36920b5c7150786) (w 0x6ee30386050baa 0x7ae19783230585 0x10ac01289c31ca9 0x246c0f688490cc6)) (q (w 0x965088949061e 0x198c5de86271671 0x16042c180248597 0x22cc08a88ff01f6) (w 0x287433182411e7e 0xb2c1348a0b073a 0x4141c883990f7a 0x9675b81171422))) (q (q (w 0x20bc61a86a911d9 0x198c21580250a8a 0x278c4318399073a 0x142c02140259d6e) (w 0x24fc40480250932 0x9a440586630856 0xe441cc87bd0596 0x3adc08b8a11020a)) (q (w 0x28441c882cb0096 0x45c08286630856 0x9640587bd1d6e 0xd443ef8c351059) (w 0x53c14b80250482 0x3a9c53e40259c0a 0x117c13a8b608087 0x12e049816319f2)))) (q (q (q (w 0x24e50e839d1b79 0x36ea08bc5e7083d 0x14d42e08a971566 0x5240a384a08597) (w 0x275c1228ccd090e 0x1db44268b0d0596 0x22543fe879f0f62 0xf744d58a11112e)) (q (w 0xe641c888c1143a 0x9163c488ff0386 0x14d422281370ab1 0x12941c689d705a3) (w 0x272c2f48910861f 0xc961928d1c86a3 0x136074804d01c9 0xb8c019c03304b9))) (q (q (w 0x149c356863b09ba 0x11160158098883f 0x1882250c12102c1 0x1882252c1651a62) (w 0x30dc57484bd823a 0x8642acc1610987 0x18ee03d80dc8c4f 0x3e52339c27506e5)) (q (w 0x1a3e29a8bf51a2e 0x5940b08d2f0979 0x1a460908620897b 0x33021aac0ff06a9) (w 0x5e407c44bf897e 0x5e6535828081f3 0x1a560ef89b9032d 0x2fa234dc33b054d))))) (q (q (q (q (w 0x34bc06e46d38892 0x18ea06ec535000e 0x97231dc0070a6a 0xd1c34246438c86) (w 0xcac19082630586 0x171413b82a50546 0xa941a381ea84c7 0x1a04581468586e2)) (q (w 0x56c38944398872 0x1b667468bf482b7 0x61e09d81871645 0x17c477c8d3f08dd) (w 0x113426884d31852 0x2f741bf80ed1a2e 0x19fc29a800f000e 0x3b639d8891160e))) (q (q (w 0x26646c781370519 0x14d467287f086ff 0x9dc33e446f85f2 0xdbc18282808cfb) (w 0x25ca182c3491b26 0xa920e8ce5903a2 0xe1e1b98371070e 0x5cc0ba80c50519)) (q (w 0x27e2062c1d703b2 0x25c0b147058e02 0x88e31084a10446 0x128613b85b90549) (w 0x28e2383c39706a5 0x15fc5fe470d84ee 0x1dc169471384ee 0xa8e1c382a285a7)))) (q (q (q (w 0xc061b68301053d 0x13621b6c0830d35 0x3da42b3438789e6 0x2b5226cc3870a3e) (w 0x9bc257469b8672 0x2d6a1dcc3b9185e 0x171a257c1150b22 0x1d6e03f840904ea)) (q (w 0x167a3b8c28106e9 0x1aac7688a7d0472 0x28146ae83270cd6 0x6d2257c541095e) (w 0x13d42b34035806a 0x16e41398e72836b 0x1e062048e9c8efb 0x3400980170c41))) (q (q (w 0x4e2db85a7001b 0x18d45c08d8b1b11 0x2bdc1c186ed03d6 0x15e4355890d14fa) (w 0x1b8c5c286e8802f 0x9cc36583230c9a 0xc1c06443838b72 0x185c2328abf027e)) (q (w 0x3262f384630a02 0x1b3c7b0833f0dcd 0x1b9c34981ea827f 0xe1c2af433f8dc2) (w 0x169e01d825c88cb 0x15e4357832f0dd5 0x8c3b184c68b6f 0x8e0cb819902da)))))))) (q (q (q (q (q (q (q (w 0x1bcc058841f0b6d 0x1ab42a984dd0266 0x308c6108f41176e 0x2c6509821b0a4e) (w 0x5b64ec8a9511b5 0x104214cc2210531 0x1ad437344118442 0x4f433c441f8a4e)) (q (w 0x284c00644c78692 0x1794616800c8b6f 0x16da10ac215140e 0x322dbcc2d154e) (w 0x89c6168c310302 0x9343578ba48303 0x29419682ec8bcb 0x93431b4617849a))) (q (q (w 0x21c31046378d72 0x9245b5407b80f6 0x92613a8d54810f 0x258a043c3c7010d) (w 0x14f45e643c7884a 0x1b86061800c8cf3 0x213443f879f16a1 0x5bc3e546e390fa)) (q (w 0x33640a48d2d00e6 0xb1c21388c5003e 0x14b45f140738222 0x185e35c861682df) (w 0x152235cc3371cfd 0x19f41514763869e 0x15fc30d825704ee 0x15fe293800c8547)))) (q (q (q (w 0x19f603f808b10b5 0x814052832d01d1 0xc8c13982a4865b 0x1dc02c42738b72) (w 0x268202cc46904f2 0xa0213cca091e4e 0x85c49842a5860e 0x1292191c95d060f)) (q (w 0x14c15244a5986e 0x2d1c4e1881480a7 0x163c35242a599aa 0x8645a146a5873a) (w 0x1ee607d82508f6b 0x3bba031c0630831 0x9e220ccac7073a 0x21f442681ed054a))) (q (q (w 0x1c2443a8a4f118a 0x270c5f9876084f3 0xa0c43f879f1772 0x3ad443e884d03ce) (w 0x1f3e0f3887f00e2 0xb4a3ebc06d1bed 0x116c0068621014e 0x2f0c0ec42d3840a)) (q (w 0x1a2605386888fb3 0x197a3f1c13716d9 0x19c18c47e986aa 0xffc1ec83a08633) (w 0x128c40a87eb05fe 0x199414184351386 0x21345f9887f0ffa 0x18821d0cb1710fa))))) (q (q (q (q (w 0x9dc1b948038262 0x3d041f0481f8d1e 0x3d240868d2c905f 0x1d643e9831d1df6) (w 0x28c420080bb1c5e 0x21d41ec87fd0f3e 0xe7438489a110fe 0x351c47a40bb83ca)) (q (w 0x1d661ce839b13ee 0x5c23e9c579166d 0x5c60e381c501e2 0x26344ed86c71205) (w 0x276a0e3c87f0eda 0x4a442d48359cc6 0x91c1aa4839823a 0x1b6c6f987b300c2))) (q (q (w 0xfac339401f803e 0x1a146c9807a80c3 0x35bc123c5b904ee 0x1a6a342c8dd121a) (w 0x1b84073469b8e82 0x1a1637d868481cf 0x3468d8b271441 0xfba36dc4df0a0a)) (q (w 0x15242c1854b149a 0x247c1028d770db6 0x286445b86e30676 0x21d452788c50aba) (w 0x21f44268b470222 0x344c37d806d00b6 0x39a1f7c7090222 0x10ea073c2051aee)))) (q (q (q (w 0x17ea21dc7410786 0x39a1f7c68507de 0xfbc2f046db8676 0x1bec41a854887df) (w 0x36ac3848875149e 0xfbe2fd83ef0d0a 0x35dc073851f0019 0x1ece59386e18676)) (q (w 0xd2403d8bff0c41 0x1ea41dc67306de 0x1eca0d8c1b102e6 0x19bc45b47b3811a) (w 0x7f437d891f131a 0x76c34281e703fe 0x9bc63b466f87de 0x210e1b9840b0d0b))) (q (q (w 0x263445b8cd1066e 0x7840fc81f71442 0x24340ed890317ae 0x7861f7866f0df6) (w 0xcde48683eb1085 0x26d20f0c1e10bf5 0xa8e32c88dd0546 0xa8a1f7c683053d)) (q (w 0x6f2151c1e10df6 0x1ffc2cf86ab0c6e 0x19644da8a210c36 0x2d6437d890d0ca2) (w 0xfba151c2a303c2 0x186c19c85c704ae 0x19644c689b504ee 0xa8c1f7c6fb0ca2)))))) (q (q (q (q (q (w 0x3a3c48142a383c2 0x78415183ef0df6 0x20b450241e18bf6 0xbf453f42a39392) (w 0xe6423f8c8509d2 0x2d1c06d834f0722 0x3cfc037850f012a 0x80418d8b671c1e)) (q (w 0x1fac724840081b7 0x7b415283d907aa 0x213443f87fd04f2 0x3213cc70910fa) (w 0x74c2f7819f184a 0xf2c1f880c118b6 0x243459382051656 0x25cc2f78eea833f))) (q (q (w 0x2434102851f0186 0xbf60888f92854b 0x14ac183820b1071 0x67c00685c3014e) (w 0x28821f7c2a5164e 0xbf446e83ef0d4a 0x36c45b8279123e 0x21fc3c287c50ffa)) (q (w 0x21344088875149e 0x15741b5870910fa 0x364c02d839281b7 0x8ec41c885b02ba) (w 0x1abc12c863d04ae 0x35bc7a6861b0cd6 0x131470683c7140a 0x1f140a782191c66)))) (q (q (q (w 0x624384887510fe 0x78408f80db131a 0x32a45104219921a 0x3afc66888b70876) (w 0x86446e81110dc6 0x1e7c08f80db131a 0x1c2443a8a4f10fe 0x36e2ae836b03c2)) (q (w 0x17542fb83bd1b49 0x17e41de84a28433 0x75212cc5cd0a16 0x1bb469282eb0066) (w 0x11fa019c735036e 0x2572031c47900c6 0x29c29583070416 0x2cac4ae81b683ab))) (q (q (w 0x38e43ff82571a4a 0x2434358861b0cd6 0x9e46c48e3884f3 0x9e62cf894b0d56) (w 0x3410585c30645 0xa940cf8b270236 0x46e4868279122a 0x82e5fb83df14fd)) (q (w 0x3206dc6fb01b5 0x2c9c152819f03aa 0x170c00641d5921a 0x2c9c15281d505d7) (w 0x36e06d85e083ab 0x1b1c51084c5095d 0x1db448181c717ae 0x1bec486870910fe))))) (q (q (q (q (w 0x329a06dc1e101b6 0x34dc167800d02ea 0x243410383c3164e 0xb3e4268b50838f) (w 0xbf63fb87fb0f32 0x121a191c5770e21 0x1e7c3b68a4f00e6 0x20f442888490ffa)) (q (w 0x1ce0ff81110c0a 0x12e191804b11b1 0xe4e3fe876d058d 0xef602d82050dc1) (w 0x246a1e3c5d5181d 0x8040f688b30f66 0xef445943df83b6 0x6ea1decefb02b2))) (q (q (w 0xb1c53f87d10a0a 0x1e7c55087fb10a2 0x2c9c1de87970f3a 0x28441eb83dd1236) (w 0x1fd20ddc1111356 0xc7444543ef9bd2 0x20f4302806d10a2 0x1da434f85050faa)) (q (w 0x188c1cc8e4914fe 0x26ac50881bb19a6 0x7c23f41bb8222 0x114c5508a4f101e) (w 0xef42b287970f36 0x17242ec85f51236 0x4444d58a110b1a 0x2a8474982ec803f)))) (q (q (q (w 0x3ab43cb832f015e 0x328c4ca8111077a 0x11e648685b904ee 0x225c44a879f059d) (w 0xb3e1ff85d10e72 0x1ac423c891b05fa 0x16e413b8ca3132a 0x2cac00f87011416)) (q (w 0x6ec1ed862305de 0x26ac40a886d143e 0x160c2c685171422 0x1c04167401f921a) (w 0x2c9c48d85d905fa 0x284440a886d003e 0x287c0dd83db1356 0xf1c2c1858d0a2e))) (q (q (w 0x271450f81bb07b6 0x7e2c1858d0a2e 0xf4c1ee8a991075 0xbd43d88170859f) (w 0x1b0c105839f112e 0x243412341718552 0x141436080028417 0x82c3f742478baa)) (q (w 0x1cd2154c517143e 0x6c40ae42f58de2 0xbd41b8827519f2 0xfc472c8b2b0d66) (w 0x57648682031076 0x280435586170379 0xaa446c41b1921a 0x236200fc517003e))))))) (q (q (q (q (q (q (w 0x22ca154c1ff07be 0xc44073c09101ce 0x1d943fa84010536 0x160c6d28a7f1ba6) (w 0x4444d58a110b1a 0xcb4756429b855a 0x142413b80911166 0x214438086051416)) (q (w 0xf1e48685d50812 0xf7e13a80eb0c41 0x1041ba875f029a 0x56424382f51bfa) (w 0xf1c3cf801d0726 0x137c4ca86b1015a 0x246c59382ad0536 0xf4c1eb83dd07b6))) (q (q (w 0x287c4d58a110aba 0xaa400f804b0222 0x2d2a1f8c5810a2e 0xa23ccda51ba6) (w 0xc7437285090d7e 0x1ac43fe83ff0622 0x2c9c1568995078e 0x175426f84090552)) (q (w 0xc7449a43c7943e 0x246c03984e50a12 0xe643b487d5078e 0x284423c85d51696) (w 0x334c2388a1f1356 0x7c025811107e2 0x39a18ec5170552 0x39e1568311062a)))) (q (q (q (w 0x13bc54486b10159 0x3ac2a584250922 0x56402d8041029a 0x1fd43fb8a4f0f32) (w 0xab40738dd90ae2 0xaa42ae81b9164e 0x3ae48681110812 0x24d413b86bf1a4d)) (q (w 0x1cc0b882b11416 0x1e4c075891b0bb2 0x6242c08da50f4e 0x26ac508858d0b06) (w 0xaa46698471143e 0x39a039c04b0222 0x39e122891b164e 0xe7c28488b30362))) (q (q (w 0x175436280030e72 0xc741778b2b00e6 0xaa400f804b07e2 0x24342c08517143e) (w 0x91c6ea81c2803f 0x5741678a0b1236 0x160c0dd88d90416 0xaa44d58a110b1a)) (q (w 0x3692075ca1f0b02 0x91c2ec81710f4e 0x82c0ae8a0b1236 0x16342c1818911b2) (w 0x160415489ab1422 0x287c07583db055e 0x6f43768636829b 0x2cac50086ab0e6a))))) (q (q (q (q (w 0xd2c530415d921a 0xcbc3598797015e 0x2c9c75683bd132a 0x243408882771946) (w 0x225c23b8b4e815f 0x2c2c17b8cb30006 0x2bc48d85d905fa 0x26ac508814d0222)) (q (w 0x2cac50f83db0552 0xbbc0ae86551416 0x7c2c0865101d6 0xe647c640af921a) (w 0xc5a5839f0a12 0x334c23c85d50d82 0x24436d88b281d7 0xf7c1ba4091855a))) (q (q (w 0x7424382f51806 0x214402e80650f3e 0x2442848605107a 0x17544ca86b1015a) (w 0x2c9c156829b09be 0xf4c1eb83dd1236 0x160415489ab0aba 0x27140258111143e)) (q (w 0x374c42e401d815e 0x7407586691696 0x7c15489ab1422 0x27140258111143e) (w 0x39c1cf401d815e 0x5742ea86c50e72 0x7417783db00e6 0x2bc4e2804b143e)))) (q (q (q (w 0x7c32885810552 0x743288b06803b 0x118c2b3401d803e 0x7e5938d01132a) (w 0x246c6fe82c51d59 0x243450881c307fa 0x374c6fe8afa8097 0x12e13b804b0732)) (q (w 0x1ff43808a0b0b72 0x20fc413860510a2 0x1f342d085d50a0a 0xb4a039c9ab1422) (w 0x2be5e7833b054a 0x22cc7ae850f0b0d 0xfcc77f40e7938a 0x288c37287170d96))) (q (q (w 0x328c4ca86b10a56 0x1c0450585b904ee 0xcec057891b0386 0x7fc2b485cd01ce) (w 0x351c46c83f5143e 0x1c0450f40eb93ae 0x57617b8696829b 0x269c00183990722)) (q (w 0x246c2ec83dd0386 0x534505801f02e3 0x1cc24c84b50a16 0x62438e89c501d6) (w 0x351c46c81ff0a6a 0x160400e89d7143e 0x37f46e98e0280e7 0x1db43fe824707b6)))))) (q (q (q (q (q (w 0x14142ea860510a2 0x3ac0258a0a81d7 0x209c30288510ffa 0x16842ea8505107e) (w 0x12e4d58a110f9a 0x328c4ca8b2702e1 0x142c0a68a0b04ee 0x271450f8499096a)) (q (w 0x7fc16580730ca2 0x744eb8d4711b2 0x3ba45fd8efe81d7 0xfd40dc81c31446) (w 0x133a0b8c90d143e 0x188415b84410dda 0x5c448d8bcf1d5a 0x1ac418784a91402))) (q (q (w 0x282c13b8ca3132a 0x3ac0258569029a 0xb2c4e280730ca2 0x7fc0c4871d143e) (w 0x744eb8d4711b2 0xdd200ec517121a 0x207a025c2770fb6 0x48403d856117a2)) (q (w 0x1ce3c4891b0a6a 0x33f468083ad0171 0x2e63b68a4680f7 0xa3467e8d0114d5) (w 0x1e2448d812100e6 0xe6c02587f080e7 0x1e2448d853503f2 0x4f461480f500f6)))) (q (q (q (w 0x325c2aa80fb00e6 0x23fc50f87891236 0xa32025c90d0a6a 0x1ce29a812110d2) (w 0x23fc2c8804b13ad 0x7628b801d0b02 0x12e006861d01ed 0x259c68b8cfd1b06)) (q (w 0x1ee29a8c29027a 0x3ae46c812d0aa9 0x3ec1f040f58a6a 0x13242958f5d107a) (w 0x340435a86eb0a06 0xbc1f040f78b92 0xa3409b824b0542 0x3ab419780f71b9a))) (q (q (w 0x3d40ff8277179e 0x246c29a87ef0b72 0xa3207bc90d1182 0x3dc6608ab3179e) (w 0x287c460874d1236 0x23fc2f983f50b02 0x163c4eb85350b2e 0x287a00ec01d143a)) (q (w 0x192c00e41718386 0xb0c1a3836e803b 0x26520d8c90d1cb2 0x28020ddc7a10952) (w 0xd7c1468bc916da 0x3ec07f8c03007e 0x1e640338bb902b2 0x1c44d5855d0f7e))))) (q (q (q (q (w 0x3bc418b8648848b 0x212c15a84010a8e 0x246c5e782450fee 0xe740ff8a1f1182) (w 0x3ac4e289ab1422 0x2f3c15c40eb8a6a 0x3ac66081711236 0x24341ce89d711fe)) (q (w 0x9046888d2881d7 0x33fc0ff8f5482e3 0xbe41ce8a8d01f6 0x91c2c789da848f) (w 0x91c2b587010b02 0x163c2cb859301d6 0x1882123c581003a 0x230448181251566))) (q (q (w 0x1c0448b429b8a6a 0x17b400642a9923e 0x10dc14d82a911c2 0x2f746198a8d192e) (w 0x276a14dc2f90a6a 0xabe2b582a98e02 0x164c07582470536 0x160400e858f0b2e)) (q (w 0x23e409688d2848f 0x234409688f68537 0xb3e52588dc8573 0x237a169c5ef118d) (w 0x230416988bb025a 0xa6c0b882b9059e 0x30cc546842501f6 0x8cc17c839d17ba)))) (q (q (q (w 0x165c2c980eb048e 0x3ae00e85810b1e 0x141441387eb134d 0x269a119c7cd0b42) (w 0x1264285800302ba 0x6ac6eb424787ba 0x9b20d5c3dd126a 0x225c3e287b1008a)) (q (w 0x1da4659826d8f6e 0x9040d5831302ba 0x7fc5088a010cc6 0xe641ee89c500e2) (w 0x6ec50f81c30722 0x127c2b4856d1416 0xe641c882470466 0x7fc4d58a110386))) (q (q (w 0x3ac2e48a1f0a82 0x1e1a14dc01d138a 0x29c29580fb1276 0x9040738b83040a) (w 0x7fc0dd8a010cc6 0x243459389c500e2 0x198c0dd8a008573 0x21a40798bf4859f)) (q (w 0x29c0e481b30aa6 0xe3c16780e7040a 0x246c5938d010572 0x14d40ff89c50536) (w 0x28742e48a0b11fe 0x24342c0801d01d6 0x23fc0758a1d0596 0x32cc120826c81e7))))))))) (q (q (q (q (q (q (q (q (w 0xc4c0ae8a010ed2 0x15b416781ab0376 0x91c119849f0ad2 0x70c1ee83990722) (w 0x28440758a1f0bb2 0x1c42a081ff1356 0x282c0798195138a 0x116c242415d803a)) (q (w 0xb3c0ff80e701fa 0x24340ca89c5164e 0x1f3425a801e832b 0x287c0ca85cd0baa) (w 0x282c079815d1236 0x26ac508801d0b02 0x3ac50e85350a82 0x1e7c22c401f91fe))) (q (q (w 0x98401c40f38ffa 0x7a01ccb2b037a 0x252c500401f829a 0x2e0c7b8823b02bb) (w 0xe6c0ff89c500e2 0x282a0cac2850212 0x7c0ca81ab829a 0x7e0758a1d003a)) (q (w 0x186c33586ab0599 0x1e5c5008a4f032b 0x7fc4e28641081e 0x2c043a841c98222) (w 0x4440ff82411556 0x1aac77289948467 0x14c41198a011246 0x335c1c7878f1166)))) (q (q (q (w 0x17cc0dc81c307ba 0x287c33a845d0222 0xe3c0c88566848f 0x72433a845d0386) (w 0x2b449d803884c3 0x3f44ca86b1014e 0x9041be88b3040a 0x243459382ad0c3e)) (q (w 0x2bac491800c8073 0x117459380391402 0x246c12382608073 0x72450f81110072) (w 0x6cc0b9828c8073 0x1ac40538473015a 0x14c45938205132a 0x2bac772800c815b))) (q (q (w 0x280449182478d56 0x1e3c45985310466 0x4440e183dd071e 0x8ce50f867508ba) (w 0xe6441e83db1c0d 0x296c035878f14b2 0x90408881ff0636 0x8146b0800c84c3)) (q (w 0x2c9c15680fd015a 0x206c40c40fd921a 0x98441e86670a12 0x246c07e88b300d6) (w 0x7fc4d58a110466 0x72450f84710222 0x22ca01cca0b0072 0x246c3cc80fd156a))))) (q (q (q (q (w 0xe410c85d90fee 0x160c4d58a11143e 0x164447f81110b1a 0x7c4eb8a0b0392) (w 0x160400e80eb143a 0xb4c2b0401f829a 0x14d450f87891236 0xe6c21281711402)) (q (w 0x282c50e8d4711fe 0x325c2a980fb00e6 0x16044eb85350aaa 0x7c46c80eb003a) (w 0x962ae80248073 0xc6c49a40fd938a 0x3d6431288b30d7e 0x112c12e838f060e))) (q (q (w 0x38e450f803b0386 0x186c4a5866b0d56 0x150450e80fd1402 0x75445940fd81f6) (w 0x9720e4c6630ae6 0x38e4019803b0796 0x724500894b0d56 0x271407e891b0406)) (q (w 0xce07d8541143a 0x70c1c7819114c5 0x285431040fd8cea 0x3f448d8203128e) (w 0x150c01981a9143e 0x287400e858101f6 0x23fc00f88d901d6 0x46a019c0390b22)))) (q (q (q (w 0x1afc4598cb3042e 0x3d643128219012a 0x9743fa88491126 0x287c01d8a610896) (w 0x19ac3558e390476 0x3adc500861b1296 0x26ac508801d138a 0x7c46c80eb143a)) (q (w 0xe42c888ff0a82 0x2d8c0c540338066 0x246c59382ad14c6 0xcc0d48a1f01fa) (w 0x23640758a1d0b02 0xe42c888ff003e 0x2bc200fc90d1416 0x19e43104033842e))) (q (q (w 0xe61018947142a 0x18d200fc14d003d 0x2bdc3768b810b4e 0x73c506403b8d56) (w 0x25600f82f901d6 0x394448a82030ab1 0x19fc2598a0481fb 0x2a34385842501f6)) (q (w 0x46e5bd89db1866 0x7c04a85810e02 0xdfa0a6c01d01d6 0x6464868d7101da) (w 0x14d45468c9700f5 0x2e5416141c985f2 0x2bdc6be86ed0e2e 0x7244e78c470cfe)))))) (q (q (q (q (q (w 0x756486873b1ae2 0x2a3401b8c2912cd 0xbe40ea89d91406 0x1cec33f803a83ab) (w 0x3be415b87a30077 0x1e0c48685810e76 0x35c43808ade8433 0x125c02d87508467)) (q (w 0x1a2c29884b3084a 0x7fc1be89c7116a 0x8cc4b888db02da 0x86430f82410cae) (w 0x2964748416d8a82 0x247418d81c3126a 0x156410b8203116a 0x280c510814f052e))) (q (q (w 0x160c0b681cf170e 0x1c0441a416d8b1a 0x2540a6854102da 0x7600e80eb003e) (w 0x36642db81a10e51 0x5c200fc9ed139e 0x109422680fb1a9e 0x14d46198a8d192e)) (q (w 0x3be415b803b1ae2 0xd4204ac90d0e76 0x229c34381fb14da 0x16f429081ef001a) (w 0x27344db88cb1c92 0x46c32b809513a6 0xbbc6b8871d0aba 0xadc01d801f0482)))) (q (q (q (w 0x256486873b1df2 0x106a075c19b13dd 0x2540ad411b9ae6 0xbe4075873b0236) (w 0x160438e849d104e 0x244a04ac189003a 0x233c4f68b5f05a6 0x2d7c468411b873a)) (q (w 0x46c5cf814d93be 0x281208dc39d0aba 0x46e08d89f9173e 0x194410f8f3f115d) (w 0x1d142db87c1137e 0x27bc3ef8c8d17f2 0x46c120817106b2 0x30cc546842501f6))) (q (q (w 0x46e1ce82f917ba 0x276c3e087f91615 0x229c18d806b0526 0x149c4af80e11222) (w 0x90432b85bd001a 0x2e7c2908745139e 0x46c2b589cd1196 0x5b62de857e8237)) (q (w 0x66e29087451de6 0x192a0fdcd73139a 0x24ca08dc1fb0236 0xe740a641fb873a) (w 0x46e08d858a829b 0x25600e8581012a 0xee01d840f13d9 0x86617c870501d5))))) (q (q (q (q (w 0x113c003846d1959 0x1cbc30c81a509ba 0x343588aa50a4e 0x8645cf85210fba) (w 0xbe42a0873b1ae2 0x25400e8581034b 0x8ce5d488408433 0x7441ba4261845e)) (q (w 0xa0431089f30692 0x29c43784731276 0x14c41528205001a 0x8cc55a41d1921a) (w 0xbe42a881d08467 0x3c18241d18d16 0xbe40fa400f85f2 0x532136c01d13f2))) (q (q (w 0x296c44e414d9ca2 0xf745a442939176 0xe740a682410526 0x904088837c829b) (w 0x281445b88dd0cae 0x18640ed814d141e 0x149c070860f12be 0x14843a285bd001a)) (q (w 0xbe42c0855d173e 0x1474294800c829b 0x8640a6858a8527 0x66c1368095003a) (w 0x9b40b3826d0b02 0x137438b8f78812b 0x4bc212860d1afa 0x340b886b10a4e)))) (q (q (q (w 0x36ac3ee852103aa 0xfd448681c91196 0x5360e488f10736 0x345c6c184370095) (w 0x325c614813d12ce 0xbe429a8c33151a 0x2e520cdc2af0097 0x27b4397867f0dda)) (q (w 0x26ec01d840f0d66 0x162c28b873b1ae2 0x160447a88cf0b36 0x1b3c43b841e8077) (w 0x35f409f87170586 0x1ac4293812f0c1a 0x1cf417c8521001a 0x162c0e4c90d0fba))) (q (q (w 0x75601d83f50b02 0x23dc3458af31b9d 0xe745cf874511de 0x7542cd88b90b36) (w 0x162a01dc03b1afe 0x23e201dc03b0a2e 0x240c17c81d58e02 0x16040cd803b0b36)) (q (w 0x27b201dc095003a 0xbe44f78171170e 0x3ec32584250eb2 0x30044e68c33151a) (w 0x19fc75b89ec8337 0x4546b88b071376 0x166c2c585170b16 0x166c0ea421991ea))))))) (q (q (q (q (q (q (w 0xfd42c081c90b16 0x162a0eac21905f2 0x754481859b157a 0x66c10c81670432) (w 0x742c080950076 0x1cfc0d085b68077 0x275c04acd990e52 0x59e00e803b13ea)) (q (w 0xf745a580fb0aa9 0x160445e891b080a 0x27d44eb8535073a 0x59c50e801d0076) (w 0x59e01d8a1f0076 0x22cc18d83ef07f1 0xf7455280e1071e 0x9c448d8405132a))) (q (q (w 0x1cfc46c894f0dae 0xb7c730800c8337 0x68639f85e90412 0x28044e2841719bd) (w 0x22cc0f587d30f02 0x1ac429380e1076e 0x1b5c1388995154a 0x2dfa0eac90d0e7e)) (q (w 0x17a408b8d77080a 0x22cc47d821f0676 0x86646c8111045e 0x66e46c819b03a9) (w 0x59c00e89f50b02 0x11b4561421f8076 0x14bc23582a50502 0x9b610485e918ce)))) (q (q (q (w 0x19dc3358ad10131 0x29413686af017a 0x14cc62d8973066a 0x103c1308a011166) (w 0x17a4104816f138a 0x236400e89f50b02 0x87c50e839d02ce 0x4446de890d0076)) (q (w 0x28740b3839d11b2 0x188205ec03b043e 0x3a6c117426180ee 0x9b64e2839d1166) (w 0xaea14dc03b0fdd 0x224c23d873909c6 0xabe1ce8de91016 0xabc212842b1d89))) (q (q (w 0xf4c17486e50d7e 0xd240b983750366 0x1a0c02d862108a6 0xcb405180a5108e) (w 0x26ac5088c5b04ee 0x14cc06789c50bd2 0xa6c02c85b90676 0x27d4104816f04da)) (q (w 0x87c50e8581003a 0x2f401d88d902ce 0x23640888dbd121a 0x87c50e8167073a) (w 0x16601d8a1f0076 0x2afc3088be702d9 0x45a05ec21b0bd2 0x1cfc2ff86130a4e))))) (q (q (q (q (w 0xcd43dc81fa82cf 0x3c1a0b6c3f50622 0x246c053816d009a 0x2cc404b416d943a) (w 0x280441b866b0c36 0x2a840af89211416 0x1fd407d87010d7e 0x2c2418d8b4b073e)) (q (w 0xf740b688b303d2 0x45c50f8bbb0a4e 0xe7405e891b0b92 0x5b610d8167143a) (w 0x146c2938d871329 0x86c0b681b38c22 0x236046868882db 0x7a45a580fb02c1))) (q (q (w 0x287c1ee808d1166 0xe7448d821b022e 0x59c50e816d0366 0x27d402c80bd0436) (w 0x16601d8581003a 0x246a046cbfb0799 0xe6c2f48a1f16be 0x2f647f88d90212)) (q (w 0x27d42cd88bd13ad 0xec02c88ff003a 0x1b5c138800c82db 0x24a0d9c73f0d0e) (w 0x4240d98a1d02da 0x16405e88ff11b2 0x160401d801d13ea 0x1c5c367833e8127)))) (q (q (q (w 0x2e84058860d00e6 0x1cfc4eb80151b32 0x59c30585e30bce 0x24340d981170d62) (w 0x8ec120815c8163 0xfd418d813f14de 0xc4452e413f9166 0x5b636786e702bb)) (q (w 0x5b42dc815d0dd5 0x45409f415d8d62 0xf746be80b102ba 0x182c48d86b1025e) (w 0x17a408b81db044a 0x6cc0b3873f0bce 0x2c647f839b07ea 0x27d404980590b02))) (q (q (w 0x46209fc01d0076 0x714022873909e2 0x6343f987af147a 0x2d2c4a681030226) (w 0x17a448d81df07ba 0x284400e89f50b92 0x1674049814f0736 0x16447f813f143a)) (q (w 0x166c4eb8bdd0076 0x16447f813f143a 0x7601d8a1f0076 0x7417c88011a69) (w 0x1163a3815a8077 0x1f143b68a310cbd 0x2144424810d01fe 0x143c528883d0782)))))) (q (q (q (q (q (w 0x24e137837280b3 0x276a081c3a50479 0x7436f411397b2 0xf0c021403b8076) (w 0x159a08cc5811312 0x1a4c37484f509e6 0x3d0c06b413f8c7e 0x2654366813f1416)) (q (w 0x14d43158d37103a 0x1c5c1e18f1302d6 0x46448682cb19da 0x46600e89890b02) (w 0x3d041c381b50761 0xc9c57b8de50e2a 0x742c080430d56 0x1e5c550890d0a6a))) (q (q (w 0xdc4e2807102b2 0x271209fc01d1312 0xa1403d415b9e2e 0x56c03dca8d192e) (w 0x7cc084813f1402 0x27d42c0811911fe 0x46601d853511b2 0x46203dc53500f5)) (q (w 0x201208cc01d1d4e 0x3404062413f8642 0x7f407340c587ce 0x464329809281cf) (w 0x26242c0862b11aa 0x24e486801d0076 0x366a062c0a50189 0x9dc1318d930116)))) (q (q (q (w 0xce47574119921a 0x56e48688d50786 0x10ec0aec31f1165 0x10c500815b0ca6) (w 0x4442c08ea711aa 0x164447f83c311b2 0x26244fa809313ae 0x24e486801d0076)) (q (w 0x5cc5df83ed03ad 0xefa0adc90d040e 0x176448d8167840e 0x165c47f801d1312) (w 0x56c544856482db 0x171a0c6c90d1982 0x1a320dac27500a2 0x9dc2218ac90282))) (q (q (w 0xe24137863102f6 0xd246c9874307c2 0x14d40da828d024a 0x7163f185790672) (w 0x19cc14f824d0ca5 0x1a320ebc90d04ea 0x265431884fd09ea 0x1d0c0bd83e10712)) (q (w 0x75c14681250692 0x1f8c0e2856719ae 0x59c29a80370af2 0x3d7446b41c58672) (w 0xa7a0ebc9c51166 0x16e413b84a1005a 0x7ee19c87011416 0xb8c0eb821d01bd))))) (q (q (q (q (w 0x6d414e86530ca2 0x19cc229805500a2 0x7ec310856704ea 0x59c48d81e70a6a) (w 0x157a06fc90d0672 0x14d406f8cc11512 0x7ec6f340df921a 0x1d6c31041b58a6a)) (q (w 0x37c66b81b51982 0x37e19c89f502ce 0x364c0dac2770fdd 0x5b44eb81c501be) (w 0x744c485810672 0x28742c7859711fe 0x37343ec40df93ea 0x1f8c310856707d6))) (q (q (w 0x56c1038535006e 0x1db400d87e882db 0x154409828d0f8a 0x114c0ec8151171a) (w 0x9142b383eb1112 0x26ac50880710cc6 0x156120891b0a6a 0x280402a818d1389)) (q (w 0x246c103815b02da 0x17242fa85f70bb2 0x275c00e89890b02 0x1562cb88ff0b1e) (w 0x14d40dd85ed1b99 0x5b6673856682a3 0x81c29580a70649 0x39c459418d921a)))) (q (q (q (w 0xfac0b68d01031a 0x14d40a88a0b0cba 0x39e01b89c5040e 0x4940ad82d307c1) (w 0x39e3f180e7051a 0x5dc27d82d11329 0xfac2b3895703b2 0x27120a8c2070a6a)) (q (w 0x37343f741c59982 0x23fc29a81510c42 0x26242c789d70b2e 0x129a0a8c581003a) (w 0x1620ebc5ed0bde 0x271202cc06b03fa 0x63445980591566 0x54468081d70c42))) (q (q (w 0x280429a89ab1422 0x23fc06f805501ce 0x28742c789d70b2e 0x744c488d90126) (w 0x2f3c01d858113ea 0x163c4eb859711fe 0xec4fa8093143a 0x39e71682b280d7)) (q (w 0x27d42c78bdd13ad 0x54601d8093143a 0x282c335861b04ad 0x13d437241d78e02) (w 0x20bc317863109fa 0x5ec1f08389103a 0x4941a4874301f2 0x14d43f181d7051a)))))))) (q (q (q (q (q (q (w 0x396c0d741d7921a 0x87479580a1075e 0x712004c1370012 0x284400488b300b2) (w 0x21344e140099356 0x3dec3a984a30f86 0x1c043a8810d01fe 0x79c4d58a11007e)) (q (w 0x28633180710482 0x5ec2f884ff1e65 0x2841468099024a 0x164459821d067a) (w 0x246c4d58a1108e2 0x13ba02cc9f511b2 0x36ec54480a182f6 0x1644e285631566))) (q (q (w 0x335c0eb8a010012 0x26242c0806b02a2 0x23fc2c28593003a 0x163c4eb85350b2e) (w 0x24c50e80df00aa 0x243401d89f511b2 0x2582004c03b143e 0x371a02ac5e30bce)) (q (w 0x14d464b85551852 0x275c1388059921a 0x28742c088ff0b36 0x2624004874b016a) (w 0x2434734406b803a 0x2624004806b0127 0x30ca035c471003a 0x6ac2dc86eb09a6)))) (q (q (q (w 0x160447f859b13ae 0xce43a580b5143a 0x45c293801d1312 0x2624049800900d6) (w 0x36c2035c009003a 0x14b44eb86190b36 0x2d450e8581002a 0x310461c40df8e96)) (q (w 0x182c50086930482 0x2364505805900aa 0x16dc47f80b5143a 0x9a09bc74b04e2) (w 0x5243a9809b085e 0x1ef43ef8153028e 0x9044c882d90f2e 0x178c02a82cf1402))) (q (q (w 0x22cc09b863f00b2 0x2c4c138891b03b6 0xe9c4eb82150b6e 0x160447f859b0212) (w 0x1d2c05a8a1d1356 0x37c4e2806b00e2 0x2364004801d1312 0x1660bb8956804f)) (q (w 0x293c16186af0599 0x19043ff879702fa 0x22cc02c891b03c6 0x44414c8615132a) (w 0x28043d0861b0cd6 0x8842db89d7081e 0x24344e288d90e96 0x1e5c52782cc8137))))) (q (q (q (q (w 0xcf445981e30c82 0x246c29386ad0dd6 0x186c04d85e9022e 0x103c50081ab0cd6) (w 0x8842db89d70222 0x37c4e2806b004e 0x16044c488d90e96 0x232a013c009003a)) (q (w 0x9045c1406b9d4a 0x2e7c47889cf074e 0x2a042388b1503b6 0x1ac6d58b13008a) (w 0x88402580b5175a 0x16f400685270c32 0x9c00487450a42 0x166c477409b8b02))) (q (q (w 0x2d45d6806b0136 0x2a0411084710096 0x149c30c8b9f008a 0x160429085bd001a) (w 0x219400480270e8a 0x2600e802705f2 0x155464b863b0d21 0x1a6c76089d70a6a)) (q (w 0x345c7a040278b02 0x23fc2c889d70aa6 0x2bdc1e186ef0e2a 0x3a9c4c485810086) (w 0x10942598a0a808b 0x325c2a980fb00e6 0x16044eb85350aaa 0x1ed447f406b8012)))) (q (q (q (w 0x114500806b0b22 0x2450e8ea7004e 0x24344fa801d1312 0x165c31388fe804f) (w 0x262400489f5004e 0x1d2c2db4027803a 0x2874113859b13ae 0x744c48009016a)) (q (w 0x1d2c0c04045804e 0x2624013804511fe 0x2601d8009003a 0x6c200ec08b054d) (w 0x9e0b3832b0642 0xee1b986850819 0xea022c90d07d6 0x136420a403b921a))) (q (q (w 0xec32988d50d66 0x14d41fa8ea70672 0x14ac609406b921a 0x1acc29186cf0dce) (w 0x194c1f4840311aa 0x8b4035803b121a 0xce41fa8ea7008a 0x66201dc90d15fa)) (q (w 0x142c28787c71996 0x2c842e685d50f5a 0xe9c4cd8a33111a 0x284400489c5143e) (w 0x102400e406b9356 0x6c12582c500d6 0xd1c137828d0586 0xfac66183730692)))))) (q (q (w 0x6e486833900c2 0x7cc00d86d11235 0x4244fa803b143a 0x11200ec8d911fe) (w 0xee19c83f51d4e 0xa7c11680770d05 0xce413b84a115fa 0x7401d890d0b72)) (q (w 0x7456d8a1c803b 0x27d446c88ff0212 0x188413a8370803b 0x1e4417687430496) (w 0x1acc0d181a7033a 0x2bf4206865311aa 0xce41fa83c31d4e 0x1dc90d003a))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8412152194057900466201),(1,38387453493361538668937248),(2,36573843402999164714557457),(4,118205553811509),(5,15504023604),(6,14631420108),(7,16711311401),(8,12953264180),(9,139103322218702),(10,123709488275657),(11,633901773121827542679292543016),(12,4362502177),(13,2765585079524199887588364792213111761927381012),(14,5030592243830098065645955960971304),(15,633901773084888983893466415188),(16,1207024627612819469),(17,212523987742980980700956184073507477238047535863595024),(18,337595834091463480866841962982755514359849),(19,106113543675944),(20,8117414157133615931525),(24,66800826099900788803485832),(25,905309847033118865),(26,2799066147986894791331911963036175998576132229),(27,15369674953),(28,7933005262641920417940),(29,5132063715691137033524232451432488),(30,7231862353554964619397),(33,9335083946570597466176),(37,75263749806794126671413301),(38,7674638256168252833927),(41,126455045546025),(42,8449622218285445210325),(43,532374667869707735173251375129),(44,999919526752805021),(47,89464348038143194538647559),(48,106113543495720),(49,446468079780808867878734050117595882135570),(51,10330415394599735599109),(57,69823399142047373216219256),(60,905303799182205054),(61,626464158731540552630691627061),(63,110510113611816),(65,79723788017704),(66,63776814436900834930475153),(67,139099831173160),(69,110510113595432),(70,7084410015747748888629),(71,110513871855761),(72,614084153359024889931694931984),(73,15101075613),(74,1139534415213011101),(75,7379346223155702169641),(76,7379382251952721133609),(79,1013427027905249413),(80,532375879526001287322599063699),(81,7674624745369370665000),(86,344406965854521546704351475561605421473912),(87,539806844750443868921613393960),(88,344406965955945976841425411006790824894517),(89,1139534412393979956),(90,16980385985),(92,1950094376336334873),(93,170161290184098410164844868781086121123865),(94,5030594722128839932375007329001525),(98,2765585081352578075338802727429244543545933944),(100,77380034145970576338575513),(101,549707644132965457774102315142),(104,3579051189256885346329),(105,257515709381282286892631638024),(107,8781690634858913194150),(109,532378297340395715772730220597),(110,968391030826279047),(112,1153045213423575185),(115,34714098604284611795319531371762158008762554777608),(117,1139537160098857056),(118,42041886241351398968386895016270815285),(119,1531274456545304595),(121,589390163151597349977310011418315700977670),(122,74961518351890469444583448),(123,191584598336989386358698346601879055250185081739190312),(124,945858736622305427),(126,564565643469665737512478556181),(129,11363757328498583478292),(131,4685909890617405841433),(133,702645113209921557),(137,1135023662786420829),(140,614088083364251988432387481640),(141,41875732731974762103595216420435664949),(143,109959283499049),(145,86321663205428),(147,117107988783156),(149,86321931657268),(151,139103322087612),(153,117108257234996),(154,86321663090740),(156,9150287705672744706081),(157,117107988668468),(158,5756068780064155664437),(159,1153027620096827432),(160,8486484173537817460935),(161,7822122130718134927413),(162,1026937826451808308),(165,11073994836),(166,23112771389362807816509937938915752949627658608681),(173,67103500515377185572495507),(174,5030394144708429722278157502062612),(180,8560329699926614810760),(181,1153060607526183069),(182,67103316034424000394551431),(183,8302025743298309914783),(184,31133566403657354145243156),(188,69521425950594337068081193),(191,968376734893375635),(194,981889732597473426),(195,118211795263540),(197,1040449725382860936),(198,66498484113156975319195783),(199,117108995465268),(200,5132066191571215694359525724192821),(201,63144820480370397701593152072028954656),(202,102768029760202190591795225),(205,2821381865111109442285259161529045948752732213),(207,9335020879131438194833),(208,76472860116370243817037981),(210,76473745560084128715243605),(212,127008023060627),(213,16644882552),(217,1139534415682830551),(218,1116984525332611112),(221,74961924243313238510051448),(222,76473265944715673285705885),(223,990910129816895557),(224,32946918298147842523758608),(225,4685909879624235917343),(227,9335020881332541841565),(228,5132066191873631625730361089499177),(230,9445602264933595340945),(231,2072825),(232,75263565276273308045811753),(234,2821381865111109442285257980748243808274415641),(240,64987585124560023427915816),(245,102266460979240),(247,77380587521265688409940052),(248,1139532215585316948),(250,126458870620256),(261,15503401000),(266,9445746393867244544159),(268,25579100035155912076451119256542970342274922618920),(273,527422910147685073133490962473),(279,84627943648315083336130577),(280,1878069770868924493),(281,2398346968101550194705),(282,106110992842804),(283,136903627702419),(284,1139536613296578748),(287,89464348029149190027550728),(289,1603336997580382213),(290,38458527424158211045831335391512132834218817601561),(291,76473081517824926968938653),(292,9060122664),(293,95118829854760),(294,125905692565544),(295,90718635196456),(296,5111711971772292256281481385705525),(297,69823915677937124003561619),(298,95118829854772),(299,1044962122311327879),(300,3568292112821534112499934936021202642653323305),(301,9150287690829337894965),(302,774709854475821097),(303,1026915284114505769),(304,657605269384101928),(305,571997214338024122295244988456),(307,30528513220547232219209748),(308,2150190453584585897409895756611588),(309,1153060607525888052),(311,11745419304),(312,1153045214430683343),(313,127005338173480),(315,15503515688),(316,5132021627240958690707956233904281),(319,76472860120872193237770402),(320,1035923583015108649),(321,12987070831177366765599),(322,127008023158985),(323,19647332235236435579535368),(326,80273342496888),(329,123709689569425),(330,13909408028264029921305),(331,548888),(332,9445746397714998370461),(335,1044931881714614312),(336,1040428281952796712),(337,107602810561788808515723305),(338,968387730009727121),(340,14227923028),(341,250085953045702788528489005064),(342,1117012568382709880),(344,17614096561584327188257083269163991089),(346,11806488233050628382752),(349,309517049787042104611669819408),(350,1153060607593242676),(351,138555311251631),(352,86321931624581),(353,102266259734690),(355,96725429056282854917668884),(356,1013428127953821748),(357,76473708644076886600949880),(361,8449613206687674048671),(362,29319845709414272392757277),(364,11363757328497979400217),(366,1139534415682830537),(370,70126147164355527891656745),(373,1139532216391024797),(376,89464237222577361268318233),(378,1139540462862303411),(380,2040039),(383,4464580475937112850464),(384,70124671208640358487703592),(386,126453703295017),(387,66498484090637877402304657),(388,292678064313149145247578992153821732462724),(389,67103315809226976193020038),(390,15571148975),(396,3122269042073628697510251163484095463016357913),(401,16711753768),(407,11879686184),(409,8707732500884695056524),(411,9334921792792877588520),(412,12953460776),(413,11879456808),(416,1466420),(417,8523364146483743998084),(418,1040449724912885926),(422,544992735691186196),(426,1387137824704372755),(429,12953436332),(430,812125239503877955159625072648),(431,10330505465492771381255),(432,1004420928095117408),(433,139102986444852),(434,97867541938228),(435,846774597487591476),(436,103365100077108),(437,876630),(438,1044925283235307560),(443,1860056472475123774),(444,12885893184),(445,229253879308365),(448,11806479192864413949969),(449,633895122037026301273017188392),(453,138546787024920),(454,9335169515514481582200),(457,15975173130948329078804),(463,38387453479834795660148768),(464,20771641868173959839391464044267569183),(468,626462042926857258339456458773),(469,519972560299795235629690440237428496515116),(473,851275997957562420),(474,1139514621251829812),(476,869298642803392552),(477,106115556941876),(482,1008893188150665249),(484,139100905775156),(487,1135012671898640437),(488,9298010295745312423989),(496,990910129817288852),(497,12987476218915907665952),(498,139101173915720),(507,544759510679549850211432243333),(514,9150296712871999447073),(516,15638011944),(519,3726625148993387438105),(520,633893309312767016789217656989),(522,9335169515514951745656),(523,15385039467770274029593),(524,37782510914149167978160176),(525,136903425990740),(526,136354475270240),(528,950348591616016516),(529,31133566511757490439618580),(531,11363577191111498047513),(534,15089819494548301324294),(538,11806479192865621934111),(540,125907840344200),(542,30528956027997586175893521),(546,7379382258549992243241),(547,1031444175261311109),(550,1026932878649892996),(552,905329638645047431),(554,12027736550504854511622),(557,532378599793567362925697572997),(560,4464440867097980248089),(562,77379960318456386960351408),(567,9187446939738652795017),(576,126454038781976),(577,954878033323925636),(579,10330559516384881221654),(580,136899399245848),(581,1049465171444646025),(582,1245208),(583,8043685748527271575685),(585,8781690621112198930577),(589,106114751381520),(593,15053020595190753755202),(594,104464343310482),(595,981901830580838533),(597,923344037020311688),(600,896305396557455412),(604,1585320401457225760),(605,614076595801589187452196003871),(606,968361891352223876),(607,959379983817744517),(608,1639370194458026028),(609,968361891352223893),(611,64382863865779329877180469),(613,257513593465923039463133675537),(614,13134568225872584286281),(619,1135023664799686749),(621,1008924527857025182),(624,16980295806),(627,2398355975300804952081),(629,574473395282684437937206501401),(630,68916815457832183499653268),(631,8043748802220925706402),(636,25994524856627063637032964),(640,8781663611061588770958),(648,39553304301884672546131437626621137573016617820178),(650,13023815693936053395461),(652,12987079838376688607257),(656,1121520017039089871),(658,1040437629412434073),(667,12987079838376689000465),(668,12987079853770186940445),(671,1017935026518900883),(678,4612100396326914007069),(680,14698602655),(683,76473118393303623680966832),(684,118208238690457),(685,32946918338680239438708780),(695,27808430103891370167156744),(698,7379589433477626142761),(700,15638241320),(702,1878051627853062169),(703,123709689569486),(709,138555176222816),(714,12986944719391476154397),(719,9335092958719869878472),(721,16644751480),(724,1013431426018943109),(725,128108474212392),(731,1153045214095122592),(732,15638257704),(734,15101288663),(738,128108608430120),(739,1044941227563221032),(741,240188780772654411993527296020),(743,37782658519626953905217568),(745,1044962122311188520),(751,2150173131189928875084353894891550),(752,13422764104),(754,127008962355240),(766,12987079838376689000521),(767,633901773822803814731207671928),(769,69292256829491514750372750305224261685),(774,1139548160517742812),(782,15436906723),(784,9798992004),(786,1071984268623061157),(787,118210453282969),(788,13134568225872583925796),(789,1139531664957227170),(790,176477790969924),(793,4464566976132877197337),(800,693321382779867144933582512148),(801,574473699027114673195324973097),(802,123708011126856),(805,2039848),(807,563000534513197081),(809,106115691282594),(822,29319845655362830996938769),(824,36573585040478146920652820),(825,12751790120),(829,1040421683607961640),(830,905303798645243944),(833,91270539190406),(839,1035946126091026622),(842,25942836127355921462632722268036149248402267545620),(844,933473892937211103989964808200),(846,1212468),(847,122408425186410819356295234),(851,1639370194458083372),(852,1639378441399271468),(859,8191340761509711290521),(860,7121298999745717608488),(861,4612122919271846354961),(862,1135037413527748797),(871,131407076245678),(873,1031442526463230085),(874,68010194889077214766309509),(875,1153060607929049303),(876,7933059316283144814724),(880,65892360843259539224592424),(899,1387177408666705940),(902,130857454854184),(905,127008962560040),(908,9335043405928150999180),(909,138555311210682),(913,4612140917726900461600),(915,38388006895682649101434911),(916,1139534415213011132),(918,69521167673658756302053524),(920,136903425425432),(921,1139548160719028412),(929,118207835963539),(932,16711950529),(935,1751936540138848260),(938,1787965337157812228),(939,563000535318700052),(940,554662125221656728397125492789),(942,1823994134176776196),(944,2150158270771006118226982751887364),(945,12544200348021551439909),(946,229252201357332),(947,4612140932572992053308),(949,3514653),(950,3547445),(951,990909029500002437),(952,8486358055703807049769),(953,76170591758968490734878868),(955,3350797),(956,14362329209),(957,1134993975838253151),(958,127008761045032),(959,2109551357672841624852033526038545),(961,16912449639),(962,3547409),(964,4685909879623765975069),(965,16912449657),(966,968391031362986036),(967,2398355975300804935697),(974,3514649),(975,3547417),(976,127008962699471),(978,38387453493361539474243616),(980,27807507699133690547486740),(981,120960574332980),(982,3547421),(989,1589788262325731336),(992,3481897),(994,3547433),(996,1139547608680996916),(997,1783483730447679532),(999,62642404865037224442543075635033792537),(1003,1480779323962796200058800211902473),(1009,8449599695888791609477),(1010,12987070831177568526368),(1011,122060220711059),(1013,14905446628855839596585),(1014,983009019136208714960233242641),(1015,136354877923448),(1022,3547457),(1023,127558852821167),(1024,2040001),(1025,959350843269857414),(1027,381133864946563473257242248670869387993113),(1030,3449161),(1032,3514697),(1034,14942340130748496445506),(1035,3136252754899148898312),(1036,14610298737421724516418),(1038,106115355779234),(1040,262472305868950137102397882384),(1041,1013416029903380532),(1044,1139534415615606868),(1045,229254349103124),(1046,13134536690777708732457),(1048,3514709),(1050,954848891366023261),(1052,707149264137011326),(1056,11806208974137992618001),(1058,5030552625516973389041000359534712),(1059,8560329703775375245478),(1062,3514721),(1065,633901772863428978569955762321),(1066,3449189),(1067,37782658488106155097006109),(1074,15436611648),(1076,127008023134343),(1083,102266460979345),(1084,1753209),(1085,10330559509787811454981),(1088,7822140148965404893237),(1089,15385071003414905135145),(1090,229256563753020),(1091,123709488226502),(1103,127008492937417),(1105,1153045214094680209),(1112,711647910324084761),(1118,123709488275615),(1119,1697925783357923348),(1120,4686035998006323879967),(1130,139102986444973),(1136,968389382498754719),(1141,1035953266741813289),(1150,8560302679977648242821),(1155,70126110207823587592184006),(1158,163),(1164,8560302678328783478946),(1168,1387164214594281513),(1173,1040455222470844551),(1174,1139540462862344349),(1175,9335011874131408052381),(1181,7674633752569565028492),(1182,959382182841000069),(1184,99136381775375726545518600),(1186,1026930674324283433),(1189,139103724937380),(1190,11806208975238309601309),(1191,9445872500154502996125),(1192,14093967481),(1195,999905230819926170),(1197,118211393167519),(1201,1878069770600489028),(1203,1035946126091026566),(1204,16644751446),(1206,10201538584),(1207,86321931649169),(1208,9297843628468399939605),(1212,127005539819679),(1214,1067478469435760772),(1218,1013394038529761332),(1219,16711860310),(1221,113262449524879),(1224,1878056573977665577),(1226,1117012568181407864),(1227,549711270947254738864305225870),(1229,1711436584387518493),(1230,1040455223679312073),(1234,8302034745000006516893),(1236,1026930674659663941),(1238,1116972980930379896),(1240,76472675527316920062967965),(1242,1026930674659958889),(1264,1753174),(1266,17614238560735380225243086713983975468),(1272,2576128492272046993798201755557932),(1273,14899929235),(1278,544991083806138388),(1279,9445872497402972487732),(1283,9445746393866707402911),(1284,4464580475937247068192),(1290,905311496569036933),(1293,1139534415213011140),(1298,138555311210687),(1299,127008694264015),(1300,95118292983860),(1301,1556532),(1302,6383316631413488566420),(1304,3416445),(1305,4612122919271846379549),(1306,4612172460519766851664),(1307,4612172460519766851616),(1309,70126110248358183530209478),(1310,3383679),(1311,123709488226505),(1312,136903559995478),(1314,1387141674135953433),(1315,1387144422915022873),(1319,3416405),(1320,12986944728737324933137),(1322,38386973855492673059938324),(1329,127008023134409),(1330,12986944728738130567197),(1331,123709488251039),(1332,118207298977924),(1333,122060220735623),(1338,117656267980886),(1339,959379434061930643),(1340,1139534414273028249),(1343,262470492037476332793191841836),(1344,16711688264),(1345,14362280022),(1347,117110606028852),(1348,7933005284632488460420),(1355,1139527817807241364),(1358,1044947826982305928),(1360,3416373),(1364,1535774206540029981),(1365,382843355278901268),(1366,1607840598483181641),(1369,118211594494087),(1370,10330469437794794242065),(1371,1139479978447175704),(1372,106114818818207),(1373,725163659088871452),(1374,16980582625),(1375,123709488152735),(1376,9335124485567065891024),(1378,7010483411371183726734),(1379,15385147560759206092853),(1381,8781695137908314874032),(1382,4612122914324513988633),(1387,66498779337604652276875317),(1388,126457260007496),(1390,563003283292266521),(1392,169882935853116),(1393,4612100382582011887636),(1394,37782658519624205663019028),(1395,1265567026333163540),(1396,118208238657671),(1399,176475643224084),(1400,905311496300560529),(1402,4612100385331395133472),(1406,139101174251680),(1410,1044952225297277064),(1412,11806208975237504294929),(1413,11806488200064138469401),(1415,257511175503540295367743766536),(1416,1040457423105220809),(1419,206716306792489),(1423,4612122919274463854624),(1424,4612122918174146920480),(1425,11007066164),(1426,12581147876616525348872),(1427,1139531116677685405),(1428,9335097462319832735945),(1429,1139514621251829917),(1430,13134550210372281212969),(1431,229254349103172),(1433,1044961021390258340),(1434,124259512541371),(1450,4612100396326712680473),(1451,414377898989232148),(1452,4612122914324849532953),(1454,1153027620096680081),(1457,7785431311701242953865),(1458,67101803230257777208451229),(1460,10330613552982870114321),(1461,12617809972),(1463,1387155418031357977),(1466,123705595469972),(1467,2576106207839370768051042945015828),(1470,9335065901383682261044),(1473,18135842811238431282331656),(1475,2040037),(1476,103366039478324),(1477,120960574529683),(1481,29319845686869884097691656),(1484,864776896871931929),(1485,11806208974137992667153),(1487,16711983329),(1488,1139534415213011077),(1489,12953313332),(1490,129757876101284),(1491,154487558414356),(1492,2629913),(1493,64078898173705923850674229),(1496,633901772789637514069055602741),(1497,1013429776952729726),(1498,15436030054),(1500,10330505466592283009046),(1502,89464237222577360865640456),(1504,62870636653085369849487502),(1505,126457260597391),(1507,169335864131637),(1508,89464237222577360865640473),(1509,137454121820307),(1511,117108659953811),(1513,66196547783641049131622548),(1514,87421443252360),(1515,68725181423645),(1518,14899929301),(1519,113260906021007),(1520,16711139415),(1522,16711860350),(1525,113260906135695),(1526,2040009),(1529,12987070831176427577376),(1530,14430150854),(1532,16712007905),(1536,2040033),(1537,25994340227052891329839108),(1538,14430027923),(1540,1126026365982359730),(1541,38388006873149807557607455),(1542,102762421323924269040902169),(1548,32038895664264827462058000),(1549,38388006873149805678551069),(1550,1878069767647240212),(1551,91819959591047),(1555,1153027618351874100),(1557,9445746393866908729503),(1558,1153045214095073440),(1559,869298643609600052),(1562,3481957),(1563,10738671749),(1566,8707854109071897624645),(1567,221519073579203887520513756599410993112634187405393924),(1570,1035937873579024425),(1572,8302025743298712567953),(1576,127008962560166),(1579,15503605895),(1581,8191129076934062088337),(1585,1433652),(1586,1139548705978073140),(1589,12886114356),(1591,1040455222471213192),(1592,6494006103054195196039),(1593,127008023158919),(1596,562996686222499865),(1597,1135011021691519029),(1599,12544240884268099248148),(1601,9298194926832661831741),(1604,68916630976878448095764628),(1606,16711950537),(1611,120960574963845),(1613,1265562078530797588),(1614,27808430103891370167140360),(1615,8449631216137508806790),(1617,1044962121573064870),(1620,1531292599292960788),(1621,1589824000480419869),(1627,968361341596360756),(1628,11806488200064943775769),(1630,12986944727637813633041),(1631,1153045214564942025),(1633,12953469087),(1634,1116998818513453086),(1635,15235473606),(1636,4612068860134003310621),(1638,12987079838376621940768),(1639,127008761307337),(1642,12986944727088862855199),(1643,123160269267102),(1645,3579091739247865233428),(1646,1040449725382860933),(1649,990909026278645893),(1650,118211795296391),(1652,106113543643284),(1654,9445872513898264404125),(1655,139101174136884),(1659,8560329705424642711685),(1661,96725429056282854917644313),(1664,9150589481488032718968),(1665,76473708644076886600966264),(1667,99135643833552435346219033),(1669,62871559003799854209179781),(1674,10330613570575056158737),(1675,14430126287),(1677,12987070831176964505632),(1680,9445795942808457445521),(1681,117112082899092),(1683,1071983719337238694),(1684,13134545706772720951337),(1685,74961555258889419034435704),(1686,14647012049144898576388),(1689,138552827412601),(1691,139101979811997),(1693,136902083600448),(1694,262470492148165809933201719312),(1697,1139527817807241369),(1699,1139528917520195737),(1701,8560257636834548449415),(1706,1359924),(1708,1013428127148531847),(1716,87971199082548),(1717,8302034746649542385821),(1719,1884281),(1720,16980582601),(1722,954848892909838389),(1725,11806353092076257116189),(1730,11946737727),(1731,14899962071),(1733,1139538264174731440),(1734,1013416029903388724),(1737,1360019),(1740,1139534415213011092),(1744,27918278760),(1747,1008928926910234782),(1748,139104932593728),(1749,954848886466486293),(1751,36572699452641923228180500),(1756,12544348975607361216585),(1761,15033376864),(1762,8191322730618124664967),(1766,1040453574143393927),(1777,8782540869556344792471200375939080),(1779,68916889244808478203641988),(1780,1878047777884643353),(1784,250091696365773224897927086088),(1786,2150098845719447346883892655210500),(1788,56494056015493839417948360825565659140),(1790,14905541226988472623148),(1796,3568263527607189246879915393821370851401130001),(1803,1711473419906539573),(1804,93091014645392451370721300),(1807,1139536614907257008),(1809,12953469100),(1810,3657466509564507952499007104742907191694065672),(1812,119688268305299409180672066),(1813,9335079443514820132892),(1814,1387177408666705956),(1818,725163654659670032),(1819,141304223744096),(1820,129757876101316),(1827,9150287705672744869909),(1828,14905446628856040955950),(1836,105014904504479),(1848,15436070999),(1850,9150598491985956544632),(1852,1139534415548121233),(1854,84626320150167019860426769),(1858,1013431426018943123),(1859,125907840344228),(1863,436895897461628957),(1866,2535563671855448907461402672087084),(1871,27808430090378922017587208),(1873,37782658519637950900740149),(1875,141304223694912),(1876,9335169517714511872120),(1878,8560329676284295921823),(1881,702630816807034901),(1883,3726625148993387438100),(1885,99135754568056224505733137),(1887,10330613552982870097937),(1891,1878056573507805204),(1901,314465182650125865319953457184),(1902,41210530509533317509903960959219826808),(1906,1139540462795194525),(1910,15503556767),(1912,11806488200064071442464),(1921,10330469431197724491796),(1926,8412417914134711410709),(1927,1859774),(1929,1153060608063275196),(1931,30528070408617470642561044),(1933,9445777927860393476271),(1936,4464440851152645595156),(1948,1139534415614607388),(1949,1026935627428962436),(1951,89464347903048400192700433),(1952,1031444175731146949),(1953,9445872503453373489309),(1954,36573843402994766265679897),(1955,8194885799887723414043628885344281),(1958,127006546428066),(1959,76472970819349935096955080),(1960,1387212595857367081),(1963,1139516819469754521),(1966,9150485859658302169097),(1976,30527775260712291088408584),(1981,15089733919008555704326),(1988,122406174444903459155230726),(1989,127006345150599),(1992,4612172460519162552345)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2756100 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1162df85ad0019 0x22cc7ae850f1725 0xe943e5406b938a 0x92c1764077872e) (w 0xd241ad86210156 0x19cc1b9836f04de 0x282c2dc870c8137 0xc06fc7010d7e)) (q (w 0xe3c350809b07a6 0xce42ec8727146a 0x143c013891b03ce 0xe4e28a1f1166) (w 0x1ae41e980df0f49 0x287c013891b0bb2 0x37e08c87ee8137 0x37c01b8cdb13ad))) (q (q (w 0xe3c2ec809b0006 0x246c0f38a1f0e4e 0x362001c009004e 0x1dd403b8021016e) (w 0x3d742878d151a5a 0x79c4d58a11138a 0x37a010c10d1166 0x4444eb8021006e)) (q (w 0x1e7c3c2809b0006 0x146451b838f10a2 0x17640f380090e4e 0xe50f80271236) (w 0x10fc2568457091d 0x2872010c4bf0116 0x236400e803b0006 0x293c6fc400393ea)))) (q (q (q (w 0x27c200ec8490a2a 0x33ec6bd86010b2a 0x1e7c55087fb10a2 0xe6c0ff87970f3a) (w 0x300c07887a8804f 0x3c0c0ac804100d2 0xe6c0ff8789004e 0x242ae8a1f0212)) (q (w 0x262447f89ab1422 0x27144fa88d90006 0x18040c986068077 0x1e7c51887fb10a2) (w 0x2ba020c7970f3a 0x51c3eb4069964e 0xffc0aa815905ee 0x1e9442887fd0f3e))) (q (q (w 0xf742ec85190732 0x279204dc1ff0386 0xf5c1c985cd0baa 0x223458f8b2107b6) (w 0x28741ce872515ea 0x1ac04d891b00d2 0x7fc4d58a110012 0x13e423d40b7938a)) (q (w 0x212c3cf880d1a2a 0x3d7465e850f10a2 0x15740dc80691166 0x55a06cc9c51356) (w 0xbdc3eb87cb1a5a 0x21443fe879f1616 0x14641cc83910f4a 0x7fc0e183dd0bb2))))) (q (q (q (q (w 0x17040df80d881bf 0x22cc2d680ae81b3 0xe74590850f01ee 0x246c06c8a1d0e9a) (w 0x3ec08680ff01be 0x26ac5088009016e 0x27144fa898903fe 0x109438c40af943e)) (q (w 0x265402d80a7193a 0x81415286e1071a 0x287c04d891b0aa2 0x4445ac806b143a) (w 0x26ac00480af13ae 0x27144fa898903fe 0xee46c80030076 0x2f7450e85c91465))) (q (q (w 0x287c3c4891b1a06 0x275a04dc98903fe 0xe6c004809b16ae 0x28204dc1091312) (w 0x18842b1812514ee 0x23fc29a80211566 0x3d1a010c90d0136 0x14dc25b869f0562)) (q (w 0x153c3008607199a 0x1fec42882c7084e 0x1e743cf8aa1149e 0x28608881ff0f2e) (w 0x1ff41c9869f1e8d 0x181c419850d01aa 0x300c00e80ef0c02 0x121c0ac805d00ca)))) (q (q (q (w 0x6e459380910142 0x26ac50880090aba 0x2874088847103fe 0x295448d401d96b2) (w 0x44450f801d00bb 0x7fc004802113ae 0xec04d88ff1312 0xe00189f511b2)) (q (w 0x246c4c4821110a5 0x287428c80271d4e 0x1e7c60e8851143e 0x172c0ac85c90f2e) (w 0x244e2806b00e2 0x7cc00189ab1422 0x243446c810913ea 0x1ec68b8414803b))) (q (q (w 0x8647f801d0a6a 0x28741d38ae105b1 0xdc50082410042 0x236400488ff003a) (w 0x79c5bb401d8006 0x2434497891b143e 0x29fc178855a8043 0x40c383872117e6)) (q (w 0x2a8451887c110a2 0x17543cb879b0f3e 0x1c42e581590b9a 0xee1f581cc804f) (w 0x5b468085bf0319 0xa941f5845b051a 0x22cc1038535179e 0x9c035c1fd00cb)))))) (q (q (q (q (q (w 0x28744d58a11143e 0xc00e89c50042 0x1ee00488d913ea 0x246c0f38027143d) (w 0x27140108a1d00f6 0x23644d58a110012 0x8600e800313ea 0x2acc47084bf0c41)) (q (w 0x282a013c535179e 0x1ee50f8701050a 0x287a010c9890042 0x2144303850504b2) (w 0x5643ce879f0ff6 0x244e280710b96 0x2460ff89ab1422 0x246c46082cb1439))) (q (q (w 0x840488a1f004e 0x7400189f511b2 0x76427d85668043 0x2f4c2df8d01001a) (w 0x2c84425838f048a 0x271429a80090c0e 0x192048cbcf0372 0x3ec1f580910a1e)) (q (w 0x24bc50e8207138a 0x2624035890d1312 0x33b401a844c80cb 0xf0c021892d07c2) (w 0xd669b85c11d4e 0x142c380845508f5 0xbc426086a70932 0x3dec43180771012)))) (q (q (q (w 0x20345dc81491a5a 0x212c1d2879f0f8a 0x14643938a3710a2 0x79c038810d0bb2) (w 0x246c01a8a1d143e 0x242ae89c500ca 0x262407d89ab1422 0x79c3dd8518806b)) (q (w 0x27d403d80348087 0x181c2fe8258806b 0x9143fb884b0c02 0x242e08a1f179e) (w 0x27140ff89ab1422 0x1ff412c40658372 0x2c8458f888d0a0a 0x287c035c39d0e4a))) (q (q (w 0x28440048065143a 0x1964e281ff1356 0x10c428814901e5 0x287c021c1ff0a32) (w 0x271403880651236 0x1964d58a110012 0x287401388c11235 0xd40328a97143e)) (q (w 0x7401080fb01fe 0xc4fa88d90a6a 0x865d38640803b 0x1960f980358222) (w 0x8e401d815d1401 0x19408880d1071e 0x287475389890012 0xc46c89f517ae))))) (q (q (q (q (w 0x287a03bc01d13ae 0x27d403b891b020e 0x1de00e89d711b2 0x19403b83f50135) (w 0x275c4fa80030012 0xea032c8d9003a 0x1de4c48ea70786 0xb40ba83330585)) (q (w 0x24ec2228099035a 0x14ac05386ad009a 0xb6486833d0956 0xa9403dc5510019) (w 0x2874566838f005a 0x7f448d88b300ee 0x280401a81db03ce 0xc00489c5081e))) (q (q (w 0x236400e89d713ea 0xb64c4806511fe 0x156a03bc3eb038d 0x181c66684b70baa) (w 0x21442a787210fca 0x1e5c3cf8a4f1462 0x3a468580c48123 0x16c298833d0956)) (q (w 0x44475f81591166 0x24204cc90d040e 0x2404c87971d8e 0xe9450f81111356) (w 0xbcc39c4091959a 0x124c14586bf1832 0xa0402d823b04ba 0x3042558e8704ca)))) (q (q (q (w 0x74c2e48d011572 0x224c1f589570692 0x24500857d0f7a 0x114450f88d91422) (w 0x21140b982071a16 0x22cc2988989067a 0xbcc17b87388133 0x99402d828b1832)) (q (w 0x17246808ab90956 0x1ef444989570692 0x5cc04c82411d8e 0x22cc298833d108a) (w 0xe5c1d2809103fa 0x287c03b8a1d159a 0x4444fa80031422 0x23fc46c801d13ae))) (q (q (w 0xb6016898900ca 0x287c28c857d1091 0x27d4004802d1236 0xb646c801d13ae) (w 0x2b201ac1ff0069 0x67c03bc2a5071a 0x20aa048c2331166 0x22ca04cc1110012)) (q (w 0xe3c3cb8ebf00ee 0x287400480350122 0x17404c811116b2 0x23fc01681ff143e) (w 0x744eb811100ca 0xc4fa88d90012 0x1bdc02983748007 0x3200ecbc30ace))))))) (q (q (q (q (q (q (w 0xb0a016ca3f0b7a 0x24345954035921a 0x17648683b280a7 0x309a032c90d185d) (w 0x24341da4077921a 0x26648684208123 0x2bf204dc90d1039 0x243427740ad921a)) (q (w 0x2de48681bc815f 0x194a060c90d18c9 0x243472c40c5921a 0x3664868d8c81ab) (w 0x3ab206fc90d16c9 0x243462d40e9921a 0x3ce486862a81df 0x3d5a07bc90d1361))) (q (q (w 0x24347a64103921a 0x45e48689fe820f 0x94a08cc90d1231 0x24345b14125921a) (w 0x51e4868876826f 0x2120a8c90d0961 0x24344114085921a 0x556486827e82a7)) (q (w 0x1b620aec90d1511 0x24342084167921a 0x3b648680ec82db 0x7aa0b9c90d04c5) (w 0x24341dc4175921a 0x5f6486830082f7 0x2874004864f11fd 0x23640018989016a)))) (q (q (q (w 0x1db452288d88303 0xe9c0048725111a 0x26240498180831b 0x2f42b041818006) (w 0x60400189d70a6a 0x6765aa89d68327 0x69e2d980550365 0x8bc375833b1165)) (q (w 0x37a475487970a36 0x1aac0d389d7002e 0x23640c080030e7e 0x246a0d6c579138a) (w 0xc0048c0b117a 0x60447f839b0272 0x28740ce81af943e 0xe6c46c8009035a))) (q (q (w 0x30320d6c18111fe 0x6c646c89c51552 0x64a0d7c1af1439 0x23fc0d68a010362) (w 0x5a0c9c1810012 0x6b62dd80950e7e 0x2429a85b515ad 0x6740c0839d0006)) (q (w 0x240d6819d943a 0x64c46c81810006 0x10ac64d8218835b 0x2404a89d70222) (w 0x6740c0800311b2 0x240c981ad1402 0x64e4e288d90302 0x6ca010c02113ad))))) (q (q (q (q (w 0xc0c085b3017a 0x4e40848021035e 0x64c0c0800911fe 0x66c50f402191b2) (w 0xc2dd809513ae 0x840ce80210302 0x8646c81810012 0x2f459486f30ac1)) (q (w 0xc0108181005a 0x155a0c9c0210b56 0x1cfc36b8d8b015e 0x5560aa8a3a833b) (w 0xcec11585e905ba 0x10242ff8193033a 0x6041fa873f0a5a 0x64e0018021002a))) (q (q (w 0x23fc0c98c791439 0x2364001801513ae 0x16ec0ea41938042 0x544eb818111b2) (w 0x64e0c980030042 0x64c0d6c7571439 0x275c08881810012 0x23640018021002a)) (q (w 0xc0c08c86ce8327 0x387c3408b111582 0x6be00180210a5a 0x1ddc0788e7d0139) (w 0x1aa442f88670e9e 0x18a4218843305ae 0x19d45058d2900be 0x90408889ab0ca2)))) (q (q (q (w 0x3aa405e82dc813b 0x65c0cc809d0232 0x1f0461a879d0ed6 0x280470c87df0fc2) (w 0x444004871d035e 0xc010801513ae 0xe6c09c819311b2 0x23fa04ec18111fe)) (q (w 0x27604e8a1d031a 0x275c0c085bb0335 0x8404e8a1f002a 0x275c08881ad0006) (w 0xc0c08021002a 0xcda001c00911b2 0x12ec48d820d0672 0x49414640218006))) (q (q (w 0x13b464b8072813b 0x7600e81d880e7 0x7205ec1310da5 0x27cc2de820f132e) (w 0x1ca078c5651786 0x272039c535082a 0x14d443481bb017a 0x2f606e8966813b)) (q (w 0x92c05186dd06d9 0x7dc31083d11166 0x18400d840b0826 0x45419c8021143a) (w 0xd241f5820d11fe 0x12ec48d8cc3068e 0xb9c638401b8006 0x31ec1e888b30502)))))) (q (q (q (q (q (w 0x28742e4840b0d76 0x6c081801d0136 0xfac6618373068e 0x275c25d891b041a) (w 0xc4e288ff017a 0x8620a88d48037 0x33a40b18da719c5 0x1db41ab80fb0446)) (q (w 0x3744fa899b111a 0xc5ee85351a2e 0x9040108a1d074e 0x14d404e8d171402) (w 0x6c083820b11fe 0x2802010c00313ea 0xba41708ba515ca 0x40c2928a1d071e))) (q (q (w 0x275c08a84bb1236 0x6c10581070042 0x23fc001800913ea 0x275a00dc989138a) (w 0x89c3a585b704b6 0xc00d80b5143a 0x2c450f401b9312 0x962010c0030b66)) (q (w 0xb5430085fd0fea 0x4540fc8cab1056 0x6ac105800280c3 0x154427b80728137) (w 0x275c5ee809d17ea 0x287c0e180611236 0x271450889ab0012 0x27d447f801b0736)))) (q (q (q (w 0x1ce001809b0356 0x28444d5800900d5 0x26c47f81f9138a 0x1cc50e89f50036) (w 0x77c6054073943e 0x8448d8a1f143a 0x23fc1cd8009117a 0x322010c01b00e6)) (q (w 0x287c0588ea90d92 0xc039801b0e7e 0x19ac599409d8356 0x2b8c50084250476) (w 0x265408a88570a9a 0x8451385bd13ae 0x23fc1cd89c50012 0x6ac00d809b00e6))) (q (q (w 0x190a00dc09d143a 0x1a0421c8e870112 0xab409b818a8043 0x1ce0d4855114c6) (w 0x298c26d86f3199d 0x6ac039809d88ba 0x28e001801b00e7 0x6a44958cdd1359)) (q (w 0x6c051852d0356 0x1adc4ca401b8006 0x14f404240a39a02 0x378c41540b18e5a) (w 0x80465e88511092 0x1be32e806f0636 0x2f650086ab1dc9 0x6c001821b0ab1))))) (q (q (q (q (w 0x3d468b8d2a8193 0x6a07ac5510a6a 0x2802081c0030c4e 0x351c10181ab04f2) (w 0xa083c0030036 0x27d44e2809b004a 0x351c4eb8107004b 0x40c4c4801b0006)) (q (w 0x3d60a780f4820f 0x140c031828908f5 0x18f43758453084a 0x5dc3578a2d0ace) (w 0x265407785690a76 0x18e1888a111a02 0xc4403186ad1a41 0x13445e3803c80c7))) (q (q (w 0xcd40bf8251135a 0x14ac05386eb028e 0x10641e980a30d5a 0x1d34446876d00c6) (w 0x41410187250bfa 0x2b1c424880b0f42 0xe7433688b304ae 0x27d44c4875701f6)) (q (w 0x6c07a89d70012 0x19ac30d8a1d0006 0x945008a1f0356 0x262408380f513ae) (w 0x271400d80030206 0x40c4c4403d8136 0x28744608a1e80c7 0x27d400d80031a8e)))) (q (q (q (w 0x26e031803d1236 0x2dc22384830c49 0x2f432387ff1c72 0x1afc2cf894b0d56) (w 0x70c3d28a1d071e 0x7b42ec83dd1182 0x287c500861b0cd6 0x275c0128a010f42)) (q (w 0x6ac00d80090136 0x18c01e891b13ea 0xc039801b8192 0x24ac47e89ac804b) (w 0x117433a8025133a 0xc0d5801b0352 0x6e1cd80d08007 0x153a012cba904b1))) (q (q (w 0x21241f1403d964a 0x22f448a40638eca 0x1542d8800c80e7 0x44474f40558bce) (w 0x28e10b85588137 0x2afc6158a070281 0x1545ee40b7841e 0x22d4051890080ab)) (q (w 0x27ec20789d08147 0x3264008002817b 0x3464f6840f1399 0xc17c80c910c9) (w 0x234c38088dc8193 0x283c0358a0c81eb 0x940ac406b9346 0x141403881ff0b96)))))))) (q (q (q (q (q (q (q (w 0x274408880259726 0x40e03881ff1346 0x9603881ff0049 0x271a082c7010205) (w 0x259a083c9b716b2 0xc2f982f901da 0x15c380806a81db 0xc0ff82f90012)) (q (w 0x1ef402f875c80d7 0x221408680ff1bfa 0x173c1ce8ae315ea 0x26f44e382410cae) (w 0x1ac4c789c1137e 0x192c5c382f901da 0x3240ff80090006 0x240c68b8c8880d7))) (q (q (w 0x1c478b8f7101f6 0x14d403589c9140a 0x7fc001864b170e 0x7c439b406b8192) (w 0x229c350819f054a 0x214442c8cbd0c52 0x10c12089110a22 0x4446d580ff139e)) (q (w 0x197403881ff004a 0x264c207899e804b 0xbe402b8103004a 0x1ac004864b170e) (w 0x2b64001873b0192 0x412012c00305f2 0x1574012810706d6 0xc064864b05f2)))) (q (q (q (w 0x2812012c06b0012 0x10e4e489db081e 0x192c5c3806b004a 0x3dc447c40258006) (w 0x53202bc9fb01d6 0x27b400f806b8b66 0x7e39d871d0a82 0x3ae001819111e9)) (q (w 0x3ac035c09500d5 0xbe402b801f1ee2 0x7e001871d0a82 0x15e4f788bd122d) (w 0x9a2039c07313d9 0x38b41aa8243165a 0x1cc1208bc9047e 0x215465c80570cba))) (q (q (w 0xdac3fe87c50eda 0xe74392888d1112 0x1574038801f0b16 0x7e00182f90012) (w 0x15e2a0871d00d5 0x15c2c5839d1815 0x16dc0ed88bd121e 0x7c4df89bb0e8a)) (q (w 0xc3258b8705f2 0x7e01280c90012 0x150400185b50235 0x12c3048bdc80d7) (w 0x1d142db805700d6 0xbe400f8a0f13f2 0x9406480030c96 0x23dc71581a4803f))))) (q (q (q (q (w 0x1dfa025c9cf0136 0x341ee812f071e 0x9c445389111162 0x23c479c81ef129e) (w 0x84c34a891080af 0x137c61688a70ed6 0xc4c18b831b0fc2 0xaac70c88290852)) (q (w 0xe6c08481c902e2 0x103c4c980570312 0xdac05e804b0482 0x3442de8bf90ca2) (w 0xfd417c855d00e2 0x12e39d864b170e 0x12e02582f915b1 0x2d5445388a31221))) (q (q (w 0x228a02bc0d10e8a 0x26ec452890f0e8a 0x1ff44208cb900ae 0x162c1ce8725111a) (w 0x9400f80430096 0x24001864b170e 0xc17c80f50192 0x27445ac8a0c803f)) (q (w 0x12e69d898c804b 0x7c23880031502 0x25c43bd8cda80af 0x2eaa035c1ff13b2) (w 0x1dc2035c06b16b2 0x131c5e58a25057e 0x1dcc582802b027a 0x9c5ee8551001a)))) (q (q (q (w 0xdc30e8d7111c2 0x14d43458ab305f2 0xd2429f85f08137 0x18845ee8d171716) (w 0x24743c48901127a 0x14d455985f31442 0x17c1aa8f88817b 0x37f43e2876d15c6)) (q (w 0x1c8c44682410cae 0x1c9448a890b122e 0xe740ff88c115ea 0x10d402f8df48193) (w 0x1fd43de80ff0802 0x90432b899100c6 0x281448f804100ce 0xe740648a0f1366))) (q (q (w 0x18741b5809b017a 0x35c417c855d006e 0x1060ff85f30646 0x74445a80a11d7d) (w 0x28844b8801b1202 0xc8c23889af13b2 0x1046b8855d06d6 0x6c5ac82a88037)) (q (w 0x1046b882f9004a 0x6e6b8804100d6 0x27e448983c51815 0x162c1ce80150136) (w 0x2d544e640259ae2 0x6c2c58025191a 0x35c400480570646 0xbe407a8003003e)))))) (q (q (q (q (q (w 0x72c347401b8006 0x369c6f3401f82ca 0x2f7468b800719ae 0x1e17c853512ce) (w 0x2832012c8010095 0x11bc00f40418f06 0x27ea00fc2f917ba 0x12e4df8a0d1d46)) (q (w 0x271c030806f0145 0x15741b5814f052e 0x1d5c07e8f0c80af 0x24844de405f905a) (w 0x22243b6885500be 0x15c1ce8725111a 0x106c0dc82f90096 0x3ec71a81608097))) (q (q (w 0xe743ab8bd70cda 0x73c02589c91442 0x6e400f8b870836 0x1a00fc0250c96) (w 0x7c2f98007970e 0x243c42a805e8097 0xe7439288c11112 0xbe40208b870836)) (q (w 0x12c00f864b004a 0x25bc45b401f839e 0x1d5c03780fb1d66 0x283c4e48a2113b6) (w 0x192c02581cf003e 0x2da00fc2f9004a 0x962a882f90e8a 0x2b8c5c3824100e5)))) (q (q (q (w 0x348c0e780fb0b16 0x14d45ee875906c2 0x944bf864b0372 0x582020c801003e) (w 0x1d5c5eb80fb1576 0x1044e681cf0b16 0x20040dc802512fe 0x30040034025803e)) (q (w 0x2004600897e800f 0x76c2ac88f88083 0x245c1ee8c0b129a 0x1c9444687fd05f2) (w 0x73c2c58701073a 0x12e00f80250082 0x15644408c370c41 0x1f1479f88b7044a))) (q (q (w 0xa8c50288590482 0x276c4fc865d173e 0x1040258a0f1392 0x7c012864b000e) (w 0x6c5f6823705f2 0x5ca001c0090006 0xc2d140078cfa 0x1d2c78d816c8013)) (q (w 0x1bac35780c48037 0x6e3a5866b0036 0x26200fc27701d1 0x200a012c0750102) (w 0x13406640418242 0xf3c16d80a51782 0x1292025c1b704a2 0xfac0b0898b158a))))) (q (q (q (q (w 0x22c03f8620809b 0xc520800880af 0x1c0c001c00313d6 0x186041826080bf) (w 0x22031c52b0019 0xe001805f17c2 0x2652885c90d31 0x17e00180db13b5)) (q (w 0xa3c224834f0c05 0x300c01f835f0c42 0x47c332855d0a6a 0x1db43e2887508e2) (w 0x21fc3cf806700e2 0xc79080ff162e 0xc0848670807f 0x11842298bf480d7))) (q (q (w 0xa037ca1b084a 0x36644ed40738df6 0x20e37f800280ff 0x272a004c50f0011) (w 0x22e00189cd03c2 0x26603681fd02b1 0x27aa04dcb270341 0xc4ed89f901b6)) (q (w 0x95c37a8c568143 0xce42e3829f0d06 0x2ec2051c2770b72 0x25439485b3011a) (w 0x19ea046c8bd0e7e 0x2640ac88b700b6 0x114c66b88468133 0x16c017847d089a)))) (q (q (q (w 0x1445b80690cf6 0x240c04c83a9084a 0x26344a580b903fe 0x328c51089f90296) (w 0x1e7c23880a30a6a 0x1c2443e881110fe 0x150413b85b90006 0x11c450780a113d6)) (q (w 0x276c20b8a04800b 0x1cfc0468013002e 0x27ac51080a31946 0x1450785b904ee) (w 0x1c2443a847100e6 0x1c5c0ba40058006 0x25f479d860d0dd6 0x286c2d98ba1034e))) (q (q (w 0x194423889e10e7e 0x1cfc2cf8016805f 0x26d40a5894a802f 0x13840f089f880d3) (w 0x11c451080690a82 0x5c4da40698006 0x283c0348a21005e 0x1437d84710006)) (q (w 0x1600186ff0006 0x1184132845318a1 0x38e411d8425051e 0x1c433286ab1296) (w 0x5e58b887f0f8a 0x3d0c00686cb01ad 0x34dc1e180f31e26 0x26042e0874102d6))))))) (q (q (q (q (q (q (w 0x19c61f402f91ee 0x1c4238811f0cca 0xd543e28bc90f3e 0x2c5c43f876d0482) (w 0x3d4401d40698006 0x31201dc8df1136 0xec2e080f711aa 0x1acc17a403b8e82)) (q (w 0x17047768371033e 0xec5cc89091142 0x1a40ed81e703fa 0x1f140178bc904ca) (w 0x5c58b887f0eda 0x1a40ff806b0006 0x283c00b89f9140a 0x199403980a11442))) (q (q (w 0x27ac2388003000a 0x1bc021402f80e6 0x27ac0018471002e 0x1cc5078a21005e) (w 0x1882002c083000a 0xb941698dcd02b6 0x186c33580450fc6 0x7a00bc5350f42)) (q (w 0x27aa017c5b90bca 0x1b4004403b8146 0x2632004c87d109a 0x904073403b8076) (w 0x14d400b8009140a 0x1f3c02f8903123e 0x28644c6847100d6 0x1c433289eb1366)))) (q (q (q (w 0x28c443f876d0f8a 0xc01d8b1710ea 0xa6402c800c802f 0x276c3d08bd71206) (w 0x11c42f482150086 0x1163a58073000a 0x16600181091b5d 0x22dc24d85330035)) (q (w 0x276c0888f2103c6 0x240c11085b70086 0x1d2c022891f00b2 0x27ac01d801713f2) (w 0x283c0028471131a 0x22da00bc00300e6 0xcbc00482a100c2 0x26d400f8bcf0e12))) (q (q (w 0x11c429a89030296 0x22c01789eb0b72 0x283c2388add16b2 0x13aa004c9f90006) (w 0x1d946d0401b849a 0x7c088801b136a 0x244f588bd13b6 0x283c2dc839d08e2)) (q (w 0x2cd47a040098006 0x52c2f28639006a 0x1df43d085b913b6 0x11d4555401b8c36) (w 0x444275823b1706 0x286405d89b50036 0x247c0f289eb1366 0x283c23885b90012))))) (q (q (q (q (w 0xfa004c39d0006 0xf4c5e78a051e1e 0x3d144818bb900d2 0x2844fc806b03fe) (w 0x1e7c332839d08e2 0xc58b887f123e 0x22f414a89da8037 0x247c0048b170036)) (q (w 0x1400b89eb0006 0x79418c401b80e6 0x1e7c5188e170036 0x47c58b887f10ea) (w 0x5c1fa839d0012 0x1cc002800308e2 0x6ca002c0030dfe 0x1bf400240098b66))) (q (q (w 0x95c31040058006 0xc002896c802f 0x1af42f38464800b 0xd24711401b801a) (w 0xbe3b085de803f 0x9dc4e48d93000d 0x288405a89f8800f 0x1cc01d8a0e806b)) (q (w 0x1ccc2d782ea8077 0x349c376890300a6 0x174c5238ca3068a 0x1db44e4845d04ee) (w 0x283c2dc870910fe 0x1cc51089eb0006 0x1a01dc0050076 0x272422e898d0e26)))) (q (q (q (w 0x1e0398a0f000a 0xfe1c785810e65 0x4440ff835319b6 0x152401f83fc8087) (w 0x1f8455088310fea 0xdd42e483d30086 0xa144ed8111108e 0x174c32686ed0dea)) (q (w 0x194400381ff04ee 0x272422e8a210076 0x1e0398a0f000a 0x14b40b48c0500ad) (w 0x272422e800713f2 0xec3288073141e 0x1cc4f54007800a 0x1e00186ff000e))) (q (q (w 0x91a01dcd6f0005 0xf944c6403f8f42 0x65450240438006 0x293c43e87090cc2) (w 0x11600187970f3a 0x14c01f89fd1409 0x3a3c4818675061a 0x272414289db0222)) (q (w 0x31ba01fc003141e 0xfc4fc8c0500f2 0x4440228ab5116e 0x1174021828513b6) (w 0x140398a0f1392 0x1e2c0014007800e 0x1cc2704007800e 0xc0038d33000e)))))) (q (q (q (q (q (w 0xd601a898c800f 0x27244fc801513b5 0x11446858620807f 0x1a021c211067a) (w 0x10a003c0030dfa 0xce456540438a62 0xfe01f89ea808b 0x276a029c9a50059)) (q (w 0x331c2e9405797ae 0x27ac6b785c508ba 0x1404180731392 0x2c4450240598006) (w 0x22fc3848d6f0cc2 0x2632030c0030ef2 0xc4e480610c8a 0x184088803e80c3))) (q (q (w 0x140398059000e 0x9c4f5403f8be6 0x9e48f8add1206 0x32030c6330005) (w 0x2dbc2f6823b1d0e 0x20cc021876d0fce 0x32a422e87a1116e 0x15f43cb8d6f1d7e)) (q (w 0x2d644c68061140a 0x276c4f581130222 0x272438e891f004e 0x9e0018add1206) (w 0x206469e8d2d16d1 0x1a8c30086070bae 0xa0c4c888830e3e 0x21f43cf884d00ce)))) (q (q (q (w 0x1984384887f10ea 0x26cc50c8037140a 0x9c0f380031392 0x346c2eb81c0806f) (w 0x1e5c4248cdb1d7e 0x3e4403083a50afa 0x276c0898111159a 0x1c7401381e7006e)) (q (w 0x1c002803f13f2 0xc37f807300b2 0x82c002c00312da 0x9e43c8002800f) (w 0x186201bc95b00f5 0x38dc36b8c2d0afe 0xc0038d6e807f 0x10e5eb8a20800f))) (q (q (w 0x3e41b7826f07e5 0x1661a4853d1b26 0x15ec3b7874302b9 0x1865ee85f11b4e) (w 0x19e5e784a714d1 0x335c26d84f50611 0x339468b806680d3 0x2722033c5510a6a)) (q (w 0x345c51080610742 0xa5c29a8bf51a86 0xdac0028007029e 0x27e42ae891f03da) (w 0x12e470440618006 0x140a782970c0a 0x12d4057406b83da 0x175c2b28d87102a))))) (q (q (q (q (w 0x392466a806b0b92 0x21341ec83d50732 0x21f450482ff0ffa 0x22dc384831b10fe) (w 0x18402f89db0066 0x14003814f052e 0x157448f81ed06d6 0x1552019c00313f2)) (q (w 0x14d45ee8d171b4e 0x20d408a834c80c3 0x240c030806b93b6 0xce00189f90066) (w 0x57403e806914d5 0x4b408e812900be 0xcc4fc80051072 0x14d44a8804080bf))) (q (q (w 0xd32030c0050006 0x1a603089db106a 0x27e401980fb00be 0x19c05040338006) (w 0x14101803902be 0x1cc2ae898d0066 0x345c691800c80bf 0x17c481806b0a6a)) (q (w 0x2634019855113f2 0x130a02fc0730006 0x3ec03480050406 0x26344fc803300be) (w 0x282019c00300e6 0xc1c006405f8df6 0x19e002821b1892 0x1438d80211811)))) (q (q (q (w 0x14f407c8a79000e 0x285453481a90692 0x57c2de802d00fa 0x1a601980050436) (w 0x271c4ec87631e7d 0xa42c085bb116a 0x86c003838f073a 0x16ec04d4029800a)) (q (w 0x28842dd803e80d7 0x1410d85f3073a 0x11f43958c3c807f 0x38422980670096) (w 0x346028e85014e 0x2c403a8a2714d2 0x2e6c45b8bb30582 0x21fc43e87fd1022))) (q (q (w 0xfc03489c9162e 0x16f40018007123e 0xcc10d815f00b6 0xfea01fc073000a) (w 0xa4401482651b0a 0xc6c3fe87c5149e 0x2c5c45b887f10ea 0x1bdc4e48621010a)) (q (w 0x299c01c805113e6 0xfc55f88bd0bd2 0x1c0af805b00e6 0x14019821b0006) (w 0x1c5778b9a8053 0xcc10d84bc8073 0xa600280290252 0x14f42f38c9f0df1))))))))) (q (q (q (q (q (q (q (w 0xfe60289f30692 0xfe01f87170305 0x12e41585811cf1 0x276c49080551409) (w 0xe43fa8eb31542 0xe6c2de80070702 0x1ef45de40679206 0x28141ba899104ca)) (q (w 0x1d0c02a8183070a 0x2f5c31089db0692 0x272402d80750102 0x240c0038af102be) (w 0x15600282250b7a 0x22dc02a806100ad 0x247c481839b00ce 0x3ec759807e80ab))) (q (q (w 0x281401f874280af 0x1d40408eb70c42 0x2bc40af89db1392 0x15c2de80071b32) (w 0x21d201fc005044a 0x1844ed87090096 0xe445b8225007e 0xe6c02a8a2100ae)) (q (w 0xc039891f1206 0xe601480050066 0x61451389790195 0x9409b830b01e2) (w 0x83c003815f1b8a 0x158437b85bd13e6 0x2f7a01fc0050bd2 0x6140ec837509f6)))) (q (q (q (w 0x10a025c9f30616 0x2ecc01880c30026 0x50c025802b0daa 0x16f44ed86f71aea) (w 0x22f44f98561007e 0x83c2f480731206 0xcc0148039157e 0xa60018379000a)) (q (w 0x14403e804f0ae9 0xae00380050006 0xc624a84f509b5 0xac328845f0aca) (w 0x11a43d084da8067 0x1c0198c45128a 0x2ed400140338006 0x22431081a90073))) (q (q (w 0x1c001865b000a 0x2240d48620807f 0x10c67b83428087 0xc32d80388097) (w 0xc444f4039800e 0xcc01f803908ba 0xac6a540318ca2 0x84475402b8ca2)) (q (w 0xb4015804b0043 0x1400380030ca2 0xc0108004805b 0x117454e4021800e) (w 0xdc01580210086 0x14328802d0062 0x199403989c88043 0xa400380030042))))) (q (q (q (q (w 0x8432280028043 0x27401d402988e2 0x23c02640298052 0x14014820d12b6) (w 0x1042aa40298042 0x2f7406e8d171b4e 0x15742f9805f0a6a 0x1401080290006)) (q (w 0xac6e180028057 0x3405480e48057 0x364c231833117d6 0xa4c6028305003e) (w 0x59457480970c42 0xac11385bd186e 0x140108029000e 0x330c1a484a4803f))) (q (q (w 0x7c01083eb041a 0x19942f04005800a 0xc0038029000a 0x4cc34e4003804e) (w 0x3c0b340058006 0xc0058d6e800f 0x3c00587ee801f 0x2e1c0078a1f0006)) (q (w 0xc1a080068017 0xc095896e800f 0x594012848a801f 0x4447481f71142) (w 0x58200fc00303b6 0x1c4411b801f0256 0x7e00181db05f2 0xd92010c00304a9)))) (q (q (q (w 0xc51440278006 0xae00183668053 0x49a016c00306d1 0xc09d40318006) (w 0xde00183408067 0x2daa01cc0030791 0xc515403b8006 0x106001805c807f)) (q (w 0x192021c0031645 0xc03b404b8006 0x13e0018090809b 0x3312028c00318c5) (w 0xc65b40558006 0x16e0018cee80af 0x51202ec0030f91 0xc000405f8006))) (q (q (w 0x1860018b888003 0x9aa032c0030f19 0xc6b440678006 0x1b60018ab680d3) (w 0x2df2037c0030181 0xc34e40738006 0x1de00180d880eb 0x45a03cc0030579)) (q (w 0xc164407b8006 0x1fe0018a8680fb 0x3552040c00318d5 0xc0a840838006) (w 0x226001818e810b 0x8d2045c0030715 0xc1b1408d8006 0x2460018122811f)))))) (q (q (q (q (q (w 0x4aa04bc0031745 0xc3d540998006 0x27600183ba8137 0x54a050c0030269) (w 0xc4c240a58006 0x460018010814f 0x93a054c0030165 0xc00c40af8006)) (q (w 0x21e00180868033 0x5ea058c0030491 0xc0c340b38006 0x2de0f484ca8007) (w 0x1b2406384670a01 0x28431040b98bd6 0x2ee2c58a1c8143 0x2f646c87491185))) (q (q (w 0x3064c187491415 0x18a061ccc911fd 0xfa031c0e30a3e 0x18431040c587a6) (w 0xcc310407f80fe 0x2bc01340c78062 0xc404040c98066 0xc605880c90c42)) (q (w 0x275c00288d90002 0x32600580370df6 0x1072018c0370061 0x5e404140c98192) (w 0x1592065c051113e 0x352066c081010a 0x15c1b786210052 0x1d2014c0b1006e)))) (q (q (q (w 0x35646c80d18132 0x2042e480fb19b5 0x35447f8591019a 0x2064c4801911b2) (w 0x20400081b50105 0x2c06486fb13ea 0x2cc03f408192d2 0x28203fc0370162)) (q (w 0x28c50540918122 0x279c4fa80010e02 0x20400886fb11b2 0x68c04740818016) (w 0x20202dc05b015a 0x194003408f8c96 0x2322003c081011e 0x23c0038001000a))) (q (q (w 0xc0b340078016 0x11c4005805f006e 0x2fb40404003800e 0x1e04082f915b2) (w 0x23c04080010911 0x1d9a032c00b01a2 0x1cc438089fb1906 0x1c3c39d808b09ae)) (q (w 0x286005814f05f2 0x17245ea80250ac1 0x14e430088a11212 0x258c40588491d76) (w 0x7c4bd88e90856 0x22c26b80a11302 0x1c3c11b86510e76 0x2c238814f0e22))))) (q (q (q (q (w 0x2c0008480803f 0xbe40038065003e 0xe0018081011e 0x1232003caad0999) (w 0x23c00080030022 0x10b414340038016 0x162474a84a3072a 0xc0fa401f8b32)) (q (w 0x2044c3808105f2 0x55465f40038e06 0x2439f852d0812 0x4c03c40258016) (w 0x67401281750bce 0x2144438012804b 0x1cfc028807500f6 0xfdc12f40658006))) (q (q (w 0x115c2d4407380e6 0x35ac0b78621120e 0x3564296820900ae 0x300450040758016) (w 0x20600580030df6 0x22a042cc1f0c41 0x2645ba406580ca 0x1406289d70186)) (q (w 0x19460080030032 0x148400640058006 0x362de85bb00ba 0x2a0c0028c0111b1) (w 0x112002c0030df6 0x2622022c52d0812 0x1bec05e80111802 0x3022002c003000a)))) (q (q (q (w 0x14f46c9806f04ee 0x2c404380610c42 0x9202ec00b006e 0x1bcc00b40258e7e) (w 0x33dc22e8a63180a 0x102401240178cea 0x2fc1948062804b 0x1354063822b19ca)) (q (w 0x36642db8f4f009e 0x1b5c29a87291436 0x99a031c00b0e7e 0x53c4e28e470272) (w 0x1be6d4898880cb 0x275c21583830fdd 0x271402e8031009e 0x1cfc0408abd004a))) (q (q (w 0xfd400185f30176 0x4c028807a804b 0x17cc05d873f147e 0x205c07d80728027) (w 0x2714202842b00e2 0x3403389d700f2 0x2542dd80390152 0x36005873f029e)) (q (w 0x1c3c040806513ad 0x20400680630063 0x942f980bb0e7e 0xc0a783f50026) (w 0x1ac0048030801b 0x94009800d0bd2 0xc2f980bb0e7e 0x2405a806e8013))))))) (q (q (q (q (q (q (w 0x17cc37d80bb000a 0x1a0c0be40098006 0x282c027827304ee 0x198c32a805d0162) (w 0x2fe400989c5006e 0x2ec54180090ca2 0x1bec04080030be6 0x24402c86208013)) (q (w 0x144020400d8162 0x24400680af005a 0x3600180930162 0x4e00180170fdd) (w 0x2c22012c5071a0d 0xeaa016c42b0c5a 0xbec51e880d004a 0x2c241cf87f30fee))) (q (q (w 0xf74040831b016e 0x27145738640804b 0x43c2ee802e8063 0x17cc273878f004a) (w 0x961ee80050006 0x203439c84e51a0d 0xad43f987f7147a 0x524696801f0f96)) (q (w 0x7e1ee872300e2 0x1e5415d84e506ed 0x204215815701a6 0x38a41898eda8073) (w 0x20401c8d2d003e 0x34a00fc3dd00e2 0x7c2ee82bb005e 0x16640128031021e)))) (q (q (q (w 0x26ac00185f30b12 0x2714215800500e2 0x7e04087230df6 0x1fac58782fb073d) (w 0x524696875d0f96 0x404087856f07ba 0x1fd47784025993a 0x1c8c6968b2f0f96)) (q (w 0xbe1ee8af5072a 0x34c3cb82311041 0x17742ed802f02ae 0xb41ca810f004a) (w 0xf7400f8af5193a 0x26ac00185f30e46 0x2714215800500e2 0x3400980810df6))) (q (q (w 0x275c0498989080a 0x140a7800300fa 0x1bec48d836b0012 0x11409f86ce803f) (w 0x5c20481190166 0x1fba012c0030e96 0x14d42aa80c718e6 0x306c2c0859b13ae)) (q (w 0x391c2cd8df0805b 0xbe47f814f13ae 0x27c20385a50035 0x59c03080330136) (w 0x3d74017853500be 0x26243a580770452 0x77400989c5005a 0x246c01b801f11fe))))) (q (q (q (q (w 0x1bec00280810006 0x300400580090e3a 0x17a402940138006 0x2ac310401b8412) (w 0x37c76e81b70172 0x3ec50589790082 0x82401b80310e02 0x17a42c080190006)) (q (w 0xa402b88bd13ae 0x300a00fc0030036 0xc626584e7008e 0xa940778e751db9) (w 0x2bd41c780311166 0x262400c89ab0bd2 0xa410481b900aa 0xc6001801b138a))) (q (q (w 0x10406f80210055 0x747c5827d0c42 0x40401883d306ea 0x7c64e80fb021e) (w 0x6c4e280710856 0x17a402b82090052 0xc45e89d7006e 0x6e402a89890032)) (q (w 0x166c0628af48037 0x6c47f83a3003b 0x22f44c489d70032 0x300400181b900aa) (w 0x1bec00280030026 0x282a009c0810012 0x198c32b89c5002e 0xc0408013001a)))) (q (q (q (w 0x198c014400d8df6 0x342f48075138a 0x1944040800300fa 0xba006c6fb0026) (w 0x9403f89c51eba 0x6e00180770452 0x195c4e280170181 0xb44c4801b0cc6)) (q (w 0x23fc001891b03ba 0x22f400e89d68037 0x2944c481390746 0xc00688ff0036) (w 0x2437d8005029e 0x19445fc80130102 0x1bec53a80030026 0x1bf450f40038e06))) (q (q (w 0xc50740058006 0xdc13b83708013 0x27e2002c0050012 0x12004c003191a) (w 0x52c04440058c96 0x3600188dd13b6 0x4e001800b1409 0x2c00286ff0001)) (q (w 0x6c5f68a1e8037 0x3600189c9001a 0xc4e480150ef1 0x540048a1e802b) (w 0xc4e4800d13f2 0xa1a004c00313b6 0x10c1c780fb018a 0x237403880190076)))))) (q (q (q (q (q (w 0x3600280030112 0x31c1f4827b06e9 0x263401d80270096 0x240a58037001a) (w 0x2600189db0006 0xc46e80111319 0xc00089f8801b 0x2200ac0050016)) (q (w 0x1b4089401b8a82 0x32c2e48a650c02 0x1c2443e884d0032 0xc00d8a050cc2) (w 0x7600580050012 0x26a406888350a89 0x1c2443a8a4f003a 0x263400a89f911ba))) (q (q (w 0x281433086ff13d6 0xc00d8009143e 0x389200ac00b000a 0x24215866106ba) (w 0x5c6b7401d800a 0x29c0348084802f 0x272426588b7044a 0x20c1e98265002e)) (q (w 0x27ac4c68019007e 0x287c50286610dfe 0x2c0028003002a 0xc00b89c8803f) (w 0x20945848512802f 0x1246018755100e 0x8fc0ab835d0202 0x10ac790837b1282)))) (q (q (q (w 0x21ec00b8d0700e2 0x1e7c3e288110032 0x21fc43a887d0ffa 0x17cc00f88dd0e12) (w 0x198437f89eb002a 0x26cc502898d143e 0xc00480051432 0x1d9c00440158016)) (q (w 0x22dc00789030746 0x26a4597880b1d76 0x28840898bed1392 0x157400088dd039e) (w 0x281417c8a0f0cae 0x2c00480050006 0x30044fc400f8036 0x544c68003001e))) (q (q (w 0xc00a8be50006 0x3a00ac3f5001f 0x1c00440118022 0x3600a800c800f) (w 0x5e00784710119 0xd7400e87ed1031 0x27244d480711b72 0x8c4408891f002e)) (q (w 0x25c01a879f149e 0x443f887510fa 0x287c33086ff0e12 0x240098a191366) (w 0x2c0018005001a 0xbe4000c00f002a 0x44c21e88b68027 0x281402d809d16ba))))) (q (q (q (w 0xc00280090e8e 0x2c007801b0002 0xec1c78022802b 0x8ec282850b0f5a) (w 0xf400380cf1066 0x20d41168c7f0846 0x76c00a810b1206 0x330c3a3804d123e)) (q (w 0x27e44d48663006e 0xdac4d98a05141e 0x4540807108e2 0x3c00680110012) (w 0x2c002801b0006 0xc0098e710026 0x3c3a480008007 0x6))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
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
  intro h28 h44 h58 h59 h64 h75 h91 h92 h108 h120 h122 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2756100 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3632,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z797,Z4145,Z797,Z797⟩,(R (R Z1632 u28 28) u64 64),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z178,Z3866,Z178,Z178⟩,Z985,(R Z1844 u44 44),(R u120 Z2685 120)⟩,⟨⟨Z463,Z3959,Z463,Z463⟩,(R u85 Z1157 85),Z2009,(R u59 (R u57 Z3010 57) 59)⟩,⟨⟨(R Z665 u69 69),Z4071,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u85 Z1481 85),Z2329,Z3394⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3689,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z819,(R Z4167 u127 127),Z819,Z819⟩,(R u101 (R u65 Z1703 65) 101),Z2553⟩,⟨⟨Z284,Z3903,Z284,Z284⟩,Z1038,(R u37 Z1880 37),Z2753⟩,⟨⟨Z489,Z3982,Z489,Z489⟩,Z1213,Z2048,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z709,Z4088,Z709,Z709⟩,Z1515,Z2354,Z3445⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3750,(R u1 Z90 1),(R u1 Z90 1)⟩,Z898,Z1754,Z2627⟩,⟨⟨Z334,Z3923,Z334,Z334⟩,(R u85 Z1069 85),(R u37 Z1911 37),Z2823⟩,⟨⟨Z508,Z4004,Z508,Z508⟩,(R u121 (R u91 Z1265 91) 121),Z2117,(R u120 Z3305 120)⟩,⟨⟨Z746,Z4108,Z746,Z746⟩,Z1541,Z2374,Z3512⟩⟩,⟨⟨⟨Z150,Z3811,Z150,Z150⟩,Z933,Z1801,Z2662⟩,⟨⟨Z401,Z3941,Z401,Z401⟩,(R u85 Z1107 85),(R u37 Z1959 37),(R u120 Z2906 120)⟩,⟨⟨(R (R (R Z614 u75 75) u92 92) u108 108),(R Z4033 u127 127),(R (R (R Z614 u75 75) u92 92) u108 108),(R (R (R Z614 u75 75) u92 92) u108 108)⟩,(R (R Z1336 u92 92) u122 122),(R (R (R Z2219 u75 75) u108 108) u123 123),Z3327⟩,⟨⟨Z781,Z4126,Z781,Z781⟩,(R Z1575 u27 27),Z2408,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3651,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z807,Z4149,Z807,Z807⟩,Z1648,Z2465⟩,⟨⟨Z182,Z3876,Z182,Z182⟩,Z1008,Z1851,Z2689⟩,⟨⟨Z471,Z3966,Z471,Z471⟩,(R u85 Z1168 85),Z2020,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z671,Z4076,Z671,Z671⟩,(R u85 Z1490 85),Z2335,Z3417⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3694,(R u65 Z62 65),(R u65 Z62 65)⟩,Z823,Z1724,(R (R Z2563 u49 49) u58 58)⟩,⟨⟨Z289,Z3908,Z289,Z289⟩,(R u21 Z1044 21),(R u101 Z1891 101),(R Z2777 u56 56)⟩,⟨⟨Z496,Z3991,Z496,Z496⟩,(R u120 Z1218 120),Z2052,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z715,Z4093,Z715,Z715⟩,Z1521,Z2359,Z3454⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3759,(R u1 Z103 1),(R u1 Z103 1)⟩,Z920,Z1758,(R Z2642 u123 123)⟩,⟨⟨(R Z347 u69 69),Z3928,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u21 Z1078 21),(R u101 Z1932 101),(R u120 Z2838 120)⟩,⟨⟨Z517,Z4012,Z517,Z517⟩,(R u121 (R u91 Z1277 91) 121),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3309⟩,⟨⟨Z753,(R Z4113 u127 127),Z753,Z753⟩,Z1545,Z2382,Z3519⟩⟩,⟨⟨⟨Z156,Z3820,Z156,Z156⟩,Z943,Z1811,(R Z2672 u56 56)⟩,⟨⟨Z405,Z3946,Z405,Z405⟩,(R u85 Z1111 85),(R u37 Z1969 37),(R u120 Z2910 120)⟩,⟨⟨Z618,Z4040,Z618,Z618⟩,(R (R Z1340 u92 92) u122 122),Z2276,Z3334⟩,⟨⟨Z785,Z4131,Z785,Z785⟩,(R u91 Z1584 91),Z2415,Z3606⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3658,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z811,Z4156,Z811,Z811⟩,Z1656,(R Z2483 u108 108)⟩,⟨⟨Z186,Z3881,Z186,Z186⟩,(R Z1014 u28 28),Z1867,Z2693⟩,⟨⟨Z475,Z3970,Z475,Z475⟩,Z1182,(R Z2034 u56 56),(R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123)⟩,⟨⟨Z689,Z4080,Z689,Z689⟩,Z1501,Z2342,Z3428⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3713,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 (R u1 Z842 1) 21),Z1729,Z2573⟩,⟨⟨(R Z294 u69 69),Z3912,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u21 Z1052 21),(R u101 Z1901 101),(R u120 Z2793 120)⟩,⟨⟨Z500,Z3995,Z500,Z500⟩,Z1222,(R u120 Z2056 120),(R Z3206 u122 122)⟩,⟨⟨Z720,Z4100,Z720,Z720⟩,Z1530,Z2366,Z3467⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3764,(R u65 Z118 65),(R u65 Z118 65)⟩,Z924,Z1763,Z2647⟩,⟨⟨Z365,Z3932,Z365,Z365⟩,(R u21 Z1082 21),(R u101 Z1936 101),(R u120 Z2887 120)⟩,⟨⟨Z567,Z4020,Z567,Z567⟩,(R (R (R Z1310 u25 25) u28 28) u58 58),Z2152,Z3318⟩,⟨⟨Z770,Z4117,Z770,Z770⟩,Z1551,Z2387,Z3525⟩⟩,⟨⟨⟨Z161,Z3830,Z161,Z161⟩,Z968,Z1818,Z2677⟩,⟨⟨(R u1 Z417 1),Z3950,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u21 Z1130 21),(R u37 Z1974 37),(R u121 Z2941 121)⟩,⟨⟨(R Z643 u5 5),Z4048,(R Z643 u5 5),(R Z643 u5 5)⟩,(R (R (R u91 (R Z1391 u75 75) 91) u92 92) u123 123),(R u101 Z2304 101),Z3372⟩,⟨⟨Z789,Z4135,Z789,Z789⟩,(R u91 Z1596 91),(R Z2432 u127 127),Z3613⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3665,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z815,(R Z4160 u127 127),Z815,Z815⟩,(R u37 (R u1 Z1666 1) 37),(R Z2487 u108 108)⟩,⟨⟨Z191,Z3895,Z191,Z191⟩,Z1027,(R u37 Z1873 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z481,Z3975,Z481,Z481⟩,Z1196,Z2044,(R u121 Z3150 121)⟩,⟨⟨Z697,Z4084,Z697,Z697⟩,Z1511,Z2346,Z3434⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3745,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 (R u65 Z875 65) 85),Z1750,(R Z2591 u122 122)⟩,⟨⟨(R Z323 u5 5),Z3918,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1062 85),(R u37 Z1907 37),Z2797⟩,⟨⟨Z504,Z4000,Z504,Z504⟩,(R u120 Z1226 120),(R u121 Z2100 121),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z724,Z4104,Z724,Z724⟩,Z1537,Z2370,Z3503⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3783,(R Z139 u75 75),(R Z139 u75 75)⟩,Z928,Z1797,Z2655⟩,⟨⟨Z375,Z3937,Z375,Z375⟩,(R u85 Z1103 85),(R u101 Z1940 101),(R u120 Z2899 120)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4027,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R (R Z1314 u28 28) u58 58),(R Z2168 u122 122),Z3323⟩,⟨⟨(R Z775 u75 75),Z4122,(R Z775 u75 75),(R Z775 u75 75)⟩,Z1561,Z2392,Z3550⟩⟩,⟨⟨⟨Z174,Z3861,Z174,Z174⟩,Z972,(R Z1839 u44 44),Z2681⟩,⟨⟨(R Z455 u75 75),Z3954,(R Z455 u75 75),(R Z455 u75 75)⟩,(R u21 Z1140 21),(R u101 Z1996 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z650,Z4067,Z650,Z650⟩,(R u21 Z1449 21),(R u101 Z2316 101),Z3382⟩,⟨⟨Z793,(R Z4140 u127 127),Z793,Z793⟩,(R Z1627 u28 28),Z2444,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3633,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z804,Z4146,Z804,Z804⟩,Z1635,(R Z2459 u64 64)⟩,⟨⟨Z179,Z3868,Z179,Z179⟩,Z989,Z1845,(R u120 Z2686 120)⟩,⟨⟨Z465,(R Z3960 u127 127),Z465,Z465⟩,(R u85 Z1159 85),Z2011,(R u59 (R u57 Z3011 57) 59)⟩,⟨⟨(R Z668 u69 69),Z4072,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u85 Z1482 85),Z2330,Z3397⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3690,(R u1 Z41 1),(R u1 Z41 1)⟩,Z820,(R u101 (R u65 Z1704 65) 101),Z2554⟩,⟨⟨Z285,Z3904,Z285,Z285⟩,(R Z1039 u92 92),(R u37 (R Z1888 u5 5) 37),Z2770⟩,⟨⟨Z491,Z3984,Z491,Z491⟩,(R u120 Z1215 120),(R u120 Z2049 120),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z710,Z4089,Z710,Z710⟩,Z1516,Z2355,Z3446⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3752,(R u1 Z92 1),(R u1 Z92 1)⟩,Z899,Z1755,Z2630⟩,⟨⟨Z335,Z3925,Z335,Z335⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1912 37),Z2824⟩,⟨⟨Z510,Z4007,Z510,Z510⟩,(R u121 Z1268 121),Z2135,Z3306⟩,⟨⟨Z747,Z4109,Z747,Z747⟩,Z1542,Z2375,Z3514⟩⟩,⟨⟨⟨Z151,Z3813,Z151,Z151⟩,Z934,Z1808,Z2663⟩,⟨⟨Z402,Z3942,Z402,Z402⟩,(R u85 Z1108 85),(R u37 Z1960 37),(R u120 Z2907 120)⟩,⟨⟨(R (R (R Z615 u75 75) u92 92) u108 108),Z4036,(R (R (R Z615 u75 75) u92 92) u108 108),(R (R (R Z615 u75 75) u92 92) u108 108)⟩,(R (R Z1337 u92 92) u122 122),(R (R (R Z2220 u75 75) u108 108) u123 123),Z3328⟩,⟨⟨Z782,Z4127,Z782,Z782⟩,(R Z1579 u27 27),Z2409,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3653,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z808,Z4151,Z808,Z808⟩,(R Z1653 u92 92),Z2470⟩,⟨⟨Z183,Z3878,Z183,Z183⟩,(R Z1010 u28 28),Z1854,(R u120 Z2690 120)⟩,⟨⟨Z472,Z3967,Z472,Z472⟩,(R u85 Z1169 85),Z2022,(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z677,Z4077,Z677,Z677⟩,(R u85 Z1493 85),Z2339,Z3422⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3708,(R u65 Z63 65),(R u65 Z63 65)⟩,Z824,Z1726,(R (R Z2565 u49 49) u58 58)⟩,⟨⟨Z290,Z3909,Z290,Z290⟩,(R u21 Z1046 21),(R u101 Z1894 101),(R u120 Z2790 120)⟩,⟨⟨Z497,Z3992,Z497,Z497⟩,Z1219,(R u120 Z2053 120),Z3199⟩,⟨⟨Z717,Z4097,Z717,Z717⟩,Z1525,Z2361,Z3456⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3760,(R u1 Z104 1),(R u1 Z104 1)⟩,Z921,Z1760,(R Z2644 u123 123)⟩,⟨⟨(R Z349 u69 69),Z3929,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1079 21),(R u101 Z1933 101),(R u120 Z2839 120)⟩,⟨⟨Z521,Z4014,Z521,Z521⟩,(R u121 Z1280 121),(R (R (R Z2141 u41 41) u44 44) u58 58),(R u120 Z3310 120)⟩,⟨⟨Z760,Z4114,Z760,Z760⟩,Z1546,Z2383,Z3521⟩⟩,⟨⟨⟨Z158,Z3823,Z158,Z158⟩,Z946,Z1813,(R u120 Z2674 120)⟩,⟨⟨Z406,Z3947,Z406,Z406⟩,(R u85 Z1112 85),(R u37 Z1970 37),(R u120 Z2911 120)⟩,⟨⟨Z621,Z4043,Z621,Z621⟩,(R u91 Z1378 91),(R u37 Z2278 37),Z3337⟩,⟨⟨Z786,(R Z4132 u127 127),Z786,Z786⟩,(R u91 Z1585 91),Z2417,Z3608⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3660,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z812,Z4157,Z812,Z812⟩,(R Z1657 u92 92),(R Z2484 u108 108)⟩,⟨⟨Z187,Z3882,Z187,Z187⟩,(R Z1015 u28 28),(R Z1868 u108 108),Z2697⟩,⟨⟨Z476,Z3972,Z476,Z476⟩,Z1187,(R Z2035 u56 56),(R (R (R Z3103 u92 92) u108 108) u123 123)⟩,⟨⟨Z692,Z4081,Z692,Z692⟩,Z1503,Z2343,Z3430⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3715,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 (R u65 Z862 65) 85),Z1732,Z2583⟩,⟨⟨(R Z298 u69 69),Z3915,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1057 21),(R u101 (R Z1904 u69 69) 101),(R u120 Z2794 120)⟩,⟨⟨Z501,Z3996,Z501,Z501⟩,(R u120 Z1223 120),(R u120 Z2057 120),(R Z3207 u122 122)⟩,⟨⟨Z721,(R Z4101 u127 127),Z721,Z721⟩,Z1532,Z2367,Z3491⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3776,(R u65 Z126 65),(R u65 Z126 65)⟩,Z925,Z1765,Z2649⟩,⟨⟨Z369,Z3933,Z369,Z369⟩,(R u21 Z1084 21),(R u101 Z1937 101),(R u120 Z2888 120)⟩,⟨⟨(R Z586 u28 28),Z4021,(R Z586 u28 28),(R Z586 u28 28)⟩,(R (R (R Z1311 u25 25) u28 28) u58 58),(R (R Z2164 u108 108) u122 122),Z3319⟩,⟨⟨(R Z771 u75 75),Z4118,(R Z771 u75 75),(R Z771 u75 75)⟩,Z1553,Z2388,Z3545⟩⟩,⟨⟨⟨Z164,Z3854,Z164,Z164⟩,Z969,Z1831,(R u120 Z2678 120)⟩,⟨⟨(R u65 Z437 65),Z3951,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1131 21),(R u101 Z1985 101),(R u121 Z2942 121)⟩,⟨⟨Z645,(R Z4049 u127 127),Z645,Z645⟩,(R (R (R u91 (R Z1392 u75 75) 91) u92 92) u123 123),(R u101 Z2310 101),Z3373⟩,⟨⟨Z790,Z4136,Z790,Z790⟩,(R Z1603 u127 127),Z2435,Z3614⟩⟩⟩,⟨⟨⟨⟨Z35,Z3666,Z35,Z35⟩,⟨Z816,(R Z4161 u127 127),Z816,Z816⟩,(R u37 (R u1 Z1672 1) 37),(R u121 Z2516 121)⟩,⟨⟨Z258,Z3896,Z258,Z258⟩,Z1031,(R u37 Z1874 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z484,Z3978,Z484,Z484⟩,Z1199,(R u120 Z2045 120),(R Z3155 u127 127)⟩,⟨⟨Z698,Z4085,Z698,Z698⟩,Z1512,Z2348,Z3436⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3746,(R u65 Z71 65),(R u65 Z71 65)⟩,Z883,Z1751,(R Z2592 u122 122)⟩,⟨⟨(R Z326 u5 5),Z3919,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1064 85),(R u37 Z1908 37),Z2799⟩,⟨⟨Z505,Z4001,Z505,Z505⟩,(R u120 Z1227 120),(R u121 Z2102 121),(R u120 Z3301 120)⟩,⟨⟨Z736,Z4105,Z736,Z736⟩,Z1538,Z2371,Z3506⟩⟩,⟨⟨⟨Z141,Z3795,Z141,Z141⟩,Z929,Z1798,Z2656⟩,⟨⟨Z378,Z3938,Z378,Z378⟩,(R u85 Z1104 85),(R u101 Z1941 101),(R u120 Z2900 120)⟩,⟨⟨Z602,Z4028,Z602,Z602⟩,Z1319,(R (R Z2169 u108 108) u122 122),Z3324⟩,⟨⟨Z777,(R Z4123 u127 127),Z777,Z777⟩,Z1562,Z2398,Z3564⟩⟩,⟨⟨⟨Z175,Z3862,Z175,Z175⟩,(R u91 Z979 91),(R Z1840 u44 44),Z2682⟩,⟨⟨Z459,Z3955,Z459,Z459⟩,(R u21 Z1142 21),(R u101 Z1997 101),(R u59 (R u57 Z3000 57) 59)⟩,⟨⟨Z651,Z4068,Z651,Z651⟩,(R u21 Z1455 21),(R u101 Z2317 101),Z3384⟩,⟨⟨Z794,Z4141,Z794,Z794⟩,(R (R Z1628 u28 28) u64 64),Z2450,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3635,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z805,(R Z4147 u127 127),Z805,Z805⟩,Z1642,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z180,Z3874,Z180,Z180⟩,Z995,Z1847,Z2687⟩,⟨⟨Z469,Z3962,Z469,Z469⟩,(R u85 Z1166 85),Z2016,(R u59 (R u57 Z3013 57) 59)⟩,⟨⟨(R Z669 u69 69),Z4073,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u85 Z1487 85),Z2332,Z3399⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3691,(R u1 Z44 1),(R u1 Z44 1)⟩,Z821,Z1712,Z2560⟩,⟨⟨Z287,Z3906,Z287,Z287⟩,(R Z1040 u92 92),(R u101 Z1889 101),Z2771⟩,⟨⟨Z492,Z3987,Z492,Z492⟩,Z1216,Z2050,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z711,Z4090,Z711,Z711⟩,Z1518,Z2356,Z3447⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3756,(R u1 Z99 1),(R u1 Z99 1)⟩,Z903,Z1756,Z2639⟩,⟨⟨Z343,Z3926,Z343,Z343⟩,Z1076,(R u37 Z1913 37),Z2826⟩,⟨⟨Z511,Z4008,Z511,Z511⟩,(R u121 Z1271 121),(R (R (R Z2138 u41 41) u44 44) u58 58),(R u120 Z3307 120)⟩,⟨⟨Z748,Z4111,Z748,Z748⟩,Z1543,Z2377,Z3515⟩⟩,⟨⟨⟨Z152,Z3816,Z152,Z152⟩,Z936,Z1809,Z2667⟩,⟨⟨Z403,Z3943,Z403,Z403⟩,(R u85 Z1109 85),(R u37 Z1961 37),(R u120 Z2908 120)⟩,⟨⟨(R (R (R Z616 u75 75) u92 92) u108 108),Z4037,(R (R (R Z616 u75 75) u92 92) u108 108),(R (R (R Z616 u75 75) u92 92) u108 108)⟩,(R (R Z1338 u92 92) u122 122),(R (R (R Z2221 u75 75) u108 108) u123 123),Z3331⟩,⟨⟨Z783,Z4128,Z783,Z783⟩,(R u91 Z1580 91),Z2412,Z3598⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3654,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z809,Z4152,Z809,Z809⟩,(R Z1654 u92 92),Z2471⟩,⟨⟨Z184,Z3879,Z184,Z184⟩,(R Z1011 u28 28),(R Z1865 u108 108),(R u120 Z2691 120)⟩,⟨⟨Z473,Z3968,Z473,Z473⟩,(R u85 Z1170 85),Z2026,(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨Z678,(R Z4078 u127 127),Z678,Z678⟩,Z1496,Z2340,Z3425⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3710,(R u65 Z64 65),(R u65 Z64 65)⟩,Z825,Z1727,(R Z2567 u58 58)⟩,⟨⟨Z291,Z3910,Z291,Z291⟩,(R u21 Z1048 21),(R u101 Z1895 101),(R u120 Z2791 120)⟩,⟨⟨Z498,Z3993,Z498,Z498⟩,Z1220,(R u120 Z2054 120),Z3204⟩,⟨⟨Z718,Z4098,Z718,Z718⟩,Z1527,Z2362,Z3458⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3762,(R u65 Z115 65),(R u65 Z115 65)⟩,Z922,Z1761,(R Z2645 u123 123)⟩,⟨⟨(R Z352 u69 69),Z3930,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 Z1080 21),(R u101 Z1934 101),(R u120 Z2842 120)⟩,⟨⟨(R Z538 u27 27),(R Z4015 u127 127),(R Z538 u27 27),(R Z538 u27 27)⟩,Z1288,(R (R Z2142 u41 41) u58 58),(R Z3313 u127 127)⟩,⟨⟨Z765,Z4115,Z765,Z765⟩,Z1547,Z2385,Z3522⟩⟩,⟨⟨⟨Z159,Z3824,Z159,Z159⟩,(R Z962 u27 27),Z1814,Z2675⟩,⟨⟨(R u1 Z408 1),Z3948,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1128,(R u37 Z1971 37),(R u121 Z2939 121)⟩,⟨⟨Z622,Z4044,Z622,Z622⟩,(R (R (R u91 Z1389 91) u92 92) u123 123),(R u37 Z2285 37),Z3339⟩,⟨⟨Z787,Z4133,Z787,Z787⟩,Z1587,Z2421,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3661,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z813,Z4158,Z813,Z813⟩,(R Z1658 u92 92),Z2485⟩,⟨⟨Z188,Z3885,Z188,Z188⟩,Z1018,(R Z1869 u108 108),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z478,Z3973,Z478,Z478⟩,Z1190,Z2042,(R u121 Z3137 121)⟩,⟨⟨Z693,Z4082,Z693,Z693⟩,Z1504,Z2344,Z3432⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3733,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 (R u65 Z868 65) 85),Z1734,(R Z2588 u122 122)⟩,⟨⟨Z305,Z3916,Z305,Z305⟩,(R u21 (R Z1059 u5 5) 21),Z1905,(R u120 Z2795 120)⟩,⟨⟨Z502,Z3997,Z502,Z502⟩,(R u120 Z1224 120),(R u121 Z2093 121),(R Z3209 u122 122)⟩,⟨⟨Z722,(R Z4102 u127 127),Z722,Z722⟩,Z1533,Z2368,Z3498⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3778,(R u65 Z127 65),(R u65 Z127 65)⟩,Z926,Z1791,Z2650⟩,⟨⟨Z372,Z3934,Z372,Z372⟩,(R u21 Z1085 21),(R u101 Z1938 101),(R u120 Z2889 120)⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4023,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R Z2166 u108 108) u122 122),Z3321⟩,⟨⟨(R Z772 u75 75),Z4119,(R Z772 u75 75),(R Z772 u75 75)⟩,Z1556,Z2390,Z3546⟩⟩,⟨⟨⟨Z172,Z3859,Z172,Z172⟩,(R u91 Z970 91),Z1834,(R u120 Z2679 120)⟩,⟨⟨(R u65 Z440 65),Z3952,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u21 Z1132 21),(R u101 Z1986 101),(R u121 Z2943 121)⟩,⟨⟨Z647,Z4065,Z647,Z647⟩,(R (R u91 (R Z1393 u75 75) 91) u123 123),(R u101 Z2311 101),Z3375⟩,⟨⟨Z791,Z4138,Z791,Z791⟩,Z1606,Z2437,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3668,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z817,Z4165,Z817,Z817⟩,(R u101 (R u65 Z1692 65) 101),Z2537⟩,⟨⟨(R Z270 u5 5),Z3897,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1036 u92 92),(R u37 Z1875 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z486,Z3979,Z486,Z486⟩,(R Z1205 u56 56),Z2046,Z3158⟩,⟨⟨Z701,Z4086,Z701,Z701⟩,Z1513,Z2349,Z3437⟩⟩,⟨⟨⟨Z87,Z3747,Z87,Z87⟩,Z894,Z1752,(R Z2593 u122 122)⟩,⟨⟨Z331,Z3921,Z331,Z331⟩,(R u85 Z1066 85),(R u37 Z1909 37),Z2804⟩,⟨⟨Z506,Z4002,Z506,Z506⟩,(R u120 Z1228 120),(R u121 Z2106 121),Z3302⟩,⟨⟨Z743,Z4106,Z743,Z743⟩,Z1539,Z2372,Z3509⟩⟩,⟨⟨⟨Z146,Z3800,Z146,Z146⟩,Z930,Z1799,Z2657⟩,⟨⟨Z379,(R Z3939 u127 127),Z379,Z379⟩,(R u85 Z1105 85),Z1957,(R u120 Z2902 120)⟩,⟨⟨(R (R Z612 u75 75) u92 92),Z4031,(R (R Z612 u75 75) u92 92),(R (R Z612 u75 75) u92 92)⟩,Z1322,Z2170,Z3325⟩,⟨⟨Z778,Z4124,Z778,Z778⟩,Z1563,Z2402,Z3566⟩⟩,⟨⟨⟨Z176,Z3863,Z176,Z176⟩,(R u91 Z980 91),(R Z1842 u44 44),Z2683⟩,⟨⟨Z460,Z3956,Z460,Z460⟩,(R u21 Z1143 21),(R u101 Z1998 101),(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨Z654,Z4069,Z654,Z654⟩,(R u21 Z1461 21),(R u101 Z2322 101),Z3385⟩,⟨⟨Z795,Z4142,Z795,Z795⟩,(R (R Z1629 u28 28) u64 64),(R (R Z2456 u44 44) u64 64),Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3641,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z806,Z4148,Z806,Z806⟩,Z1646,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z181,Z3875,Z181,Z181⟩,Z1001,Z1848,Z2688⟩,⟨⟨Z470,Z3963,Z470,Z470⟩,(R u85 Z1167 85),Z2018,Z3052⟩,⟨⟨(R Z670 u69 69),Z4074,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u85 Z1488 85),Z2333,Z3412⟩⟩,⟨⟨⟨Z61,Z3692,Z61,Z61⟩,Z822,Z1723,(R (R Z2562 u49 49) u58 58)⟩,⟨⟨Z288,Z3907,Z288,Z288⟩,(R Z1041 u92 92),(R u101 Z1890 101),(R Z2776 u56 56)⟩,⟨⟨Z495,Z3988,Z495,Z495⟩,(R u120 Z1217 120),(R u120 Z2051 120),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z712,Z4092,Z712,Z712⟩,Z1519,Z2358,Z3449⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3758,(R u1 Z102 1),(R u1 Z102 1)⟩,Z906,Z1757,(R Z2641 u123 123)⟩,⟨⟨Z344,Z3927,Z344,Z344⟩,(R u21 Z1077 21),(R u37 Z1915 37),(R Z2829 u56 56)⟩,⟨⟨Z513,Z4011,Z513,Z513⟩,(R u121 (R u91 Z1274 91) 121),(R (R Z2139 u41 41) u44 44),(R u120 Z3308 120)⟩,⟨⟨Z749,Z4112,Z749,Z749⟩,Z1544,Z2379,Z3517⟩⟩,⟨⟨⟨Z155,Z3817,Z155,Z155⟩,Z942,Z1810,(R Z2668 u56 56)⟩,⟨⟨Z404,Z3944,Z404,Z404⟩,(R u85 Z1110 85),(R u37 Z1962 37),(R u120 Z2909 120)⟩,⟨⟨(R (R Z617 u92 92) u108 108),Z4039,(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,(R Z1339 u122 122),(R (R Z2222 u75 75) u123 123),Z3333⟩,⟨⟨Z784,Z4130,Z784,Z784⟩,Z1582,Z2413,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3656,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z810,(R Z4153 u127 127),Z810,Z810⟩,(R Z1655 u92 92),(R Z2482 u108 108)⟩,⟨⟨Z185,Z3880,Z185,Z185⟩,(R Z1013 u28 28),(R Z1866 u108 108),(R u120 Z2692 120)⟩,⟨⟨Z474,Z3969,Z474,Z474⟩,Z1180,Z2029,(R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123)⟩,⟨⟨Z688,Z4079,Z688,Z688⟩,Z1500,Z2341,Z3427⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3712,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 (R u1 Z836 1) 21),Z1728,Z2570⟩,⟨⟨Z293,Z3911,Z293,Z293⟩,(R u21 Z1050 21),(R u101 Z1898 101),(R u120 Z2792 120)⟩,⟨⟨Z499,Z3994,Z499,Z499⟩,(R u120 Z1221 120),Z2055,(R Z3205 u122 122)⟩,⟨⟨Z719,Z4099,Z719,Z719⟩,Z1529,Z2365,Z3460⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3763,(R u65 Z117 65),(R u65 Z117 65)⟩,Z923,Z1762,(R Z2646 u123 123)⟩,⟨⟨Z353,Z3931,Z353,Z353⟩,(R u21 Z1081 21),(R u101 Z1935 101),(R Z2858 u127 127)⟩,⟨⟨Z565,(R Z4016 u127 127),Z565,Z565⟩,Z1305,(R (R Z2143 u44 44) u58 58),Z3317⟩,⟨⟨Z766,Z4116,Z766,Z766⟩,Z1548,Z2386,Z3524⟩⟩,⟨⟨⟨Z160,Z3825,Z160,Z160⟩,(R u91 Z967 91),Z1817,Z2676⟩,⟨⟨(R u1 Z411 1),Z3949,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1129,(R u37 Z1973 37),(R u121 Z2940 121)⟩,⟨⟨(R Z639 u5 5),Z4047,(R Z639 u5 5),(R Z639 u5 5)⟩,(R (R (R u91 (R Z1390 u75 75) 91) u92 92) u123 123),(R (R Z2299 u41 41) u61 61),Z3351⟩,⟨⟨Z788,Z4134,Z788,Z788⟩,(R u91 Z1591 91),Z2426,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3663,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z814,Z4159,Z814,Z814⟩,Z1659,(R Z2486 u108 108)⟩,⟨⟨Z190,Z3886,Z190,Z190⟩,Z1019,(R Z1870 u108 108),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z479,Z3974,Z479,Z479⟩,Z1193,(R u120 Z2043 120),(R u121 Z3138 121)⟩,⟨⟨Z694,Z4083,Z694,Z694⟩,Z1507,Z2345,Z3433⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3742,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 (R u65 Z873 65) 85),Z1749,(R Z2589 u122 122)⟩,⟨⟨Z308,(R Z3917 u127 127),Z308,Z308⟩,(R u85 Z1060 85),(R u37 Z1906 37),Z2796⟩,⟨⟨Z503,Z3998,Z503,Z503⟩,Z1225,(R u121 Z2096 121),(R Z3210 u122 122)⟩,⟨⟨Z723,Z4103,Z723,Z723⟩,Z1536,Z2369,Z3500⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3780,(R u65 Z130 65),(R u65 Z130 65)⟩,Z927,Z1796,Z2651⟩,⟨⟨Z374,Z3935,Z374,Z374⟩,(R u21 Z1086 21),(R u101 Z1939 101),(R u120 Z2897 120)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4024,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,(R (R Z1313 u25 25) u58 58),(R (R Z2167 u108 108) u122 122),Z3322⟩,⟨⟨(R Z773 u75 75),Z4121,(R Z773 u75 75),(R Z773 u75 75)⟩,Z1557,Z2391,Z3547⟩⟩,⟨⟨⟨Z173,Z3860,Z173,Z173⟩,(R u91 Z971 91),Z1837,(R u120 Z2680 120)⟩,⟨⟨(R u65 Z441 65),Z3953,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u21 Z1133 21),(R u101 Z1995 101),(R u121 Z2944 121)⟩,⟨⟨Z648,Z4066,Z648,Z648⟩,Z1447,(R u101 Z2313 101),Z3380⟩,⟨⟨Z792,Z4139,Z792,Z792⟩,Z1608,Z2439,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3670,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z818,(R Z4166 u127 127),Z818,Z818⟩,(R u101 (R u65 Z1698 65) 101),Z2541⟩,⟨⟨(R Z272 u5 5),Z3899,(R Z272 u5 5),(R Z272 u5 5)⟩,(R Z1037 u92 92),(R u37 Z1879 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z488,(R Z3980 u127 127),Z488,Z488⟩,(R Z1206 u56 56),(R u120 Z2047 120),Z3178⟩,⟨⟨Z705,Z4087,Z705,Z705⟩,Z1514,Z2352,Z3439⟩⟩,⟨⟨⟨Z88,Z3749,Z88,Z88⟩,Z896,Z1753,Z2594⟩,⟨⟨Z332,Z3922,Z332,Z332⟩,(R u85 Z1068 85),(R u37 Z1910 37),Z2806⟩,⟨⟨Z507,Z4003,Z507,Z507⟩,Z1229,(R u121 Z2109 121),(R u120 Z3304 120)⟩,⟨⟨Z745,Z4107,Z745,Z745⟩,Z1540,Z2373,Z3510⟩⟩,⟨⟨⟨Z149,Z3810,Z149,Z149⟩,Z932,Z1800,Z2661⟩,⟨⟨Z400,Z3940,Z400,Z400⟩,(R u85 Z1106 85),Z1958,(R u120 Z2903 120)⟩,⟨⟨(R (R Z613 u75 75) u108 108),Z4032,(R (R Z613 u75 75) u108 108),(R (R Z613 u75 75) u108 108)⟩,Z1331,(R (R Z2217 u108 108) u123 123),Z3326⟩,⟨⟨Z780,Z4125,Z780,Z780⟩,Z1573,Z2404,Z3568⟩⟩,⟨⟨⟨Z177,Z3864,Z177,Z177⟩,(R u91 Z982 91),(R Z1843 u44 44),(R u120 Z2684 120)⟩,⟨⟨Z462,Z3958,Z462,Z462⟩,(R u85 Z1156 85),(R u101 Z1999 101),(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨Z656,Z4070,Z656,Z656⟩,(R u85 Z1475 85),Z2325,Z3386⟩,⟨⟨Z796,Z4143,Z796,Z796⟩,(R (R Z1631 u28 28) u64 64),(R Z2457 u44 44),Z3620⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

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
private def s2756114 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260753) (lf 57349) (lf 57349)) (node (lf 106113677910161) (lf 138553766936676) (lf 106113677910161) (lf 106113677910161)) (lf 9445602264933595480224) (lf 15504023779)) (node (node (lf 110510650499205) (lf 10939924496) (lf 110510650499205) (lf 110510650499205)) (lf 10920940892388331913224) (lf 745551) (lf 68726792429613)) (node (node (lf 46731190542357) (lf 10604077086) (lf 46731190542357) (lf 46731190542357)) (lf 35737416605713) (lf 14027432137) (lf 1153060609606779068)) (node (node (lf 85835946946058649289785356) (lf 123158187999296) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 35738221977645) (lf 68725718605909) (lf 3440925))) (node (node (node (lf 4630585349) (lf 3211615) (lf 4630585349) (lf 4630585349)) (lf 1351843) (lf 55531042021381) (lf 1062977070778040484)) (node (node (lf 95118293082253) (lf 10200834072) (lf 95118293082253) (lf 95118293082253)) (lf 10994736881380318609442) (lf 5436448781) (lf 16040911023)) (node (node (lf 117110136316053) (lf 14362001443) (lf 117110136316053) (lf 117110136316053)) (lf 12953460905) (lf 186923151433748) (lf 3195139)) (node (node (lf 1302559) (lf 15302418532) (lf 1302559) (lf 1302559)) (lf 139100906021021) (lf 123709890863261) (lf 3260715))) (node (node (node (lf 1543577607) (lf 3244397) (lf 1543577607) (lf 1543577607)) (lf 99517413499013) (lf 56630687899719) (lf 66527500755017)) (node (node (lf 927837190414786694) (lf 138548666662936) (lf 927837190414786694) (lf 927837190414786694)) (lf 7315234829) (lf 6376005711) (lf 1153051262549885104)) (node (node (lf 13745439023113) (lf 1335422) (lf 13745439023113) (lf 13745439023113)) (lf 103915996995749) (lf 14430150809) (lf 3178761)) (node (node (lf 855771900802187406) (lf 15772221512) (lf 855771900802187406) (lf 855771900802187406)) (lf 9298023808193998979228) (lf 69825498701911) (lf 3162431))) (node (node (node (lf 40134925950983) (lf 3219847) (lf 40134925950983) (lf 40134925950983)) (lf 11342766215) (lf 57729259970569) (lf 16712016101)) (node (node (lf 1204243) (lf 15771861020) (lf 1204243) (lf 1204243)) (lf 7449485359) (lf 14966972559) (lf 17249018089)) (node (node (lf 120407194837147) (lf 109963242962996) (lf 120407194837147) (lf 120407194837147)) (lf 4094124059) (lf 1794139) (lf 3293461)) (node (node (lf 18143888220177) (lf 14362173526) (lf 18143888220177) (lf 18143888220177)) (lf 12819226783) (lf 1008928926708973774) (lf 3342661)))) (node (node (node (node (lf 1106053) (lf 3424597) (lf 1106053) (lf 1106053)) (node (lf 106113677893785) (lf 136354877866086) (lf 106113677893785) (lf 106113677893785)) (lf 581699) (lf 59930430971941)) (node (node (lf 110512261177481) (lf 116557896908816) (lf 110512261177481) (lf 110512261177481)) (lf 1044931881915957412) (lf 1679555) (lf 15906676941)) (node (node (lf 29139004465157) (lf 11274616867) (lf 29139004465157) (lf 29139004465157)) (lf 106114751783081) (lf 14027399313) (lf 17249050873)) (node (node (lf 85837127663781805736230924) (lf 15772155968) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 68723839311917) (lf 68725987057741) (lf 3162407))) (node (node (node (lf 78582687194285503361908741) (lf 3440993) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1351717) (lf 112713432342661) (lf 1892455)) (node (node (lf 112711552966797) (lf 105563317338136) (lf 112711552966797) (lf 112711552966797)) (lf 1925293) (lf 7315628109) (lf 16040960177)) (node (node (lf 117110136283269) (lf 15301640227) (lf 117110136283269) (lf 117110136283269)) (lf 12550840499) (lf 14832804037) (lf 3285391)) (node (node (lf 52231030431767) (lf 16643981379) (lf 52231030431767) (lf 52231030431767)) (lf 106115557073053) (lf 139103053717661) (lf 3211569))) (node (node (node (lf 4764917767) (lf 3285391) (lf 4764917767) (lf 4764917767)) (lf 6641602578041397330052) (lf 127008023060679) (lf 57731139051561)) (node (node (lf 44533509398541) (lf 10940022812) (lf 44533509398541) (lf 44533509398541)) (lf 15906250925) (lf 7449731143) (lf 1859795)) (node (node (lf 10805780629) (lf 109962437656616) (lf 10805780629) (lf 10805780629)) (lf 103366241173652) (lf 16711868617) (lf 3260685)) (node (node (lf 999903581619609742) (lf 117661971955796) (lf 999903581619609742) (lf 999903581619609742)) (lf 35738356146207) (lf 69825498701855) (lf 3350935))) (node (node (node (lf 22541666230281) (lf 3441021) (lf 22541666230281) (lf 22541666230281)) (lf 15503581351) (lf 12101532530700077023240) (lf 16712016073)) (node (node (lf 14161191059) (lf 10603487262) (lf 14161191059) (lf 14161191059)) (lf 11879702695) (lf 53331750412361) (lf 16846119099)) (node (node (lf 102815008776339) (lf 125356405981236) (lf 102815008776339) (lf 102815008776339)) (lf 16845873339) (lf 1558297154291458074) (lf 3293463)) (node (node (lf 53328528777233) (lf 14362329174) (lf 53328528777233) (lf 53328528777233)) (lf 11806208975238779502624) (lf 53332690051105) (lf 3457353)))) (node (node (node (node (lf 1204359) (lf 3359063) (lf 1204359) (lf 1204359)) (node (lf 106113677861009) (lf 16644923512) (lf 106113677861009) (lf 106113677861009)) (lf 1859779) (lf 1603338648727093284)) (node (node (lf 7379454317793767399558) (lf 126453501706256) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 1044931881915941000) (lf 1794255) (lf 15906480301)) (node (node (lf 86321931657363) (lf 12885426211) (lf 86321931657363) (lf 86321931657363)) (lf 11879702673) (lf 14295916691) (lf 17249050817)) (node (node (lf 121506840682637) (lf 13422362691) (lf 121506840682637) (lf 121506840682637)) (lf 68723570745373) (lf 68725718556701) (lf 3408169))) (node (node (node (lf 13221568645) (lf 3391845) (lf 13221568645) (lf 13221568645)) (lf 55528088969221) (lf 117111747289221) (lf 1071984270166999238)) (node (node (lf 25840603766799) (lf 116558433779736) (lf 25840603766799) (lf 25840603766799)) (lf 1417261) (lf 15906513101) (lf 17248919729)) (node (node (lf 7822230220957683957892) (lf 1925155) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12550824083) (lf 1761367) (lf 3350935)) (node (node (lf 86441664369572614550798350) (lf 1032259) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 139100905971885) (lf 9298167940976811344028) (lf 3391797))) (node (node (node (lf 11208351879) (lf 3252619) (lf 11208351879) (lf 11208351879)) (lf 8412526040113556504708) (lf 118211393151111) (lf 136904835916005)) (node (node (lf 82209907429036952849072136) (lf 13087506460) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 12684992653) (lf 14027448519) (lf 1040505)) (node (node (lf 17044376608787) (lf 125355600674856) (lf 17044376608787) (lf 17044376608787)) (lf 12819259559) (lf 16711852233) (lf 3244303)) (node (node (lf 35736342749213) (lf 14227955796) (lf 35736342749213) (lf 35736342749213)) (lf 11732696719620923932718) (lf 105785658223678075989245982) (lf 3473729))) (node (node (node (lf 79791760605864921497911300) (lf 3383707) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 26940786663433) (lf 114912455614601) (lf 893035)) (node (node (lf 1220629) (lf 105563719991326) (lf 1220629) (lf 1220629)) (lf 12819226767) (lf 53331750395921) (lf 208915598770268)) (node (node (lf 981886983952629915) (lf 136351522422836) (lf 981886983952629915) (lf 981886983952629915)) (lf 16845856923) (lf 14967070875) (lf 3424537)) (node (node (lf 53330676293657) (lf 15772418144) (lf 53330676293657) (lf 53330676293657)) (lf 1441187619047604256) (lf 12986944728738600452128) (lf 3195211)))) (node (node (node (node (lf 1597587) (lf 3277149) (lf 1597587) (lf 1597587)) (node (lf 8265006124671490523280) (lf 1925246) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 55531042054213) (lf 125909316706469)) (node (node (lf 9887797121271134789636) (lf 138548129792016) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 385059) (lf 1679437) (lf 69826438291503)) (node (node (lf 117110136283283) (lf 13422362659) (lf 117110136283283) (lf 117110136283283)) (lf 106114751766673) (lf 8043744303020015894674) (lf 17248821441)) (node (node (lf 8117414157133615939732) (lf 14362001475) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115557187741) (lf 139103053766869) (lf 3522857))) (node (node (node (lf 13221666949) (lf 3539301) (lf 13221666949) (lf 13221666949)) (lf 125905692598437) (lf 8412634141899923931268) (lf 1071983720075411622)) (node (node (lf 96217938927759) (lf 126454038577176) (lf 96217938927759) (lf 96217938927759)) (lf 7315267629) (lf 15906480269) (lf 1153052362330144944)) (node (node (lf 47830836387863) (lf 16644333688) (lf 47830836387863) (lf 47830836387863)) (lf 169328817643540) (lf 122060220809414) (lf 3482023)) (node (node (lf 122608365609119) (lf 123158724870216) (lf 122608365609119) (lf 122608365609119)) (lf 9298023808194401697964) (lf 53332690034775) (lf 3522869))) (node (node (node (lf 1122313) (lf 3473785) (lf 1122313) (lf 1122313)) (lf 56627600613383) (lf 8486430125394151096454) (lf 15638257833)) (node (node (lf 7674638247921714299016) (lf 123155772080156) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1433647) (lf 14966972615) (lf 1040471)) (node (node (lf 10404369013426366930962) (lf 138549740404776) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 1556646) (lf 16711950489) (lf 3522833)) (node (node (lf 53328528793625) (lf 14228111444) (lf 53328528793625) (lf 53328528793625)) (lf 12953575599) (lf 123710025162911) (lf 3178821))) (node (node (node (lf 92919001325703) (lf 83572547584016) (lf 92919001325703) (lf 92919001325703)) (lf 10920688686960707141640) (lf 647245) (lf 1925347)) (node (node (lf 29139004465171) (lf 117658348077086) (lf 29139004465171) (lf 29139004465171)) (lf 1450033) (lf 14027448521) (lf 1711436585126035516)) (node (node (lf 33537051025429) (lf 13087801408) (lf 33537051025429) (lf 33537051025429)) (lf 35738222026781) (lf 1810525) (lf 3244315)) (node (node (lf 106113677910173) (lf 126459138850916) (lf 106113677910173) (lf 106113677910173)) (lf 141300197744801) (lf 15101321437) (lf 3342667))))) (node (node (node (node (node (lf 286725) (lf 3293521) (lf 286725) (lf 286725)) (node (lf 123705863954577) (lf 15301853284) (lf 123705863954577) (lf 123705863954577)) (lf 1153027620231053472) (lf 8634112179769926238370)) (node (node (lf 92919001325701) (lf 98965710602256) (lf 92919001325701) (lf 92919001325701)) (lf 128104447402149) (lf 876623) (lf 13429720636300764741676)) (node (node (lf 29138736029701) (lf 136350046027806) (lf 29138736029701) (lf 29138736029701)) (lf 35737416572945) (lf 114912724066449) (lf 1139548160517701820)) (node (node (lf 85837127537679366701088780) (lf 125357211287616) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 35738221977629) (lf 53332555767885) (lf 3522845))) (node (node (node (lf 1409392645) (lf 3318163) (lf 1409392645) (lf 1409392645)) (lf 1368227) (lf 97926090784102505085681668) (lf 1044961022799544484)) (node (node (lf 112710479126669) (lf 10939990040) (lf 112710479126669) (lf 112710479126669)) (lf 1433773) (lf 6241755205) (lf 16040714415)) (node (node (lf 99516339626117) (lf 14362632278) (lf 99516339626117) (lf 99516339626117)) (lf 11879653521) (lf 186922681532436) (lf 3227907)) (node (node (lf 34636696870935) (lf 15435874371) (lf 34636696870935) (lf 34636696870935)) (lf 106115557138605) (lf 139103322218653) (lf 3309867))) (node (node (node (lf 4764803079) (lf 3309933) (lf 4764803079) (lf 4764803079)) (lf 125906229502117) (lf 98531217821735768159698950) (lf 57731273269289)) (node (node (lf 927837191354310790) (lf 10201579544) (lf 927837191354310790) (lf 927837191354310790)) (lf 11879686309) (lf 7449747535) (lf 2056419)) (node (node (lf 1261025489527685140) (lf 98967321215016) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 99517816152213) (lf 15101255881) (lf 3178765)) (node (node (lf 999887088878043278) (lf 136352864600136) (lf 999887088878043278) (lf 999887088878043278)) (lf 1564735) (lf 53332690001951) (lf 3211583))) (node (node (node (lf 13745036271621) (lf 3375485) (lf 13745036271621) (lf 13745036271621)) (lf 15503532199) (lf 12101532530700077023300) (lf 15638241481)) (node (node (lf 1543675923) (lf 136349911810076) (lf 1543675923) (lf 1543675923)) (lf 4228243495) (lf 16040714383) (lf 17181909224)) (node (node (lf 102814874558611) (lf 116560312827956) (lf 102814874558611) (lf 102814874558611)) (lf 4228341787) (lf 6376104027) (lf 3162391)) (node (node (lf 35736342732825) (lf 15772336214) (lf 35736342732825) (lf 35736342732825)) (lf 864796144299262110) (lf 1008928926708908190) (lf 3342663)))) (node (node (node (node (lf 1204357) (lf 3473749) (lf 1204357) (lf 1204357)) (node (lf 106113677893777) (lf 138553901154406) (lf 106113677893777) (lf 106113677893777)) (lf 1614019) (lf 59930162274341)) (node (node (lf 110512261243017) (lf 117657408552976) (lf 110512261243017) (lf 110512261243017)) (lf 8560081976655523119240) (lf 1794253) (lf 15906676909)) (node (node (lf 46732801187861) (lf 11275624488) (lf 46732801187861) (lf 46732801187861)) (lf 11879702697) (lf 15101206673) (lf 141304224751841)) (node (node (lf 121506840682651) (lf 136352327729216) (lf 121506840682651) (lf 121506840682651)) (lf 68723839311901) (lf 53332555702301) (lf 3211559))) (node (node (node (lf 9463472261) (lf 3490145) (lf 9463472261) (lf 9463472261)) (lf 29140078370853) (lf 125908377215173) (lf 128108608413863)) (node (node (lf 918828891648401540) (lf 10201096216) (lf 918828891648401540) (lf 918828891648401540)) (lf 1532079) (lf 7315496973) (lf 17248936145)) (node (node (lf 6641530511650192507012) (lf 15302156388) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12148170899) (lf 14832803989) (lf 3293443)) (node (node (lf 86440483642843358226989070) (lf 16644595832) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 139101174472877) (lf 139103053652125) (lf 3244337))) (node (node (node (lf 4765048839) (lf 3309935) (lf 4765048839) (lf 4765048839)) (lf 8412526040113757855906) (lf 118210990497927) (lf 66527500509225)) (node (node (lf 44533509398537) (lf 92369446043676) (lf 44533509398537) (lf 44533509398537)) (lf 12684992677) (lf 5302181903) (lf 1859763)) (node (node (lf 10268876937) (lf 116559507521576) (lf 10268876937) (lf 10268876937)) (lf 99517749035156) (lf 14430052505) (lf 3326221)) (node (node (lf 999903581552459918) (lf 123159530176596) (lf 999903581552459918) (lf 999903581552459918)) (lf 69823350956079) (lf 69825364451359) (lf 3375425))) (node (node (node (lf 40133852274697) (lf 3506557) (lf 40133852274697) (lf 40133852274697)) (lf 15503515783) (lf 12101532530700077006856) (lf 16712016041)) (node (node (lf 12013756563) (lf 10940039198) (lf 12013756563) (lf 12013756563)) (lf 12819243183) (lf 44535523123217) (lf 1135045110511911098)) (node (node (lf 120409073901723) (lf 126455917625396) (lf 120409073901723) (lf 120409073901723)) (lf 12819325083) (lf 14967087323) (lf 3326231)) (node (node (lf 53330676293661) (lf 125359358771296) (lf 53330676293661) (lf 53330676293661)) (lf 1441187619047702576) (lf 53332689952801) (lf 3490121)))) (node (node (node (node (lf 1335431) (lf 3359067) (lf 1335431) (lf 1335431)) (node (lf 123708011454617) (lf 16912449643) (lf 123708011454617) (lf 123708011454617)) (lf 1613893) (lf 13134568226422339960868)) (node (node (lf 7379454317793767399556) (lf 9664552976) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 385069) (lf 1925327) (lf 139104127590573)) (node (node (lf 99516071190675) (lf 12886237248) (lf 99516071190675) (lf 99516071190675)) (lf 106114751766697) (lf 14698602707) (lf 141304224555201)) (node (node (lf 121508719730829) (lf 13423370312) (lf 121508719730829) (lf 121508719730829)) (lf 95507501207548606221221916) (lf 105181121517887267174711324) (lf 3424553))) (node (node (node (lf 11074117765) (lf 3424613) (lf 11074117765) (lf 11074117765)) (lf 55528894275589) (lf 125907840311429) (lf 1071984270166999206)) (node (node (lf 9961593105863934074886) (lf 117657945423896) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 3288703013) (lf 14832738501) (lf 17248886993)) (node (node (lf 17044108140563) (lf 1335403) (lf 17044108140563) (lf 17044108140563)) (lf 1482805) (lf 1540282755446259734) (lf 3416479)) (node (node (lf 86441664369572614550765582) (lf 1597566) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 139100905971869) (lf 9298167940976811278492) (lf 3424565))) (node (node (node (lf 13355835527) (lf 3408249) (lf 13355835527) (lf 13355835527)) (lf 1368103) (lf 127007486173319) (lf 128108608659625)) (node (node (lf 82209907429036952849055752) (lf 109961632350236) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 15906349229) (lf 14966989007) (lf 991335)) (node (node (lf 32437673631771) (lf 126455112319016) (lf 32437673631771) (lf 32437673631771)) (lf 12752142502) (lf 16711852185) (lf 3260687)) (node (node (lf 53328528793629) (lf 15772319828) (lf 53328528793629) (lf 53328528793629)) (lf 11732696719070832476190) (lf 123710025195735) (lf 3506497))) (node (node (node (lf 84122371432583) (lf 3408255) (lf 84122371432583) (lf 84122371432583)) (lf 26940786647049) (lf 13490512009) (lf 909419)) (node (node (lf 15944596496403) (lf 13087522846) (lf 15944596496403) (lf 15944596496403)) (lf 16040583343) (lf 53331750363153) (lf 208915598770236)) (node (node (lf 981886983818403986) (lf 138550545711156) (lf 981886983818403986) (lf 981886983818403986)) (lf 9224227824150620029082) (lf 14698569883) (lf 3473689)) (node (node (lf 53330676293649) (lf 136354475212896) (lf 53330676293649) (lf 53330676293649)) (lf 1441187618913386528) (lf 1585320401457348640) (lf 3244363)))) (node (node (node (node (lf 873787397950718084) (lf 3293533) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1335331) (lf 138555109113976) (lf 1335331) (lf 1335331)) (lf 46734143692805) (lf 128108474179749)) (node (node (lf 86321394720901) (lf 9664708624) (lf 86321394720901) (lf 86321394720901)) (lf 483375) (lf 5436448837) (lf 69826438094895)) (node (node (lf 86321931657349) (lf 13423108168) (lf 86321931657349) (lf 86321931657349)) (lf 12953460909) (lf 1744981) (lf 1157563659344150720)) (node (node (lf 8117414157133615939724) (lf 14362894422) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 139101174472891) (lf 121510733455517) (lf 3162411))) (node (node (node (lf 13221798021) (lf 3228009) (lf 13221798021) (lf 13221798021)) (lf 99517145063557) (lf 8412670172895966150788) (lf 1908841)) (node (node (lf 113810124972175) (lf 10201423896) (lf 113810124972175) (lf 113810124972175)) (lf 3020201997) (lf 8707854109071898083468) (lf 1071986469257216176)) (node (node (lf 47830433718279) (lf 16912449571) (lf 47830433718279) (lf 47830433718279)) (lf 169328347742228) (lf 15101255893) (lf 3514795)) (node (node (lf 122606218076303) (lf 125357748158536) (lf 122606218076303) (lf 122606218076303)) (lf 9298023808194401697948) (lf 69825498701915) (lf 3178813))) (node (node (node (lf 13745036271623) (lf 3506553) (lf 13745036271623) (lf 13745036271623)) (lf 10847144907794593103878) (lf 1646665) (lf 136904835915977)) (node (node (lf 7674638256168252850316) (lf 125354795368476) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3288719399) (lf 16040714439) (lf 843863)) (node (node (lf 10404369013426501148690) (lf 11275321384) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 12752142502) (lf 16711753881) (lf 3178773)) (node (node (lf 35736342749201) (lf 123159664394326) (lf 35736342749201) (lf 35736342749201)) (lf 12953575583) (lf 123710025097375) (lf 3195205))) (node (node (node (lf 110512261111943) (lf 85771570872336) (lf 110512261111943) (lf 110512261111943)) (lf 10920940892388331929636) (lf 630851) (lf 2056427)) (node (node (lf 46732801122323) (lf 123155906297886) (lf 46732801122323) (lf 46732801122323)) (lf 35737416622121) (lf 114912858284177) (lf 141304224768189)) (node (node (lf 51129237069845) (lf 109964048269376) (lf 51129237069845) (lf 51129237069845)) (lf 68723839311931) (lf 53332555817045) (lf 3277083)) (node (node (lf 123705863954589) (lf 15301697636) (lf 123705863954589) (lf 123705863954589)) (lf 869299194305052832) (lf 15101305041) (lf 3178833))))) (node (node (node (node (node (lf 548869) (lf 3342673) (lf 548869) (lf 548869)) (node (lf 123708011454623) (lf 15435915366) (lf 123708011454623) (lf 123708011454623)) (lf 1153027620096835744) (lf 1876069)) (node (node (lf 110512261111941) (lf 105562780467216) (lf 110512261111941) (lf 110512261111941)) (lf 128104984289445) (lf 12175328519692063703106) (lf 13429788191944845393964)) (node (node (lf 46730922074117) (lf 138549069316126) (lf 46730922074117) (lf 46730922074117)) (lf 11215841098488869093392) (lf 15101206733) (lf 1153060608667254972)) (node (node (lf 85837127663781805736280084) (lf 126456722931776) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 68723839311925) (lf 68725987057749) (lf 3359007))) (node (node (node (lf 2483134469) (lf 3375457) (lf 2483134469) (lf 2483134469)) (lf 1466531) (lf 97926681079912863791333380) (lf 1062975421309026468)) (node (node (lf 95118293049477) (lf 92369177608216) (lf 95118293049477) (lf 95118293049477)) (lf 1417379) (lf 7315497029) (lf 1076488969238724782)) (node (node (lf 117108525670533) (lf 15033172003) (lf 117108525670533) (lf 117108525670533)) (lf 12953460881) (lf 1531274456545656852) (lf 3252619)) (node (node (lf 52228882915351) (lf 15436636262) (lf 52228882915351) (lf 52228882915351)) (lf 106115557138589) (lf 139103053717709) (lf 3326251))) (node (node (node (lf 1543626759) (lf 3342701) (lf 1543626759) (lf 1543626759)) (lf 125905692565637) (lf 118211393167559) (lf 66527500738633)) (node (node (lf 1187857) (lf 86871887822876) (lf 1187857) (lf 1187857)) (lf 12685025453) (lf 5436465167) (lf 2056403)) (node (node (lf 1261025489527685128) (lf 105564391079976) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 103915996881045) (lf 16711950551) (lf 3195149)) (node (node (lf 999903581619609754) (lf 138551887888456) (lf 999903581619609754) (lf 999903581619609754)) (lf 35738356244511) (lf 69825498701903) (lf 3244351))) (node (node (node (lf 22541666164741) (lf 3391869) (lf 22541666164741) (lf 22541666164741)) (lf 127004935774343) (lf 12101424440460528091144) (lf 15638241449)) (node (node (lf 1812111379) (lf 138548935098396) (lf 1812111379) (lf 1812111379)) (lf 7449468967) (lf 8781650092566125265038) (lf 16980599003)) (node (node (lf 120407060603027) (lf 117659824472116) (lf 120407060603027) (lf 120407060603027)) (lf 12819341499) (lf 6241869851) (lf 3227927)) (node (node (lf 53328528777241) (lf 136353804124246) (lf 53328528777241) (lf 53328528777241)) (lf 1581121) (lf 1843297) (lf 3408201)))) (node (node (node (node (lf 1335429) (lf 3490133) (lf 1335429) (lf 1335429)) (node (lf 123705863938193) (lf 15436071014) (lf 123705863938193) (lf 123705863938193)) (lf 1630403) (lf 1603340847951945796)) (node (node (lf 7379454313395251101828) (lf 123154966773776) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1044928033423917192) (lf 1925325) (lf 16980484301)) (node (node (lf 46732801122309) (lf 12080021539) (lf 46732801122309) (lf 46732801122309)) (lf 106114751783057) (lf 14430150867) (lf 141304224751809)) (node (node (lf 103914386186381) (lf 138551351017536) (lf 103914386186381) (lf 103914386186381)) (lf 68723570810925) (lf 68725987057693) (lf 3260711))) (node (node (node (lf 10000343173) (lf 3514795) (lf 10000343173) (lf 10000343173)) (lf 55528357437477) (lf 125907571875973) (lf 127008828350631)) (node (node (lf 918828892453707908) (lf 13087473688) (lf 918828892453707908) (lf 918828892453707908)) (lf 1532067) (lf 14027432133) (lf 17248936113)) (node (node (lf 7822122132367603810436) (lf 15435874339) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1532083) (lf 14295802005) (lf 3318163)) (node (node (lf 86441664234464075638292494) (lf 16912449603) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 139101174472861) (lf 9298167940976811344076) (lf 3260721))) (node (node (node (lf 11208302727) (lf 3342703) (lf 11208302727) (lf 11208302727)) (lf 8412490009117514285188) (lf 127007083520135) (lf 13282196222757368004680)) (node (node (lf 82208726765350394861289480) (lf 98966515908636) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 11611185293) (lf 6375989263) (lf 1728691)) (node (node (lf 87971199090824) (lf 117659019165736) (lf 87971199090824) (lf 87971199090824)) (lf 846776247694688404) (lf 16711868569) (lf 3162383)) (node (node (lf 1318945) (lf 125358553464916) (lf 1318945) (lf 1318945)) (lf 69823350956063) (lf 69825364353055) (lf 3408193))) (node (node (node (lf 40134926016521) (lf 3539325) (lf 40134926016521) (lf 40134926016521)) (lf 8486285992611741450374) (lf 114912455614661) (lf 15638012073)) (node (node (lf 14161240211) (lf 92369580261406) (lf 14161240211) (lf 14161240211)) (lf 12819226791) (lf 53331750412305) (lf 2072701)) (node (node (lf 120409073868947) (lf 12080472116) (lf 120409073868947) (lf 120409073868947)) (lf 16845889723) (lf 14832853147) (lf 3375385)) (node (node (lf 35736342700049) (lf 126458870415456) (lf 35736342700049) (lf 35736342700049)) (lf 1441187619047702560) (lf 53332555735073) (lf 3539273)))) (node (node (node (node (lf 1597575) (lf 3178845) (lf 1597575) (lf 1597575)) (node (lf 123708011454609) (lf 16913358972) (lf 123708011454609) (lf 123708011454609)) (lf 46734412161093) (lf 128108474425541)) (node (node (lf 15944059559941) (lf 15771762704) (lf 15944059559941) (lf 15944059559941)) (lf 483373) (lf 1794243) (lf 1957999)) (node (node (lf 99516339626131) (lf 1597475) (lf 99516339626131) (lf 99516339626131)) (lf 97318390276241) (lf 14430134419) (lf 17249018081)) (node (node (lf 6936696433977169445004) (lf 14227767363) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 95509714816837451367415836) (lf 139103322218715) (lf 3457321))) (node (node (node (lf 13221601413) (lf 3457381) (lf 13221601413) (lf 13221601413)) (lf 99517413531813) (lf 125908377182341) (lf 1044962122311188646)) (node (node (lf 9961593105864873598982) (lf 123155503644696) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 4094042157) (lf 15906480325) (lf 17248886961)) (node (node (lf 47830433718291) (lf 1925283) (lf 47830433718291) (lf 47830433718291)) (lf 33538661720085) (lf 14430134471) (lf 3449251)) (node (node (lf 88521357615247) (lf 116561655005256) (lf 88521357615247) (lf 88521357615247)) (lf 139100905906333) (lf 9298154428528259072156) (lf 3473717))) (node (node (node (lf 13356032135) (lf 3424633) (lf 13356032135) (lf 13356032135)) (lf 25841275035655) (lf 127008023044231) (lf 16712016103)) (node (node (lf 6493974569610265067656) (lf 116558702215196) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 15906218125) (lf 16040730831) (lf 991319)) (node (node (lf 50029859676187) (lf 11275165736) (lf 50029859676187) (lf 50029859676187)) (lf 1556658) (lf 16711950537) (lf 3440913)) (node (node (lf 18144022437905) (lf 136353669906516) (lf 18144022437905) (lf 18144022437905)) (lf 12953575611) (lf 123710025195679) (lf 3522881))) (node (node (node (lf 92918464454791) (lf 3506559) (lf 92918464454791) (lf 92918464454791)) (lf 57727649128485) (lf 14027399305) (lf 1941739)) (node (node (lf 29138736029715) (lf 109961766567966) (lf 29138736029715) (lf 29138736029715)) (lf 16040452239) (lf 12396576851988690042896) (lf 208915598639164)) (node (node (lf 981886983952621714) (lf 12080627764) (lf 981886983952621714) (lf 981886983952621714)) (lf 1548349) (lf 16846119067) (lf 3490073)) (node (node (lf 88521357631641) (lf 138553498501216) (lf 88521357631641) (lf 88521357631641)) (lf 106115691421857) (lf 1585320401457250336) (lf 3260747)))) (node (node (node (node (lf 1089541) (lf 3342685) (lf 1089541) (lf 1089541)) (node (lf 303139) (lf 16644030584) (lf 303139) (lf 303139)) (lf 55530236715013) (lf 130307497435301)) (node (node (lf 95117487743109) (lf 85772107743256) (lf 95117487743109) (lf 95117487743109)) (lf 876591) (lf 6241787981) (lf 13503516619794991923246)) (node (node (lf 99516339658901) (lf 14227767331) (lf 99516339658901) (lf 99516339658901)) (lf 11879686289) (lf 51132995510293) (lf 3162371)) (node (node (lf 8117414155484147122316) (lf 15033983072) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 103916399665309) (lf 139103053766813) (lf 3195179))) (node (node (node (lf 7231862348606289805445) (lf 3178861) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 125906229469349) (lf 1630279) (lf 57731273498697)) (node (node (lf 96217938911367) (lf 15771828248) (lf 96217938911367) (lf 96217938911367)) (lf 4094009357) (lf 1695823) (lf 1153052362329948336)) (node (node (lf 10256777031044682629126) (lf 16912769148) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 1387141674136010772) (lf 14430150857) (lf 3547567)) (node (node (lf 122608365592731) (lf 126457259802696) (lf 122608365592731) (lf 122608365592731)) (lf 9298023808194401632412) (lf 53332690034719) (lf 3195197))) (node (node (node (lf 22541666164743) (lf 3539321) (lf 22541666164743) (lf 22541666164743)) (lf 11745435815) (lf 57729796874309) (lf 136904835915945)) (node (node (lf 7674638256168252850312) (lf 126454307012636) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 4228259887) (lf 13893165199) (lf 2039929)) (node (node (lf 87421711769747) (lf 105565196386356) (lf 87421711769747) (lf 87421711769747)) (lf 1531963) (lf 1008923978503880856) (lf 3195157)) (node (node (lf 53328528793617) (lf 125358687682646) (lf 53328528793617) (lf 53328528793617)) (lf 106115691307167) (lf 122610245099679) (lf 3227973))) (node (node (node (lf 84122371432581) (lf 86871082516496) (lf 84122371432581) (lf 84122371432581)) (lf 10920940888539839889416) (lf 745549) (lf 1941613)) (node (node (lf 15944596496389) (lf 125354929586206) (lf 15944596496389) (lf 15944596496389)) (lf 35737416622097) (lf 15101206735) (lf 1153060609606910172)) (node (node (lf 33537050976269) (lf 116561118134336) (lf 33537050976269) (lf 33537050976269)) (lf 68723570860085) (lf 68725987057755) (lf 3293467)) (node (node (lf 88521357598865) (lf 15772450916) (lf 88521357598865) (lf 88521357598865)) (lf 1153027620231151792) (lf 15101304993) (lf 3211601))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3391829) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88521223381137) (lf 15772467302) (lf 88521223381137) (lf 88521223381137)) (lf 565315) (lf 59930430971973)) (node (node (lf 92919001391241) (lf 109960827043856) (lf 92919001391241) (lf 92919001391241)) (lf 792726454291169416) (lf 1695949) (lf 16980484325)) (node (node (lf 46732801155093) (lf 10604232734) (lf 46732801155093) (lf 46732801155093)) (lf 11215908654132681342992) (lf 14027432081) (lf 1720444884026638398)) (node (node (lf 85837127663781805736280076) (lf 12885778496) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 35738221912093) (lf 53332555767837) (lf 3522847))) (node (node (node (lf 4630683653) (lf 3408225) (lf 4630683653) (lf 4630683653)) (lf 1859747) (lf 125907840344261) (lf 1062977070777794724)) (node (node (lf 112710479093893) (lf 98966247473176) (lf 112710479093893) (lf 112710479093893)) (lf 1532077) (lf 5167947789) (lf 17248936173)) (node (node (lf 117110136348821) (lf 15033720928) (lf 117110136348821) (lf 117110136348821)) (lf 1482931) (lf 14295916693) (lf 3260675)) (node (node (lf 52231030431771) (lf 1597547) (lf 52231030431771) (lf 52231030431771)) (lf 139101174472885) (lf 121510330736797) (lf 3178801))) (node (node (node (lf 2617434119) (lf 3211631) (lf 2617434119) (lf 2617434119)) (lf 125906229436549) (lf 127007486189767) (lf 66527500738601)) (node (node (lf 26939175837705) (lf 10469269532) (lf 26939175837705) (lf 26939175837705)) (lf 11879686285) (lf 6375989319) (lf 2056371)) (node (node (lf 1261025489527668744) (lf 13087604776) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 103366241173668) (lf 15101255833) (lf 3244301)) (node (node (lf 8191210140627843104910) (lf 13422805064) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 69823350956091) (lf 53332689936415) (lf 3277119))) (node (node (node (lf 40133852209157) (lf 3416479) (lf 40133852209157) (lf 40133852209157)) (lf 11745419399) (lf 12101532526851584983048) (lf 136904835899561)) (node (node (lf 1812127763) (lf 10470015004) (lf 1812127763) (lf 1812127763)) (lf 4228243471) (lf 1712209) (lf 16980598971)) (node (node (lf 120409073885339) (lf 123157382692916) (lf 120409073885339) (lf 120409073885339)) (lf 12685107355) (lf 6376087579) (lf 3277079)) (node (node (lf 35736342732817) (lf 138552827412566) (lf 35736342732817) (lf 35736342732817)) (lf 35738356260913) (lf 53332690051153) (lf 3424585)))) (node (node (node (node (lf 1597573) (lf 3539285) (lf 1597573) (lf 1597573)) (node (lf 123708011454621) (lf 16643981419) (lf 123708011454621) (lf 123708011454621)) (lf 1728707) (lf 1603340847951945764)) (node (node (lf 7379454317793297612932) (lf 125353990062096) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1044931881915957384) (lf 1695939) (lf 16980484269)) (node (node (lf 83418980840616371454885892) (lf 12080930868) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12953460911) (lf 14698586323) (lf 17249050849)) (node (node (lf 121506840682645) (lf 12885934144) (lf 121506840682645) (lf 121506840682645)) (lf 68723570810909) (lf 68725718556749) (lf 3326247))) (node (node (node (lf 11074084997) (lf 3539297) (lf 11074084997) (lf 11074084997)) (lf 55528894308389) (lf 125908377247941) (lf 131407143297191)) (node (node (lf 17043571204103) (lf 109961363914776) (lf 17043571204103) (lf 17043571204103)) (lf 1053944579064430754) (lf 14832771277) (lf 15906709713)) (node (node (lf 7822230218758660702340) (lf 15436374118) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1466515) (lf 990909030104334484) (lf 3326211)) (node (node (lf 86441664369572614550798358) (lf 16913031292) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 103915996946589) (lf 8265136760400524181660) (lf 3309873))) (node (node (node (lf 13355786375) (lf 3482023) (lf 13355786375) (lf 13355786375)) (lf 8412526037914533249156) (lf 127008023109831) (lf 15638257893)) (node (node (lf 82209907356971112272592904) (lf 105563585773596) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 15906218149) (lf 7449731087) (lf 137454121795762)) (node (node (lf 1269787) (lf 123156577386536) (lf 1269787) (lf 1269787)) (lf 103366241058964) (lf 16711950549) (lf 3211535)) (node (node (lf 18144022470681) (lf 126458065109076) (lf 18144022470681) (lf 18144022470681)) (lf 69823216607263) (lf 105784551419033653416149022) (lf 3440961))) (node (node (node (lf 40134926082057) (lf 3359103) (lf 40134926082057) (lf 40134926082057)) (lf 1384489) (lf 14027399367) (lf 9150634525732254580904)) (node (node (lf 945853788618653843) (lf 98966650126366) (lf 945853788618653843) (lf 945853788618653843)) (lf 11745419407) (lf 53331750395977) (lf 68726792364093)) (node (node (lf 837756402579759250) (lf 15772057652) (lf 837756402579759250) (lf 837756402579759250)) (lf 12550824091) (lf 16846151899) (lf 3408153)) (node (node (lf 53328528744465) (lf 15033262176) (lf 53328528744465) (lf 53328528744465)) (lf 11806208975238779502624) (lf 1585320401457348688) (lf 3162443)))) (node (node (node (node (lf 1335443) (lf 3244381) (lf 1335443) (lf 1335443)) (node (lf 8264866511433774596240) (lf 1032299) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 55530505183301) (lf 130307497681093)) (node (node (lf 9887797121270329483268) (lf 136349106503696) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 876589) (lf 1053962173398220994) (lf 69826438291535)) (node (node (lf 117108525670547) (lf 1597603) (lf 117108525670547) (lf 117108525670547)) (lf 11879686313) (lf 14698569875) (lf 17249018049)) (node (node (lf 8117288054694580748428) (lf 14228676692) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 106115557187765) (lf 123709890977949) (lf 3506473))) (node (node (node (lf 11074183301) (lf 3506533) (lf 11074183301) (lf 11074183301)) (lf 95119098552453) (lf 7822338331541218279556) (lf 1071984270166769830)) (node (node (lf 87420906365063) (lf 125354526933016) (lf 87420906365063) (lf 87420906365063)) (lf 3288702989) (lf 13758931085) (lf 1153052362330144976)) (node (node (lf 17044108140551) (lf 16643981347) (lf 17044108140551) (lf 17044108140551)) (lf 169328817643556) (lf 14967038151) (lf 3457285)) (node (node (lf 122606352326811) (lf 117661166649416) (lf 122606352326811) (lf 122606352326811)) (lf 7084401006900703232156) (lf 1826911) (lf 3506485))) (node (node (node (lf 891803995215036551) (lf 3449251) (lf 891803995215036551) (lf 891803995215036551)) (lf 56628003282983) (lf 7896134315035445444742) (lf 15638257865)) (node (node (lf 7674566190327676371080) (lf 117658213859356) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 8707709976289488437388) (lf 14027448463) (lf 1040487)) (node (node (lf 10404224882845128286226) (lf 136350717116456) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1458342) (lf 15101141145) (lf 3490065)) (node (node (lf 35736342749209) (lf 138552693194836) (lf 35736342749209) (lf 35736342749209)) (lf 106115691405471) (lf 123710025162959) (lf 3547567))) (node (node (node (lf 110510650499207) (lf 3539327) (lf 110510650499207) (lf 110510650499207)) (lf 57727649128457) (lf 8560226109437932765320) (lf 1958123)) (node (node (lf 46730922074131) (lf 116558836432926) (lf 46730922074131) (lf 46730922074131)) (lf 8781505959783715618958) (lf 12396644407632502292496) (lf 1711436585126035516)) (node (node (lf 1286173) (lf 12885450816) (lf 1286173) (lf 1286173)) (lf 35738222026805) (lf 9224371956933029675162) (lf 3522841)) (node (node (lf 88521357631633) (lf 15033417824) (lf 88521357631633) (lf 88521357631633)) (lf 141300197744817) (lf 1585320401323032608) (lf 3293515)))) (node (node (node (node (lf 872488965) (lf 3162463) (lf 872488965) (lf 872488965)) (node (lf 319523) (lf 16912466044) (lf 319523) (lf 319523)) (lf 55531042086981) (lf 1062977070778040516)) (node (node (lf 112709673787525) (lf 86871619387416) (lf 112709673787525) (lf 112709673787525)) (lf 876603) (lf 7315529805) (lf 16040911055)) (node (node (lf 99516071190661) (lf 14228414548) (lf 99516071190661) (lf 99516071190661)) (lf 106114751733905) (lf 186923151433796) (lf 3187075)) (node (node (lf 8117414157133615890572) (lf 15301640259) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 139100906021045) (lf 139103322218701) (lf 3244331))) (node (node (node (lf 1105927) (lf 3195245) (lf 1105927) (lf 1105927)) (lf 125905424130181) (lf 56630151028807) (lf 57731273498665)) (node (node (lf 113810124955783) (lf 136349643374616) (lf 113810124955783) (lf 113810124955783)) (lf 7315365933) (lf 5436465223) (lf 1153052362061512880)) (node (node (lf 1253401) (lf 1032227) (lf 1253401) (lf 1253401)) (lf 1387141674136010772) (lf 16711868629) (lf 3383707)) (node (node (lf 122608365592719) (lf 13422649416) (lf 122608365592719) (lf 122608365592719)) (lf 9298010295745849426076) (lf 53332690001999) (lf 3277117))) (node (node (node (lf 40133852209159) (lf 3187075) (lf 40133852209159) (lf 40133852209159)) (lf 127005338443943) (lf 44535120437257) (lf 128108608430249)) (node (node (lf 7674638256168252833928) (lf 10469859356) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3288719375) (lf 16040845519) (lf 25233924200)) (node (node (lf 102815008792731) (lf 13087703092) (lf 102815008792731) (lf 102815008792731)) (lf 4228358203) (lf 1117015867118911640) (lf 3277077)) (node (node (lf 53330676293663) (lf 126458199326806) (lf 53330676293663) (lf 53330676293663)) (lf 12819325087) (lf 122609976598687) (lf 3293509))) (node (node (node (lf 92918464454789) (lf 9663963152) (lf 92918464454789) (lf 92918464454789)) (lf 10920940892388331929608) (lf 876621) (lf 68726792429645)) (node (node (lf 29139004497941) (lf 126454441230366) (lf 29139004497941) (lf 29139004497941)) (lf 35737416605737) (lf 14027448465) (lf 1153060609606910140)) (node (node (lf 51129237020685) (lf 117660629778496) (lf 51129237020685) (lf 51129237020685)) (lf 68723570860061) (lf 53332555816989) (lf 3326235)) (node (node (lf 106113677910169) (lf 136354743648356) (lf 106113677910169) (lf 106113677910169)) (lf 1153027620231151776) (lf 9445746397716005126304) (lf 3244369))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe0c38185a911c5 0x215c4144a2186ea 0x17cc512c7711447 0x9041d7834e944f) (w 0xc9c1aa4a298246 0x48c11d834e9457 0xb2c1668194945b 0x20c64338830945f)) (q (w 0x1db439f88110a65 0x28ce2e18a31828a 0xce2299c5c30a65 0x219c4324a35820e) (w 0x1bc451cc827146f 0x30251ec5f31477 0x1b2c31942f585ea 0x44c08f801a947f))) (q (q (w 0x290e438886e9483 0xe0c522c0ff0671 0xcbc1968172948f 0x14ce09c85329493) (w 0xaba3c6c8490f19 0x26e21ebc3d707ba 0x270a525c55b0ab2 0x155e52589f30aae)) (q (w 0x22fc45785551169 0x215c3c045578aae 0x219c3e647818f66 0x287c386898e9497) (w 0x293e43087f0949b 0x405a84850e9e 0x21c44124005800a 0x29462fa886f016b)))) (q (q (q (w 0x15a3d9c8570f65 0x219c4034a538896 0x187a52bc82714ab 0x2d44084a598d0e) (w 0x296e1318634816b 0x1f4c52ec82d1055 0x1ec2530c5f514bf 0x1ec419d4a639496)) (q (w 0x2022533c73314cb 0x1ca43a94a6990ae 0x1d4e13280568e53 0xcfa535c8710f95) (w 0xaba536c7cf0f66 0x7d40e14a6f8626 0x29ce343870494e3 0x1bfa396c72d0ed1))) (q (q (w 0x208c3fb47698d8e 0x29d615084850f46 0xd2253bc26106ad 0x29ee08c8a798656) (w 0x6a53ec1190035 0xe9c3804a7f8896 0xa8439887a49503 0x2a0e1d987008f4b)) (q (w 0xaba542c6d91439 0x21443b24a878dce 0x2a2619383488ecb 0xaba3b5c7310ed5) (w 0x219c3d84a8b8586 0x24e44d5801a951b 0x16ac34687049357 0x2a4641687b6951f))))) (q (q (q (q (w 0x148c19d8a93901a 0x152c2ad89e4952b 0x270c2a689b6952f 0x213c4054a97952e) (w 0x18442918a99906a 0x2a7652b85f69537 0xd6254fc3b30691 0x29ac4374aa184ba)) (q (w 0x29ae54e852490df 0x29fa54ec82d1019 0xc841484a7f881a 0x884111828c9547) (w 0x215642b8854954b 0x1b341ab4aa78f9e 0x2aae37285769553 0x15da3d1c7a30541))) (q (q (w 0x6a556c51702ca 0xd5a475c8eb11e6 0x2a7a479c223044a 0xc841474a9f864e) (w 0x26da558c66d155f 0x21a2559c44f088e 0x1bd419c87b38f66 0x2ade2c6838f156b)) (q (w 0x215c4344ab981fe 0x2af63d986f49577 0x29f255fc22f067e 0x163437a4a7d8252) (w 0x2b0e38b897e9583 0x2732562c67d0d75 0x1c5c4be4ac78c42 0xbb417483fa9593)))) (q (q (q (w 0x292e52588649597 0x219c3c84acd87da 0x1e4c42b87ce959f 0x13642b885e095a3) (w 0x188a569c1c90382 0x1ba43674ad58856 0x2b6636c88c295af 0x22ca56dc1df113d)) (q (w 0xf341f84add95b2 0x1f9a570c1df15bf 0x2b964148ae390ae 0x2ba62fa8ae788d2) (w 0x1e7c575c8510e45 0xec41574aed800e 0x2bc642b879295df 0x2bba579c5790a5d))) (q (q (w 0x2bac3f9439f873e 0x1bca575c485000e 0xdb43754aef8cfa 0x2bd619786cf06aa) (w 0x2bde29f86d91165 0x1bd251dca3b0bdd 0x1bd257cc73310ca 0x2bee2fb8a399472)) (q (w 0xd2a57ec8510fe5 0x2bdc4614aff864e 0x201c43387e495ef 0x2c0e52b851e9603) (w 0x2c160b0859d0aed 0xe861d083b5055d 0x1cba583c22f0c21 0x217c3f7472f8e62)))))) (q (q (q (q (q (w 0xa42398c4850e86 0x2c2611e86210d62 0x2c2e39988070a3d 0xb2c1574b0d8fca) (w 0x28ac1a5834907be 0x45400d4b0f864e 0xc9c588c3490246 0xe141c588a7113a)) (q (w 0xcb43674b1386ea 0x2c5e28986e9162b 0x1a243458497055e 0x104c20c88b70c3e) (w 0x1cd4404851f117a 0x103458986f510d2 0x18b431580550446 0x22c42c288b3089e))) (q (q (w 0x1c5c4548ad915ee 0x2bde13487091182 0x2a7a53cc11514f1 0x8bc13d4b19822a) (w 0x2c7619682ae9637 0x2b7254fc123153d 0x2bde57b88af0892 0x2c7e2c3810b0a41)) (q (w 0x1b8a590c2290675 0x2bde57b8b238c56 0x21a439a88090a3d 0xe14593c6f5164b) (w 0x8bc32486109653 0x2c9620c8b249657 0x25ea596c3d507fd 0x17ca597c9830832)))) (q (q (q (w 0x1a2430f4b3194ae 0x2b3656686f49667 0xce459aca6307d9 0x2ce651c85f2966f) (w 0x76429980b50be5 0x2cee52586f2816b 0x1dba519c1391465 0x2cf60a386f9146e)) (q (w 0x1e5c59fc82d0fd5 0x1dda5a1c4691683 0x2d160a387778e7a 0xf5a5a3c2631295) (w 0x7e420284030752 0x2d2e06180dc9693 0x2d0e3248b4304f9 0x23325a6c4190a3d))) (q (q (w 0x29a44344b4f8202 0xe1455e8a3496a3 0x14825aac98f16a7 0x2d664358b57953a) (w 0x16141c28b5b8dea 0x1c8c0034b5d820e 0x2ad2392c7250e47 0x2d5c3db4b5f870a)) (q (w 0x201a5b0c33b16af 0x1924292827d159e 0x82c2024acf8832 0xba41fe4b63864a) (w 0x289c0a34b6585da 0x2d9e3248466944f 0x1bc3248b0d08cd 0x2dae15386ea96d3))))) (q (q (q (q (w 0x7125b6c67d0de1 0x1b644b24b6f82be 0x2dce1ba86f496e3 0x1aec01d84ad086d) (w 0x144c56b4b758c42 0x1a24157849715af 0x187a5bbc6750d16 0x1bc5b34b7596ea)) (q (w 0x258420c896896cf 0x1bc42738ac496f3 0x209c4348b7b8bee 0x201c40487330e6a) (w 0x98c4a44b7d8b0a 0x1064305860704f6 0x1fbc38f883d0d06 0x12942dd85c5090a))) (q (q (w 0x1bc42f983890ce2 0x21943c9882b0dea 0x1f4c39987350e76 0x94c1f887cd0f9e) (w 0x2dea5bfc4070b0a 0x1ccc39d88651056 0x20ae2c287cd0fa6 0x2dee465806f11a5)) (q (w 0xdc0a3801b022a 0xc9c1a4834701e2 0x2e0e5bc82631703 0x20a439a87710c3e) (w 0x88c35d84e70bee 0x88c5c14b858826 0x2e0611e8b809707 0x117422f827d1285)))) (q (q (q (w 0x8a45c0896104c6 0x209c2fb8b830c46 0x2194399876f0f22 0xe2c5c2867d0de2) (w 0xbe441583ed06ea 0x7c4129822316fe 0x11762c28b530826 0x88c1348b1d06a9)) (q (w 0x187c34586751057 0x2dfe209862d0c56 0xf0c5bf8a2b16f1 0x1542068b5308ba) (w 0x1124316862f0c56 0xd445bb445d8b0a 0x1a2c11182691056 0x123457a4b778cea))) (q (q (w 0xec00d84370916 0x2ddc246c61f0c42 0x88c206853515eb 0x1124316862b00aa) (w 0x2dfe376851b089e 0x25a44a1864908c5 0x1bd41ba8a8912c2 0x1ccc39a88650fce)) (q (w 0x41c2fb88271052 0x2df435d852509ce 0xdb415747e78b0a 0xc9c3678a2b0cf6) (w 0x3c42924b818496 0x16145be87e71707 0x2e061618b808fcf 0x220a5c2c327068d))))))) (q (q (q (q (q (q (w 0x1bd41c2896109e6 0x1494404873510d2 0x1e4a5c3c58514d6 0x13cc13f85f71446) (w 0x250c441864900de 0x2e1c083896112d2 0x161418e82c5170a 0x1b3a511c2f903e2)) (q (w 0xabc415832d06da 0x25ba5c3c2690446 0x19ec3678b53064e 0x1f9c5c08a23170e) (w 0x94c111843d0a6a 0x1124316862f0c56 0x9a413181f10b0a 0x1e6639e87988fcf))) (q (q (w 0x28b44b7c32b0035 0x2df428f4a238692 0x2dfc22e87e6945b 0x2dfe12f82ae8fcf) (w 0x11743f386b11459 0x2bdc317862b03e2 0x257222ec5851646 0x2cac4a247e78e2e)) (q (w 0x260a516c71712f6 0x1ce441a8a2d0e2e 0x1f9c08385251016 0x103429a848c8fcf) (w 0x1bc433e87e7091b 0x147c404873510d2 0x18b431580550446 0x98c28d84490dda)))) (q (q (q (w 0x28b638b8b2e8fcf 0x19d41678535170d 0x104c516861f0c46 0x1124316862b0fce) (w 0x57c0cd47e78b0a 0x2e06083833a945b 0x1ee25c4c15f055d 0x106c4dd473d8e7a)) (q (w 0x2bb41504b8b8842 0x1f9e3f38af695db 0x2e125c6c45d1646 0x12d421b4b8f8486) (w 0x2c2431086230062 0x88c2464b09847a 0x3c457f448d80aa 0x2024209861d0a4a))) (q (q (w 0x19f437888690e6a 0x14545c348098b0a 0x188c12182470036 0x103433a88090446) (w 0x2e34316862b00aa 0x146c316862b091a 0x17da404c6ed0892 0x3c40774b9195ca)) (q (w 0x125c0f88575028e 0x1bc38b8689131e 0x1ccc3b789c712b6 0xcac36786f110ca) (w 0x1034123801b0a2a 0x19f433a80550446 0x10dc01c8afe9727 0x2c245c98623096a))))) (q (q (q (q (w 0x1236376840d091a 0x2992584c717131d 0x2d4c4a14b93820e 0x16145aa4b95928a) (w 0x2024246871712ea 0x146c57b862d0c56 0x2c8c2c2844f0892 0xccc5a987e6891b)) (q (w 0x1f9e591858515ee 0x1bc23cfc79f0541 0xc8c5be480996b2 0x1dbc0a3806f12b6) (w 0x201c27987331136 0x280c20c852514d6 0x18ac58481f1138e 0x2d662c284490c5e))) (q (q (w 0x25125bec06f08cd 0x1ccc3f2826316ce 0x2cbc4bd8525100e 0x112421e87171306) (w 0x1fcc2424b978b0a 0x2e6e1cb82ae9733 0x2bdc5ac845d172d 0x25125acc48d1646)) (q (w 0x260c2c2843d16d2 0x2e5e38b897b165e 0xe761d7839d055d 0x233c5cb825f1446) (w 0x11745c687171312 0x112402a8223081a 0x404078848d1646 0x25ba22ecaf716b2)))) (q (q (q (w 0x25be1a783490476 0x288e4c4839d119d 0x25bc50c839d11cd 0x154111840d04be) (w 0x256c20c8b6892df 0x118a5b4c9c71406 0x2da25c6c5f715ca 0x1614224843d12de)) (q (w 0x11744ba810101e2 0x2bdc24687e716b2 0x12363848a1e88bb 0xecc54186c70699) (w 0x25be02c81468fcf 0x18825acc58714d5 0x219c3b74b698d0e 0x1f925cec7b1172f))) (q (q (w 0x4044694b9f9062 0x2e8e41887909743 0x23a5d2c0370691 0xb2c1a44ba7805e) (w 0x2eae42787e89753 0x41c5a74bad8ee6 0x2ebe05082d6969f 0x17da5d8c7cf07e1)) (q (w 0x18825d9c147144a 0x104c2914bb58d26 0x2ee638486e2976f 0x7944674bbb8c56) (w 0x29543b74bbd83e2 0x1a5e0c523177f 0x299238ec71f0e3a 0x1c7e1178147172e)))))) (q (q (q (q (q (w 0x25ca532c22315e9 0x3c4083822915fe 0x1dcc3cb814704fa 0x1fa43f587390e76) (w 0x280420c864916ce 0x2564037853514ca 0x10f420681f104c6 0x18b4315805504a6)) (q (w 0x11244e2844f0a36 0x263438b8b228a6b 0x2bdc22e8bbb0a6a 0x1ccc403852088bb) (w 0xc9c1ce8b108a6b 0x1cee42787948e73 0x1b6450f47958ee6 0x11743f5c9e70fd3))) (q (q (w 0x1b645a98b0894cb 0x2c465a98ac295eb 0xfb45cbc3c31455 0x148440387330f9a) (w 0x2d62e180b4900f 0x239c080838b100d 0x28644ba82690e72 0x154111840d03e2)) (q (w 0x2efc0a148078b0a 0xf6c5154bc38a42 0x25d45e3c907178b 0x2efc2904bc9931e) (w 0x2d44038bc89797 0x2d636c843d0b0a 0x2d2403c21d1701 0x2c4205ac58515ea)))) (q (q (q (w 0x117459180b50b0a 0xfdc5a54af595ee 0xfb21fbc3db07f2 0xf0c1fb897f0716) (w 0x51c0348a2b1116 0x111c29a876f0f9a 0x1574237847303ca 0x9a439c894d11ae)) (q (w 0x88c2f2840d04c6 0x278c2c2851b00aa 0x2c8c05a8af512ca 0xfde57b845d14ca) (w 0xfe611182690e71 0x25941fb810111ae 0x103405a89e315ea 0x2c8c22e8af700aa))) (q (q (w 0x76451940b594ca 0x117642b877087ef 0x1ce60a1846f8f9e 0x2d23b8c22904f1) (w 0x14cc48340b58e12 0x1ccc5c9453393d2 0x18ac05a86e29467 0x299636c88d6816b)) (q (w 0x256a57ac2d3076d 0x1b644ec4b118db2 0x2d0e1178b429697 0x25325c9c1f7033d) (w 0x10d43114bc99622 0x2f3e0378144979b 0x124c15783651455 0xb2c29f855108ae))))) (q (q (q (q (w 0x9a41938aff0692 0x154111840d14fa 0x28ac1e18acc94fb 0x2bdc0f889d717a3) (w 0x29f44eb838b0b1a 0x23525e9cbbb016a 0x1544e98bd307f2 0x2b2453e80b5081a)) (q (w 0xfe605a8a7d1646 0x51a53ec229158d 0x2d45a54ac78206 0x139c5a189cc9593) (w 0x10f420686bb16ea 0x192413e4b43936a 0x2ddc4e64b75845e 0x2194399879116ea))) (q (q (w 0x1bc129867d0de6 0x2dde38b897d070a 0x1e4c5ba8a7d04f1 0xbe41f987cf0e6a) (w 0x7c41c28b771686 0x1034037871712fa 0x18b4317862b04a6 0x2c8c1fc896315ee)) (q (w 0x26d42278bbb13ae 0x2d456489c90892 0x279a05ac0b5168e 0x5740cc4a7d8db2) (w 0x10342a884569593 0x28406d4b4380aa 0x1ccc3d88338968f 0x1bcc17c8ac496ef)))) (q (q (q (w 0x2a4419c4ac587e6 0x2b4a5e9c7751523 0x2eb40a24bd587b6 0x2f5e18e80da975b) (w 0x2f664bf86d9131d 0x2f6e05a853f0e2e 0x2eec5eeca7d0919 0x2d25efc0b50a7e)) (q (w 0x2dac5c34be18a7e 0x18b45b5c6c50cf6 0x2d45f08b430922 0x1bc4764b439776) (w 0x8a419b48ed91ea 0x8a431189dc9777 0x1ec43c9833716ea 0x1f343e787330e6a))) (q (q (w 0x23e403783cd07da 0x18ac1298ab3129a 0x1b641c281f10c5a 0x98c21e88110a66) (w 0x1f2c4318ac48e67 0x18ac399873f0e6b 0x13441c281f10c5e 0x1cd61c287348e67)) (q (w 0xc0c0e481f71135 0x1cfe1f683f30786 0x2dd45018aef0c3d 0x219c42b88650f26) (w 0x1bc1c287cd0f9e 0x3fc2c68b3c8f63 0x1aec33e873f11ce 0x1bc3d883f305f2)))))))) (q (q (q (q (q (q (q (w 0x94c4ad89c70a66 0x1cd44388811070a 0x7dc0e4453383e2 0x2ae4399888b11ae) (w 0x113c26e84d90606 0x1b644a68bdf15ee 0xe141f683f30786 0x113c223853303e2)) (q (w 0x2bdc26c84d109ba 0x10f4315862d0c5e 0x1b644a6473397be 0x1cfe0378b748e6b) (w 0x1cd436c89b713ba 0x1e4c379867d0c3e 0x1f3c433885710ca 0x94c29987330f9a))) (q (q (w 0x18bc316862b087a 0x113c26e84d109b2 0x2f7c1c28af7088e 0x25342e0895a8a67) (w 0x2acc2e089c68e67 0x9d419b4735888e 0x1ccc39a806f08ce 0x1be443687d70f72)) (q (w 0x17cc17c86bb0cfa 0x1f343f2882707e6 0x1344317862b087a 0xe1457b81f1089e) (w 0x2be4299841317be 0x1b3a13acbdf070a 0x2dd239ac511065e 0x1e4e0378b671682)))) (q (q (q (w 0x214409a813b0e45 0x12142e087f31462 0x24a44cf89fb13ba 0x1c8e03787931406) (w 0x2acc3c9c6d9138d 0x1c8c5e44447888e 0x6c21a801d088e 0x16242be8b430e6a)) (q (w 0x2f7c299841304ea 0x103421e822304a6 0x12f405a862d00aa 0x9d657b81f1089e) (w 0x111e08b815d01dd 0x2594299c6d912e9 0x113c1fc82750e47 0x251213ac26317b6))) (q (q (w 0x9d459143f984c6 0x103429f845684eb 0x154402a80b504ea 0x297c2fb40b5816a) (w 0x1ec62a680b484eb 0x146436747f397ba 0x1b8c38487f29023 0x5840cc462b8c56)) (q (w 0xe3c0858ab48fe7 0xe140ef8b3890c7 0x219e36c897e90cb 0x77c518cb35066d) (w 0x2ace36c89c894bf 0x2b161c781d31671 0x2b4c0ae83511021 0xd4620681f514e2))))) (q (q (q (q (w 0x2dac1a8886311ad 0x23e422b849109ba 0x154206854d0ab6 0x1bb405a85e50c5a) (w 0x204631585850a36 0x13642a6855b08ad 0x15420686d91022 0x2f544be4811816a)) (q (w 0xe3c59c81cd03d6 0x2dac1a888d50b1a 0x115c24884d909ba 0x154c47b854d0ab6) (w 0x17943168055081a 0x204431586ed016a 0x2bde2a980b495a7 0x170457b854d1391))) (q (q (w 0x204605a881115a6 0xdbe1b8836f0d9d 0x27242c288651585 0x18ac05a85530db2) (w 0x2d42a688110b92 0x42c548880c9023 0xd44473838f163e 0x1bb42f2862d16d6)) (q (w 0x170c432435193b2 0x13741a889071612 0x27a422b849109b2 0x27642a6855b0b0a) (w 0x15420688110aa6 0x20821a8c62b016a 0x174426cc485149e 0xee61b383b88c57)))) (q (q (q (w 0xfca060c2ef0181 0x2c0c2f9462d8606 0xd443d88722901b 0x20461d18b9a86a3) (w 0x20aa1dec2cb0779 0x2bfc16582af06ca 0x124c54482690446 0xd44520855b08ae)) (q (w 0x15420682230f62 0xa9c1e040b5816a 0x2d459143518776 0x188c25a8620816b) (w 0xf062c888628777 0x1ec63eb87b90675 0x30a3dcc59116b5 0x1644290482185de))) (q (q (w 0x219633086e290c7 0x1bfc36382c3068d 0xc3c2014a418592 0x195438a86e2949f) (w 0xa8c15383e29523 0x2b4e30086349587 0x2c042354af78ca2 0x2aee55d88329603)) (q (w 0xc9c581cba51709 0x2c8e20c85229613 0x2cd60378069110d 0x2cf61d38a151021) (w 0x2d061cc83a9055d 0x10125a1c31b055d 0x21843ed4b5b8636 0xd1a5b5c7fd0fb7)))))) (q (q (q (q (q (w 0x2e6e1538329049a 0x119a5d2c05506ad 0xb340cf4bc9973e 0x1a5c34c8a7497ab) (w 0x2f761c7833c97b7 0x100c20283d91681 0xabc5a08b2c97bf 0x2cb65ef831b061e)) (q (w 0x2d6a5f0c30f1021 0x2d4437b4b5b8746 0x20ce42b883297c7 0xf5a41bc82d106d) (w 0x215e1ff84050636 0x1bda5f2c6691369 0x2aee30986f79576 0x20d25f3c25306ad))) (q (q (w 0xd941de4835909e 0xf5a1dec34b0692 0x2fa61ff84050632 0x2d0a17bc0b905ed) (w 0xffc20283d507b2 0x2fae13483529687 0xdca5f6c3d5055d 0xbc1a74bef82be)) (q (w 0x1a1c37f4bf1805a 0x2a2e1758a8a97e7 0x2a2a5fac04f0c69 0x10141a4834f0652) (w 0x2fe65a886f097ef 0x1cbc0034bfb8a3e 0x180432786348e5f 0x2ffe036846a97fb)))) (q (q (q (w 0xd5a600c04d06ad 0xf644084c0384d6 0x722602c4050806 0x2dc06e4c078172) (w 0x302e1b283e29813 0xd5a606c2470695 0x303e1938a2b05da 0x304e3738c11855e)) (q (w 0x302e5158c0f1815 0x1f525d4cba90695 0xbbc0e447d58fae 0x37a60ac3e106b2) (w 0x2c3c6054c178a16 0x30661938349181e 0x35241bc8370ee9 0x1b3a60dc04d00a2))) (q (q (w 0xf5c2014c1d81d2 0x240964c1f840a 0xf645274c218022 0xeac1cd82af149f) (w 0xeac1cd82ae9847 0x309e31c8a08984b 0xefa614c10b10c5 0x18c2615c2a30556)) (q (w 0x1f5c3c34c2d8c02 0x2a1636a8a848f0f 0x2372617caa707e1 0x234a618ca0b0716) (w 0x1f72619c9c50716 0x1096212848515fa 0x2bf66028be11685 0x1bf45f0c6c30c49))))) (q (q (q (q (w 0x1b1c33a86fe980b 0xe9c1ff834917ee 0xcc166824c97ef 0xbd627182f4986b) (w 0x302271c0511041 0x88461a40c180a2 0x19ee33d86ea9043 0x1162352c6770d49)) (q (w 0x10443014459881a 0x115e20684568c07 0x10ea28cc40f0a31 0x102c21b443b8816) (w 0x10e62058438886f 0x932136c22304d9 0x884124424d8442 0x93e110824e8493))) (q (q (w 0x92a128c22104a1 0x884545424b8442 0x1a1633886848dd7 0x96a341c6710d05) (w 0x1024221425b843e 0x108e20384228887 0x288a34ec6730d39 0xec45204a239226)) (q (w 0x2a2e1568b9a9483 0x2b125cdc20117d1 0x19cc5ed4ac58b1a 0x2c3e6078b0e97b7) (w 0x1a589c8ad1625 0x1c84003472b8e56 0x1e39380068e43 0xa82014c7370051)))) (q (q (q (w 0x1e7415047278f36 0xa863d082a08e6f 0x12123cdc7ef0909 0x1fd4242479d8fe2) (w 0x1fbe3fb84848f43 0x15a2242c7f90909 0x21c43c245699026 0x15a643885688f0b)) (q (w 0x1d5a014c84f0051 0x20b43ba4757905a 0x1e0e3eb87828eeb 0x1f023acc7d70eb1) (w 0x217c3a647c190be 0x1d8e42f87628e9b 0x207a3c4c85f0f11 0x217c39347d790be))) (q (q (w 0x1e6e42f879a8e4f 0x1d723a2c8610e89 0x21843de475d90c2 0x1fc6430883e8f7b) (w 0x1cda390c8610e41 0x21843ce473790c2 0x1f7642887dc8f3b 0x1d223fac8511075)) (q (w 0x21243d647499092 0x1fde42488008f5b 0xa82003c849000d 0x21243d042a19092) (w 0x1d8641187608f43 0x1f7a3bec8230ef9 0x208c40147df9046 0x2006411881a8ff3))))))) (q (q (q (q (q (q (w 0x1fba395c8230e55 0x1f243bf47ef9046 0x1e3e3e4878e8eff 0x6a3a5c7c90e95) (w 0x103c00d448f891e 0x102e205801a881f 0x6a3e4c9150035 0x103400d4803934e)) (q (w 0x1046208801a881b 0x6a244c4890035 0x251c00d4495892a 0x206e4d0801a9027) (w 0x6a40fc9930035 0x25e400d4823932e 0x20ee4d7801a905b 0x6a41fc9b30035))) (q (q (w 0x269400d48499336 0x2146456801a909f 0x6a42fc99d0035 0x234400d486192be) (w 0x6600c84968037 0x125a438c917092d 0x5424b400f801e 0x125e49a8870802b)) (q (w 0x1f22301c2270c05 0x24cc40147c98436 0x104611384109007 0x206a409c90b1025) (w 0x246c40f481b9256 0x208e48f8822903f 0x20ea416c9131059 0x250441f483b927a)))) (q (q (q (w 0x21264918848907f 0x2142427c92f109d 0x249c42f48519146 0x2186487886090bf) (w 0xd6200dc8c90035 0x228c589482b9056 0x22b6117833a90e3 0xcda468c22f0c25)) (q (w 0x2456546890b845e 0x3c00a80191355 0x2a9c1f649179422 0xae42528a74926b) (w 0x251e30786110ce2 0x257e5018419138d 0x25e64e386451405 0x264e1c2838b1199))) (q (q (w 0xffc186831917d9 0xf642014997880a 0x265c612830d1337 0x2686209852e933b) (w 0xfca4d2cc1b06ad 0xdc1a349a786ea 0xabc4d7ca8b0652 0x10141ff8a4105d6)) (q (w 0x20840cf49b397ee 0x4042924a8b869e 0x29ae0808a6a9627 0x51c5f4cbbf0a49) (w 0x2fde2c3810117db 0x51a5c8cb9108d5 0xb245434c359796 0x2bb2164c7050e02))))) (q (q (q (q (w 0x26ca12bc25704b2 0xb3c12649b3874e 0x1b1c1a38349006e 0x9ea61bc7050e02) (w 0x2e141a9822904a6 0x26bc1a44c39864e 0xc341574c3b8652 0x45441143198632)) (q (w 0x30fe2de85f2987b 0xc64373832917dd 0x87413d43298802 0x1b941b94c41843e) (w 0x245c157815d0656 0x2dc05d80b91356 0x37404d80a30142 0x310e508893901be))) (q (q (w 0x1b942ee85131609 0x13ec2818916960b 0x1640378c431386 0x310e28a80ee89f7) (w 0x4540ae8c458656 0x284418c8896988f 0x1c3b34c499272 0x11c625c13d0ecf)) (q (w 0x9fc08280f7189b 0x31043bb8147028a 0x4042904c4f8f32 0xd52629c58718a3) (w 0x2f144814c5587b6 0x316639d885898af 0x24dc6208c5b8dbe 0x317e2dd85f298bb)))) (q (q (q (w 0x2f9c13d4c618af6 0x31961ed890698c7 0x319e473820b1135 0x50a634c57b187d) (w 0x31b607b8c6b8266 0x31be2f98535104d 0x8a41a64c718af2 0xc9c63ac0f118e7)) (q (w 0x267c291861118ef 0x1b9c3804c79880e 0xe5415087be98f7 0x51c63a828098fb) (w 0x1d7a63fcaf108ba 0x15fc62f4c81800e 0x320e161824c98bf 0x9fc07980fd1899))) (q (q (w 0x1e643bb8147028a 0x183c1188422989b 0x8a46314c858c1a 0x60a631c327170a) (w 0xec21c4c8781e6 0x14f425a834d1913 0x1c04382852f0d8e 0x322e28685a9024e)) (q (w 0x245a646c2bf18f9 0x20b2647c5df0bba 0x324600780150032 0x324e037841908d5) (w 0x28640078015107d 0x26c04080de992b 0x325e03b8c088103 0x2dc64cc0a101a9)))))) (q (q (q (q (q (w 0x32765e28bbc9937 0x2c6441089a511d5 0x21f41938b85153e 0xf6c1fd48eb918a) (w 0x41421080289633 0x512014c23100ca 0x24a264fc05d026e 0x2e12650c21d0c1e)) (q (w 0x101c4cf86110452 0x2bce0788af29947 0x7940ec8c9d1189 0x32962c285f6993b) (w 0x14bc25b80350871 0x25ea653c127033e 0x1942114ca98a7a 0x1bd2655c2810c26))) (q (q (w 0x325c4d5437f86fe 0x101c28f4cad8102 0x23ae58c88ea995f 0x2dc52980a11835) (w 0xca441f83d700ee 0x226c38885090102 0x311c1d989411432 0xbe4194c6d1120e)) (q (w 0x2c660f781d9039a 0x2046238c971059 0x32c644288f10a12 0x7c40e682f91632) (w 0x2c6664e81ef03b2 0x9f410f80470e39 0x41407b860b028a 0x13d4290851f00d2)))) (q (q (q (w 0x1a1441e88430ff2 0x17dc2f9849f0982 0x325c41d4cb3995e 0x226462385090102) (w 0x2c6465ac8e5120a 0x7340f281d903de 0x1ddc17c82b91966 0x214c52a885d0f32)) (q (w 0x116c36f885b14ba 0x7640e683289633 0x7c40e68cb103de 0xca664e81ef03b2) (w 0x32c614b829d060d 0x51a575c13715d5 0x9cc1a68cb381e2 0xa744a383270452))) (q (q (w 0x1ddc3fe879d053e 0xa7e429883110ba 0x11c13e832718e5 0x3c407b84850e5e) (w 0xc0c0a38145130e 0x1ddc14f84f500d2 0xd32639c85d0f32 0x11c13e4cb7864e)) (q (w 0x1e643bb805d028a 0x32dc114860e9973 0xecc29080f11977 0x214c58c883114aa) (w 0x314c4734cbd8dbe 0x295414f8cbf98c2 0xe9c42d8a5d10a6 0x17245e288c4853f))))) (q (q (q (q (w 0x1a40a3810111ce 0x21743bb829f09ea 0x4040c4429f8982 0x1e7414b88df012e) (w 0x330627a87fd0e8a 0xc0c0a38101119d 0xdd46604cc380d2 0x2954657878318e6)) (q (w 0x21743bb8cc310a6 0x130465e829f197e 0xbe419485f70be6 0x2954657885b14ba) (w 0x107c4188ca108b6 0x214c58c8b0b0842 0x7bc65a429f8dbe 0xca60e681e503b2))) (q (q (w 0x1724210cbc51209 0x318450f4b19943e 0xc0c27a87fd0f3a 0x17cc2608b19131a) (w 0xa7c50983290bee 0xbe422d8b0b083e 0x2954657885b14ba 0x1ea214fc6df10a6)) (q (w 0x2c6618386850fe2 0x214c368895f1615 0x20f43424c738dbe 0xae424f8cb58f36) (w 0xa7c6394cbd8ce2 0x31ce032827c853f 0x23aa65ac6711969 0x1c4464548eb874e)))) (q (q (q (w 0x23aa645c3a711ee 0x7bc0ec81e5039a 0x1a3c1eb8400997f 0x32a6654897c9983) (w 0xca422d8cbf03e2 0x32745e28c8a997f 0xecc6534c8b83b2 0x25f45de850d0b52)) (q (w 0x322e0f881cd1916 0x1e9a661c2b91969 0x184a662c3070e4e 0x10844c64cc7804e) (w 0x7c40ec8cbf1916 0x322e14f82f904de 0x13d465fc79b0ff5 0x1ff43ed8c849993))) (q (q (w 0xae43424ccb89ea 0x1ff43f88ccb199b 0x116c2608ccb89ea 0x1832667c8531062) (w 0x20c4667849b093e 0x1f82667c6df10a6 0x101c01384230e5e 0x51c0788a8899a3)) (q (w 0x1ddc1d38ccf00d2 0x29742fb85f310ba 0xbda669c6df10b6 0x9a447b82f787c2) (w 0x274c4e782af0d42 0x335629e8889123e 0x51a66bc53d13b1 0x14f44be4027804e))))))))) (q (q (q (q (q (q (q (q (w 0xa7c6698ccf0606 0x297464585f30bee 0x32ca667c6df10b6 0x334e5e28a8911da) (w 0x184c037849b1995 0x16f41148147197a 0x2a246698b8501e2 0x21743bb826f1946)) (q (w 0xe9c26088531062 0x10242038b669947 0x328c27989c69997 0x29742f985f70da2) (w 0xe7a651c6df10b6 0x182c5b34cd384d2 0x1d8c09e8cb90092 0x1a1465a883d0b7a))) (q (q (w 0x216c59f8ccb0572 0x1bc0a2814701c6 0x18aa66cc85d0eee 0xdd465d4cdb942e) (w 0x32ee66d81a907da 0x184c09e841d0ecd 0x332c42988311972 0x51c071885b167e)) (q (w 0x21743bb806f028a 0x28646698a0c8ecf 0xd6c3698cd38446 0xdd41f683c3064e) (w 0x16f43b38229196e 0x3364650898f1976 0x332c0a3814501e2 0x1f544e3806f09de)))) (q (q (q (w 0x214c418885d0eee 0x130436f885b167e 0xa7c6678ca30da2 0x297464585f70be6) (w 0x18aa14fc6df10b6 0x1b4450f476795d6 0xfea14fc29f15d7 0x32744c78c65074a)) (q (w 0x322e0ec81f1039a 0x328e17c8ca18da2 0x9f265dc6710de1 0x13d210fc21f043a) (w 0x1fe4378867f169a 0x333e26083070f5e 0x1a0466cc2b50df1 0x10643fb84f499b7))) (q (q (w 0x314c1c9851f0f7e 0x17dc2608a370dea 0x214c52a885b14ba 0x107c5854c538dbe) (w 0x333c14d8c5299bb 0x17dc51b8cdb14aa 0x214c66e885b14ba 0x10645854c538dbe)) (q (w 0x10643fc84f4999f 0x1bd41bd851f0f46 0x1bd266fc4c11976 0x337c2fb4ce186f6) (w 0x295462982fb127e 0x216c52e8a3719b6 0x314e36f885319ba 0x147c3058cb91895))))) (q (q (q (q (w 0x3dc3b386f118d2 0x51c0a2821f0052 0x337462980690192 0x1e643bb8859195e) (w 0x28dc65d8a5510ba 0x29742fb84c110a6 0x4f2014c6df10b6 0x43c2de80018002)) (q (w 0x51c0a2879d01c6 0x19fc27a806f1996 0x1d743b187f90de2 0x1ea43d387af06fe) (w 0x21743bb8307198a 0x28dc66d8cbb167e 0x29742fb84c110a6 0x9f23aec6df10b6))) (q (q (w 0x1e643bb814718ee 0x321c1c9476390ba 0x1d143de8721012e 0x19402e84f50ffa) (w 0xdd43b1839380de 0xccc31586f50ace 0x28dc65d885d0f06 0x26c426086df10a6)) (q (w 0x4dc11887248e8b 0x1bc0a2827d0266 0x1e6c5cc87fb09ea 0x1e643bb87450b7a) (w 0x214c51b8cbb10ba 0x29742fb89b10982 0x1bc23a2c6df10b6 0xb6c3a247638cfe)))) (q (q (q (w 0x336c199875d0536 0x214c51b8ca30ec6 0x1f7c3d747458dbe 0x1844183806f0846) (w 0xc10e8299043e 0x336c42e87990e8a 0x214c4188a370ec6 0x408742998dbe)) (q (w 0x38c2de86f50716 0x332c0a3814514ea 0x1cb43fc84f500de 0x21743bb87a30ec2) (w 0x1d8c2608cbb167e 0x338442d8a5d0bee 0x636f8853146e 0x108c3a2cb6b09e9))) (q (q (w 0x87410f861100de 0xa6417d80010006 0x336c42e87990666 0x328c2fb87630982) (w 0x20c451b885b14ba 0x43a000c6df10a6 0x14f44e340039902 0x4279829993b2)) (q (w 0x328c2fb86d10052 0xa7c42d8a5d0666 0x32842f940018dbe 0x1b7c42d8a5d0002) (w 0x2f1c4c7400185f2 0x19408281468053 0x9e0328026853f 0x51c0a280e30e5d)))))) (q (q (q (q (q (w 0x23923aec2730462 0x2a223b0c3a7074a 0x1ddc42e47af874e 0x1f7e24d84228f7b) (w 0x6c23fdc7251081 0x8c4663485982b2 0x1c743ae8c7296d7 0x1c823aec83d108a)) (q (w 0x314e64f81450266 0x287c639c3a71709 0x6cc26280b29903 0x1eac183829507a2) (w 0xf42643c7c50ea2 0x1e9c3e38307052a 0x1314059874d0e52 0x1c9407281af035a))) (q (q (w 0x5140a18065190e 0x11f427a4729993e 0x32044c7447d8902 0x321e19383568e9b) (w 0xd8c15087c707a1 0x32d21b1c1b3035a 0x251c30782950952 0x128c2548612928f)) (q (w 0x3dc07985929943 0x1e843928819196b 0xae458c4cc79732 0x5fe0bf80989633) (w 0x336e642851d0c19 0x1c02660ccc10e09 0x12a46614cdf8d8e 0x33343d2884499c7)))) (q (q (q (w 0x5fc0674ce58ce2 0x2c6442284cd0e96 0x158c2548ccd1986 0x12a6388898e82ff) (w 0x1d9a661c2290e99 0x38c2b18ce316d6 0x2c6401180ce8ecf 0x1474668417f82fe)) (q (w 0x184c15c817e96d7 0x131c266846916d6 0x5140a380e30ece 0x31ac397417f9942) (w 0x158c3158485198e 0x12a62548a1e899b 0x5fc0348b190c1d 0x1d643bb85e7142e))) (q (q (w 0x17a465c885b167e 0x20c46618ca110ba 0xa20bfc6df10a6 0x9f403284cd0b8e) (w 0x32e4650817f05b6 0x1ddc2f48a171986 0x214c418885d0f32 0x5fe49f89b10dbe)) (q (w 0x133616e82df0365 0x2a223b3c7bd0dbd 0x15fc3decca90ec2 0x162c3de4cd18af6) (w 0x3c46688cc70b06 0x50c037806500ba 0x96c13e47bd828a 0x2c643c48069015e))))) (q (q (q (q (w 0x3334266883d06c6 0x1b4c30780290572 0x20c43c2873b1942 0x285c3b7876d0ee6) (w 0x263c3d78420815f 0x1f7440b859286c7 0x14745b5842301e6 0xf440ac81ae8843)) (q (w 0x1de43d58307052a 0x161c07b87250f8a 0x14f44eb43d1899a 0x1ebc65444cd938a) (w 0x20e43c383d1099a 0x12041b184210c22 0x17403480f108f2 0x50c3de806f00ca))) (q (q (w 0x2be50b80af028a 0x10121b1cc5b04f9 0xf46654876118ce 0xf423c4c57b0afe) (w 0x1e2424285830b16 0x1bc03280690e5e 0x327c0998a1706c6 0x1fec66643638052)) (q (w 0x20c4308860f004e 0x142406c43d18f22 0x1bc03489c71136 0x138c1e8827d00b2) (w 0x327c1b184bd08f2 0x684643825305f2 0xd8e25480290266 0x183c1e8c8411999)))) (q (q (q (w 0x328413e80650e4a 0x1dbc3b988310e76 0xa40998363026e 0x1d344108c8704a6) (w 0x5fc661826f015e 0x26c400086d11946 0x18c2057c6d1127e 0x333466d417f8892)) (q (w 0x13d43fe87db0fe2 0xc9c669835a86c7 0x32dc1ba83ed0786 0x1d36286852e89c7) (w 0x3c436984e3143d 0xfb41b081b089c7 0x327c392879f078a 0x1f5436884e286c3))) (q (q (w 0x1ddc13981470452 0x2bc0f886df10ba 0x1e262b1894689c7 0x29743c483630be9) (w 0x214c4188ca110b6 0x1ddc0a2806f0286 0x32d21b1c6df10ba 0x3334421875d1002)) (q (w 0xd8c24084210c26 0x50c037806504e2 0x32e43cc8777028a 0x214c4188ca110ba) (w 0x333430742718dbe 0x328427a87fd0fe2 0x1086369825a86c7 0x51c07187210f16))))))) (q (q (q (q (q (q (w 0xd8c2fa475d84fa 0x142423b43638f12 0x283444d86570892 0x148c3c4c413138e) (w 0x164c1bc81808f57 0x1d2c40080970f56 0x333467288451086 0x6043c486128303)) (q (w 0xdd41f641819942 0x39c36981808f13 0x21743c185c71896 0x1b7c429883114aa) (w 0xd8462547bd8902 0x1f1407381808f8b 0x1ef42fa84c50da6 0x5041b184810906))) (q (q (w 0xbfc3ae805900de 0x1e1c3cc87770faa 0x216c52e8a550f06 0x214c418885d1972) (w 0xc0c17d82710dbe 0x9c308414183e2 0x42718141004f 0x21743bb81f10da2)) (q (w 0x2bc36f88531062 0x2be368893f1362 0x184a0a0c06f08d1 0x1f6418384230d02) (w 0x19c430741818f4e 0x1a0415a86f284e3 0xc1e1e383ec856b 0x332c4ca853d1321)))) (q (q (q (w 0x143409389a086c7 0x2474463861109c7 0x285c3cd475d843a 0x32a23dec0cf09da) (w 0x13a423447db978e 0x1ef4658879b0fb6 0x1143a487ad0132 0x1d6c3af81370092)) (q (w 0x51c071810f0006 0x16241998ca3028a 0x21743ac87770afa 0x214c418875d0da2) (w 0x1b7c42d8b3f06c6 0xacc2bc85850b1a 0x17d23a4c23104e6 0xe723d6c5d109ea))) (q (q (w 0x33544e089bd04d2 0x23523dec223075e 0x32da3edc8d30a7a 0xc9c1ad87db0f7a) (w 0xdec1f683c30fbb 0x1eb4241872706ba 0x16343ae857d0b12 0x1f5c11485790b0a)) (q (w 0x1e6c3a689d08907 0x11a45b384e90826 0x12436987f70906 0xc3ad875f026e) (w 0x51c07880e3021e 0x7c418182fb028a 0xacc13982310e92 0x15f42c482f90666))))) (q (q (q (q (w 0x297442e87770faa 0x214c418875d0da2 0x1b7c42d8b3f06c6 0x43e2bc85850b1a) (w 0x17d2139c0e30005 0x12142e38361098a 0x120e0f8872f1896 0x1d3447b81f71111)) (q (w 0x1ef43ee8821033e 0x1d263ed832706b6 0x9ac4de853d139d 0x1d7e01d840a8eb7) (w 0x1d6c11187dd0e92 0x208a3a4c32706b6 0x1d6c3a481270246 0xdec1f683c306b6))) (q (q (w 0xd7619387db06ba 0x108c1f686ef0c25 0x1c9c3e187d907a6 0x23da211c2710e6e) (w 0xd723a4c8f50a7a 0x38409984230da6 0x15f42c4826f0906 0x29743c387770faa)) (q (w 0x1d7442d8b3f06c6 0x9c42bc85850b1a 0x7c465c88531062 0x51a241c6df10ba) (w 0x9cc241875b80de 0xd8c3bb8333004e 0x20c43ae885b167e 0x15e42c2858d10a6)))) (q (q (q (w 0x1b7c42e81f11972 0x16241ae84228907 0x15e42c2858d0eba 0xdec1e283ec86bb) (w 0x17d426281ac8847 0x6b62118a750b8e 0x3940d686d306b9 0x1bc032800301c2)) (q (w 0xccc24181450286 0x1f542be858904de 0xd8c52e87870eee 0x16343ae885b167e) (w 0x20c413885790b0a 0x21740f88cb910a6 0xc0c17d82ff0dbe 0x2bc08786d105f2))) (q (q (w 0x2f143a441ad8002 0x120e16f885886bb 0x6042e3829b05ba 0x1cbc38e877b090a) (w 0x32a41ae8133000e 0xccc139814700de 0x1eb601382710eba 0x51c07180270005)) (q (w 0x1d7419987ad00d2 0x171c39485f48f5b 0x1bc13881810f36 0x6060a2806900ca) (w 0x60416e82df0355 0x32a4001835d01ca 0x5140a1806f00ca 0xccc6458cb90f5a)))))) (q (q (q (q (q (w 0x1d743c3877705f2 0x606279846a81cb 0x1b4408781ad01c9 0x20c459f8a5d06c6) (w 0x1b7c42e885310b6 0x16142c4857d0b1a 0x60008579015e 0x329a057c6d11405)) (q (w 0x14341d981f70a7a 0x32e463a814681cb 0x2ba087c77700ba 0x16a407240018002) (w 0x6b607b85208357 0x3c00c80151035 0x1ca615c8cd886bb 0x1d762e281a907a5))) (q (q (w 0x1d742fa84e91909 0x1c9c39b87d90f86 0x2974429883114ea 0xd7c3cc8c4110b6) (w 0x21743ea83f307e2 0x49c65b475d8dbe 0x9ec11488e713b2 0x1d743d6c3cb05c6)) (q (w 0xfc41f983750f32 0x1d7636f885d0faa 0x20c439387d91909 0x1bc3d686df10a6) (w 0x31043bb875d028a 0xfc41af83750f32 0x21743ea83f30712 0x104c3a6475d8dbe)))) (q (q (q (w 0x237c271860c8f7b 0x1634377875d13a2 0x20c42bc85890afa 0x21743ea83f310a6) (w 0x32e4210475d8dbe 0x1cdc3c6822d04f6 0x1e6462087c30f8e 0x1e3636883d28843)) (q (w 0xfc41f9835f0842 0x108636f885d0faa 0x32ac12d878f0fc1 0x8c403282808f1f) (w 0x2cfc1b1875c8463 0x31aa3aec6df10b6 0x1eec395839501e6 0x1e3a079c7270f46))) (q (q (w 0xa0465086d300de 0x3cc11682bf04f6 0x20c43bb8421193e 0xfc41af8c4110a6) (w 0x1e6411887d507e6 0x26fa079c6df10ba 0x32dc29e80f10eb6 0x10864e882710452)) (q (w 0xb8c13f806f0531 0x1f541f887990796 0x3ca3c7c6df10ba 0x1d74210878f06c6) (w 0x214c41887770666 0xfcc1ba885b167e 0x3ce36f885d0faa 0x31f411682bf0c1d))))) (q (q (q (q (w 0xd7c62088531062 0x161436f885d0f32 0x4cc3c644218b0e 0x43c3e0871d0286) (w 0x183419387bb0a3a 0x10843388297072a 0x214c41887770666 0x8c41af83751882)) (q (w 0x161436f885d0f32 0x3dc3d542978b0e 0x1bc02e80690e3a 0x313c36987bb00b2) (w 0xa4c1e583c9072a 0x29541998c79052e 0xdd462088531062 0x1f541f983f106be))) (q (q (w 0x1b7c42e87990462 0x407985870b0a 0x51c023827281e7 0xa5e620827f028a) (w 0xa5c03786d10531 0x1e6459f823106c6 0x1b7c42e885b0eee 0x50a14cc3330b1a)) (q (w 0x1e6463143638eea 0x1d84210c6df10ba 0xa023c6cca90ebb 0x32dc11486df18b2) (w 0x25f446783b3024e 0x1e54140478f931a 0x3c411487ab828e 0x1d845448b850f83)))) (q (q (q (w 0x1e363c6806f0f1e 0x11ac3c7cb3f10b5 0x1d3427484130dbe 0x51c02380f1198e) (w 0x9fc3b38579028a 0x261c48889770462 0x25f46548c5b00de 0x24f459e47c38532)) (q (w 0x28ac1ec8421074e 0x15fc2c582990f86 0x3cc00082990f1a 0x221c1058ca68533) (w 0x1e361d2850d0a7a 0x1f0e62380b71045 0x1f660a38c770501 0x1d743eec6d1131d))) (q (q (w 0x161c2c280f30002 0x7e40ba40f38532 0xc3c44082ae8533 0x138c235475d864a) (w 0x2ef4654897d00de 0x1f0c06e44e383e2 0x26d428483250102 0x1d243ed878d1112)) (q (w 0x14ba3a4c05900de 0x2e123c6c50d024e 0xa041148c9d074a 0x216c59f84e30e92) (w 0x7940ec81ef0bda 0x21743cc8579039a 0x138e07980010dbe 0xb2421d86b508ed)))))))) (q (q (q (q (q (q (q (w 0x35c06e82e90146 0x1dc225850914a6 0x2a2c091882d016e 0x26344bd8c470766) (w 0x244c4c488f1110a 0x7640f881cd177a 0xc9466042e983de 0x270444388f50e22)) (q (w 0xca235ac9c51236 0xca60f78899064a 0x1a3c373875d11d5 0x1c443828a830cea) (w 0x32740e6826f0ec2 0x7943b086b50652 0xba40e681d903de 0x138c28d85851926))) (q (q (w 0x17b436f885b167e 0x3ce137857901e6 0x1b7a174c2210ebd 0xa5a194c3f3154e) (w 0x6a462644e38462 0x5146208ccb0be6 0x1e6459f8a5d07e2 0x217442d87d50eee)) (q (w 0x1f622f6c06f0dbe 0x61a33ac7770f32 0x12143a38567012e 0x13a427987250e5e) (w 0x11c071822d09de 0xa0413f85f70be6 0x29740a281470462 0x216c3bb87990f06)))) (q (q (q (w 0x61e03786df10ba 0x271a35ac9891921 0x1b444ec47498da2 0x1d7e21e85388ebb) (w 0x13d407b87250ffd 0x32bc02e80690a42 0x1f0e5b986748ec3 0xa7c51b8cdd0ec2)) (q (w 0x214c52a885d0eee 0x2c2a3ecc4c10dbe 0xecc4c647db8936 0x19d41ba8329119e) (w 0x1f863bb829f0ec2 0x1a439287ff09e9 0x1f6c62887e08fe3 0x17dc2f984c10fb2))) (q (q (w 0x214c42d8a5514ba 0x1f6636f8c5d10ba 0x4fc3ec845b0abd 0x146c07980010bca) (w 0x147c30586f08fb3 0x130414f87610502 0x1b7c58588528fc3 0x2f1447a47fb8832)) (q (w 0x20f6192889a902f 0xdd41c487ad0e6d 0x1f5419483f119c2 0x32ec42e87991882) (w 0x32a436f8853146e 0x1d8c27a87fd0002 0x17cc2608853146e 0x1b7c42d8a5d0bee))))) (q (q (q (q (w 0xe2c19447ad81e6 0xe442b3839290b3 0x21644bb86f50f3a 0x1e0c19987ad06fe) (w 0x442e87991882 0x1a427a87fd1976 0x13044298a370ec6 0x216c52e85f70be6)) (q (w 0xfc21bfc0f30dbe 0x1d9409e43918792 0xfc467082e30f3e 0x11c65d8c410faa) (w 0x51c071879904fe 0x21721c9c777028a 0x1b7c4298a370f86 0x1d94037837e8ecb))) (q (q (w 0x1d121bfc0f30002 0x32323a2c7df0936 0x9ec138861305c6 0x1e6462088531062) (w 0x31f2138c35f10ba 0x13d42e8847f0796 0x1efc3eb87f708fa 0x9c411683950f76)) (q (w 0x130442e87991882 0x1d2c402427186be 0xb8e250809709ea 0x1fdc003847b09e9) (w 0x39c2b3815b0ef6 0x3c40a182e30306 0xe1c3088229196e 0x174034874504e2)))) (q (q (q (w 0xfc41ba835f0cea 0x1ddc3ea83330652 0x310442988310f06 0x130442e87990462) (w 0x216c52e85f70be6 0x1842003cca90dbe 0x3c43a28cb70452 0x6a433a814300d2)) (q (w 0x1f5419483f106ea 0x1e6411888531062 0x1b7c42e87770982 0x400385c9131e) (w 0x216c52e85f30bee 0x1e1bf80f30dbe 0xdd42f68987030d 0x1bc6658675052e))) (q (q (w 0x1ddc0798333000e 0x8c4620885b167e 0x436f885d0f32 0x1bd41ba8c62800f) (w 0x214c51b885d0f32 0xe9c266415b8dbe 0x31320adc15b0842 0x310465d84850b7a)) (q (w 0x332c62641878f32 0x1bc42d8c41167e 0x6a636f885d0f32 0x61c0d485c91901) (w 0x11c07182290e5e 0x51c140827f052e 0x1bc66584ef028a 0x17cc260800702b6)))))) (q (q (q (q (q (w 0x297462082310bee 0x1ddc3cc8a37167e 0x1b7c42e885310b6 0x1e07980010666) (w 0x287c63987c10f5d 0x61e3ec800682b7 0x56c64f8c6d0fe1 0xa61f2829f0052)) (q (w 0xa42e48761189d 0x17cc3ed84c10fc2 0x297414f8caf0bee 0x1ddc3cc8a55146e) (w 0x317442e885310b6 0x3cc00086df0ff6 0x263a003c187000e 0x30ec157402983e2))) (q (q (w 0x1c368802881e7 0x31941d28c388053 0x21743cc81d9193a 0x401480070dbe) (w 0x1a7c22784e48003 0x1e2ef80bb09fe 0x1032000c6d10001 0x127c37840298032)) (q (w 0x1fbc421868282b7 0x6a6426869c830f 0x2bb2000c001015d 0x108c14f8c9f18da) (w 0xbfc17d87d50eee 0x56c2608a7484e3 0x17dc2f98c6919c2 0xbec138882f10da)))) (q (q (q (w 0x2ba138c58505fe 0xe2457642e38c8e 0xa7c64f8c6d0792 0x1ddc1f883f30846) (w 0x16142f9882f0faa 0x6171800086bf 0x1212171ca250289 0x38c139872f18be)) (q (w 0xdfe36889e884e7 0xc1a210c6d313bd 0xbfc3d1430786f6 0xf2c53a447b85f6) (w 0x18ca23ec3f10712 0xdfa23fc6a104d2 0x49c54440018002 0x5442444cd874a))) (q (q (w 0x16f64f18019001e 0x9a2e8c3d907f9 0x43c65b80030452 0x38c3f288310666) (w 0x1fb43bb8145028e 0x23c06180d88007 0x225c0fb81750022 0xa9c16184870916)) (q (w 0x10e427384f30546 0xec235819d049a 0x2a2c65b80031042 0x26a449b826f027e) (w 0x1e34209832713fe 0x49c29e89c300de 0x27942bc858d11c6 0xe000858513aa))))) (q (q (q (q (w 0x17d4013cae508d5 0x117457884e28bdb 0xc1a271c3f30f9e 0x11ac53a87ed0faa) (w 0x15f42c485e70b8a 0x1c1c36b869c8e8b 0x1d863e58a430e97 0x29d442583c7060e)) (q (w 0x1d142f684e90fde 0xb6427182ff143a 0x1bc0018375073a 0x1e34209853d1386) (w 0x16242be89d511c6 0xccc2bc85850b1a 0x284450789371272 0x262c4f289ff1352))) (q (q (w 0x7dc65640038002 0x240c3a2cc4709c7 0x338452584228ecb 0xc741888b888847) (w 0x14240fb8cad038a 0xe4c6238069112e 0x279450889391206 0xf0c1c48827146e)) (q (w 0xfcc1c588e307e2 0xf4a3bdc82f0faa 0xc745c443d38f8e 0x24e40fb8cad038a) (w 0x450e47ad9422 0x1f061838a748f7f 0x20bc41387d519ba 0x19fc24d8bfa8f87)))) (q (q (q (w 0x27543e185f71992 0x283c49b89c30a7a 0x1f543e047c39352 0x17dc5c8882f082e) (w 0xc1a3e0c5bb0b8a 0x1f023e3cce11496 0x1f0c53a806f09de 0x24dc18182fb05fe)) (q (w 0x17143e389a9141e 0x2b4413f47c18b76 0xf2c12a87d787e2 0x1bd4392838914ea) (w 0x30d443680f7020a 0x2e646648069189e 0xf2c3e142558f8e 0x1f341f983f10712))) (q (q (w 0x275412a84f119ba 0x270c3bd853d0bee 0x16dc4d48a0f126e 0x17243e085bb0b8a) (w 0x313414b425593ca 0x107420c87770f32 0x1bc2fb8b91105e 0x28dc5b98c7e852f)) (q (w 0xfca3e1c7cd0f9e 0x13bc3e1847d88fa 0x1f0412a806f052e 0xccc2e285bb0b92) (w 0x27944d48a0f126e 0x270a12ac7c7064e 0x130c26485090282 0x1b5c34a869d0d7a))))))) (q (q (q (q (w 0x225c3d28707109a 0xbe418182fb07ce 0xf9e1c48a0f126e 0x6ec4d581230329) (w 0x323c05180d7016e 0x225c3bd850903ee 0x16403780691386 0xf344818393188e)) (q (w 0x1bc433e83e707e2 0x28dc5218ae311c6 0xdd41c583890faa 0x20bc41388251052) (w 0x1f1c12a85f31672 0x179400187bf0e36 0x262c4ff86ed13ca 0x14f44ea40038002))) (q (q (w 0xdd457c41bb8b0a 0xb423e8cb70f9a 0x1fbc23b847b005e 0x26ac24c85010852) (w 0x18d434f826b122e 0x1b2428a85130c62 0x1f1c2e285bb0a72 0x283c49b85b7143a)) (q (w 0x6ec224898b1352 0x1b042848896805b 0x67a12ac2f90606 0x7dc23b8c8f0966) (w 0x225c284809b0f5a 0x26ac02c80690246 0x94c134826b04f2 0xf344818c4706b6)))) (q (q (q (w 0x238c12a83f10786 0xdd41c5867d0c12 0x287437a871b0de2 0x209c3ea8799146e) (w 0xc9c01685f3105e 0x18ec4c586ed0bca 0x6ec31f8a090892 0xc4ff86491386)) (q (w 0xfb2001c00113ca 0xf1c1bc802d8faa 0x162c2348a750fda 0x39429c88e3087a) (w 0x26a450789370a1a 0x3c454540e58af2 0xecc0fb8a550a46 0x106464988e30fca))) (q (q (w 0x225c07289d50b0e 0x9bc18182fb05fe 0x1bc4ff86491316 0x19d2072c5791386) (w 0x14e212ac7d5134e 0x324c21e89d50a1a 0x39412a87ed08d2 0x1bc4ff86490bce)) (w 0x17144c585b71386 0x3962e489030b76 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,614087174935532993782779027481),(1,41210692734145708231921181246397612057),(2,262470492037476321796196261893),(3,1040449725315408017),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(19,13023869734385554587656),(20,579421832443704368047410167940),(22,1950094376940568608),(64,62871559003799854209179781),(87,15301812324),(90,1121523314164293729),(96,113260906021007),(114,1551071083816977187719596329031875886430105873707008524313),(121,579424854094067021432149573794),(135,8782748878546405443401636015972359),(160,99135754491495030974652441),(173,1711436584052203597),(191,8781695141208057897161),(192,99135754568056224505536520),(195,269902968788186869195566759980),(212,1837529677708247086),(213,626466576583179770894126129297),(214,1531274456545304595),(221,74961333821350956571041885),(271,1333122667058061320),(280,89464348029139843910148101),(292,810742502202318980),(293,1026919682631073957),(294,1026915284316102788),(295,1026919682362613892),(296,1026919682631049348),(298,8782731524109864204133938323726344),(299,17614360195764927671581866039235985412),(301,1324114368627269638),(310,1035923583082487942),(312,1393940870750352041390638252023289298980954137),(313,2157848763905167365007103258972754706661333589360803627012),(314,1445708812874547232),(331,637593731034259048396937844058953445890156812806459211801),(332,65893578449967793822720146),(335,10330559509787811454981),(336,14794766160564486242338),(346,1711436584655921197),(356,633901773306272447823716139170),(369,1589788262325731336),(372,108312969494662),(378,131401304367238),(379,8781442908838572581009),(387,11806488233050628382752),(396,8633945523490613641361),(404,4464580475937112850464),(424,1135012671898681500),(430,8634103167071704154212),(431,11419163613188379689935629776353675937587967287321),(432,131654728310941381071700067406979268288593133807826672279842045956),(433,1932061834005889044),(439,124258908332187),(447,14362288214),(456,11806208967541325561887),(462,8633927506343123763357),(463,9335106447525834768546),(464,9335106447525364908189),(476,9298023808193998979227),(477,1044961022799618212),(478,76169411045732989051043988),(480,68725181423645),(488,1783493629475127345),(489,14757962747159198941214),(491,8633945526239057166495),(507,3579060201952221798408),(508,1040437078246555688),(517,887298196832829572),(518,896305396087570564),(519,950348591616016516),(520,124804368744580),(528,126458199482454),(529,4612100385331193577503),(530,2150183033198643116711202311913476),(539,954875284611965060),(540,1026932878649892996),(541,1026937276964839556),(545,12027736550504854511622),(547,7859258829189223260307),(555,963883583378350214),(556,1035941177416278150),(558,3449113),(567,2629913),(573,122105418783587037975224354),(575,127558852821167),(577,3189390417520020448685580660267959151621275666),(578,15053020595190753755202),(580,923326993851793540),(582,141303955308668),(583,932334193106534532),(586,986377388634980484),(587,119860593524899),(596,141295700901952),(614,117110941851805),(620,12950091770787864870978),(625,5030552625516973389041000359534712),(637,1551071082903259888737418970335720977511855695181927096329),(652,981902380739747986),(665,12080308276),(666,229254349103124),(683,65977140707352),(692,1860038329325281306),(734,981902380337037398),(744,1153027620096835759),(758,257520848090832965900827885576),(769,128658297356515),(789,2555846082063747991168796903096350),(790,11806208974137992675345),(829,138555311210682),(833,1639370194458083372),(834,1639378441399271468),(850,131407076245678),(858,981897982156210240),(885,1053947328648847525),(891,1607853793696514108),(910,14351864145614343290884),(911,30527332484806378459922440),(912,14499438098204019703812),(913,14362771508),(914,14647012050793696116740),(915,14352044302795457003554),(916,1711436584051941421),(917,14942159955973048942596),(918,3318039),(919,15089733908562725355524),(920,9924825742699498405954),(921,963862685744357416),(922,137454121820307),(923,14499618255385133416482),(924,1445673074249875476),(925,3481897),(926,3547445),(927,89464237222577360865640473),(930,41210429102440988712827072640768417912),(932,13422764104),(933,115465919361867876533780526),(934,990910129817288852),(937,8523287567698295324807),(939,3514641),(940,3547409),(941,10330505466592283009044),(942,14228070484),(943,122060220809287),(944,110628555876442725975310382),(945,1711436584656273485),(946,41210429102440988712827071540451278878),(947,18858582120),(948,1153060608666992819),(949,3350807),(952,10921215611965601529864),(954,3514649),(955,3547417),(958,3318043),(959,3350811),(960,2531613),(961,3547421),(962,3383583),(963,3547423),(964,1441255788969967648),(966,8117535783463230546077),(967,3088713),(969,13422485576),(970,2433305),(972,3547433),(973,14352044320389790793794),(974,14499618272979467206722),(975,14610298719827390726178),(976,14794766178158820032578),(977,14905446625006743552034),(978,15089914065743839068194),(981,257506036793989633953746812936),(982,337596998281692894056877477060973497032824),(983,139101174407316),(984,238047824478228),(985,3121461),(988,562996686692261908),(990,990910129816895557),(991,614087174935555511780915879961),(994,8835199257175914854327859940727784947606126256051487501727314402816868356),(995,4686035995257544859680),(996,80273342496803),(1002,3547457),(1003,257511175503540295367743766536),(1005,1878051627853291597),(1006,12885893184),(1011,77380587498728999045275796),(1012,16912449623),(1013,16913186940),(1015,14942340130748496445506),(1017,66499000599473590939918484),(1018,3252585),(1020,3318097),(1024,3318109),(1025,80273342496875),(1027,1387155418031349785),(1028,563009333223923732),(1030,3579091739247865528352),(1032,8633945525140149616802),(1033,756685010740740136),(1035,900826040493473822),(1037,1026900988382969956),(1039,900800198816596040),(1040,125355601207437),(1041,954843394345042004),(1045,128658364154028),(1046,864771401797632064),(1048,3416421),(1049,3449189),(1050,3481957),(1051,2924825),(1053,1134987379439861884),(1054,106114751381520),(1055,80273342496894),(1060,963850593599782998),(1063,1035908187637710950),(1064,684627416702812184),(1066,3449209),(1067,77379886400860856299815071),(1071,1008886589873487968),(1072,810728206269186100),(1073,1531292598487195668),(1074,17181909221),(1075,117660630114368),(1079,3137857),(1080,5608413749481610649624),(1110,1387164214124421140),(1128,107598382910851808959569961),(1142,7379454321084650954761),(1145,163),(1157,1387164214594281513),(1162,1878056573977665577),(1163,1117012568181407864),(1178,1697892797807820832),(1199,1026930674659663941),(1207,1261083214357930004),(1212,1026930674659958889),(1225,810733703222796349),(1227,77379886400860856299815057),(1229,1153027619291521184),(1230,77380587561785990764036241),(1234,6567833611745679736967),(1237,1116972980930379896),(1239,8412562077157986467989),(1241,5192923326925279062997258722361504),(1296,5132068674705623946038599567777845),(1297,7084401004151520624668),(1298,2892057),(1299,29319919527889374464344072),(1300,99517413433477),(1301,1556661),(1302,66497856896837421320347788),(1303,6383316631413488566420),(1304,2398355985748044578848),(1305,1878047777414742041),(1306,1387155418501259289),(1307,3416445),(1308,194072191664188),(1309,4612172460519766851664),(1310,4612172460519766851616),(1311,1071984270166614182),(1312,1153060604975915181),(1313,3383679),(1314,1387141674135953433),(1315,1387144422915022873),(1316,119858781192347),(1317,3121473),(1318,1157562001888608320),(1319,140750441799840),(1320,1724931989905735712),(1322,3416405),(1323,2892117),(1324,1139538264443338948),(1325,1044962122311188649),(1326,3514721),(1327,29318849481640505531203615),(1328,1445708813008764960),(1329,2629941),(1330,117658214195228),(1331,229251731456020),(1332,3449173),(1333,240188176051521727687804821529),(1334,1445688469291827220),(1335,70729281728435107755532450),(1336,8191070527389791625358),(1337,1153060608197492924),(1338,2150158270771006118241827568320546),(1339,11946762375),(1340,103366241001619),(1341,117110606307475),(1342,138552827437180),(1343,7933005284632488460420),(1344,9445872513898734166197),(1345,9445872513898734067869),(1346,2031703),(1347,9335183033458041913506),(1348,12617949332),(1349,564567155771003225575670390932),(1350,3416373),(1351,1153060606586618013),(1352,16711999713),(1353,2793781),(1354,382843355278901268),(1355,84120693293128),(1356,2924885),(1357,3837377677627759034388),(1358,3514709),(1359,139100368904325),(1360,12752117929),(1361,1044941227764777096),(1362,127554691555464),(1364,1728678),(1365,9335052421375286984858),(1366,9224371956933029240979),(1367,1044941227764793480),(1368,905329639316308104),(1369,117661972291668),(1370,563000534983155732),(1371,563003283292266516),(1372,563003283292266521),(1373,309517654655852345188548050980),(1374,169882935853116),(1375,37782658519624205663019028),(1376,1711436584387575837),(1377,105565935476894),(1378,4612122919271846371357),(1379,10330415389651463372805),(1380,66497856775239681491239059),(1381,869298093920936096),(1382,4612100385331395133472),(1383,2048751176628414298903363234988040),(1384,2629929),(1385,1044962122512515238),(1386,8560320698775009566884),(1387,1017933926738911410),(1388,10201260056),(1389,5829855727766254919704),(1390,14362542104),(1391,11806488200064138477599),(1392,11806488217657465503775),(1393,3449161),(1395,13023869734385554604040),(1396,257520848090832965900962103304),(1397,16912449657),(1399,208923115102268),(1400,3449129),(1401,959382182504931349),(1402,8744621485983115149468),(1403,1121523316177813670),(1404,229256563753020),(1405,4612122918174146920480),(1406,9445786914167115235488),(1407,12148048020),(1408,12581147876616525348872),(1409,103366241173637),(1410,1139531116677685405),(1411,13134550210372348321833),(1412,12617949317),(1413,229254349103172),(1414,180875837481028),(1415,1053941829479948436),(1416,11275001896),(1417,12544200348022021005337),(1418,137454121795771),(1419,124259512541371),(1421,89464348029142593159110694),(1422,1053940730773733538),(1423,1531277205324603421),(1424,169335864074260),(1425,1531279404348022804),(1426,1715926989540073545),(1427,563000536661000252),(1428,4612100396326914105397),(1429,13134536684180303421481),(1430,9445786914165840150685),(1431,8412616123095850721344),(1432,1535780805556273184),(1433,1044961022799618244),(1434,900799093062967305),(1435,2398355985748044546068),(1436,4612122919274463854624),(1437,176480005750844),(1439,3514697),(1440,8633945525139679756445),(1441,9445786914167584997536),(1442,1950076232515354632),(1443,62870636653085369849487502),(1444,77379886400854259230040221),(1445,14227791956),(1446,1531279404817883209),(1447,810733700538114069),(1448,3121493),(1449,4612100396326712680473),(1450,58033088484009311853781017),(1451,169880721203220),(1452,29319587432472643843104788),(1453,1153027619627049120),(1454,4612122914324849532953),(1455,563000535318700052),(1456,414377898519330836),(1457,1153027620096680081),(1458,1153027620096827559),(1459,99135643779503741924089881),(1460,1139538264443338916),(1462,208923115102300),(1463,8191210155471317229725),(1464,117659824807988),(1465,208919893876828),(1466,89464237222577360865640456),(1467,229252201357332),(1468,8412616116498780954676),(1469,7379454319985005109257),(1470,99135754459968184181399577),(1471,70730683680981960566825122),(1472,1387155418031357977),(1473,1531305793096949828),(1474,12617949348),(1475,8634116682268900950183),(1477,1026930671908069381),(1478,257520848017045989606124191776),(1479,125906699329709),(1480,257520848017045989605989679112),(1481,66497856770734981748236428),(1482,475423382946137693177195593753),(1483,1482815),(1484,14610298737421724516418),(1485,77379886400860856299806865),(1486,2531609),(1487,2924873),(1488,7379400237759766667285),(1489,2924841),(1490,13356122247),(1491,7379454324941129851014),(1492,99517749108884),(1493,3481929),(1494,1481701871268839432),(1495,71333560125763489279221905),(1496,1891547581784653856),(1497,29319845686869884097691656),(1498,9335097462319832473764),(1499,186930197864468),(1500,16980582632),(1501,169335864131637),(1502,864776896871931929),(1503,2793753),(1504,154487088513044),(1505,3394583733124747935764),(1506,12953493663),(1508,13171443683126738976776),(1509,154487558414356),(1510,8560320698775009263749),(1511,10330505466592283009046),(1512,6678284355218176442400),(1513,154485410668564),(1514,66497856833789775383339156),(1515,7674624745369370738828),(1516,14362869824),(1517,2576140873485644109582156943425570),(1518,11363757328497979400212),(1519,77379886400854259230048413),(1520,1130533264211607716),(1521,1535796199658586172),(1522,1121524414547656776),(1523,1458215),(1524,1265562078530797588),(1525,127006345150639),(1526,27808430103891370167140360),(1527,75564874335441879278280861),(1528,103366240837765),(1529,1153060609606852796),(1530,8560329705971109666951),(1531,29319587378409656903999496),(1532,187475122028636),(1534,127008962560166),(1535,99135754491495030840434705),(1536,11946500231),(1537,15503605895),(1538,77380587570812985120686244),(1539,8191210148874247463057),(1540,62870636594538024132477063),(1541,105565801324702),(1542,1031423832416747653),(1543,1482927),(1544,1053944579534192802),(1545,9335183033458511675554),(1546,122057536045215),(1547,8301827554674377588872),(1548,1053947878068994196),(1549,6494006103054195196039),(1550,1126024163603161235),(1551,633896030576466281221019943071),(1552,954848893111279751),(1553,77380587561785992575991968),(1554,9335106449725394895010),(1555,74962182484208473156288614),(1556,1531292598487392285),(1557,1135011022027219100),(1558,1071984270167023814),(1559,1697892797807722528),(1560,9298194926832661831741),(1561,9298059818841827450941),(1562,3394583733124747919368),(1563,77380587534779238151790760),(1566,64079746868077093224218708),(1567,12986944727639021322271),(1569,968371786755506323),(1570,968373436022947987),(1571,968373436358566035),(1572,9150454357554480742416),(1573,212945635287622766310694371332),(1575,589386341215508318294681836407439069749256),(1577,65304004531043492653962202546790531076),(1578,12953469087),(1579,1116998822607650846),(1584,12987079838376621940768),(1586,106115690905630),(1588,12986944727088862855199),(1590,10330559504839942021139),(1591,3579091739247865233428),(1592,8153897781426227773460),(1593,139101174407332),(1597,1153060607593251003),(1598,2515281252579394438835855339831324),(1599,69954436819374779583022021798088876040),(1601,1026918033095172228),(1603,1482918),(1604,1026932878649893029),(1607,9150589481488032718968),(1609,812120101569144593535388164121),(1610,981897982155833470),(1611,62871559003799854343397511),(1612,53199119357155448965939336),(1613,435807185773826451725500874887),(1614,815237300970856473),(1615,10330361346456337719303),(1618,12987070831176964505632),(1622,41210287108235046039926376339363471480),(1625,1261089811427696648),(1630,37480722203630075017445425),(1631,12433582936723997425730),(1634,262462633281657466569179283472),(1635,1382790497486574173689316830798016512346079236),(1636,262470492148165809933201719312),(1637,12101519016052501323801),(1638,1639378441399271473),(1639,1878056576125411401),(1643,118210989899860),(1647,1153060607593250995),(1648,1711436584052072507)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2756114,get4 s2756114 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2756114 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28221c9cae70bed 0x245c22783e78dae 0x104c3a685a50b32 0x2b8c0a3846701e2) (w 0xde41f687cf08ba 0x29d41e381ab11c6 0x14e421e839309de 0x26a450789370a1a)) (q (w 0xbec03789ff0c92 0x11f6181889705fe 0xf1c1e583870f45 0x9ca1c3c3f107e6) (w 0x5140a3827f008e 0xe1c3e7845d15e2 0x119c0d5841d11c6 0x1fb441788970fde))) (q (q (w 0x95421e84f309de 0x143423e8539052e 0x240c072855f0a36 0x28742e285bb0b92) (w 0xccc2f2813f0b6e 0x262c4d48a0f126e 0x27fc32480031436 0x44f289c300de)) (q (w 0xde43b083ec81cb 0x211c40a83c70b26 0x9ce3ce879b14ea 0xd6c14bc25304f9) (w 0x9343f68ac30f32 0x104c114803b08ce 0xecc093878d069a 0x9cc2bf88e30356)))) (q (q (q (w 0x10f4574849d09d2 0x283c49b826f0a72 0x27fc3248a1b1352 0xbec2bc8a1d064e) (w 0x262c181889705fe 0x1d321bcc50d0a36 0x20bc20987771966 0x322223ec5f50bda)) (q (w 0x1e342f1834d090e 0x238c0d583b3024e 0x13a413985610afe 0x146c1bc847d093a) (w 0x26a450789370bca 0xc9c4ff86491436 0xbfc18188970af2 0x270c0378a1d05f6))) (q (q (w 0xa7c66342739316 0xde63bb810f028e 0x32f41bc88390c19 0x238c2f683b309d2) (w 0x160c2c3857b0832 0x283c49b827313aa 0x27fc3248a1b1352 0x9ce19389c300de)) (q (w 0x8c413f8047198d 0x11745788145028e 0x20542c983870f9e 0x1bc324879b0fde) (w 0x31fc1e68bb08463 0x238c0d583b31206 0x24dc28d82310afe 0x192450d89a9141e))))) (q (q (q (q (w 0x184a0d5c06f13fe 0xf1c1ca822d057e 0x31fc3e783f107e6 0x238c3cd83b30f76) (w 0x27542c3857b0832 0x13cc27488970356 0x20bc41c85f5093a 0x283c199827304aa)) (q (w 0x27fc3248a1b1352 0x287419389c300de 0x132c05941ab9316 0x12439087c50e9e) (w 0x19245c88393083a 0x51c07187870faa 0x17cc4178777028a 0xf1c3a5423180de))) (q (q (w 0x9ce3ce8a75108e 0x20840ce814f0ad1 0x53e1d985a9069a 0x43c1cf826907cd) (w 0xf0c1e6835b1896 0x26a450889371272 0x51c07183270c92 0x38e0378777028a)) (q (w 0x38c1f681790ad1 0x1ddc0a387d501fa 0x2d344ea40e380de 0x9cc07188e3029e) (w 0x3c411884e909de 0x51c18182fb05fe 0x1ddc12a8a551486 0x17cc4178827104a)))) (q (q (q (w 0xc9c0728a1d0356 0x26a4507893704de 0xc50d898b13ca 0x270c03789ff0c92) (w 0xe7c07940e38002 0x1eb41ef82ae81cb 0x7dc656831d0622 0x3ce50889390a12)) (q (w 0xf2c15e80050131 0xfc41f980d301a2 0x1dc2002c7cf0eaa 0x3c4663834d008e) (w 0x2bc40a28147053e 0xc0c00280d388ba 0x311c079889700d2 0x1e6c47187430766))) (q (q (w 0x24dc2f385830b0e 0x16dc19389a9141e 0x14f44ea85bb0b8a 0x1650d85c91206) (w 0x60a079cc4701e5 0x312c66480e70942 0x1e0c41381430bee 0x14844078a550eee)) (q (w 0x225c07988e30202 0x24dc032805d00d2 0x116c4f289a9141e 0xc0c06840fd9206) (w 0x238c02280f3112e 0xa7c0d681011896 0x1d6452a8145028e 0x17dc41788270eee)))))) (q (q (q (q (q (w 0x240c4f289a9126e 0x107c5fb88e2821f 0x283c44b8cc901e6 0x5120a7c45b1352) (w 0x1e5c0668775008a 0x8a463e8281057a 0xd3439283c70796 0x3dc08283f107e6)) (q (w 0x30d43e7875501e2 0x5e6181833318fe 0x10a405385ab0975 0x9ac48b89ab0d1a) (w 0x1b2431886350d3e 0x18fc50484490a72 0x311c58281790c76 0x283c49b88e30766))) (q (q (w 0x14f44ea83271352 0x11bc0a341799436 0x5e408083870307 0xc0c2788b990fde) (w 0x3f408784e7029e 0x240c29e89d5000a 0x16dc2e285bb0b92 0x27944d48a0f126e)) (q (w 0xd842678706800b 0x1ddc3ea83cd18da 0x2094521882f0f0e 0xbe43b282ff05f6) (w 0x238c4d48a0f126e 0x43e543870281fb 0x13ec346814f8622 0x2c140fb82b1191e)))) (q (q (q (w 0xf2c4818c7d01e6 0xfcc1e183cd078e 0x20bc3ea80fd07e2 0x283c49b89390666) (w 0x19429e89d51422 0xecc03488970a12 0xd820bcca1b11c6 0x1c1c43b87d50f0e)) (q (w 0xbfc17d806518da 0x290c38341ab879a 0xf340d5876d0463 0x283c49b82f90eca) (w 0x6ae03488971352 0x9561f8886f0e0d 0x13ec346831d029d 0x3cc58281f7191e))) (q (q (w 0x24e41e183cd1206 0xecc03488971422 0x13140d58254829f 0x14240bc85f50986) (w 0x238c0a78069112e 0x15e429e89d50b0e 0xbfc13941ab9436 0x1f5452183f105f6)) (q (w 0x33242fa882f104a 0x161c471814f0356 0x24dc2bc857b0b06 0x116c50d89a9141e) (w 0x6ae034853d13aa 0xde62d5859d122d 0x238c50d84bd02f2 0x7dc1b0890282f3))))) (q (q (q (q (w 0xbec17f80df0166 0x1d4444b8a0f05f2 0xe1e49b89a90e4a 0x240c2d58c8f01e5) (w 0xe1c1f883cd029e 0xecc1a681791042 0x3c407b810111c6 0x1f543bb878718de)) (q (w 0x14240d585f3105e 0x19402e8069112e 0x141938a1b00b2 0x262c001826f143a) (w 0x2794071853d13aa 0xa7a079c00113fe 0x225c41780fd0eee 0x31b41b040fd8606))) (q (q (w 0x1f543bb8787053e 0x240c1e6870710ee 0x17d426184c50e8a 0xbfc44b850901fa) (w 0x24dc17c830305f6 0x3f647189a9141e 0x31f4129822d04f1 0xf0c1e383cb06b6)) (q (w 0x1f543cc83f107e6 0x5e63738702829f 0xc4416486b1021d 0xf344818745063a) (w 0x130c2768255112e 0x53c41785f509ce 0x161c47183b301fa 0x24dc49c83330af2)))) (q (q (q (w 0xc9c50d8a11141e 0x53a087c53d13aa 0x1ddc0a3810101fa 0xccc08785f3105e) (w 0x27541938a0f126e 0x294413940fd8a7a 0xc0c17d82ff1992 0xaf402280cc821f)) (q (w 0x51c14f83f3198e 0x1d5c3ba87d1028a 0x8b413c87970e76 0xf2c1ad87a504a6) (w 0xfc424283c3078e 0x17d466480d30f9e 0xecc087814f105e 0x15ec2c1858711c6))) (q (q (w 0x26a450789370666 0x2ca066c3271436 0x327c62983610e9e 0x225c28487451206) (w 0xbe418182fb05fe 0x6b408088e3029e 0x1e1c52a8147053e 0x20bc41387d50eee)) (q (w 0x3cc07e80cd0be6 0xc9c002853d13aa 0x26a450789370666 0x27940018a1d13fe) (w 0x38c22d80011316 0x1dcc5d5846a8007 0x2ce2278638800b 0x315a066cba304f9))))))) (q (q (q (q (q (q (w 0x1efc00080030b92 0x275426688e281a7 0xa5a071c5850b1a 0x3c41a783570452) (w 0xdd43bb8799028e 0x38c2f98b39105e 0xc06980e3864e 0x270c03789ff0c92)) (q (w 0x2f9c13e40f38002 0x8a40a387730e76 0xc9c3d78c7301e2 0x1bc07980fd9436) (w 0x44ff89c30c92 0x80420040f38006 0x6ec406410f864a 0xd3a0a7c7111436))) (q (q (w 0x10ec40880390076 0x1b0435f84b50d42 0x112423b8413029e 0x275450889390cae) (w 0xc9402c853d07ce 0x6ae03488970a12 0x53e29e814f13a9 0x53a071c0e301f9)) (q (w 0x209c51b86f10c0e 0x1c4450d81bb0be6 0x1bc4303851e81fb 0x17cc4138a55146e) (w 0x15e42f8414f8376 0x1b04382882909ce 0x51c18d868f08ba 0x31cc0788037049a)))) (q (q (q (w 0x53c50d83a70f5e 0x6ac071863b01fa 0x27fc137853d13aa 0xc3df89e501a6) (w 0x31ba001c0f30002 0x245a069c5870202 0x36a071c4f90a02 0x315c4c540f38136)) (q (w 0x400181f103b2 0xe138835e8003 0x16c425d40fd8b92 0x3c04e867d0d56) (w 0x202431881230072 0x1b2428a8513081e 0x2d413582af0a72 0x2c3c1ab83df01e2))) (q (q (w 0x23b40038a2b181e 0x27144e3858501fa 0x1b8c29f8709136a 0x2cd413785e50caa) (w 0x270448d89bf1232 0x53e193806f1322 0x26fc48c80fd138d 0x1c120d5c06f1322)) (q (w 0x93416780f118e2 0xc9c5c28b090692 0x1724138cc0b0377 0x6ac4e28709138e) (w 0x1bc4bd826f11da 0x7dc05089a48357 0x44004831d025a 0xd5c1ef826d055e))))) (q (q (q (q (w 0x6ac5158c0f161e 0x4fc0a7853f136a 0x246c4bd8b3504de 0x53e193806f1382) (w 0x28ac6078ac301c9 0x25ec4768003138a 0x264448d89bf1232 0x53c29f89b50b6e)) (q (w 0xe037826f1382 0x161c06a80a116f5 0x3c41578c6f063a 0x2c3c1ef81b9037e) (w 0x26d40018a2b181e 0x9bc0a785b70a7e 0x270448d8b3500b2 0x7dc06b400380de))) (q (q (w 0x124405d84ff0b66 0x6ae37386fe829f 0x9c2001c0030001 0x172407e89c50e12) (w 0x24644bd88f5138e 0x14fc4da8991137e 0x311c40f41bf84de 0x26f4384826b1866)) (q (w 0x9f431d863f0dc6 0xdd45c28b090452 0x117439d87cf07da 0x3c412981470ee6) (w 0x28ac58783570786 0x6fc19389c11236 0x1f320dfc9bb12f6 0xdd41f682719616)))) (q (q (q (w 0x16145f680f10692 0x184441b8146857b 0x2e121afc22901e2 0xd8654f83b3049a) (w 0x306460589af07c5 0x274c48f8a2b181e 0x2e14584824c870f 0xe4e5158ac31816)) (q (w 0x60c1f8439584de 0x10ee36b8a02883b 0xfb411483751709 0x117439d87cf04fa) (w 0x2c3c07881470ee6 0xf0c4e689d30c92 0xc9c1ab82531456 0x51c3ca827c898b))) (q (q (w 0x2e14264c0f10452 0x239450a839d161e 0xc9c1ab8253181e 0xe7c34786fe8997) (w 0xd8447044cd855e 0x14e436284cd0552 0x1b8c32a826d174a 0x2fdc15e84cb0e12)) (q (w 0xd5c60786490832 0x28ac1ef83c3064e 0xaa6137853f098a 0x206c266c5150a71) (w 0x190c4fc826b016a 0x2e14584822904fa 0x1cec3e783ed06ea 0x3c40a3877308ba)))))) (q (q (q (q (q (w 0x94c15489fd161e 0x28ac47983570786 0x1c92154c327072a 0x133e64f8c6d053e) (w 0x8b41c486811575 0x55c2b4882489f7 0x29d43be85bb18c2 0x3dc27484ef0f46)) (q (w 0x16145f68b9109f6 0x147a0abcbf70c92 0x55c17d8c4f101e 0x55e32485850f8e) (w 0x13ee0a28bbf0a3d 0x400182a9037d 0x15a62e48b388553 0x3c41a48375131e))) (q (q (w 0x16c6193858517da 0x16c44c68ac306c1 0xd865fb88cf11e2 0x2c3c5c282530991) (w 0xd841f08a2306ae 0x25f45978bf71456 0x2624324853f064e 0x9bc15489831226)) (q (w 0xaa60008003037e 0x247c262853f070d 0xe1e137853f12fa 0x6ec1cf83b311c1) (w 0xaf45fb84cb0e12 0x303c13786490832 0xaf651583c3064e 0x130c17d84ef04e5)))) (q (q (q (w 0x1c1c1f885f518c2 0x117452187cf1052 0x3c415881470eda 0x267c5018b0f055e) (w 0xaf44fe89fb1252 0x23cc60783c307be 0xe1c2db83951456 0x2fb42bc819a857b)) (q (w 0x288c15780f10152 0x6e40de8b0f0d6a 0x17742ef83e107be 0x2fdc4678a2b06c2) (w 0xaf44898989165e 0x6e60df826f070e 0x10e20dec01505d1 0x6e415441bf801e))) (q (q (w 0x2b32001c0030002 0xfb20dcc58d0716 0x16ec3f742a99676 0x295429142bd8b8a) (w 0x286400c8c9486c3 0x13161188824870f 0x17ca264c5791721 0x161463744cb8b0a)) (q (w 0x6ec07889c50b63 0x9bc51583f51512 0x205c57e89c70b92 0x14fc5f289c11236) (w 0x400187170dc6 0x2e141af8a888377 0x257c5fb88e7074a 0x1bc31d89d91406))))) (q (q (q (q (w 0x16ce36b89ce86bf 0x1c5c37186550a7e 0x181e5e081468bdb 0xaba309ca8901e2) (w 0xe941d188e11192 0x28ac1ec83d50c26 0x184e037841917ee 0x18e618d830f055d)) (q (w 0x17b430986d713f1 0x1b8c32a853f06be 0x8841a3435f8e2e 0xd7c0dd45ed844a) (w 0x4b2001c0010006 0x28942fa41bb831e 0x1b2431a435f828e 0x9c2f746138a72))) (q (q (w 0x19d6586846a804f 0x3c45c28229159d 0xd5c5878a2304a6 0x26244898327181e) (w 0x7c447881e50d3b 0x26342c2806f03b2 0x14fc4be81f10e12 0x1c5c0f8898312f6)) (q (w 0x2632358c0030002 0x288c2bc8585186e 0x260c1378c0f0d3a 0x25ec478897d00de) (w 0x14fc0ec81f103ca 0xe9419284048d3b 0x22523a2c8c510fa 0x17b42028857064a)))) (q (q (q (w 0x1d2c1d28c9c8e97 0x7640f281cd0e8a 0xc358869d03de 0x112c01440038002) (w 0x5840ca4029888a 0x1a7652583f28897 0x180a358c45d1761 0x152400146038cf2)) (q (w 0x28c0cf40038002 0xc4405c80da8e8b 0x1d3e1f08bea8e97 0x1d46093839d0691) (w 0x1d560f88b970371 0x7c420c80fd02ad 0x303c3a8415780de 0x1d5446b81571392))) (q (q (w 0x2664490892313c6 0x27744db897f13c2 0x55e001832713d2 0x14ac61b8c0f073d) (w 0x1c242ae8395161e 0x179409f815713ce 0x248c4f1800104de 0x278c58741578006)) (q (w 0x1d8c66443959246 0x29a441388690bee 0x17142dd852114aa 0x23e41ca80f118de) (w 0x15444e4858501fa 0x7c44f089991242 0x55c4f389e908b6 0x1a400089dd12fe)))))))) (q (q (q (q (q (q (q (w 0x3c461a43958006 0x161407e88f9161e 0x2664490892313c6 0x272207ec1f113c2) (w 0x27a41ca80fd0aa2 0xc0ab897f13ce 0x2dc06a40fd8002 0x17241e68254872b)) (q (w 0x433481568ea3 0x3f600080fd1772 0x27a20abc6e30001 0x19543aac9df0dae) (w 0x407e871702ae 0x1ac0c040018006 0x118c26385f48007 0xbf41c840fd89d2))) (q (q (w 0x60625a843882af 0x36a3abca370ec5 0xfca3b0c0dd0056 0x171c2fa47638602) (w 0x1dc612e83528ecb 0x17d23bdc3850de5 0x1bf23bec1ef09e6 0x308c5a1478d8d0e)) (q (w 0x1eb620c8b268f3b 0x189a3ddc41908cd 0x1345fa47bf8cfa 0xcf639e833c8f83) (w 0x1f0e2c6838f1671 0x1c123e2c5c91589 0x1c443ce47c78d1e 0x1f6605a83568f3b)))) (q (q (q (w 0x9323efca370de1 0xea41fd47e19752 0x1a2c12186208fe3 0x1fee27380dc8fef) (w 0x18ca3fec6550dc5 0xd52402c631016a 0x1804310480d87c2 0x202c41a8610902f)) (q (w 0x46c03e814c906f 0x1944300861e908f 0x204a426c67d1097 0x9ac57b4859822a) (w 0x2206384886490df 0x2d2244ac4191625 0x201244cc3990632 0x1b8a464c6510c02))) (q (q (w 0x19a437148e18ca2 0x226644c8b9a91d7 0x23b631e84191535 0x1c1437382cf1821) (w 0x1baa4a3cb850e02 0x26724bbcb8507aa 0xebc5c74989842a 0x26860918c0c933b)) (q (w 0x21624d3c4190a49 0x1ca41f948598246 0x158c29047298712 0x26be30086ce8ac7) (w 0xce41b1c3630f6d 0x278e0f28bf69383 0x149250ac1e50bed 0x26c2511c1010b0e))))) (q (q (q (q (w 0x142c2ff4a258db2 0x16445664a4b8e1e 0x25a543c38b14a7 0x1e3c2334a9b8e86) (w 0x2a9e0858338953f 0x101c204864b08cd 0x2aee16782488813 0x1c02562c3ad0e09)) (q (w 0x1e3c36f4acf875a 0x1026037864b0812 0x2c1a572c5a90e05 0x1cf441c4ae7880e) (w 0xce43c0818495db 0x2bde28386c08f03 0x17ca583c86d0de9 0xc0c1f84b0d83be))) (q (q (w 0x2c6621b86229627 0x2c9e20381070a45 0x2cee343868d0871 0x14e259ec06b0289) (w 0x7642f9445188a2 0x2dee0eb83ec96d7 0x6aa5c4c1131889 0x174c55541ab8d0e)) (q (w 0x2e5e22486369723 0x1c1a5cdc385066d 0x28c06f4a5194a2 0x19ba5e0c5071763) (w 0x7ac1f6466f84de 0x2f962e185f2978f 0x2f9e4d486d11361 0x187a5fac32f06ad)))) (q (q (q (w 0x266255dc6231576 0x28965f3854d144a 0x1b7a5f3c70f14e5 0x98c1ab4bf790a6) (w 0x302e090834a97f7 0x2ee2608c48b0bc5 0x1a2c5c34c238caa 0xb341244b878c42)) (q (w 0x30ee0b280ee9873 0x1a2c31045178a2e 0x289420488aa9883 0x31161c283ec8813) (w 0x5400780191045 0x2dc3a949d393a6 0xc24537475388aa 0x2c7c0e98b3094df))) (q (q (w 0x161451e4b318b0e 0x313e01d8248989b 0x1884628c61f0596 0x1a1c53986fd0d86) (w 0xecc4674c538e12 0x2b6e0f88ada98b3 0x316e1d687110e09 0x5e615783a102f1)) (q (w 0x317607d810d0e5d 0x214262fc5851615 0x22f400780150032 0x16542898b90917b) (w 0x318e1b581729723 0x2b02633c365055d 0x7742fa4ac1871e 0x47c5d44c6b89e6)))))) (q (q (q (q (q (w 0x8dc18a828a98e3 0xeb437f4c7580fe 0x8745cd4c778d86 0x153436c892098f3) (w 0x266255809898fb 0xaba63fc6d9127d 0xa1437382cf0ba2 0x14ac3808705186e)) (q (w 0x1c341d386e318e6 0xa16498821b0f5e 0x17462c6838b1671 0x3072640c6d90001) (w 0xabc3e4860306da 0x86c11a826104c6 0x249260ec3271262 0x44c4508c811522))) (q (q (w 0x3074484826d0f92 0x2c241a4893f06ae 0x24c4607839f068e 0x6ea642c3270436) (w 0xa1420289470292 0x2c24498821b0e1a 0x24920ddc3270692 0x22840968c810a9e)) (q (w 0x4b619383491612 0x153463785c11241 0x249448e81eb0b0e 0x231c09685590242) (w 0x6ec488890901e2 0x3941618c850022 0xd1c49f8357183a 0x303c1cf83491612)))) (q (q (q (w 0x396193821b1262 0x249438585a3128d 0x39408e88a11902 0x24fc1ab8c1d1212) (w 0xe7c1a383491612 0xc9c10d8931181e 0x1b6c49040e59102 0x3960728a2a825b)) (q (w 0xfda0ddc795043d 0x31ba10fc06f0882 0xf643b842858b92 0xf0c529893a8e17) (w 0xe7446381e306ea 0x204448880e51456 0x1dc610d8c0f1262 0x51a096c53f0259))) (q (q (w 0x24640ddc06f0376 0x4b449647958cd2 0x46409487c904d6 0xe741de8771123a) (w 0x394498821b1022 0x28ac1938357181e 0x6ee07881ba825b 0x18ec0dd86691231)) (q (w 0x1f241668c1a8377 0xf7c08a82af0dd6 0x7b447488c710fe 0x86c0e681d703c6) (w 0x6ec48443bd9262 0x8f460e41bb8506 0x1a4181841c8507 0x9ac36b892c883b))))) (q (q (q (q (w 0x2c241ab81150f92 0x24fc193812d0692 0x1f262e485f28ee3 0x1f4c4928a5d0b1a) (w 0x231c1c583ed0e2a 0x24fc1ef88e90ee2 0x24c410d8243055e 0xf0c1de81bb0dc6)) (q (w 0xd1c1ab80e51276 0xc9c09683491612 0x24fa072ca2b181e 0x39438a89251902) (w 0x24241de81bb0dc6 0x2c241a383570506 0x303c193812d0692 0x1c5c48840e59456))) (q (q (w 0x7343ca41bb81ca 0x6ec37184050c76 0x2424072891112ee 0xd241a380f10506) (w 0x303c1ab812d1612 0x39619389311456 0x24fc0728c7d1141 0x394368893681cb)) (q (w 0x106430840e5927e 0x24fa0ddc21d025b 0x2ff210dc9370da2 0x74c637421d8892) (w 0xef62c382838b92 0x1d4a3b8c069028d 0x12d421b475380ea 0x21fe2c285208f2b)))) (q (q (q (w 0x115a463c4f30bed 0x532474c63309b6 0x31e4486492d80f2 0x7645f2493181ca) (w 0x24fe54c8b4c926f 0x6ea4a3c49d0b25 0x1cf449841bb8c92 0xe142c286f510da)) (q (w 0x39448687091276 0x31fc4908545124a 0x1d6a498c66b0dc6 0x228448c810703e2) (w 0x15142a68549124a 0x3944868c7f1242 0x24c448487b70eea 0x22862a688a0924b))) (q (q (w 0x31fc4908925100e 0x2472492c0e5121a 0x2484492891d8a7e 0x19ac371492598fe) (w 0x244449dc7171263 0x1c5c3714977924a 0x244649289111533 0x228407288071219)) (q (w 0x24640dd88390e7a 0x244433086691252 0x25dc4848c7f1242 0x39663f8921123a) (w 0x1a920ddc5851569 0x135635c86c109aa 0x10da072c0e50435 0x1414360421b8076))))))) (q (q (q (q (q (q (w 0xeb454748078d1a 0x22ae51288aa9143 0x1c444504909964e 0x243666588aa9143) (w 0x55a3abc58f0ead 0x1924649415783b6 0x6e60f581b89223 0x26223a8c1df0ea1)) (q (w 0x7b420e49198e26 0x53e243814e883b 0x24a069c1e501a5 0x1f6a048c0910012) (w 0x19846294093893a 0x56e2c7815a8fb7 0x2264ab8089112d 0x121248ec23518e5))) (q (q (w 0x6f2490c57b0b06 0x8cc19d41bd8032 0x96402e827c8467 0x1b942ce8a8280bb) (w 0x24963358bb884b3 0x24a65f986c30c41 0x210a4bbc6030d9d 0x1b5c4c748438ff2)) (q (w 0x289632a8989930a 0x1b8a541c4b50e09 0x86a512c709144a 0x2bb43084b278966) (w 0x1b6c50446118676 0xd725f2c6d515db 0xec4382435d93fa 0x191c4ad49fd8d1e)))) (q (q (q (w 0x314e2c0851e983b 0x1f8609087e11815 0x282a63cc6db11b9 0x286263ec9e70db6) (w 0x27a263fca110da2 0x241a640c5c90b86 0x320664088f90b82 0x2872642c6d1120d)) (q (w 0x1b444fb4c898ad2 0x323636a89da9917 0x324643e81e91189 0x32440e981dd10f5) (w 0x14142d085fe9923 0x324e1ed83588a0b 0x1d8a64ac3890de9 0xb44633476383da))) (q (q (w 0x29c40cb819905e2 0x1b2429742f1838a 0x4e40eb814494e3 0x17d424e85f298cf) (w 0x2f6e0728bda893b 0x1c7212bc0e504ad 0x394390471d81ca 0x1cbe072872e8e43)) (q (w 0x1caa392c0e50e49 0x3943d1472b81ca 0x1e9607287a48f47 0x1c9a3cfc0e50f3d) (w 0x39439b472781ca 0xa8607282a08e6f 0x9ca625c0e51895 0x39453a427381ca))))) (q (q (q (q (w 0x11ee072847a94eb 0x133a64ec0e51989 0x39462e44cf81ca 0x317627386c081cb) (w 0x2dea64fc4e914e9 0x15044f24b7b879a 0x154c4594ca1917e 0x22c2650cca10a7e)) (q (w 0x26aa651c9c90a9a 0x2062653c1110236 0x11439747a18f42 0x5ec07c81af0362) (w 0x1140d840f98212 0x3940ac8045835e 0x205407c894701f6 0x130c242879b0efe))) (q (q (w 0x19cc2f985f5093a 0x1f4c52e87cb0f0a 0x4263318ad481f3 0x29d20bdc72b0f45) (w 0x328a0d7ccc90602 0xd5a180c6dd1942 0x98c32e8785947e 0x23244e6822f1296)) (q (w 0x2ee240ac53f139e 0x2774117894d0cba 0x20544f389df1192 0x1c1c34a81df1462) (w 0x1b5c36c85c9079a 0x20661e68a5e902b 0x112402c84671369 0x2b8c31b828d087a)))) (q (q (q (w 0x182c30482630cba 0xfb4154894b0f9e 0x273440c8229045e 0x1a5429f89cf1192) (w 0x205436b83cd0e0e 0x26da4a3c1df0b92 0x154421e805908ce 0x19745718637051a)) (q (w 0x1f3c305860904c6 0x8bc1f682a9129a 0x23244ee8a310452 0x20544a389df1392) (w 0xf34383869503be 0x182636b86d90b92 0x1aec38d80311675 0xc8c32c86bf0516))) (q (q (w 0x14f44e1877d112e 0x1794131874d1942 0x18ca305c4e713ca 0x27fc300864f170e) (w 0x15e43058957045e 0x1f4c52e85f30bea 0x143440c822907da 0x27945048a1113aa)) (q (w 0x77c1f280f10c12 0x17241e687070d2a 0x2cdc36886d70db2 0x2cda304c3cd03be) (w 0xa6c139460b820e 0x161426180f9052a 0x31a42f985f5093a 0xfb459b87d314ba)))))) (q (q (q (q (q (w 0x182c45587070ce6 0xf340ef85c90c12 0x98c329863281f3 0x1a9435d42958c02) (w 0x3e401688768537 0x672016c1df079a 0x2c01b803302ea 0xb3c16186ba81f3)) (q (w 0x1c438e87408c13 0x1e8c3bc848280e3 0x31ba241c72b0e4a 0x5442f460b8b82) (w 0x1d064f88019001e 0x10023bcc72f0909 0x6dc0cf48158416 0x12cc54141b7833a))) (q (q (w 0x1c1437285ae9033 0xbc14449478dfe 0x1b1c37e4a11851e 0x2a0e3698a0c94bf) (w 0x3fc46a4ad58da2 0xb4c0cf4b3b820e 0x88c5bf4b8785aa 0x2f265e4860c96ff)) (q (w 0xeda122c2450c4d 0x18d2651c2a30556 0x2c72654c26508aa 0x2c761ac835504ba) (w 0x2a9a655c11f1819 0x10543bc4aa78706 0x32b6094852e882b 0x115a3d8c7b110b9)))) (q (q (q (w 0x8bc1404caf809e 0x18cc02a86309963 0x14e2659c6790cee 0x1b5c50c4cb588aa) (w 0x32de07f833e9433 0x32e650c8655140d 0x201422b854513e1 0x19dc65c86311966)) (q (w 0x286450386790926 0x20142aa89f08927 0x19e433b84930cb6 0x6a2249ca19140e) (w 0x124c63f41a98f4a 0x1884627861e8927 0x19de61786de8cb7 0x1e9233cc3270fc1))) (q (q (w 0xfaa3f0c3770702 0x1bc3eb49f194c6 0x7c41f84a0783e2 0x30be55485389433) (w 0x1b7a63fc06f0501 0x15422c485590aa 0x32e619a83f29967 0xce265dc229067d)) (q (w 0x41c5bb4cbd96ae 0x18345cf84629983 0x2c9659286f0973f 0xfcc568cad10501) (w 0x331602984589987 0x242a663c41917d9 0xad40bd4ccb870a 0x314e20c8c5282f7))))) (q (q (q (q (w 0xa02668c72b08f5 0x13da116c22d05fe 0xcbc2234cbf997e 0x128c2fb44478a22) (w 0x1ea2251c4ef08d6 0xc14033805f0e42 0x334e0d68c4a8a23 0x311266ac06f08d5)) (q (w 0x160c2fb4c4583e2 0xf2c1e387a299b3 0x1c4c2d18ac499b7 0x338e159833699bb) (w 0x10da49ac9350dbd 0x10645954ce58062 0x29d2674c83119cf 0x16146674ceb89da))) (q (q (w 0x33be0f98b1299db 0x1c92678ca55163d 0x168c3f34cf3821a 0x1a0437947e78e1e) (w 0x1bce1d38c588d03 0x9f414082db04b5 0x165c2d086b484b7 0xe9c3898c368d6b)) (q (w 0x7e410788fa98b3 0x19c43bd898699eb 0x325664a868299ef 0x2a2a340c3890d01) (w 0xe9454543af875e 0x304a545c209023a 0x9ac31a4c138926 0xf6411182ae99f3)))) (q (q (q (w 0x124c1aa835707aa 0x33f665f846a99f7 0xcfa67fc78b04b5 0x15a680c22b0702) (w 0x16045cc4057816e 0xdf419b4d038b1e 0xf141e4879e9a0b 0x24142d188c49a0f)) (q (w 0x239c1048b2c920b 0x342624988c31282 0x29cc1ba8cbb1809 0xcc61c4c058d0e) (w 0x89411183529873 0x129625286829977 0x342e300864f0c3d 0xf5a157c493055d))) (q (q (w 0x124c41543d78926 0x2c3e2498b0e9057 0xe825a4c4931691 0x124c1ce43a18926) (w 0x20462498810873b 0x2f7a5a0c4931681 0x124c42b4bdf8926 0x2bf62498afc90af)) (q (w 0x2d0a375c4930dd5 0x124c60f4b438926 0x30962498c24983f 0x30621cfc493073d) (w 0x124c0074c198926 0x26ce24989b2801f 0xb224cbc493132d 0x124c18c42c98926))))))))) (q (q (q (q (q (q (q (q (w 0x5624980148633 0x6fa00cc4930031 0x124c31c41bf8926 0x1e76249879c8c73) (w 0xa2596c4931659 0x124c44c40298926 0x246624989189133 0x5e2537c49314dd)) (q (w 0x124c17841798926 0x6f624981bc85e3 0x2dfa58ec4931639 0x20441a744938926) (w 0x343638c8afc96ff 0x2182687c2f907f5 0x1a8417b4d11801e 0x292a17bc2690622))) (q (q (w 0x81446242038406 0x344267accf511b2 0x3102688c019002a 0x29ba620c6650472) (w 0x344e20283ff07aa 0xe6c6128a6f1335 0x41c477499b9a26 0x26c01e4d15913e)) (q (w 0xddc1c087a29a2f 0x22d408389669a33 0x34760f6887a9a37 0x347e11282210695) (w 0x2d3c44e810b114d 0x7d40fe887a9a43 0x2314103887c9a47 0x26741d74d239a46)))) (q (q (q (w 0xc2c18b82ae875f 0x2840af82ae9a4b 0x349e1d0819f0332 0x23c2694c3c914e9) (w 0x2e12695c1fb041e 0xf7c1574d2d847a 0xc4c3f84d2f87c2 0x6400a801a8fe3)) (q (w 0xb2c3824d31801e 0xbc60ae82f09a67 0x214269ac39f0e01 0x34de44e81150246) (w 0x21865fd832f10c1 0xaba69cc32f17f5 0x161c4734d3b87aa 0x1b2c32c8a5a9a7b))) (q (q (w 0xc9c5fd4d3f97f6 0x350e69c883e9a83 0x197c5fd86cb14b5 0x884639893c9a8b) (w 0x3526692828e9a8f 0x105269dc3d91a75 0x41439744158836 0x5c178441b81ee)) (q (w 0x11cc1968d4885e3 0x19b41318d4517f6 0x1c3c27e85fe88e7 0x352638c8b2c9a8b) (w 0x2dbe6978b6f055d 0x24ba6a5cc2507fd 0x1a92112c22517f6 0x18e42004d4d89f2))))) (q (q (q (q (w 0x35261078d489a9f 0x344c5ef83091681 0xe3c5f14d138412 0x243a5f1cc290b22) (w 0x18d26a8c22115fe 0x40445f48e991d2 0x1b6c4274d5391c6 0x239c08088c29aab)) (q (w 0x2ea467d8c189aaf 0x1c2c4084ba9864e 0x35661c587b88e17 0x182a6adc6d9107d) (w 0x1c54498460b8b0a 0x357e36d8a0c9abb 0xa3a385c3270e15 0xc5c2398caf995e))) (q (q (w 0x296c17984db055e 0x1b2c1ac865d147e 0x1b8a239c357065a 0x1a84319465d8cba) (w 0x358e2cb89169ac3 0x245a6b2c1f3118d 0x1a8c35e4d678bb6 0x35ae03c89aa9ad3)) (q (w 0xaba64dc0751935 0x82c1fd4d6d8d26 0x4741ce834e9adf 0x295e52b8b4c9ae3) (w 0x188c31080390f29 0x326e18a8c9a8f2b 0x25725e1c5851785 0x5126b9c8cd075a)))) (q (q (q (w 0x140a246b18d62 0x292e1068a4a800b 0x189a2d0c5a11ac5 0x32ba6b1c689084e) (w 0xcb451f84db1a4a 0x32be1318bfb1a7e 0x1efa692c26308e5 0x2c723dfc77b0826)) (q (w 0x1b644fb4b1d9a5e 0x170e2e18b0c9aeb 0x2a9a586cba50819 0x35e658f8d779526) (w 0x35ee2c7858114e9 0x1fc61ed87f11639 0x213258ec4dd122d 0x7e43f8484d8826))) (q (q (w 0x35f63928d068fe3 0x30a26bfccc10edd 0x1b026c0c7b7153a 0x60c1f64d838a02) (w 0x361636d89bc8307 0x27026c3cb45101d 0x5840cb4d898272 0x317633e8c5c9b17)) (q (w 0x363611082230511 0xffa6c7c4fd0d49 0x1c444c54cf599ea 0x16542cf89169b23) (w 0x365634782ae9b27 0x1b2c1968d61055d 0xff26cbcd2f06b6 0xc843478d999a76)))))) (q (q (q (q (q (w 0xb226cec7051b37 0x106454a4d9f85d6 0x8bc5b04da1845e 0x1edc54e8b1e96c3) (w 0x14842bc87da963f 0x36962798bfe9b47 0x369e32a866113f1 0x1b6437186551abd)) (q (w 0x26cc2fe8c369b53 0x1c246d449b3874e 0x36ae0f787709b53 0x1bc59a891b1231) (w 0x100c1cd8318966b 0x36b61ed8201132e 0x352a6d7c70d11d5 0x101c20a4cbb9976))) (q (q (w 0x352e34f86be882b 0x2a1205ec0bd055d 0x91c3114da99b52 0x3094200442d885a) (w 0x6f427c86c09b63 0x187c3728639084e 0x29bc1474db38c42 0x1b0c6d94aa5954a)) (q (w 0x36ce3438bf30356 0x27fa60ecc1d1405 0x2a344564db58c4e 0x36e669d83529b6f) (w 0x34ea6d9c6631b65 0xf5c6a7491d923a 0x3c00a881e9b77 0x2e7419f4dbd8032)))) (q (q (q (w 0x1ae43508c24973b 0x6ae0d586389b7f 0x37061218d3b07fa 0x2b426a5c4f91a95) (w 0x16743804ad18606 0x1a7c24b82ae9b87 0x1b9437388050d42 0x3716346868f0d86)) (q (w 0x280a6e3c69f070d 0x1a6c12a4dc98db2 0x58405489169b97 0x183a054c199033e) (w 0x78c46c460f8c7e 0x196c16186209b9b 0x1b942ce87029b9f 0x374e6e388049ba3))) (q (q (w 0x139c33e843d173d 0x375623f82ae973f 0x361a6ebc6c30dce 0x86a6ecc52103c6) (w 0x1b0c30f86211032 0x1984343870917e6 0x2fce69781c89033 0x20aa40bc64f102d)) (q (w 0x7b43d54ddb9a5e 0x1f341f547ab80d2 0x35b63738d6c87d7 0x37760f8806f06bd) (w 0xe843808d6d0e09 0x1a4c6998bb49adb 0x34ce2b88174976b 0xdcc07685730a31))))) (q (q (q (q (w 0x32aa076c32d162a 0x198c6b14373864e 0x201e38788068a33 0x2c3a58ac6551b89) (w 0x101c2124b0f9a3e 0x10963888d9a880f 0x26ca60ccd1f1831 0x196465749b38e26)) (q (w 0x326e0fb8c9a9957 0x3652178c11105e1 0x32be38087050dce 0x1ac0a34d638742) (w 0x168c6b14d9583da 0x3716363835a9b37 0x2dba2eac5d51acd 0x187a603cd2f180e))) (q (q (w 0x78c0a14bb7976e 0x377e0b081c49acf 0x37860f581f11139 0x1ac603481ed0d61) (w 0x22ba6f1c05908ed 0x5740ca4ba19742 0x11b425684369bcb 0x379e365835488db)) (q (w 0x31463008c51102d 0xaba6f4c16b0aed 0x1c0263dc39f18f6 0x36dc3b74deb8d86) (w 0x37be037871e9bdb 0x37c64a1864912d1 0xd8e09a83630675 0x29d26f9ccdb166d)))) (q (q (q (w 0x31445f34df585f6 0x2b126fbc64f0d0e 0x1a8435f4ac58b52 0x1d9e3b381469bf3) (w 0x30926fdc06f0c96 0xc3c2004dfd8172 0x11ea6ffc3ad1ac6 0x23cc6ed4e0186ee)) (q (w 0x26c092819e9bb7 0x176c05d81c89c07 0x381e26980dc9c0b 0x367e1ff8d9f0809) (w 0x98c314822508e5 0xa8615083d2844b 0xf4e2cc85a5122d 0x1c02239c2eb055d))) (q (q (w 0x1ddc5634b15962a 0x382e1e68b369c13 0x109619084250d81 0x16a42cc85a51a61) (w 0x10442068a5a8b33 0x34c616582ae8b4b 0xd6a706c4ad0871 0x45c5644e0f865a)) (q (w 0xcfc15983f29593 0x34ac46742b38702 0x384618182809a57 0x1abe52f86af147d) (w 0x125c00a80190815 0x14ba52fc435085e 0x3c0df8019081e 0x358a0dfc497002a))))))) (q (q (q (q (q (q (w 0x24d224bc22304d2 0x336c50c4e1383e2 0x385e1078d9e9c2b 0x33d2390c72119fd) (w 0x385a67ac5e50e26 0xa0267fc3ad0e26 0x2c545624cb99972 0x2b1638485a9075a)) (q (w 0x11ea58ac1ed1679 0x385e1f983ed078e 0x32e63ea87991971 0x2bd2693c1f71a4d) (w 0xd6c38086fd065a 0x2dc06b4af59b8a 0x35ae0418d6a9c33 0x36ea70dcd3b1055))) (q (q (w 0x1c0438286e70d1e 0x27c64f8890a9b77 0x270270ec3751215 0x2f4c0a349c181fe) (w 0x387e0ff879c97a7 0x1a1c628c64f18a1 0x16a40fc8dba9c43 0x4e609c89c09b77)) (q (w 0x2706632810f1135 0xd1a711c32107f9 0x1ac4e14e25846a 0x2c0c04e27912e) (w 0x38a616d8c9c8303 0x241c461821f138d 0x2e765ce81469c57 0x2b3a716c38301fe)))) (q (q (q (w 0x2eb42344e2f8b52 0x38c626f86bc975b 0xe6c61286391ad1 0x38ce0378c669ad3) (w 0xc9c6398b030499 0x4841a44e35874e 0x38e627f888c9c6f 0x672657cc25195d)) (q (w 0x8bc7164e3b8532 0x1a9435e4e3d83c6 0x3906109879c9c7f 0x7224fec9fd18f5) (w 0x13a42424c7b80a6 0xeb46dd4e4389de 0x13bc2c585f69b77 0x391e17d83f09c8b))) (q (q (w 0x352a708c06d1c21 0xf2c7234d4b8cae 0xc4618882ae9c8f 0x243a379c6f31ae5) (w 0x1e842c945ed8bda 0x35ce039814c8f43 0x1c1a032c065158d 0x3d439743cf879e)) (q (w 0x1c447114e498206 0x20fa48ec3a7123a 0x12b430f4e238232 0x338c1f944b18962) (w 0x283432089c699c7 0x11062208b7c8c83 0xd6a5bec4dd038d 0xaac4fe4e4b84d6))))) (q (q (q (q (w 0x1c246c842ab855a 0x364636c8a0c93fb 0x349a726c4e904e5 0x7cc43d42f785ee) (w 0x298c4854e4f83d6 0x17ec2b685ac94c7 0x37c0cf8195095e 0xaa61c282a88bf7)) (q (w 0x41c404c5851011 0x394e0f88dfa9ca3 0x281272ac9251425 0x1b445074a058dae) (w 0x43a72cc54d1caf 0x37f61ed81c91bfa 0x30b272dc6d1142d 0x15145074c2d8d3e))) (q (q (w 0x39764f08a170da2 0xaa60eb83cd0551 0x281272bc8811cad 0x395c000895517f6) (w 0x395e45d89ef064e 0x2ea44e880f11011 0x19c43688a0f0a7e 0x27bc72b8a131266)) (q (w 0x29546d14e5793c2 0x98c5024da38ede 0x27446268e54940b 0x30ba72ac6710a7e) (w 0x261a502c5b7140a 0x7c448088df0fe2 0x281472a81d903ca 0x1c5c44c47f19266)))) (q (q (q (w 0x240444988df130e 0x7640f781e503e2 0x1f6c50948999266 0x295429085790b0a) (w 0x27ec44c81470ede 0x14fc4e881071b42 0x25b43f8895500de 0x19c440447f1941e)) (q (w 0x368c4fd4809820e 0x25540378da1028e 0x274408389bf124a 0x27444048a1312da) (w 0x1d82404c96d0a7e 0x200c18c84dd09a2 0xcb405a80551966 0xf6c62a8359065e))) (q (q (w 0x7c44808893130e 0x20240e681d903de 0x283c49989bf0fe2 0x1d86083814280ab) (w 0x396c507854900a9 0x22ec72e89ef1cae 0x1fc64f08a171cb2 0x25a401c71513e9)) (q (w 0x7cc2fa44ab8956 0x307c1cb86389013 0x5ba1cbcb5b10ae 0x36a41bf42ad855a) (w 0x2cfc3af84689127 0x4dc397475f90b6 0xdfa44cc4850266 0x22ee3ae86d50a76)))))) (q (q (q (q (q (w 0xdfa46fc6d506fd 0x1f72480cda90a8e 0x1f7634787050756 0x280c5538a931645) (w 0x1b444ba89c711ce 0x34842a185950fba 0x1e344808b051176 0x16543728d35055e)) (q (w 0x1f764498b9102d6 0x1f7445dc6d11281 0x1b3c3c686028fbb 0x1d3c17781cb0ae6) (w 0x1f741f0832706b6 0x293a480c6e50b2a 0x15dc0b08ca3040a 0x1c04480880d0d9a))) (q (q (w 0x15de37285950fba 0x1f760f681d710f9 0x1c02156c0170559 0x5be372816f06ce) (w 0xd9e69d8beb055d 0xd9c3e3c3ab0f8d 0x5b4075853908b2 0xab4075c16f0022)) (q (w 0x16542488205041e 0x174c2a185131722 0x1244075416d8e26 0x16542a18b910a26) (w 0x36c2075c7130ba6 0xd6a0b7c0b90632 0x5bc06082f50d5e 0x72429c805308b2)))) (q (q (q (w 0x144c248816b07b6 0x1a3c69d84008183 0xeb466e81670c72 0x150c5c880c101d6) (w 0x174c2ca87130bfe 0x67c52580aa8183 0x4bc2bb82ad075a 0xa9400b800d1272)) (q (w 0x1654540848b0182 0x151c2a28b910dca 0x5b438985d30a76 0x3066d489648157) (w 0x3ae1fa8aa11849 0x15544f28e1b0841 0x1c4c38083ab0156 0x4be6d486e50b2a))) (q (q (w 0xdd40b3cd7f028d 0x27942a787011392 0x3fc03589e90da2 0x235c44588b3136e) (w 0x2ac2ca8a8112ca 0x8540e687130dca 0x248a0b5cda90426 0x155409789390daa)) (q (w 0x2792097c0ab02d6 0x248c3ce416b8da2 0x2ae6d4812f0156 0x2ac3728595159d) (w 0x2a144e440ab8e26 0x2d2c2a78a84825f 0x5be389893082db 0x31cc1d387131b81))))) (q (q (q (q (w 0x2752152c6ed1a8e 0x5b44e485450eba 0xbd61bf89e4855b 0xa021b3c5d71a89) (w 0x8bc0378b7505b6 0xdfc29d89e485b7 0xab41bfc53b0a9e 0x351c48e416d82da)) (q (w 0x17f46ce42ad8dda 0xd541fa87131336 0x1c022bbc7131336 0x15dc36380eb0bfa) (w 0x1832075c7131336 0x22ec49c45778832 0x1af2075c54501d6 0x5bc0b545ff89b6))) (q (q (w 0x3ae0758da913d2 0x2d3c0b5c1e117a5 0xeb41d388d712ca 0x337a0b7cda906ea) (w 0x2d941ff83530bfa 0xb22357c71307b2 0x1c4c1fe8cbb0bfa 0x1a4c4ee46af8d5e)) (q (w 0x1e7243ec7051b6e 0x24066d489230bfa 0x21f43498c5912c9 0x24044a687130e0a) (w 0x1abc69d81470ede 0x2cd448c888b02de 0x3ac459894d0aaa 0x1abe0b68da91246)))) (q (q (q (w 0x3c408387af12c9 0xb3432d487d9b52 0x1abc17a49018c42 0x5b46d488b310fa) (w 0x23e41ed8cf48d5f 0x222c0ea81e102de 0x27942aa8919166a 0x22cc4a686af1126)) (q (w 0x3ac0b68da91246 0x7844828d9e82df 0x1c4c37681cd03aa 0x1abe1ec8c2507b6) (w 0x32ba43ec7131b35 0x25c2449c3d90e26 0xb3c4ff8c731b6e 0x2c844b849058d26))) (q (q (w 0x10644ff82a50c4a 0x1bfc36185431386 0x15e45f68413120a 0x51c3b78a8d1126) (w 0x1abc2a2887d1aa6 0x34ec0b7816d0e26 0x1abe03483d9184a 0x168c47181e11869)) (q (w 0x21f608380690af2 0x1b1c1648b6506a5 0x5aa164c70107fa 0xe9c4b8416b80d2) (w 0x354c164837502d6 0x5b43898cff11c6 0x5ae357816f0a8a 0xa9471a8a4107f9)))))))) (q (q (q (q (q (q (q (w 0x5ac43e8971074e 0x1abc075816d0e26 0x5ae0b78545112e 0x30d2164c1071b41) (w 0x24640b546af820e 0x255c0b785451272 0x22fc0b7854501d6 0x25d20b5c16f0a8a)) (q (w 0x203c39e86d1115a 0x26ca43ecb4f0a4a 0x1b444af489381d6 0x256a43ec0af10fa) (w 0x21f643e88ad8da2 0x21f4482c6d11185 0x21f46a3889290fb 0x5ac075816d0dda))) (q (q (w 0x271a43ec5a30af2 0x224e36889751b42 0x31640b68d2102d6 0x5ac05780eb10fa) (w 0x2be075816b115a 0x2ac1b38a8f06b9 0x21f405783ad041e 0x22b4449871302de)) (q (w 0x21f462c816b02da 0x41c688471381d6 0x67c25c8367117a 0x3374107871301e2) (w 0x21f462c80af075a 0x5bc075816d0156 0x5ac6fb8ad4815f 0xd9e07580af054a)))) (q (q (q (w 0x226a25cc6d112e9 0x73c0f089071c0a 0x203c0378777028e 0x148447389c7070e) (w 0x73c5a241e18da2 0x271c483880f00de 0xe1e368852111ce 0x2ac45681e107b6)) (q (w 0x34842cf857902d6 0x2bc15283670b46 0xe1a055c16d01d6 0x241405588ad040a) (w 0xd9c2bc85a31a42 0x5ac07580af054a 0x39040b7854302da 0x2be6d485bc8157))) (q (q (w 0xb8a055c8f30155 0x8429240eb80de 0x20bc3bb8105028e 0x29120b5c82714aa) (w 0xe24661416d871e 0xf8a0b7c1f105fe 0xd5c175832d14de 0x7a43e141e186b2)) (q (w 0xbae17e8cc8854b 0xd9e28a832f01dd 0xb21c3c71715f9 0xcf443647138706) (w 0x21f63288622867b 0x276409f86d90601 0x20ac17987849127 0x2cb248cc2a304d2))))) (q (q (q (q (w 0xe14016491d8e2e 0x2556104891c9267 0x100c4c3c32d0c71 0x13cc57449b386aa) (w 0x27460f6862c937f 0xa6a4f0c3850671 0x2a8a14dc487095a 0x389469d49ef8cd6)) (q (w 0x1c2e51583270e16 0x25844a18df119a9 0x18d24fdc96316f2 0x2aea502c223044e) (w 0xc846c64a418cc2 0x293e3438816948b 0x89c111801311d1 0x23a6368883e8027))) (q (q (w 0x188226cc4d90b9d 0x33ca2e7c2270442 0x13bc53a4a6f81f6 0x5ce0b981c29503) (w 0x42611382210211 0x11623d9c7b31581 0xe9c2f64a8f89a2 0x1b4c4d545ed921e)) (q (w 0x89c11083ba9527 0x2aee15e8cda8777 0x37a567cdb717ed 0x2c8621b84b7095a) (w 0xd6a3b8c1ed0ee1 0x160437a4b3587b6 0x2d2e5df8b22968b 0x2e1c31282cb17a9)))) (q (q (q (w 0x44c08f8848969f 0x1de03b8e1896b7 0x1aea5b2c1071b11 0x7cc3164b8789b6) (w 0x3d411783628c5b 0x2e462c28a1e86c7 0x1b6c4f44bbf9b52 0x2ea25eac53f17a7)) (q (w 0x27a260fc3451282 0x300c41f4c359abe 0x2a2408c81290686 0x17da1a1cbd5141a) (w 0x30b25eac4ef0b12 0x2e4c4734c59889e 0xb3c26a4b939136 0xd0a26ac2a30586))) (q (q (w 0x276450e8975183e 0xec30d824e8687 0x307e0f18e2c8c37 0x287c639c38515f1) (w 0x15e460f88e70b52 0x7c41c28b9c9947 0x379c370861e9967 0x35b265dcc6507fa)) (q (w 0x32cc4738a1f091a 0x87c65d898f183e 0xb3c165884b141a 0x93c12482a30586) (w 0x3c401b852b0a5a 0x27dc19982291282 0x1bc29f89e90a9e 0x256c4618551138e)))))) (q (q (q (q (q (w 0x32ce33084d4843f 0x328c1e187cd1889 0x187c2468a711bce 0x8a44258cb30dc2) (w 0x230c2a889c700de 0x1f544e846e1859e 0x11040fb87ed1136 0x271c46186431c56)) (q (w 0xfdc21e886e8883 0x5940b0883f120e 0x28341fbc8051b8e 0x1bc4fb83850882) (w 0x12344c788c3138e 0x1bc4c78c1f11ce 0x32ca220c8c3138e 0x67c0ce844107ee))) (q (q (w 0x14a430d8619085e 0xb2c16686e10826 0x153c4fb83330492 0x239c10f853f13d2) (w 0x1bc114898f183e 0x256c4618551138e 0x110656889d087ef 0x7dc05d84ff01ad)) (q (w 0x190c71584411136 0x1a240078dd3141a 0x14bc538850f0c3e 0x10d446189c700de) (w 0x53c483461b8cc2 0x18b4633889b029f 0x169c3e6876f001e 0xe1430d8ca30b36)))) (q (q (q (w 0x307c47389f70dda 0x186e46189c700de 0x186c50f85a90fb5 0xccc1fb802f0066) (w 0x87c29f89e90a9e 0x8a44c78c1f11ce 0x230c2a889c700de 0x7dc0ba43f792b6)) (q (w 0x14bc0cf819d0a1e 0x3c633814e8c37 0x328c2cd85a70ede 0xe14220889b0c36) (w 0xb2c005802f0076 0x93c3248a1f054e 0x280c4108da90496 0x263c60f88e707ee))) (q (q (w 0x27a42a783330452 0x15444e3806f0a7e 0x53e10f895b1186 0x82c06f84d701a9) (w 0x13546e386b887ef 0x2832220c2cf0586 0x110432a8b491c56 0x25042cd85a70e2e)) (q (w 0xb0c29f89e90aa2 0x7941c78b9c8883 0x287c22088e701fe 0xccc1148da90496) (w 0x14fc4f4854f13ee 0x230c2a889c700de 0x241a220c14f12b6 0x17dc49b84f31382))))) (q (q (q (q (w 0xcfc1ba838f149a 0x1dbc3bb8a8d105e 0x1bc07f81e5028e 0x219226ac3e51186) (w 0x53c22084d78e2e 0x186e3308b328883 0x1352370c30d1681 0x15cc14c44d58b1a)) (q (w 0xec0ce819f0a5e 0x93c15382cb0016 0x239c26b88210496 0xccc1148a1f09aa) (w 0x271c2a789f712b6 0x87c29f89e90aa2 0x27a46d48441029e 0x67a0a7ca1d0a7e))) (q (q (w 0xe14518421f83ea 0x13cc13a862c8533 0x28742a9814e84eb 0x1b6c6928a0c829f) (w 0x53c29f894113d2 0x53e4ec8a1d0686 0xd0e67d832d055d 0x256a220c6d513d1)) (q (w 0x190432586011952 0x20fa26ac9c70c76 0x192c26a895b047e 0xdb41ad423f938e) (w 0xcbc39a8263055e 0x18044ad823908fe 0x271c320823f0c96 0x1b7c29e863b1282)))) (q (q (q (w 0x343a26ac14f13b2 0x241c4c7828107ae 0x7340e781e30f32 0x250426a8dfb10ba) (w 0x271c037814f0452 0x256c473823f19ae 0x90c0938119068a 0x335c07889d9047a)) (q (w 0x1ec426a4345829e 0x8a4461834512ea 0xd164ec854101e2 0x1c6a2b9c54113b1) (w 0x13fc35d86b7107a 0x3843bc47359136 0x19c27484ef0ac2 0x118c0de883f00be))) (q (q (w 0x10f4227845508ce 0x104c4d88a170a72 0x271c2868ad50076 0x53c2b988c319ae) (w 0x2764217853b13ee 0x25d465b88e68ef3 0x1f6e1ba83a7075a 0x1b3c1a0833712e9)) (q (w 0x139c36086fb0683 0x7c419485f505f2 0x8a41ba87db131e 0x1aec30483108653) (w 0x1b9452f84df09a6 0x297419487030dce 0x135442e885b0e7a 0x15cc461850d1282))))))) (q (q (q (q (q (w 0x186429d89f7029e 0x16dc4ec85290c3a 0xc8c63f895a8653 0x137c39a46fb85f2) (w 0x664105871a8e6b 0x163427388e70d82 0x241c0ec85f30bea 0x1cd40de85710bba)) (q (w 0x226c4fb82290df6 0x187436e8a1f0b6e 0x15c64fb84130006 0x1cd40de856f0681) (w 0x1cf452e857106ea 0x135442e885b0f32 0xc44d87790652 0x271c28686dd0452))) (q (q (w 0x15cc461834519ae 0x104c29d89f7029e 0x14a430e842f0c32 0xcc456b432993b2) (w 0x2ff431884931b8e 0x59436380ee8683 0x14dc22781bd155a 0xcec07f88e70682)) (q (w 0x256c11e823912ea 0xca4320823f0c96 0x217442d873d167e 0x1864217852909aa) (w 0x335c4e3850d0452 0x53c2b988c3068a 0x1f7c429416593b2 0x19f43438a1f09aa)))) (q (q (q (w 0x5941a2874d0af2 0x11c0a241bd93b2 0x342c56a423f80be 0x5960a78165037a) (w 0x193c50686d3029d 0x166c007416582ca 0x446141bd8b4e 0x230a194c5310a82)) (q (w 0x14c412780010cf2 0xd064ec816512b6 0xdf464e81ef118d 0x2be452e8c7f05b6) (w 0x214c42d87991946 0x1bc50b86df10ba 0x79438f43458af2 0x287c2d488e701fe))) (q (q (w 0x271c037874d068a 0xac42a088c30a7a 0xdc19489750496 0x280c11483410076) (w 0x53c0b28c1d12b6 0x14ec4fb432993b2 0x2e4a194c9d90652 0x1cf459f8a470006)) (q (w 0xb2c36f885d10b6 0x324c4ba8251131e 0x104c56a82631a82 0x11546a143418076) (w 0xd042f18539068b 0x121c24584b715aa 0x271c4bc843913ee 0x14f429d85291186))))) (q (q (q (q (w 0x14b401d850d0a82 0x27640a781650652 0x124e29e89788683 0x14ba1a2c3451a7d) (w 0xe144738a1f0b52 0xcec19b8a4701e2 0x263c36f885d0e7a 0xd161a28ad489ab)) (q (w 0x13541a282371c35 0x8a44a08d4112ea 0x15044618ad50a1a 0x59419483410926) (w 0x2f720b2c9d9029e 0x15b40ba432981fe 0x17cc26084f482eb 0x59422043418bee))) (q (q (w 0x7d4178414f829e 0x65c1dc819e82cb 0xd16300887c85e3 0x9221dcc5dd14bd) (w 0x76c5894441945e 0x29d423d83908927 0x31a427784e90fde 0x20bc67087290bee)) (q (w 0x1dd43bb8a370fa6 0x1bc21c8c5850ede 0x13a45cc8c53192a 0x2954420858509de) (w 0x341c1f844d5946e 0x17dc41787d50e52 0x28dc670847b09aa 0x31a472144d58b0a)))) (q (q (q (w 0x1cbc26a88270bee 0xa7c5e781370e56 0x7c41c884cf18da 0x12e44b843918b0a) (w 0x391c15e87a28973 0x14a63488d8289ab 0xa60148445001d 0x2b32075c0eb0be9)) (q (w 0x1b5c4b54445879a 0x11161c584448adf 0xaba2b8c06f13c5 0x24944b942f385e6) (w 0x18662ce8d108ae7 0x30230ec20b1105 0x3064b089730a92 0x361a33cc5070e95))) (q (w 0x3042b9894300de 0x288c4408b788df7 0x30422d89730df6 0x233409f8d2103ca) (w 0xdf7 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8412530502476195242009),(1,99135754568056224505602065),(2,257515709381282286892631638024),(3,1040449725315408017),(7,119860593524869),(9,1044962121505898659),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(19,257520848090887012944982867976),(20,8043748802220925706402),(22,4685909879624235917343),(34,86441664369572614550798343),(42,532374669825094139331352469529),(43,7305658338148032249991),(46,89464348038143194538647559),(50,10330415394599735599109),(56,178283314408939000453610389508),(59,62871558931741709610090631),(64,62871559003799854209179781),(68,9150490359409638965264),(72,900812294652559497),(73,229253879308365),(76,9887945740058838016004),(84,41210530509533317509903960959219826808),(85,16980385985),(87,1139530566855147724),(89,8781690634858913194150),(90,1121523314164293729),(94,6862963503626974257287),(96,1121495271583842356),(102,13171443665532405186568),(105,436900846605934617),(113,1117012568382709880),(114,15089819494550180372486),(117,240188780329932554224498057238),(118,75566202618122521378521275),(121,62870636594536924620898437),(124,544759510679549850211432243333),(126,871608923411475773052359835680),(132,125908377215139),(135,9445602264933595340945),(150,13134550210373489336356),(151,136353804877908),(156,26296350424615404213346329),(160,99135754491495030974652441),(167,11073994836),(171,1441187618040832017),(173,1711436583582441549),(178,8191345248066774179987),(179,25691887514808089223266312),(181,13023815693936053395461),(182,1387177408263856153),(183,2535558721303479567159450793091080),(185,549711270762787298127209709710),(186,995397782834733202),(188,76473265944715673285705885),(189,517249969057446105599272303691146228449284),(191,8781695141208057897161),(192,1067478469435760787),(193,19647332235236435579535368),(195,269902968788186869195566759980),(212,33551602663459632861003820),(213,77380587539267994372153506),(214,1531274456545304595),(215,144294679032498808326202026140991415001134),(219,67405731857672160349945996),(220,563003284097843229),(221,4612122914324513988628),(222,995412629462950021),(223,564567156877952006079993413780),(240,797230053918523550),(257,9335065933273747415185),(269,954875284611965093),(270,1040457422434017446),(271,66497856770734982083805324),(274,136904701558953),(278,89464348029149190027550728),(280,1860056472475123774),(281,1387164214124249093),(287,10330505465492771381255),(290,8707908163811694452869),(292,810742502202318980),(293,1026919682631073957),(294,1026915284316102788),(295,1026919682362613892),(296,1026919682631049348),(298,38387453479834795660148768),(299,2150190453584585897409895756611588),(300,1153060607526084765),(301,732949363142068955020605325318),(310,1035923583082487942),(312,176477790969924),(313,519972560299795235629690440237428496515116),(314,240188175608732311526922518545),(321,38386973855492672992813076),(322,38386973855492673059938324),(330,130857387729065),(331,10921224649951181832200),(332,4611978786491584512032),(333,71335183682453949998563502),(335,10330559509787811454981),(336,38085074311363110877102110),(338,4612122919271846354961),(340,38388006945207401125765145),(341,1153060607593242805),(342,139101174407337),(343,102266259734690),(345,96725429056282854917668884),(346,1711436584655921197),(350,122408425186410819356295234),(356,3726625148993387438105),(365,732891939054826197901163962393),(369,1589788262325731336),(372,108312969494662),(373,17614096561584327188257083269163917359),(376,5111711971772587458231506138464396),(377,1076465326785659042),(378,16644751446),(379,626467483461782226927344582801),(384,136894969708568),(387,11806488233050628382752),(392,837766849014022289),(396,869296994543485073),(404,11363757328497979400217),(414,1715904446934056980),(416,871611341004838065631303827472),(417,106114550431906),(418,1121523316177797284),(424,1135012671898681500),(430,1026940575633997924),(431,29319919473846178935898120),(432,229253879201812),(433,30528586917451534510006291),(435,118207835963539),(439,124258908332187),(441,125906229338245),(444,9335169515514481582200),(447,15101239382),(451,1121502422235365536),(456,20771337609743357579739415999789916185),(457,1026926280304820382),(458,53198639737299335484866695),(459,77379554359463681237188767),(462,851279847053607069),(463,1139514621721690274),(464,1139514621251829917),(471,66497598579374392717058196),(476,69219231389185426411004063),(477,127558718431395),(478,4685909890617405841428),(480,68725181423645),(487,14093884489946221633567),(488,1783493629475127345),(489,9335169515514951745656),(491,869299742987010207),(499,136354877923448),(501,1873533183275270192),(507,62569032400989367489888392),(508,1040437078246555688),(515,262473514794756239832910438404),(516,66525352976425),(517,887298196832829572),(518,896305396087570564),(519,950348591616016516),(520,124804368744580),(522,262470492295739760873408970758),(525,15089819494548301324294),(526,2398355975300804935697),(528,126458199482454),(529,4612100385331193577503),(530,633901773232431431082866712738),(534,8560320698774204096645),(539,954875284611965060),(540,1026932878649892996),(541,15301664868),(544,445709195115306919975552450692),(545,12027736550504854511622),(546,38388006873149805678551069),(547,117108659953811),(549,66195625320336024197562508),(552,999917328870793351),(555,963883583378350214),(556,1035941177416278150),(558,3449113),(566,954878033323925636),(567,2629913),(569,860289795288826018),(573,14905446628855839596585),(574,299484210213223333887750577621363996172296),(575,127558852821167),(577,1753254225954763819422961832527388271059811970501207703556),(578,15053020595190753755202),(580,923326993851793540),(582,141303955308668),(583,932334193106534532),(585,11806208975237504294929),(586,986377388634980484),(587,9445872503453373489309),(590,1585320401457225760),(593,871608923411475771952847912968),(594,1639370194458026028),(596,141295700901952),(597,9887945740058032709636),(600,1044961022799651021),(604,16644472884),(610,1589840494832894014),(612,547200933014476740270535999496),(613,12987070831177568526368),(614,122060220711059),(615,983009019136208714960300400665),(618,3568292112821534112498423335988793390680842272),(619,16711983297),(620,2150173131189928875084353894891550),(625,5030552625516973389041000359534712),(637,27808430103891370167156744),(642,9445746397714998100125),(648,12130544221903226470881691335905116169),(651,986386185466314899),(652,125907840344228),(660,9445777913566272553133),(665,12080308276),(666,229254349103124),(683,65977140707352),(689,1531276106215890964),(692,38388006895682649101434911),(695,126455917830196),(696,29319587400947447055491097),(697,1121495274604167220),(699,13134568226422340100169),(716,1139532216055480348),(720,9150598491985956544632),(722,70126220694607953212260484),(728,4612122919273993863188),(729,126458065313876),(734,981902380337037398),(737,12986944727638753157151),(743,129757943210147),(744,4612122919272651685917),(746,9150598493085333971064),(758,139101174259764),(765,41874982203579477561631076364007342216),(767,9445795929614452318384),(769,15436906723),(771,3136252754899148898312),(772,1071984268623061157),(773,38388006895679902000087060),(775,13134568225872583925796),(776,3837377668280903565332),(777,8560329703775375245478),(780,76472712479359560427216948),(781,1121522216464916676),(782,7121253948906036166672),(789,2555846082063747991168796903096350),(790,11806353092076122742801),(796,106115355779234),(800,1035937873914699881),(813,71335183677961894102401192),(814,140754200354985),(823,9150634525732254580777),(826,31435465893739874790965256),(827,4464580475937247068192),(828,7563953288127307718796),(829,138555311210682),(832,1711436584656052269),(833,1639370194458083372),(834,1639378441399271468),(846,1715907196182986784),(850,131407076245678),(855,3394583744670089814024),(856,19647332181198187853430801),(858,8302030241949530955840),(880,7121294490099111927953),(885,105015844151461),(889,1139514613868953628),(891,1607853793696514108),(893,616548546981944685895818313753),(901,106115020169378),(905,4685909879623765975069),(910,1751936540138848260),(911,30527332484806378459922440),(912,49183545467200383874201322732220628996),(913,14362771508),(914,1787965337157812228),(915,1751958533056086060),(917,1823994134176776196),(918,3318039),(920,9924825742699498405954),(921,963862685744357416),(923,1769972931565568044),(924,1445673074249875476),(925,3481897),(926,3547445),(927,89464237222577360865640473),(928,1008926177124515936),(930,66498484090639526938181777),(932,13422764104),(933,7674633752569565028492),(934,990910129817288852),(935,127005539819679),(936,4685968444011913281567),(937,8523364128893101547655),(938,15436791894),(939,1878069770868924493),(940,3547409),(941,10330505466592283009044),(942,14228070484),(943,933473892937211103989964808200),(944,10330559516384881221654),(945,11806208974138261053457),(946,12986944721041146249247),(947,4464580457792821952520),(948,1153060608666992819),(949,3350807),(952,10330469437794794242065),(954,3514649),(955,3547417),(957,1711436585125814325),(958,12986944728737324933137),(959,3350811),(960,27807507699133690547486740),(961,3547421),(962,130857454854310),(963,3547423),(964,1441255788969967648),(966,1153060609606852828),(967,3088713),(969,13422485576),(970,70126147164364328548991125),(972,3547433),(973,14352044320389790793794),(974,139101174251680),(975,1783483730447679532),(976,2515281262251981731506388558430236),(977,1819512527466643500),(978,1842030525603495980),(981,257511174986999933356833144849),(982,4612140932572992053308),(983,139101174407316),(984,207261498900500),(985,1391681010844213277),(988,562996686692261908),(989,99135754586077220420763656),(990,990910129816895557),(991,940904556003774102237438550069),(992,1044962122310688903),(993,4612122919271846379549),(994,4686035998005518393373),(995,1153060607593291949),(996,12987079838376688615455),(1002,3547457),(1003,257511175503540295367743766536),(1004,1121523314164383841),(1006,711647910324084761),(1008,15089914069593136472110),(1011,9335065910730000933012),(1012,16912449623),(1013,16913186940),(1015,14942340130748496445506),(1016,876630),(1017,66499000599473590939918484),(1018,3252585),(1019,1044961022799421613),(1020,3318097),(1021,6493974569610265034833),(1022,17181909223),(1024,3318109),(1025,1157563659410440288),(1026,9187550532977523703905),(1027,1139538264174731440),(1028,12986944728737795022865),(1030,11946811551),(1032,869298644079460514),(1033,756685010740740136),(1034,77378373754336014173970577),(1035,129757876101284),(1036,9335174023512558469308),(1037,1026900988382969956),(1039,900800198816596040),(1040,125355601207437),(1041,954843394345042004),(1045,15503704236),(1046,864771401797632064),(1048,3416421),(1049,3449189),(1050,3481957),(1051,1535784654316535844),(1053,1134987379439861884),(1054,106114751381520),(1055,80273342496894),(1057,2990417),(1059,720662262310903941),(1060,963850593599782998),(1061,1121526065091354820),(1062,1121523316177084485),(1063,1035908187637710950),(1064,684627416702812184),(1066,28253823080),(1067,9445602263832338890911),(1068,6678478045741919027240),(1071,1008886589873487968),(1072,8523206502904465752116),(1073,1531292598487195668),(1074,17181909221),(1075,117660630114368),(1080,5608413749481610649624),(1087,1531292599292960788),(1088,16980582629),(1097,136903425990740),(1098,102762421323924269040902169),(1100,2150158270771006118226982751887364),(1104,139101979811997),(1109,548888),(1110,11275280424),(1117,1335417),(1118,981897982155882520),(1124,1121527164602982497),(1128,107598382910851808959569961),(1135,1753209),(1136,140754200355045),(1140,80273342496889),(1141,17181909193),(1142,3800484189480675475476),(1145,163),(1152,71335183677961894102368397),(1154,10201538584),(1156,186922681524277),(1157,1387164214594281513),(1158,1477236208014221353),(1160,99135643833552435346219033),(1162,1878056573977665577),(1163,1117012568181407864),(1164,15571148975),(1166,1121502420960280733),(1168,123314344747336099095494722),(1170,16980582569),(1172,77380587570814634992042148),(1174,761196308224704647),(1176,17181909161),(1177,4686035998006323879967),(1178,4464580475937247166496),(1181,16711688361),(1183,1607840598483181641),(1187,633901773380077451713015414940),(1194,1121502420960256153),(1199,1026930674659663941),(1207,1261083214357930004),(1211,1126026365982359730),(1212,1026930674659958889),(1219,106114886017186),(1220,15436611648),(1225,810733703222796349),(1227,9445602263832338890897),(1229,9445872482559229968544),(1230,125906229502109),(1232,1031423832416821381),(1234,6567833611745679736967),(1235,12544240884268099248148),(1237,1116972980930379896),(1239,1126026915805282482),(1241,1153027620230938784),(1247,257520848090801439051752808456),(1256,11806208974137992618001),(1257,981901280825409620),(1264,1387177409069359124),(1271,1121502421430075528),(1272,30527775301255134706008105),(1277,6653194914736109980405179775090713),(1278,141304223694912),(1282,127558852591779),(1283,2109610781212689651809977171755033),(1288,1044931881915957381),(1290,12986944727638283100185),(1292,11806353092076257017881),(1296,5132068674705623946038599567777845),(1297,12544222866020157857817),(1298,139104932593728),(1299,29319919527889374464344072),(1300,99517413433477),(1301,1556661),(1302,66497856896837421320347788),(1303,6383316631413488566420),(1305,1878047777414742041),(1306,1387155418501259289),(1307,3416445),(1308,194072191664188),(1309,4612172460519766851664),(1310,4612172460519766851616),(1311,1071984270166614182),(1312,75264081897717705106325636),(1313,3383679),(1314,127556302217379),(1315,1387144422915022873),(1316,119858781192347),(1317,9335065933273747398801),(1319,139103724937380),(1320,38387453493361538668937248),(1321,37782068102217756999680029),(1322,3416405),(1323,1589826199973699657),(1324,1139538264443338948),(1325,1044962122311188649),(1326,3514721),(1327,1031444175731146949),(1328,1445708813008764960),(1329,1445711009750097961),(1330,117658214195228),(1331,229251731456020),(1332,3449173),(1333,240188176051521727687804821529),(1334,1445688469291827220),(1335,14647097636781151133702),(1337,1153060608197492924),(1338,262470492037476332793191841836),(1339,11946762375),(1340,103366241001619),(1341,117110606307475),(1342,138552827437180),(1343,7933005284632488460420),(1344,17614238560735380225243086713983975468),(1345,15436071033),(1346,2031703),(1347,4612068860134003310621),(1348,12617949332),(1349,68916889154720540321357977),(1350,3416373),(1351,1035942826683719814),(1352,16711999713),(1353,1116972980930379879),(1354,382843355278901268),(1355,84120693293128),(1356,16712007873),(1357,14315015698960621871108),(1358,3514709),(1359,13909313446075121041416),(1360,12752117929),(1361,1044941227764777096),(1362,8560158547195238596744),(1363,1387155418836803613),(1364,1728678),(1365,9335052421375286984858),(1366,9224371956933029240979),(1367,1044941227764793480),(1368,905329639316308104),(1369,117661972291668),(1370,563000534983155732),(1371,563003283292266516),(1372,563003283292266521),(1373,2576128492272046993798201755557932),(1374,169882935853116),(1375,37782658519624205663019028),(1376,1711436584387518493),(1377,105565935476894),(1378,76473745609622627521110113),(1379,10330415389651463372805),(1380,66498779238544706425299091),(1381,869298093920936096),(1382,4612100385331395133472),(1383,4464580495727852331028),(1385,1044962122512515238),(1386,1884281),(1387,1017933926738911410),(1388,10201260056),(1389,711652310518341665),(1390,14362542104),(1391,11806488200064138477599),(1392,11806488217657465503775),(1393,3449161),(1394,9335178530960543547549),(1395,13134550210372281212969),(1396,257520848090832965900962103304),(1397,16912449657),(1398,136354877866071),(1399,208923115102268),(1400,3449129),(1401,959382182504931349),(1402,633901772789637514069995208860),(1403,9445795942808457445521),(1404,229256563753020),(1405,4612122918174146920480),(1406,1153027619626959008),(1407,12148048020),(1408,12581147876616525348872),(1409,103366241173637),(1410,1139531116677685405),(1411,237502900961340),(1412,12617949317),(1413,229254349103172),(1414,896314193254432900),(1415,12148007060),(1416,11275001896),(1418,10330505479785952755729),(1419,124259512541371),(1420,574473397570472581674774593668),(1421,89464348029142593159110694),(1422,9150566957442246238328),(1423,1391665616876118045),(1424,524947030216791854562606645380),(1425,1531279404348022804),(1426,4612172462718655832137),(1427,995412079304810661),(1428,4612100396326914105397),(1429,13134536684180303421481),(1430,1153027618351874205),(1431,8412616123095850721344),(1432,3579091735397427044381),(1433,1044961022799618244),(1434,106114818818207),(1435,2398355985748044546068),(1436,4612122919274463854624),(1437,954848886466486293),(1438,10330505461644010897425),(1439,3514697),(1440,869298643609600157),(1441,1153027620096721056),(1442,1711436583985127484),(1443,62870636653085369849487502),(1444,9445602257235269116061),(1445,1265567026333163540),(1446,1531279404817883209),(1447,567044850418962585529831628948),(1448,3121493),(1449,4612100396326712680473),(1450,58033088484009311853781017),(1451,169880721203220),(1452,29319587432472643843104788),(1453,7896021699202881994838),(1454,4612122914324849532953),(1455,563000535318700052),(1456,3726656680787848798228),(1457,1153027620096680081),(1458,26297272793355832021737497),(1459,99135643779503741924089881),(1460,1139538264443338916),(1461,12986944728738600050713),(1462,208923115102300),(1463,67101803230257777208451229),(1464,117659824807988),(1465,208919893876828),(1466,89464237222577360865640456),(1467,229252201357332),(1468,8412616116498780954676),(1469,11806488200064943775769),(1470,67103020836979225140650138),(1471,7121258459652959781012),(1472,1387155418031357977),(1473,1531305793096949828),(1474,12617949348),(1475,8707908152267560771760),(1476,968373436022988947),(1477,1026930671908069381),(1478,257520848017045989606124191776),(1479,125906699329709),(1480,1134976381840236629),(1482,475423382946137693177195593753),(1483,8781695141207319584934),(1484,14610298737421724516418),(1485,1387177409069359140),(1486,18135842811238431282331656),(1487,71636566447463096423882820),(1488,7379400274594278998037),(1489,2924841),(1490,13356122247),(1491,7379454324941129851014),(1492,12148031636),(1493,3481929),(1494,257515709381291294091886379016),(1495,71333560125763489279221905),(1496,62871706577752443885592712),(1497,29319845686869884097691656),(1498,77380587552798587014054061),(1499,102767402575407293557022740),(1500,16980582632),(1501,169335864131637),(1502,864776896871931929),(1503,567506885604466773),(1504,7563957791726800871560),(1505,37782510914131023553019924),(1506,12953493663),(1507,11806353092076257116189),(1508,32644834507266018540814344),(1509,154487558414356),(1510,8560320698775009263749),(1511,10330505466592283009046),(1512,6678284355218176442400),(1513,14362329191),(1514,12987070831176427577376),(1515,7674624745369370738828),(1516,14362869824),(1517,314470321470415540720478142508),(1519,9445602257235269124253),(1520,1130533264211607716),(1521,563009332753899549),(1522,16644882519),(1523,1139536614907412668),(1524,1265562078530797588),(1525,127006345150639),(1526,27808430103891370167140360),(1527,75564874335441879278280861),(1528,103366240837765),(1529,8191129076934129213582),(1530,1360019),(1531,27918278760),(1532,187475122028636),(1533,15503605929),(1534,127008962560166),(1535,99135754491495030840434705),(1536,11946500231),(1537,15503605895),(1538,762648444787333532176175505428),(1539,67101729398244386517786769),(1540,62870636594538024132477063),(1541,959366238378950809),(1542,1031423832416747653),(1543,1482927),(1544,1008928925903593630),(1545,1139548706582134946),(1546,122057536045215),(1547,8301827554674377588872),(1548,12886384788),(1549,6494006103054195196039),(1551,2398315440155648008200),(1552,954848893111279751),(1553,16980582631),(1554,1139516821281816738),(1555,74962182484208473156288614),(1556,1531292598487392285),(1557,1135011022027219100),(1558,1044962122512588998),(1559,122060220711078),(1560,9298194926832661831741),(1561,9298059818841827450941),(1562,15436791934),(1563,77380587534779238151790760),(1564,98967322140813),(1565,8080619758073603588243),(1566,64079746868077093224218708),(1567,12986944727639021322271),(1568,125909249401001),(1569,968371786755506323),(1570,96718677692073663508422681),(1571,968373436358566035),(1572,9150454357554480742416),(1573,25994340227052891329839108),(1574,4612172460519766794272),(1575,887308094182588581),(1576,8707903660211597377704),(1577,12544348975607361216585),(1578,12953469087),(1579,1116998822607650846),(1580,1044962122512654543),(1581,1139540462862344349),(1582,1153049059767722065),(1583,1878069770600489028),(1584,12987079838376621940768),(1585,981889732597473426),(1586,106115690905630),(1587,10330568530181138620424),(1588,12986944727088862855199),(1589,12986944728737324982289),(1590,10330559504839942021139),(1591,3579091739247865233428),(1592,815249400700018821),(1593,1878069770264780853),(1594,8560068465856640852101),(1595,9445872506202622533789),(1596,126454306889756),(1597,8191250689517231005831),(1598,138553901891708),(1599,89464347903039054343864345),(1600,117658348167263),(1601,1026918033095172228),(1602,10604191774),(1603,1482918),(1604,614056042845067050947384180767),(1605,15033376864),(1606,123159664599136),(1607,9150589481488032718968),(1608,711654512695975969),(1611,62871559003799854343397511),(1612,53199119357155448965939336),(1613,6383334645262242160775),(1614,32038895664264827462058000),(1615,17614238560735380151456110419145769004),(1616,117106042126360),(1618,12987070831176964505632),(1619,9150292209824074612856),(1620,8560329705974398263431),(1621,1040449175089914018),(1622,8117526774614708363397),(1623,9445872497404247654562),(1624,89464348029142593159110664),(1626,1040453574143393927),(1628,8782540869556344792471200375939080),(1630,414377898989232148),(1631,262472305868950137102397882384),(1632,1878047777884643353),(1634,1035941177416278159),(1635,250091696365773224897927086088),(1636,262470492148165809933201719312),(1637,11363757354888204820521),(1638,1639378441399271473),(1639,1878056576125411401),(1640,2150098845719447346883892655210500),(1641,56494056015493839417948360825565659140),(1643,118210989899860),(1644,12986944723789992796192),(1645,14905541226988472623148),(1648,1711436584052072507),(1649,96725429056286703745343520),(1650,954875284611965065),(1651,13134536690777708732457),(1652,15385039467770274029609),(1653,17614238560735380151424580822902341649),(1654,15385147562959034818633),(1655,11806353092076256960529),(1656,1878054376632131613),(1659,1711473419906539573),(1660,1044962122311188615),(1661,12953469100),(1662,3657466509564507952499007104742907191694065672),(1664,11363487112520941248532),(1665,119688268305299409180672066),(1666,1387177408666705956),(1667,14610298723676822274079),(1668,1153027615934873624),(1669,129757876101316),(1670,1013416031178473632),(1673,9445602253386978402457),(1674,6641539518845151330325),(1675,59243416400319521383055493),(1676,14905446628856040955950),(1677,8264952076524132671509),(1678,5756032705080064180249),(1679,12148039828),(1680,810733705034899477),(1681,725163654659670032),(1682,1121523315170943138),(1683,626464157218677831915835392145),(1684,17614096554156082120668585983861948447),(1685,8301899612812734611484),(1686,125906699329705),(1687,105014904504479),(1688,851282595832701090),(1689,1004404982089474194),(1691,6678405983748827086872),(1692,15503532179),(1693,106115691282594),(1694,702630817612669013),(1696,15503630505),(1698,9335065933273747808416),(1700,123708011462813),(1701,1153048512093036720),(1702,1076486768806142126),(1703,77378373754336014845100192),(1704,10939957300),(1705,9150287705672744869909),(1706,1035908187637710935),(1707,702645113209921557),(1708,562996687027806228),(1709,80273342496855),(1710,16711950505),(1711,15436070999),(1712,1044962122311000230),(1713,9445872497402972487837),(1714,12986944727637813633041),(1715,10330469431197724491796),(1716,633901773380005391369460228258),(1717,9150346253019401756792),(1719,7121298999746992775313),(1720,6678505071188846551193),(1721,720660062952104071),(1722,15033172055),(1723,1535774206540029981),(1724,436895897461628957),(1725,2535563671855448907461402672087084),(1726,2150098845719631791801134055735300),(1727,1265558228562255897),(1728,1391681010038906909),(1730,126457259679816),(1733,66499000473372251483439244),(1734,127555161366691),(1735,1076486769879949486),(1736,15435874391),(1737,9335169517714511872120),(1738,10330505479785952739345),(1739,8560329676284295921823),(1740,9445602263833278513314),(1744,3726625148993387438100),(1746,99135754568056224505733137),(1747,136904834859108),(1748,2072663),(1749,10330613552982870097937),(1750,9445872482558760181905),(1751,139104932667585),(1753,77380587539272392754299042),(1754,74962108724252676436459620),(1755,1878056573507805204),(1756,869292596161462434),(1757,77380587467210398589247645),(1758,981897982156275784),(1759,5192923327529889717900547305373858),(1761,9445872513898667016349),(1762,16845881510),(1763,1076487319165960318),(1764,15301640279),(1765,314465182650125865319953457184),(1766,8264843959344669401113),(1767,71335183677961894102442152),(1768,1139540462795194525),(1770,8560329705972452130978),(1771,9335183032362355490978),(1772,27808430090378922017587208),(1773,15503556767),(1774,240188780329932567419241570324),(1775,8191340761509778415773),(1776,702645111263600673),(1777,8560226109437932765193),(1778,56825417196149820615712908),(1779,1859774),(1780,75566055071195379099197599),(1781,1153060608063275196),(1782,1265567024185417748),(1783,30528070408617470642561044),(1784,8412526037910505988148),(1785,8194407948684185904626886921945108),(1786,17614096554156082120668583234478899241),(1788,9445777927860393476271),(1789,4464440851152645595156),(1790,633901772863428978569955762321),(1791,633901772789642017668414570653),(1792,122105418783588687511167017),(1793,66498779238544706290983045),(1795,67405252188283597323616392),(1796,15975119076206586167301),(1797,38385793119739175386734612),(1798,1026935627428962436),(1799,12752216230),(1800,89464347903048400192700433),(1801,36573843402994766265679897),(1802,8194885799887723414043628885344281),(1803,1000352270494106844473351020576),(1804,62870046294216368882516103),(1805,127006546428066),(1806,1387212595857367081),(1807,1139516819469754521),(1808,9335092958717722132648),(1809,7859128208855432986750),(1811,9150485859658302169097),(1812,32038895664264827327799312),(1815,9445872513898264404125),(1816,9445795937860856701104),(1817,84628017435291377369079833),(1819,959370086871089305),(1820,1008921229388414992),(1821,36558191927280464109599749622318907532),(1822,30527775260712291088408584),(1823,77379960354481335419928750),(1826,12986944719391476154397),(1827,11806488200064071442464),(1828,15089733919008555704326),(1829,127006345150599),(1830,34894767832891256237378619946521831871945787162668),(1831,702640713217089569),(1832,4612172460519162552345),(1833,36573585040491341865492500)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2756114 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x258a095c0090255 0x14cc4b286fb0a7e 0x1bec2a688a68df7 0x9fa37dc53312ca) (w 0xbe4129860d1746 0x1adc35f86370cfa 0x16ac30c427f8caa 0x243c34f86a11ac6)) (q (w 0x139c26484968c33 0x1954384827f0c6e 0x1f543c486fe8993 0xd6c3f6867d0786) (w 0x10f405a8b671792 0x25a46f88b790992 0x1bc29f896308b6 0x229c0f885731286))) (q (q (w 0x201436586c30a9a 0x1bec32a87090c32 0x25cc060853312ca 0x1bec38486191192) (w 0x139c4fd40b592e6 0x2c2c21e87e504fe 0x37ac33e85791792 0x37c45bc880518ee)) (q (w 0x206430c896312d2 0x1bcc22d8ac50caa 0x229c03786fb02ee 0x2d44ae870d0a9a) (w 0x304299896512e6 0x25d42b785731286 0x3062a28964816b 0x25cc05a89671b52)))) (q (q (q (w 0x9fe5a88894816b 0xbca264c1d715bd 0xd9436086bf05a6 0x20d4114812c85e7) (w 0x161451c85ee8ae7 0x10065a084008c33 0x25c2379c98707f9 0x15245b846fb9276)) (q (w 0x14fc5b8470d92c2 0x2d02394c97112ea 0x2d240fc8857061e 0x18e45a488cc8e5f) (w 0x3154453832d0ae2 0x17244b288ef0a9a 0x1c5c4ba890f0b82 0x135c5bc86fb1286))) (q (q (w 0x116c394896312e2 0x13cc30e891c8e6b 0x1bc2b88027119a 0x2d42c28943121e) (w 0x135c5bc86fb1be2 0x116c394896312e2 0x15345b840278e6a 0x25c401388a70ae3)) (q (w 0x25c44ba870d12ea 0x2f7c3708996804f 0x9c2a289668c3b 0x15d433d402792e2) (w 0x2dc2370c36f0d9e 0x383a013c975004e 0x30940d546fb87aa 0x13b42f741ab861e))))) (q (q (q (q (w 0x3be19880ee861f 0x297c386c6891a15 0x19c02f87248e53 0x1cd60fc81c480bf) (w 0x1de63888c251b65 0x1c0638186a70e01 0x5fe364817f0d8a 0x1e262e483cd0e0d)) (q (w 0x25c20d5c7110355 0x121c60847db8da2 0x10a405384ba8fbf 0x205619288148853) (w 0x386242bc64f18b1 0x10c221486f80e6 0x301a021c46308d6 0x13a42f7487d83ee))) (q (q (w 0x1acc06f45ef8b8a 0x5a60b48c42918f 0x4aa464c5c916d5 0x166c6c5412b8022) (w 0x196463a8d96926f 0x7bc59e494384c6 0x1f6e29f87da92d7 0x28b206dc0b701b5)) (q (w 0xc3618683191682 0x25d218cc4350e99 0x13a43b247db8fb6 0x25c667888268ecb) (w 0x25ce01a84b7086d 0xb161b282c508e5 0x1b7a03bc50300ed 0x7ac2e844738c96)))) (q (q (q (w 0x10c404f84ba8a07 0x4cc09b8d7c813f 0x1ddc1f9814505fe 0x11cc49a885d0faa) (w 0x1c922e8c64b03ae 0x1c9a4c3c133026e 0x33e2393c3c9078a 0xd941a4444d889a)) (q (w 0x3a60748a2b064e 0x3a4367836d1455 0xaba074c3270c02 0x5c30082690fee) (w 0xd3200bcc8701d2 0x3a6121862105a6 0x265e50e86d913c9 0x30324e0c6d913b5))) (q (q (w 0x278e123842d0f2a 0x279a4fdcd5b1091 0x8845274a2d8daa 0x28e647489aa9463) (w 0x2124526c6d51355 0x28c6518893c94e3 0xe43ca844d0815 0x180412180e90c46)) (q (w 0x18d201cc017064e 0xc9c300826b174a 0x18044f1801713f6 0x42400940e9864e) (w 0x297c59980148027 0xd6c1b686cf0a1e 0xabc193862f08ae 0x4c300847f0fee)))))) (q (q (q (q (q (w 0x29c2084c69f01d2 0x102a121c26b048e 0x90a1b6c623179a 0x9ac1b686a70dc6) (w 0x180400b81090c6a 0xba430f80e90026 0x42431a826b06da 0x3a400980170c02)) (q (w 0x1034123836c8213 0x1804319863104d6 0x4e0748013002e 0x187c35386e31499) (w 0x1134216842b1092 0x180407480130212 0x3a629e8013802e 0x1b8c084c6d11355))) (q (q (w 0x18c4121cdc70d4e 0x103424484950c3e 0x5c1b6824705d2 0x2a7c239436d8c02) (w 0x204a215c06f0c96 0x228c49c842b0512 0x10f420985410dc6 0x188c31986a70d52)) (q (w 0x88c2e78a051236 0x5c1b6800d0442 0x3a607486010026 0x3a111c45519f1) (w 0xdb620584330d3e 0x187c12384890485 0xabc56b836d0c46 0x18c450282690072)))) (q (q (q (w 0x3a400b83270c6a 0x90e30080130446 0x10cc0078ad71ba9 0xe420682470c46) (w 0x88c0748017064e 0x4c121844f0c02 0x8841dd8b18802f 0x90c2248017001a)) (q (w 0x1804009822301d2 0x1e4c4db40138c9e 0x34ec4088b8e802f 0x3a60eb88c48073) (w 0x187a121c8450949 0xf0446b424794be 0xdb64e4896513ce 0x27921ddc3c111c5))) (q (q (w 0xcb4375442d9b52 0x121c24585e0889b 0x342c5938a4e88af 0x388c297450f8d0e) (w 0x173e4ec8975195a 0x88434386630c41 0x15f464f4227844e 0x127624e85f30bea)) (q (w 0x12aa0e3c15f038d 0xcc40b444ab8582 0x17861ec8aa082d3 0x30b2317c5a31495) (w 0xf6401c46338c9e 0x198e3888db28073 0x36ea367c711195d 0x19143dd47938e22))))) (q (q (q (q (w 0xbce16282f28f77 0x6a239ac3db0e69 0x347c5d441a98ce6 0x1fde3888d688ce7) (w 0xa6a1cbc719072d 0x344a1429b896a 0xc36105830c801b 0x1ac23d5c3030f55)) (q (w 0x1c4421246b18606 0x204e3888dfe884b 0x2b3a0f0c8f303c1 0xa7417548458c8e) (w 0x9d60f98274853b 0x17420d7c29d035d 0x41c1b0429d80de 0xd86213870c85d7))) (q (q (w 0x378a213c32f0a2d 0x13f427245178826 0x17462778cd889cb 0x1da386c11f069d) (w 0x2840cd40778146 0x250e6d489de9147 0xaba4b2c2eb0edd 0x278e365832d1882)) (q (w 0x377a4fdc3a115c9 0x28cc3b74a0583ea 0x292e36b8a1e9467 0x2802538c6491961) (w 0x151463e4a9f8592 0x1b5c5054aa19522 0x2b3e18187d6958b 0xc74050804d01a9)))) (q (q (q (w 0x2034697826d00a2 0x1b2c3008de706ae 0xba43e0829a901b 0x188460a816501be) (w 0x12cc22b84ad1b9e 0x29044b98437096a 0x2c320b2c847101a 0x115e193811f0226)) (q (w 0x286a25ac1fd1ae5 0x1fa44f38aeb0a9a 0x1fa42a689e68f83 0x2b465a58146901b) (w 0x2b5e2c0858f197d 0x2aba568c06f15a1 0x1bc5134aaf84c6 0x1f6e3ed8962944f))) (q (q (w 0x215637a885510d1 0x341a56fc1f11949 0x16143ed4ae5899e 0x2c4e0ea84ce8fb7) (w 0x1ee2188c31d0621 0x2d446689931a42 0x233636e802712ba 0x2d2060c5330181)) (q (w 0x14ce06089670fb6 0x16b624384910b59 0xe2417f869d0d01 0x15c62b889748d03) (w 0x2d3428f87a50485 0x201434a87070796 0xe2432a8a551486 0x2ce4413882506f6))))))) (q (q (q (q (q (q (w 0x7c44b684cb189a 0x9c4ae80c112ce 0x90e05a89630dba 0x25a21c4c8270ba1) (w 0x2d3428f86f1109a 0x258c2998a55146e 0x188234ec0b50a7e 0x1f6e3458c41174e)) (q (w 0xb5c5d3802f10c1 0x19f443586f506ea 0x25a45a68b25153a 0xc7405080df0fb6) (w 0x220c111887d03ee 0x2b7c27384f30caa 0x243c466869d104e 0x258c36e802712ba))) (q (q (w 0x172447785b7016a 0x1c8c29f85330486 0x3044b38961114e 0x1a74413424392ea) (w 0x3044b381f10996 0x258c36e802712ba 0x14e2013c0b50a7e 0x259c01385b70fb2)) (q (w 0x1c8c36486cb0182 0x15c445389610486 0x2d63ab8388804f 0x2e32013c0270add) (w 0x25d2060c4e9087e 0x15243914027804e 0x2845eb4027804e 0x9e01384b88487)))) (q (q (q (w 0x28521c4c0310489 0x4dc20d443f8b1a 0x2e6402f8147028a 0x17443b28c6d090a) (w 0x353a25cc1d918d2 0x142464b45338e22 0x1374662456f864a 0x1a765398c368ae3)) (q (w 0x9a364cd3b1455 0xe9c01347239022 0x1f6e2c389d68fb3 0x20462ef85dd06b9) (w 0x1fca412cdc913b9 0x204441247f38b36 0x64c5f748118146 0x206c3748aad0662))) (q (q (w 0x2e405b835d055e 0x28c050892b0176 0x7dc0e488110136 0xb940d441939022) (w 0x28469781928663 0xf745a041939256 0x141c34684ba86bb 0x5f4011809887bb)) (q (w 0xc9c6054023857e 0x5f64b885f68133 0x19ca15fc55b138d 0x12ee38b8afd0292) (w 0x1b7454b86d9057d 0xe1e4798386857f 0x24ec43280011291 0x1c5c4dc855d0a62))))) (q (q (q (q (w 0x19a454c4811915e 0xe1e1c38026904b 0x2ac44f782ed1a61 0x10141b282f308ea) (w 0x1c5c1908a450806 0x7bc44442ed8cd2 0xdb223aca510c32 0xf0c19984750b82)) (q (w 0x684632436d8fd6 0x18664b885f088eb 0x21364e488d70b0a 0x2352430cb6518c9) (w 0x213443088f70272 0xdb423a8c911902 0xb4c3f586b90d2a 0x142469d83a90756))) (q (q (w 0x10141ba82f309ce 0x1c5c2a886690806 0x41c0dd41398a92 0x17040f787c28377) (w 0x6ec4e4888911aa 0xbcc0dd89d885e7 0xdd41cd83990fd6 0x18e419283d507fe)) (q (w 0x152438b85510272 0x271a09cc38711e6 0x26cc1ed88f50f8a 0x2cb43ce88d3138a) (w 0x373a179c91b0e2e 0xbcc1c3436d8d52 0x1b5c4de41398272 0x22bc2a48adc85e7)))) (q (q (q (w 0x4e615f81390737 0xca21d5c6dd0aad 0x8bc59688d91b02 0x27ac49389cb129e) (w 0x135c2a8855513ea 0xeac17687171b5e 0xca2176c3870272 0x1ae21ffc949045e)) (q (w 0x19ac32e86c11b1e 0x19f439e83ff0642 0x26d46148be3101e 0x27144dd88d31856) (w 0x135c5968b430a9e 0xbb448d89b90156 0xccc38b81390756 0x36144db4139870e))) (q (q (w 0xbb638b853f0ffa 0xe1e17683c11369 0x21943b78db71375 0x82c4dc88871b56) (w 0x41c1c388d3041e 0x252438b82ed136a 0x1d82176c1391276 0xd621c3c1071bda)) (q (w 0x2c6c15882531a76 0x183c4208ccd0d0a 0x107c39d88350e4a 0x2e0430887b51716) (w 0x41c1c38133026e 0x36a44db4387845e 0x28cc6d543ab8a7e 0xe1c47a8dad110e)))))) (q (q (q (q (q (w 0x8bc1d589b5020e 0x26e44dd863b137a 0x2ac26b8bb91846 0x24ec4a482ed138a) (w 0x4e40e6891b1322 0x277a09cc8250e2e 0x353435c42ed8dae 0x4e41cd43878d82)) (q (w 0x1ff46c24139857e 0x20421cdc717104a 0x23ac4db85450a7e 0x1c5c09c80270736) (w 0x1ecc1944139857e 0xca62e48b30857f 0x7021cdca5510fd 0xd521d5c1c509c2))) (q (q (w 0x195c56a43ff8de6 0x11d636988dc880b 0x237a210c6d50841 0x41c3d845578a86) (w 0x197636a88d68c23 0xd62334cafd004d 0x1b4c42746a9809a 0x18e43488e3e8de7)) (q (w 0x121c1ea8d3b07b2 0x155e2ab87488f63 0xf6c6ed831b07f5 0xab41d3869c8f67) (w 0x60471d42ad8e22 0x1b142ba83710a5e 0xcbc61d4181833a 0x13d44218682833b)))) (q (q (q (w 0x1f044604371893e 0x127e120870c874f 0x13d62c2858d11a9 0x42bac54b1185) (w 0x2b5446f8d4112b6 0x28ac4a080390daa 0x1b442ab874913ee 0x195c3d8469d804e)) (q (w 0x85a280c5010a52 0x13e428485bd0a82 0xf6c3ce84050d82 0x1b941ea86390a02) (w 0x1c142d486d50dfe 0x10163888d3b0d1e 0x93c0078d4b15a9 0x251c3ce819105ae))) (q (q (w 0x1de437f86e5080a 0xf5431c850107b2 0x1c4469d868f0e0a 0x29540838520880b) (w 0xccc2ab840489f3 0x85a202c7490d3a 0x22c238863518ee 0xe1c2848aaf04c6)) (q (w 0x1014336899b084a 0x155c69d86390d1e 0xf6c1ea87110e92 0xf6445d8c2507b2) (w 0xff418d882a8117 0xe1e0458ad50e22 0x9a4202c6cb06b5 0x1d2456a865708fe))))) (q (q (q (q (w 0x22ec1c38c250116 0xcf619e877a8117 0x135453a84e91bb9 0x28d21c3c1f11c8e) (w 0x31841c3842586ee 0x1f4c4178d010ba2 0x1dbc3ba8777151a 0x1bc0f88107028e)) (q (w 0x391c68c8e16870f 0x275c29f8a7c88e3 0xe1e50989ad070e 0x287a26ac5490fd5) (w 0x9c26a89c5070e 0x2fea1c3c9590026 0x23041c384d593c6 0x194423f8a31101a))) (q (q (w 0x363426a43878c02 0x194423f89310d5a 0x9ac1ac44d58c02 0xcbc14c82e90786) (w 0x9ae1148013004e 0x9ac1aa83c30531 0x1a9c30f86210452 0x7c43288601100a)) (q (w 0x9ae4708013004e 0x22c214cc55315b1 0xc0414c85019126 0x241c10f88e68533) (w 0x209c25985c30db2 0x104c01d8c5f086e 0x187c3108c511202 0x20142ad88e10d4e)))) (q (q (q (w 0xf0428d86010ca2 0xe142c28ab501e2 0x87e56c8013004e 0x31444808ba70bf5) (w 0x22f2294c6010c42 0x1a2c344887d0bba 0x9d443c81f70a52 0x1524111889f115e)) (q (w 0x230c44e88b31266 0x23cc1b6869f114a 0x2ad407883c10a36 0x87c01383850b0a) (w 0x135413580130532 0xe1c3288601100a 0x348c0b288f886db 0x253413a89331116))) (q (q (w 0x153454b89e911ae 0xf0410f836d0ab6 0x23cc14c851b0b0a 0x179436e84d504d6) (w 0xe143008651100a 0x22040098027070e 0x2494710881882cb 0x14544d7421f8026)) (q (w 0x180411182e9065e 0x122c33d88670ca2 0x196c01d8437054e 0x2384353861f0c42) (w 0x18044c78651100a 0x87e26b821f0026 0x263c135c53f10cd 0x180440284d5043e)))))))) (q (q (q (q (q (q (q (w 0x87e26b81650ca2 0x87c14cc54910cd 0x5960b284d7131e 0x27d210fc433001d) (w 0x35d44ed42e99542 0xe1e2a7853f06db 0xcfc68d854d1381 0xe143bd886d0e7a)) (q (w 0x9c4c089f71396 0x1b6471988c28867 0x2c443db8775002e 0xaa44f440179736) (w 0xcf200bc0171166 0xe1400b88f71a2a 0x18ca00bcbd9004e 0xbc435a85f916fa))) (q (q (w 0xf044678d2b02be 0xaa60d0802712fa 0x71c00784dd0c65 0x1ba407641c78b2e) (w 0x17e40e383510b6a 0x3b600986010bfa 0x9c1c28d210679 0xcf60fd82f0838f)) (q (w 0x252c4da806f183d 0xcf40e388d51162 0x5c69782a901da 0x10cc2aa85590a8a) (w 0x8a461c8037055e 0x186c33e868b0442 0x9c42583451482 0x194423f84d70026)))) (q (q (q (w 0xe1c44082e90c02 0x276c5488d74802f 0x1a2c17840379522 0x2c82076c6210f2a) (w 0x313c01d82c3174e 0x51c44681cd01da 0x1bc3e6876f13a2 0x346c4dc897316ee)) (q (w 0x15341118549116a 0x23645948579006e 0x26044e583850782 0x5c2098a91129e) (w 0x4c0138651070e 0x2204174860109ae 0x135414a401782ca 0x1ce450c4017802e))) (q (q (w 0x369465c87ec806f 0x300a076c06d03e6 0xb244bd4165864e 0x2faa0e3c98312fa) (w 0x16145a6429587b2 0x236a154c7b7153a 0x2b82161c8d30592 0x9a19ec5c914c2)) (q (w 0xf1c4f843458002 0x5d40ca435186ee 0xe1e2a489b882eb 0x153445a44338592) (w 0x14fc4e544338866 0x10ce00b89eb0866 0x13560838a6d13a1 0x1692219c43306d9))))) (q (q (q (q (w 0x23ec4468753001a 0x1f343b78b7b1b2a 0x249c45a8d1b1982 0x272c2a683870666) (w 0x98c32a853f17ea 0x249417489f7070a 0x36219894f06da 0x253c006893b1301)) (q (w 0x78c529400d8866 0xdd445a88d91396 0x2c2408f81230252 0x272c0f18a8686db) (w 0x45408c88b511b2 0xf0c1b6885f0226 0xc9c5158c191806 0x308c38b88031302))) (q (q (w 0x195400680270dc6 0xb0e161889c801b 0x230a0e3c1c71151 0x25121b6c9c70592) (w 0x2a4400641c7838e 0xe1e0eb8e0a801b 0x10ce43488331655 0x1b644a6890b13b9)) (q (w 0x161437a886d0e7a 0x17245134529870a 0x127425182bc8b2f 0x7c40b784711c8e) (w 0x16ac4e944a380de 0x24543b745a58b3a 0x8fc39045b5870a 0x1bc3248b750b7b)))) (q (q (q (w 0x10ce21986f48bf3 0x3412154c2a91215 0x113c31b45fb951a 0x1c5c13545fd8d3e) (w 0x14c42ae426b8ffa 0x9ac0e380270002 0x1c5c00685e5002e 0x9bc22d813f0ffa)) (q (w 0x342f2855c838f 0x1ab4508840c8c37 0x19544028a5b0446 0x19465fa87fd001a) (w 0x194632886cb17f5 0x25141fc826b0c36 0x1c5c489845b038e 0x25ea0e3c13f0ffa))) (q (q (w 0x1ff438b81c70532 0x1b642a6897e838f 0x1ff438b81c71152 0x8942948026838f) (w 0x340e38017064e 0x9ae5ad8c18844b 0x9ac01383850865 0x343fe87170b0a)) (q (w 0x98c4a684191806 0x8940e383570a9a 0x15344ee89b70a9a 0x146c30d4225802e) (w 0xa665ae834484d7 0xaa601383850551 0xc9c60188710f59 0x161400b82990552)))))) (q (q (q (q (q (w 0x216446542a9801a 0x2f441ba838b0692 0x2e540f883271806 0x1ff438b82a9114a) (w 0xaa60068585038e 0xd2613188f30ca1 0xaa44a88299116d 0x71c112826b0692)) (q (w 0x2522154c017001a 0xd2415488af0532 0x3400b822504d6 0x14fc4da4225838e) (w 0x17e2135c225136e 0x1dbc3c887e5121a 0x1f4425142a9845e 0x1e5c39d8b3f14ba))) (q (q (w 0x341457385b50bf2 0x40c1548a8d1062 0x19241178b9d01ea 0xd261c2806f03e2) (w 0x9c1a4853f1399 0x1fc400b86290002 0xfe600681c7044a 0x8941fc853f1295)) (q (w 0xfe429f850087f3 0xd121fcc26b044a 0x2774459894d0692 0x3400b862907f2) (w 0x9ae13587f1038e 0x19421a4c9231a49 0x98c1a4853f123e 0x154c4494349844a)))) (q (q (q (w 0x896112834904d6 0x9c164853f13ad 0x230400b8a010002 0x1c244e289e70a9a) (w 0x1942000c00d0ffa 0x279c000895904c6 0x1ff43848225127a 0xa6445940018db2)) (q (w 0x8962e087331392 0x5c4798d250a06 0x15443f581c7001a 0x9ae3fe87090002) (w 0x16c446a81231879 0x8940788d3703e2 0x23cc6928c191806 0xc9c0e38717001a))) (q (q (w 0x15243f5855b04d6 0x42a887fd0e12 0x2a5c4594225802e 0x2acc5ae86d90dba) (w 0x1c2400685490fd6 0x422d81c70ffa 0x42a88225004e 0x9c6a0895a8003)) (q (w 0x3400b8b5d0532 0x1c5c000898f091a 0x20fa0e3c5310ffa 0x30646388c030226) (w 0x256c6658027064e 0x170c4838d251bb6 0x203c52a873d104e 0x27a44e38bbf169a))))) (q (q (q (q (w 0x154c2a6855b1126 0x280c006848d1282 0x1c5c000898f002e 0x338466842258ffa) (w 0x1ddc4358a19053e 0x2a7409a813b0faa 0x3c443f8bc3101e 0x7c45158c190786)) (q (w 0xa645ae80270b0a 0x5c2468a171362 0x230c38b898f001a 0x4d63fe8001044a) (w 0x14b429585270b9d 0x53c1998aff02ca 0x4ee000813513b2 0xbec15485fb0541))) (q (q (w 0x31141f98ac718ce 0xd8c53185b502de 0x4ec0138385045e 0x271c4f4806f0c92) (w 0x4d44ec85510a7e 0x280c2468a170c52 0x89446181f1002e 0x1ff438b8001131e)) (q (w 0x14fc655400d801a 0x256c4a089d90aa2 0x349200bc001001a 0x344ad8017038e) (w 0x44a082251186 0x36a443f87e88003 0x5e66787e4801b 0xcf209ac1fd10dd)))) (q (q (q (w 0x7ac5ac413b83be 0x35c16380ac82cb 0x13142f940ad81ba 0x5be34d8a5081af) (w 0x25ea0e3c377166d 0x7e422542258272 0xe3c55e816c84d7 0xa6600085b282db)) (q (w 0x2612150c1e31a39 0xb1e00082a98dae 0xcf66d488630fd1 0xd2628985dd1bd1) (w 0x256a1b1c3a5004d 0xe9600089530dae 0xfe610583251761 0x255a219cb03004d))) (q (q (w 0x2e5a1d2c3a5115a 0x24dc0df444b8cae 0x26c3a683190862 0x9a0dec1f7037a) (w 0x16146394127824e 0x47608e8026837f 0x9a251ca2b004d 0x15f459c432b8656)) (q (w 0x149e38887c6898b 0x14a60f180ff0565 0x14ae051874b0741 0x164458387830311) (w 0x90612080268ab7 0x9a11ac235004d 0xd2c0134347868e 0x16ce51480268697))))))) (q (q (q (q (q (q (w 0x9a1d1c3a3004d 0xd3401341218242 0xd3e1a78026869b 0x4c2091c123004d) (w 0x45401341318666 0x44e0898026822b 0x9a08cc119004d 0x4a4013411f823e)) (q (w 0x8ee11d80268253 0xefa193c327004d 0xccc1db43bf8666 0x8f611e8026876f) (w 0x93a124c3330491 0xccc128424f8666 0x92e199824a84a3 0x9a1d9c3b3004d))) (q (q (w 0x2e1401343b18762 0x170658780268b6b 0x9a1cec39d004d 0x2fc401345c395fe) (w 0xe7e1cf80268b9f 0x9a2fccc19004d 0xccc61545fb981e 0x194662b80268c37)) (q (w 0x9a32acc47004d 0x2a24013465b8f5e 0x1a9e5e280268cf7 0x9a1c9c393004d) (w 0x2e2401346ad933a 0x1b164d080268d6b 0x9a12cc259004d 0x304c013437386e6)))) (q (q (q (w 0x1c363f380268dff 0x9a399ca8b004d 0xccc68d46738ce6 0x1d4e1998d208e73) (w 0x9a3bccd37004d 0x29e4013479596fe 0x1ebe69680268f5b 0x9a3d8cd0d004d)) (q (w 0x35c401343af875e 0x1f4671b80268f8f 0x9a3f3c33315e9 0x1c2c01342ab8556) (w 0xe5e1cb80268e17 0x1523fec3331481 0xccc17840558666 0x200e53d802685e3))) (q (q (w 0x9a220c3330881 0xe401340138026 0x4ae199812a8073 0x9a199cc87004d) (w 0x264013445788ae 0x20165ad80268133 0x9a24fc49f004d 0x1b2401342ad855a)) (q (w 0x9e25d80268d93 0x273a010c0210a45 0x345a25dc9d50002 0x8ac19f480d8236) (w 0x20460e78dfa8457 0x270a0b8c56d02e1 0x1f644c5456d8eb6 0x12be25789168eb7))))) (q (q (q (q (w 0x1bdc306456b8ad6 0x240c1c388be8c1b 0x7ec28246f7943a 0x1fa66d487e8904b) (w 0x238a415c65d11c5 0x20ce2bc85910e66 0x128a421c01315d9 0x1c2a425c9390072)) (q (w 0x4b2385c9571272 0x192403780cd819a 0x4b41148346825b 0xccc1298cfb0746) (w 0x1c2c42589ff064e 0x34e2e480d2825b 0x286c05583bd13e5 0x16441414347943a))) (q (q (w 0x27cc10987b08507 0x287449c83470506 0x8a402c80cc8507 0x82408e87c7029a) (w 0x24e42fd828311c6 0x192445f833304a6 0x30c5a340cd93fe 0x151c23585ad09ce)) (q (w 0x53402c804d011a 0x17ec22d82090e66 0x196c1938cfb0666 0xd1e0e987c88507) (w 0x238c1a3854713e5 0x2c2c3f288270506 0x1e541d38c831066 0x192406680f10cb6)))) (q (q (q (w 0x10640d0851b04de 0x33ec24f884b13fe 0x287449c85fb0e46 0x4b445f8a8513ca) (w 0x44c3ca40cd864e 0x255c53b82351356 0x33ec391849f019a 0x24e409688bf0bf6)) (q (w 0x12bc5a340cd864e 0x2d1a061c2a30186 0x113c29c84d309c2 0x674050819f0186) (w 0x26ac28a814b011a 0x30c653814c8187 0x287419488e30752 0x9b40d0854713e6))) (q (q (w 0xcbc67d82a317ea 0x116c67d831b1356 0xf9a061c9ab065e 0xcbc50e80c317f6) (w 0x5241b340c39356 0x1f1450d852702e2 0x27cc061820911c6 0x33ec1538a1d0a8e)) (q (w 0x30e0d089ab065e 0x161c27985c90c31 0x225c0e6812d943a 0x27cc10488e30422) (w 0x4b444b41718426 0x74c098814d00e6 0x4b6008851b02ee 0x18942f88a5713fd)))))) (q (q (q (q (q (w 0x65421b857905aa 0x34cc3ef84410332 0x225c29c84f303ba 0x146c0a58073009e) (w 0x172400881a108b6 0x27fa039c54713e6 0x286c3818b230d26 0x209c2bc858514aa)) (q (w 0x17240ee8c6b18de 0x34cc2b5819a8263 0x37c1fb80530a72 0x225c62480a101aa) (w 0x1cc0a680f10262 0x34ec36386cb0752 0x1bec554835906ae 0x151c4f980110342))) (q (q (w 0x3262039c9390186 0x65615388971892 0x16140ccc79d1435 0x31ac4138a550a42) (w 0x5341a180f1032a 0x1cc028804d04ce 0x4b447189390b92 0x30c0b8854713e6)) (q (w 0x231c44b4073943a 0x3c41438131059a 0x2d040f08aa5143a 0x344c363832d0686) (w 0x17841308d6b125a 0x4b4471807314ee 0x440b8854713e6 0x1ce0d089390186)))) (q (q (q (w 0xa9c1d48175033d 0x286c2c28c888187 0xd645658375075a 0x7740618d3b0686) (w 0x211c0a688970056 0x2c49c81a1194e 0x1f1450e402b8012 0x28743e281988187)) (q (w 0x151c4f9802b11c6 0x27940b880731272 0x31a46fa402b950a 0x1f9441383f101fa) (w 0x1222039c1df0f9a 0x1d5207ec11b0222 0xaf424e412d8002 0x277c00082f48263))) (q (q (w 0x417641718dae 0x2ffa0cac9e502eb 0x5e2798419002e 0x27a20b8c17113d1) (w 0x8141cb4199832a 0x7761c78b76833b 0x237a0f0c6f31355 0x14f44cb42058a7a)) (q (w 0x2022102c551040a 0xae43bd421389e6 0x1d12141c38507e6 0x1e3c00142b98b4e) (w 0x28d41d942d58dbe 0x41c6ca431b86ea 0xe5e1c28cc08653 0xd321dec107176d))))) (q (q (q (q (w 0x43411943f79706 0x11ac25f87ba8467 0x1c3c1d987048883 0x127e3778524893b) (w 0x20da257c5d3122d 0x12fe4d384190c7a 0x18ec3248ca90749 0x19439584708ad7)) (q (w 0x6f609281bc8b5b 0x22e22e9ce4d0be9 0x186600085e18dae 0x1822377c7af0749) (w 0x2b3a379c6570a12 0x18f42bb46fb80da 0x13d43ed88e48aef 0x1c2e6d489e889eb))) (q (q (w 0x148a1cbc39710a5 0x1cf454e886d0f7e 0xe1408383390f6e 0x198438489288e67) (w 0x124625477b8d0e 0x1e6402e85ac8f1f 0xe9202ec7d50eee 0x12442d747af924a)) (q (w 0x12c23345af890e 0x1714187404b80c2 0xa4614883a4861f 0x5c42a68c8b13e5) (w 0x27ca3dfc1710a8e 0xc841d247c58da2 0x8f611e83a48643 0xcae089832b0695)))) (q (q (q (w 0x202a3e4c64b0d39 0x44c5a687950ae6 0x1b4441f89d91406 0xebc27a45738f92) (w 0x1a740a585730af2 0x173c3e8808d0422 0x34ec1ec80390746 0xe9447983270946)) (q (w 0x134199408d8dda 0x5c42a5808d075f 0x116c34e408d8f7e 0x44c08f883e8ae7) (w 0x1e566018ad48b9f 0x1b442e747d1864e 0x15043ae45cf8fa2 0x13cc03686748fa3))) (q (q (w 0x1b442c2889b12be 0x53401c82110e92 0x1f443e488f30946 0x5c404685730b9e) (w 0x19ea01cc3a50f7e 0x17b43ce87d90292 0x2b5201cc0390f82 0x23601c8aa30cb2)) (q (w 0x23411082350d91 0x34e456a408d8072 0x234041807911d2 0x33448140398072) (w 0x5e3248016811b 0x23401c81a10ca1 0x15044ea854b1386 0x5c42a6803902e2))))))))) (q (q (q (q (q (q (q (q (w 0x9c046ca850073 0x2f92066c34f0442 0xc9c6a88723052a 0x354401380cd0072) (w 0x33636d8038804f 0x23203cc0790749 0x1a9c47f41718ab2 0x29544138591068e)) (q (w 0x1f044e780f1067a 0x237429881211286 0x27b401c8027023a 0x23400080cd02e2) (w 0x3340468001141a 0xe633583a4804f 0x31e2046c3c1004d 0x33647989550002))) (q (q (w 0x3320b8c0011abd 0x15340cc408d811a 0x23636e808d019b 0x1b7404687e90199) (w 0xe92046c5531126 0x1a8422540cd851a 0xf1c17f87a48423 0x391c3f083ed07e6)) (q (w 0x149c69d83fe851b 0xcf608087b8852b 0xd1e2c681e515f5 0x7460f181d1113d) (w 0x3a60e880e91139 0x2b6c47d81d71169 0x217c0f5801a83a3 0x37846e688b48037)))) (q (q (q (w 0x154e08e85f887ff 0x15ce44586d5112d 0x10842168d591435 0x3c4090882b025e) (w 0x151c1d7814d0ab2 0x4be0e683271806 0x151c4d586d51009 0x5342ac811f0226)) (q (w 0xebc0a585f8875f 0x4be1f281cd025e 0x4bc08e83e50bf1 0x22340f388d8825f) (w 0xbc2fd87c71c9e 0x73408f814d00fa 0x27b20f3c12f11e6 0x6c60183af8dae))) (q (q (w 0x27dc2a986730226 0x79c09783e5064e 0xc9c60184748843 0x15345324475823a) (w 0x239c00d847511c6 0x79c097811d0226 0x1b44473401b83d6 0x108400d8672825f)) (q (w 0x32140eb89050037 0x16cc69784a283cf 0x13470c44219246 0x2843d6884908eb) (w 0xd5c2fd8d2f073a 0x1b5449184210946 0x7342b9850b064e 0x24140f681e70dba))))) (q (q (q (q (w 0x1e5420744218036 0x34bc2d98b0d0a72 0x176432a88f30946 0x79e19381e70842) (w 0x108643c81f11119 0x154e0f681f31169 0x21442acc31d1349 0x156442f4573864e)) (q (w 0x16cc050857303e2 0x195447984a31a5e 0x10840e881cd064e 0x156600d81e70aa6) (w 0x156448281f11919 0x306a0f3c01b03ce 0x28442f85b50dd6 0xf7c0918115073a))) (q (q (w 0x19cc1ab85fb1a5e 0xf7e19389270946 0x326c60d8c830b69 0x1de41ce86ad0142) (w 0xd5c2fd8d2f0246 0x7c447984a30ce6 0x5dc0e6832707be 0x6c2a9842103a2)) (q (w 0x240c0eb88be83a3 0x23b42aa888687bf 0x22242da888f0452 0x3c4093839d0d5a) (w 0x224447985fb1a5e 0x225c00084a30ce6 0x7440f381ed0fba 0x155459188ae83db)))) (q (q (q (w 0x18fc13d879114aa 0x1ab41148303116e 0x98469785b5074a 0x227c129839d0a02) (w 0x17ec07881270ef2 0x19cc0ed88b906ae 0x22fc43c80010946 0x6c19381ed11e6)) (q (w 0x49e0e881e702ee 0x1c5406e88651905 0x14413085b50a16 0x48c3bc839d009a) (w 0x22fc33983570bf6 0x6c0e6832711e6 0x49c0e881e702ee 0xe4c4108474809b))) (q (q (w 0x1c546ae886504da 0x17ec1ce85b50a16 0xc9c00088f306ae 0x49c0e881cd07ca) (w 0x17540518e1883db 0x90c697887d0d52 0x9ee2858939016e 0xe742d987ad1355)) (q (w 0x9ec25183e11a5e 0x75c0f689031272 0x79c0e88127009a 0x78c45f404d839a) (w 0x176432e412791c6 0x2dc0088c630386 0x122c60080ac8023 0x2dc00483270022)))))) (q (q (q (q (q (w 0x7340f182a10a16 0x6c02680e907fe 0x3082008c01b120a 0x4409386730a9e) (w 0x128c00d804d07fe 0x1340f1812e8023 0x9b2056c01b120a 0xc9c1ab85fb1aba)) (q (w 0x49c00883ff0002 0x4600d804d015a 0x127200dc31d05ad 0x2642026c5a30d1e) (w 0x2f8438140ad8812 0x4be2d485a481d3 0x20fa0e1c66514b1 0x442781d18dae))) (q (q (w 0x79e479840a83c7 0x21220f6c0011aa9 0x7b442442a18db6 0x24bc000810883db) (w 0x37ba0e8c1d1107e 0x37b46d5439381fe 0x3fc2cc852e87ff 0x117c2fa440981e2)) (q (w 0x212429f8a388817 0x152408444219ab6 0x117e33683a48213 0x20fc41d8109015d) (w 0x1254244848f1b7a 0x1064175410983a2 0x23a42a6891685d7 0x122441d8495015e)))) (q (q (q (w 0x1eba23ac1d1091e 0x125447489170592 0x74424784891076 0x214421088230212) (w 0x70c3fe410988ea 0x70c084881a8387 0x79c20888e9122e 0x123c244883b092a)) (q (w 0xd1442f410983a2 0x153442887e90a8a 0x12540578925074a 0x4240e8848f0912) (w 0x1ba41a440af9076 0x70e11386628213 0x15ba0e8c207108d 0x7dc03b42278402))) (q (q (w 0xd2630587e880ef 0xfe2210c4870e51 0x1f440643f98a0e 0xb6e32482da80fb) (w 0x1fa223ac20b0c39 0xc9c6dc448b8b62 0x14060ff87b2893b 0x61a1a1c8f30685)) (q (w 0x161456b41878ce2 0x110632284408a9f 0x8201bc1f1006d 0x6040cf4021820a) (w 0x3b618180ec8303 0xe92189c3130749 0xc5c1d24315862a 0x8de11b83a4862f))))) (q (q (q (q (w 0xe9211ac2350749 0xc7c1d243098612 0x154e33383a4863f 0xe922acc6650749) (w 0x19641d2456f8ca6 0x166632f83a48ae7 0xe92191c3230749 0x21c1d2430b8616)) (q (w 0x20e04183a4810f 0xe9203fc07f0749 0x1ec1d2407580ea 0x8ee11d83a480f7) (w 0xe9212ec25d0749 0x9941d2425f84be 0x98e13183a484cb 0xe9211cc2390749))) (q (q (w 0x9841d24085810a 0xa2614483a484c3 0xe92143c2870749 0xa2c1d2428f851e) (w 0x9b6137826c8517 0x922126c26f0499 0x9bc127424984de 0x92e137824a849f)) (q (w 0x23a048c26f0121 0x2bc51c408f84de 0x213c3308a92815f 0x2bc3438d0b0c3e) (w 0x2be41d81e70822 0x782137c57d187d 0x14e20f0c6610c9e 0x103c2068c4d0b6e)))) (q (q (q (w 0x208a1d2c0af03e2 0x20b41d2840d8a7e 0x19f42a68a9910a2 0x26ac2a2861f0e82) (w 0x12240f3841111d2 0x7860f0848f092a 0x187c31182cf0491 0xe96190828e859f)) (q (w 0xcfa207c2630c69 0x1892244caf915e6 0x28dc244822915de 0x123e0308cd08913) (w 0xa8224ac8bb03c1 0x26ac000884f0a9a 0x152440f42a191d2 0xa8442882c91526))) (q (q (w 0x2a4c33082ce8b4b 0x10440f385a51036 0x424a89aa8b4b 0x184436f4495909e) (w 0x26ac2d8c22f0c8e 0x21442d2884f0002 0x125440d45cf8542 0x188a24ac5a50b9e)) (q (w 0x79c2ac81e10442 0x33020f0c4950822 0x41c20c8577093e 0x11aa0f3c83114aa) (w 0x20d402c857718ba 0x8a440582218522 0x79c25f89a70fca 0x4e438b863d0832))))))) (q (q (q (q (q (q (w 0x2d742c2882d0642 0xa844288107015e 0x2be000884f0072 0x206c057854510bd) (w 0x23a44d5849503c2 0x11c0bd40af881a 0x1cfc16d8a711a0a 0x38a20bdc06f045e)) (q (w 0x786140827d056a 0xd641fd825d1681 0xc940f3c3db11e6 0x2be0578a388543) (w 0x2bc4248a4d03da 0x78e0f189aa815f 0x7946fd41ed91d2 0x10361068c16856b))) (q (q (w 0x104613185730515 0x8e4145446b8646 0x2fd40f6428b862e 0x125224fc02f092b) (w 0x8dc69d44958106 0x37a2d2c0cd06a6 0x27604e831500fe 0xc6a2e7c5590d75)) (q (w 0x129c535431b8e7a 0xdd42c181890942 0x7c6d48c4a894f 0x1e0c0c280e70312) (w 0x104471858706ea 0xc6c6a98143028e 0x262a2eac777027e 0xb640638c2507d2)))) (q (q (q (w 0x283c1ba87a3012e 0x1d6a04bc01f1272 0xadc15d83e9067e 0x68c0a984a7012e) (w 0x1c7439587430baa 0x6240c2801f01ce 0x51c0a180410b0e 0x1e0c18d88e31aa6)) (q (w 0x4fc3ea87770e7a 0x2c7c51a401f86ea 0x25fc2a4897a812f 0xeb46e140c78272) (w 0x2344c241a38dca 0xaba046c0011172 0x34a215bc3170616 0x192420c80730eca))) (q (q (w 0xbdc48181df104e 0x2c6a039ca0f1272 0xaee3248b75091e 0x3c42bc857b00e5) (w 0x384444b810b11c6 0xe1450d8649045e 0x1e4415d82571412 0x283c07d83770702)) (q (w 0x2342039cda1021a 0x147c40588350d0a 0xe14324841900e6 0x368453788410702) (w 0x11e4277804280e7 0x106407287e300e6 0xaec12b87e50c92 0x3ec1bb83810f22))))) (q (q (q (q (w 0x12c6d0810d141e 0x106450783770576 0x368408680fb0c92 0x339a021c7e50f22) (w 0x8bc19b87b5106a 0x33a409f88ab0086 0x12e4fe8a728087 0x1ce2c884190c19)) (q (w 0x120a072c5d7095d 0x31843b081370266 0x2b8429e89d50466 0x1ddc3c3873d14ba) (w 0x283c43b88750faa 0xe041bb83cd1352 0x14ba086c713005a 0x8ce2868431024a))) (q (q (w 0x95e243837913aa 0xaee344842f0c4d 0x92206dc30d01b5 0x9841ac40338066) (w 0xc3607a833a85ef 0xa42077c16301dd 0xcb42d241638646 0xc4c1848251055e)) (q (w 0x1664131828f019a 0xa3c19682b684a3 0x8ec1a7431b86ae 0x98c24a4337823e) (w 0xd5c226828e867f 0x97415743e986b2 0x57c05e81e2885f 0x2f60e281c902ba)))) (q (q (q (w 0x1dea226c6d713ed 0xcec4fa83750452 0x170a19dc9e10672 0x15cc1474483847a) (w 0xdf419c448784c6 0x12561318784891f 0x129e131856f15a5 0xe52257cd5911b1)) (q (w 0xfa4066439580ea 0xd4c1628288819b 0x58e03f8162858b 0x14e21a9c4d10bfd) (w 0xfa61a984ff1c62 0xe8c391825d0939 0x42c2c38b608747 0x29cc0e1850e893b))) (q (q (w 0x6ac32786871b7e 0x146c24e8a031506 0xd601a8180893b 0x35820c0c4d30a71) (w 0x7b2297c57304be 0x3e00780150032 0x86a00ac59f0b2a 0xadc30f8b69100e)) (q (w 0x29cc3c683690d86 0x662ac868711e6 0x18dc35c8b9f0d7d 0x15cc12f86a10616) (w 0xda601d8248856f 0x55401287310955 0x2302012c1850312 0x14120aac9d7153e)))))) (q (q (q (q (q (w 0x83c20044ab841e 0x8e43458816841f 0x28418a82d68803 0x8e431045058472) (w 0x20c05745958d26 0x8d42da407980f2 0x2be08985f88107 0x20a2ccc2610665)) (q (w 0x104c62f40838762 0x167e05d800e8763 0x297442e87770971 0x55c3cf44b990b6) (w 0x31b409b898700e2 0xacc21289090042 0x1a4c2824021820e 0x55e1c5833c80e3))) (q (q (w 0x188420986cb07ed 0xc7c6b743f78c4e 0x260c676898c8a0b 0xcfc06645a592f6) (w 0x15bc300822304c6 0x1ec042883e819b 0x28418a80de80f7 0x97c147431583ee)) (q (w 0x15a12fc5730616 0x99622a826500ea 0xa3e33b8e011269 0x1d12177c2ef04d9) (w 0xcfe07e830b840e 0x1fba177c05105dd 0x15be63485d10eca 0x21522eaca551211)))) (q (q (q (w 0x2cb22ebc3850b0a 0x18420a45ed8412 0x6fc1c283ea80c3 0x77c2b7828e87d7) (w 0x2954484885b14ba 0x2eba147c6df10a6 0x2f5444c441586ea 0x21743bb8bcf0eca)) (q (w 0x216c52e81d904de 0x76442e806f1c12 0x1446035851084df 0x3c0f680a30729) (w 0x7221cac1f7037a 0x6d406c45ff8ae2 0x49418c41b5813a 0x1836186817a8c17))) (q (q (w 0x1d3214ec0650539 0x81c5e0461194be 0x2c5408189868c3b 0x1c9c3d383051b2a) (w 0x28dc1f982831a0e 0x214c1e487d50eee 0xe1436f893510ba 0x39c0ac428383ae)) (q (w 0x239a0acc1b30362 0x1cf44c789d9154e 0x34f44ec41b190ba 0x44408d883e8367) (w 0x46e1ed82f68223 0x98c18d8bf500f1 0x23cc56a80798ae6 0x167c06e431b9186))))) (q (q (q (q (w 0xc6e368831a8b3f 0x3c6528b05143d 0x102a310c4bd09d2 0x14842bd85230c56) (w 0x241c0fb8bc10c42 0x285c44d84b90646 0x214c52a89090a62 0x216c52e85d1020e)) (q (w 0x1d9c368806b00b2 0x167a205c6df020e 0x20522cfc1f71782 0x1d72310c711075a) (w 0x167a205c31b0816 0x102c3a446258646 0x1b440d985208817 0x2cec36f885314aa))) (q (q (w 0x102e3ae840b0636 0x2f042cf84ff001d 0x18d60438b050646 0x241c4c782a11135) (w 0x7640f881ef0da2 0xa8620581cd0636 0xfec18dc25d1849 0x319418f863f86b2)) (q (w 0x7a450f898f1136 0x239c1e081d303d6 0xa8436888f3039a 0xf6c31f41d38816) (w 0x74c3ae42a191e6 0x230c066897883a7 0x127c14440cd8c82 0x74c36880cc863f)))) (q (q (q (w 0x1a1c2ca8178819b 0x287c300847f0a1e 0x23cc31d864112f2 0x3340e98b5d0da2) (w 0xe94111831e819b 0x25e413186010642 0x1b4431d8641131e 0x3360e980cd063f)) (q (w 0xc7c3688d7911cd 0x3363ae81d3019a 0x74e43c82c9111d 0x158c26382e714e9) (w 0xcd41bb838108d2 0x13cc10985d101a2 0x18b46778e1100da 0xfca036c1f30606))) (q (q (w 0xf241e2847b1a32 0x1f5414781df0ade 0x1b7c42d8a5d10ba 0x63433c800e81a3) (w 0x2e443e81c10bbe 0x7dc1d083b507c2 0x2fca0c6c8f3160a 0x13fc05d82430bbe)) (q (w 0x394a05dc8f303ee 0x4d4088428f820e 0x16ac05185070616 0x2ec582818d001e) (w 0xb9c2eb8a1e85cf 0x344483828f1186 0x1e643ea806d1136 0x214c52a885d0eb2)))))))) (q (q (q (q (q (q (q (w 0x1b7c42d8a5d167e 0xa5a036c5310fe2 0x20fc0a68bf500b2 0x189c11182290222) (w 0x1804327868b048a 0xec45018ad51c36 0x82468484a919da 0x214c42e8799027e)) (q (w 0x1b44c781770dbe 0x34647980cd015a 0x226c310887f143d 0x41c25c8dab18ca) (w 0x1b44c780d11186 0x295442e8777015a 0x1fc406686df10a6 0xa34490406d8a62))) (q (q (w 0x1212068c5c50bd2 0x16ec27785eb051a 0x2d3c01980e88223 0x1c0c0cf86c312e6) (w 0x118c03084688067 0xc2c09a80fc80c3 0x67a074c0a30a0e 0x88c4b983a101fa)) (q (w 0x18043278d0b08fe 0x342a07ec8f30d1a 0x293c34380fd0436 0x16ac19f40fd8a1e) (w 0x2c140c9800f026a 0x3f447e80bb031a 0xf3c53a413591e6 0x1b44036419397b6)))) (q (q (q (w 0x634074800e80db 0x3a64798b050176 0x3a4104c5ab001d 0x1d22074cb050176) (w 0x12a424e406d80da 0x6c41e08aa7143e 0x1b7c42e873d11ce 0x33403686d111e6)) (q (w 0x3c0af83aa80db 0xeb458288a10a66 0x10ba0afc8f303f2 0xd541ac82b1065a) (w 0x295401087608363 0x209c3ea87770e7a 0x41c2fa835f105e 0x152c45f402183e2))) (q (q (w 0x1cf4159421b8a92 0x18d448142458faa 0x7340f981df112e 0x179409f855e83e7) (w 0x562146c7af0a36 0x95443b82df0f0e 0x56614986990326 0x294203cc8f300f1)) (q (w 0x64e2e284e90d2e 0x1ebc50e807907cd 0xa4e3638702851f 0x27fc343807102f1) (w 0xa3c45f407191e6 0x22fa146c7af051a 0x225a0f9c1f103e6 0xbe4147c0890b3e))))) (q (q (q (q (w 0x2ddc3e683f30ec6 0x15ec4908a750fc2 0x41c4d48a0f0b06 0xc546cb429781c6) (w 0x13b41318089112e 0x20bc36b85f51412 0xb7e47985c508be 0x4f413080e103d9)) (q (w 0x336c020835b0e5a 0x9140a387610526 0x10a416f8777003e 0xa5c25e89170d1a) (w 0xf2c4818b0501c6 0x14c41e183c7079a 0x41c50e89a9141e 0x1ebc0f9828d0436))) (q (q (w 0x1f8459b401f8af2 0x1a5452842979242 0xbe418286bb09da 0xb7c34687d507e2) (w 0x7cc58280e3122e 0x28742e284bd08be 0x13b4182875085bf 0xb7c48180210986)) (q (w 0x2cdc1c087370f52 0x26a450782970b8a 0x7c0e3845b143a 0x7cc146821b020e) (w 0xbf414742978f5e 0x10a2147c0e305f2 0x11dc0148a7f0d1a 0x4f407085230826)))) (q (q (q (w 0x11740a380590082 0xdc3e687cf14aa 0x2c14071828f1432 0x117c0f985310342) (w 0x112a014c8f3020e 0x28243a882630d2a 0x17240108159035e 0x1dfc3b580291206)) (q (w 0x15ec0bb85791242 0x28744d48a0f0b06 0x41c0f981c708b6 0x2c1414740218436) (w 0x225c038810d1206 0x2944383825509da 0xe8401085c50d36 0x86c00f829705b2))) (q (q (w 0x1ebc50e81f3051a 0x225a00fc8f30af2 0x8607180890c4a 0x323c48b844f0a71) (w 0xac46cb4029960a 0xb41f6890319b6 0x5ba01bc8f3141e 0xdc1c087e119b6)) (q (w 0x28242b9803784c6 0x17d441787d50dae 0x1714274881d1002 0x26a450787a10b26) (w 0xc8c05d839480e3 0x13cc23e4089888e 0x3864e188971c4e 0x1b9c35083e31b89)))))) (q (q (q (q (q (w 0x1a342838a210d76 0x15cc13185fd122e 0x240c01686d71412 0x16ec07083230112) (w 0xf9450e81f10ac2 0x4364ea8541117e 0x6a209ec6d71439 0xe041bb815985c2)) (q (w 0xf34016813b14a2 0xa40b7c9030b92 0x1264277813d1412 0x270c086807108f2) (w 0x7c428681770dda 0x275450e8541117e 0x338a038c579003e 0x64c1e58cdb0fc2))) (q (q (w 0x17d4417873d0faa 0x2822086c4e90b8a 0x20bc3ea810d006e 0x13a440e88010bea) (w 0x283c3d085930b8a 0x2c140b740379352 0x282413185fd122e 0x11e424c84ef027a)) (q (w 0x1c431d89c3143a 0x150445f81f10a7a 0x3712086c01f13aa 0xb45108dd71586) (w 0x23cc50e83e50342 0x15ac36189fa82df 0x111c6cb81ed0546 0x10844ff816f1206)))) (q (q (q (w 0x17f448b868d04ae 0x158409e8a0904c6 0x1c431d810d006e 0x1bb450e853d1386) (w 0x150445f81f102ee 0x1ebc479801f13aa 0x2cdc1e18354803f 0x98402b4037865e)) (q (w 0xe0c01b405780ea 0x27c02b81ed11c6 0x14dc070868d0a0e 0x240c0f585b7191e) (w 0x14c465080ff0e26 0xd6a01bc8e3143a 0x29241b782af04ba 0xf0c66d81cb0562))) (q (q (w 0x7ac1c18603166e 0x238c389890301fe 0x26a425e87ef0922 0x2fca02bc8f3141e) (w 0x23cc19183170432 0x15c34385ce80e3 0x15c422c8a8f09b6 0x8642ff40578a72)) (q (w 0x12dc59b80d90786 0x17941f28e0d0872 0x1c4c48181eb0706 0x3662b888e301fe) (w 0x1b9408483b70e05 0x156434386110516 0x984027874d01b2 0x15c004812b08a2))))) (q (q (q (q (w 0x14e42f2857100e2 0x1c4c481850d07ca 0xd6a02bc8e3143a 0x27c1e181ed065e) (w 0x1c60708b370a0e 0x6d204fc2bd1be5 0x78c35582d100fe 0x2aac1978a3f0526)) (q (w 0xf0c48b87e706b6 0x27c0708b3700e2 0x365c15883170d1e 0x15cc1318cb5089e) (w 0x3fc01b853900ae 0x283c2988ca10a82 0x14340f583831352 0x2874389890307ca))) (q (q (w 0xde29e88f311c6 0x2752038c73d148d 0x10142074037806e 0x2cdc50483c304c6) (w 0xd5206cc63b0c7a 0x91c11c86cb1a5e 0x1a3406c89ff0576 0x323c29b85dd0bbe)) (q (w 0x23cc29e89c30c76 0x21dc1e585d281b3 0x27c0388b37105e 0x15c1318d970562) (w 0x150407f89c301b2 0x283c2988ca10a7a 0x18ec0f583831352 0x238c50e87131206)))) (q (q (q (w 0x15fc4ea803711e6 0x15e447185870b16 0x328200fc7af003e 0x3c43a640378a62) (w 0x12b42838e2706be 0x323c34886c109ce 0xc43a640578b6e 0x78c09282370822)) (q (w 0x365c18b8057196a 0xdc0f88263088e 0x240c28683e70ae6 0x14f402bc8f31266) (w 0xf942bc8a1d0e36 0x27542c688e30bca 0x27e00f8a1b0b0a 0x276206cc5530dc5))) (q (q (w 0x4362c281098a7e 0x6c466d412b813e 0x12ea0b7c8f30786 0x4ac0bbc53f0dae) (w 0x2b12095c585013e 0xcb41aa41938002 0x6a64798d2f055e 0x27c0958193143d)) (q (w 0x108448b401f803e 0xc644ff409f90ae 0xfc11f81e30e7e 0x51c07880f51896) (w 0x2bc422e8065179e 0x4ae03789a90a62 0x11c472382ff0261 0x1f3c414830707e6))))))) (q (q (q (q (w 0x24cc48184470256 0x283c1c281f1143a 0x14c465089c31352 0x4c64ea88e30a7a) (w 0x14fc25d86d70219 0x16142c685890262 0x23fa086c579003e 0x2762098c9070dae)) (q (w 0x177c1dc41b18dae 0x200423d813a836b 0x71e3d0859309d2 0x13bc52881590275) (w 0x281a09dc3cd08f2 0x72e1e687510662 0x1e643c3804504b5 0x349a022c78b10ee))) (q (q (w 0x28c28380f10e96 0x8bc0708b9d03ee 0x7c404f89ff0c92 0x23cc58289c300de) (w 0xae429683dc83e7 0x27fa10cc1f70146 0x11210dc649013e 0x27fc39b8789045e)) (q (w 0x72c04f82fb02b2 0x12042b085650436 0xe041bb813b038e 0x28742e4802d079a) (w 0x7c44d48a0f021a 0x14f44e1806f0a36 0x862022c01f1412 0x1c00781f306ea)))) (w 0x2c1410d81f101c2 0x9dc53d1386 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2040039),(1,99135754568056224505602065),(2,257515709381282286892631638024),(3,1040449725315408017),(6,1531277205459083284),(7,14631420108),(8,4362502177),(9,15504023604),(10,139103322218702),(11,30528956027997586175893521),(12,633901773121827542679292543016),(13,8707709974639616860300),(15,64984190459764303940984872),(16,614084153359024889931694931984),(17,1207024627612819469),(18,212523987742980980700956184073507477238047535863595024),(19,12953264180),(20,5132063717806757294439617092886648),(21,614076595801589187452196003871),(22,4685909879624235917343),(25,2821365532222111227716827901162580808235917353),(26,2799066147986894791331911963036175998576132229),(27,118211795157016),(28,16712015912),(33,337585531905129587917497342053082097688617),(34,2765585082846478806123918781215916459324309529),(37,9335083946570597466176),(38,1139534412393979956),(42,532374667869707735173251375129),(43,191584598336989386358698346601879055250185081739190312),(46,39553304301884672546131437626621137573016617820178),(47,14647043593583743614985),(48,446468079780808867878734050117595882135570),(50,10330415394599735599109),(54,532378297340395715772730220597),(56,1950094376336334873),(57,309517654655852341340592898077),(58,79723788034088),(59,7564070381167729320071),(60,127003861098536),(61,905303798645243944),(62,7231862353554964619397),(63,79723788017704),(64,62871559003799854209179781),(65,139099831173160),(66,110510113595432),(67,84122371432488),(68,539806844750443868921613393960),(69,139101173915720),(70,136896043286552),(71,7379382251952721133609),(72,900803498022608937),(73,229253879308365),(75,3579051189256885346329),(76,117108995465268),(78,7674624745369370665000),(79,74961924243313238510051448),(84,41210530509533317509903960959219826808),(85,16980385985),(86,109959283499049),(87,105563385126964),(89,8781690634858913194150),(90,37782658542155949306093600),(93,968387730009727121),(94,4503165401215386987793049950650488),(96,257522661590296898781246423072),(97,74958013042610721375117341),(99,136894969610304),(102,64987585124560023427915816),(104,435582533303409925842719967248893776142377),(105,4685909890617405841433),(107,38387453493361539474243616),(108,140754200338472),(109,36557989103176568615828316027817656455),(112,2765591888828010730583010196898294286426308633),(113,1117012568382709880),(114,9150598493086072537208),(116,9335020862638629527697),(117,240188780329932554224498057238),(118,2109610781212800345787967090106385),(119,945858736622305427),(121,62870636594536924620898437),(124,544759510679549850211432243333),(126,5132021627240958690707956233904281),(132,136903627096148),(134,64984375030790033368424501),(135,9445602264933595340945),(136,3568292112821534112499934936021202642653323305),(137,84122639949876),(138,86321663205428),(140,117107988783156),(141,106113543495720),(142,86321931657268),(143,84122639835188),(144,117108257234996),(145,86321663090740),(147,9150287705672744706081),(148,117107988668468),(149,38458527424158211045831335391512132834218817601561),(150,16711860310),(151,1139532215585316948),(152,15436333086),(154,2821358724248461547143605295411154914336604190),(156,16711688264),(157,1551071084091064517002567745359428965849308470898023800857),(158,16643981415),(160,99135754491495030974652441),(167,11073994836),(170,623990696393653794982947364905),(171,562996687027806233),(173,1711436583582441549),(175,9335020881332541841565),(177,1044925283235307560),(178,29319587432472646057697300),(179,25691887514808089223266312),(180,968376734893375635),(181,13023815693936053395461),(182,563000534513197081),(183,14905541226988472623144),(184,16711139415),(185,549711270762787298127209709710),(186,136903559995478),(187,1121514513239048276),(188,76473265944715673285705885),(189,284377895766299539827196684444626906325016880376594436),(190,29319845709414272392757277),(191,626467786099326739774585774268),(192,968389382633021638),(193,19647332235236435579535368),(195,32946918338680239438708780),(198,9335020879131438194833),(201,138555176247420),(202,117656267980886),(204,14362280022),(206,1013416029903380532),(209,1153060607526183069),(212,11678351519),(213,1139536612759576738),(214,1531274456545304595),(215,17614096561584327188257083269163991089),(216,14227923028),(217,954848891366023261),(218,8449613206687674048671),(219,67405731857672160349945996),(220,563003284097843229),(221,4612122914324513988633),(222,532378599793567362925697572997),(223,15385147560759206092853),(225,1139536613296578748),(232,86321931624581),(233,564546602408323900595048357904),(238,1878069767647240212),(240,4237544502814590415111880608274150946509029384),(241,80273342496888),(243,7121235933957905948712),(246,9798992004),(257,9335065933273747415185),(258,1745097),(260,1139532216391024797),(263,633893309312767016789217656989),(264,1040449724912885926),(265,12986944728737325260817),(270,1040457422434017446),(271,1031444175261311109),(272,38824794912302362696009505385084183970498824667176),(273,1044962122311327879),(274,136902620020800),(275,905329638645047431),(277,11363464594522804396052),(278,89464348029149190027550728),(280,1860056472475123774),(281,8117535783463834329221),(282,95118829191208),(283,95118829854760),(284,125905692565544),(285,90718635196456),(286,125905154768936),(287,10330505465492771381255),(288,95118829854772),(289,7674624745370176069774),(290,15975173130948329078804),(292,774709854475821097),(293,1026915284113858601),(294,1026915284114505769),(295,1026911433608568873),(296,571997214338024122295244988456),(298,38387453479834795660148768),(300,1153060607525888052),(302,11745419304),(303,127005338173480),(304,11208286248),(305,15503515688),(306,8523364123394603802664),(309,66195809913877550859452556),(310,1035923583015108649),(311,62642404865037224442543075635033792537),(312,176477790969924),(313,519972560299795235629690440237428496515116),(314,29319845655362830996938769),(317,614086267466576201490245935224),(319,115153910974974218081640473),(321,170161290184098410164844868781086121123865),(322,38386973855492673059938324),(323,792724804889280552),(324,1044931881714614312),(328,1044931881580167208),(329,1139540462862303411),(330,9445872497404247769250),(332,136903425777748),(333,8560325190828690899118),(334,3122269042073628697510251163484095463016357913),(335,10330559509787811454981),(336,9334921792792877588520),(338,4612122919271846354961),(340,126456723136576),(341,1153060607593242676),(342,139102986444852),(343,102266259734690),(345,96725429056282854917668884),(346,36573585040478146920652820),(347,633895122037026301273017188392),(350,122408425186410819356295234),(351,4612122896730717134873),(353,564561109961182881686277660700),(354,70124671208640358487703592),(355,136902083600448),(356,3726625148993387438105),(359,70126147164355527891656745),(362,36573843402999164714557457),(365,89464237222577361268318233),(369,1589788262325731336),(372,138555176222816),(373,15385039467770274029593),(374,126458199531606),(375,126455045546025),(376,5111711971772292256281481385705525),(377,126457260007496),(378,16644751446),(379,12751790120),(384,136894969708568),(387,11806488233050628382752),(388,106114751782952),(389,66498484090637877402304657),(390,1387137824704372755),(391,12987079838376689000465),(392,102266460979345),(393,106114751766568),(394,62870525909568882736169000),(395,11879686184),(397,9334921799940172955688),(400,12953460776),(401,11879456808),(403,1466420),(404,84627943648315083336130577),(405,90170222338100),(409,1359924),(411,846760851511083048),(413,762646328281682904860412256276),(414,562996686692261913),(416,871611341004838065631303827472),(417,12953436332),(418,8412152194057900466201),(419,4612122911575734722585),(420,4685909891720541372436),(421,97867541938228),(422,846774597487591476),(423,103365100077108),(424,38387121307833780555612201),(425,1153051260872089776),(430,7121303503895436451997),(431,29319919473846178935898120),(432,127008962617545),(433,106115556941876),(435,118207835963539),(436,887303695665373225),(438,60451899358438950529572905),(440,32946918298147842523758608),(441,125904350126132),(444,9335169515514481582200),(447,15101239382),(451,38385793119739175319576596),(452,8707908163810150654085),(456,20771337609743357579739415999789916185),(457,30528070408617470642593817),(459,13909408028264029921305),(461,1878069770600488980),(462,851275997957562420),(463,1139514621251829812),(464,1139514621251829917),(465,869298642803392552),(466,1044941227563221032),(467,16912449560),(471,126458870620256),(473,139100905775156),(477,9150287690829337894965),(478,841870561897736548819130556441),(479,9298010295745312423989),(480,68725181423645),(488,1783493629475127345),(489,9335169515514951745656),(491,869299742987010207),(495,9150296712871999447073),(499,136354877923448),(500,77379960286928440588107921),(501,37782510914149167978160176),(507,6896603643066257636832965005320244),(508,923344037020311688),(511,30528955852333008231235601),(512,127008962355240),(515,262473514794756239832910438404),(516,626462042926857258339456458773),(518,8301827553025110147208),(519,1044962122311188520),(520,1040428281952796712),(522,71333117390389973095686205),(525,15089819494548301324294),(526,2398355975300804935697),(529,4612100385331193577503),(530,11363577191111498047513),(531,120407060545683),(532,71334740861516989435453573),(533,4464440867097980248089),(534,139104865665144),(537,103366039478324),(539,954875284611965060),(540,1026932878649892996),(541,15301664868),(543,12987070831176628543513),(544,812125239503877955159625072648),(545,12027736550504854511622),(546,38388006873149805678551069),(547,117108659953811),(549,1071983719337238694),(550,15033229408),(555,896305396557455412),(556,1035941177416278150),(558,3449113),(559,15638011944),(565,1040421683607961640),(566,954878033323925636),(567,2629913),(569,206716306792489),(570,1153027618351849617),(573,14905446628855839596585),(575,127558852821167),(577,125904013918248),(578,15053020595190753755202),(579,127005405282344),(580,69292256829491514750372750305224261685),(581,3579091736499086163988),(582,141303955308668),(583,1387177408666705940),(585,11806208975237504294929),(586,130857454854184),(587,9445872503453373489309),(591,91270539190406),(593,1556532),(594,1639370194458026028),(595,127008962560040),(597,9445746397714998370461),(599,67705601845572966847881236),(600,1044961022799651021),(602,716156463324733575),(605,116556286443604),(607,31133566511757490439618580),(610,4612122919274396745760),(612,11806488200064138469401),(613,12987070831177568526368),(614,122060220711059),(615,983009019136208714960300400665),(618,210469453936931386624741416977),(619,16711983297),(620,2150173131189928875084353894891550),(625,5030552625516973389041000359534712),(626,8781663611061588770958),(634,1135023664799686749),(636,1878051627853062169),(637,27808430103891370167156744),(640,1040437629412434073),(641,563003286044024861),(642,7121298999745717608488),(647,9335092958719869878472),(648,1480779323962796200058800211902473),(651,8560226109437931724809),(652,125907840344228),(659,139102986444973),(660,96725429056282854917644313),(661,5131964674744637189633731261079697),(663,127008761045032),(666,229254349103124),(679,309517049787042104611669819408),(681,136904835899432),(683,15100485704),(684,15638241320),(685,37782068079683264107937804),(692,38388006895682649101434911),(694,693321382779867144933582512148),(696,126457260597391),(697,15638257704),(698,118210989899800),(699,13134568225872584286281),(715,2576106207839370768051042945015828),(716,9060122664),(720,9150598491985956544632),(722,1032518163503258994000532250688),(726,3568500369119495685656052648375407914512433158),(727,1008927826794635420),(728,4464566976132877197337),(729,95118292983860),(730,12617809972),(734,221519073579203887520513756599410993112634187405393924),(736,10671521844),(737,11007066164),(746,229253879193653),(752,126454038781976),(758,1153027618351849625),(759,12987079838376689000521),(764,12886114356),(765,1433652),(766,1044962121573064870),(767,69521425883039244219580575),(771,3136252754899148898312),(772,1071984268623061157),(773,8449599695888791609477),(774,284377895766299539827196684444626906325022927824805892),(775,13134568225872583925796),(776,69219120722232883017269396),(777,8560329703775375245478),(780,136899399245848),(781,1135011021691519029),(782,7563957790077264994440),(784,1139516821348786321),(789,2555846082063747991168796903096350),(791,1139534415682314385),(793,127008962633926),(796,106115355779234),(808,1116998818513453086),(810,968361341596360756),(813,139101174136884),(820,1153027618351874100),(823,9150634525732254580777),(825,1212468),(828,7563953288127307718796),(832,4612140917726900461600),(833,1639370194458083372),(846,106110992842804),(850,131407076245678),(851,12953313332),(854,125905692500020),(855,3394583744670089814024),(856,2398355975300804952081),(858,968358592548855860),(866,1031422181739896884),(871,1139531664957227170),(880,1135031365005623451),(887,125906698272808),(889,8781690621112198930577),(891,614066017663774060303509528596),(893,257513593465923039463133675537),(895,1139548705978073140),(896,1139548160719028412),(901,16980295806),(902,9335065901383682261044),(905,4685909879623765975069),(911,30527332484806378459922440),(912,49183545467200383874201322732220628996),(913,869298643609600052),(914,1787965337157812228),(917,1823994134176776196),(919,1153027618351866013),(921,574473395282684437937206501401),(922,999905230819926170),(924,8264825944947502260245),(925,3481897),(926,3547445),(927,89464237222577360865640473),(932,13422764104),(933,7674633752569565028492),(934,990910129817288852),(935,127005539819679),(936,4685968444011913281567),(937,702645110458195989),(938,15436791894),(939,1878069770868924493),(940,3547409),(943,933473892937211103989964808200),(944,10330559516384881221654),(946,12986944720490987782175),(948,1153060608666992819),(952,10330469437794794242065),(954,3514649),(955,3547417),(958,12986944728737324933137),(960,27807507699133690547486740),(961,3547421),(964,14093884489946423107615),(966,1153060609606852828),(967,25994524856627063637032964),(969,9335011874131408052381),(972,3547433),(973,14352044320389790793794),(974,139101174251680),(975,1783483730447679532),(976,2515281262251981731506388558430236),(981,31434469571377318393446417),(983,16980582440),(984,1013416029903388724),(989,99136381775375726545518600),(990,990910129816895557),(993,4612122919271846379549),(994,136354475270240),(1002,3547457),(1003,257511175503540295367743766536),(1007,123160269267102),(1012,1015895),(1013,16913186940),(1016,876630),(1017,66196547783641049131622548),(1018,3252585),(1019,76473265890690621108625570),(1020,3318097),(1021,6493974569610265034833),(1025,117110606028852),(1032,36572699452641923228180500),(1033,76472675527316920062967965),(1035,129757876101284),(1036,9335174023512558469308),(1042,9445746397714998091933),(1048,3416421),(1050,3481957),(1054,106114751381520),(1057,1117018609723039796),(1058,544991083806138388),(1067,127008962699471),(1074,17181909221),(1086,8191129076934062088337),(1087,1531292599292960788),(1088,16980582629),(1098,102762421323924269040902169),(1100,2150158270771006118226982751887364),(1104,139101979811997),(1105,66497856833787026402918545),(1124,12987079838376688607257),(1135,1753209),(1145,163),(1154,10201538584),(1160,99135643833552435346219033),(1163,1117012568181407864),(1164,15571148975),(1166,1121502420960280733),(1177,4686035998006323879967),(1183,1607840598483181641),(1187,633901773380077451713015414940),(1199,1026930674659663941),(1202,1265558229099126809),(1205,10330613570575056158737),(1207,1261083214357930004),(1208,1589824000480419869),(1211,1126026365982359730),(1212,1026930674659958889),(1219,14647012049144898576388),(1220,15436611648),(1227,16644751480),(1235,12544240884268099248148),(1237,1116972980930379896),(1247,257520848090801439051752808456),(1256,11806208974137992618001),(1278,141304223694912),(1282,8191340761509711290521),(1297,12544222866020157857817),(1298,139104932593728),(1299,240188780772654411993527296020),(1302,138552827412601),(1303,6383316631413488566420),(1307,3416445),(1309,4612172460519766851664),(1310,4612172460519766851616),(1313,3383679),(1315,1387144422915022873),(1317,16912449639),(1319,139103724937380),(1320,38387453493361538668937248),(1322,3416405),(1323,1589826199973699657),(1326,3514721),(1327,1031444175731146949),(1331,229251731456020),(1332,3449173),(1338,262470492037476332793191841836),(1344,17614238560735380225243086713983975468),(1350,3416373),(1351,1035942826683719814),(1354,382843355278901268),(1356,16712007873),(1357,14315015698960621871108),(1358,3514709),(1371,563003283292266516),(1372,563003283292266521),(1373,2576128492272046993798201755557932),(1375,37782658519624205663019028),(1376,1711436584387518493),(1377,105565935476894),(1378,138553901179004),(1380,66498779238544706425299091),(1382,4612100385331395133472),(1384,30528513220547232219209748),(1386,1884281),(1391,106390084249001693230407705),(1393,3449161),(1394,381133864946563473257242248670869387993113),(1396,257520848090832965900962103304),(1397,16912449657),(1400,3449129),(1403,9445795942808457445521),(1405,4612122918174146920480),(1408,12581147876616525348872),(1410,1139531116677685405),(1411,237502900961340),(1413,229254349103172),(1417,983009019136208714960233242641),(1419,124259512541371),(1422,9150566957442246238328),(1429,13134536684180303421481),(1431,8412616123095850721344),(1434,106114818818207),(1436,4612122919274463854624),(1437,954848886466486293),(1439,3514697),(1440,869298643609600157),(1442,1711436583985127484),(1445,1265567026333163540),(1449,4612100396326712680473),(1450,58033088484009311853781017),(1451,169880721203220),(1454,4612122914324849532953),(1455,563000535318700052),(1457,1153027620096680081),(1460,1139538264443338916),(1462,208923115102300),(1463,67101803230257777208451229),(1465,208919893876828),(1467,229252201357332),(1472,1387155418031357977),(1475,8707908152267560771760),(1480,1134976381840236629),(1484,14610298737421724516418),(1486,18135842811238431282331656),(1488,7379400274594278998037),(1493,3481929),(1494,257515709381291294091886379016),(1497,29319845686869884097691656),(1498,77380587552798587014054061),(1501,169335864131637),(1502,864776896871931929),(1504,7563957791726800871560),(1507,11806353092076257116189),(1509,154487558414356),(1511,10330505466592283009046),(1513,14362329191),(1514,12987070831176427577376),(1523,1139536614907412668),(1524,1265562078530797588),(1526,27808430103891370167140360),(1530,1360019),(1531,27918278760),(1532,187475122028636),(1534,127008962560166),(1537,15503605895),(1538,762648444787333532176175505428),(1540,62870636594538024132477063),(1546,122057536045215),(1549,6494006103054195196039),(1552,954848893111279751),(1555,74962182484208473156288614),(1559,122060220711078),(1560,9298194926832661831741),(1561,9298059818841827450941),(1562,15436791934),(1573,25994340227052891329839108),(1577,12544348975607361216585),(1578,12953469087),(1581,1139540462862344349),(1583,1878069770600489028),(1584,12987079838376621940768),(1591,3579091739247865233428),(1597,8191250689517231005831),(1599,89464347903039054343864345),(1607,9150589481488032718968),(1614,32038895664264827462058000),(1616,117106042126360),(1618,12987070831176964505632),(1619,9150292209824074612856),(1626,1040453574143393927),(1630,414377898989232148),(1631,262472305868950137102397882384),(1632,1878047777884643353),(1635,250091696365773224897927086088),(1636,262470492148165809933201719312),(1641,56494056015493839417948360825565659140),(1643,118210989899860),(1650,954875284611965065),(1653,17614238560735380151424580822902341649),(1654,15385147562959034818633),(1659,1711473419906539573),(1662,3657466509564507952499007104742907191694065672),(1665,119688268305299409180672066),(1666,1387177408666705956),(1669,129757876101316),(1687,105014904504479),(1689,1004404982089474194),(1693,106115691282594),(1698,9335065933273747808416),(1700,123708011462813),(1705,9150287705672744869909),(1707,702645113209921557),(1711,15436070999),(1713,9445872497402972487837),(1714,12986944727637813633041),(1715,10330469431197724491796),(1723,1535774206540029981),(1724,436895897461628957),(1725,2535563671855448907461402672087084),(1727,1265558228562255897),(1736,15435874391),(1737,9335169517714511872120),(1739,8560329676284295921823),(1740,9445602263833278513314),(1744,3726625148993387438100),(1747,136904834859108),(1749,10330613552982870097937),(1754,74962108724252676436459620),(1755,1878056573507805204),(1765,314465182650125865319953457184),(1768,1139540462795194525),(1772,27808430090378922017587208),(1773,15503556767),(1778,56825417196149820615712908),(1779,1859774),(1781,1153060608063275196),(1783,30528070408617470642561044),(1788,9445777927860393476271),(1789,4464440851152645595156),(1790,633901772863428978569955762321),(1793,66498779238544706290983045),(1795,67405252188283597323616392),(1801,36573843402994766265679897),(1802,8194885799887723414043628885344281),(1805,127006546428066),(1806,1387212595857367081),(1807,1139516819469754521),(1811,9150485859658302169097),(1815,9445872513898264404125),(1820,1008921229388414992),(1822,30527775260712291088408584),(1826,12986944719391476154397),(1827,11806488200064071442464),(1828,15089733919008555704326),(1829,127006345150599),(1832,4612172460519162552345)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2756114 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17143d084990051 0x240c50e813b0b76 0x7c2bc8a09008a 0x143428d89a9141e) (w 0xa6471810d1436 0x1163ea87770b59 0xe840bc824f0035 0xa609e80288037)) (q (w 0x38f41148a4f13fd 0x7c44e1806f173a 0x4ee29e80ff0706 0x4ec0acc13d1411) (w 0x43450d801f0052 0x193c34383bc8053 0x1dbc4ff8a550c02 0x7c44e1856d0592))) (q (q (w 0x145c38f413b820e 0x41c0f8822f152a 0x1a1c6e88916838f 0x14240e389ff0c66) (w 0x1f7c1ba841d112e 0x17940d0802d079a 0x287432b8449020e 0xdd40bf85388397)) (q (w 0x4ec32b8449005a 0x10a43a5801a82ff 0x1c48b868d0146 0x8bc3d5889703ee) (w 0x23cc58280e30c0a 0xd84319800e8037 0x1124582801b13fe 0x240c0e5817e8037)))) (q (q (q (w 0x4ec50e81070036 0x66c0ae81e28037 0x1a3405180770852 0x142458281f7122e) (w 0xd846e8800e80ef 0x27fc319817f8d0e 0x107444b8509038e 0x41c01683cd06ea)) (q (w 0x71e50e86570892 0xe041af83cb19d5 0x1354034841d06a2 0x8bc08381f10606) (w 0x7dc295800e8397 0x2c14071800700ee 0x1fd45cc40e391e6 0x72c1af864d09da))) (q (q (w 0x240c071889700d2 0x7c44d48a0f038e 0x4ec50e845b020e 0x225a00dca090036) (w 0x240c22e80e30ee2 0x6c06885c90f9e 0x15ec4d48a0f143a 0x161c47181070b06)) (q (w 0xa44ea8a090276 0x15e400f810d1436 0x32844ea401b827a 0x6c071c5310053) (w 0x10e29880428277 0xc0c3a841c79386 0x12c430488970d2a 0x10dc12483750616))))) (q (q (q (q (w 0x342c50e803b005a 0x1804527864f0d0e 0x146c50d81c713fe 0x3a444b41c781e2) (w 0x922074c64901da 0x342c019803b076a 0x3a44ff8a4f0d0e 0x270c0e3890303ea)) (q (w 0x152c078851b1436 0x43400f85790a3a 0x161c471801b117e 0x81c09a40338276) (w 0x84c34a88970f12 0x21cc258860901a2 0x10dc12487cd104e 0x8a450e803b14ce))) (q (q (w 0x293c32786871a16 0x270c6d089ff0c02 0x286c4d48a0f003e 0x146c00d88bf021a) (w 0xcc09d858711c6 0x282400d88bf0a96 0x153445c401b827a 0x187a019c001020e)) (q (w 0x1e343618b6906d2 0x27e46d3803b8d0e 0x358c15180331b42 0x14fc25d858711ba) (w 0x282c3848549137a 0x4086801f0af2 0x422019c8f30036 0x34600d80330dae)))) (q (q (q (w 0xee38486610075 0x1c246b182a30876 0x3a652588f30af2 0x3a42a486d706d9) (w 0x1b5c0d940e98a9a 0xcc068851b01d2 0x6e00f810d0036 0x27aa00fc54513ed)) (q (w 0x2742019c03b0592 0x3a619480d188de 0xeba068c0d10ee1 0x6c4fb80ed8002) (w 0x4d60838386821b 0x2ed2086c5450219 0x27ac37e86610d86 0x26e401982c90d1e))) (q (q (w 0x2752019c7090a92 0x4344f9813b8a76 0x3514007413d8036 0x1c3c2ec81fb104a) (w 0x71c1ef8166838f 0x2f9c3c683750dca 0x270c03782c913fe 0x1c3c45f81070a86)) (q (w 0x2f041ef896e82cf 0x83419185d901ca 0x41c19488970c5e 0x10644b280e5917e) (w 0x150c4e1801913fe 0x146c45f870f02ce 0x6c4f9857902cf 0x30ba0e5c10d027a)))))) (q (q (q (q (q (w 0x9ec05d826d08b2 0x7ec2ec8c150a86 0x193c1c4808e83e7 0x7cc34580b7081a) (w 0x21f4121831d0142 0x3a44ff88970a16 0x7ec2a189c30592 0x22fc00d89f30bb2)) (q (w 0x72c50d8385027a 0x41c37b88f3021a 0x286c09e8385117e 0x7b205bc10d0396) (w 0x35fc19440e980ea 0x7ce4e18385112e 0x153a0fbc10d07cd 0x21cc23287070982))) (q (q (w 0x81e1c28cc10fca 0x81c20984191b69 0xf0c16986bb0d2a 0xcbc0ae835b0336) (w 0x127c02c81ed087a 0xc5404e80a10c26 0x26a4507887d04c6 0x142c06289c30bb2)) (q (w 0x7dc13285730646 0x27cc0fd854303e6 0x72c50d85790036 0x2dc08688bf027a) (w 0x22fc08386f711e6 0x72c50d813d070a 0x151c0868a1d021a 0x2de086801b13e6)))) (q (q (q (w 0x176450e83871205 0x238c45f80ff0706 0x28741c18134827b 0xca444b82031206) (w 0x164450d8cc10ede 0x14ec2a189d51386 0x4f447188bf0706 0x43400d89f3016e)) (q (w 0x4344f985470af2 0x7941c9401b8036 0x26042c2898c816f 0x23cc1d68294821b) (w 0x4f62c382c2826b 0xc044e680b711a9 0x14fc01d8135027a 0x6c06389fd0a92))) (q (q (w 0x2de2bc85270a62 0x2dc45a80331395 0x6c2bc82c70f5e 0x4344be40b78a7e) (w 0x1cf451b817a821b 0x209c08180f50f32 0x1df41af80eb105e 0x135c0aa40eb89e6)) (q (w 0x4e429f81770b0a 0xb2426b89ea826b 0x4e409a88b51396 0x6c29f80b7021a) (w 0x4f601c86e2826b 0x2dc0868717026a 0x4f205bc01b0a7e 0x9741ac410d8e2e))))) (q (q (q (q (w 0x23c469781a9026b 0xe34115417791e6 0x280c164810882f7 0x31c4c785270076) (w 0x1ebc00d85790a62 0x2e444ec403b9186 0x2dc01d853f018f 0x12a01dc0b713ee)) (q (w 0x2de2bc898b075a 0x1afc26984d10a71 0x2ca084c6290cde 0x1a8c0848a09092e) (w 0x1b3c4508639122e 0xeb46f581a30a1a 0x23cc29e8e2f0dce 0x6c4c58579016e))) (q (q (w 0xd4c0c087f6816f 0x1e3460286e514be 0x15e402586870356 0x2a34479850d0036) (w 0x270c03781470ede 0x42600d898b040a 0x27fc29e8def1385 0x238c0f280ff0212)) (q (w 0xec45f89f3016e 0x2f205bc01b13fa 0x38205ec3d7191e 0x34ec09a40e183de) (w 0x15e43678527016e 0x23cc00d803b1316 0x2f605080bc816f 0x149c1d683211b31)))) (q (q (q (w 0xffc44b410991e6 0x42469d8621026b 0x27f4293804b13fe 0xeb445f81070af2) (w 0x2dc4ea858711c6 0x6c01d898b13e6 0xd740e240b791e6 0x23cc0fc815d1592)) (q (w 0x6060fc81e68213 0x6c4c585c91206 0xe920cdc58d11c6 0x26fa0d5c261009e) (w 0x7164e188971c4e 0x2a3c0e2820b01e5 0x26004843d0ae2 0x98c243802f0511))) (q (q (w 0xc8436b8a090ae6 0x71410580d4805f 0xa1c69d863b059a 0x10f4029804f0356) (w 0x7b429c826105ee 0x240c0ec850d005e 0x14f447983210302 0xea410588a281ab)) (q (w 0x1a5436b8c2681e7 0x3cc44b84f314a2 0xf543658d330a6e 0xbdc1ab83c31a76) (w 0x270c01781ed04c2 0xc840c0890303b2 0x27cc29e88f301aa 0x35613183e6805f))))))) (q (q (q (q (q (q (w 0x66c4ea802f17ea 0x6c4c585790642 0x286c2c2858d11c6 0x32d42ff402f93e6) (w 0x182c0f6853907b6 0x4240fc850d040a 0x1cf400e860c81e7 0x14c3f681e30f32)) (q (w 0x10f40e48141175a 0x4ac29c83db10d2 0x26a4507806f0c92 0x50611789030a1a) (w 0x5040cdc53d1385 0x7e408480f313fe 0x179c2f485c91206 0x6c4c585790b6e))) (q (q (w 0x1634471858513aa 0x27c2ee8cb481e7 0x31ec29c41418a1a 0x141c05180da8357) (w 0x225a06dc8f303f2 0x6ac64780db01c2 0x504504864307b6 0x8144e181f90a1a)) (q (w 0x4240da874c81c3 0x182c07081e3022e 0x1374119891681c3 0x14e439a81c902c2) (w 0x5060fc850d07b6 0x5040f68cb507cd 0x27542c688e30a1a 0x15e400d898b0b0a)))) (q (q (q (w 0xf433c80908283 0x14f45a083a90496 0x4940538431036e 0x3aa01ec8f303f2) (w 0x66c034c06903de 0x7b406d8091912e 0x283c0a08c8f007a 0x3cc07089ff1352)) (q (w 0x27542c688e3005e 0x22fc05b8a1b0b0a 0x15e44f9801b1316 0x163447184470076) (w 0x2dc50d858513aa 0x1fea01ec03b13e6 0x714574820b064a 0x11540278a090c86))) (q (q (w 0x10f44e1806f00a6 0x185c5478b86809f 0x18e404f86110c2a 0x3bc213874d0dc2) (w 0x78c08b832f06ce 0x8143058539009e 0x22029c8f30a1a 0xea422d85391c36)) (q (w 0x34140f0400991e6 0xc940048e02813f 0x192403488970416 0x283c00d898b0af2) (w 0x240c0ec850d1352 0x238c2c289d513fe 0x27540cd8a1b0b1a 0x372004ca1b0b0a))))) (q (q (q (q (w 0x45c21383f9163a 0x23c105832509ce 0x19240e28ae903c6 0x270c21e804f00de) (w 0x27fc004853d0a72 0x6c4c5857900a6 0x2754286858d11c6 0x76401780f30b0a)) (q (w 0x27cc45f803d1206 0x2601d80b71436 0x282432786010445 0x134c35d404f8dae) (w 0x184430a861709be 0x109c3a686e10c72 0x45c197836701de 0x1434305804f03c6))) (q (q (w 0x34cc0cb404f91e6 0x82c701809b0732 0x283c04881250016 0x29743b2400b9352) (w 0x392439084850f2e 0x1b5c38f810301ea 0x7644d48a0f007e 0x14e324806f045e)) (q (w 0x109c2f184e11c0d 0x14c0f1808f022e 0x1a444b820b064a 0x240c4d48a0f08b6) (w 0x2c0cd89f3117e 0xf4004804f13fe 0x162400d898b0af2 0x27542c688e30afa)))) (q (q (q (w 0x286c01780f30b0a 0xec4f988bf016e 0x4ea004c03b143a 0x286c471800b8b22) (w 0x6c4c580090156 0xee4798d48805f 0x6c4c58009005e 0xf60b08734805f)) (q (w 0x260048545005d 0x24017c13f01c5 0x161c2f688e2809f 0x2450d89fd009e) (w 0x23cc4f9801b1316 0x6c2c280288037 0x2409f853113e6 0x242a680090a8e))) (q (q (w 0x6e04282908013 0x60418983090351 0xd6418d83fc8053 0x14e47983db009f) (w 0xf4a027c8f3009d 0x34ec293868f07d2 0xf944fe8321009e 0x251a034c8f30a1a)) (q (w 0x16bc35286bd0a0e 0xf641fa85270d1e 0x1a402788f31a76 0xf944fe8053042e) (w 0x13e479879d0642 0x13cc3cd8a9b0311 0x16ec2e2878309de 0x2b043e1886d15f6)))))) (q (q (q (q (q (w 0x244e18a1d071e 0x6a034c9a9141e 0x8dc158806908be 0x9740f182af003a) (w 0x31541ac832f065a 0x23cc190811b07b6 0x6c06189028037 0x27cc0278a1b03ca)) (q (w 0x7645f88e301fe 0xc841f289fd00a5 0x85c03a849e809f 0x98c243879d0512) (w 0x13c47985730642 0x2adc50d401d803a 0x22fc47180ff003a 0x9841ab401d93e6))) (q (q (w 0xb5c1b3823703da 0x63c0c8818b0ed2 0xff469d85270d1e 0xf941d689fd0f3a) (w 0x13e479801d0642 0x14e2d3859b001d 0x225c71384f31765 0xe343cf40699386)) (q (w 0x8dc16b407586fa 0xcbc1a181ed014a 0xbdc1ac835504ba 0x28242b98494810b) (w 0x2944047c6d70d2a 0xdd433e80850786 0xc842e485691476 0x13cc014890303b2)))) (q (q (q (w 0x2164e18a1d112e 0x14141e1808f01ad 0x287401489030b92 0x81463789d4811f) (w 0xdd42e4808f010a 0x240c0ec8a1d0ad2 0x33a042c0090052 0x1d1c03a80230162)) (q (w 0x389c279896b130e 0x7644d48a0f1386 0x27541028103112e 0x1d640478085020e) (w 0x28f41ba882f0eee 0x76400485691192 0x287401489030b92 0x22fc00e804f1436))) (q (q (w 0x2954669401d93e6 0x2aea011c82702d6 0x14a45e385f31c8a 0x1ddc54687d3105e) (w 0xe0c0f8876f0eea 0x312c07387808053 0x359c0a3804100ce 0xe0c0f887130052)) (q (w 0x242988a1d01fe 0x262c47189a9141e 0x270c4f988bf003a 0x13e58280888083) (w 0x51c17081330a21 0x1f543bb83f10286 0x23241c080d7105e 0x7c401683cd0b92))))) (q (q (q (q (w 0x16ec2e28a8080cf 0x2bec1e583c7048a 0x1bd4566886d1672 0x240c0278a1b070a) (w 0x283c004806900ce 0x19e4e181f11352 0x2b8c4b5878f08c9 0x13cc41788290eee)) (q (w 0x13c44b8e271aca 0x270c4d485310342 0x1e7c4c38144810b 0x1ddc26482e10a22) (w 0xddc06b882f0faa 0xf342e488c90702 0x212047c1f1005a 0x222042c5a90f7a))) (q (q (w 0x13cc02b88970b36 0x286c38d838515f6 0x3d40478903010a 0x2403380f10206) (w 0x262c0f889a9141e 0x157c50e89c313e6 0x10645f801d0082 0x2429e8cbd13a9)) (q (w 0x15e07f898b0706 0x126c15e81af1c29 0x17cc2fb8c61061e 0x20bc15984250a4a) (w 0x1ddc5468a550fa6 0x41c0f8876f0eea 0x91415e8e1480cf 0x203c27880cb0faa)))) (q (q (q (w 0x8c0d685f30bee 0x51c02d80631896 0x2c1401080670ec2 0x283c00485310342) (w 0x41c22d81f11352 0x240a010cb5d1436 0x28740108023850a 0x2429e89d5020e)) (q (w 0x15c471898b03e2 0x744f988bf0082 0x262c1008dfc803b 0x232401489fd1206) (w 0x7744178a1d1436 0x51c2db876f0eee 0x270c034806f144e 0x744d48a0f0012))) (q (q (w 0x22fc07f89f303ca 0x86471853d11e6 0x240c50e81d90b2d 0x61a014c8f30f26) (w 0x1bc45ea8a7505b6 0x1cec417817b091e 0x1dcc3bb8a8d146e 0x51c2dd85c50ede)) (q (w 0x43a020c06f144e 0x169c06d405b87b6 0x6f40f181ab191e 0x143422380bb07b6) (w 0x7bc031c89703f2 0x283c50e804100cf 0x270c0148a1b1352 0x22fc4f9801d0042)))))))) (q (q (q (q (q (q (q (w 0x10450e40698012 0x286c034890303b2 0x283c00489c30052 0x744f988bf1352) (w 0xa64c5853d0042 0x17dc27481111439 0x1dd43bb87d3105e 0x270c0378a27028e)) (q (w 0x7c44d48a0f0012 0x27cc45f80290a7a 0x137429c4029803a 0x169c647800f0392) (w 0x20a41ba812b0fe6 0x143400485f715f6 0x1a622381a11386 0xf6c03484f300c5))) (q (q (w 0x286c0fc89c301e2 0x19c479898b0f26 0xd421c40639316 0x12c62d874d1c5e) (w 0x22842d489fd075a 0x1b5c2218464806b 0x1294341847909de 0x210403a87e305b6)) (q (w 0x2f3c09b89871c92 0xe343bb879915c6 0x15a451e882f1052 0x1bc08185c91192) (w 0x286c50e804b83b2 0x270c0318903006a 0x26a450780090a62 0x232201ac98b01e2)))) (q (q (q (w 0xd2031c1d905c6 0x44201ac9f30a7a 0x20a42f985f70bde 0x2874223812b0f9e) (w 0x26a450780090b52 0x19e0d089c303e2 0x21b427487d50221 0xe1437a8afb1672)) (q (w 0x240338a1b143a 0x270c0f889a9141e 0x20bc09b804480cf 0x1160f888c900c6) (w 0x1bc0338903143a 0x26a450780091386 0xa407a80350a7a 0x744f988bf0042))) (q (q (w 0xa65e5856c8043 0x18e0f28035820e 0x70c02d813513fd 0x18c083809706ea) (w 0x286c4fe898b0012 0x7445f89f30782 0x2872033c02113aa 0x27cc033890301a6)) (q (w 0x19e01089d5117e 0x18c03383e500ad 0x27544f9801d0012 0x157a02bc8bf0042) (w 0xf6c0af40638042 0x126c2e2818680cf 0x1bc426585f718c2 0x295451b882f0a4a))))) (q (q (q (q (w 0x2f2034c76f0eee 0xc941fc80df0102 0x51c44b80590a12 0x23cc0fc81071b56) (w 0x1dbc6db806880eb 0x41c4d4800900ea 0x1a60dd838d143a 0x1a5464e82dd0e0d)) (q (w 0x8a412486f304f2 0x1464129826d00b2 0x323c59a80b907f2 0x1cd419781c10b6e) (w 0x13e43c8887307b6 0x22fc507800913fe 0x7e40408227143a 0x262c19284e302ba))) (q (q (w 0x1c1a03ac8970a12 0x9e464e82dd05c2 0x2cd41fc825300b2 0x1cd419785b7191e) (w 0x8bc6db879110e6 0xc94271815d00ea 0x1a40f788970a12 0x286c0dd837d071a)) (q (w 0x745078a1d00ce 0x844ea810713e6 0x262c02b88e3117e 0x13e4413406380c6) (w 0x18c4818a1d1192 0x844ea89f30012 0x7c401a4063917e 0x2ec1bc8076806b)))) (q (q (q (w 0x34444b818d00cf 0x41c004853480d3 0x36ac033889680eb 0xd403483750ede) (w 0x41c5ae8a1b0012 0x7c450e802300ea 0x41c02b88e300c6 0x22fc004802113aa)) (q (w 0xd6a00ec01d13e6 0x15c429c86cd05de 0x8e47982ae8043 0xe8201ac8f307ad) (w 0x23cc1ce405791e6 0x19e479872280c7 0x19a2034c8f31681 0x23cc1cf407591e6))) (q (q (w 0x216479863880ef 0x5e2044c8f30f39 0x23cc37f408f91e6 0x26e4798d3a8123) (w 0x1ec2053c8f31a5d 0x23cc5b740b191e6 0x2e64798d96816f 0x1b3a05ec8f310f9)) (q (w 0x23cc40940c391e6 0x33e4798e1e8197 0x11d2069c8f31c35 0x23cc48e40db91e6) (w 0x37e479831081bb 0x1cba070c8f308ad 0x23cc1ae40e391e6 0x3ae479819c81cf)))))) (q (q (q (q (q (w 0x942079c8f3041d 0x23cc1d1410f91e6 0x49647982c4822f 0x286c004816d11c5) (w 0x22fc00e898b0156 0x4ae00e898b0076 0x2752099c13b0039 0xc8c44b413596a6)) (q (w 0x1dbc27e83290d82 0x275400c8cc11b26 0x7438786870a76 0x15644e188bf0256) (w 0x50629d801c8277 0x4ec09aca1b026a 0x238c1c188bf0012 0x35dc44a413b8256))) (q (q (w 0x27fc09988bf1386 0x4ac00488e30276 0x14ec38780188267 0x7400481350b46) (w 0x4ee09988bf0256 0x41c20c8be901c9 0x22fc004853b13aa 0x27fc09a812b003a)) (q (w 0x4ac00481330276 0x2752072c9c3117e 0x49c07f81410052 0x394095800911c6) (w 0x59c4ea4029917e 0x4ac00e85a30a76 0x4ac00481350052 0x7600e8543117e)))) (q (q (q (w 0x240c0ff83210541 0x722014c01d0056 0x4fc01b40218042 0x2743598162806f) (w 0x7b41df8897046e 0x6c1fd840303d2 0xc840148a1b0236 0xf6c0ff88e30216)) (q (w 0x240c62a832d065e 0x306a00dc01d0056 0xefc44b826d05a2 0x16dc1fd82a50c36) (w 0x33c01080851436 0x31541ac832d0036 0xac48181ff07b6 0x270c471803713aa))) (q (q (w 0xdc00e401b803a 0x205c55f89fe8053 0x286c1ba82d30596 0xac48180cf0a02) (w 0x34c01489d50216 0x244f9801b00f2 0x262c4e188e3003a 0x14ec1dd89d48037)) (q (w 0x262c00d80ab1436 0x17bc3e681108037 0x25c429a817d0be6 0x7201bc10b03d6) (w 0xba042c15900f2 0x26a40048a1d006e 0x238c00d89c3141e 0x151c00e808513e6))))) (q (q (q (q (w 0x6e00e854b003a 0xbe6478a05122d 0xde25a81d11355 0x2764ff86871ba1) (w 0x9aa067c5470039 0xd465a80a1194e 0x245c017851301ce 0x1a46f24035991e)) (q (w 0x28c0a5874b006e 0xc9401a861d0a0e 0x1a2003c1f5000e 0x1804327850108fe) (w 0x1c44b801713fe 0x74004854113aa 0x2144f989c302b2 0x3f44ff40078036))) (q (q (w 0x6c2a081f502b2 0x10c00e4035803a 0xde4f989c3010a 0x742a089d5006a) (w 0x119201ac0071316 0x104c273806104ee 0x14e431386c1087a 0x144c0b0868b145e)) (q (w 0x323c48b80bd0ac2 0x2bda021c2f9141e 0x10e17c80430d12 0x26ac2598bbb00f9) (w 0x37c18e816905e2 0x1a2428380a30d82 0x10c1f583c3005e 0x17bc38d886d0e7a)))) (q (q (q (w 0x215c07d81f50dea 0x88c0df88270fca 0x3c41c28275112e 0x244f9898b16be) (w 0x7400d854113aa 0x56432786011436 0x275401b89ff143a 0x1c4c580350a82)) (q (w 0x1e04289c3003a 0xa44ea802b0039 0x270c00389031316 0x87c23686088057) (w 0x18c423f8d0b011e 0x143c5278687013a 0x35c50d83750d2a 0x17241e68933005a))) (q (q (w 0x27fc300864f03be 0xdc4ff8857143a 0x6c004802913aa 0x1c48189f302b2) (w 0x742a580cf0056 0x234c1c18096800f 0x11bc088401b915e 0xa65808524803b)) (q (w 0x3762015cb5513b1 0x2d744ec402f820e 0xa6c6724035943e 0x1a2c11c82910c4e) (w 0x262201bc2a3062e 0x2632021c00109ae 0x2612030c10d0f5e 0x1a601c80011532))))))) (q (q (q (q (q (q (w 0x202c1148bab0441 0x41c20c89a7097e 0x18f436b88c313b2 0x4e438b853f0876) (w 0x233a01cc0390642 0x1bd4191867d082a 0x22140bb85771582 0xc464883510d6)) (q (w 0x209c4058a9d0452 0x16944d384bf0fca 0x14fc4be8107165e 0x22a44c789830c7a) (w 0x1bb4034803912f6 0x24003804300c2 0xe622689ec8007 0xc021c0010a8a))) (q (q (w 0xb244e74003800e 0x186000808d13f2 0x1a034c2c90361 0x105c1e8407d8a7e) (w 0x31fc595860f130e 0x1ddc3cc8831179e 0x13cc2f8882f104e 0x36c47b88890b92)) (q (w 0x37bc0818b3b01c6 0x8bc0aa8089039a 0x102042c2c9132a 0x38c0e688f70096) (w 0x21415f88d501ba 0x8bc16489d9132a 0x4e438b87f10876 0x74c06d87528083)))) (q (q (q (w 0x1044588017097e 0x184321843b045e 0x24298853f09ae 0x1c38b81390006) (w 0x184034843a8083 0xb244e5404b8272 0x135c025406193d6 0x151445a404b8a7e)) (q (w 0xc00380410096 0x1060c688188007 0x1c00080031311 0x2d743d78a0a8007) (w 0x5ba025c001139e 0x2bec59c84ef057a 0xe140158acd132a 0x12c3d78a4b16ba))) (q (q (w 0x14fc1f285310fe2 0x1ebc4e2402b83e2 0x14fc01589b516ba 0x15145ab833a8057) (w 0x2165a982e880d3 0xac4e5873900d1 0x230a015c5450a7e 0xac034c8b90dae)) (q (w 0x740a3402b8002 0x13a403781f1144e 0x273c083801d9766 0x23603781f11346) (w 0x7603781f10039 0x2cec47b80411111 0x17544ca4041820e 0x1040a3801d0ede))))) (q (q (q (q (w 0x1bc0f8802d04ea 0x2762020c81906ea 0x1bc0f880410d5e 0x14c429f87f10056) (w 0x23e36b808c8083 0x14c43f88041006a 0x10629f802b0002 0x34447a818d110d)) (q (w 0x271440c8375005a 0x26d400d8b5d020e 0x14fc0158041138e 0xca471c86b68037) (w 0x14d4007876f0d46 0xcc02b85ab0b3a 0x198438488190d0e 0x26e4037802f11b2))) (q (q (w 0x1ce404285451396 0x151429f801b1396 0x6e00080690056 0x2712015c6d70095) (w 0xd2016c9b516ba 0x10c29f87af0056 0xac30c88c28057 0x2ec09787048057)) (q (w 0x183c444867d031a 0x17441788391aca 0x2734022822f11ee 0x740838b3b01ea) (w 0x76321806f03e2 0x744ca82c9133d 0x6c0008055011a 0xc03e80090056)))) (q (q (q (w 0x417980070e12 0x1fc4047401d800e 0x4298801d005a 0x2400380030056) (w 0xb24501401d80fa 0x74016c9c713b2 0xc015801b00fa 0x18200ec009000e)) (q (w 0x15144dc402f8a8a 0x6c00e807d005e 0xc00480070056 0x1524003800100d2) (w 0xe003854d000e 0x265a003c07b021d 0x37e407940098006 0x1a2c04d401b8e32))) (q (q (w 0x1c64327801b0d82 0x7613180b88037 0x27a400181750011 0xae36c80038006) (w 0x1312017c07f01d1 0x5c400440338b72 0x1d7a001c0030056 0x2762004c77d0b6e)) (q (w 0x1222015c00300da 0x7b413e8435066a 0x1434625803f047e 0x116c056864b0a62) (w 0x1bc39e879910a6 0x11cc42e877700ca 0xd60018dfb01ea 0xfe00180ff0569)))))) (q (q (q (q (q (w 0xa020c6d10005 0x13cc00440438daa 0x272c06689c88013 0x7bc0a340458006) (w 0x2c140e3404b80d6 0x27dc03689e880ab 0x300a02ec00313b2 0xa2424f82230d96)) (q (w 0x98c2b98321074a 0x226c02c846a80c3 0x184a025c04b028e 0x119c21c843d0fbe) (w 0x13c23580590062 0x102420982d51136 0x1c40f888e70096 0x27dc0a7898f149e))) (q (q (w 0x18428685fd143e 0x2cfc42e877708b6 0x15cc00186df10b6 0x1744f4851b04c6) (w 0x280a018c45b141a 0x5400c89d905d6 0x287c2fe870f0a76 0x28342b9826313d2)) (q (w 0x214c22d80410062 0x6200ac0030dbe 0x293a00cc70f0a1e 0x27da018c979029e) (w 0xc428d870b019a 0xc6001845b143e 0x287c1bf801912f1 0x116c0018a0d0062)))) (q (q (q (w 0x1b5400180150da2 0x10f45fe40158006 0x104c13e842b04a6 0x1a1c5278d0b0452) (w 0x21743cc806f0c96 0x1a84059401988e6 0x30c6f58497001e 0x1c440d188a1075a)) (q (w 0xc646d89830b52 0x2b432580650b79 0x1cfc3bb806f08b6 0x1cf4117830d0f32) (w 0x12e001847310ba 0x231443d8e1d00b5 0x32c293809a809f 0x13e388804f0b52))) (q (q (w 0xd5c0c6868f0525 0x23c444285a91bb6 0x7640f7804f177a 0x1cfc129804b039a) (w 0x217439e87990062 0xfc001801908e6 0x27dc501804b03e2 0x17450f8a0d0032)) (q (w 0xc00a864b0082 0xc602089e908b6 0x116c00c853b0059 0x287c01889e90006) (w 0x10c00a8041141a 0x32d408481ec802b 0x14c30582cf036a 0x143442b86010c9e))))) (q (q (q (q (w 0x15cc200801c8033 0x13e03089e88063 0x216c52e806b0011 0x13e027898e8013) (w 0x24501822f013d 0x239c483850d0032 0x116c01f826f0056 0x27a44d88a17131e)) (q (w 0x1cf43cc806f0c96 0x11cc4298a3710ba 0x3a00cc003009e 0xf0447384ab007a) (w 0x14ec01689d910ae 0x10400a845b0bb2 0x3fc408402b8e32 0x142c00d403d8006))) (q (q (w 0x37ec0ea889b107a 0x14ec01689d9020e 0xac483803d11ce 0x27a4027801913ee) (w 0x283400a845b131e 0x226a00cc0030082 0xc5c0048411005e 0x25e400e84470dbe)) (q (w 0x116c28688e7029e 0x11401889e90ae6 0x283422d8ab916ba 0x1cca004c9f70006) (w 0x2ddc5fb401b8472 0x74083801b12f2 0x244f4853b13b2 0x28342b9838508b6)))) (q (q (q (w 0x2c5c52f40098006 0x53c20086230046 0x14bc42b857313b2 0x118454a401b8c02) (w 0x41c3998229173a 0x285c14189790036 0x241c0eb89e91362 0x283422d85730012)) (q (w 0xd2004c3850006 0xf0c2238a031bce 0x384c4738bcf0096 0x1744fb803f03e2) (w 0x1ddc325838508b6 0xc239885d120e 0x14ec1cb89d88037 0xc00484730036))) (q (q (w 0x10400a801913d2 0x6c0eb829c8037 0x214c3bb8a3719ee 0x24056847310ba) (w 0x116c00c83e5070a 0x1b5402080150006 0x241400186d30006 0x226426c40098006)) (q (w 0x1e5fa8006802b 0x27da00cc263138e 0x283200dca1f0156 0x82200ec041009e) (w 0x239c02b87010b3a 0x17f4108844b0d86 0x1124131840f148e 0x1b7c42e873d138e))))))))) (q (q (q (q (q (q (q (q (w 0x27a40018a0d0ae6 0x2400e8041143e 0x263c2538018803b 0x283400489c70892) (w 0x15e438040198082 0xce4637802b86ea 0xfb2016c10703e2 0x2a743e685210056)) (q (w 0xf0c01687b7151a 0x41c309835b0b6e 0x1b0c365853d13b2 0x7c4131840f0c6e) (w 0x287c00e863b0032 0x283400489c70892 0x150c4fb40198082 0x1044e38019003b))) (q (q (w 0x1044f440198012 0x6600186d50032 0x263a015c85702fd 0x280a016c0030116) (w 0x246402b802b108a 0x41c6bc88e70cae 0x28344e3853d13b2 0x271c016801d0006)) (q (w 0x6600c80090082 0x6600c8aeb0005 0x28b400c80410e15 0x263a00cc0030032) (w 0x744e3401b8036 0x89c04081ec803b 0x62015c201064a 0x1a00cc0030da6)))) (q (q (q (w 0x263c4f48263043a 0x10400489c7141a 0x2d7466b89e8800f 0x6400489c7000e) (w 0x1e00186d50082 0x1a015c5090055 0x27a2003c0030da6 0x1c0218041003a)) (q (w 0x155c00140078012 0x14f44f4401d8012 0xbe2d88002805b 0x17741148519001d) (w 0xac39e84cd1702 0x112442b889b101e 0x1dbc56a8dab10fe 0x263c0178a0309f2))) (q (q (w 0x27a4063810716ba 0x1bb4483802d13b2 0xc55c88e7138e 0xae10289c6801f) (w 0x36ac65285c706e1 0x13e43b7882718de 0x6ec728802f071a 0xac4ec80c7020e)) (q (w 0x27dc376800f03b2 0x1c00c8009003a 0x241400186d50082 0x2603c80078006) (w 0x2b52007c8df0005 0xf8a004c0030012 0x2fd4077835504ba 0x17200cc32f0a2a))))) (q (q (q (q (w 0x1c2a0854b0da2 0x15200ec0030a62 0x151c00e402b8b46 0x152c3a4401d800e) (w 0x2400e864b000e 0x19ca001c00f0006 0x210a003c0030242 0x4c56a40098006)) (q (w 0x244f2400f8006 0x3c00983e68013 0x3c00eca1d0006 0x14fc36d8754805b) (w 0x1d546c8802d0002 0xbe016853f0002 0x295451b8b6d07ed 0x1fa409640318006))) (q (q (w 0xf60018240806b 0x16ca01fc0030695 0xc1a640418006 0x116001834e8087) (w 0x462025c0030225 0xc08f404f8006 0x156001812880a7 0xeca02bc003064d)) (q (w 0xc2da40598006 0x17600184a280b7 0x18a032c0030b81 0xc2e140638006) (w 0x19e001806680d7 0x1da036c00300e9 0xc2fd40718006 0x1de001865080eb)))) (q (q (q (w 0x196a03cc0030ca9 0xc1a2407b8006 0x1fe001843280fb 0x1ad2040c0030d59) (w 0xc36240858006 0x23600182588117 0x242047c00306e5 0xc38640918006)) (q (w 0x26e0018672812f 0xaaa04ec0030161 0xc401409f8006 0x28e00185f88143) (w 0xcca009c0030025 0xc07040ad8006 0x26600180988163 0xab2059c0030d39))) (q (q (w 0xc08a40b98006 0x32e00186a68187 0xd8a066c0030239 0xc09140cf8006) (w 0x34e00180ea81a3 0x9a06bc0030479 0xc02640278006 0x36e001823a809b)) (q (w 0x8d2008c0030021 0xc19540dd8006 0x38600186ee81bf 0xcda071c0030905) (w 0xc05740e58006 0x20e0018082815f 0x45a073c0030b31 0x76c37d40038006)))))) (q (q (q (q (q (w 0x2fc22984e481d3 0xc205fc5db0d3e 0x7b2018ca3716e6 0x1c5406c40d181a2) (w 0x3ae017855c81b3 0x22fa077c2e91435 0xd421640f38a8a 0x156409240358fd6)) (q (w 0x15c50d807104ba 0x17207ac0e101ae 0xde01b802306ca 0x154c2a4812504ba) (w 0x15c017800f01ea 0x3d607080d70026 0xd607a800f0069 0x35c04780df03d9))) (q (q (w 0x4c0738069011f 0xbc0d889ce81bf 0x4c1f340f58026 0x51402f81ae81f7) (w 0x6940a9815107de 0x2e6407d862b034e 0x61426084a10ace 0x209c3c1843f0996)) (q (w 0x156c58387cd0ede 0x27cc47185850736 0x38c07883751352 0xd407a80df0022) (w 0x18c29887f1001e 0x35c2ac812504ba 0xda02fc0e100ae 0x49412e805f0a92)))) (q (q (q (w 0x4c02b802f0ab2 0x7201bc0e101ae 0x7600780370a8a 0x33245118095080d) (w 0x156c43484a114d2 0x235c37a84c10b76 0x2bec59c87f11332 0xdd430283490b0a)) (q (w 0x4407180f101c2 0xd400e80f501be 0x116c07180f1095e 0x974031813f01d6) (w 0x37c07a801d024a 0x156402b80d7006a 0xb040c3403781c2 0x2b7c43584a10df2))) (q (q (w 0x156c4138a9d0b7e 0xe6c00680330916 0x27dc4f481b311ce 0x97403180371362) (w 0xbc3028559024a 0x3841ba80d700ae 0xd400880e301e2 0x3606f80f5003a)) (q (w 0x15c04580c303d9 0x74004403381c6 0x2600680d9001e 0xcc454833d119d) (w 0xdd40738003011e 0xd407a800901c2 0x2b7c0ad83408013 0x1dbc3bb8a37105e))))) (q (q (q (q (w 0x11ec3cf87f9099e 0xc0c17f82fb0b0a 0x362c284230722 0xb4009854d00d1) (w 0x2204562848c801f 0x76016801310ca 0xce4d186d71361 0x1fc4008800d0071)) (q (w 0xcc004800f0a62 0x3600980f5003a 0xa0201ac5850071 0x26e4114806f0c86) (w 0x4c464803113da 0x24016854901ea 0x271c1c889f68063 0x297401a8030806f))) (q (q (w 0x1f343e787d315e2 0xcc00680370992 0x14c43f880130cc2 0x3c07a802d0a92) (w 0x3082006c01d0012 0x1d4053826d0102 0xbc032805d015a 0x3409880090026)) (q (w 0x1514009800f027e 0xf0c02e4009805a 0x2400982ec801b 0x245e9400f8db2) (w 0x3c0098a0d001e 0x263c00982a90013 0x2601684d70012 0x3e050807f03d9)))) (q (q (q (w 0x4e027805503d9 0x7602a80db007d 0x740f6804f0145 0x22fc03e801d81ce) (w 0x15c36889d5000e 0x15c00e40078012 0x1e00387c4803b 0xb62c38a571ac9)) (q (w 0x5940f684e71811 0x534078804b00a6 0xbe191808703fa 0x1141b580dd0045) (w 0x3940f6804b010a 0x52428981728047 0x14e402882a71586 0x2c402d81ed049a))) (q (q (w 0x2bc051807100a6 0x2402e8075015a 0x7b402080a68063 0x39c02b807906aa) (w 0xd6066809a8067 0xf8c016802f112d 0x18c1b2841911c6 0x39c2a580231386)) (q (w 0x1d402e89ff1316 0x22fa011c009117e 0x3c4637402d806a 0xe9c01880a30b6e) (w 0xb447185870372 0x22fc02e83c30046 0x2b2011c98b0022 0x27cc011807d01aa))))))) (q (q (q (q (q (q (w 0xbd400480070da2 0x39c001800e800f 0x30c068400380ae 0x19fc5fc8a22801f) (w 0x2822011c58d083e 0x27cc03e86d700c2 0x9c36888bf13ca 0x2e2003c009000e)) (q (w 0xb603d8089031e 0xbe073800f0135 0x244e6815711b5 0x234c67688268063) (w 0xde28185f311aa 0x1f541e180c907dd 0x2c1c011805d1992 0x2e8446983470ab6))) (q (q (w 0x8e00889911866 0x30c446e827f0de9 0x171414c80230dae 0x186401880370b76) (w 0x152427a80010022 0x2dcc02d40238fe2 0x12fc54e822910d6 0x8944678101112a)) (q (w 0x260c4c2897d1152 0x13d42a481930046 0x1c000853f0a9a 0x4a011c009005e) (w 0x4b2018c35704c2 0x1a011c0070046 0x1c3d7802301da 0x8c08680068047)))) (q (q (q (w 0x2403e85e08047 0x1c01180010a9a 0xde49f85768047 0x12141bd841b0305) (w 0xe62c785811af6 0x1c0008023075d 0x1e36c8007025a 0x8e02b80310135)) (q (w 0x932018c547000d 0x27fa020c09701f2 0x1c4ee86d10a8a 0x3ca025c6d90012) (w 0x1c36881990062 0x24413189768063 0x1fc0f6851517ea 0x2402b80e70106))) (q (q (w 0x354c0938ad0809f 0x262a028c13f1386 0xadc1f34053944a 0x7403889d50832) (w 0x15142a189c3009e 0x1794077870f0096 0x10200ec3e5000e 0x1064037860701e2)) (q (w 0x275404f89c307be 0x1640268545011a 0x1c3c09f853b0b46 0x1444ea40418012) (w 0x13629d85450096 0x1794077804b0082 0x1060038543003a 0x150c020802b0099))))) (q (q (q (q (w 0x1c2f280ef003a 0x740558052803b 0x179436880ef0062 0x127c092401d800e) (w 0x2824038825f04c6 0x192431e804f01ce 0x15142a189c300ae 0x3bc0cc801d0c76)) (q (w 0x1b4402580070bca 0x3c00c81ec803b 0x1d4031401981ce 0x3c00c80db008a) (w 0x3e003803b01ce 0x244200cc543000d 0x9c4249402b89d6 0xac13940418832))) (q (q (w 0x1f3c1728a4315c6 0x3a424982550f96 0xae1e6804b0606 0x1164e18b4b0ad9) (w 0xac08285cd0029 0x1c2f286b1083a 0x2442015c3cd0062 0x290c57187070986)) (q (w 0x1e7c18387cb0f9e 0x1bc09b89870072 0x8c201cc3cd0d02 0x143b6854f0986) (w 0x1360258419028a 0xe468182fb1b95 0x1bc025804d130e 0x540024039879a)))) (q (q (q (w 0x41401c85cd0a9e 0x16042c7802b008a 0x1bc4d480070bca 0x1b444e184190062) (w 0x95200ac04b0d02 0x1e7c23d87d705ca 0xf3409b89870e56 0x2fb407b810509f6)) (q (w 0x1e7c3e68e468057 0xdec34089871616 0x32fa01cc3cd159a 0x514002876f0eae) (w 0xac2e685cb0072 0x2fb4020837b020a 0x1a041e68015159a 0x1bc4d480070bca))) (q (q (w 0x1b444e184190062 0xf7c00780190096 0x14ec4ea803b1316 0x74018813f000e) (w 0x1636889030fe2 0x2e003800b0889 0x27546a98591198d 0x14ec00ac8e3027e)) (q (w 0x262c04e82151c4e 0x73c00c89c30016 0x1c481800511c6 0x7436880310096) (w 0x7b2002c0070a8a 0x2a40cf80bf014a 0x28243a78063016e 0x15c02286d701e2)))))) (q (q (q (q (q (w 0x15e4008800703f6 0x1e429d89d50bb2 0xae00385430066 0x1bec35880471895) (w 0x2f42d080a88073 0xdd401c88970176 0x444d485d9159a 0x7ec0d080771316)) (q (w 0x1c2a189c30066 0x2dc01e80428073 0x392c13481ed00c6 0xe41e1835b0042) (w 0x2fb4078810501ee 0x270c03784190056 0x1e40fd80330a86 0x14ec4ea80570bb2))) (q (q (w 0x1dc4c58011000e 0x3456640218342 0x238c1c5802b8b22 0x262c4ea80110042) (w 0x1c0d080770a76 0xc400380050a8a 0x16025801d0da2 0x8632485431385)) (q (w 0x1c0258005001e 0x1924019400f8da2 0x1c00785431386 0x3e36880050096) (w 0xc4e18e270029 0x1c04e82150032 0x73c005898b0042 0xe47180071206)))) (q (q (q (w 0xe2c29d802b13a9 0xc069898b024e 0x4fc003800f11c6 0x12c00e86d10062) (w 0x6540038545000a 0x4f2001c6d90da2 0x1b4c50e40058e2a 0xc50640078006)) (q (w 0x15c13183568017 0x27da003c0070016 0x2f4a005c0030aaa 0x450689c70a92) (w 0x2762007c003000e 0x18aa00ac0030046 0x1e0c4358025168a 0x12fc0398b07153a))) (q (q (w 0x355c461838b112a 0x27a4017854d11ce 0x209c6b285f30db6 0x31c05a8c5f0182) (w 0x146c00887af143e 0x116c4af89b1142e 0x4506863d002a 0xc0078a03000e)) (q (w 0x14003400f8012 0x263c001800f13ee 0x43400340058006 0x53c04c4005800a) (w 0x1e00188c313b2 0x3e00180091405 0x2400286d500f9 0x542a88a1c802b))))) (q (q (q (q (w 0x1e00189c7000e 0x27dc2ab800b1439 0x276400189c7000e 0x340c140078006) (w 0x16c035837501e2 0x264461806f0022 0xd6a005c0050006 0x19c00983d904ce)) (q (w 0x2c4c7805b007e 0xc003814f00ae 0x263a003c00313b2 0x2e00188c3004e) (w 0x24001807d13ed 0x146c003400d800a 0x5600185748027 0x257c01a81b30a3d))) (q (q (w 0x1b7c4298a55002a 0x27a400689f71186 0x287450186470daa 0x140018013000e) (w 0x110467e400d8012 0x1400384190c8e 0x1b542a389e8802b 0x66001800d143a)) (q (w 0x760018543138d 0x2b943ff849309ed 0x3dc0248c4b0e4a 0x1eec11681450882) (w 0x1bc20c8dfb0126 0x4414f801d1222 0x1f543bb8799167e 0x1b7c42e885310b6)))) (q (q (q (w 0x342f280191186 0x287432386d513d2 0x285c4d88a03131e 0x240018007000a) (w 0x1f42a688c2801b 0x2400280030a62 0x460068003003e 0x3400880011869)) (q (w 0x461f2800d8006 0x1a00cc0270019 0x44005401d806e 0x3422d80b28017) (w 0x545898b98803f 0x257c0378c530882 0x2cfc483801f138e 0x6c3bb8a550eae))) (q (q (w 0x2174429885b0196 0x191c36a86df00fa 0x3c50b89b1143a 0xc002800b000e) (w 0x3e00680110012 0x5c44d40018002 0xb40678b63018e 0x1400387171406)) (q (w 0x34009800f0006 0xdd401240118012 0x13a4277878300b6 0x74062880f0452) (w 0x85c4d384bf0052 0x446ab88e70366 0x1c5c0368907039a 0x257c324805718aa)))))))) (q (w 0x26c45018a0d13ee 0x4e4037845b0fe2 0x2c00c8007001e 0x140098003001a) (w 0x46af80010012 0x151400740058006 0x461a4005800a 0x50006))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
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
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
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
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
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
  have good : Claims4 f s2756114 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3692,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z811,Z4146,Z811,Z811⟩,Z1656,(R u121 Z2516 121)⟩,⟨⟨Z180,Z3899,Z180,Z180⟩,(R Z1015 u28 28),(R u37 Z1879 37),Z2771⟩,⟨⟨Z472,Z3975,Z472,Z472⟩,Z1196,(R u120 Z2049 120),(R Z3207 u122 122)⟩,⟨⟨Z692,Z4070,Z692,Z692⟩,Z1511,Z2335,Z3454⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3752,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 (R u65 Z862 65) 85),Z1732,(R Z2589 u122 122)⟩,⟨⟨Z287,Z3920,Z287,Z287⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1909 37),(R u120 Z2839 120)⟩,⟨⟨Z501,Z3997,Z501,Z501⟩,(R u120 Z1226 120),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3319⟩,⟨⟨Z724,Z4088,Z724,Z724⟩,Z1536,Z2370,Z3522⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3813,(R u1 Z90 1),(R u1 Z90 1)⟩,Z926,Z1773,Z2655⟩,⟨⟨(R Z349 u69 69),Z3938,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1086 21),(R u37 Z1960 37),(R u120 Z2911 120)⟩,⟨⟨Z567,(R Z4016 u127 127),Z567,Z567⟩,Z1319,(R u108 Z2253 108),Z3351⟩,⟨⟨(R Z771 u75 75),Z4109,(R Z771 u75 75),(R Z771 u75 75)⟩,Z1552,Z2388,Z3606⟩⟩,⟨⟨⟨Z151,Z3868,Z151,Z151⟩,(R u91 Z970 91),Z1834,(R u120 Z2684 120)⟩,⟨⟨Z406,Z3956,Z406,Z406⟩,(R u21 Z1133 21),(R u101 Z1999 101),(R u108 Z3095 108)⟩,⟨⟨Z648,Z4038,Z648,Z648⟩,(R u21 Z1455 21),Z2276,Z3418⟩,⟨⟨Z788,Z4127,Z788,Z788⟩,(R u91 Z1596 91),(R Z2429 u127 127),Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3710,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z815,Z4151,Z815,Z815⟩,(R u37 (R u1 Z1672 1) 37),Z2554⟩,⟨⟨Z186,Z3907,Z186,Z186⟩,(R Z1037 u92 92),(R u101 Z1890 101),(R u120 Z2791 120)⟩,⟨⟨Z476,Z3981,Z476,Z476⟩,Z1213,(R u120 Z2056 120),(R u120 Z3301 120)⟩,⟨⟨Z697,Z4074,Z697,Z697⟩,Z1515,Z2343,Z3498⟩⟩,⟨⟨⟨Z61,Z3760,Z61,Z61⟩,Z883,Z1751,Z2594⟩,⟨⟨Z293,Z3925,Z293,Z293⟩,(R u85 Z1064 85),(R u37 Z1913 37),(R u120 Z2889 120)⟩,⟨⟨Z505,Z4001,Z505,Z505⟩,(R u121 Z1268 121),(R u108 Z2154 108),Z3324⟩,⟨⟨Z743,Z4097,Z743,Z743⟩,Z1540,Z2374,Z3546⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3823,(R u1 Z103 1),(R u1 Z103 1)⟩,Z930,Z1799,Z2663⟩,⟨⟨Z369,Z3942,Z369,Z369⟩,(R u85 Z1106 85),(R u37 Z1970 37),(R u121 Z2942 121)⟩,⟨⟨(R u108 Z604 108),Z4022,(R u108 Z604 108),(R u108 Z604 108)⟩,(R (R Z1337 u92 92) u122 122),(R u108 Z2257 108),Z3376⟩,⟨⟨(R Z775 u75 75),Z4114,(R Z775 u75 75),(R Z775 u75 75)⟩,Z1561,Z2392,Z3613⟩⟩,⟨⟨⟨Z158,Z3876,Z158,Z158⟩,(R u91 Z980 91),(R Z1843 u44 44),(R u120 Z2690 120)⟩,⟨⟨(R u65 Z441 65),Z3961,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1156 85),Z2016,(R u121 Z3150 121)⟩,⟨⟨Z656,Z4042,Z656,Z656⟩,(R u85 Z1482 85),(R (R Z2299 u41 41) u61 61),Z3428⟩,⟨⟨Z792,(R Z4132 u127 127),Z792,Z792⟩,(R Z1627 u28 28),Z2439,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3716,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z820,Z4157,Z820,Z820⟩,(R u101 (R u65 Z1704 65) 101),(R (R Z2565 u49 49) u58 58)⟩,⟨⟨Z192,Z3911,Z192,Z192⟩,(R Z1041 u92 92),(R u101 Z1895 101),(R u120 Z2795 120)⟩,⟨⟨Z486,Z3987,Z486,Z486⟩,(R u120 Z1218 120),(R u121 Z2100 121),(R u120 Z3305 120)⟩,⟨⟨Z712,Z4079,Z712,Z712⟩,Z1520,Z2348,Z3509⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3776,(R u65 Z65 65),(R u65 Z65 65)⟩,Z899,Z1756,(R Z2641 u123 123)⟩,⟨⟨Z308,Z3929,Z308,Z308⟩,Z1076,(R u101 Z1934 101),(R u120 Z2900 120)⟩,⟨⟨Z510,Z4006,Z510,Z510⟩,(R u121 Z1280 121),Z2170,Z3328⟩,⟨⟨Z748,(R Z4101 u127 127),Z748,Z748⟩,Z1544,Z2378,Z3564⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3854,(R u65 Z126 65),(R u65 Z126 65)⟩,Z934,Z1809,Z2675⟩,⟨⟨Z378,Z3948,Z378,Z378⟩,(R u85 Z1110 85),(R u101 Z1985 101),(R u59 (R u57 Z3000 57) 59)⟩,⟨⟨Z619,Z4026,Z619,Z619⟩,(R u91 Z1378 91),(R u108 Z2263 108),Z3385⟩,⟨⟨Z780,Z4118,Z780,Z780⟩,(R Z1575 u27 27),Z2408,Z3617⟩⟩,⟨⟨⟨Z164,Z3881,Z164,Z164⟩,Z995,Z1851,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z459,Z3966,Z459,Z459⟩,(R u85 Z1169 85),Z2026,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z668 u69 69),Z4047,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u85 Z1493 85),(R u101 Z2317 101),Z3434⟩,⟨⟨Z796,Z4136,Z796,Z796⟩,(R (R Z1631 u28 28) u64 64),(R Z2457 u44 44),Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3746,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z829,(R Z4161 u127 127),Z829,Z829⟩,Z1726,Z2577⟩,⟨⟨(R Z272 u5 5),Z3916,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1049 21),Z1905,Z2824⟩,⟨⟨Z495,Z3993,Z495,Z495⟩,Z1222,Z2112,(R u120 Z3310 120)⟩,⟨⟨Z720,Z4083,Z720,Z720⟩,Z1529,Z2361,Z3515⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3783,(R u65 Z70 65),(R u65 Z70 65)⟩,Z922,Z1761,(R Z2646 u123 123)⟩,⟨⟨Z334,Z3933,Z334,Z334⟩,(R u21 Z1080 21),(R u101 Z1941 101),(R u120 Z2907 120)⟩,⟨⟨Z519,Z4012,Z519,Z519⟩,(R (R (R Z1311 u25 25) u28 28) u58 58),(R (R Z2222 u75 75) u123 123),Z3335⟩,⟨⟨Z760,Z4105,Z760,Z760⟩,Z1548,Z2383,Z3570⟩⟩,⟨⟨⟨Z141,Z3862,Z141,Z141⟩,Z946,Z1814,(R u120 Z2680 120)⟩,⟨⟨Z402,Z3952,Z402,Z402⟩,Z1129,(R u101 Z1995 101),(R u59 (R u57 Z3011 57) 59)⟩,⟨⟨(R Z643 u5 5),Z4032,(R Z643 u5 5),(R Z643 u5 5)⟩,(R (R (R u91 (R Z1392 u75 75) 91) u92 92) u123 123),(R u108 Z2268 108),Z3399⟩,⟨⟨Z784,(R Z4123 u127 127),Z784,Z784⟩,(R u91 Z1584 91),Z2415,Z3632⟩⟩,⟨⟨⟨Z175,Z3895,Z175,Z175⟩,(R Z1010 u28 28),(R u37 Z1873 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z465,Z3971,Z465,Z465⟩,Z1182,(R u120 Z2043 120),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z677,Z4066,Z677,Z677⟩,Z1503,Z2329,Z3445⟩,⟨⟨Z806,Z4141,Z806,Z806⟩,Z1642,(R u108 Z2462 108),Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3694,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z812,(R Z4147 u127 127),Z812,Z812⟩,(R Z1657 u92 92),Z2537⟩,⟨⟨Z181,Z3901,Z181,Z181⟩,Z1019,(R u37 Z1880 37),(R Z2776 u56 56)⟩,⟨⟨Z473,Z3978,Z473,Z473⟩,Z1199,Z2050,(R Z3209 u122 122)⟩,⟨⟨Z693,Z4071,Z693,Z693⟩,Z1512,Z2340,Z3458⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3756,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u85 (R u65 Z868 65) 85),Z1734,(R Z2591 u122 122)⟩,⟨⟨Z288,Z3921,Z288,Z288⟩,(R u85 Z1060 85),(R u37 Z1910 37),(R u120 Z2842 120)⟩,⟨⟨Z502,Z3998,Z502,Z502⟩,(R u120 Z1227 120),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3321⟩,⟨⟨Z736,Z4089,Z736,Z736⟩,Z1537,Z2371,Z3524⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3816,(R u1 Z92 1),(R u1 Z92 1)⟩,Z927,Z1791,Z2657⟩,⟨⟨(R Z352 u69 69),(R Z3939 u127 127),(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1103 85),(R u37 Z1961 37),(R u121 Z2939 121)⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4017,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,Z1322,(R u108 Z2254 108),Z3372⟩,⟨⟨(R Z772 u75 75),Z4111,(R Z772 u75 75),(R Z772 u75 75)⟩,Z1553,Z2389,Z3608⟩⟩,⟨⟨⟨Z152,Z3873,Z152,Z152⟩,(R u91 Z971 91),(R Z1839 u44 44),(R u120 Z2685 120)⟩,⟨⟨(R u1 Z408 1),Z3958,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1140 21),(R u101 Z2000 101),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨Z650,Z4039,Z650,Z650⟩,(R u21 Z1461 21),(R u37 Z2278 37),Z3422⟩,⟨⟨Z789,Z4128,Z789,Z789⟩,(R Z1603 u127 127),(R Z2432 u127 127),Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3712,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z817,Z4152,Z817,Z817⟩,(R u101 (R u65 Z1692 65) 101),Z2560⟩,⟨⟨Z187,Z3908,Z187,Z187⟩,Z1038,(R u101 Z1891 101),(R u120 Z2792 120)⟩,⟨⟨Z478,Z3982,Z478,Z478⟩,(R u120 Z1215 120),(R u120 Z2057 120),Z3302⟩,⟨⟨Z701,Z4076,Z701,Z701⟩,Z1516,Z2344,Z3500⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3762,(R u65 Z62 65),(R u65 Z62 65)⟩,Z894,Z1752,Z2630⟩,⟨⟨(R Z296 u69 69),Z3926,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1066 85),(R u37 Z1915 37),(R u120 Z2893 120)⟩,⟨⟨Z506,Z4002,Z506,Z506⟩,(R u121 Z1271 121),(R u108 Z2156 108),Z3325⟩,⟨⟨Z745,Z4098,Z745,Z745⟩,Z1541,Z2375,Z3547⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3824,(R u1 Z104 1),(R u1 Z104 1)⟩,Z931,Z1800,Z2667⟩,⟨⟨Z372,Z3943,Z372,Z372⟩,(R u85 Z1107 85),(R u37 Z1971 37),(R u121 Z2943 121)⟩,⟨⟨(R u108 Z606 108),Z4023,(R u108 Z606 108),(R u108 Z606 108)⟩,(R (R Z1338 u92 92) u122 122),(R u108 Z2258 108),Z3380⟩,⟨⟨(R Z776 u75 75),Z4115,(R Z776 u75 75),(R Z776 u75 75)⟩,Z1562,Z2398,Z3614⟩⟩,⟨⟨⟨Z159,Z3878,Z159,Z159⟩,(R u91 Z982 91),(R Z1844 u44 44),(R u120 Z2691 120)⟩,⟨⟨(R u65 Z449 65),Z3962,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u85 Z1157 85),Z2018,(R Z3155 u127 127)⟩,⟨⟨Z660,Z4043,Z660,Z660⟩,(R u85 Z1487 85),(R u101 Z2304 101),Z3430⟩,⟨⟨Z793,Z4133,Z793,Z793⟩,(R (R Z1628 u28 28) u64 64),Z2444,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3733,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z822,Z4158,Z822,Z822⟩,Z1712,(R Z2567 u58 58)⟩,⟨⟨Z193,Z3912,Z193,Z193⟩,(R u21 Z1044 21),(R u101 Z1896 101),Z2797⟩,⟨⟨Z488,Z3988,Z488,Z488⟩,Z1219,(R u121 Z2102 121),Z3306⟩,⟨⟨Z717,Z4080,Z717,Z717⟩,Z1521,Z2354,Z3510⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3778,(R u65 Z67 65),(R u65 Z67 65)⟩,Z903,Z1757,(R Z2642 u123 123)⟩,⟨⟨(R Z323 u5 5),Z3930,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 Z1077 21),(R u101 Z1936 101),(R u120 Z2902 120)⟩,⟨⟨Z513,Z4007,Z513,Z513⟩,Z1288,(R (R Z2192 u41 41) u44 44),Z3331⟩,⟨⟨Z749,(R Z4102 u127 127),Z749,Z749⟩,Z1545,Z2379,Z3566⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3859,(R u65 Z127 65),(R u65 Z127 65)⟩,Z936,Z1810,Z2677⟩,⟨⟨Z379,Z3949,Z379,Z379⟩,(R u85 Z1111 85),(R u101 Z1986 101),(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨Z621,Z4027,Z621,Z621⟩,(R (R (R u91 Z1389 91) u92 92) u123 123),(R u108 Z2265 108),Z3386⟩,⟨⟨Z781,Z4119,Z781,Z781⟩,(R Z1579 u27 27),Z2409,Z3618⟩⟩,⟨⟨⟨Z172,Z3882,Z172,Z172⟩,Z1001,(R u108 Z1853 108),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z460,Z3968,Z460,Z460⟩,(R u85 Z1170 85),Z2029,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z669 u69 69),Z4048,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1496,(R u101 Z2320 101),Z3436⟩,⟨⟨Z797,Z4138,Z797,Z797⟩,(R (R Z1632 u28 28) u64 64),(R (R Z2458 u44 44) u64 64),Z3665⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3747,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z830,Z4165,Z830,Z830⟩,Z1727,Z2583⟩,⟨⟨Z284,(R Z3917 u127 127),Z284,Z284⟩,(R u21 Z1050 21),(R u37 Z1906 37),Z2826⟩,⟨⟨Z496,Z3994,Z496,Z496⟩,(R u120 Z1223 120),Z2117,(R Z3313 u127 127)⟩,⟨⟨Z721,Z4084,Z721,Z721⟩,Z1530,Z2362,Z3517⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3795,(R u65 Z71 65),(R u65 Z71 65)⟩,Z923,Z1763,Z2647⟩,⟨⟨Z335,Z3934,Z335,Z335⟩,(R u21 Z1082 21),Z1957,(R u120 Z2908 120)⟩,⟨⟨Z521,Z4013,Z521,Z521⟩,(R (R (R Z1312 u25 25) u28 28) u58 58),(R u108 Z2250 108),Z3337⟩,⟨⟨Z765,Z4106,Z765,Z765⟩,Z1549,Z2385,Z3598⟩⟩,⟨⟨⟨Z146,Z3863,Z146,Z146⟩,(R Z962 u27 27),Z1818,Z2681⟩,⟨⟨Z403,Z3953,Z403,Z403⟩,(R u21 Z1130 21),(R u101 Z1996 101),(R u59 (R u57 Z3013 57) 59)⟩,⟨⟨(R Z644 u5 5),(R Z4033 u127 127),(R Z644 u5 5),(R Z644 u5 5)⟩,(R (R u91 (R Z1393 u75 75) 91) u123 123),(R u108 Z2269 108),Z3412⟩,⟨⟨Z785,Z4124,Z785,Z785⟩,(R u91 Z1585 91),Z2417,Z3633⟩⟩,⟨⟨⟨Z177,Z3896,Z177,Z177⟩,(R Z1011 u28 28),(R u37 Z1874 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z469,Z3972,Z469,Z469⟩,Z1187,Z2044,Z3188⟩,⟨⟨Z678,Z4067,Z678,Z678⟩,Z1504,Z2330,Z3446⟩,⟨⟨Z807,Z4142,Z807,Z807⟩,(R Z1653 u92 92),(R u108 Z2472 108),Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3696,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z813,Z4148,Z813,Z813⟩,(R Z1658 u92 92),Z2541⟩,⟨⟨Z183,Z3903,Z183,Z183⟩,Z1028,(R u37 (R Z1888 u5 5) 37),(R Z2777 u56 56)⟩,⟨⟨Z474,Z3979,Z474,Z474⟩,(R Z1205 u56 56),(R u120 Z2051 120),(R Z3210 u122 122)⟩,⟨⟨Z694,Z4072,Z694,Z694⟩,Z1513,Z2341,Z3460⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3758,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 (R u65 Z873 65) 85),Z1735,(R Z2592 u122 122)⟩,⟨⟨Z290,Z3922,Z290,Z290⟩,(R u85 Z1061 85),(R u37 Z1911 37),(R Z2858 u127 127)⟩,⟨⟨Z503,Z3999,Z503,Z503⟩,(R u120 Z1228 120),(R (R Z2143 u44 44) u58 58),Z3322⟩,⟨⟨Z737,Z4090,Z737,Z737⟩,Z1538,Z2372,Z3525⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3817,(R u1 Z99 1),(R u1 Z99 1)⟩,Z928,Z1796,Z2661⟩,⟨⟨Z353,Z3940,Z353,Z353⟩,(R u85 Z1104 85),(R u37 Z1962 37),(R u121 Z2940 121)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4019,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,Z1331,(R u108 Z2255 108),Z3373⟩,⟨⟨(R Z773 u75 75),Z4112,(R Z773 u75 75),(R Z773 u75 75)⟩,Z1556,Z2390,Z3609⟩⟩,⟨⟨⟨Z155,Z3874,Z155,Z155⟩,Z972,(R Z1840 u44 44),(R u120 Z2686 120)⟩,⟨⟨(R u1 Z411 1),Z3959,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u21 Z1142 21),Z2009,(R u121 Z3137 121)⟩,⟨⟨Z651,Z4040,Z651,Z651⟩,(R u85 Z1475 85),(R u37 Z2285 37),Z3425⟩,⟨⟨Z790,Z4130,Z790,Z790⟩,Z1606,Z2435,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3713,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z818,(R Z4153 u127 127),Z818,Z818⟩,(R u101 (R u65 Z1698 65) 101),(R (R Z2562 u49 49) u58 58)⟩,⟨⟨Z190,Z3909,Z190,Z190⟩,(R Z1039 u92 92),(R u101 Z1892 101),(R u120 Z2793 120)⟩,⟨⟨Z479,Z3983,Z479,Z479⟩,Z1216,(R u121 Z2093 121),Z3303⟩,⟨⟨Z705,Z4077,Z705,Z705⟩,Z1518,Z2345,Z3503⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3763,(R u65 Z63 65),(R u65 Z63 65)⟩,Z896,Z1754,Z2636⟩,⟨⟨(R Z298 u69 69),Z3927,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1069 85),(R u101 Z1932 101),(R u120 Z2894 120)⟩,⟨⟨Z507,Z4003,Z507,Z507⟩,(R u121 (R u91 Z1274 91) 121),(R u108 Z2158 108),Z3326⟩,⟨⟨Z746,Z4099,Z746,Z746⟩,Z1542,Z2376,Z3548⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3825,(R u65 Z117 65),(R u65 Z117 65)⟩,Z932,Z1801,(R Z2668 u56 56)⟩,⟨⟨Z374,Z3944,Z374,Z374⟩,(R u85 Z1108 85),(R u37 Z1973 37),(R u121 Z2944 121)⟩,⟨⟨(R (R Z612 u75 75) u92 92),Z4024,(R (R Z612 u75 75) u92 92),(R (R Z612 u75 75) u92 92)⟩,(R Z1339 u122 122),(R u108 Z2259 108),Z3382⟩,⟨⟨Z777,Z4116,Z777,Z777⟩,Z1563,Z2402,Z3615⟩⟩,⟨⟨⟨Z160,Z3879,Z160,Z160⟩,Z985,Z1845,(R u120 Z2692 120)⟩,⟨⟨(R u65 Z450 65),Z3963,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1166 85),Z2020,Z3158⟩,⟨⟨Z663,Z4044,Z663,Z663⟩,(R u85 Z1488 85),(R u101 Z2311 101),Z3432⟩,⟨⟨Z794,Z4134,Z794,Z794⟩,(R (R Z1629 u28 28) u64 64),Z2450,Z3660⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3742,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z823,Z4159,Z823,Z823⟩,Z1723,Z2570⟩,⟨⟨Z258,Z3913,Z258,Z258⟩,(R u21 Z1046 21),(R u101 Z1898 101),Z2806⟩,⟨⟨Z491,Z3990,Z491,Z491⟩,Z1220,(R u121 Z2106 121),(R u120 Z3307 120)⟩,⟨⟨Z718,Z4081,Z718,Z718⟩,Z1525,Z2358,Z3512⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3780,(R u65 Z68 65),(R u65 Z68 65)⟩,Z920,Z1758,(R Z2644 u123 123)⟩,⟨⟨(R Z326 u5 5),Z3931,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u21 Z1078 21),(R u101 Z1937 101),(R u120 Z2903 120)⟩,⟨⟨Z516,Z4008,Z516,Z516⟩,Z1305,(R u108 Z2198 108),Z3333⟩,⟨⟨Z752,Z4103,Z752,Z752⟩,Z1546,Z2380,Z3568⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3860,(R u65 Z130 65),(R u65 Z130 65)⟩,Z942,Z1811,(R u120 Z2678 120)⟩,⟨⟨Z400,Z3950,Z400,Z400⟩,(R u85 Z1112 85),(R u101 Z1987 101),(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨Z622,Z4028,Z622,Z622⟩,(R (R (R u91 (R Z1390 u75 75) 91) u92 92) u123 123),(R u108 Z2266 108),Z3394⟩,⟨⟨Z782,Z4121,Z782,Z782⟩,(R u91 Z1580 91),Z2412,Z3619⟩⟩,⟨⟨⟨Z173,Z3885,Z173,Z173⟩,Z1002,(R u108 Z1862 108),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z462,Z3969,Z462,Z462⟩,(R u85 Z1171 85),(R Z2034 u56 56),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z670 u69 69),(R Z4049 u127 127),(R Z670 u69 69),(R Z670 u69 69)⟩,Z1500,(R u101 Z2322 101),Z3437⟩,⟨⟨Z804,Z4139,Z804,Z804⟩,Z1635,(R (R Z2460 u44 44) u64 64),Z3666⟩⟩⟩,⟨⟨⟨⟨Z35,Z3749,Z35,Z35⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z4166 u127 127),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1728,Z2586⟩,⟨⟨Z285,Z3918,Z285,Z285⟩,(R u21 Z1052 21),(R u37 Z1907 37),(R Z2829 u56 56)⟩,⟨⟨Z497,Z3995,Z497,Z497⟩,(R u120 Z1224 120),Z2135,Z3317⟩,⟨⟨Z722,Z4086,Z722,Z722⟩,Z1532,Z2365,Z3519⟩⟩,⟨⟨⟨Z87,Z3810,Z87,Z87⟩,Z924,Z1765,Z2650⟩,⟨⟨Z343,Z3935,Z343,Z343⟩,(R u21 Z1084 21),Z1958,(R u120 Z2909 120)⟩,⟨⟨(R Z538 u27 27),Z4014,(R Z538 u27 27),(R Z538 u27 27)⟩,(R (R Z1313 u25 25) u58 58),(R u108 Z2251 108),Z3339⟩,⟨⟨Z766,Z4107,Z766,Z766⟩,Z1550,Z2386,Z3599⟩⟩,⟨⟨⟨Z149,Z3864,Z149,Z149⟩,(R u91 Z967 91),Z1830,Z2682⟩,⟨⟨Z404,Z3954,Z404,Z404⟩,(R u21 Z1131 21),(R u101 Z1997 101),Z3052⟩,⟨⟨Z645,Z4035,Z645,Z645⟩,Z1447,(R u108 Z2271 108),Z3413⟩,⟨⟨Z786,Z4125,Z786,Z786⟩,Z1587,Z2421,Z3635⟩⟩,⟨⟨⟨Z178,Z3897,Z178,Z178⟩,(R Z1013 u28 28),(R u37 Z1875 37),Z2753⟩,⟨⟨Z470,Z3973,Z470,Z470⟩,Z1190,(R u120 Z2045 120),(R Z3205 u122 122)⟩,⟨⟨Z688,Z4068,Z688,Z688⟩,Z1507,Z2332,Z3447⟩,⟨⟨Z808,Z4143,Z808,Z808⟩,(R Z1654 u92 92),(R u108 Z2474 108),Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3708,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z814,Z4149,Z814,Z814⟩,(R u37 (R u1 Z1666 1) 37),Z2553⟩,⟨⟨Z184,Z3906,Z184,Z184⟩,(R Z1036 u92 92),(R u101 Z1889 101),(R u120 Z2790 120)⟩,⟨⟨Z475,(R Z3980 u127 127),Z475,Z475⟩,(R Z1206 u56 56),(R u120 Z2053 120),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z695,Z4073,Z695,Z695⟩,Z1514,Z2342,Z3467⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3759,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 (R u65 Z875 65) 85),Z1750,(R Z2593 u122 122)⟩,⟨⟨Z291,Z3923,Z291,Z291⟩,(R u85 Z1062 85),(R u37 Z1912 37),(R u120 Z2887 120)⟩,⟨⟨Z504,Z4000,Z504,Z504⟩,(R u121 (R u91 Z1265 91) 121),(R u108 Z2147 108),Z3323⟩,⟨⟨Z740,Z4093,Z740,Z740⟩,Z1539,Z2373,Z3545⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3820,(R u1 Z102 1),(R u1 Z102 1)⟩,Z929,Z1797,Z2662⟩,⟨⟨Z365,Z3941,Z365,Z365⟩,(R u85 Z1105 85),(R u37 Z1969 37),(R u121 Z2941 121)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4021,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R (R Z1336 u92 92) u122 122),(R u108 Z2256 108),Z3375⟩,⟨⟨Z774,(R Z4113 u127 127),Z774,Z774⟩,Z1557,Z2391,Z3610⟩⟩,⟨⟨⟨Z156,Z3875,Z156,Z156⟩,(R u91 Z979 91),(R Z1842 u44 44),Z2688⟩,⟨⟨(R u1 Z417 1),(R Z3960 u127 127),(R u1 Z417 1),(R u1 Z417 1)⟩,(R u21 Z1143 21),Z2011,(R u121 Z3138 121)⟩,⟨⟨Z654,Z4041,Z654,Z654⟩,(R u85 Z1481 85),(R u37 Z2291 37),Z3427⟩,⟨⟨Z791,Z4131,Z791,Z791⟩,Z1608,Z2437,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3715,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z819,Z4156,Z819,Z819⟩,(R u101 (R u65 Z1703 65) 101),(R (R Z2563 u49 49) u58 58)⟩,⟨⟨Z191,Z3910,Z191,Z191⟩,(R Z1040 u92 92),(R u101 Z1894 101),(R u120 Z2794 120)⟩,⟨⟨Z484,Z3984,Z484,Z484⟩,(R u120 Z1217 120),(R u121 Z2096 121),(R u120 Z3304 120)⟩,⟨⟨Z710,(R Z4078 u127 127),Z710,Z710⟩,Z1519,Z2346,Z3506⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3764,(R u65 Z64 65),(R u65 Z64 65)⟩,Z898,Z1755,Z2639⟩,⟨⟨Z305,Z3928,Z305,Z305⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1933 101),(R u120 Z2897 120)⟩,⟨⟨Z509,Z4004,Z509,Z509⟩,(R u121 (R u91 Z1277 91) 121),(R Z2168 u122 122),Z3327⟩,⟨⟨Z747,Z4100,Z747,Z747⟩,Z1543,Z2377,Z3550⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3830,(R u65 Z118 65),(R u65 Z118 65)⟩,Z933,Z1808,(R u120 Z2674 120)⟩,⟨⟨Z375,Z3946,Z375,Z375⟩,(R u85 Z1109 85),(R u37 Z1974 37),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z618,Z4025,Z618,Z618⟩,(R (R Z1340 u92 92) u122 122),(R u108 Z2261 108),Z3384⟩,⟨⟨Z778,Z4117,Z778,Z778⟩,Z1573,Z2404,Z3616⟩⟩,⟨⟨⟨Z161,Z3880,Z161,Z161⟩,Z989,(R u108 Z1849 108),Z2697⟩,⟨⟨(R Z455 u75 75),Z3964,(R Z455 u75 75),(R Z455 u75 75)⟩,(R u85 Z1167 85),Z2022,Z3178⟩,⟨⟨(R Z665 u69 69),Z4045,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u85 Z1490 85),(R u101 Z2316 101),Z3433⟩,⟨⟨Z795,Z4135,Z795,Z795⟩,(R Z1630 u64 64),(R (R Z2456 u44 44) u64 64),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3745,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z825,(R Z4160 u127 127),Z825,Z825⟩,Z1724,Z2573⟩,⟨⟨(R Z270 u5 5),Z3915,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1048 21),(R u101 (R Z1904 u69 69) 101),Z2823⟩,⟨⟨Z492,Z3992,Z492,Z492⟩,(R u120 Z1221 120),(R u121 Z2109 121),(R u120 Z3308 120)⟩,⟨⟨Z719,Z4082,Z719,Z719⟩,Z1527,Z2359,Z3514⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3782,(R u65 Z69 65),(R u65 Z69 65)⟩,Z921,Z1760,(R Z2645 u123 123)⟩,⟨⟨Z331,Z3932,Z331,Z331⟩,(R u21 Z1079 21),(R u101 Z1938 101),(R u120 Z2906 120)⟩,⟨⟨Z517,Z4011,Z517,Z517⟩,(R (R (R Z1310 u25 25) u28 28) u58 58),(R u108 Z2201 108),Z3334⟩,⟨⟨Z754,Z4104,Z754,Z754⟩,Z1547,Z2382,Z3569⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3861,(R Z139 u75 75),(R Z139 u75 75)⟩,Z943,Z1813,(R u120 Z2679 120)⟩,⟨⟨Z401,Z3951,Z401,Z401⟩,Z1128,(R u101 Z1988 101),(R u59 (R u57 Z3010 57) 59)⟩,⟨⟨(R Z639 u5 5),Z4031,(R Z639 u5 5),(R Z639 u5 5)⟩,(R (R (R u91 (R Z1391 u75 75) 91) u92 92) u123 123),(R u108 Z2267 108),Z3397⟩,⟨⟨Z783,Z4122,Z783,Z783⟩,Z1582,Z2413,Z3620⟩⟩,⟨⟨⟨Z174,Z3886,Z174,Z174⟩,Z1008,Z1867,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z463,Z3970,Z463,Z463⟩,Z1180,(R Z2035 u56 56),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z671,Z4065,Z671,Z671⟩,Z1501,Z2325,Z3439⟩,⟨⟨Z805,(R Z4140 u127 127),Z805,Z805⟩,Z1641,(R (R Z2461 u44 44) u64 64),Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3750,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z4167 u127 127),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1729,(R Z2588 u122 122)⟩,⟨⟨Z286,Z3919,Z286,Z286⟩,(R u21 Z1057 21),(R u37 Z1908 37),(R u120 Z2838 120)⟩,⟨⟨Z499,Z3996,Z499,Z499⟩,Z1225,(R (R (R Z2138 u41 41) u44 44) u58 58),Z3318⟩,⟨⟨Z723,Z4087,Z723,Z723⟩,Z1533,Z2369,Z3521⟩⟩,⟨⟨⟨Z88,Z3811,Z88,Z88⟩,Z925,Z1771,Z2651⟩,⟨⟨Z344,Z3937,Z344,Z344⟩,(R u21 Z1085 21),(R u37 Z1959 37),(R u120 Z2910 120)⟩,⟨⟨Z565,(R Z4015 u127 127),Z565,Z565⟩,(R (R Z1314 u28 28) u58 58),(R u108 Z2252 108),Z3341⟩,⟨⟨Z770,Z4108,Z770,Z770⟩,Z1551,Z2387,Z3602⟩⟩,⟨⟨⟨Z150,Z3866,Z150,Z150⟩,Z969,Z1831,Z2683⟩,⟨⟨Z405,Z3955,Z405,Z405⟩,(R u21 Z1132 21),(R u101 Z1998 101),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z647,Z4037,Z647,Z647⟩,(R u21 Z1449 21),(R u108 Z2275 108),Z3417⟩,⟨⟨Z787,Z4126,Z787,Z787⟩,(R u91 Z1591 91),Z2426,Z3639⟩⟩,⟨⟨⟨Z179,Z3898,Z179,Z179⟩,(R Z1014 u28 28),(R u37 Z1876 37),Z2770⟩,⟨⟨Z471,Z3974,Z471,Z471⟩,Z1193,(R u120 Z2047 120),(R Z3206 u122 122)⟩,⟨⟨Z689,Z4069,Z689,Z689⟩,Z1510,Z2333,Z3449⟩,⟨⟨Z809,Z4145,Z809,Z809⟩,(R Z1655 u92 92),Z2485,Z3691⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
private def s2720930 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 117661166649416) (lf 548869) (lf 548869)) (lf 7084346957107568115856) (lf 122609976631495) (lf 3440927)) (node (lf 113809185431687) (lf 68723839311901) (lf 14967038111) (lf 3514795)) (node (lf 7896026205551422750854) (lf 1859779) (lf 15906676909) (lf 13423018056)) (node (lf 125906229502117) (lf 14027432077) (lf 16577650871) (lf 14362673238))) (node (node (node (lf 78582687194285503361908741) (lf 14362173526) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 11363464596172608782356) (lf 136903762043033) (lf 3506485)) (node (lf 46732801122323) (lf 139100905906333) (lf 6913040483) (lf 3211631)) (node (lf 120409073901723) (lf 8412670172896167502018) (lf 140203773452495) (lf 10469531676)) (node (lf 1035927981531652230) (lf 14966972615) (lf 8389501021) (lf 126455917625396))) (node (node (node (lf 11208302727) (lf 16643981419) (lf 11208302727) (lf 11208302727)) (lf 11437233557518980268054) (lf 9224371956933029675162) (lf 3227973)) (node (lf 117108525670533) (lf 106115691405471) (lf 13208364209366475784230) (lf 3539321)) (node (lf 10551816850382935736334) (lf 118211393151111) (lf 1666398938913718322) (lf 13087522846)) (node (lf 3288703013) (lf 5839167571) (lf 1148553160883421374) (lf 136351656640566))) (node (node (lf 7379382255801213173892) (lf 4228341787) (lf 14832738461) (lf 3424597)) (node (lf 87421443301523) (lf 1581121) (lf 1646761) (lf 100065222246416)) (node (lf 1581201) (lf 1679555) (lf 16712114357) (lf 13422362659)) (node (lf 12819226791) (lf 1531270608053633044) (lf 3391749) (lf 14228676692)))) (node (node (node (node (lf 1597573) (lf 136352864600136) (lf 1597573) (lf 1597573)) (lf 3557187603) (lf 8191327264458147414166) (lf 3227941)) (node (lf 1543675923) (lf 139101174472891) (lf 140202699612375) (lf 3457381)) (node (lf 14563877015) (lf 55531042054213) (lf 139104127590605) (lf 15436284006)) (node (lf 1026919682631049348) (lf 15906611405) (lf 16712114393) (lf 1925288))) (node (node (node (lf 13221568645) (lf 139652339056726) (lf 13221568645) (lf 13221568645)) (lf 103915996881045) (lf 136903762026697) (lf 3473719)) (node (lf 46732801122309) (lf 1564735) (lf 1603340847750594628) (lf 3342703)) (node (lf 981886983952629915) (lf 1630279) (lf 1958125) (lf 126454307012636)) (node (lf 11879653541) (lf 14966972559) (lf 1139548161054703836) (lf 138550545711156))) (node (node (node (lf 13355901063) (lf 17046683755) (lf 13355901063) (lf 13355901063)) (lf 105015642742935) (lf 51132995575837) (lf 3457353)) (node (lf 7822122132367603810436) (lf 106115691307167) (lf 9076870067985174806694) (lf 3342715)) (node (lf 10671579279) (lf 8486466157489704943750) (lf 2007219) (lf 125354929586206)) (node (lf 12685025453) (lf 5839151123) (lf 8523817025) (lf 13087801408))) (node (node (lf 15944059559941) (lf 16845873339) (lf 139103053652125) (lf 3359063)) (node (lf 100615985504407) (lf 12953575613) (lf 909419) (lf 136349106503696)) (node (lf 417827) (lf 1794243) (lf 16443547861) (lf 15435874339)) (node (lf 16040452239) (lf 9003002018649834406084) (lf 3383707) (lf 15302418532)))) (node (node (node (node (lf 106662426886276) (lf 125358553464916) (lf 106662426886276) (lf 106662426886276)) (lf 12550840499) (lf 9076798001593970114710) (lf 3227943)) (node (lf 10134659219) (lf 106115557138605) (lf 14967087321) (lf 3408231)) (node (lf 1269787) (lf 55531042021381) (lf 1957999) (lf 16912679036)) (node (lf 10846928735012479320070) (lf 6376005711) (lf 114248139091603012690067514) (lf 100067638165556))) (node (node (node (lf 13221798021) (lf 136354743648356) (lf 13221798021) (lf 13221798021)) (lf 1098977826827436180) (lf 16711884953) (lf 3522875)) (node (lf 99516339626131) (lf 69823350956087) (lf 15906676933) (lf 3506547)) (node (lf 51131384569883) (lf 47833655336967) (lf 1941713) (lf 138548935098396)) (node (lf 1433773) (lf 44535388905489) (lf 1139544861982818492) (lf 13087719478))) (node (node (node (lf 40133315338247) (lf 139654889193596) (lf 40133315338247) (lf 40133315338247)) (lf 1107986125593821334) (lf 14832853205) (lf 3195211)) (node (lf 1237015) (lf 140200551866551) (lf 16711999657) (lf 3383707)) (node (lf 1302685) (lf 110514274869385) (lf 2056419) (lf 136350046027806)) (node (lf 15906349229) (lf 14698602707) (lf 3187075) (lf 125357211287616))) (node (node (lf 774704907479523460) (lf 9224227824150620029082) (lf 69825364418639) (lf 3490135)) (node (lf 118209782161559) (lf 1597507) (lf 1958123) (lf 10604445726)) (node (lf 55528894275589) (lf 6241787981) (lf 16712130791) (lf 17046683683)) (node (lf 35737416605713) (lf 9003002017000365523092) (lf 3490067) (lf 1925315)))) (node (node (node (node (lf 2483134469) (lf 138552693194836) (lf 2483134469) (lf 2483134469)) (lf 837769598330101906) (lf 14564384969) (lf 3309867)) (node (lf 7748434236364146507923) (lf 139101174472861) (lf 1810649) (lf 3178861)) (node (lf 10404369013426501156891) (lf 117111478853765) (lf 16040911023) (lf 11275567132)) (node (lf 100616656707719) (lf 7449862223) (lf 17114816731) (lf 109963242962996))) (node (node (node (lf 2617434119) (lf 15772467302) (lf 2617434119) (lf 2617434119)) (lf 31339772698647) (lf 14832853147) (lf 3440961)) (node (lf 99516071190661) (lf 69823216705567) (lf 1612349146651181126) (lf 3424633)) (node (lf 12684861595) (lf 118211393167559) (lf 1007699) (lf 98966650126366)) (node (lf 1925295) (lf 1712329) (lf 1148555360443678942) (lf 125356540198966))) (node (node (lf 92918464454789) (lf 66524279136309) (lf 14832804045) (lf 3342667)) (node (lf 47830836371463) (lf 140200551833759) (lf 1876137) (lf 3309953)) (node (lf 1286297) (lf 630851) (lf 1728691) (lf 12080021539)) (node (lf 7449468967) (lf 51132995510293) (lf 3260675) (lf 136352327729216))) (node (node (lf 1171471) (lf 35738221977645) (lf 14967070935) (lf 3342685)) (node (lf 6715326495144419672198) (lf 811075) (lf 68726792429645) (lf 12215058486)) (node (lf 95119098552453) (lf 100344827939109294114897932) (lf 17114783959) (lf 1376323)) (node (lf 106114751766697) (lf 1540282755446358038) (lf 3326235) (lf 16913031292))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 125357748158536) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1466419) (lf 118211661586583) (lf 3490079)) (node (lf 10035389090457605750792) (lf 33538661785629) (lf 17114587343) (lf 3375461)) (node (lf 10268893333) (lf 1613893) (lf 16980484301) (lf 14228324436)) (node (lf 125906229436549) (lf 14832738501) (lf 9372063017957162926262) (lf 15302197348))) (node (node (node (lf 9463472261) (lf 15772336214) (lf 9463472261) (lf 9463472261)) (lf 11363446580124630417428) (lf 14564368585) (lf 3522869)) (node (lf 29139004465157) (lf 7084401006900703232156) (lf 1053968771944571074) (lf 3244399)) (node (lf 120409073868947) (lf 8412634141899923931268) (lf 140203773452463) (lf 109961632350236)) (node (lf 92919941079177) (lf 16040714439) (lf 8389500989) (lf 12080472116))) (node (node (node (lf 13355786375) (lf 16644923512) (lf 13355786375) (lf 13355786375)) (lf 11437260579666835849238) (lf 1810525) (lf 3227975)) (node (lf 117110136348821) (lf 140200686117051) (lf 16040911047) (lf 3187075)) (node (lf 10551960982613777399830) (lf 127008023044231) (lf 2023669) (lf 109961766567966)) (node (lf 7315267629) (lf 6107603027) (lf 9408965512754617893054) (lf 138550679928886))) (node (node (lf 7379454313395251101828) (lf 94905178124558541550665754) (lf 16980353181) (lf 3473749)) (node (lf 100615582834835) (lf 4362592313) (lf 16711753897) (lf 105562780467216)) (node (lf 864778000343957648) (lf 1794253) (lf 16980549861) (lf 14227767331)) (node (lf 16040452263) (lf 12544200348022960848916) (lf 3416479) (lf 14362001475)))) (node (node (node (node (lf 1204359) (lf 138551887888456) (lf 1204359) (lf 1204359)) (lf 3959873587) (lf 9076798002144061571222) (lf 3309861)) (node (lf 1812111379) (lf 103916399665309) (lf 140202699579599) (lf 3506533)) (node (lf 10268876937) (lf 46734143692805) (lf 139104127590573) (lf 1245291)) (node (lf 1368103) (lf 8707854109071898083468) (lf 136905708437720) (lf 16644374648))) (node (node (node (lf 11074117765) (lf 126459138850916) (lf 11074117765) (lf 11074117765)) (lf 846776247694688404) (lf 119311307448473) (lf 3506487)) (node (lf 10182836931262867980292) (lf 35738356244511) (lf 1603340847750594596) (lf 3482023)) (node (lf 981886983818403986) (lf 47834058006599) (lf 16040960209) (lf 10469859356)) (node (lf 11342749833) (lf 8781650092566125265038) (lf 1139548161054703804) (lf 139650057355316))) (node (node (node (lf 13356032135) (lf 17047576702) (lf 13356032135) (lf 13356032135)) (lf 855784546461073558) (lf 68725718556701) (lf 3490121)) (node (lf 7822230220957885309074) (lf 140200686117039) (lf 15504023721) (lf 3375485)) (node (lf 12819095707) (lf 1646665) (lf 2056439) (lf 126454441230366)) (node (lf 12684992677) (lf 14430150867) (lf 8389599297) (lf 109964048269376))) (node (node (lf 24740957921293) (lf 12819325083) (lf 9298154428528259072156) (lf 3408215)) (node (lf 118208171548823) (lf 12953575601) (lf 876643) (lf 138548129792016)) (node (lf 811043) (lf 1053962173398220994) (lf 16443547829) (lf 1925155)) (node (lf 8781505959783715618958) (lf 8117540287063797563540) (lf 3211529) (lf 15435874371)))) (node (node (node (node (lf 1089541) (lf 126458065109076) (lf 1089541) (lf 1089541)) (lf 12148170899) (lf 14564384981) (lf 3326247)) (node (lf 10403094675) (lf 106115557138589) (lf 1827037) (lf 3457383)) (node (lf 17044376608787) (lf 97926681079912863791333380) (lf 69826438291535) (lf 17046896766)) (node (lf 10847144907794593103878) (lf 7449747535) (lf 17114833147) (lf 105565196386356))) (node (node (node (lf 7231862348606289805445) (lf 138553766936676) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 9002857884217955877012) (lf 6376104027) (lf 3350935)) (node (lf 117108525670547) (lf 35738356146207) (lf 9003074083391570215076) (lf 3252619)) (node (lf 10478164998020038606868) (lf 56630687948871) (lf 15906513073) (lf 139648446742556)) (node (lf 1532077) (lf 1712335) (lf 2089087) (lf 109963377180726))) (node (node (lf 40133315338245) (lf 1107989974220062870) (lf 16980353243) (lf 3244363)) (node (lf 30238650327059) (lf 140200551866527) (lf 15503794345) (lf 3506559)) (node (lf 1302681) (lf 114912455598217) (lf 2056403) (lf 138549069316126)) (node (lf 8707709976289488437388) (lf 14430134419) (lf 3195139) (lf 126456722931776))) (node (node (lf 918820095555379332) (lf 1548349) (lf 52232641437727) (lf 3539287)) (node (lf 118209782145171) (lf 565315) (lf 1925347) (lf 1245219)) (node (lf 10773132750418740527108) (lf 7315529805) (lf 16712130775) (lf 12080971828)) (node (lf 106114751783081) (lf 9003002018649834291348) (lf 3178773) (lf 16643981379)))) (node (node (node (node (lf 2483200005) (lf 139652204838996) (lf 2483200005) (lf 2483200005)) (lf 1482805) (lf 16711885015) (lf 3326251)) (node (lf 1220629) (lf 103915996946589) (lf 1810641) (lf 3309933)) (node (lf 120407060603027) (lf 125908377247941) (lf 17114718415) (lf 98966515908636)) (node (lf 127005875314855) (lf 14027448519) (lf 17114816699) (lf 116560312827956))) (node (node (node (lf 4764917767) (lf 136354877866086) (lf 4764917767) (lf 4764917767)) (lf 30239992635415) (lf 14967070875) (lf 3522881)) (node (lf 117108257235077) (lf 34638307647519) (lf 1612349146651181094) (lf 3449251)) (node (lf 12684861589) (lf 127008023060679) (lf 811091) (lf 100066161770526)) (node (lf 1925307) (lf 14027399313) (lf 1148555360443678910) (lf 126456051843126))) (node (node (lf 92919001325701) (lf 66524816023607) (lf 16980353237) (lf 3391821)) (node (lf 47832447049751) (lf 140200551768223) (lf 16711983273) (lf 10201726992)) (node (lf 1581213) (lf 745551) (lf 9224480056518695862450) (lf 12214255651)) (node (lf 11879702695) (lf 1531274456545771588) (lf 3293443) (lf 138551351017536))) (node (node (lf 17043571204103) (lf 35738221977629) (lf 17114587355) (lf 3211615)) (node (lf 7895918115861830975622) (lf 1614019) (lf 68726792429613) (lf 12886147136)) (node (lf 99517145063557) (lf 14027432133) (lf 17114783927) (lf 1597608)) (node (lf 11879686313) (lf 1540278906820018198) (lf 3440925) (lf 17046683715))))) (node (node (node (node (node (lf 1106053) (lf 13422649416) (lf 1106053) (lf 1106053)) (lf 3691421747) (lf 135804653068439) (lf 3522847)) (node (lf 7674638247921714299016) (lf 68723570810909) (lf 14966972575) (lf 3391845)) (node (lf 84122774184073) (lf 46734412161093) (lf 16980484269) (lf 14362542166)) (node (lf 1026919682631073957) (lf 15906480325) (lf 2039929) (lf 15436415078))) (node (node (node (lf 10000343173) (lf 136353804124246) (lf 10000343173) (lf 10000343173)) (lf 11363464594523139899412) (lf 16711885013) (lf 3359031)) (node (lf 46731190509573) (lf 9298023808194401632412) (lf 1876069) (lf 3285391)) (node (lf 837756402579759250) (lf 8412670170696942895236) (lf 140203773255855) (lf 117658213859356)) (node (lf 11342766245) (lf 13893165199) (lf 14020088513050138345532) (lf 15772057652))) (node (node (node (lf 13355835527) (lf 16912449643) (lf 13355835527) (lf 13355835527)) (lf 11437260579116744491030) (lf 51133398294557) (lf 3375433)) (node (lf 117110136283269) (lf 106115691372719) (lf 16040911015) (lf 3219847)) (node (lf 10551960982613777367054) (lf 8486430125394151096454) (lf 2056437) (lf 116558836432926)) (node (lf 4094009381) (lf 5704933395) (lf 8523849849) (lf 139650191573046))) (node (node (lf 7379454317793767399558) (lf 12819341499) (lf 139103053717709) (lf 3490133)) (node (lf 118207768879251) (lf 4362575929) (lf 1117019166727536808) (lf 109960827043856)) (node (lf 303139) (lf 1695939) (lf 16980549845) (lf 14362001443)) (node (lf 12819226767) (lf 1531274456545656852) (lf 3514795) (lf 14362894422)))) (node (node (node (node (lf 1597575) (lf 139651399532616) (lf 1597575) (lf 1597575)) (lf 3691405331) (lf 9076770979996205891734) (lf 3326245)) (node (lf 1812127763) (lf 139100906021045) (lf 140202699579551) (lf 3539301)) (node (lf 14563877013) (lf 55530236715013) (lf 139104127393965) (lf 1925272)) (node (lf 56628540203047) (lf 1695823) (lf 2056315) (lf 16912810108))) (node (node (node (lf 11074183301) (lf 15301697636) (lf 11074183301) (lf 11074183301)) (lf 1098981675319574692) (lf 136903762026649) (lf 3522871)) (node (lf 99516071190675) (lf 35738356211759) (lf 1603336999258325028) (lf 3359091)) (node (lf 1286173) (lf 56630151028807) (lf 16040960177) (lf 15771861020)) (node (lf 792726454291169416) (lf 1712209) (lf 1139548161054572732) (lf 105565330604086))) (node (node (node (lf 7305658333200028598407) (lf 138555109113976) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1107989974220161190) (lf 68725718491165) (lf 3539273)) (node (lf 7822230220957683957892) (lf 140200686117023) (lf 2040039) (lf 3416479)) (node (lf 14966579355) (lf 1477224663142154308) (lf 2023635) (lf 10604077086)) (node (lf 15906218149) (lf 14698586323) (lf 211114689265728) (lf 116561118134336))) (node (node (lf 42333143965709) (lf 12550824091) (lf 1826911) (lf 3424599)) (node (lf 100615582834823) (lf 12953559217) (lf 1007723) (lf 139647641436176)) (node (lf 1351717) (lf 1679437) (lf 16443416757) (lf 16643981347)) (node (lf 1450033) (lf 9003002018649834406036) (lf 3522833) (lf 1925187)))) (node (node (node (node (lf 1409359877) (lf 15772319828) (lf 1409359877) (lf 1409359877)) (lf 12550856883) (lf 119311441764553) (lf 3162411)) (node (lf 10403111059) (lf 139101174472885) (lf 1827033) (lf 3506535)) (node (lf 32437673631771) (lf 117111747322053) (lf 13503584176538449985582) (lf 86871887822876)) (node (lf 100617059377319) (lf 6375989319) (lf 16980599003) (lf 12080144436))) (node (node (node (lf 1105927) (lf 139653278580836) (lf 1105927) (lf 1105927)) (lf 1098981675319459988) (lf 8255152219) (lf 3375425)) (node (lf 117110136283283) (lf 69823350956063) (lf 1892455) (lf 3375481)) (node (lf 10478164998020038557708) (lf 56630687883271) (lf 130857723101360) (lf 10603487262)) (node (lf 1925293) (lf 14027432137) (lf 14093884496544365527102) (lf 116560447045686))) (node (node (lf 1188989884648439812) (lf 9076653868811560468630) (lf 14832853149) (lf 3260747)) (node (lf 47830836371475) (lf 105015642808479) (lf 2040037) (lf 3178881)) (node (lf 1581215) (lf 7969930299079227113608) (lf 2056371) (lf 139648580960286)) (node (lf 1433647) (lf 14698569875) (lf 3227907) (lf 12885778496))) (node (node (lf 918828892453732493) (lf 35738222026805) (lf 69825364418591) (lf 3244381)) (node (lf 118209782210711) (lf 581699) (lf 2056427) (lf 1376408)) (node (lf 10773348923200854310916) (lf 6241755205) (lf 16712130743) (lf 12215189558)) (node (lf 11879702697) (lf 1761367) (lf 3211543) (lf 16644595832)))) (node (node (node (node (lf 4630683653) (lf 125358687682646) (lf 4630683653) (lf 4630683653)) (lf 31339638579237) (lf 14564384921) (lf 3375413)) (node (lf 29139004465171) (lf 139100905971885) (lf 122060556402896) (lf 3342701)) (node (lf 120409073885339) (lf 117111747289221) (lf 17114718383) (lf 100066027552796)) (node (lf 127005875364007) (lf 14966989007) (lf 2072701) (lf 117659824472116))) (node (node (node (lf 4765048839) (lf 138553901154406) (lf 4765048839) (lf 4765048839)) (lf 11437260579666835947558) (lf 14698569883) (lf 3547567)) (node (lf 117110136316053) (lf 69823216672799) (lf 1612345298024710182) (lf 3473785)) (node (lf 1302559) (lf 118210990497927) (lf 811059) (lf 105563719991326)) (node (lf 128655344124076) (lf 1712273) (lf 1148555360443547838) (lf 12214689846))) (node (node (lf 92919001391241) (lf 66524816023605) (lf 14832803997) (lf 3375445)) (node (lf 47832446984199) (lf 7084410014100092207262) (lf 2040009) (lf 11275468816)) (node (lf 1253521) (lf 12175328519692063703106) (lf 16980582645) (lf 12885426211)) (node (lf 12819243183) (lf 12544200348022960848916) (lf 3326211) (lf 139650862661696))) (node (node (lf 25840603766799) (lf 68723839311925) (lf 14967038159) (lf 3318163)) (node (lf 7896026205551489900690) (lf 1630403) (lf 13429788191944845393964) (lf 1245251)) (node (lf 125906229469349) (lf 14832771277) (lf 16577781975) (lf 13423149128)) (node (lf 12953460909) (lf 1540282755446259734) (lf 3490077) (lf 17047249022))))) (node (node (node (node (node (lf 1204357) (lf 15772221512) (lf 1204357) (lf 1204357)) (lf 3959857203) (lf 9076798002144061571270) (lf 3178789)) (node (lf 1204243) (lf 106115557187765) (lf 17114587295) (lf 3424613)) (node (lf 10268893321) (lf 55530505183301) (lf 15906480301) (lf 15302066276)) (node (lf 1026915284316102788) (lf 13758931085) (lf 25233924152) (lf 1376363))) (node (node (node (lf 11074084997) (lf 138552827412566) (lf 11074084997) (lf 11074084997)) (lf 11363464596172608667668) (lf 14564368537) (lf 3408183)) (node (lf 46732801187861) (lf 9298010295745849426076) (lf 55531981545509) (lf 3309935)) (node (lf 981871590655615122) (lf 8412670172895966150788) (lf 9372022478413690945710) (lf 125354795368476)) (node (lf 11879653543) (lf 16040845519) (lf 139104127525053) (lf 136351522422836))) (node (node (node (lf 11208417415) (lf 16913358972) (lf 11208417415) (lf 11208417415)) (lf 105015642841255) (lf 68725718556749) (lf 3408201)) (node (lf 6641530511650192507012) (lf 140200686117047) (lf 15503777959) (lf 3309947)) (node (lf 10671579287) (lf 8486466154191170060422) (lf 2007251) (lf 117658348077086)) (node (lf 7315234853) (lf 6107619411) (lf 8523849793) (lf 12885450816))) (node (node (lf 7379454317793767399556) (lf 12685107355) (lf 139103053717661) (lf 3539285)) (node (lf 87421443301511) (lf 11806208975238779568176) (lf 893035) (lf 125353990062096)) (node (lf 319523) (lf 1794255) (lf 16980549813) (lf 15301640227)) (node (lf 16040583343) (lf 121510330671253) (lf 3547567) (lf 15301640259)))) (node (node (node (node (lf 1597587) (lf 117661971955796) (lf 1597587) (lf 1597587)) (lf 12282405043) (lf 9076798002144061472918) (lf 3211559)) (node (lf 82814444134824463330082835) (lf 139100906021021) (lf 9371950412022486253726) (lf 3359079)) (node (lf 972861642219094152) (lf 55531042086981) (lf 9298226494919463764140) (lf 16644243576)) (node (lf 56628540137479) (lf 5436465223) (lf 8389615675) (lf 17047027838))) (node (node (node (lf 13221666949) (lf 15772450916) (lf 13221666949) (lf 13221666949)) (lf 1098981675319574676) (lf 14564270233) (lf 3359035)) (node (lf 117108257235091) (lf 35738356211743) (lf 1603340847750348836) (lf 3391859)) (node (lf 51129237069845) (lf 56630687899719) (lf 1958065) (lf 136349911810076)) (node (lf 10994736881380318609442) (lf 44535523123217) (lf 1139548160517701820) (lf 12214362166))) (node (node (node (lf 1122313) (lf 139654620758136) (lf 1122313) (lf 1122313)) (lf 1107989974220161174) (lf 12839492372788972978204) (lf 3162443)) (node (lf 7822230220957885309060) (lf 105015911309471) (lf 1892521) (lf 3441021)) (node (lf 12819095703) (lf 1477220814650114056) (lf 2023603) (lf 15771877406)) (node (lf 12684992653) (lf 14295916691) (lf 3162371) (lf 117660629778496))) (node (node (lf 95117487743109) (lf 16845856923) (lf 52232909938719) (lf 3473751)) (node (lf 118207768879239) (lf 106115624304816) (lf 1941739) (lf 10470227996)) (node (lf 55528894341157) (lf 5436448837) (lf 17114800375) (lf 16912449571)) (node (lf 35737416622097) (lf 9002984002601856041108) (lf 3358995) (lf 1597547)))) (node (node (node (node (lf 2483101701) (lf 136353669906516) (lf 2483101701) (lf 2483101701)) (lf 12282388627) (lf 119311441764505) (lf 3244331)) (node (lf 12013756563) (lf 139101174472877) (lf 1827025) (lf 3539303)) (node (lf 50029859676187) (lf 112713432342661) (lf 17114718439) (lf 10469269532)) (node (lf 96218610196615) (lf 5302181903) (lf 16980598971) (lf 13087703092))) (node (node (node (lf 2617368583) (lf 15435915366) (lf 2617368583) (lf 2617368583)) (lf 1499191) (lf 6376087579) (lf 3408193)) (node (lf 99516339658901) (lf 34638576148511) (lf 56631493189671) (lf 3408249)) (node (lf 10537361557) (lf 98531217785703672605851654) (lf 1007715) (lf 11275583518)) (node (lf 1532079) (lf 1712333) (lf 140203773386943) (lf 117659958689846))) (node (node (lf 92919001325703) (lf 35737953558581) (lf 139103053766869) (lf 3293515)) (node (lf 47832446984211) (lf 140200551833775) (lf 1876169) (lf 3211649)) (node (lf 12953297049) (lf 647245) (lf 1859763) (lf 1376291)) (node (lf 3288719399) (lf 1744981) (lf 3252619) (lf 15772155968))) (node (node (lf 918828892453707908) (lf 33539064504349) (lf 12913288357382577569822) (lf 3277149)) (node (lf 118209782145159) (lf 680003) (lf 1941613) (lf 12080840756)) (node (lf 99517413531813) (lf 7315628109) (lf 17114783975) (lf 12886278208)) (node (lf 12953460911) (lf 1540282755446358086) (lf 3277079) (lf 16912449603)))) (node (node (node (node (lf 4630814725) (lf 126458199326806) (lf 4630814725) (lf 4630814725)) (lf 11363464596172608782372) (lf 136903762043081) (lf 3391797)) (node (lf 46731190509587) (lf 139100905971869) (lf 1859683) (lf 3162479)) (node (lf 120407194820755) (lf 125908377182341) (lf 16040714415) (lf 105563585773596)) (node (lf 1035923583082487942) (lf 16040730831) (lf 8389615725) (lf 125356405981236))) (node (node (node (lf 10134560903) (lf 139653412798566) (lf 10134560903) (lf 10134560903)) (lf 11437260579666835947542) (lf 16846119067) (lf 3178821)) (node (lf 99516339626117) (lf 106115691405495) (lf 1612349146650951718) (lf 3506553)) (node (lf 52228882915351) (lf 127008023109831) (lf 679987) (lf 10603749406)) (node (lf 1417261) (lf 1728595) (lf 1148555359906676926) (lf 15772074038))) (node (node (lf 110512261243017) (lf 8254890043) (lf 16980353229) (lf 3391829)) (node (lf 10256632915856606773254) (lf 9371810785588751483038) (lf 2039977) (lf 98965710602256)) (node (lf 1581209) (lf 1695949) (lf 16712114389) (lf 1597475)) (node (lf 16040468655) (lf 1531274456545771540) (lf 3350935) (lf 14227767363))) (node (node (lf 43432789811215) (lf 35738221912093) (lf 17114587351) (lf 3342687)) (node (lf 7896026205551489900678) (lf 1728707) (lf 16980484325) (lf 1597592)) (node (lf 125905424130181) (lf 15906513101) (lf 16577781943) (lf 14228455508)) (node (lf 12953460905) (lf 12617996332616565440534) (lf 3522845) (lf 116561655005256))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dd22c8c4ed0b21 0x153c129485384b6 0x152411a424b8496 0x83c127422b8456) (w 0x2fc0bd822a84a7 0x21561e083f8817f 0xb0e16182cb0379 0x16ba42bc6cd0d09)) (q (w 0x101a2d7c5b10a8a 0x19a22d8c5790916 0x1b4431248598da2 0x16ec0f182548c4b) (w 0xa3c15081bd05ae 0x181c0ba485b8b5e 0x217600185cf0ba2 0xdac03b80810109))) (q (q (w 0x15342a985b880ef 0x13fc01783228103 0x16542d483e907da 0x49242fc3cd0aca) (w 0xfe209bc1370126 0x151c1f548618a7e 0x154c1f643eb87e6 0x8fa1f9c5650b52)) (q (w 0x219606d8863840a 0x219e2b285930b51 0x102a434c3c107bd 0x36c1fd486b8af2) (w 0x103a437c3c110db 0xce4204c4090a9a 0x159c426440f88fa 0x152c2d448718ac2)))) (q (q (q (w 0x1f6c0aa875290e7 0xb0416481bc90eb 0xb2625084b88583 0xfb243bc5930b59) (w 0x1b4432e4879817a 0xfdc1ee887b8cd2 0x1b3431b43dd8782 0x1e0c27f886690fb)) (q (w 0x21fe3bf878f0f1a 0x1dfa440c3b90939 0x159c43b4883884e 0xf82443c295110b) (w 0x22261e083f710f6 0x17a62f486ad0a81 0x16b2356c1530ea1 0x6f2445c593053a))) (q (q (w 0x54c39e488d85b6 0x19ba448c15f111f 0x1872449c6930d56 0x14ec25648958c4a) (w 0x15ec16c824e912f 0x226e366865e9133 0x187a44ec2590445 0x93a43ec2e710fa)) (q (w 0xcec206489f8b02 0x22862ae858a8677 0xf8c2fd86bb0cc1 0x120420548a3826a) (w 0x229e18a83e8914b 0x2032454c42f0f95 0x164c2d548ab885e 0x22be2b68878915b))))) (q (q (q (q (w 0x18d22fac5f501bd 0x5dc0de48b18c4a 0x22d60fc81bc9167 0x1dca44ec2051139) (w 0x16ba45bc77f017a 0x17942fe48b989fe 0x15742b288168bcb 0x159c2b2879a8bfb)) (q (w 0x186433e86569177 0x162a45ec1af06ba 0x15743d348bf8ae6 0x66412848c18ace) (w 0x23162ba858a9187 0x231e05a8213045d 0x8aa464c1ff05dd 0xa542d648cb82ee))) (q (q (w 0x177c30d48cd8ace 0xf2c1f6461b835e 0x23462bd824e919f 0xbba469c1990495) (w 0x235614a81770586 0x235e14f85670b59 0xfb246cc0db0e6d 0x187a46dc4670aca)) (q (w 0x1fd4008461f8d9a 0x237628185ae8feb 0x1a0431048df88d2 0x1aac33148e18cca) (w 0x12b41f088e38d12 0x239e14f822e91cb 0x6f2474c1950495 0x1a0433248eb85a2)))) (q (q (q (w 0x23b60af87928ccb 0x1ae2477c4f70b5d 0x226c35b46b98d76 0x1b4434748f187c2) (w 0x942479c6830d1f 0x12f247ac54d0ab2 0x165422048f791e6 0x23ee22f849c91f3)) (q (w 0xf8247ec57b04a1 0x18640d748ff8a7e 0x24062b7858a8c33 0x240e2b2845b10ed) (w 0x16a2482c46311ad 0x216e42d89078a92 0x46e1ea811b0881 0x239a1eac7410021))) (q (q (w 0x423a0c20f0ace 0x1ff43e280ed01c6 0x2426158823c91cf 0x18b41ff85e70ce5) (w 0x243629f82209217 0x1752487c5930b71 0xc30b89118d66 0xa3414e81bc9227)) (q (w 0xc4888652922b 0x22cc118491186ba 0x245e102821e9167 0x191a48cc6b30ca5) (w 0x8f2323c65f0d9a 0xa840de491b840a 0x177c2ee428f851e 0x177e10980988bbb)))))) (q (q (q (q (q (w 0x1a141ed853b0951 0x6f2342c5e30cbe 0x8c411782cf0396 0x19c248ec20f04a6) (w 0x2486315891f8d02 0x156a491c2150379 0xc243e549258b2a 0xf041fb49278fa2)) (q (w 0x24ae2cd81bc9253 0xf6a325c6810c95 0x1754001492d8612 0x76c17745d58bae) (w 0xc2439145d783c2 0xc243cf492f8e4e 0xc243d949318f32 0xc419249338f72))) (q (q (w 0x24de107822c926b 0x188a316c5e70c59 0x244c0d745e78bce 0x185e30b81ae8c47) (w 0x6f2329c65306b9 0xa2c0de4287850e 0x1f5c38f828b8536 0x155413488b29227)) (q (w 0x72c11748b389ea 0x192635586489273 0xf92323c64707c1 0xa49dc5e30cbe) (w 0xf7a2e7c5d10b9e 0x18722e8c5e30cbe 0x13d449545e390b2 0x24f60cd87769257)))) (q (q (q (w 0x90a49fc21504e1 0x164c2dd4941855e 0x251629f83fa9287 0x156a4a3c31f07d5) (w 0x170a4a4c3cf042e 0x24f43d6494b85a6 0x253604d83de927b 0x253e25588e307bd)) (q (w 0x252a4a8c3cb0815 0x24841fd494b8b36 0xa441434245848a 0x72e0e582a4850f) (w 0xfba44ac8950441 0x1b4434149538796 0xaf406d824492ab 0x12e429b85b492af))) (q (q (w 0xfec29d84b88a6f 0x22fe20d88be8b6b 0x22f24acc44b07bd 0xd524adc115022e) (w 0x74a4aec4190772 0x162a4afc1fd0a52 0xb7a4b0c55f084a 0x3ea4b1c1b10366)) (q (w 0x22fa4b2c007000a 0x11f420349678ac2 0x3cc1e9840c92d3 0x131429a496b8b02) (w 0xb1c23f85bc898b 0x21ec1ef496d8b02 0x121c2de496f90aa 0x25ce49383e092e3))))) (q (q (q (q (w 0x8b24bac89307f5 0x25de0d98211030e 0x9424bcc6cd0d21 0x8aa4bdc0490096) (w 0x14ec25e497d82da 0x2606018818692ff 0x93c4bd81e1033d 0x260e078840d04a2)) (q (w 0x10408781590199 0x7840cf800b000a 0xfea020c251049e 0xf04197886910f6) (w 0x1a0434a84bc819b 0xfec12286710a7a 0x19c635d8686848b 0x16aa343c8e30951))) (q (q (w 0x1aac349486989ee 0x238e4bc865e8d27 0xd2c1e0893107c1 0x1ec03e862292f3) (w 0x50c0a281150226 0x1034263825080fb 0x942311c0f1098f 0x261e0c5898581a2)) (q (w 0x1a0c1ed85a1095d 0x1aac34449898cba 0x8bc13281ca8d13 0x155411741cb8462) (w 0x110c04d85ad0d57 0x12ba4c5c3db07c2 0x8bc0b6855510d2 0x25fc1fd4235846a)))) (q (q (q (w 0x25fe42c86b490d3 0xafc0de498d87fa 0x15ec163824c931f 0x264e20989509323) (w 0x8aa4cac3030959 0x16aa012c025004e 0x2554334499789fe 0xc241fd8955895a)) (q (w 0xfba4ccc4a1065e 0x15b41e5899b817a 0x17762ee8002933b 0x4cc09a806b12b5) (w 0x267e23c840880d7 0x12fa4d0c47f0811 0x99416f44bf865e 0xfdc09f81329347))) (q (q (w 0x1b3435d866b0bf6 0x23aa09fc65f0cc2 0x6dc15245fb85ae 0x8060e482010cbf) (w 0x60e2b581830461 0x50a330c5110b75 0xf841ed88eb825e 0x1b4435d865d0c02)) (q (w 0xc241fc86690cda 0x78c12646698782 0x164c16b85bb0cdb 0x78412846bb8af6) (w 0x6f44d2c20f04a6 0x12ea4d3c54b0b2e 0x26944d149a98942 0x24e411849a384a6))))))) (q (q (q (q (q (q (w 0x26ae23f886a9273 0x40600380050201 0xd3a4d6c91f07fd 0x18f431d46478c8e) (w 0x26be2fd82528c77 0xcbc4d8c4a10979 0x269448e89a29367 0x26ba48ec20f045e)) (q (w 0x15ec12949a38af6 0x1aec48a49af858e 0x24ac2dd49b5841e 0x3fc00580fc936f) (w 0x2c00280c881fb 0x26e622d83ec81ff 0x26ee14b82890379 0x16ea4acc0a712b1))) (q (q (w 0xf044b749bd8aaa 0x26fe19783f692df 0x24aa302c63d0c09 0x27062e085bd0a3a) (w 0xc4c1ae89190c81 0x13fc4c082308c83 0xfac1f985590a0a 0x2f4213845b10f2)) (q (w 0x83c074889890f3 0x252c44689c09233 0x1f0a446c5770a2e 0x12ca4a5c75301b6) (w 0x16f2259c5a90aa2 0x154649581bd05a6 0x16fe2df854b0b81 0x17063a580db0f75)))) (q (q (q (w 0x260640583091065 0xd22293c4f10a4d 0xbf41a2434985fa 0xc0618084a2868b) (w 0xc9a190c2fb0641 0xbec191432785f6 0xc9617d83248647 0xd1a207c419081d)) (q (w 0x13bc287434785fa 0x143e17d89348947 0x13f249ac4171339 0x59c0c844fd89ce) (w 0x64e0b381928323 0xcda189c2f30625 0x5940b9433785ea 0x1456274851482e7))) (q (q (w 0x222a0bac16502e9 0x15b44cd488b8ace 0x250606d89409337 0x22ca259c5630965) (w 0xda442f48b38a8a 0x188e2be862290bf 0x1da42dc59310b5 0x159c4c54077801a)) (q (w 0x8d62b382349317 0xa42ec16510b9 0x174c00145db8bb6 0xe2ec80028ba7) (w 0x23a010c5e10041 0x17c404745d98bde 0x6be30a81ae811f 0x98a2f0c62f04c5))))) (q (q (q (q (w 0x193c1ae42638c62 0x17c6328835c8bdf 0xd7230ac65506b9 0x19641ae462f8cae) (w 0xde632d837886bb 0x1502318c6af0a81 0x1b242c845418d62 0x164636385908c9f)) (q (w 0x17822ecc6d10bb1 0x1b3401045e18da2 0xde636683788043 0x180a318c6cd0c61) (w 0x1a0404746038d02 0x17fe31e85fe811f 0x98a2f6c63d0bd9 0x1b0c34f42638c7a))) (q (q (w 0x6be36181ae8c7b 0x174a2f7c6c30bdd 0x1b142f845d38d8a 0x182635986088be3) (w 0x190a308c6b30c21 0x1a9400146438d66 0x185635286148007 0x18ba2edc67d0bb5)) (q (w 0x18cc306462f8cfa 0x17e631985f88c1b 0x42309c6330c25 0xd9400846338fe2) (w 0xbfe17f801086cb 0x4217dc2fb0021 0x1fbc00846518ebe 0xbc617880108cab)))) (q (q (q (w 0x4217ec2fd0021 0xda4008436186c2 0x195e3bd801086d3 0x4232cc7e90021) (w 0x1f24008465b8fc2 0x1a063fc80108cfb 0x4234fc7fd0021 0x1ec400846a58fca)) (q (w 0x1ac637f80108d5f 0xdaa008c7970021 0x241b5400f801e 0x36006836a8013) (w 0x260a1b5c36310bd 0x15ec42d46b38b02 0x1de00280768d87 0x1b16006800905fd))) (q (q (w 0x1b1e1e780810a36 0x1b2607680e30cf9 0xabc43288b105cd 0x1b1c24186c48d9b) (w 0xf3c1e684ef0a06 0x159422d83ed07e6 0x9ec13e87308d8b 0x24e401381868d8f)) (q (w 0x3c3fa40278462 0x1b464218009001a 0x1bfe07680e305f5 0x1d7e07680e30fe9) (w 0x1dee15780db047d 0x3323cbc62d047d 0x29c1428959027e 0x4fe225832f0782)))))) (q (q (q (q (q (w 0x1ec623d84830019 0x8ba3e4c1d10b59 0x15542cd8939054a 0x1f962fd88d08fc3) (w 0x29c3f4c8f10b0d 0x9743c847ef84ba 0xcbc3d047f184b6 0x79c16e47f98f32)) (q (w 0x1ff62c9890f0b7a 0x161c2e5825d0f51 0x1b41d8837890b7 0xde627c844d060e) (w 0xec6239846f0c5d 0x113641a83091019 0x83c42fc17b0461 0x2142478c5671163))) (q (q (w 0x26762e589838b92 0x12723f0c5450fc1 0x271624189c38766 0x271e18880691145) (w 0x176610481130bb1 0x1b3613d82570d99 0x95c102889510c9 0x38c32b4895855e)) (q (w 0x38c00849c981da 0xb411649cb81da 0x25de4bb8211139b 0x24461e283c31221) (w 0x187c44d88ff0441 0x27462c985bc939f 0x8bc01681cd030d 0x16bc2d68555045a)))) (q (q (q (w 0x8444bb822e93a7 0x27562a9840c92ef 0x275e288846d0b71 0x2742106c20d047d) (w 0x110c4a649d98af2 0x276e2cb85ac929b 0x229a4eec3390b61 0x3141f648a788ca)) (q (w 0x34007867c93bf 0x3434f49e18012 0x1d9a4f1c84b0012 0x27960b2816b0956) (w 0xfb24f3c6050285 0xbcc1ed49e98136 0x141445649eb85ee 0x17bc34c84fc93db))) (q (q (w 0x70c27e45ef89ce 0x27be107822e8d33 0x243a4f8c2d913a1 0x78c48a49f38a2e) (w 0xc3c34249f589e2 0xec25e49f789f2 0x1af634486bc93f3 0x27ee25085870956)) (q (w 0xf7c1f2830f1221 0xe6425c49fd93d6 0x159c14a89ee93ff 0xe601c89f89403) (w 0x24da4fcc4a10951 0x1a72501c567052a 0x1a6627386990c36 0x21143ea88871091))))) (q (q (q (q (w 0x281e1bb84a8940b 0xbea504c56d1031 0x67412a4a0b8062 0x3c0068658833b) (w 0x105419d46598012 0x159c504433b8796 0x95402584109413 0x27863eb89e0941b)) (q (w 0xdbe1b783730d09 0xdce27384eb0951 0x27b2507c51b121d 0x9524f6c567053a) (w 0x3c17e4a118316 0x2400686a49427 0xbba50ac823001e 0x3dc2064a17858a))) (q (q (w 0x16f250cc581067a 0x286e2c989ed0bf6 0x270250ec3c307b5 0xb0c4db4a1f8586) (w 0xc8a4dbc1fd03ee 0x28861f683ef0706 0x16aa511c007016a 0x79c2a84a258b2e)) (q (w 0x289e4f689d9121e 0x6f448a85050b55 0x28ae00483229453 0x28b61f683ef0706) (w 0x278a34bc62d0d2d 0x24da4f1c84b001e 0x7dc0de4a2f839a 0x27b416141fd83fa)))) (q (q (q (w 0x28ce42b84a89463 0x284e19c833d1425 0xc0251ac0b505f9 0x2d41f7430189e6) (w 0x27364e6822e946f 0x16ea51cc3d305fd 0x11944334a3b8a3a 0xb6c2dd4a3d8a06)) (q (w 0xa2c1174a3f8a3a 0xcb44ff4a418186 0xc1c27c84a893ff 0x290e1c2832289f3) (w 0x2916345866507b5 0xab6156818d0479 0x12e2523c18f0481 0x14521c9c393071e))) (q (q (w 0x65412646a18d42 0x292e24484069493 0xd12526c1c702e5 0x130e2618a4f8746) (w 0x29462b984210b15 0x37a529c4d50f05 0x250a52ac0030bee 0x13743c54a578af6)) (q (w 0x172c3c64a5990a6 0x13743c5856714b7 0x1e3a52ec15f0eee 0x8bc3c489b50b92) (w 0x13743c58a5d041e 0x296c081815f0eee 0x57c3bb84dd0f16 0x297e2e5878a94b7)))))))) (q (q (q (q (q (q (q (w 0x29860af877709ba 0x16b2531c5c70f1d 0x17243c54a658926 0x57c3bb84dd14cf) (w 0x26d451785aa94d3 0x29a43c787e50b26 0x297452d8a610f1a 0x1e2c12e8773041e)) (q (w 0x57c3bb8a5909ba 0x7344564a2f8f12 0x159c49b820f0fca 0x73427f818694b3) (w 0x269416f824e839b 0xb7e107854b0b2e 0xb7c2b381cd0b55 0x24dc4e6810314b2))) (q (q (w 0x159c1078789045e 0x19a20e6c15f02a6 0x60c3c0878308ea 0x34408189c901e2) (w 0x15d453342df841e 0x1e3c15a82df134a 0x245443c89b50efe 0x1cdc38c8777039a)) (q (w 0x1e240a9815902be 0x736517877d0ace 0xb7e21885751141 0x16a252cc45b07d5) (w 0x57c3bb4a5b89fe 0xb7c3c5825d14bb 0x294a0e6c1cd0ee6 0x1dfc06d84750cd2)))) (q (q (q (w 0x22fc43c878f0f02 0x1dcc46084311202 0xabc42982570f16 0x57c39b87190eee) (w 0x7343ba815302b2 0x298a0e6ca2f0efa 0x13343c24a619202 0x131c3594a67827e)) (q (w 0x1dd4533878101e2 0x15242b0877304ae 0x10c453085430a8e 0x7343c68a2f0efa) (w 0x56438c81530e6e 0x94a263c15f0eee 0x83c0e581831392 0x131c52f49c98ad6))) (q (q (w 0x7343c6815f0eee 0x28be2bd8a62898f 0x126c22c84a30989 0x3b4018819f07d6) (w 0x2724129824d030e 0xa9410081b7145e 0x24e40e5822f0462 0x1dcc45b820f0ada)) (q (w 0x1ddc0ae825d10a6 0x7343c6815902be 0x80626388830efe 0x1e2c4b0856f14c5) (w 0x1ddc263877f0402 0x7360e6878d02be 0x8062bb8517136d 0xd3a262c5c50f19))))) (q (q (q (q (w 0x10c1a244c78612 0x214e205840d08fa 0x3ae20e80eb1149 0xff429d82390979) (w 0x220e42c868f07ee 0x102a452c4f70951 0x36c42a48b781e2 0x173c31f8312936f)) (q (w 0x8c449c81868627 0x27262b6822e8c7f 0x1032336c1e70cd9 0x62c4d94a2f8796) (w 0x17be0e385ee94bf 0x29861fe88930971 0xfa2304c6090ca5 0x19b44954a638606))) (q (q (w 0x299e2fd85bf0b7a 0x29a6250830911c9 0x16d2535c8870f19 0x67a2dac8590d1e) (w 0x13743be41db83b6 0x29be22d85ae94db 0x24e2538c68707c1 0x73437a4a738136)) (q (w 0x59c0b4823c839b 0xbbc50b898e847b 0x29d631286b4931f 0x29de1f4802f07d9) (w 0x171c3fd4a798abe 0x4b4092826b0b7a 0x1c8253dc43b087e 0x1f1c53d8a7d82b2)))) (q (q (q (w 0x29fe45087f702be 0x130e2dc84dd0985 0x25437e80eb14fd 0x10ec21e841b0816) (w 0x13441a24a7f8ae6 0x84c5054a8189c6 0xbc2505c22b045e 0x137c3bc4a838126)) (q (w 0xfb453c8a82950b 0x10e421e842d0abe 0x162c21886fc9507 0x1cfc0538894950f) (w 0x10fc08d811f0e42 0x29ea08dc4390876 0x57c3e3872102a6 0x1fdc13e811b02b2))) (q (q (w 0x2a1c2b0855d0f2a 0x2a0c3ef815f0f8e 0x29fc3f187af0dfa 0x47e0a986fc8237) (w 0x279e1ff89e70ce5 0x47c39f80db08ea 0xac408882f705ea 0x27ae22589ea823f)) (q (w 0x1f1c53dc15f0df9 0x15bc3fd811f1507 0x1ebc53f87e30236 0x47e47082208237) (w 0x22ba53fc51d0b7d 0x1ad42c34a87884e 0x1272545c8591513 0x161a546c3b90832)))))) (q (q (q (q (q (w 0xc641f54a8f8d6e 0x1af42544a918182 0x96c17c82f30b0e 0x16a427b84ff0fce) (w 0x1fdc549c439087e 0x34420e840a952b 0xabc3bd823f0fc6 0x1fec08e87fc952f)) (q (w 0xf8405385c90e42 0x1cfc54b86271136 0x96c21e82f305ee 0x10ec37e82050f8e) (w 0x1e5437e81530f5e 0x150c2b285670fbe 0x1fcc3d787f7152a 0x47653d87c70236))) (q (q (w 0x21b254ac5cb0fe5 0x472436c2f705ea 0x1fcc53d87c70b96 0x5f4115411b8236) (w 0x15dc28b85b8823b 0x2a662e487fa952f 0x26ac54c4a9b8af2 0x3ac0ac8127012a)) (q (w 0x49a075ca9b083a 0xf4c54cc15902a6 0xbd44f340eb81d6 0x22143fb49e785ee) (w 0x18b443285cb0f2a 0x1fda54dc2af04b6 0x19cc1fd4a95952a 0x279c23a87fb1536)))) (q (q (q (w 0x1cfc13382af01b6 0xbd40ac81530252 0x3ac3f1811105ee 0x3ae3d787c70236) (w 0x146c088c4830b7d 0x4a4007826b13cf 0x117c0a98a9b824e 0x172c3fd87f708c6)) (q (w 0x2a6a54ec7ed0b92 0xbc254dc46308be 0xecc54fc00f0012 0x1f1c54e80ea9543) (w 0x29c11040eb8236 0x3ae0af80ea8237 0x16ba551c57d0819 0xedc5504aa58532))) (q (q (w 0x2a9e27087789543 0x1bf23f5c9b10fd5 0x164c48240eb81d6 0x1e5e3cb86729553) (w 0x17a2555c5651371 0x2ab617c82f70b1a 0x1032557c593147d 0x1fca558c40b0742)) (q (w 0x3ae0758ab3950a 0xfbe1f6838307dd 0x9be137826b0b79 0x2192550c7ed1541) (w 0x1f8c15780db1216 0xbd4243847f0e7e 0xfaa55ac46d05ee 0x1242054ab788b2))))) (q (q (q (q (w 0xd042044ab9880e 0x2af6023840c9577 0x2afe27f85030645 0x2b0610282570441) (w 0x229a561c27b0441 0x229e1e584150aca 0x10fe2cb843f0255 0x16b41338a930255)) (q (w 0x2c2b2845b087e 0x1ebc54287f301d6 0x99c0aa81248257 0x159409587c70b5a) (w 0x3ac005843f08b6 0x2a4e2b18a5a8257 0x49254ec4391539 0x16b4005826702a6))) (q (q (w 0x10fc05387950ace 0x29ec3e38a9d0016 0x10fe3ef87210dfa 0x21b453dc1530e7d) (w 0x10fc1f0865d10b2 0xbdc09587df0dfa 0x2a143f980eb05e6 0x16b2095c1590f5e)) (q (w 0x4ac37e443f8aa6 0x289e2bc8a268257 0x2a762a585531571 0x1f1a54cc00b1531) (w 0x1fec562c15f0b92 0x2a6421e89ab158f 0x1f8c37e841d01de 0x2a143f980eb0256)))) (q (q (q (w 0x882075ca85152a 0x3ac541412b840a 0x21644378a7a81d7 0x1f8c17a85870d6a) (w 0x96c21387df083a 0x1ebc37e815f0f8e 0x2a562e587c6887b 0x2a1a54cc00d1541)) (q (w 0x13643bc4aa18796 0x2b2e23f849c9593 0x21b64368a7b0df9 0x29ee2c3825b1505) (w 0x1bf454ac15f1529 0x183434e84fd159b 0x12a40e3817306b2 0x29ec35b8857095a))) (q (q (w 0xbcc0008ac90fce 0x610d87af05f2 0x28921acc00d153d 0x1fb454c460d89fe) (w 0x1fb41ac469d8766 0x28960ee853486b3 0x11f453dc0ef1575 0x23e623c88f89533)) (q (w 0x1bf24cbc563132d 0xbdc3f480a714fa 0x1f7c3ca825905e6 0x11023f4c7af0002) (w 0x88254fc47b0b32 0x9cc04d886d0bc6 0x23e42d689b90fc6 0x17143fb85650b2a))))))) (q (q (q (q (q (q (w 0x3ac1e68a9f0ff6 0x1ebc12c8205087a 0x3ae3f480010f2a 0x13fc1c28aa70645) (w 0x2ab454445e38b52 0x81453b83e90bc6 0x255a2f1c56504b2 0xba439f81eb0316)) (q (w 0x147c24e84850752 0x26ec34e835903ee 0x16a42d687e30a06 0x15942f185530796) (w 0x17142e487f70f8e 0x81417b87ed05ea 0x127455a8a828753 0x1fec4e28359076e))) (q (q (w 0x96421e80eb0752 0x1fa43d780010f2a 0x116c56687f68003 0x16fa000c7e90002) (w 0xbf2075c39d073e 0x57c3e3439f9572 0xfa42a985a88753 0x178e2ae88be887b)) (q (w 0x2aca34ec2b1047d 0xf4455c40018002 0x1ebe05782f08e7f 0x1fa6348889b13d5) (w 0x107e2b9841f0b15 0x1eba436c27d043d 0x17c01347af8176 0x15c02d82f0917f)))) (q (q (q (w 0x2a0e1a2840692af 0x233e05e8417119d 0x25b2556c3d10815 0x66c4294ab38b26) (w 0x255c10b83d304a2 0x214e00080f10b02 0xbd42c3897f07f5 0x164c52d495785ee)) (q (w 0x76428a497f8ac6 0x22642aa85bc94b7 0x66c3f5489985b2 0x10b42c547eb8316) (w 0x2a543f9442d8abe 0x14342d44a95950a 0x17ec1d1835908be 0x16043f689d9121e))) (q (q (w 0xf442a385530002 0x2b143f944018802 0x1004286c7fb150a 0x2b1a200ca950fee) (w 0x2a143f984011342 0x1432200c00101e2 0x420080f11356 0x116c2b283e88803)) (q (w 0x14343f787de8a1b 0xbcc17b81590e42 0x2a543fb8a850fe6 0x118c45286c2956b) (w 0x1fbc35b872110ae 0xbcc17b87ed0b0e 0xd6217cc00105f2 0x219c1e689c50a06))))) (q (q (q (q (w 0x2ad417c87df08b6 0x57c3e385c90ff6 0x2a143f98ac90fce 0x219a17cca950fee) (w 0x9741d4435988b6 0x2a143f982f9114b 0x2a1445287f285f3 0x1f8c17c80d112ae)) (q (w 0xbe654287f30802 0x226c1f080a714f9 0x1f7c17982f70d6e 0x161a17cc2f9084e) (w 0x2a143f982f9114a 0x11ec54d827085f3 0x286c51485fb110a 0x246435d89ed136a))) (q (q (w 0x159c3fd857b0b26 0x2a543e387f70b92 0x2a143f987ed02be 0x417c8795041e) (w 0x10060cd825085f3 0x229605e856d0461 0xa6014802f021d 0xd440ae885300c5)) (q (w 0xa4178896b021e 0x18e00082f901e2 0xbc63f985750859 0xd4600082f50fd5) (w 0xbc23f5c58112a1 0x40af87c70b96 0x1ec42fd89c090a7 0x16a43d783850a0a)))) (q (q (q (w 0x15ec2c9845b0d8a 0x43f685c90ff6 0x1fdc213856505f2 0x417883a910a6) (w 0x83c2b5823085e3 0x5f405682308753 0x22fc08746c58ad6 0x23c44f587f68f5f)) (q (w 0x19ac3bc87951136 0x1c843e383fb04ba 0x5640af87e312ae 0xbd4014806301a2) (w 0x1fcc3ef800105ee 0xc940178005150a 0xbe41788ac9154e 0x1c843f4835080c7))) (q (q (w 0x1f7c084815904a2 0x1fdc2a180630fce 0x410782310ace 0x2a9c192802f0a1e) (w 0x1de417c82f11592 0xbd642b8a8e80c7 0x57c3e387ef14f9 0xbcc17b80630f2a)) (q (w 0xbc454287f30fbe 0xbc623f85b880c7 0xea217cc483141d 0x3c32d432582fa) (w 0xd4640a800d0012 0x102420583431471 0x7cc45a43a98afa 0xbc1f383268cb7)))))) (q (q (q (q (q (w 0xcee2be833a87cf 0x642390c29f0e3d 0x1f9e25c84bd03b2 0x1fa605080a90bb9) (w 0x24006800f0d61 0xf4447c47ed8e1a 0x17ec52b47f788a6 0x22d6430823e90a7)) (q (w 0x16a40e882650379 0x8c0d648bf8b5a 0xf4452540238056 0x2e449c402b8af2) (w 0x82400f8a5491f3 0xf641108227040a 0x3c420e840892a3 0x90401e83fa92af))) (q (q (w 0x1b0435a862d10b2 0x5a443649eb81ba 0x18bc2c8486d82ca 0x18be1e089988b23) (w 0xcbc4d9889307f9 0x283e0e481ac9333 0x12f2514c4df0ead 0xb14524497592ea)) (q (w 0x292e53983de9473 0x5ac0b3832f0979 0x295e218890094ab 0x217a311c6230d65) (w 0x230a359c56d018a 0x17143b6485f81ee 0x17ec12648c39452 0x1dac1188939034a)))) (q (q (q (w 0x255a0d2c57b041e 0x172c3b64a7388fe 0xc242564a7d9452 0x2a560b58165150b) (w 0x6540d3828705dd 0x1d7416389910eae 0x1dac461877114fa 0x6a44c748c3841e)) (q (w 0x1dac14a8a0302ee 0x9424c7c8c30ede 0x2e4328819901da 0x83c2bd81a5015a) (w 0x696461876f0ace 0x23c2461c98f0ead 0x17243b848f18172 0x1bcc3ab81a5131f))) (q (q (w 0x28a43b688c30eba 0x230e27b89e4834b 0x3ea54dc5c90eb9 0x1d72553c199012a) (w 0x243284ab582be 0x22b2328c7b1001e 0x29443b64abb8a06 0x159c22d88ce958b)) (q (w 0x15e423f89d0919f 0x8f43b882a9158f 0x96c0b481671212 0x2b243128a889593) (w 0x1d6c0af875d04b6 0x2b162b38ac5034a 0x2b3652a84dd0ec1 0x1d9c3b08a950ec5))))) (q (q (q (q (w 0x137c26a84dd10f2 0x2b3434888570ace 0x1d9445085710ed2 0x15641184571958a) (w 0x36c0a9873490f3 0x161c53a8240959b 0x1d6a567c16902ce 0x1d6a568c1a5159a)) (q (w 0x15c43b681a5159e 0x2b16562876515a2 0x1d6c562825b1569 0x15c62b8876d034a) (w 0x1dc43b4857712e1 0x24242c68a550552 0x18b4318868f047a 0x1b0435b86b50e6a))) (q (q (w 0x59c567858701b6 0x96c1e0816b02d2 0x1db40d2875b156a 0x1d8c21787610862) (w 0x15c420e8765084e 0x15dc4a141a58de6 0x14191423d8a2e 0x1cd62b08a508ae3)) (q (w 0x1dba484c41b1201 0x1bca0d2c1a514fa 0x6944b8c75d02be 0x2b1612e8ab4834b) (w 0x6943ac825d10d9 0x187c514876d12e2 0x25c612e897090db 0x161c567c1a50eb2)))) (q (q (q (w 0x1db2436c86d0d6e 0x2a52436c86d1452 0x2b341204a9591e6 0x2b4612c8586959b) (w 0x1c5a569c2150499 0x187c5474ad582b2 0x118c47789e495af 0x9cc0538717132e)) (q (w 0x179c42b821f0446 0x5a42c386c10d6e 0x1d64436876f02ca 0x2b143ac49e5834a) (w 0x29c56a4ac5834a 0x163456289e495ab 0xf040b581690bd2 0x1bca0b5c76d0de6))) (q (q (w 0x1874567822315aa 0x1d640b2816902d6 0x29520b5c76d034a 0x1da43b38761152a) (w 0x1d5c26884db09c6 0x1d5e23185ac89a3 0x2b320b5c4d102d5 0x26ea268c16902ce)) (q (w 0x134437947618a3a 0x116c21f89b889a3 0x26c1398565084e 0x189c30f889d043e) (w 0x1d8c0b2816909a2 0x1db4436876f02d6 0x1bcc0d287591452 0x11ec3b58650887f))))))))) (q (q (q (q (q (q (q (q (w 0x214c4e883a70a06 0x21dc43381d10bf6 0x116c2b2876b0af6 0x1dbc0af875d131e) (w 0x1db40b5876310da 0x10fc3ad86f31452 0x1d64514876d12e2 0x2b54111416b834a)) (q (w 0x15943b1816502d2 0x1d6a21fc1a50eb2 0x59c06880f10482 0x59e0b5876502d2) (w 0x16aa268c5050b5d 0x9cc2a989971186 0x59c10f843f0816 0x1adc31685e710ae))) (q (q (w 0x1d940b281690d82 0x59e0d2875902d6 0x10fe5148ac50ed9 0x28a43b681670b0d) (w 0x10fc0b58765083a 0x1894564875b0b02 0x1db40b587650c3a 0x87c0af875d1452)) (q (w 0x5643ae871704f6 0x5940b4843f02be 0x26e20b2c1a50eb2 0x59e1e585650826) (w 0x237a0b2c1650de5 0x57c54d41698532 0x594379847f0ee2 0x1db40b587650ede)))) (q (q (q (w 0x1bcc55a8a7d1452 0x18e03186fc82cb 0x18320b5c38307cd 0x15b44ef41a58ac6) (w 0xf9e2c0885e843f 0x17621b5c45706d5 0x164c3f0409d813a 0x17662b68a22887f)) (q (w 0x2902306c57b1435 0x159c4e946518ada 0x1bf605289c68de7 0x19a38bc57b14cd) (w 0x33a032c065000a 0x1b12033c0cb000e 0xf3c2ec40cb8426 0x176622389f6819f))) (q (q (w 0x280a1b7c37106dd 0x1aac46b46c582ee 0x159423380c3053e 0x12e44eb83f68187) (w 0x19ac2a28543065e 0x5c411144678d22 0xc4e0b283128eb3 0x16ba3adc4630e3d)) (q (w 0x15ec4f8475d870a 0x1d9605c86c88ec7 0x12843b3c32f0971 0x196641786588ed3) (w 0xa76282829d0b5d 0x1dae229845f0cb1 0x14740e888bf1381 0x140c32c847b121e))))) (q (q (q (q (w 0xbe43b588770b52 0x12723b5c593105e 0x1d4a3b6c3b90846 0x1c443e188511232) (w 0x19ec23b476f8f52 0xcbc1fd467b8be2 0x26cc34b82408ee3 0x1f860628a348d2f)) (q (w 0x5942e785f30155 0x17ce54588548157 0x1002417c32307e1 0x143242fc5490a86) (w 0x66c4c8486d8826 0x237e28585a89187 0x1f2342c6850d6d 0x5944ad407d82ca))) (q (q (w 0x1ae0b2806a9233 0xa2e7c1650b9d 0x5942e9400382ca 0x24460b289108ba7) (w 0x17522eec1650bb9 0x5942ed45d582ca 0x18660b286188bb7 0x185a30dc1650c35)) (q (w 0x5940d7461782ca 0x256e0b289fc835f 0x1a6245ec1651179 0x5944a8469982ca) (w 0x5960b287e892a3 0x226044808b0285 0x6f2045c16506b9 0x15542cb8251032a)))) (q (q (q (w 0x176c30547e98a96 0x185c308819092e3 0x256c21a85908323 0xd722c8c89b0c62) (w 0x232437a495b8bba 0x263e14a870d1462 0xb3437c88650de1 0x102a4dcc2a9058e)) (q (w 0x271e1e9858101e6 0x250a1c1c3830eb9 0x1554483475d8ec2 0x1fae07887ea8ec3) (w 0xea61d483450811 0xa8a2fac5d30be9 0x248a483c1b1036e 0x248e12587e5032a))) (q (q (w 0x46a2e1c5fb0b85 0xc144ad49d384f6 0x10062bf840093bf 0xc6405d842b07d5) (w 0x27960cd84c88857 0xcde3298643066d 0x1d3a321c0f104a1 0x3b4319474f936e)) (q (w 0x226c1ed49f181c6 0x208c3a787be93ef 0x15e42bd846d090e 0x13c427a85bb0b7e) (w 0x27f606b83f88e9f 0x18ce05680b90c65 0x211a50dc0af05f9 0x24c17e48478b96)))))) (q (q (q (q (q (w 0x1124329402f805e 0x288e2ea80ab088a 0x13bc27a85650b51 0x21b61e5886c9453) (w 0x116c2b283cb14ed 0x23d647a840a946b 0x13cc278857f13c9 0x2796074824a89e7)) (q (w 0x13c427a857905e1 0x290655c8a8285e3 0x21a619a80dd10d1 0x1e22403c4e1100d) (w 0x153c1164a5589be 0x17243eb4a678a86 0xbc6178882294fb 0x16e2411c04b1579))) (q (q (w 0x12c1a24a8b8af6 0x2a6e0b68226952b 0xd12248c4910b51 0x29342544045808a) (w 0x116c5144a4d895a 0x110c13985ae9453 0x2a2a55ac3df0442 0x1772545c4f109ea)) (q (w 0x98408c4abd807a 0x295453e88428233 0x29f62318aa484c3 0x1adc2f3889b1569) (w 0x13bc56883c10d82 0x2a961028a551086 0x251a55ac15f0e19 0x2ad413040c18182)))) (q (q (q (w 0x159c248890e84c3 0x124627784f109ea 0x159c2d484931515 0xb72277c4f509de) (w 0x21643a784ef02a6 0x28a440a85870d6a 0x210c38681bb0372 0x56415241b994aa)) (q (w 0x211a278c17b0456 0x210c130884b0372 0x211a0dcc7d714aa 0x1f5c52a88430922) (w 0x68c11544918af6 0x18cc277810f054a 0x6d412881590332 0x15ec107870d0376))) (q (q (w 0x23c405c84f08347 0x1efc24881a313e2 0x1f5c0dc81cd04b6 0x295442181bb036a) (w 0x57c130884b0e1a 0xcbc40341a38e1a 0xca43c484f31072 0x161c35a885907ee)) (q (w 0x28a423688150782 0x2954421825d1516 0x210c3d287d7108e 0x56439641b594aa) (w 0x28a440a8aa5014e 0x2954421825d0e1a 0x1f5c0da87bf108e 0x68c3d282611096))))) (q (q (q (q (w 0x1c340af8a551086 0x68e130884b05e2 0x6b40dac4cf0341 0x6ee0c788688373) (w 0x9860c5816d0359 0x1d8a178c309112d 0xa7c3ab4491890e 0xc3c50383da89df)) (q (w 0x185433b844e89e3 0x13d62bb890e89e7 0x15fc4f946158a2e 0xd6e1ad844e8aff) (w 0x1f72227c2950e41 0x18ce3d6873d0922 0x115622a846113c1 0x2804501802d0191))) (q (q (w 0x11c4239863288c3 0x1c3614a86f28cef 0x1f12390c15b0e4d 0x1eaa396c7c3110e) (w 0x1e4439c87a90922 0x3400780108e9f 0x5bc11347578012 0x2aa4388476384f2)) (q (w 0x1e2637b87130dde 0x1e9637c84910de1 0x268a3dfc0d701aa 0x1f6c3d687dd1116) (w 0x2dc3a047d78346 0x1eac4bf879e8e83 0xcac4ad48078f52 0x1d043e248158616)))) (q (q (q (w 0x235c39348398e66 0x1c4a421c59312fe 0x211e37b8711131e 0x269a425c2c7049d) (w 0xb140de48698346 0x225e0d1824f057e 0x294222844912b5 0x164c482871c928f)) (q (w 0x269e10788fc931f 0x27c62e5899d0f86 0x27ce3e189a710a1 0x281e27684eb0bd1) (w 0x28a62e485c50fb5 0x280637b8a010df1 0x29563e2897f1265 0x214a425c57b1095))) (q (q (w 0x68c2fd48538346 0x1ee442587d08bf7 0x1cac0ab87d49097 0xacc30b41578e16) (w 0x269c3d642ab8556 0xd5c1ad46178f26 0xf841ba831286af 0x97c327431387be)) (q (w 0x158c43b425f886a 0x10d64bf875286b7 0xc244968373128d 0x1cae0aa86f086e7) (w 0xdca502ca050f45 0x12ca1b9c3c10656 0x13fc45c82731536 0x1c1c0ac87268967))))))) (q (q (q (q (q (q (w 0xc1419888148e4f 0xfec06c8164902b 0xf04182881506ba 0x2a2e239846f0142) (w 0x1d2a54dc1530e29 0x1c9a2bfc73b0afe 0x56c377472792fe 0x15ec16389d0954b)) (q (w 0x2ad63dc87d11553 0x1772562c15f0fa9 0x35c0474ac98412 0x2b3e0ac871e959b) (w 0x2b562bd82c70b79 0xe5423980df07f5 0x594001835d0bee 0x28405480630782))) (q (q (w 0x37e30688488007 0x23e08980d5011d 0x38c2fbc0ed0d01 0x83c0c189391346) (w 0x20cc3e188510ad6 0x60e0d187a90e22 0x114c22f82f90ead 0x1d5e0d187ab100e)) (q (w 0x37e0d180df0f79 0x243a56cc09f128d 0x148e48a85770a46 0x1f4a106c0d70419) (w 0x159c44388770a46 0x68c16145238346 0x6f60d181bc8587 0x1da361c1a30d85)))) (q (q (q (w 0x68c16040778346 0x23560d188d48583 0xa2a147c1a3051d 0x68c143428b8346) (w 0x22360d1888c850f 0x24524ddc1a31375 0x68c2a849158346 0x24760d1891c8aa3)) (q (w 0x268a4dac1a31369 0x68c3f249a38346 0x260d180088fcb 0x3a006c1a30019) (w 0x68c3d8400f8346 0x18360d1860c8f63 0x28b2513c1a3144d 0x68c50f4a2d8346))) (q (q (w 0x28ae0d18a2a943f 0x7f2328c1a30ca1 0x68c51841fd8346 0x8060d182009463) (w 0x1c5a509c1a31425 0x68c45f47178346 0x196e0d1865a917f 0x1d722e1c1a30b85)) (q (w 0x68c491475d8346 0x68e0d187e89247 0x1a023f4c20b0bd1 0x163c3f440e181c2) (w 0x1cae0af872a8fd3 0x170a008c0090021 0x223438445c38cda 0xf82336c7130de2))))) (q (q (q (q (w 0x1e94389488d95b2 0x2400786ae8f4b 0x15ec2fd85bc95b7 0x1be456ec5931116) (w 0x2b7e37b87130e22 0x1a02570c42f1101 0x54c3aa4ae3801e 0x1d2c2bb87fc95cb)) (q (w 0x159c43b828d02a6 0x2ba639586fa95cf 0x24da575c1550e75 0x2b540bb82910a8a) (w 0x1c02576c20f0e2e 0x2bc64968aef89c2 0x2bba579c6f50782 0x2bcc32e88590ee2))) (q (q (w 0x2bce06d86f50782 0x1be457984cf0e11 0x2bce37d86f515da 0x2bca57ac4e10f95) (w 0x2032579cae908da 0x2bcc3894af789c2 0x2be62cd865a95e7 0x1bbc348889b12b1)) (q (w 0x1c240c5815b1352 0x155428888c31322 0x1be41638ad50b7e 0x176404583de9187) (w 0x2b444f586b71136 0x1bdc461820504b2 0x1bec37a80630e22 0x1cac239846f0782)))) (q (q (q (w 0x11b457986fb0e26 0x81412c89ea8bb3 0xe541c8834c9187 0x145c3b487d28723) (w 0x22442ec49eb8a22 0x2bee461816495e7 0x176243dc87b0ee1 0x24b457a4afd82be)) (q (w 0x150c2a781ca95ff 0x1f2c4f585bf0b72 0x2bfc32e868f09c2 0x2c063bb83c1087e) (w 0x185e3d681990c2d 0x334581c4cf0fa5 0x13843e5861701b6 0x2b405c81030cfa))) (q (q (w 0x1ddc0ac8b010136 0x3b430b4b018436 0x29c56746178f5a 0x29a410e8540960b) (w 0x163426787d30942 0x15ec57a89eb0b72 0x1adc2c38ad10f5a 0x197444d86650d1e)) (q (w 0x2c043c98b0507be 0x2bcc57e87770fba 0x87623683c10bb2 0xa1a2ecc4d90e0d) (w 0x136441a49eb832a 0x1bd410e85d895e7 0x2c060538aa495fb 0x46007800d0021)))))) (q (q (q (q (q (w 0x2bf2583c5d90de9 0x18b44324afd82be 0x13643bb4b098d82 0x87610e8afd0fa2) (w 0x3a62bd80e91131 0x22662bd85fb1381 0x211a57ecad10df1 0x2c065808b0b8b3a)) (q (w 0x226c35b8afd1615 0x164c56a8b0107be 0x2bf610e846d0782 0x1c4a580c15b0e65) (w 0x84432d4afd95fa 0xa54115822f11aa 0x28c446448d58ace 0x3c32b4a31852a))) (q (q (w 0x57c57e4b0b8012 0x2c36231887695fb 0x1542587cafd0df5 0xb6c53f4b11947e) (w 0x8bc58ac9151627 0x164c4f68b110a9e 0x26d44f74b118ace 0x8443fe4b178ace)) (q (w 0x13c44ad4b198a9e 0x91444d8857031e 0x16fc1fd82a90cd6 0xc9c1aa85250652) (w 0x114c22f849b13c2 0x1f2c454805f1102 0x15dc3e984a10c5e 0xa3448a87d10ffa)))) (q (q (q (w 0x8bc0b6817d02f6 0x11bc06d8b190462 0xf5c0a9873d08e6 0x159c3e3846d0782) (w 0xc9e3bb8b170f5a 0x2c640bb8aaf0aa1 0x159c117822b0a9e 0x27c1934551962e)) (q (w 0x164c482871f014a 0x2c143c9409f8136 0x249c257409f813e 0xca43e8816b06aa) (w 0x8b41fd816d02fa 0x126c39e8b1901b6 0x16b41e08153021a 0x159c45684f70b26))) (q (q (w 0x19f430b823700ae 0x86c2a880b9015a 0x11cc035416b8eee 0x4d4371873d00da) (w 0x7543e3815d02a6 0x1c7c0b58273122a 0x17fc2c9846d120a 0x1a2432e88590cce)) (q (w 0x2c3c04f83df0cc6 0xf0410e8afd0fba 0x117c17c89e082d7 0x16f42fd84d108a6) (w 0x2b443d6857b0b26 0xf7c44d86b708da 0x1732193c3c1013e 0x1b8c03683b10db2))))) (q (q (q (q (w 0x17fc3e3815d026a 0xc9c13982a10e3e 0x1eb42bd85bd0bf6 0x5ac3c98ad10c66) (w 0xf7c333889b0d6e 0x167423683c1013e 0x87458787dd0b26 0x51c553409f95fa)) (q (w 0x6f410a8271049a 0x2bea0b5c57b1246 0xe43f3421d8782 0x83455e83fa84e3) (w 0xd7415780db1282 0x3457142a18cf6 0x13844c043278012 0x20ca30bc4d90aa3))) (q (q (w 0x185c1ed46d989b2 0x96c2c386b71136 0xf042e5878d0f86 0x12dc0c94617813e) (w 0xb6c16981bc8327 0x1c440ac8730896f 0x172c04f4aa7814e 0x15462a8878c955f)) (q (w 0x2af619784cf1079 0x10040c589b11079 0x8dc1fd80d113e2 0x13844054ae3841e) (w 0x21643478ae3157a 0x12942a883db0cba 0x2abc3c6809f0782 0x2abc3c686d90c2e)))) (q (q (q (w 0x226c55383de8c2f 0x185c42d87a90d6e 0x185e04f83c1155e 0xe6423982c90cd9) (w 0x1bc2336c46d072a 0x19b4150846f1622 0x26c00e830f13da 0x216434783df07b6)) (q (w 0x1adc35a862d1136 0x1c4c12d85870d82 0x27c23683c10df2 0x1c8a336c0010c2e) (w 0x19b458346d989c2 0x2a9e10186308cdb 0x11b4336860d0e25 0xcc41fd466d8c2e))) (q (q (w 0x11cc23782a0955f 0x21640a9873715c7 0x161c36086b50c5a 0x27c1e081cd0eea) (w 0x24ca57dc66d00c6 0x54c1ea4afd89c2 0x117c0068009001e 0xb245728ae708a6)) (q (w 0xe341ca839908e6 0x161c35a868f05c2 0x11b42528afd04b6 0x2c44270874295cf) (w 0x2b9c150846f15ca 0x1b0435a862d10b2 0x26c57e825b0b0e 0x185c04f846d0782)))))))) (q (q (q (q (q (q (q (w 0xc3c1888afb00c6 0x2b9633684a50612 0x1adc2c3825b15f9 0x2bec57283df1136) (w 0x27c1e0830f0622 0x12842564ae5894a 0x15dc0b687bb15cf 0xa3458c87fd0462)) (q (w 0x8d62b382351622 0x194c33d81130ba9 0x1bf40368437886e 0x1ecc1c8815d0dc2) (w 0x4d4357803509c2 0x26c05680b90266 0xb943e2898f046a 0x1adc2c381cd04b6))) (q (q (w 0x226c2ff86490d12 0x2b941ed86670cc6 0x27c170846d0782 0x1b8633680630c2e) (w 0x153c58c82db13a1 0x159c08e8231122a 0x13643dc46fd82fa 0xb6c46c4ae58eea)) (q (w 0x14743c285bf0ee2 0x135c48a877d0c2a 0x1e3c3c18593132e 0x20ac06d877089af) (w 0x2c442bb88030e92 0x159c37e876b09c2 0xf7c04d84d715e6 0x1adc35a889b10b2)))) (q (q (q (w 0x1b84572825b0b0e 0x27c170846d0782 0x226c52544d78c2e 0x1e3c2c386b70e2e) (w 0x83c2b383c1039a 0x113445587ae8c2b 0x1b8641a83db125a 0x12b438bc4e10899)) (q (w 0x128437086630d12 0x8c4192816d106a 0x83c200883f0782 0xfec04685f48dc3) (w 0x1b421b839508e6 0x4d40ae86ed00d2 0x1adc2c382e50266 0x226c01a85ff10b2))) (q (q (w 0xf7c34f86670cba 0x239c370809b015a 0x1854478860d1072 0x19b403184d7046e) (w 0x27c23683c10ace 0x29c37b42e58c2e 0xc3c57144378dde 0x25fc0a887070de2)) (q (w 0x1be4389843708c6 0x1b0431680010c2e 0xf6c00e86b510b2 0x161c35b889b07be) (w 0xf0404f82e50fe2 0x29c0ac871c89af 0x1adc44d83df0f22 0x27c17287f10b0e))))) (q (q (q (q (w 0x135a2fac4d70782 0x54c39c461582b2 0x1e7c1878ae30cdb 0x1dec54d476b8782) (w 0x18543b58205014e 0x2164360862d0002 0xf7c1ed801d0d6a 0x1fc42c386b71136)) (q (w 0x135c1e0809f05ca 0x374557401d8bea 0xb9426c87728beb 0x56454d4615803a) (w 0x1c64231897e8ed7 0x7430a80a709b2 0x1adc44d83df0c2e 0x27c17287f10b0e))) (q (q (w 0x564399401d8782 0x743d58615814e 0x1adc44d83df09ae 0x27c1e087f10b0e) (w 0xa3c268401d85ca 0x10dc23184d78bf6 0x161c35b889b07be 0x274416b86f704ba)) (q (w 0x1da23d7c57b0782 0x24c43cc83db11c6 0x1e8427084a50782 0x16743b987570a2e) (w 0x1c62401c5110af6 0x2a2c36cc1590db2 0xf6c05380630ed6 0x1ad444d885907be)))) (q (q (q (w 0x200c12e85870d6e 0x1ebc2bd83c1121e 0x27c30b82e5003a 0x18541ef401d88da) (w 0x9742c386b71136 0xb9400e87130f56 0x1be200ec3c1013e 0x2c54442409f84b6)) (q (w 0x1c740a8873a85cb 0x1ebe0ad87ac8c2f 0x1bbc0ad85cb0df5 0x1c42415c7111007) (w 0x20ae00e882b0896 0x1bc23c4c59d0f11 0x74221846d05ca 0xc441f048d99056))) (q (q (w 0x2b8c4bf80a50e0e 0x1ad4316889b10b2 0x27c2c386c10d6e 0x1be43c484490df6) (w 0xf04415888711b2 0x1e26000801d0886 0x185c22582e50f85 0x74221846d0e76)) (q (w 0x20ae3b587888c2f 0x1d2c16484350e91 0x1ad43fe868f0aee 0x96c43b8587051a) (w 0x54c3a9873d0ace 0x29ac3bb443582be 0xe541cc84348e97 0x20ac22584490cf6)))))) (q (q (q (q (q (w 0x10cc221846d0c2e 0x10d63c48001003a 0x1c7a30bc1590e31 0x57c0ac882b8b96) (w 0x1e2400e844b110f 0x18bc57087b291b3 0x1bf411887b902da 0x77407549318ace)) (q (w 0xdfc0d6800d01d7 0x1abc24e8a9f032e 0x42c0868229026e 0x2392525c0ad0172) (w 0x5b406c84a115b2 0x8c449887b915fa 0x11cc00083c10dfa 0x1eec58c898f0eea))) (q (q (w 0x21dc14687fd0aee 0x4f400e84430ace 0x1ff42a68a4b08da 0x21dc2d4828d122a) (w 0x1f0c39685930ace 0x74221846d0eea 0x236421a813d0f12 0x25fc18887829263)) (q (w 0xf45718ad907c2 0x1c644a083fb0892 0x235c316889b10b2 0x164c36086b70d6a) (w 0x7343c6874b0b0e 0x11cc00e84430782 0x14f43bd474b81b6 0x18b444d885709e2)))) (q (q (q (w 0x161c36086b71086 0x13cc38f873104b6 0x2202278c4430782 0x18bc421c7cb1152) (w 0x1bf411887d102da 0x6b2291c5670a46 0x65c1bf89e101d6 0x4dc33e849d153e)) (q (w 0x2e4114810b021a 0x1ff42a68523015a 0x2c642d4828d122a 0x1f6c2c9856710ee) (w 0x25fc37340eb82be 0x9fc17381f10dd6 0xc4419b818d117a 0x82c05283e1102a))) (q (q (w 0x83457183fb007a 0x226c42c89410ef6 0x1adc35a863b0c5a 0x96c15785870d82) (w 0x574278844901d6 0x11b41e0815f02b2 0x4f400e84330886 0x43a580db08e6)) (q (w 0x1e2421a88d91262 0x4f630b86f4807b 0x5dc2fd85c302d5 0x83c4f7822b0a8a) (w 0x17ec524427f8af6 0x15ec107829b1226 0x5dc0fd81ac8537 0x944126803f0bf6))))) (q (q (q (q (w 0x9fc058867d0332 0x83c1fa829b017e 0x74225813d0af6 0x172c0ad803d08da) (w 0xf409e8aed1056 0x2c6236801d0896 0xb5c2fd828b1195 0x4f6507822a817f)) (q (w 0x93408385fb02ee 0x9fe2bd820f11fa 0x4f219bc19911f9 0x2c209ec17700b6) (w 0x2c600e844b110e 0x21da1bfcadd0f19 0x1cc421ac567136a 0x148e11b8ade89e3))) (q (q (w 0x170e2bd82490b79 0x17c217c42f021d 0x12b405281728c2f 0x1a4444d885707c2) (w 0x185c40589811366 0x12842e189a3037e 0x9fc0c5819b107a 0x56421f83250782)) (q (w 0x29611b818302be 0x2e408183370d01 0xec430580a5015a 0x83c0ac84f10892) (w 0x2b743b7806306fe 0x7422180b10a46 0xf601e823708da 0x38c2fd813d0d01)))) (q (q (q (w 0x15ec10788fd049a 0x2c601e86f6814b 0x2c422581590e35 0x1fe209ec03d003a) (w 0x216454b83fb09c2 0x96c06d85870d6a 0xf040a988ed0e72 0xc2c1f0427f8ee6)) (q (w 0x96c21982a115b2 0xa8622483c10bea 0x4f43d4859304fd 0x2c601e846d0162) (w 0x4bc06c807b0281 0x19c4300427f95b2 0xdfe1ec827f0952 0x25e4278c89b08cd))) (q (q (w 0x148e3cf84a10782 0x148c2e1c4e10f31 0x2a5c3d084a106fe 0x164c3b9879509fa) (w 0x1ea42b1879f037e 0x11241d8869b0892 0x5640ae871b0dbe 0x1bdc239879508da)) (q (w 0xaa416b85fb117e 0x1ea43a785930b7a 0x2c43c8857b027a 0x74221846d007a) (w 0x2c607688d2807b 0x4f60fa81fb0379 0x175410681191599 0x87411183e1003e))))))) (q (q (q (q (q (q (w 0xf0412c88c3040a 0x1b042f3862d0d7e 0x4662fc86b71136 0x82411082750b21) (w 0xf8418884a10baa 0x5941f042759136 0x19ec23b83750cfe 0x46433a41658866)) (q (w 0x10cc0b283570cf2 0x1adc44d83c11186 0x5963d287108233 0xd5e377815b0df5) (w 0x1c444e882d709ad 0x1bbc37c857b1006 0xdfe00e844308da 0x164c3198ad515d5))) (q (q (w 0x112c0b2447790ea 0x1bea0b2c01d06fe 0x135e37c87111552 0x1c2413a83350591) (w 0x179c3478a970e0e 0x1b0435b86b512fe 0x243c12e85110b0e 0x135c329857b0b26)) (q (w 0x11cc03186f90e22 0x29c225844902ca 0x110c23683c106fe 0x59601e801d0866) (w 0x24aa13ac15f159d 0x9d40b2437f83f2 0x133c3b4872889fb 0x243c28887270db2)))) (q (q (q (w 0x1c642bd85cb0e62 0x110c23681590e3a 0x9742c386b50d1e 0x164606c8aae8a47) (w 0xf84110830b1591 0xd741e085910006 0x13f2001c06308e6 0x59401e801d0a46)) (q (w 0x148e0af884289fb 0x1b2404e80130ba9 0x1da43e9885f01a2 0x197442c868f0b22) (w 0x2ad4291834b12e6 0x144416b88bf0ac6 0x15ec2dc85bd0ca6 0x1ddc3d685930cee))) (q (q (w 0x11b41e087db08ee 0x29c03184330886 0x13f4224844b007a 0x2760b2815f003a) (w 0x1cdc0018ae10ef9 0x1b042f3827b08da 0x1ad442c86b71136 0x15fa23bc25d0b0e)) (q (w 0x19ec1ca83990972 0x54c031846d0ea6 0x7bc27086e4872b 0x22f4159839985ce) (w 0x11cc00186410ec6 0x81c00f8477072a 0x1a3c4e982270a7a 0x18ec2f3889b10b2))))) (q (q (q (q (w 0x161c36086b70d6a 0x27412e827b0fde 0x110c1e0815302ba 0x29c0b280630866) (w 0x13f4224844b007a 0x124439b409d803a 0xd5a0b2c78d0eea 0x17a2159c5cb04ea)) (q (w 0x174c327860f0326 0xf8405480a1043a 0xfec15d82b706ea 0x36c43284f30482) (w 0x10cc159811908e6 0xf044618259003a 0x18b411b8001040a 0x216435b889b0d82))) (q (q (w 0xf404e8ad10d6a 0x17a425381748143 0x17742e7864f0c0e 0x9dc0988283159a) (w 0x227411083e1003e 0x226c05080a70896 0x1adc35a86bf0bce 0x230c10280010d82)) (q (w 0x27411b8ad104b2 0x7421983c1007a 0x15ac0be8936807b 0x742258b00813b) (w 0xb3c0de40a1807a 0x172c3ee411985aa 0x20fa050c03d0142 0xf438941318996)))) (q (q (q (w 0x64e0af87dc82eb 0x2b6430b85911019 0x8763fd83c10136 0x11343b388e307c1) (w 0x128428a84e1101a 0x2a4c48a883503aa 0x87414e81a30b5a 0x20fc2b384430782)) (q (w 0x83c47888e70802 0x1a9c23987c50f1e 0x11240a987550762 0x5d405088511072) (w 0x87601e87fb003a 0x68c1f08a930e2d 0x161c171829d04fe 0x2164302889b0d6a))) (q (q (w 0x11cc10e86730cd6 0x54c0ae87550dda 0x64c3fd84430782 0x23c44738839003a) (w 0x1e3c05088510f8a 0x2032050c03d02ea 0x9ec00188ab1102 0x5643aa87330892)) (q (w 0x10cc221846d02a6 0x1adc44d86c10bce 0x9742c386b510b2 0x5d40c980a10f56) (w 0xb9a001c01d007a 0xa8457b40a183da 0x1ad4316889b10b2 0x11cc2c386c10d6e)))))) (q (q (q (q (q (w 0x1f743aa873304b6 0x740af815302b2 0x5d400187fb0f1e 0x211c37d4003807a) (w 0x7cc0fc816a803b 0x26ba01ec2c705de 0x1dd43bb85f301a2 0xbba0b5c1cd0ee6)) (q (w 0x15ec16381ff0eba 0x1eb458b879282eb 0xe8c2dc41938fb6 0x8762fd892283e7) (w 0x17a2120c5050d85 0x97e2ee84a704be 0x245409e851d0a69 0x16a42d5837d051a))) (q (q (w 0x9de2b385930a06 0x88c110875904bd 0x2fc129422387c2 0x1cc43d4857b016e) (w 0x284205fc78d0f86 0x1e140de89a9042a 0x214c11e85110a3a 0x25fc12087830bf6)) (q (w 0x1c843e8425f8af6 0xa0e0ad879284ff 0x7fc17789eb1321 0x138449342a1858e) (w 0x1ebc141832502b6 0xa8437d42b38136 0xacc21b86f9041e 0x226c1ed896f0dea)))) (q (q (q (w 0xf0400188550cd6 0x3444d786fa8543 0xa84159c6f90dee 0xa6c4be89888543) (w 0x9fc0ad812d0326 0x4b404d83d9064a 0x2be4177427f8f5e 0xa4e1638293007a)) (q (w 0xa6c04e84e112e5 0xf041fa827f0526 0xa0c37a87af025a 0x1e44225872c84ff) (w 0xa0e22187ad0e3a 0xa1c01e837f05dd 0x83c1638991032a 0x112c21a87da8527))) (q (q (w 0x1bdc22182930e3e 0x216444d827f0506 0x1bd41fa88550cd6 0x9fe00182a10566) (w 0x112c26c8af10e0d 0x19ac0ad889b0dde 0x7437d8ae9136e 0xc1e086f504fe)) (q (w 0x9fe0af87ac803b 0x57c141caff0fa1 0x19ac04d889b064a 0x9fc1e0885512de) (w 0x13c41ed429382d6 0x212c49387cb0942 0xf0419286171272 0x1f4c2bd82530bf6))))) (q (w 0xa6e4d7820f0802 0xa6c05680b90cf9 0x34447e89af0332 0x5ac13f820f0526) (w 0x2d7 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1491011),(1,4649124500410211164245),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,981897982156111924),(14,5172390820788746621066170088292404),(16,126033025614159698469126149),(17,792726454290980997),(18,103366240837765),(19,73752887527039391577047177),(20,972885831676248197),(21,1148538315999994054),(23,896324638145159302),(28,1612345298024325127),(30,631424985795345616164118405272),(32,40878426359449179768032505852530466966),(34,1035941177416278159),(49,67),(50,900812294652559497),(51,954862087519273109),(53,3166850113202627131669033295454382120826470417),(59,4422080338314117699579800034803847),(62,389300641935207681905832873525591345864708),(64,140203706269907),(68,10551960982613777358867),(69,2150158272886700134584118252052486),(71,1062178850868924119162109984787),(78,1031427681043259561),(79,819738703185846329),(80,11806713380046446755896),(82,42374253986005078177289605911539662972),(85,19949194611137382822494212),(88,855784545856987271),(95,631425588007558956509133439004),(96,8449599696438547423365),(97,139102516584605),(101,1031423831812808851),(102,31133234447846165530722324),(103,8412688192242479177875),(111,9335052399928568274998),(112,76168193389470842753155196),(116,1148539963052384409),(117,23295158027157028656904501922468182970435157622806),(126,963870386419859607),(127,954848893111279751),(128,963870386419851397),(136,140203706147006),(140,105015642783903),(141,93090424327065744601137181),(142,1031427680908943508),(143,12580949705037439189012),(149,11363464596172743024660),(152,1144040210775916646),(155,102265185853589),(158,12483698857),(159,309516142871316460355549650973),(171,7181172764),(178,1148510272278151198),(179,139102651064468),(180,139101979811997),(181,347118091146270145715630538818846737219636),(185,1315079681447600132),(186,1148557006153900201),(193,76167787439489185514700852),(200,32038674285319895036256262),(201,77076105216757833222504500),(206,74357461157846294518423702),(209,9335183005420361162902),(210,139103590383803),(215,1751958533056086060),(218,819750801035812998),(220,55012618830098828113281158),(221,13209409044479287418887),(222,12483674284),(229,623995531359238162279860240532),(230,1376313),(237,1035925232349929606),(249,9408965512753544028359),(254,12953534641),(256,140203236270257),(262,11437373172956122243091),(270,1148518521837527190),(271,8117540287063797440645),(273,20741628558137643761272554894898544429903447508611498034479110),(277,103366241058964),(282,484604464769781349301764347511528011366454),(286,140204712976574),(288,77078356043826441867206806),(290,255041945254946268964603609110),(293,104465886920854),(297,1107989974220185750),(303,886442146484376103269304606870),(304,792726452276879397),(305,130870721258093759498174490),(311,1148553159809392795),(312,108209708004949294739537943),(314,10268180508),(315,1148557006959190185),(319,100065826308150),(321,841868142570087504019095961664),(323,106115557138606),(325,103915996954781),(327,139100905914525),(334,139102986346669),(341,14610298723676822274079),(342,93695551342177711003418671),(352,106115691282591),(353,140200686117036),(356,1612349146651205702),(367,139104932520089),(370,9408979010358152175775),(376,13134536690778379984932),(378,23958855736),(380,140204713099471),(381,108311694327940),(382,109411205955716),(383,116008275722372),(384,15436906723),(393,56494218272293882079899336603882012676),(400,1026937276964864197),(401,1026932878649892996),(402,1031424932129874068),(403,1135026966690889852),(411,9408663734191557623943),(413,1040449725718405270),(418,1035941177416278150),(419,1035945575462789254),(420,1035945575865442438),(424,981901280825409620),(427,10201071644),(428,140204713017557),(429,1148557008570122428),(430,15053020595190753755202),(432,112709740839044),(434,113809252466820),(436,120406322233476),(437,1139531116745236680),(439,1878056575655616589),(441,3969995446140731622395620827192488801513652230),(444,126035128835749417312296977),(449,139101979844796),(456,1477232909882040388),(457,1612345298024800335),(460,6490789540425799124237365446901807),(463,609133602681357536394053042308),(468,549710667369995835210221011076),(490,711649014467035166),(494,28413151353713249686683668),(499,968374537145360519),(501,990910679573102740),(503,9002984002601856114836),(505,9335115471769868869780),(512,1040432131183288470),(516,999917878962077846),(519,118211393167510),(527,136905573982409),(533,990909029500002437),(534,136905708183705),(535,905307647808536712),(538,1148557007965839541),(539,810733705034899477),(542,76473561164703738397106372),(543,9408969986663605567636),(550,9371972920119111884869),(551,1139514621720789020),(554,995408780232728640),(560,626461740068109465145184551058),(563,1030043190745805342087167230025),(584,140204712583327),(593,1135037413527748780),(601,762647537207484560066054889492),(603,140200551743647),(607,13208364209365737611302),(609,77078245494001026708594822),(610,138549740429433),(611,12101519022649973981192),(616,139102986404013),(619,9408839360280353308726),(631,1139548161054253213),(632,844352184852998300852298596425),(634,1148557009174192350),(636,13134644785966536564809),(646,1139529467276443844),(647,1026937276696404133),(650,1648386740299874350),(657,999920073823551552),(659,1144045712428351662),(667,945894393560854486646461612094),(672,1927607717301207090),(680,1135032458745126981),(696,1026932878649892999),(727,139104060407996),(728,9408812373322977894598),(730,15237506057473788264470),(735,140203706269886),(736,8486322015906839584791),(737,98967388487732),(744,1878051627853299732),(745,1769950938648330244),(746,1787965337157812228),(747,106115489980583),(748,11342643300),(749,1823994134176776196),(750,1842008532686258180),(751,7748447747163028619411),(752,124826092160020613624643610),(753,16980582615),(754,3514653),(755,3547445),(758,3547409),(759,37480722203628425615786021),(760,14499618272979467206722),(761,4464535452037144838166),(763,76169078833186381616939132),(765,140200551833772),(766,139104663568468),(767,3547421),(769,3514655),(770,3547423),(772,10810269458237556883522),(774,1148557008100057269),(776,3252519),(777,3350823),(778,9371635109462377144341),(779,905316444102901908),(780,1819512527466643500),(781,1842030525603495980),(783,3416373),(785,65289927304998209549828249),(786,3383607),(790,3547447),(791,31133566489239492302766102),(792,1878068121400131634),(797,3547457),(798,3187055),(799,73752887527039391577047172),(801,9076766458802244731033),(803,25692699261640218597556232),(804,3481929),(805,3514697),(808,959366238379032733),(809,14610298737421724516418),(810,80273342496875),(811,92368775725188),(812,1026940575633997924),(813,106115355779241),(815,9298023808193663434908),(816,1148555360443285615),(818,3514709),(820,2048756128993477216217928327995414),(822,98966314582046),(824,3449189),(830,864771401797632064),(832,1134987379439861884),(834,13909331475868269846596),(835,1535786853340037188),(836,3481957),(839,3383655),(841,3481959),(843,2089338279360887753966861708214294),(844,37480722140567033904218156),(846,93696436785893249061896214),(847,1143994578694602878),(848,1765480330611507246),(850,963850593599782998),(853,1130537659506532500),(854,136349710483486),(855,819735405523927094),(856,83572682702980),(857,959366238378991749),(860,3449209),(861,1148557005482770607),(862,3088741),(865,77078356115904377541337238),(866,9334921796642577686697),(867,1134992872366907445),(868,7084373967159050666048),(870,26296534901074886576562205),(872,1117012568181407864),(880,2832526786213265913103568245013132888389640277),(889,9335079442970970595496),(895,887309742174822532),(902,9335079442971306139816),(917,1581086),(922,136903627546777),(927,9076798003793396162695),(928,1139511323186667673),(935,6641395388261832491038),(939,76473634699426770881118260),(940,93091014604860055328292869),(941,1139532214645030940),(943,9150409303414520447096),(944,139104060407987),(945,93091014645394101443600404),(946,58035191665068833410031680),(947,13208364209366475923529),(948,13208364209366677250121),(949,10267901980),(950,122060556378313),(951,9297726534876007923742),(952,12618036865013211799574),(957,93694961046367352297766943),(971,12654745688531666354198),(984,140202699489415),(991,9408978971866318430227),(996,9335178535360200933549),(1003,544751652403305787060518387766),(1008,959376134184804486),(1010,1148518522240204950),(1011,108209708004949294739537926),(1012,15237573608719084118071),(1013,8191327264458348617881),(1014,119860593524888),(1016,819754096348635193),(1018,1116972980930379896),(1019,139102919516314),(1020,8486403092793753395252),(1027,8117378109642684268596),(1034,2150158273491421285300415744196626),(1041,9076770979996205637767),(1047,4949472510447701054496573549084804),(1065,1148557009173799084),(1066,1540282755446382614),(1067,3416421),(1068,3383639),(1069,1693492010436993089),(1070,30225580658762184805892100),(1071,1103508914581086358),(1072,1540282755446104086),(1073,11437260579666835972118),(1074,93694961032856553415680031),(1075,1148557009039884501),(1076,9335183005420965167254),(1077,9408839395470833500310),(1078,139102651064516),(1079,12617964806318856790047),(1080,134702322122872),(1081,1139546511787262172),(1083,1148557009576755388),(1084,1098994319703179412),(1085,12581143376865792696342),(1086,11400380605617169432624),(1087,8117324066447155822676),(1088,122060556402889),(1089,124825391327875844882767927),(1090,1148557007965880501),(1092,3468379745758919294996),(1093,1148557007965823149),(1094,56494339986559451681841626718876704774),(1095,105563384447006),(1096,10268180510),(1097,2941271),(1098,26296534923593984560586772),(1099,9076667379610442629270),(1100,140202632208556),(1101,3416405),(1102,11363739315200122454036),(1103,968378385771675798),(1104,139104933036248),(1105,227806659927749087301724176396),(1106,959366238378950809),(1107,1139528917520589001),(1110,1148557009576886460),(1111,8117540287063797440665),(1112,9002835366219214913669),(1113,9261116804849248575636),(1114,846844682090599974905636642838),(1115,74357129233564152391721113),(1116,139103590645948),(1117,139104663273524),(1118,262470492037476332793191841836),(1119,9335178535359059845294),(1120,139104663568436),(1121,113945723002602888676941831),(1122,136905573990583),(1123,1098995419684708499),(1124,106115624304809),(1126,1139548159443738805),(1127,1139528917520392345),(1128,1148522370866495638),(1130,9408978994412616229012),(1133,9335025395928627650708),(1134,139102986543292),(1135,9335178535359664062637),(1136,2793781),(1137,2941269),(1138,30528992889958886600376340),(1139,9371635123209427206198),(1140,855784546259771542),(1141,708130115659372098959154790421),(1142,98966314680372),(1143,139102986403949),(1144,9334876759545986883717),(1145,2941285),(1146,74357129233564150579642518),(1147,1607841698397339686),(1148,9002826357370961207429),(1149,1139532766012637389),(1151,1531270607113969684),(1152,140204444647640),(1153,140204712829116),(1154,139104999612573),(1155,864795044384989340),(1156,140204444647639),(1157,11474298200046573240342),(1158,11363568181163262910484),(1159,1148557009711120606),(1160,262468981064678267941168398340),(1162,139100905971886),(1163,11363464596172743024676),(1164,2150128559605231334346751075393563),(1165,11437260579666835972134),(1166,628947897897755379059177734292),(1167,3514711),(1168,2810167),(1170,76473634987712128990462130),(1171,8412616123095850721344),(1172,1540282755446382662),(1173,140204578291884),(1174,12544240884268099321929),(1175,8412616103304641421340),(1177,8412616117598292582454),(1178,968391031027835033),(1179,1098981675453816996),(1180,1098977826827509908),(1181,1878051627853185044),(1182,1040437078246555702),(1183,9224227824150620070042),(1185,1148557009711120574),(1186,1540278906014556182),(1187,2150165700526935801809428260470790),(1188,75566940623001156706558099),(1189,9297978755151536250903),(1190,1531345379340755026),(1191,267425577478563625112409767956),(1192,419243330046222858619203276787411367157766),(1193,9002984003701568995476),(1194,1544790204102508580),(1195,999917328065290393),(1196,12544348966810663952413),(1197,262470492037476332790507159556),(1198,968384434092408968),(1199,8818412965326952366220),(1200,16712122581),(1201,1144019871287582878),(1202,963857191877664901),(1203,16711868597),(1204,9076770979996205965510),(1205,972895730301067411),(1206,1148555358362935479),(1207,3468402264857574031380),(1208,1319590975911280644),(1209,841868142865338988141386137620),(1210,31133455808773400576704534),(1211,9003038032051945513128),(1212,841868142126996347231526092820),(1213,1107994922022486151),(1215,140204712960220),(1216,9298185943824139460677),(1217,1144052852139696193),(1218,1107986125593821207),(1219,1107986125592780823),(1221,102768029566521018336034884),(1222,1697908742404227094),(1223,9408978988365301334044),(1224,1148524020133937318),(1225,1108007568553975958),(1226,1603389776018030628),(1227,139105000005820),(1228,31133566520765789206003734),(1229,7969952822025031950489),(1230,139654889152577),(1231,986407080079966358),(1232,1148536666665304214),(1233,1148518522441531542),(1234,1107986125795221654),(1235,1148518522441482390),(1236,1612349146651205670),(1237,1148536666665402518),(1238,15827729801442027421718),(1239,1148524020133961878),(1240,1612345298226036774),(1241,13208332683068834390054),(1242,1148557005885464757),(1243,12617996332616766644255),(1244,767599900499239686596781867061),(1245,139101174472878),(1246,1148553160883159219),(1247,12618036868861838114889),(1248,1148553159809417388),(1249,122060556402895),(1250,140202498261199),(1251,999917878961954963),(1252,959370086871089300),(1253,6752319063033396625460),(1254,1098981675319574661),(1255,126033652947595385855451156),(1256,1148557009710989502),(1257,93090424349583742737989661),(1258,9261373529272213880982),(1259,1148555360442638431),(1260,1148557008100319422),(1261,1139544860908814523),(1262,9408812373322977894601),(1263,17614096571487847391846150224063021060),(1264,981897982156210240),(1265,1144034165945630846),(1266,855784545655709849),(1267,17114456254),(1268,9003002018649834405909),(1270,140204712566957),(1271,1098981675453816980),(1272,76169005104756330500464694),(1273,76169005104756330836492342),(1274,1139542110049312935),(1275,1878051627853299780),(1276,1603340847884836932),(1277,4464598511229094789156),(1278,12617996332616565317651),(1279,13208332681420103868489),(1280,9334921779597931888692),(1281,1139516820879220900),(1282,8117134914162153488436),(1283,227056332455986),(1284,134702322122836),(1285,9002898420463094104198),(1286,4990022472863264925714901640593543),(1287,6973648475517619568776),(1289,8043748802220925706372),(1290,981902380337037398),(1291,869298094457880751),(1292,7969961829224622252167),(1293,7859209275848755560580),(1294,1531274456948449348),(1295,1148553159809441964),(1296,604183655912936430039030988932),(1297,17614157418716658088526419101206233092),(1298,1071986467646464175),(1299,9408979010357816631455),(1300,138551351042169),(1301,8412697195593711812805),(1302,4949472509843348838667799039115412),(1303,9076770979996407218326),(1304,1148557006153883817),(1305,1878060425020194884),(1306,1139529467410686085),(1307,73752444949314404689027219),(1308,9076667379610442653865),(1309,1148555360443285679),(1310,140204712829133),(1311,1148555360443162783),(1312,609136020754362200886062203080),(1313,1067478469435760772),(1314,1607835650211070020),(1315,93695551301644764265496583),(1316,9076653868811560542377),(1318,107605171299158485925003268),(1319,1076486768202145926),(1320,136905573982361),(1321,16711483492),(1322,626464158177998577594505142326),(1323,140204444647577),(1324,1139529467276329108),(1325,1648386740299874343),(1326,11275542592),(1327,13208620914545437368393),(1328,33249260510085932839911446),(1329,9003002018649834405957),(1330,1139548161054597308),(1331,135802303979684),(1332,31133566480230643780583444),(1334,16711483464),(1335,139104060350652),(1336,32644723813297375276466196),(1337,1148536115768516761),(1338,3088695),(1339,9003002018649834406021),(1340,9187469459386929922181),(1341,8191327264457945718919),(1342,139104060186781),(1343,140202632265903),(1344,1121509570268962950),(1345,4990042282019735149658621567631494),(1346,13134536697925339783204),(1347,990909030104211609),(1348,27649843256),(1350,122060556394697),(1351,27918278712),(1352,8117540287063193264261),(1353,139105000005852),(1354,1035941177416278183),(1355,140204511650014),(1356,972895730904801415),(1358,1130525566757953671),(1359,1148538865957093530),(1360,990910129817165977),(1361,8523368657784919343254),(1362,12953255964),(1363,1878099459092267090),(1364,1148557008100139191),(1365,1139529467276443796),(1366,9076798003793396162710),(1368,9076770979996205965462),(1369,1148557007630377143),(1371,972894631259308180),(1372,9076798002144061571207),(1373,1148557009576632508),(1374,9297920189662199619655),(1375,1139541011276013700),(1376,11363487116369903132692),(1377,93089686439286748240650260),(1378,10268532800),(1379,140204712845502),(1381,1148538865755807952),(1384,206716306645045),(1385,1107989974488637606),(1386,1148555358832697527),(1387,20737630264),(1389,8043708269823003770934),(1390,9408979010358152192181),(1395,1603338098971279396),(1396,10201071646),(1398,9408839382824302059689),(1399,11342643272),(1402,105564458254400),(1403,139649319157832),(1406,8412535045658174332982),(1409,105564458500160),(1412,113944468511401592092008479),(1413,981897982156013702),(1414,1148557009576493213),(1416,9408979010355534749844),(1417,140202632143007),(1419,1148557005482795156),(1420,631425892784853725417055871134)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720930,get4 s2720930 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720930 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x112c0c987650fad 0x9fc0af81590e3e 0x5ae476816b0886 0xd220c9c4d90505) (w 0x125c1aa804909a6 0x57c0c940498906 0xf0442a866b1136 0x9fc06d889084ff)) (q (w 0x16a428189e084ff 0x164c2b3848308f6 0x9d422587db01d6 0x57c221823702a6) (w 0x6b2075c00304fe 0x8a40cbc19703ea 0x36c4474283922a 0x5ac52e815f01d6))) (q (q (w 0x744768003003a 0x3ae58b8710803b 0x17cc4b7809f0136 0xa4e2438b1082d7) (w 0x872075c0eb0df1 0x161c04f871113da 0x26c1ef889b0d6e 0x172c0b580d101d6)) (q (w 0xc00e86f50782 0x874445871081d7 0x10d4388416b8df2 0x3440b5409f813e) (w 0x110c2e5809f0be6 0x1bd400e800301d6 0x2534588409f8dee 0xf042e5871105ca)))) (q (q (q (w 0x161c35b889b0dee 0x17cc06d86f1090e 0xc04f801d04b6 0x3ae1078336813f) (w 0x15420b5c4d915f9 0x5ae0b58325162e 0x260214dc4d91265 0xa8614d8325162e)) (q (w 0x26c44d816b07b5 0x25bc0e6825b0cd6 0x5ae1e085f310aa 0x117c056800d0cad) (w 0x24e447c848308f6 0x268c2b3860d1116 0xace3ba878d041e 0xade23d87b115b5))) (q (q (w 0x1eec2bb8a9705f2 0x1ecc2c9832f04ee 0x2af440542bb8f86 0x21641fb82bb162e) (w 0xf0415083db0cba 0xaea167c0d10c2e 0x27b434042bb89c2 0x83c4d182510332)) (q (w 0x21641fb82bb0af6 0x2b405c83df0cba 0xf0415982cf0136 0x1cda159c16b01a2) (w 0x24b43a442cf82a6 0x132c41e42d58e86 0xd264c0880b065e 0xb5419784cb0b81))))) (q (q (q (q (w 0xd2414983c10e86 0xfdc04d82cf0c2e 0x226c42c83df07b6 0x36c2c386b70d6a) (w 0x344159823704b6 0x27c2e583c102d6 0x1d5a0b5c003003a 0x1e643d483c1125a)) (q (w 0xfdc26787f88567 0xf04159865d10b2 0x1e4427087730af6 0x36c33642b38ee6) (w 0xacc12d85f305ab 0x7404f85cb02d6 0x22fc129416b8006 0x164c2b380d1134a))) (q (q (w 0x1dd43c685f30af6 0x19844d44253839a 0x66c118883d0a8a 0x2940bd818b0492) (w 0x83c07180ed0d02 0x2963e181830af6 0xace11a84870e75 0x13843d9829b0cd2)) (q (w 0x2c5c4c78a930f72 0x215c12980a50b26 0x215433786930cd6 0xa6e2fb87c2814b) (w 0x202a052c1030149 0x1dbc05f81830cd2 0x50c15987b8817f 0x2c5c4c7812f1526)))) (q (q (q (w 0xa841f080bf0b26 0x181412983c10c2e 0x19ac42b889b0ce6 0x2fe22180a510aa) (w 0x27c4097c1990d01 0x138452a42b38f86 0xf84159888b043a 0x2fc04d80ad0172)) (q (w 0xb8c335889b014a 0xb841e085f310aa 0xfda052c44304a6 0xcbc05fc695123e) (w 0x62c0cd883d1366 0x1f0c0c189f31016 0x8d424182b68307 0x2a4c33587b910ae))) (q (q (w 0xa8415d83f704ee 0x94c58b85930782 0xb841e086170306 0x294068844304a6) (w 0xc00e85cb02d6 0x4bc4f94183813e 0x15c0cb412f8f86 0x26d411489150d5e)) (q (w 0x2e4097856710ee 0x2940688183015a 0x172c0b5844304a6 0x296001801d013e) (w 0x1cdc097c48705c9 0x54c4a541838f1a 0xc241b983e0832f 0xa4c38a87430e92)))))) (q (q (q (q (q (w 0x164c48283c11526 0x8d622180630c2e 0x1c543a184451029 0x241403184e102a6) (w 0x8d404d83e10b26 0x21641fb8183032e 0x35c06e889b10ae 0x1adc35a80d101b6)) (q (w 0x8dc12d85870be6 0x27c2e583c1014a 0x5ac2218003003a 0x22401b80aa814b) (w 0x1e6433489791332 0x4c26787a109c2 0x19ac44d80631396 0x21543398605028a))) (q (q (w 0x1c6c33485c28027 0x2a4c009821d0482 0x1fc4171874f100e 0x164c3b985f304b6) (w 0x205444640138f52 0xde22283c10656 0x1e643fc80bf1365 0x9440c584e10f42)) (q (w 0x14144038761099e 0xf043c8857b043a 0x4c06887a90ee6 0x172c0b58443014a) (w 0xb54001801d013e 0x5ac22180a50026 0xc00e809f0b96 0x7614b82ee8027)))) (q (q (q (w 0x14240c4803f0359 0x85c3b0896501f6 0xbb40ca86bb043a 0x1fb401e89bb052e) (w 0x121c241847b0b26 0x25bc26b87110886 0x1be444d80a712b2 0x215433586fb06ae)) (q (w 0x1bd410d83c107ea 0x2260538356807b 0x1fb438083170715 0x120c23d8493065e) (w 0x1c240e881cf092e 0x66c1778ad50d62 0x7e42aa82170332 0xb1c10e88d10496))) (q (q (w 0xf406886fb0df2 0x27e00986f50006 0x87438881f90039 0xd5c37c82c712b2) (w 0xfdc335889b0df6 0xf0401e80d1013e 0x7637a80130006 0x1bec2f980db0e55)) (q (w 0x4c001801d04b2 0xf628187ec803b 0x90204fc48308f6 0x27c4e840a588c6) (w 0x118c36180a50bf6 0x1be421b87110af6 0x17cc2e580d10436 0x4c00e800304ba))))) (q (q (q (q (w 0x66c25d8708813f 0x214c12a85110316 0x14f4101857b0bf6 0xd6c38340a58482) (w 0x18c110822304e6 0x2fe38883df0886 0x194c19984d30e11 0x89c380801f0baa)) (q (w 0x1bbc13d8445006e 0x1c443df80bf014a 0x179c06886f50df2 0xec031868f0d82) (w 0x1ad442c83f70b96 0xdd422180030be6 0xf0404f83e107be 0x9742c386b71136))) (q (q (w 0x1bba04fc013003a 0x179c10289d302a2 0x36c37885870d82 0x4c00e825d0be6) (w 0x9d200ec003013e 0x74009809f814e 0x194c1958af4814b 0x1a404681170baa)) (q (w 0x4cc371873d00da 0x57c0ae8153026a 0x161c0e6803b00c6 0x17fc42c86b707ee) (w 0x199c32e889b12de 0x9d44ac844b050a 0x7400980030782 0x124291408d814a)))) (q (q (q (w 0x41c084815f0f96 0x142428580748093 0x158c0bf85a90066 0xc0c024834b12e6) (w 0x19ac221889b07c2 0x1b24081885512de 0xf041fa80d1020e 0x1262c9815d02be)) (q (w 0x25cc221856311bd 0x14844f040bf87be 0x22fc264845308be 0x100442f824b0aae) (w 0xca419787d3127a 0x2fc32e885907ee 0x8740d884e10f96 0x1f6c2bd85930092))) (q (q (w 0x29741e0815f0f5a 0x2172024c275025a 0xf8400f81c50446 0x226c44e822107be) (w 0x1adc35a80d70bce 0x2b4446185f30d82 0x2340248259040a 0x4c00183c1014a)) (q (w 0x97a024c01d00c6 0x1dd43c6871908c6 0xcbc2678728811b 0x2340ac86170e46) (w 0x161c35a868f01a2 0x29c04d85cb04ba 0x23406d876a811b 0x1ad442c83f7014e))))))) (q (q (q (q (q (q (w 0x9742f983c10b0e 0x4c00e80490006 0x18640f78082811b 0x1d8c02a838f072e) (w 0x175418985eb0ca6 0x89c00f85d30bb6 0x9ec2228037040e 0x1c6436e80d513a6)) (q (w 0xec12e806302ca 0xf041f083df06ea 0x12cc270892e806f 0x110c36085e70e62) (w 0xf041f0830307be 0x9742c386b71136 0xaac1cc405582b2 0x175418987630c32))) (q (q (w 0x254440a801f0bb6 0x11141048207044e 0xdc02a89d304f6 0x18ec031815902ba) (w 0xec36085ed0bce 0xf041f083df0b96 0x9742c386b71136 0x1560068b0a806f)) (q (w 0xfda041c00d15b5 0x17cc35a8859006e 0xf04046801d0006 0x4c024825d0b0e) (w 0x7c13c885c803b 0x35c44e82210446 0xf7c1f0801d040a 0xfdc01d85cb011a)))) (q (q (q (w 0x1ad42f3889b10b2 0x161c2f986c10d6e 0x4c031804904ba 0x6f2009c0030782) (w 0xbbc50b801d857e 0x1b1414a81ff006f 0x12600987128077 0x23600987dd02be)) (q (w 0x232052c31112b5 0x4c422640bf8b96 0x1002084c34b065e 0x54c0244131841e) (w 0x96c2f980db0eaa 0x5960098003011a 0x239c2b3809b0dc1 0x2fc42887c511e2))) (q (q (w 0x4c0b280490f1e 0x21644df880c82d7 0xf6425686830c2e 0x4c441f84a102d6) (w 0x8c441a88e702da 0x1f14107832511e2 0x2fc428856702ca 0x12400183c10136)) (q (w 0x267205fc0130f1e 0x1f143c788e711e2 0x4c57b878e82d7 0x222426c844c82ff) (w 0x20fc0bf834b065e 0x5943e2816b0262 0x4c3c78003017e 0x12205fc049011a))))) (q (q (q (q (w 0x4c05f87ab0c2a 0xf84084817e8093 0x226c42c83f70092 0x9742c386b70d6a) (w 0x1e3c04680bf0f56 0xe1e080030026 0x1c42009ca5d0de9 0xa024c6fb1402)) (q (w 0x11d4395408d8b8a 0x12205fc6fb0006 0x19a457741098136 0xaf406d86ef0e0e) (w 0xa54395815b023a 0x26c04681090e22 0x42600980bf0006 0x159c14a86ab1199))) (q (q (w 0x110c27b894e823b 0x1c2446685ab0942 0x24438381310346 0x1b14230809d02da) (w 0x159c14a815b1406 0x1241eb87110df2 0x42404680130782 0x1ec05287068093)) (q (w 0xf8445c811300fe 0x11242228143028a 0x25bc302889b0886 0xaf406d86730cd6) (w 0x1cac36d86ef136e 0x1c440b0815b052a 0x23402482370002 0x2fc00183c10212)))) (q (q (q (w 0x57c024c6f70df6 0x1fe26c892680f7 0x11d4024807b111d 0xb1400e40a58006) (w 0x16b42218192803b 0x1cf44db866b1136 0x8bc3d6855502a6 0x2fe2b383c113de)) (q (w 0x185c15486690f95 0xc9436488e90fa2 0x138403f410991e2 0x64c47583e080ff) (w 0x1eb4302889b057a 0x215408486730cd6 0xfda084c07f0782 0x5b419784a112aa))) (q (q (w 0x4c411887d10fa6 0x1eb43e5820f064a 0x42406880db0c2e 0x24540a9873d00fe) (w 0xc1e080bf089e 0x4c43e940bf8ace 0x26dc3e587ad065e 0x222432e885909c2)) (q (w 0xa0c1e0807f1316 0x42c081867d1122 0x2fc04d80ad0172 0x124009808d0fb6) (w 0x62203dc07b014a 0x23b203fc1ad09b2 0x277a024c04900f6 0x24544f7407b8616)))))) (q (q (q (q (q (w 0x29608c89e4811b 0x2fe48a81dd0359 0x12600185c90091 0xc23a85c91121) (w 0x11d42e48ae88213 0x1bea084c1090006 0x27c024410b82aa 0x2c0a04fc0030b92)) (q (w 0x172413a41138b92 0xcbc0af81128233 0x50e0af8af48227 0x27c44481138226) (w 0x27e08480030b92 0x133c384832f15dd 0x17240448889028b 0x27c08480490006))) (q (q (w 0x44e2e48112813f 0x57c2e484d912e5 0x19ac44d81430696 0xf042e4811307ee) (w 0x27c1ec81090006 0x2bbc18485d88227 0x2c0a04fc09f0226 0xcbc0a1411382be)) (q (w 0xfdc2c3825d0226 0x197444d88590d6e 0x44e08480490782 0x44c1ef80a70231) (w 0xf04024809f0006 0x21640a283f68227 0x172404483df0cba 0x27c08480030226)))) (q (q (q (w 0x2972024c3c10092 0xc02486f50b92 0x1f540af870a8007 0x22600185c90093) (w 0x62c0cd84bb106d 0x211204fc4eb09d2 0x2bb43ea85cb01be 0x1e1c23687bd1092)) (q (w 0x37e00187a30112 0x1a3c430809f1309 0x1adc35a863110b2 0x2112084c4eb09da) (w 0x17ec089c5cb13da 0x15ec4c8824d0faa 0x44c3ea4119841e 0x215406889af1346))) (q (q (w 0x46404f8695123e 0x1e8c3c387bd01be 0x37e00180891092 0x44e00185cb0091) (w 0x20dc3b384e11009 0x46635a8a970d1e 0x13ac274825b0b0e 0x21242c980df0f0e)) (q (w 0xc08988450112 0x50c51887d48287 0x1e8c3c38113108a 0x11b400180891092) (w 0x36c149874c828b 0x23543ea825b0be6 0x44c42280891092 0x1e1c3d180df028a))))) (q (q (q (q (w 0x9dc3d841658006 0x211404488490286 0x2b432a87870226 0x1c2c3d181650172) (w 0x110c13f41438006 0x1c2c0898143140a 0x1e1c04480df028a 0x281c35a40898006)) (q (w 0x46206fc20515a2 0x21242c388450b26 0x13a42e4825d0b96 0xc044878709d6) (w 0x11d40aa874c8227 0x226c4ac81568233 0x21144c8809f0d22 0x37c3de87d51552))) (q (q (w 0x4644248ad50aaa 0x1e1c23681130faa 0xf0404480df0f7a 0x2a9c084409f8006) (w 0x21242c3857b0d6e 0x13ac27685c904ba 0x22406f87bd0f0e 0x12404f80030782)) (q (w 0x224c4d940038006 0x13c449640498ee2 0x27e3af89a28113 0x299a06fca39050d) (w 0x2fa084c177141e 0x1b445140bf8452 0x27a089c449061e 0x1fd204fc17702f6)))) (q (q (q (w 0x2e4056875f066e 0x8bc48a81ca8233 0x37e10780de8287 0xd3a08cc20f0231) (w 0x19bc0d68649009e 0x1243b8816d0316 0x133c41d832f0c5e 0xc2400183c103ea)) (q (w 0x18bc1308048809f 0x7d41e084cf1076 0x2b40d582308093 0x16c02b87f50426) (w 0x12640489150092 0x1220a2c51f0a69 0x21ec496404989c2 0x138440441578782))) (q (q (w 0x16c02b868082cb 0x2dc145822a82d7 0xe4400a8a2282ff 0x1994494834f125a) (w 0x1a0c34588590c96 0x18bc25680d701ba 0xf04250832f14d2 0x291425640158612)) (q (w 0xcd40c782448307 0x8440bb81bc8313 0xf6a0c9c22f0456 0xc38741978d0e) (w 0x7160f3828e8347 0x1cba0f7c5c70fb1 0x82622581f982b2 0x247c34986d30a6d)))))))) (q (q (q (q (q (q (q (w 0x11c428983f70cde 0x46458b42238666 0x251c03d8a70844f 0x138406a80d91012) (w 0x13dc41884a10092 0x21a42d685a91526 0x88c0a9829d0ea2 0x4c441d8227109e)) (q (w 0x23c4397875f088a 0x824438884d0e82 0x88e00183c10886 0x22625083c10111) (w 0x20c4267883b02ca 0x46404f83250462 0x83c00185c7109e 0x27c0af87d8813f))) (q (q (w 0xc240c1409f8006 0x8c4418816d0942 0xf7208cc20f064a 0x27423a88310612) (w 0x42405280bf0ea2 0x2c40cc805704a2 0x46404d80ad0fea 0x20ec10783c1065e)) (q (w 0xc478875f0262 0x2134113884f02ca 0x1c3c111809f10e2 0x27603180030f82) (w 0x27e0018209013d 0x1fd447480ad0119 0x21c442688f10ebe 0x27415480b1013e)))) (q (q (q (w 0xc26f87c10e1e 0x27634782c8811b 0x119c04fc5a11465 0xc241e084a10112) (w 0x296267883a8113 0x171c42788090112 0x15ac41884e10006 0x28fc3a840898006)) (q (w 0x13c2a7855501b6 0xc05b817f0462 0x150411d89b2809f 0x1974332859f0d1e) (w 0x112c4968157032e 0x540b6804f0e5e 0x20c441d83090942 0x41e084d9099e))) (q (q (w 0xc2e3884f046e 0xc404808d0112 0x13e26c8830802b 0x5627080150345) (w 0x1f64044c15f0e1d 0x5600180150163 0x19ac44d80491315 0x54c3a8847510aa)) (q (w 0x36c35640b78782 0x21c418480b7017f 0x20ea05bc003109a 0x55c2368109952e) (w 0x221415784430cd2 0x20c40a980490ea2 0x164c277872f09b2 0x20c405b884f017e))))) (q (q (q (q (w 0xc426887109b2 0x138400188090e1e 0xa608080288093 0x2c205bc52109e9) (w 0xc04680150092 0x11ec24186d0802b 0x23604f866a8093 0x1e9a00ac4df0029)) (q (w 0x5600a800309be 0x12840ab808d0ee1 0x114c22f8010811b 0x2fe07380e0813f) (w 0x20ea070c0a703f1 0x4660c5819b1366 0x2132098c97b05f9 0x121c07441578b8e))) (q (q (w 0x60e2e3884e81d3 0x65e1fb832f0149 0x274a0cdc4430ba1 0x24843bd41a38c3e) (w 0x68c313420990de 0x88e3cb88548347 0x197442c87710149 0xf04404830907c2)) (q (w 0x14f411240a589c2 0x38400a422791ca 0x1b4211ac0030e1e 0x29211dc45308be) (w 0x382052c2350006 0x238411340e18006 0x1774188817107c2 0x11cc06c80d506ba)))) (q (q (q (w 0x1d4413d811308de 0x5740a9872f0dd2 0xc3f983c102b2 0x5405880a501c2) (w 0x1a7200ac0030e1e 0x65a052c20504ae 0xc241f0865d10b2 0x5400181650782)) (q (w 0x14140de4015846a 0xc00a804e81ab 0x7fc2828036802b 0x52027c5af006f) (w 0x57c37a40e189be 0x137c3bb84df0227 0xa5424c86f282cb 0x1ee179807a832f))) (q (q (w 0x20b4113c30914e1 0xbbc28282c0846b 0x543c542418b56 0x94e47686f6848b) (w 0x1ae09a806d00d5 0x912036c597127d 0x1820b2c1651082 0x5543a44245807e)) (q (w 0x596001816484ab 0x7f212fc5191375 0x96409541a5834a 0x98628189e28257) (w 0x1e2a050c0a10a69 0xb7c37a427994da 0xcbc10482ce84ff 0x81437a84cd0f0a)))))) (q (q (q (q (q (w 0x1dcc0b2827f0eea 0x9e63c58279039a 0xa0e28484690b51 0x274a149c2650545) (w 0x105c3f542a1840a 0xace2098a348557 0x2442141c5630505 0x123451342b785ee)) (q (w 0x70e0e186988577 0x23d2055c0630155 0xf2404742c58b02 0xb3e1078b18811f) (w 0xc8a0c4c0dd0311 0xe142588a7909ba 0x16a4212854d07d2 0x15744b0854b08b6))) (q (q (w 0xb8e18483e085ab 0x15743c78a570de9 0xa7c23186f285cb 0xbce49d8690853f) (w 0x5ca13fc27f0ee9 0x18b40e3820d12e2 0x191c3338017044e 0xc241718a690942)) (q (w 0x294c1e08189065e 0x9fc15884cd0f0a 0xb9453681cd0ef2 0x5960b282790436) (w 0x626271880501c1 0x16b42d7859701a9 0x6260c4816481ab 0x38427384eb0469)))) (q (q (q (w 0x5940c483c109b6 0x596420801481c3 0xabc06d82570445 0x3840b24189840a) (w 0x1e2a070c0e10f16 0x4020b2c83109b2 0x24e4087818702a6 0x22842a780270462)) (q (w 0x1bd42ae843105be 0x9e4070809b07ea 0x137c013c78b09aa 0x61e48a819281c3) (w 0x3844208015004d 0x159c0c340158006 0x24544ed81bc804f 0x15c17d40e18ace))) (q (q (w 0x64e00a877e830f 0x71e05983cf11b5 0x219a016c02d07d5 0x8362b285930f92) (w 0x88e229845f06a1 0x89e22b84650da1 0xc8a11ac1dd0379 0x3c17d427986f6)) (q (w 0x9fe18f831b001a 0x28ac00782ff07e1 0x27f2158c00d0012 0x11d439e42df8792) (w 0xfaa172c15f0fba 0xc8c28642f78136 0xc3e26f877c8617 0x146c11384410da1))))) (q (q (q (q (w 0x164c4e885bf0a9a 0x2bc0c34227947a 0xfa453b83ed00fe 0x9645848ad0830f) (w 0x8841df89e88627 0x2b4218bc86107f2 0x89a192c0db131a 0x83445f81bd04ce)) (q (w 0x22d2113c5930aca 0x1b0435a862d10b2 0xc342e9432b8b0e 0x15540bb822c8667) (w 0x7fc46482410582 0x10c03b4241852a 0xb0652183f080ef 0xe7428281c90a69))) (q (q (w 0xd2606d86f0866f 0xd560d881b305b9 0x3417f80c707e1 0x142413f800f0012) (w 0xb6c45f43578aca 0x3444cc42db8b26 0xd6e126824f0316 0x243a1b9c38507d5)) (q (w 0x146c2bd8853066e 0x99c09c82a2866f 0x116c3c78a9f06eb 0x11ec54b437f879a) (w 0xdfe282837e871f 0xbe4211857709c9 0x1e3c1c8c45b138a 0xdfe281837f00aa)))) (q (q (q (w 0xdfc22d88670f1d 0xe562e4877686ff 0xdfe3c5811306fe 0x21dc3c583950f1d) (w 0x116c089856506fe 0x116c4bf878e86ff 0x44c1bf878b072a 0x11d415e832a86ff)) (q (w 0x5541ea439781b6 0xe660068009001e 0xe761bf845b0e19 0x49400380b50581) (w 0xf3423d8a9f0eda 0xd64097839100aa 0x30c2b2878f147a 0x159443b828d08b6))) (q (q (w 0xdfc1ca878f08b6 0x21fa160c78b073a 0x116c25280150b3a 0xb0445c8295072a) (w 0xb063c5845b06fe 0xe5a06ac9bb01a9 0x261c4d9437f84b2 0xcbc42c868f07fa)) (q (w 0x16fc23d87ec8723 0x57c51e851d0596 0xe562b2845b01aa 0xe561ca815f0e25) (w 0x1c4c088c2cb0221 0x3540af83950a3e 0x160a1cac56508b6 0x127c10c855b099e))))))) (q (q (q (q (q (q (w 0xc0c19184a9000e 0x9cc110809b07e2 0xf342d485ad09ee 0x116c2b283630b2a) (w 0xedc29a4219836e 0x138410c83990a06 0x1da4380421983fe 0x144428c84e10e12)) (q (w 0x179c42b868f0432 0x2b4436086b70d6a 0xfd41bf8259040a 0x159422d80d502be) (w 0x1bda10cc2370b66 0x86412a439982be 0x1be210cc39906fe 0x91403f425582be))) (q (q (w 0x65447484e112ca 0x7fc0aa8161003a 0x86412a42458362 0x159422d80d5048a) (w 0xb041ca83f502be 0x29bc2ca803c8433 0x57c10c8295119a 0xdfc395403d88b6)) (q (w 0xfd412286f90732 0x159422d80d5072a 0x1a0c255421982be 0xe5c23a84a11106) (w 0x1be4383872b0e12 0x5b40d5804d0652 0x2d4062822d06ca 0x175c07e855503ca)))) (q (q (q (w 0x23344648a17023a 0x133c10c82950482 0xecc28f853509ee 0xfd406a8395007a) (w 0xb040ff845b0aca 0xf60af870f02be 0x159443b826114dd 0x140c158404d88b6)) (q (w 0x3f61b5856507e6 0x3f404d8ad70255 0x109c1b5804d04e6 0x1bc2026c25908b6) (w 0x18b40de877b1626 0x11ec54f86c104ce 0x8343f68587079a 0x1bec3898a3d10ee))) (q (q (w 0x96422d8565009a 0x2a7a026c4e1040a 0x4415183cd04ce 0x56451e8877041a) (w 0x116c2b286f70f56 0x874041404d809a 0x1272041ca3d041a 0x8762478219876e)) (q (w 0x3f4081808313c6 0x116c213815306d6 0x1fb423d89d08107 0x28f4106857b0bf6) (w 0x90622d87130df2 0x13412084e10105 0x2d4417404d87ea 0xf3454f8125000e))))) (q (q (q (q (w 0x3c05e86b08107 0x20c00482b1001a 0x30c2b28a3d025e 0x116c14e80e1036e) (w 0x109c05e80fc836f 0x13840db871308b6 0x8744f0404d809a 0x116c213815306d6)) (q (w 0x13842d983f50df6 0x1a8a026c04d0b92 0x1f9c0ec85150c22 0x128419787691366) (w 0x36c06c84cf107e 0x179c42c868f062e 0x9742c386c10d6a 0x20343d5846d04f6))) (q (q (w 0x1d5439988350fba 0x54c0ac89c5093a 0xe3422d8565084e 0xc4c37840d98766) (w 0x16fc37c82a905b6 0x21dc28d83370906 0xfc207ec6f70e26 0xeac09d83470ae2)) (q (w 0x16fc45f81e50526 0x834241854d0aee 0x164c43b82f90a36 0xecc1af845b0aca) (w 0x159406c80fc836f 0x1acc19140d988b6 0x2a1c05e8a590ab2 0xd1a07ec45b084e)))) (q (q (q (w 0x58c0f283ab00ee 0xd7c241812f0b7e 0x38428f83b306ce 0x7d42678713053a) (w 0x3f414e83f501c2 0xd7c22d80d90186 0x154c0c3407789c2 0x7d448381950b5a)) (q (w 0xc2a06cc5650362 0x61e22d856514ee 0x154c2ac88bf06b5 0x1f4c06c81870a9a) (w 0xb941bf87ad099e 0x109c0a981590e7a 0x1f2c2d9845b0aca 0xd7c37d87930fa2))) (q (q (w 0x3f437d40d980ee 0x1dc2e4835f01b2 0x20a026c4e1009a 0x99c58983750186) (w 0xf3423d8a9f044e 0x28f443b820d0da2 0x1b4203bc45b0aca 0x54c1b5848f0432)) (q (w 0x1dc387845b084e 0xf4160804d07ea 0x1a5203bc2c109c2 0x93c08c80d1135a) (w 0x292041c7c1049a 0xcbc04180db1216 0x141414984cf1076 0x15641df85a90b5a)))))) (q (q (q (q (q (w 0x5640c3854d0aa6 0x20c422d8565084e 0x1c3c3d388090fb2 0xd7c23684850ea2) (w 0x20e1fa81b7109e 0x20c24e84270e1d 0x13403b83b308b6 0x1c3a041c2c1007a)) (q (w 0xb04026808301fa 0x138403b835f007a 0xf616084d90582 0x8b2026c5250221) (w 0xa54466817d0aaa 0x20e04880c680ef 0x159413f83570879 0x3417f40c388b6))) (q (q (w 0x71c06085530506 0x116c13f80c30a1a 0xf616a803c8183 0x133c40940c38326) (w 0x1d1406d832a81b3 0x11ec4e040fd8552 0x140c0e883510bf6 0x88c2c985ad0b52)) (q (w 0x2da088c57b05f2 0xccc1a640b78906 0x14544ff839305be 0x1da44d981bb03b2) (w 0x192c06c832f0942 0x1ad435f88590d1e 0x1b5c36a8ad10c7a 0xb8451885cd0f36)))) (q (q (q (w 0x5401e87df0b3a 0x141429a40d98b66 0x88c09e81bd0766 0x16fc2a182db05a6) (w 0x4662438b13121e 0x36c3bd853f0ee1 0x144408c874502fb 0x64e01e80150ed2)) (q (w 0x8f408c846d01f9 0x64c4098517152e 0x1ad431688590d1e 0x1f3412d85870d82) (w 0xf400a859301b2 0x3f60af870281b3 0x206c2e487cd002a 0x36600a803d01b2))) (q (q (w 0x11ec29a83b706a1 0x214c487850503f6 0x1ad434787690a22 0x5d43e6825d0b0e) (w 0x44417c88131176 0x3643da857b099e 0x1f3206cc03d002a 0x36440d85c901fa)) (q (w 0x205c0618015007a 0x5401e88110ffe 0x36614e80e0807b 0x136401e84df0185) (w 0xf606184e10186 0x30e2748769106d 0x26cc2f881d90d41 0xbfa061c0c30ed2))))) (q (q (q (q (w 0xba452440e18012 0x4462ac854d1376 0x28c03480530041 0x1e1a010c171061a) (w 0x130a034c837099e 0x2a2208cc4071572 0xb140c584c10d1e 0x13ac27483290806)) (q (w 0x151c08c417188fe 0x106c23f89010a8a 0x104c20341198b02 0x9743d141758796) (w 0x25b43f288f90faa 0x151c2ac81710caa 0x26ac162804b0aa6 0x10745398841138e))) (q (q (w 0x1c2c078847f0232 0x20843de884900d2 0x1a62e48ac48097 0x208c1d08a810f0d) (w 0x93c2ac840b081a 0x46621080f10b02 0x103441183a11501 0x29442a386230816)) (q (w 0x3c42c08119048e 0x152452841198842 0x3c42c0811904a2 0x46403488408233) (w 0x151c20340698f7a 0x12c034870a8233 0x24341ef404b9042 0x29c08f895880d3)))) (q (q (q (w 0x99c09c8124823f 0xdaa0b8c147012a 0x114c44041938772 0x157429885a8836f) (w 0x6f20ddc59508a6 0x10242be8a9503d6 0x14ac3828367155a 0x52c0a481b70a66)) (q (w 0x54c01e8121028e 0x16a42d681d1093a 0x1c12090c59508a6 0x54c01e81210fee) (w 0x51c20587048243 0x4842a185470882 0x114c2ca8153007a 0x51e12c86f88243))) (q (q (w 0x494204800b0689 0xd120a4c26702e2 0x150c520414b9572 0x16ba0a4c1490b5a) (w 0x2ab40b881c78a62 0xf443fb81490afa 0xd9c24e81590242 0x7960db84530b2a)) (q (w 0x9ec10cc9cf151d 0x89e12e821d814e 0x1edc4fc825b05e9 0x207454b8add103e) (w 0x159c2d484f71526 0x91e2e488288483 0xc24113879d0482 0x1f3c4008725103a))))))))) (q (q (q (q (q (q (q (q (w 0x57c0ac8a9303ca 0x6dc00a84530b2a 0x1fdc09c81c683cb 0x1c120e3c453093a) (w 0x4840b181c7002a 0x114c24e83bd03ca 0x16bc01b86f4844f 0x2ae404a817101f2)) (q (w 0x1fdc0a4857d155a 0x4841b3870507a2 0x56c2ca81b7002a 0x7960f28453044e) (w 0x16bc15f853305dd 0x2540b880f9024a 0x5242be8aad1572 0x16541b383d10fee))) (q (q (w 0x114c0ad8121093a 0x114c24e83bd02c6 0x20920e3c1c70242 0x114c24e81c70376) (w 0x12741dc81e5002a 0x137c3c041bb88a6 0x68c0524227904a 0x2963e0820504ae)) (q (w 0x23043ec872f109e 0x5c407885ad099a 0x15f454b8aad01a2 0x89c1e887f70292) (w 0x6ec0af8159036e 0x16541b3801503ca 0x17f20d1c12108a6 0x206c0b885ad0b92)))) (q (q (q (w 0x15f454b87cd155a 0x57c0ac81490326 0xd9c1e887f7038e 0x484229849d0b2a) (w 0xf440741218346 0x114c24e81930293 0x1f3a090c1210346 0xee40904193807a)) (q (w 0x1102090c453093a 0x15941e685ad0272 0x68e22985950e06 0x6de1f88a931485) (w 0x16a409280070126 0x5542b285ad04ce 0x110413381d10546 0x108c1e685ad0b52))) (q (q (w 0x114c2ca880f0aca 0x24e01e81a30242 0x20a20ddc54d0881 0x16b448a85c91626) (w 0x6da0e3c59508a6 0x71c0928007016a 0x203c21183cd0882 0x16b42d4828d007a)) (q (w 0x24c4668a090326 0x48422985950b3a 0x104c38140938346 0x522049c1210126) (w 0x4840498427083a 0x26ec0b888e88127 0x2832027c04f05d2 0x614019836901ee))))) (q (q (q (q (w 0x1d42d685630642 0x6cc135826704da 0x16042ca8363024a 0x6740de403387a2) (w 0xa5c2684075803a 0x10441a280750293 0x2c04a8123012e 0x19c02780650066)) (q (w 0xd9c0aa816102b6 0x16043fb8453119a 0x104c20e83d10b2a 0xce23c81210832) (w 0x13e38280150e05 0x1c12032c47b15a9 0xce01e815f0066 0x116c01d824501a9))) (q (q (w 0x69417740758aca 0x280c14a8181003a 0x203c4e38460812f 0x1c340cb845b0926) (w 0x25e01e8097053e 0x21b4537833b1485 0x6c414b819f0efe 0x1604079889704a2)) (q (w 0x1e0410b800b000e 0xce420340d5807a 0xacc0638aaa8247 0x1e040b8c3cb0826) (w 0xf406a877f02b6 0x271c1cf40d5812e 0xacc060847d02ea 0x1e042c083cb0826)))) (q (q (q (w 0x25c06a877f0066 0x1d603a8097807a 0x11f41748383001d 0x85c07989c7049e) (w 0x21b401d815b02e2 0xcc03a85810826 0x3cc44b403b812e 0x1d610786c508c2)) (q (w 0x1d201dc03b0e05 0xafc09440758b02 0xf4c079824f0132 0x26ea04bc581042e) (w 0x7aa06ac2e911d2 0xbf400483a50746 0x117c2498499080e 0x60618489f882e3))) (q (q (w 0xbac32d82ed00d9 0x16b424c82c480db 0x3542aa854914ca 0x3de07b83e70332) (w 0x5e4011803703a5 0x6161d185348047 0x126424d87ed0812 0xdc2d7845f0926)) (q (w 0x19c04b812700da 0x42c01d83d700ea 0xcc552812d05c2 0xbbc00e80230492) (w 0x3dc358812700da 0xf5c03a8067012e 0x4b4170810b0076 0x50200ec033154a)))))) (q (q (q (q (q (w 0x111448c88bd0572 0x894035816f0892 0x1a3430285e70bfe 0x7ac0c0838d00f2) (w 0x1c0438387090fda 0x136426785030a52 0x1d8410184f709c2 0x6540b880d1049a)) (q (w 0x26ec08880d503aa 0x12c00e827305d2 0x18c2c08237002a 0x10dc3788ab30e26) (w 0x1b437b81610db6 0x19c04b80f7024e 0x42c01d83d700ea 0xcc552812d05c2))) (q (q (w 0x7601d80150e0a 0x8e23e84190245 0x760af801d0de9 0xce50a801506a1) (w 0x243a01bca751235 0x341a2403b8af2 0xbec436404b8736 0x1b62a1887280cf)) (q (w 0x46203ac4790241 0x120407c40798a86 0x3562a589d4812f 0xfa207bc00501f1) (w 0x15641f7410b88b2 0x156420341118a92 0xbfc20341198a9e 0x172434f412385fa)))) (q (q (q (w 0x23142a48040824f 0x1062ba843109be 0x21642da89d707f9 0x5060ff81ac825b) (w 0x19f20b7c03d0f39 0x11fc01d41718b92 0xe4c196834c8327 0x6761a28410832f)) (q (w 0x218a0cfc39b0689 0x11fc4c941a384b2 0x110c47784a8836f 0xb8c13983e50a76) (w 0x79621483e8838f 0x2ae20f5c47d1571 0x14e41fd424188f2 0x26bc0238990848b))) (q (q (w 0x172c4134261841e 0x9743ce88f104d7 0x734382825b0f6e 0x3ae07680ea84db) (w 0x3b607180ed0d49 0x9aa141c0bd1391 0x3b405689a5004e 0x15ec075826d0d4a)) (q (w 0x1c143db879d048e 0x9e0e6825b04ba 0x187c4e980a711fd 0xa1408f40ed9136) (w 0x215c17883da823f 0xc401642479136 0xe8c1d38408805b 0x15f419f89688063))))) (q (q (q (q (w 0x9b62b68a3684d7 0x9b214bc99d0fb9 0x11e4556426d879e 0xf3c05a83ec853f) (w 0x95c43242a38ada 0x137c3c642b1855e 0x284c19c80088573 0xb0618d8ab6857f)) (q (w 0x1032169c4df0ee5 0x1406342d5857e 0xb7e0418a2085b7 0x461d983b70021) (w 0x3d62c080f51325 0x692172c2cb1475 0xd120d2c1f71376 0x1e6a015c02b0e7e))) (q (q (w 0x1074213879d0006 0xd4c2b4832283ef 0xba61f583ed06f6 0xbc61e58417080d) (w 0x291a17ac581116d 0x122c01d40398072 0x4424e403b8a36 0x7dc04f847f0242)) (q (w 0x4616987a702de 0xb6a04fc3431545 0xbc22041f78016 0x157c0f2402f87d2) (w 0x22fc0f3890e83cb 0x15940f3c5930b7a 0x127420e870285b7 0x88c0498351076e)))) (q (q (q (w 0xf4407803b08fe 0x172c2e488191036 0x9940e482348127 0x30e25a80c28447) (w 0x1f6a11aca2910a1 0xf4449242658b92 0x24e43f2891c85ff 0x17ec569430b841e)) (q (w 0xc6e1e0811e862f 0xc8640b80151049 0xcae228845900a9 0xcb64d88a5b0591) (w 0x1b420dbc579036d 0x231a199c45108b2 0x120407a43378ada 0x1962cc806481eb))) (q (q (w 0x1da120c3d10481 0xc2412340778ace 0x1c442e28712848f 0xcee2cc838e8673) (w 0x197a1a1c5cb0e21 0xecc32c41b18362 0x3cc0ce4347876e 0x1f3a0cec5810016)) (q (w 0xd463ec87cd0006 0x2ae2020c4cd0081 0x270a1a9c57908fe 0xed41a2435788fa) (w 0xd7c24e8a9d080e 0x1cc21a2c5530a96 0xc4134363807a 0xdae213841d1032))))))) (q (q (q (q (q (q (w 0xb8a0a5c14b00f1 0xedc19343758782 0xdfe22e8a9086f7 0x12ac0eb83070385) (w 0x202c41982e7095a 0x138426c827302da 0x82c40c8283114a 0x90c00182030a7a)) (q (w 0x96c1578827047e 0x18ec340829b01de 0x1adc42b86c10c5a 0x5b44ca41c381a2) (w 0x14f440c88a504da 0x209c12d877b0006 0x32c07287c31066 0x1d4c0e180e30426))) (q (q (w 0x215c360862d02a6 0x32e1b587a90d6e 0x14bc2a185bb1305 0xa9410882690462) (w 0x8ac0d681c90446 0x70e17080b902f6 0x70c11581b10369 0x1f6c05c800502f6)) (q (w 0xc41380f10f1a 0x21320dac15902be 0x1a020e1c2b90006 0x3ae07580b9015a) (w 0x37619a80dd12e9 0x1f0c45880e30535 0x96c06585868393 0xae4426821b0fb6)))) (q (q (q (w 0x28240e482370202 0x6e2065c3f50386 0x8ac10881b1027a 0x39c02d817b0d66) (w 0x8dc0af80cb017e 0x70c50488190392 0x99c0d881bc817f 0x84c2ef83371272)) (q (w 0xdac08740cb879e 0x213450480cb02d6 0x70c40c80bf0572 0x32e3c680bf82be) (w 0x39e07780e50d01 0x4061e68451150d 0xc740ac80bf0c7d 0xb0455083eb104e))) (q (q (w 0x15b405e84590222 0x564065413d884e 0x32e5508827017a 0x21442bc81f30b61) (w 0x57c0d888b304ca 0x209c23e82b9109a 0x11f453d8a0b017e 0x2fc41389350796)) (q (w 0xc9c065845d0f1a 0x2f42138101027a 0x2b409840bf8ada 0x21e2065c20f0172) (w 0x10ec09441318a8e 0x4e42a1840b029a 0x84c2ef823104ce 0x70c413810f02d6))))) (q (q (q (q (w 0x4c411580bf1032 0x39c08381b48263 0x20640e188270262 0x70c413841d017e) (w 0x8d2083c0bf1032 0xf4c20e815f1356 0x41c0bd80e70d02 0x2fc40c81c3104e)) (q (w 0x15c20e810e820f 0x70c413810701de 0x2132083c0bf1032 0x70c41381070e6a) (w 0x209a083c0bf1032 0x2fc40c81c30e6a 0x12740cd86b68263 0xc9c12d83b70b0e))) (q (q (w 0xa7c3e183bf0682 0x3ac1a989a108fe 0x26c51482970af2 0x1a040e1882701ce) (w 0x41c08680b9015a 0x2fc40c8131109a 0x1ea05fc15f0fb6 0xf941ef83c3078a)) (q (w 0x3941e989aa80f7 0x2fc3c640eb883a 0x41e2708780817f 0xf941718377056d) (w 0x251411f410d8612 0xfaa098c62510b2 0x15142dc4139863a 0x52e2a3814a827b)))) (q (q (q (w 0x5bc01d80110ded 0x172c2e487a90f56 0x4612982d30f4e 0x7f2022c3a50089) (w 0xa542b381a512ee 0x88c29a414d83fe 0x146c1d985bf02d7 0x114c22f8a150906)) (q (w 0x164c54984ff132e 0x140c0b585ae82df 0x29c142812a82d7 0x69614380108337) (w 0x1c1201bc03715a1 0x124c0b541b182be 0x2dc54b8a15092e 0x164c11e833b0a2e))) (q (q (w 0x2004184821c816f 0xa3c392878109c2 0x159c4a180110a3a 0x16a4036880f0446) (w 0x117c2818a3d0b5e 0x5bc40e8593004e 0x172441485cb104e 0x27420b5c1b10f9e)) (q (w 0x164c23d84530376 0x2744296806c836b 0x285423d84530b7e 0x14b448741b993ce) (w 0x114c45f85af0a86 0x88c0ee859308f6 0x9ec43e82208377 0x5b44fd41c9840a)))))) (q (q (q (q (q (w 0x20740138011045a 0x153c05b881f02de 0xbe42a188ad09ee 0x6e411181bb142a) (w 0x20a42e5882702d6 0x75e0d887cf0b92 0x75c0e4c0a70391 0x15ec58687b70e4a)) (q (w 0x6ec50a82f90a86 0xaa41118903101e 0x9c0f6816b0372 0x172c41385c91052) (w 0x28520b5c1b10f9e 0x4bc4f3845308be 0x161a097c9ed096e 0x9cc17386390d72))) (q (q (w 0x172441480271206 0x6c43e785cb104e 0x18dc42b81808373 0x13dc27082e71002) (w 0x164c2d685a904e6 0x6ee2b3816f103a 0x13dc18486850b0d 0x146c27085351002)) (q (w 0x110c229849b142a 0x6e440781bb03af 0x2074013878104ee 0x5ac05b881f02de) (w 0x209c0978747055e 0x1f3c2e488290b96 0x9c0eb41b98362 0x172c413816f103a)))) (q (q (q (w 0x6c43e785c91052 0x1af40c0416b82d6 0x13dc27088010b0e 0x164c013816b0b52) (w 0x2dc40f816f103a 0x172441482770ace 0x6c43e785cb104e 0xe406985da82d7)) (q (w 0x182c0d7820b047e 0x70400f81730c0e 0x215c34784ab0952 0x1b0435b86b50c5a) (w 0x13dc0ea85870942 0x203c22d835901b2 0x9c3f1882102d6 0x2dc40f816f103a))) (q (q (w 0x209c0978747055e 0x1f3c2e488290b96 0x1e0400881b90362 0x147448a8a64803f) (w 0x7c3db88531132 0x164c008856713da 0x172c41385c91052 0x86200fc1b10f9e)) (q (w 0x7c0d887cf004e 0x20744008309101e 0x209c2e4882902de 0x203c0d887cf0b96) (w 0x1f3c13d80a7020e 0x9e1eb801f0362 0x1c9405bc1590e09 0x6d450a4027804e))))) (q (q (q (q (w 0x22fc0de89e704ce 0x116c4818a3d041a 0x164c013880f0aca 0x172c41385c91052) (w 0x241a069c1b10f9e 0x9c4078903016e 0x209c00f821b01a6 0x1f3c2e485cb1052)) (q (w 0xa54008401f8362 0x2de05f8710804f 0x34e12081eb0019 0x41e2a3854d0615) (w 0x4e2097c2690379 0x3bc04f413988b2 0x5ae21f8010813f 0xc3a0b7c20f1149))) (q (q (w 0x70c40c41b589ba 0x7840d041b9904e 0x75623f88988377 0x44a0ebc3890945) (w 0xa7c15f41e189c2 0x160420c80f312d6 0x7840af870081e7 0x232410081da83d7)) (q (w 0x6c20edc99105de 0x74425141fd807a 0x84c05a82328403 0x11cc198808a8417) (w 0x624104889508de 0x95c10282370002 0x6262b0858a8117 0x189c223830513ed)))) (q (q (q (w 0x22e1e082b10116 0x87c062802d10f1 0x38600680e08413 0x52a03dc89b00f5) (w 0x8362a2807903e6 0x564235421d88fe 0x87e1b3835f093a 0x3343ba80d10081)) (q (w 0x112c08f80a7040a 0x5640c487190022 0x13343c281cd0862 0x5415c83c107ae) (w 0x13342c4821c8083 0x3360da856f0696 0x1dfa08fc4f90185 0x1e0437a842d0082))) (q (q (w 0x2422020c56f036a 0x42020c041019a 0x87448040cd939a 0x1e342e3878f09ba) (w 0x133420d85730bc6 0x1e3a0c4c1130eee 0xf43c685c70082 0x62408987770f02)) (q (w 0x44e08a85e08083 0x1540c4c3b711f5 0x1e3c03a847f0076 0x1e2c2e585c90f1a) (w 0x1bd202ac0130082 0x4a02ac055083a 0x1543c040138b96 0x1e2c009878d007a)))))))) (q (q (q (q (q (q (w 0x28942dd40138082 0x182452640418a3a 0xd9c244802a80ab 0x6d610980108057) (w 0x4e621380bb0271 0x420bbc1770021 0x8c400841cd845a 0x88611780108427)) (q (w 0x42116c2910021 0x8ac00840bd817a 0x31e10d80c68457 0x42056c0ad0021) (w 0x2e400840b5816a 0x31606280108173 0x42117c5670021 0x5ec00842318ada))) (q (q (w 0x83e107801082f7 0x42119c21b054d 0xa3400842118422 0x8a61148010846b) (w 0x4211ec8af0021 0x24dc008423f90e2 0x90e14580108483 0x42012c0250021)) (q (w 0x24e400842539336 0x72e0e5801084cb 0x42133c9150021 0x86c42d4269934a) (w 0x9de15d801084db 0x42067c0cf0021 0x1944008428793ea 0xa3646680108517)))) (q (q (q (w 0x42147ca870021 0x22940084291919e 0xa6e14e8010852b 0x4214ec7e10021) (w 0x86c48342a594ce 0xae64d38010854f 0x4215dc2cf0021 0x86c21b40df81be)) (q (w 0x1fe10d807e857f 0x420a1c1430021 0x5fc008411d823a 0x1de03b801082ff) (w 0x302149c21b0525 0x36400840c18436 0x20e10d808281b3 0x42141c2830021))) (q (q (w 0x259c00842a38546 0xb3e10d82de8583 0x7da130c2610021 0x40400841f78436) (w 0x2fe05f80108203 0x42065c0cb0021 0x2dc008416f82de 0x41e0838010816f)) (q (w 0x42105c20b0021 0x824008414d829a 0xc4447f87588023 0x86e20e802a8413) (w 0x4a08dc2050235 0x10e409442d389be 0xf2c20a89dc85bf 0xc1e23f876c860b))))) (q (q (q (q (w 0x7943ec85c50fba 0xf2c45387db062a 0xc3e0ab884e8617 0xc5418581e5133a) (w 0x271c079847f114e 0x3ce0f083cb0832 0x229c2e4830710a1 0xc2c2e581e10616)) (q (w 0x794183830f03c2 0xf2c45383150616 0xeec0b141e583c2 0x10ac0048479093a) (w 0x8c20c80f506fe 0x7940f083cb0b02 0x7862af841e81eb 0x1714033c0670d01))) (q (q (w 0xc1c34f81e10fea 0x10641e58a1901ea 0x10ac50d40f381e6 0x1024017800e81eb) (w 0x29dc04180c7081e 0xf2c20c85430a96 0xa7c16a402f83ca 0xa7e20c80d301f2)) (q (w 0x1064207899f0019 0x10143b642d5867a 0xfa417d830785aa 0x106414f854314ee) (w 0xc2e0f280f30796 0x3c23c802f1559 0x2c1518091081e 0x1db2005c1e50832)))) (q (q (q (w 0x2e005830b0902 0xbec517810512b9 0xf2c20c80d301ea 0xbe057842b03ca) (w 0xfa417d80ef05a9 0x10ac057802f0a86 0xbe0f283cb0832 0x5c207ac1e5060d)) (q (w 0x3d43fa869f02b6 0x106454885730af2 0x3d6017800b0166 0x2cc07a8151053d) (w 0x3cc1e5802f0016 0xc6417d400b83ca 0xfb42a180d307d6 0x10640f283cb0016))) (q (q (w 0x2ab404a8440805f 0x8c017800f08f2 0x2c1f685430a8a 0x2e1e5841903ca) (w 0x1e2a011c4e10025 0x116c270878f098a 0xbe18281e10016 0x2c01784e10655)) (q (w 0x166424485b88017 0x2afc436402f8af2 0x2560058a6f0566 0x278200ac0150385) (w 0x84a059c45908a2 0x41a03cc0790232 0xf92079c2f501e2 0x1a207ac68b0cca)))))) (q (q (q (q (w 0x882034c61f1136 0x11743634105836a 0x5c6514829682a3 0x3861e783cd01c1) (w 0x52a0e1c03d1049 0x107417a414b8a86 0x796053806883c3 0x101c24e83450095)) (q (w 0x171c00a404b8aa6 0x2b1c0e285ae852f 0x8220e2c4630326 0x117c46e40a98152) (w 0x3de00380f68413 0xfb41cd80830811 0xf2c209815b093a 0xf4382847d0566))) (q (q (w 0xa7e22d856502be 0xafa03dc18f00f5 0xe427b810d14fa 0x81425080a90302) (w 0x18b4385838d0bb2 0x215c44d86c10bce 0x4c35a868f0d6e 0xa7c38182590b0e)) (q (w 0xe60af80230e02 0x46a054c4cb0e0d 0xc2437782bf038e 0x1c24054810d82b6) (w 0x226c42b80130072 0x161c36086b70bce 0x1c0c011870104b2 0x1c3a01cc29f02be)))) (q (q (q (w 0xe414f804f0bc6 0xf4113403982be 0x46e23c86d08153 0x71e23f82c313b1) (w 0x2a605485e30111 0xbb429a825f09c9 0x117c28185af076e 0x4ac15f870284bf)) (q (w 0x140c0b485af04e6 0x161c36085e708be 0x1c1a0b4c0a904b2 0x114c2ca8a93021a) (w 0xe401187010fda 0x215c44d86c10bce 0x2a412c85870d6e 0x4360af81690e06))) (q (q (w 0x18429a81e300fd 0x97c13c8a43037a 0xa6417681f7030e 0x1d406081610512) (w 0xf2c20980951556 0x57c0d8886d0566 0x43422d803d0292 0xe401180a90b0a)) (w 0x73 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1491011),(1,8120885333),(4,119860593524869),(5,14430150857),(6,119860593524871),(7,119860593524883),(8,9003002018649833775156),(9,168),(10,8322211925),(14,16980123831),(15,14362288214),(16,126034243265919892595023877),(17,201),(18,103363288014900),(19,139101174472756),(20,65289890352962715876794501),(21,77078097834465200302645448),(22,990910679572848773),(23,140203706245335),(24,1076479072627450006),(25,9335034403677772824780),(27,4464391319804625461286),(28,139101173375029),(29,140204712845519),(30,2072663),(32,9408965512754483560623),(34,126457260597391),(36,1148554259388268664),(37,5091493946537323656627694314643656),(38,140201625657519),(39,139102583947416),(42,484579704815126555527389039494553881968644),(49,67),(50,140202430963895),(51,7933059298689079607420),(52,126033911278573611454472212),(53,386578382959305066761281567924922548912145),(54,139104798736604),(58,139102919524567),(59,9335083946570933411892),(60,67103352950434544265363508),(61,69288159470750183475113167963411505172),(62,389300641935207681905832873525591345864708),(64,140203706269907),(65,5756068781163868618805),(68,16644579448),(69,20771337584984556794027304154340696095),(70,2535556246633138652919300956389398),(71,129660504112334830194294803),(73,116556353404993),(74,139102651064508),(75,67405547363205976796840070),(78,1860047126156582982),(79,8523368657784918974599),(80,792353564936710433623025090616),(82,5030488230267736517742854200860694),(85,1918587496001439842308),(86,84122639949876),(88,16643981376),(89,995412629463236672),(90,117107988783156),(91,16912449588),(92,84122639835188),(94,117108257234996),(95,138548733771828),(97,59485508650031222213458178638443257922),(98,117107988668468),(99,5756068780064155664437),(101,9076694401206528942132),(102,1098981675117879348),(103,8412688192242478899252),(105,9076770979996205940871),(106,1130522268155822230),(108,139102986289204),(110,31133455808773399570071559),(111,9076667382909313032244),(112,117112150016204),(115,9298127371192272715900),(116,140200014766233),(117,140202162200723),(118,126033652947598134634520605),(121,549710667369932775469790429236),(122,1607835650210955284),(123,819742003801809029),(126,14228660308),(127,954848893111279751),(128,120410818682932),(130,1098981673104728116),(131,7785390790849267400756),(132,9408965513853054943334),(133,9002984002601856114884),(136,972894631259168916),(137,1022575346974888866813080494109),(140,999917878962077875),(141,9150589481488167305336),(142,1139531664957014068),(143,3992317973565353448565923958983810416737067074),(144,139103120875736),(145,74357129233564148096352388),(147,9371603588666186735681),(149,11363739317949035880468),(150,1022615550695204518670360952854),(151,138001394286764),(152,124824800923965350285336598),(155,102265185853589),(156,117111746928773),(158,1148553161353314526),(159,309516142871316460355549650973),(160,869287647956467848),(161,604172774658065048909860995124),(162,1062963875161702575),(163,819738703185780789),(164,139102986444973),(165,74055192953587822306640072),(166,139101174374452),(168,9298154425769613828149),(171,1135043454063018049),(178,16643981412),(179,139102651064468),(181,9408969986661927780404),(183,959367336950964276),(184,139654889734265),(185,1315079681447600132),(186,1108007568553976006),(187,95119098552372),(189,92919806599220),(190,6937351638406278138104434791997471),(191,783716505653289012),(192,13134568225872584286281),(193,1144050653183541313),(194,1062963875161890992),(195,76472970778817538450620616),(196,139103120851149),(200,32038674285319895036256262),(201,140204713033943),(203,108210962383546307593183300),(205,93091900341327161687711773),(206,569519521387309359252769267859),(207,1035942826683719814),(209,11437526295343385714710),(210,106115557081140),(215,1751958533056086060),(218,12013690932),(219,140202162692246),(220,138552828133500),(221,1035932929870848134),(222,12483674284),(225,139104865665144),(226,1148557009039843485),(227,1148557007630377132),(228,210469454010731881416184168477),(229,623995531359238160629116338228),(230,1098981675118133300),(234,140202162446508),(235,1135037413527888044),(237,77076142299432357350228102),(240,999917328870596761),(242,126033911278573611454472221),(243,9408979023553902657756),(245,1581128),(247,1116998269227999352),(249,9408965512753544028359),(252,136349710483484),(254,16980295873),(256,1135037413527748797),(260,16980222140),(261,9002970478055991173172),(262,631423778013390785985061249224),(263,12282388532),(264,12550823988),(265,1098976176620339252),(268,36573142296112826927194132),(269,77078097834465200235413657),(270,77078097902025242027155656),(271,76170517962984446752317593),(272,1098981675118002228),(273,12819341489),(275,14362280022),(276,103914923008052),(277,103365100077108),(278,106115557072948),(279,16980549684),(280,16443416628),(281,9298010295745312423989),(282,139100906020916),(285,1139547059999326328),(286,8117540287063797211188),(287,134698496884788),(288,1098981675453677620),(289,103915527053364),(290,1540298698364862486),(291,15385039471619370197028),(293,104465886920854),(297,7969952822025031721012),(298,12953501750),(304,1148524020133584948),(305,130870721258093759498174490),(306,1098976177224319028),(307,139100905914420),(308,1107986125392363572),(309,1040450275608510671),(310,1693492006477111349),(311,1148553159809392795),(312,108209708004949294739537943),(314,10268180508),(315,1148557007630098484),(316,1026935627428962436),(319,1031444175731146949),(321,959370086669557812),(323,1139542110049198132),(325,959364588843016244),(326,1139548159443738676),(327,990909030103982132),(328,1139528917520162868),(329,7084410015748688412725),(330,959364588171894836),(331,69824827531329),(333,139102986281012),(334,959376132037197876),(336,93090424349583742872231965),(337,990910679572701236),(338,135802303840308),(339,864795044049289269),(341,999917329071923353),(342,93695551342177711003418671),(344,11437373174605322559519),(345,139102651064453),(347,32039670540121858879045636),(348,1148518521434718260),(349,77078356052838589326934068),(351,702645110458195989),(352,16711868468),(353,140200686117036),(354,8191327264456335212694),(356,1612349146651205702),(359,332153477494243710764112688966967449649205),(361,249),(365,9408979023552426246357),(367,995397782834741403),(369,12544240880419607224340),(370,1148555360443310255),(372,544758907139085357161963921540),(376,9076798001594171441305),(377,1616842849465696276),(379,990910679573102613),(380,140204713099471),(381,108311694327940),(382,109411205955716),(383,76473634987712128990503090),(384,15436906723),(393,4464503913093844607007),(395,9408947465916823994534),(397,37782141979262745380798493),(400,1139547059529613432),(401,1026932878649892996),(402,36573474423080044110192671),(403,1135026966690889852),(406,110629920931005530200719430),(409,1117014217918627960),(412,139654889406585),(413,17114652891),(417,138548666638401),(419,125358957011044),(420,711652309847171095),(424,1117010369560707136),(425,1148536666665402503),(426,864796144030818462),(427,120960776331471),(429,4989943235028163120981304092057673),(430,15053020595190753755202),(432,112709740839044),(433,85770229178396),(434,113809252466820),(436,120406322233476),(439,1878056575655616589),(441,8744747601617900642452),(442,12544240881519320178708),(444,126035128835749417312296977),(445,1135026966892232828),(449,139101979844796),(456,8377244288122392044371283758735433),(468,549710667369995835210221011076),(501,990910679573102740),(503,9002984002601856114836),(505,9335115471769868869780),(516,999917878962077846),(535,905307647808536712),(550,9371972920119111884869),(554,995408780232728640),(584,140204712583327),(607,13208364209365737611302),(611,12101519022649973981192),(647,1026937276696404133),(659,1144045712428351662),(727,139104060407996),(730,15237506057473788264470),(735,140203706269886),(750,1842008532686258180),(753,16980582615),(754,3514653),(755,3547445),(759,37480722203628425615786021),(765,140200551833772),(766,139104663568468),(767,3547421),(769,3514655),(777,3350823),(781,1842030525603495980),(783,3416373),(786,3383607),(790,3547447),(797,3547457),(801,9076766458802244731033),(804,3481929),(805,3514697),(812,1026940575633997924),(818,3514709),(824,3449189),(830,864771401797632064),(832,1134987379439861884),(836,3481957),(839,3383655),(841,3481959),(843,2089338279360887753966861708214294),(850,963850593599782998),(855,819735405523927094),(856,83572682702980),(867,1134992872366907445),(868,7084373967159050666048),(870,26296534901074886576562205),(872,1117012568181407864),(895,887309742174822532),(917,1581086),(941,1139532214645030940),(943,9150409303414520447096),(944,139104060407987),(947,13208364209366475923529),(948,13208364209366677250121),(949,10267901980),(984,140202699489415),(1010,1148518522240204950),(1012,15237573608719084118071),(1014,119860593524888),(1018,1116972980930379896),(1019,139102919516314),(1067,3416421),(1068,3383639),(1077,9408839395470833500310),(1078,139102651064516),(1100,140202632208556),(1101,3416405),(1103,968378385771675798),(1124,106115624304809),(1128,1148522370866495638),(1137,2941269),(1145,2941285),(1147,1607841698397339686),(1163,11363464596172743024676),(1167,3514711),(1171,8412616123095850721344),(1173,140204578291884),(1174,12544240884268099321929),(1188,75566940623001156706558099),(1193,9002984003701568995476),(1195,999917328065290393),(1199,8818412965326952366220),(1201,1144019871287582878),(1202,963857191877664901),(1206,1148555358362935479),(1215,140204712960220),(1224,1148524020133937318),(1227,139105000005820),(1232,1148536666665304214),(1236,1612349146651205670),(1240,1612345298226036774),(1241,13208332683068834390054),(1244,767599900499239686596781867061),(1246,1148553160883159219),(1250,140202498261199),(1264,981897982156210240),(1265,1144034165945630846),(1267,17114456254),(1276,1603340847884836932),(1294,1531274456948449348),(1295,1148553159809441964),(1296,604183655912936430039030988932),(1300,138551351042169),(1302,4949472509843348838667799039115412),(1303,9076770979996407218326),(1310,140204712829133),(1313,1067478469435760772),(1319,1076486768202145926),(1324,1139529467276329108),(1327,13208620914545437368393),(1328,33249260510085932839911446),(1329,9003002018649834405957),(1337,1148536115768516761),(1341,8191327264457945718919),(1343,140202632265903),(1345,4990042282019735149658621567631494),(1346,13134536697925339783204),(1350,122060556394697),(1354,1035941177416278183),(1355,140204511650014),(1356,972895730904801415),(1358,1130525566757953671),(1362,12953255964),(1365,1139529467276443796),(1368,9076770979996205965462),(1373,1148557009576632508),(1376,11363487116369903132692),(1377,93089686439286748240650260),(1379,140204712845502),(1381,1148538865755807952),(1384,206716306645045),(1386,1148555358832697527),(1395,1603338098971279396)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720930 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xe0c15180d305f5 0x7f443682b30826 0x116c146854b0aa6 0x1fe01c802701fa) (w 0x152c23e826b0095 0x25c06a404b8aa6 0x2400782fd0246 0x154c025850301a6)) (q (w 0x8dc14685af0a96 0xe40af80270046 0x25e249804b80ea 0x2400780f90751) (w 0x9c11040a9801a 0x27e2060c1b5045e 0x1c1c384830901ea 0x265c2d584f70e02))) (q (q (w 0x26c048840b0a96 0x9c1e9826b0182 0x110c03f8039045e 0x12c22f80970152) (w 0x8dc011815f00ea 0xd0408c82208183 0x9c06080c906ca 0x1fc1eb8039045e)) (q (w 0x117c04b80a908c6 0x8c0af80750096 0x5ec11540c1846e 0x940dd814081a7) (w 0x13fc27288c902f6 0xc419f814d0a6a 0x30400280f70812 0x8dc04b80a90766)))) (q (q (q (w 0xb040af80270046 0x12c22f80750072 0xebc15b400582aa 0xb8c028805306e2) (w 0x1994263834d07ca 0xc24257868b0c96 0x1c0438586db0e0e 0x5b404884110652)) (q (w 0x13dc06681cd0192 0x26c2a585530aaa 0x47414685af00ee 0x56c0b08499092a) (w 0xe41eb822f004e 0x14011815f00fe 0x1fc1eb804f0026 0x1bfc083400582be))) (q (q (w 0x2f4147802d07d6 0xf41a1402782de 0xc626c8012805b 0x4a01cc4cf0025) (w 0x1a435b404b80ba 0x1760bd8012809f 0x4a034c0d30025 0x15c009407782ee)) (q (w 0x2b40da821280af 0x246056810480ff 0x1fd204bc0f104d1 0x4a054c0e501de) (w 0x155411040c1835a 0x1dc16140c98a8a 0x34e06f8012819b 0x14d2014c0290645))))) (q (q (q (q (w 0xc38140d58a02 0x37e0cc80128007 0x39600e80050d5d 0x1a92077c03d0d01) (w 0x1ac2033c0ef00ce 0x15e423f8123083a 0xd941b083690066 0x19f4093868100ce)) (q (w 0x1b42072c68101ca 0x19c01980e50bc6 0xd941b0868106d2 0x19e118820a8067) (w 0x42015c5790055 0x95c15040118462 0x3be1e9819c81cb 0x2b0a07ac5790435))) (q (q (w 0x57c07940f984ba 0x3f609f801481e7 0x83206ec18f01b9 0x15e410e41058a86) (w 0x9e0af8026820f 0x52086c2570391 0x4bc064408b8116 0x3262aa854504ca)) (q (w 0xc2400a83c10119 0x4660fd8012811b 0x4a08ec1790025 0x7d4009412383fe) (w 0x4be0d48012824f 0x4a09fc1a70025 0x16c009405f80be 0x16602c801280b7)))) (q (q (q (w 0x4a0a0c1950025 0x37c33e40138356 0x23cc542414d8f5a 0x9320b4c4a11366) (w 0x19f20b7c57b137a 0xce01985cb02be 0xcc0bbc2d30fe9 0x190a0bcc6b10067)) (q (w 0x49c0de417b8b02 0x9f4560418f8232 0x46e23e811a832b 0x66622884590fd9) (w 0x28ba034c0b900d1 0x6f2021c03f0086 0x17ec10a824b0282 0x1fc0bc40b98fca))) (q (q (w 0x4e02b805b0026 0x61203fc57b062d 0x9840ed41858736 0x1020cec2c7041e) (w 0x2aec2d4826706fa 0x69e11785930a06 0x17ba0d4c18b02f5 0x12840c08ae7032e)) (q (w 0x14740a0816e8357 0xbbc066822a82df 0x105c073886a819b 0x74c1c0853481cf) (w 0x3c0bc41ad8a0e 0x114c004c009001a 0xb24383400d88be 0x68c06884110652)))))) (q (q (q (q (q (w 0x1ad4316868f0df2 0x1c2412e85870d82 0xe2a007c03d003e 0xc0c1848659068e) (w 0x9cc0e787f70432 0x7142d782bf024a 0x124416880ef0a0a 0x2b1c154800f1132)) (q (w 0x9742a3897f0a22 0x10740c9851d01b2 0x2a5c2bc81e70296 0x11fc0068a8d0b26) (w 0x1c0401e801f0076 0x79c0a5841d0126 0xec54b800d151a 0x7c23f85930af2))) (q (q (w 0x111450e400f807a 0x215c347864b0356 0x1adc35a86bf1136 0x1f1404b80d881df) (w 0x3bc2c3825b04ba 0x140c03681590e66 0x107403a89e306da 0x1fec01e801f0b3a)) (q (w 0x10741ab85c9107e 0x172401e801f0e26 0x26c1948078812f 0xdbc1f2816d069a) (w 0x226c12380ed0c96 0x161c35b86bf01de 0x255c06580f280f3 0x96c12e87c50b02)))) (q (q (q (w 0x1fec2ce841d00f2 0x118c3998443107e 0x7c006847d0b92 0x25c2e48713007a) (w 0x1724406844d106a 0xc440d80230072 0x1ed2007c00f0b92 0x1e63e68005003a)) (q (w 0x107437d8149038d 0x3454681e70296 0x164c2bc803b152e 0x3c01e801f08fe) (w 0x32e1db89e0812f 0x1eb429a813f02f5 0xa9c3b08ad10a4e 0x8241db850301de))) (q (q (w 0x18c2ce89e106da 0x107403a827502b2 0x7c0af87d3012e 0x3b60078079007a) (w 0x143c02e80710715 0x14d400981e30182 0x8bc06c829b024e 0x278407683b70a06)) (q (w 0x1f44493815906ae 0x57403a87cb0062 0xf400f841d02be 0x14d2038c00f00f2) (w 0x3c37d40d9831e 0x7437c40ed80e2 0x1c40768005003b 0x1adc03d803680e3))))) (q (q (q (q (w 0xde12c8ad1057a 0x1a3c3e881a91361 0xca41ef865d0062 0x7844ab8559077e) (w 0x110c05380370f5a 0x1f543ee847d071a 0x54c39e80790eb6 0xf400f800d012e)) (q (w 0x24433e4037801e 0x147c06c407980d2 0x1e42d3823504ce 0x107453d8037045e) (w 0x1c400683b308fa 0x1f2c3e9803d003e 0x3e00786fb001e 0x16002815f0039))) (q (q (w 0x3e0118039001e 0x58c0bc80430109 0xa9c0ef8291019e 0x165c06c852703d2) (w 0x1b42d484810276 0x9e451e8189070e 0xd5c13f81871486 0x59c1e58565012a)) (q (w 0x21b4159800b08b6 0x7c007841300ea 0x160028039007a 0x3d456589c506f5) (w 0x5c42e58711083a 0x2714065400f800a 0x1bec20e80f51596 0x3e0028171001e)))) (q (q (q (w 0x56439886c703c9 0x2fc12e826d0d6e 0x1c4400285cb0886 0x3c00285cb0126) (w 0x3c454a82c4803b 0x11fc12c87ad14e6 0x13c2c34037883a 0x9d414280a7006e)) (q (w 0xde00287db02e2 0x152021c3b3043d 0x4d40998019022e 0x65c57389f90b46) (w 0x17fc34786490d12 0xf94333865d0cc6 0x8440e540198942 0x3cc2de804105ba))) (q (q (w 0x1f4400c809b02d6 0x15e423f8031124e 0x1f6c3e587d50f8e 0x6620e81530e7a) (w 0x15e423f83531505 0xedc1c48018809f 0x11544f0803706da 0x3d4083804304ea)) (q (w 0x110c0b8847f083a 0x1f4c3e68005001e 0x8c00e86fb003a 0x6e42e58350801f) (w 0x3e0028585001e 0x77418f81d70309 0x661aa82dd12a6 0xf2c15580e70206))))))) (q (q (q (q (q (q (w 0xe8c2dc859b029e 0x279c08387110af2 0x13c0ba89c5036e 0x3c00584130796) (w 0x140b8847f0af2 0x40c00c8178803b 0xf2c1a980eb0556 0x6dc4f3814f138a)) (q (w 0xe8c2dc859b0826 0x1bec23f857902ea 0x13c083801d0b96 0x5c41e584130016) (w 0x298a00cc00f000a 0xeb41db834d01c2 0x226200ec9c5093a 0xb9c3e181ed01aa))) (q (q (w 0x54c15487530626 0xc9c1d989e70a36 0x74228845902a2 0x20f4197842702e2) (w 0x192c360863b04ba 0x2fc00f826d0d7e 0x15a400280190b96 0xefc0854037801e)) (q (w 0x11ec1fb832704fe 0x15a401b846d0906 0xcbc007842702e2 0x9b435a8859107a) (w 0x642e580bf003e 0x150c09e4037800a 0x454122826280ab 0x186c0be8271040e)))) (q (q (q (w 0x1aa43a981f10c26 0xe34196815305ce 0x11740a8832706c6 0x15400e845108b2) (w 0x5742df86eb0552 0x3c2138a2902e2 0x18ec12e832f108a 0x192c42c86c10c5a)) (q (w 0x26cc0ec84a10d7e 0xdc41987690a22 0x2fc13686b50d1e 0x20f44058019003e) (w 0x3e2036c0050b96 0x65c1b1830305ee 0xdb422c80c302b2 0xfdc193853f078e))) (q (q (w 0x1b4236848308f6 0x192c01b88330942 0x1afc2f388590d1e 0xcbc13686c10d6a) (w 0x172c41e880b017e 0x7c0028a2902e2 0x18c00784270032 0x6cc44c87ac806f)) (q (w 0x26c09b85e70256 0x110400e83ed0c9a 0xedc4f0859901c2 0x140b889c5093a) (w 0x1c13c83ea803b 0x15a41378125026e 0x1104142801d0a86 0x278407081010b32))))) (q (q (q (q (w 0x9d40ac8153076e 0x109c0b889c5093a 0x1e00287db0f96 0xe44338846f023d) (w 0x169436586cf0d1e 0x3642aa858d09ee 0x1eb42bd82d10b72 0x1f2c03182850626)) (q (w 0x1f4c3e884a10552 0xa410781ca803b 0xc400e8253017a 0x54c04080550e7a) (w 0xecc4f3851b0e3e 0x2cc22c845d071a 0x28a40b880070886 0x143ed800f084e))) (q (q (w 0x1f4c00c801f065e 0x532003c0370f96 0x16dc468824b042e 0x2e40d9850701b2) (w 0xcbc19287ad0d92 0x1f2c3e98019003e 0x4e4243873d08da 0x120c23d89e1076e)) (q (w 0x140078171000e 0x50c2dd401d806e 0x290c53080410a22 0x154c2ac83eb01b6) (w 0x8f405e87ad0a9a 0x128400e80270462 0xedc0ac80310fa2 0x1cf405989e10272)))) (q (q (q (w 0x11b4243848308f6 0x1f2c3e9832f000e 0x140b88427006e 0x1e00c801f001e) (w 0x1bec00c801f005a 0x1e01c8023000e 0x16e2007c0050e21 0xe8c14e804d0192)) (q (w 0x104c0ba804f06a6 0x6623f85790796 0x5d42df83a3009d 0x7623f83cb0826) (w 0x3e003815f001d 0x2a92001c003003d 0x2b4436085e70336 0x57c00787030df2))) (q (q (w 0x694177400f800e 0x94030402794fe 0x8ac07f81a10182 0x1dc116816102b6) (w 0x48c0af82c30596 0x48c013800f000e 0xc23f8007001e 0x62007c00702be)) (q (w 0xbac07b80d5059e 0xb340cf851b02be 0xd4c027815b0586 0x6dc0ba801d020a) (w 0x11fc2bc83cb0826 0x1a00cc00f000e 0xcbc380402584aa 0x16fc28885b5004f)))))) (q (q (q (q (q (w 0x11b401383fc8053 0x161c35a88590052 0x940aa83490e12 0x57c0a38019003e) (w 0x18b44dc4025800e 0x6400f85870d82 0x57c0128007028e 0x154c1724025800e)) (q (w 0x14d41c283e90a9a 0x11ec24b84950fda 0x6640d2851d14fe 0x48c17789e70462) (w 0x1c012800f02be 0x1ec44af85b8804f 0x14c1a7402980e6 0x23c1ae85dd061a))) (q (q (w 0x1a54322846f08e6 0x12843b4812d14c2 0x1bbc36d8707065e 0x1c2c38487010de2) (w 0xdb40d685110692 0xd437c80310052 0x3140bc82030aaa 0x33403381cd0136)) (q (w 0x1dc0ad8161054a 0x9c16182cd045a 0x48c0af80250462 0x7c0078001000e) (w 0xecc00440018032 0x601c8000801f 0x661db85070a69 0xbca012c15f000d)))) (q (q (q (w 0x1bbc15f89a90896 0xc0c38187090e0e 0x1c4424c818b0716 0x73c288804f049a) (w 0x16fc2a985550a0e 0xedc23f896d03aa 0x24018857b004a 0x403282c713ce)) (q (w 0x56c0018005000e 0x1c00082c705de 0xe0038123004a 0x962bd80d30339) (w 0xd741a780510bb9 0x11bc23986450042 0x12fc1ad85b50d22 0x1b6c3958707065e))) (q (q (w 0x18c38587090dde 0xc0c010c0fb010e 0x344023818b004f 0x73c46889910716) (w 0x287c2aa85110a0e 0xdb40f58ad50b7e 0x279c00483b702aa 0xb1c0ad801f00ca)) (q (w 0xa600381610af6 0x62c06f802707d5 0x259410a807f0106 0x1405c823301a2) (w 0x5842bd82c7003e 0x31c0884027800e 0x37c010402d842e 0x23444c880d10316))))) (q (q (q (q (w 0xe2c181831d005a 0x7ac0138507039e 0x7c1db815506da 0x12540b0857b02b6) (w 0x11640af80310052 0x19416389e70012 0x64495401f800e 0xbbc00f85110b76)) (q (w 0x94001801d02de 0x15ec03289e70012 0x48c0038001058e 0xce2000c039000e) (w 0x4003815f000a 0x16c0bc40018046 0x293c203400380ae 0x16f42df8553153a))) (q (q (w 0x62400440058af2 0x92411180c0800f 0x107407882c48033 0x69c0178008803f) (w 0x11fc00f40218076 0xbe40908006804b 0x22003c47f0af2 0x28f401d82db08ae)) (q (w 0x3dc16740278af2 0xc40eb835502be 0x11742cd818f030a 0x146c4e2814f0b72) (w 0xf2c0278105003a 0x104c0db800b004e 0x212013c57902ea 0x58c167806f00b2)))) (q (q (q (w 0xb1c155818f0062 0x9c16885fb05b2 0x11400e8105036e 0x15e40ba8353033e) (w 0xe402789c508ba 0x2e209800b0796 0xfba00ec0bb0065 0x8c41e58417017a)) (q (w 0x2bc04f8176804f 0x11fc00540298796 0xb4c387400b909e 0xa4a017c159005b) (w 0xd5c004403392c6 0x36201bc18900ea 0x16a401485970a4e 0x205c2fe81670566))) (q (q (w 0x46c281849708fa 0x432014c41d006e 0x149c3e0853503da 0x140c3b08039113e) (w 0x34407880a48083 0xa9c01980290082 0x125c3a88209056a 0xdc23e84810236)) (q (w 0x16cc20e872f05c2 0xb401784430053 0xbe169815705a6 0xedc004833b0055) (w 0x213c56589c50772 0xb4c016841d005e 0xae16980b10886 0x1c22d8029109d)))))))) (q (q (q (q (q (q (w 0x2a017c70f083a 0x2e017884d0b8e 0x54c374806b0ea1 0xa411d838d02ba) (w 0x21040158007109e 0x1074397827b0fe6 0xc240b240418e1e 0x10c02783bf07c6)) (q (w 0x21342e3884f08fe 0x179433282ad0082 0x39430e86210c4a 0xac0058817014e) (w 0x95c10288090e5e 0x1c3c41d841d0162 0x128447b81808017 0x265c2d5883109ee))) (q (q (w 0xca40c5824f0066 0x54c2a985470ab2 0x11f45588957003e 0x213c40b80290476) (w 0xb844048007005e 0x3c42c0883b0162 0x1c3c00587c1083a 0x3c40db8182800f)) (q (w 0x10c54a401f8e1e 0x213c23f8a73004a 0x1c426801f0b8e 0x107400587c10162) (w 0x1e01180390e1e 0x1c3a005c41d1531 0xb4c003801f82b2 0x20ea012c1c3000f)))) (q (q (q (w 0x166436840298072 0x76057801c8057 0x422017c1530e1d 0x28841bc85450186) (w 0x213c40487f31062 0x11b423784730062 0x12c1e786e900fa 0x21043f9800300b6)) (q (w 0x36c157870f084e 0x18ac30186290d26 0x654051809b0b8e 0x189c30f89170382) (w 0xf442682570562 0xbc3a886cd04f6 0x1c41287c10162 0x20c434b883a8067))) (q (q (w 0x30401880390316 0x245c0b680db040a 0x209415886270c3e 0x1f040588257000e) (w 0x1d4436681ed0066 0x1c412827b005e 0x7e440487c10162 0xc6c3b5402f8e1e)) (q (w 0x22c387820504ae 0x2c400a827d1082 0x209401788170f82 0xbe0118809000e) (w 0x44a019c1830fb1 0x12f40ec81910b1e 0x89430e868f0ece 0x304418816d0942))))) (q (q (q (q (w 0x6fc08c82030062 0xcc2bd80b904a2 0x37c197824b0552 0x26c00e883b006a) (w 0x2094420810f0072 0x54c3a88237000e 0x109c0ac872f04f6 0x2243ec870f005e)) (q (w 0x279c01585bc803b 0x46408e80c10492 0x213c2bd80491132 0x743af81390b8e) (w 0x2243ec8025109a 0x76387802f1012 0xb7c23d82e90939 0x213c05c81b30252))) (q (q (w 0x26442681590b8e 0xf3c07182171556 0x74001805b015e 0x1c3c017842702a6) (w 0x7ba001c0890fb2 0xc40b80150112 0x7e200ec007104a 0x213c074875101fa)) (q (w 0xbc01c883b003a 0x202400188170e1e 0xe0118007104a 0xa003c45b0641) (w 0x932001c00105a6 0xedc007401d8282 0x960008816801f 0x2b2015c0030425)))) (q (q (q (w 0xc05a402f8006 0xd600180c48067 0x8ba01cc00302e5 0xc11840418006) (w 0x11e001820e808b 0x8a2024c0030421 0xc11f404b8006 0x1460018240809b)) (q (w 0x72a029c0030485 0xc13340558006 0x166001816a80af 0xa1a02dc00304ed) (w 0xc14540618006 0x196001829480c7 0xae2033c0030155 0xc15d406b8006))) (q (q (w 0x1be001817e80db 0x2da038c0030505 0xc08040738006 0x1ee00180bc80f3) (w 0x242008c0030021 0xc02e407d8006 0x1de001807680bb 0x69a009c0030025)) (q (w 0xc034407f8006 0x86001802080d3 0x5e2001c003004d 0xaa013c033006a) (w 0xae022803500ba 0x2882019c5c700e5 0x441840358ab2 0x2400581788107)))))) (q (q (q (q (q (w 0x104104806900fa 0x512005c41d00ea 0x15c00685a70766 0x12c054810e801b) (w 0x4c03080c100ba 0x46c24b85030a6a 0x15c093800d006e 0x13420e85e30016)) (q (w 0x89c01685c700e6 0xb4c3ec400b8002 0x2c000802d02be 0x3600080b08017) (w 0xfcc00880231485 0x1ec213800714b2 0x1f641fa80330062 0x205a003c70f02be))) (q (q (w 0x57c3ec8007052e 0xb4c00580010e1e 0x6bc3038038800f 0x4601880828017) (w 0xc403880690069 0x2403682fe8027 0x2b1c01d807f0b6e 0xb842bc80410042)) (q (w 0x213442784b50602 0x16c0188007104a 0x4412884d109e 0x4426803d000e) (w 0x1640f980088043 0x15e403d800305e2 0xca404e400388fe 0x40c1f189a10cba)))) (q (q (q (w 0x20402a85110136 0x140278559077e 0xc2422581070086 0x202407a8003004a) (w 0x11fc20e872f0046 0x213c387882502b2 0x167425a82e10002 0xe00380110042)) (q (w 0x8040e881d706e5 0x11b41ff40058062 0x1a5424e83bf123e 0x146c3b38333145a) (w 0x3c42780450a22 0x1c0188809065e 0x7e000801e8013 0x18d400780090141))) (q (q (w 0x1406d82af0262 0x1e40a980130ea2 0x1284022807b084e 0xcbc38787c10b3a) (w 0x202400f872f0502 0x8400180010046 0x13ec005402d8022 0x2a140c0818d002e)) (q (w 0x192434489b3069e 0x1974331868f0fd2 0xf04184844b07b6 0x7c397802d004a) (w 0x12840118809065e 0x210400180110042 0x192005c0010f82 0x14d406c812f0092))))) (q (q (q (q (w 0x1c3c03c800f0012 0x4c3a8800501b6 0x11403d842702a6 0xc010859d0942) (w 0x4011870f0f82 0x112c03340058022 0x226c1ba892d0036 0x8e44d981690d22)) (q (w 0xf0404680dd01ae 0x8c4048005004a 0x8400884a10016 0x1600087c10006) (w 0x260bc80591291 0x15ec02382d70039 0x11401380088017 0x6402840098af6))) (q (q (w 0x93401f85fb00ee 0x18c00480df04a2 0x15ec02380450056 0x17c21740098016) (w 0x26cc471892c801f 0x1cbc225800f1012 0x1dc0bc806f005e 0x1ac05c818b01be)) (q (w 0x5400588310ebe 0xc0400480250782 0xc4003884f096a 0x1ac3478a5e801f) (w 0x23449680d10cba 0x1cbc22580231012 0x1c3c007806900a6 0xf0400a800b1062)))) (q (w 0x213c00480250006 0x12d418080050002 0xa4018800705c2 0xb4c00682d30002) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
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
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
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
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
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
  intro h12 h20 h44 h58 h59 h64 h80 h81 h92 h112 h116 h120
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u48 := (R u112 Z2435 112)
  have u52 := (R u116 Z2647 116)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2720930 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z4104,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1229,Z2207,Z3463⟩,⟨Z333,Z1516,(R u112 Z2415 112),Z3763⟩,⟨Z564,(R u101 (R u65 Z1704 65) 101),(R u120 Z2792 120),(R Z3928 u12 12)⟩,⟨Z927,(R u101 Z1935 101),(R u121 Z3041 121),(R Z4024 u20 20)⟩⟩,⟨⟨⟨Z61,Z4127,Z61,Z61⟩,(R Z1311 u58 58),Z2259,Z3569⟩,⟨Z469,Z1546,(R u57 Z2490 57),Z3820⟩,⟨Z660,Z1759,Z2849,Z3947⟩,⟨(R Z988 u81 81),(R u101 Z1995 101),(R u64 Z3172 64),Z4043⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4156,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1365 u59 59),Z2325,Z3635⟩,⟨Z503,Z1582,(R Z2620 u59 59),Z3864⟩,⟨(R Z745 u16 16),Z1809,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3968⟩,⟨(R u21 Z1077 21),(R u57 Z2067 57),(R Z3262 u128 128),Z4062⟩⟩,⟨⟨Z189,(R u21 Z1461 21),(R u112 Z2370 112),Z3710⟩,⟨Z539,Z1606,(R u120 (R u116 Z2692 116) 120),Z3902⟩,⟨(R u112 (R u80 Z823 80) 112),(R u101 Z1890 101),(R u121 Z2976 121),Z3993⟩,⟨(R u85 Z1166 85),(R (R Z2141 u44 44) u58 58),Z3330,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4111,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u57 Z1245 57),Z2218,Z3491⟩,⟨(R u1 Z408 1),Z1530,Z2420,Z3780⟩,⟨(R u80 Z598 80),Z1726,Z2796,(R Z3933 u12 12)⟩,⟨(R Z934 u81 81),(R u101 Z1939 101),(R u116 Z3092 116),(R Z4029 u20 20)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4132,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1331,Z2263,Z3577⟩,⟨Z479,Z1553,(R (R Z2562 u52 52) u58 58),Z3825⟩,⟨(R Z668 u69 69),Z1765,(R u120 (R u116 Z2886 116) 120),Z3954⟩,⟨(R u116 Z1028 116),(R u101 Z1999 101),(R Z3205 u128 128),Z4048⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4160,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1384,Z2347,Z3656⟩,⟨Z507,Z1587,Z2646,Z3872⟩,⟨(R u80 Z752 80),Z1817,(R u121 Z2934 121),Z3973⟩,⟨(R u85 Z1104 85),(R u57 Z2080 57),(R u64 Z3271 64),Z4066⟩⟩,⟨⟨Z258,(R u85 Z1482 85),Z2375,Z3716⟩,⟨Z544,(R u80 Z1635 80),(R u37 (R u21 Z2716 21) 37),Z3915⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1898 101),(R u121 Z2980 121),Z4003⟩,⟨(R u85 Z1171 85),Z2164,Z3341,Z4088⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4116,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u121 Z1268 121),Z2222,Z3501⟩,⟨(R u65 Z434 65),Z1537,(R u112 Z2462 112),Z3786⟩,⟨Z618,Z1732,Z2806,(R Z3938 u12 12)⟩,⟨(R Z957 u20 20),(R u37 Z1960 37),Z3129,Z4034⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4145,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1338 u92 92),(R u112 Z2268 112),Z3596⟩,⟨Z491,Z1560,(R u116 Z2579 116),Z3840⟩,⟨Z681,Z1774,(R u120 (R u116 Z2897 116) 120),Z3959⟩,⟨(R u85 Z1060 85),Z2024,(R Z3210 u128 128),Z4052⟩⟩,⟨⟨⟨Z148,Z4167,Z148,Z148⟩,(R Z1391 u92 92),(R u112 Z2356 112),Z3663⟩,⟨Z512,Z1592,(R u116 Z2682 116),Z3881⟩,⟨(R u112 (R u80 Z807 80) 112),Z1848,(R u121 Z2939 121),Z3978⟩,⟨(R u85 Z1111 85),(R u121 Z2102 121),Z3318,Z4071⟩⟩,⟨⟨(R Z294 u69 69),Z1496,Z2399,Z3722⟩,⟨Z548,Z1659,(R u101 (R u85 Z2742 85) 101),(R Z3919 u12 12)⟩,⟨Z903,(R u37 Z1907 37),(R u121 Z3027 121),Z4015⟩,⟨Z1196,Z2168,Z3408,Z4094⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4122,(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1282 u81 81),(R u112 Z2254 112),Z3524⟩,⟨Z455,Z1542,(R u112 (R u80 Z2474 80) 112),Z3810⟩,⟨(R Z642 u5 5),Z1753,(R u120 Z2839 120),(R Z3943 u20 20)⟩,⟨Z970,(R u37 Z1972 37),(R u121 Z3143 121),Z4038⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4149,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1349,(R u101 Z2311 101),Z3616⟩,⟨Z499,Z1569,(R (R Z2615 u52 52) u59 59),Z3860⟩,⟨(R u80 Z700 80),Z1796,(R u57 Z2924 57),Z3964⟩,⟨(R u85 Z1068 85),(R u120 (R u112 Z2054 112) 120),(R Z3258 u128 128),Z4057⟩⟩,⟨⟨Z179,Z1398,(R u112 Z2366 112),Z3670⟩,⟨Z530,Z1598,(R u120 (R u116 Z2686 116) 120),Z3891⟩,⟨(R u112 (R u80 Z816 80) 112),(R u37 Z1874 37),(R u121 Z2944 121),Z3983⟩,⟨(R u21 Z1142 21),Z2135,Z3323,Z4076⟩⟩,⟨⟨Z300,Z1511,(R u112 Z2409 112),Z3749⟩,⟨Z559,(R u37 (R u1 Z1678 1) 37),Z2770,(R Z3924 u12 12)⟩,⟨Z921,Z1931,(R u121 Z3037 121),(R Z4020 u20 20)⟩,⟨Z1219,(R (R Z2193 u44 44) u59 59),Z3449,Z4100⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4106,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1235,Z2211,Z3465⟩,⟨(R Z378 u16 16),Z1517,(R u112 Z2416 112),Z3775⟩,⟨(R u80 Z592 80),Z1712,(R u120 Z2793 120),(R Z3929 u12 12)⟩,⟨Z929,(R u101 Z1936 101),Z3050,(R Z4026 u20 20)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4128,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1312 u58 58),(R u112 Z2260 112),Z3570⟩,⟨Z476,Z1547,(R Z2537 u81 81),Z3821⟩,⟨Z663,Z1761,Z2850,Z3949⟩,⟨Z1018,(R u101 Z1996 101),(R u64 Z3173 64),Z4044⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4157,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1366 u59 59),Z2329,Z3645⟩,⟨Z504,Z1583,(R u116 Z2626 116),Z3866⟩,⟨(R Z747 u16 16),Z1811,(R u121 Z2930 121),Z3969⟩,⟨(R u21 Z1080 21),(R u57 Z2070 57),Z3263,Z4063⟩⟩,⟨⟨Z190,Z1470,(R u112 Z2371 112),Z3712⟩,⟨Z541,(R u64 Z1613 64),(R u116 Z2693 116),Z3903⟩,⟨(R u80 Z824 80),(R u101 Z1891 101),(R u121 Z2977 121),Z3995⟩,⟨(R u85 Z1168 85),(R Z2142 u58 58),Z3331,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4112,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u57 Z1248 57),Z2219,Z3495⟩,⟨(R u1 Z411 1),Z1532,Z2425,Z3782⟩,⟨(R u80 Z602 80),Z1727,Z2797,(R Z3934 u12 12)⟩,⟨Z936,Z1957,(R (R Z3101 u92 92) u128 128),(R Z4031 u20 20)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4141,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1335 u92 92),Z2264,Z3578⟩,⟨(R Z480 u12 12),Z1556,(R (R Z2563 u52 52) u58 58),Z3830⟩,⟨(R Z669 u69 69),Z1770,(R u120 Z2888 120),Z3955⟩,⟨(R u116 Z1031 116),Z2009,(R Z3206 u128 128),Z4049⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4161,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1388 u92 92),Z2348,Z3658⟩,⟨Z508,Z1588,(R u116 Z2677 116),Z3873⟩,⟨(R u80 Z753 80),Z1818,(R u121 Z2935 121),Z3974⟩,⟨(R u85 Z1107 85),(R u121 Z2093 121),(R u64 Z3277 64),Z4067⟩⟩,⟨⟨Z261,(R u85 Z1487 85),Z2380,Z3718⟩,⟨Z545,(R u80 Z1640 80),(R u37 (R u21 Z2719 21) 37),Z3916⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 (R Z1904 u69 69) 101),(R u121 Z2981 121),Z4006⟩,⟨Z1180,Z2165,Z3352,Z4089⟩⟩⟩,⟨⟨⟨⟨Z35,Z4117,Z35,Z35⟩,(R u121 Z1271 121),(R u112 Z2250 112),Z3506⟩,⟨(R u65 Z437 65),Z1538,(R u112 (R u80 Z2465 80) 112),Z3789⟩,⟨Z619,Z1735,Z2823,(R Z3939 u12 12)⟩,⟨(R Z959 u20 20),(R u37 Z1961 37),(R u121 Z3132 121),Z4035⟩⟩,⟨⟨⟨Z87,Z4146,Z87,Z87⟩,Z1339,(R u37 Z2278 37),Z3613⟩,⟨Z492,Z1561,Z2592,Z3854⟩,⟨(R Z694 u16 16),Z1782,(R u120 Z2901 120),Z3960⟩,⟨(R u85 Z1062 85),(R u120 (R u112 Z2045 112) 120),Z3211,Z4053⟩⟩,⟨⟨Z154,(R Z1392 u92 92),(R u112 Z2358 112),Z3665⟩,⟨Z524,Z1595,(R u116 Z2683 116),Z3885⟩,⟨(R u112 (R u80 Z810 80) 112),Z1857,(R u121 Z2940 121),Z3979⟩,⟨Z1128,(R u121 Z2106 121),Z3319,Z4072⟩⟩,⟨⟨(R Z295 u69 69),Z1500,Z2400,Z3724⟩,⟨Z554,(R u37 (R u1 Z1666 1) 37),(R u101 (R u85 Z2745 85) 101),(R Z3920 u12 12)⟩,⟨(R Z904 u20 20),(R u37 Z1908 37),(R u121 Z3028 121),(R Z4017 u20 20)⟩,⟨Z1213,Z2169,Z3412,Z4097⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4123,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1288,(R u112 Z2255 112),Z3525⟩,⟨Z459,Z1543,(R u112 (R u80 Z2476 80) 112),Z3816⟩,⟨Z651,Z1755,(R u120 Z2840 120),Z3944⟩,⟨Z971,(R u101 Z1985 101),(R u121 Z3144 121),Z4039⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4151,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1355,(R u101 Z2317 101),Z3619⟩,⟨Z500,Z1570,(R (R Z2616 u52 52) u59 59),Z3861⟩,⟨(R u80 Z709 80),Z1799,(R u57 Z2926 57),Z3965⟩,⟨(R u85 Z1073 85),(R u112 Z2055 112),(R Z3259 u128 128),Z4058⟩⟩,⟨⟨Z181,Z1401,(R u112 Z2367 112),Z3672⟩,⟨Z531,Z1599,(R u116 Z2688 116),(R Z3895 u12 12)⟩,⟨(R u112 (R u80 Z819 80) 112),(R u37 Z1879 37),(R u121 Z2945 121),Z3985⟩,⟨(R u85 Z1156 85),(R (R Z2138 u44 44) u58 58),Z3325,Z4077⟩⟩,⟨⟨Z305,Z1512,(R u112 Z2411 112),Z3752⟩,⟨Z560,(R u101 (R u65 Z1692 65) 101),Z2771,(R Z3925 u12 12)⟩,⟨Z923,(R u101 Z1932 101),(R u121 Z3038 121),(R Z4021 u20 20)⟩,⟨(R u120 Z1221 120),(R (R Z2194 u44 44) u59 59),Z3454,Z4101⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4108,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u57 Z1239 57),Z2215,Z3467⟩,⟨Z402,Z1519,(R u112 Z2417 112),Z3776⟩,⟨Z593,Z1723,(R u120 Z2794 120),(R Z3930 u12 12)⟩,⟨(R Z931 u81 81),(R u101 Z1937 101),Z3052,(R Z4027 u20 20)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4130,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1313 u58 58),(R u112 Z2261 112),Z3572⟩,⟨Z477,Z1550,Z2541,Z3823⟩,⟨(R Z665 u69 69),Z1762,Z2852,Z3951⟩,⟨(R u116 Z1019 116),(R u101 Z1997 101),(R Z3183 u58 58),Z4045⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4158,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1367 u59 59),Z2336,Z3652⟩,⟨Z505,Z1584,(R u116 Z2627 116),Z3868⟩,⟨(R Z749 u16 16),Z1814,(R u121 Z2931 121),Z3970⟩,⟨(R u21 Z1081 21),(R u57 Z2074 57),(R u64 Z3265 64),Z4064⟩⟩,⟨⟨Z192,(R u85 Z1475 85),Z2372,Z3713⟩,⟨Z542,(R u64 Z1619 64),(R u116 Z2697 116),Z3906⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1894 101),(R u121 Z2978 121),Z3997⟩,⟨(R u85 Z1169 85),(R (R Z2143 u44 44) u58 58),Z3337,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4113,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u57 Z1251 57),Z2220,Z3496⟩,⟨(R u1 Z417 1),Z1533,Z2427,Z3783⟩,⟨(R u80 Z604 80),Z1728,Z2799,(R Z3935 u12 12)⟩,⟨Z954,Z1958,Z3105,(R Z4032 u20 20)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4142,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1336 u92 92),Z2265,Z3579⟩,⟨Z488,Z1558,(R (R Z2565 u52 52) u58 58),Z3833⟩,⟨Z671,Z1771,(R u120 Z2889 120),Z3956⟩,⟨(R Z1036 u92 92),Z2011,(R Z3207 u128 128),Z4050⟩⟩,⟨⟨⟨Z139,Z4165,Z139,Z139⟩,(R Z1389 u92 92),Z2349,Z3660⟩,⟨Z510,Z1589,(R u120 (R u116 Z2678 116) 120),Z3875⟩,⟨(R u80 Z754 80),(R (R Z1839 u44 44) u52 52),(R u121 Z2937 121),Z3975⟩,⟨(R u85 Z1109 85),(R u121 Z2096 121),(R u64 (R (R Z3288 u48 48) u56 56) 64),Z4068⟩⟩,⟨⟨Z262,(R u85 Z1490 85),Z2382,Z3719⟩,⟨Z546,(R u80 Z1646 80),(R u37 (R u21 Z2720 21) 37),Z3917⟩,⟨Z883,Z1905,(R u121 Z2982 121),Z4011⟩,⟨Z1182,Z2166,Z3399,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4119,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u121 Z1274 121),Z2251,Z3517⟩,⟨(R u65 Z443 65),Z1539,(R u112 (R u80 Z2468 80) 112),Z3791⟩,⟨Z621,Z1749,(R Z2830 u56 56),Z3940⟩,⟨Z967,(R u37 Z1969 37),(R u121 Z3137 121),Z4036⟩⟩,⟨⟨⟨Z88,Z4147,Z88,Z88⟩,(R Z1340 u92 92),(R u37 Z2284 37),Z3614⟩,⟨Z495,Z1563,Z2594,Z3858⟩,⟨(R Z697 u16 16),Z1785,(R (R u120 Z2909 120) u128 128),Z3961⟩,⟨(R u85 Z1064 85),(R u112 Z2048 112),(R Z3237 u59 59),Z4054⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z1393,(R u112 Z2359 112),Z3666⟩,⟨Z525,Z1596,(R u120 (R u116 Z2684 116) 120),Z3887⟩,⟨(R u112 (R u80 Z813 80) 112),Z1866,(R u121 Z2941 121),Z3980⟩,⟨Z1129,(R u121 Z2109 121),Z3321,Z4073⟩⟩,⟨⟨(R Z297 u69 69),Z1501,Z2401,Z3745⟩,⟨Z557,(R u37 (R u1 Z1672 1) 37),(R u101 (R u85 Z2746 85) 101),(R (R Z3922 u12 12) u20 20)⟩,⟨(R Z906 u20 20),(R u37 Z1910 37),(R u121 Z3029 121),(R Z4018 u20 20)⟩,⟨(R u120 Z1215 120),Z2170,Z3424,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4125,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1290,(R u112 Z2256 112),Z3563⟩,⟨Z465,Z1544,(R (R u112 Z2482 112) u128 128),Z3817⟩,⟨Z654,Z1756,(R u120 Z2841 120),Z3945⟩,⟨Z980,(R u101 Z1986 101),Z3158,Z4040⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4152,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1363 u59 59),(R u101 Z2320 101),Z3620⟩,⟨Z501,Z1572,(R (R Z2618 u52 52) u59 59),Z3862⟩,⟨Z724,Z1800,(R u57 Z2927 57),Z3966⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u120 (R u112 Z2057 112) 120),(R Z3260 u128 128),Z4059⟩⟩,⟨⟨Z184,Z1407,(R u112 Z2368 112),Z3707⟩,⟨Z532,Z1600,(R u120 (R u116 Z2690 116) 120),(R Z3900 u20 20)⟩,⟨(R u112 (R u80 Z821 80) 112),(R u37 (R Z1888 u5 5) 37),(R u121 Z2973 121),Z3987⟩,⟨(R u85 Z1157 85),(R Z2139 u44 44),Z3327,Z4078⟩⟩,⟨⟨Z308,Z1513,(R u112 Z2413 112),Z3756⟩,⟨Z561,(R u101 (R u65 Z1698 65) 101),(R Z2777 u56 56),(R Z3926 u12 12)⟩,⟨Z924,(R u101 Z1933 101),(R u121 Z3039 121),(R Z4022 u20 20)⟩,⟨(R u120 Z1223 120),(R (R Z2195 u44 44) u59 59),Z3456,Z4102⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4109,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u57 Z1242 57),Z2217,Z3488⟩,⟨Z406,Z1527,(R u112 Z2418 112),Z3778⟩,⟨(R u80 Z596 80),Z1724,(R u120 Z2795 120),(R Z3932 u12 12)⟩,⟨(R Z932 u81 81),(R u101 Z1938 101),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),(R Z4028 u20 20)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4131,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1314 u58 58),(R u112 Z2262 112),Z3574⟩,⟨Z478,Z1551,Z2551,Z3824⟩,⟨(R Z666 u69 69),Z1763,Z2858,Z3953⟩,⟨(R u116 Z1022 116),(R u101 Z1998 101),Z3204,Z4047⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4159,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1378,Z2346,Z3653⟩,⟨Z506,Z1586,(R u116 Z2630 116),Z3871⟩,⟨(R u80 Z751 80),Z1815,(R u121 Z2933 121),Z3971⟩,⟨(R u21 Z1083 21),(R u57 Z2076 57),(R u64 Z3268 64),Z4065⟩⟩,⟨⟨Z193,(R u85 Z1481 85),Z2374,Z3715⟩,⟨Z543,(R Z1627 u16 16),(R u37 (R u21 Z2710 21) 37),Z3910⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1895 101),(R u121 Z2979 121),Z4001⟩,⟨(R u85 Z1170 85),Z2161,Z3339,Z4087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4114,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u121 Z1265 121),Z2221,Z3500⟩,⟨Z429,Z1536,Z2434,Z3784⟩,⟨(R Z615 u92 92),Z1729,Z2804,(R Z3937 u12 12)⟩,⟨Z956,(R u37 Z1959 37),(R u57 Z3112 57),(R Z4033 u20 20)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4143,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1337 u92 92),(R u112 Z2267 112),Z3589⟩,⟨Z489,Z1559,(R (R Z2567 u52 52) u58 58),Z3835⟩,⟨Z678,Z1773,(R u120 (R u116 Z2892 116) 120),Z3958⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2018,(R Z3208 u128 128),Z4051⟩⟩,⟨⟨⟨Z141,Z4166,Z141,Z141⟩,(R Z1390 u92 92),(R Z2353 u48 48),Z3661⟩,⟨Z511,Z1591,(R u120 (R u116 Z2680 116) 120),Z3876⟩,⟨(R u80 Z756 80),(R (R Z1842 u44 44) u52 52),(R u121 Z2938 121),Z3976⟩,⟨(R u85 Z1110 85),(R u121 Z2100 121),Z3317,Z4069⟩⟩,⟨⟨Z285,(R u85 Z1493 85),Z2395,Z3721⟩,⟨Z547,(R (R Z1654 u92 92) u128 128),(R u101 (R u85 Z2736 85) 101),(R Z3918 u12 12)⟩,⟨Z901,(R u37 Z1906 37),(R u121 Z3026 121),Z4013⟩,⟨Z1190,Z2167,Z3401,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4121,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u121 Z1277 121),Z2253,Z3521⟩,⟨(R u65 Z449 65),Z1541,(R u112 (R u80 Z2470 80) 112),Z3792⟩,⟨Z622,Z1751,(R u120 Z2837 120),Z3941⟩,⟨Z968,(R u37 Z1971 37),(R u121 Z3138 121),Z4037⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4148,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1341,(R u37 Z2291 37),Z3615⟩,⟨Z497,Z1565,Z2610,Z3859⟩,⟨(R u80 Z698 80),Z1788,(R u57 Z2923 57),(R Z3963 u20 20)⟩,⟨(R u85 Z1066 85),(R u120 (R u112 Z2051 112) 120),Z3257,Z4055⟩⟩,⟨⟨Z175,Z1395,Z2361,Z3668⟩,⟨Z528,Z1597,(R u120 (R u116 Z2685 116) 120),Z3888⟩,⟨(R u80 Z815 80),(R u37 Z1873 37),(R u121 Z2943 121),(R Z3981 u20 20)⟩,⟨(R u21 Z1130 21),Z2117,Z3322,Z4074⟩⟩,⟨⟨(R Z298 u69 69),Z1506,(R Z2406 u48 48),Z3746⟩,⟨Z558,(R u37 (R u1 Z1677 1) 37),Z2753,(R Z3923 u12 12)⟩,⟨Z920,(R u37 Z1913 37),(R u121 Z3036 121),(R Z4019 u20 20)⟩,⟨(R u120 Z1217 120),(R (R Z2191 u44 44) u59 59),Z3427,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4126,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1310 u58 58),Z2257,Z3564⟩,⟨Z466,Z1545,Z2488,Z3818⟩,⟨Z657,Z1758,(R u120 Z2842 120),Z3946⟩,⟨(R Z985 u81 81),(R u101 Z1987 101),(R u64 Z3160 64),Z4042⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4153,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1364 u59 59),(R u101 Z2322 101),Z3632⟩,⟨Z502,Z1580,(R (R Z2619 u52 52) u59 59),Z3863⟩,⟨Z737,Z1808,(R u57 Z2928 57),Z3967⟩,⟨Z1076,Z2064,(R Z3261 u128 128),Z4060⟩⟩,⟨⟨Z187,(R u21 Z1456 21),(R u112 Z2369 112),Z3708⟩,⟨(R Z533 u12 12),Z1603,(R u120 (R u116 Z2691 116) 120),Z3901⟩,⟨(R u112 (R u80 Z822 80) 112),(R u101 Z1889 101),(R u121 Z2975 121),Z3990⟩,⟨(R u85 Z1159 85),(R (R Z2140 u44 44) u58 58),Z3328,Z4081⟩⟩,⟨⟨Z309,Z1514,(R u112 Z2414 112),Z3757⟩,⟨Z563,(R u101 (R u65 Z1703 65) 101),(R u120 Z2790 120),(R Z3927 u12 12)⟩,⟨Z925,(R u101 Z1934 101),(R u121 Z3040 121),(R Z4023 u20 20)⟩,⟨(R u120 Z1226 120),(R Z2196 u59 59),Z3458,Z4103⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)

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
private def s2720930 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3441021) (lf 548869) (lf 548869)) (lf 3020201997) (lf 1053962173398220994) (lf 1958125)) (node (node (lf 112711552966797) (lf 12885426211) (lf 112711552966797) (lf 112711552966797)) (lf 1098981675319574676) (lf 51132995510293) (lf 8389615677)) (node (node (lf 3691175943) (lf 138551351017536) (lf 3691175943) (lf 3691175943)) (lf 139100906021021) (lf 68725718556701) (lf 3244315)) (node (node (lf 12819095703) (lf 139654889193596) (lf 12819095703) (lf 12819095703)) (lf 46734412161093) (lf 1892455) (lf 3178833))) (node (node (node (lf 4630814725) (lf 100065222246416) (lf 4630814725) (lf 4630814725)) (lf 4228243495) (lf 15906611405) (lf 2007251)) (node (node (lf 7674638247921714299016) (lf 1597608) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1107989974220161190) (lf 9003002017000365523092) (lf 2089087)) (node (node (lf 963857191810515078) (lf 16644595832) (lf 963857191810515078) (lf 963857191810515078)) (lf 35738356211759) (lf 139103053652125) (lf 3309863)) (node (lf 55528357404677) (lf 125908377182341) (lf 16711999657) (lf 3244381))) (node (node (node (lf 2617434119) (lf 100066027552796) (lf 2617434119) (lf 2617434119)) (lf 106114751783081) (lf 16040714439) (lf 16443547861)) (node (node (lf 5704425491) (lf 116560312827956) (lf 5704425491) (lf 5704425491)) (lf 1531963) (lf 9076798002144061571222) (lf 8523817025)) (node (node (lf 120407194837147) (lf 126458065109076) (lf 120407194837147) (lf 120407194837147)) (lf 140200686117047) (lf 14967038111) (lf 3506487)) (node (lf 56628540137479) (lf 127008023060679) (lf 1007723) (lf 3506533))) (node (node (node (lf 4899020805) (lf 100066161770526) (lf 4899020805) (lf 4899020805)) (lf 92484965266054652776169490) (lf 14027399313) (lf 25233924152)) (node (node (lf 117110136283283) (lf 126456051843126) (lf 117110136283283) (lf 117110136283283)) (lf 68723570860085) (lf 6376104027) (lf 3547567)) (node (node (lf 10478164998020038606868) (lf 136354743648356) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 11806208975238779568176) (lf 122060556402896) (lf 3260741)) (node (lf 11879653541) (lf 13490512069) (lf 139104127590573) (lf 3359091)))) (node (node (node (node (lf 1597573) (lf 3383707) (lf 1597573) (lf 1597573)) (lf 11879686309) (lf 7315529805) (lf 1958065)) (node (node (lf 1171471) (lf 14227767331) (lf 1171471) (lf 1171471)) (lf 1499191) (lf 12544200348022960848916) (lf 8389369917)) (node (node (lf 47832446984211) (lf 14227767363) (lf 47832446984211) (lf 47832446984211)) (lf 106115557073053) (lf 16980353243) (lf 3490077)) (node (lf 1302673) (lf 55530236715013) (lf 1612345298024710182) (lf 3424597))) (node (node (node (lf 11074084997) (lf 116557896908816) (lf 11074084997) (lf 11074084997)) (lf 12819243183) (lf 5436465223) (lf 2023603)) (node (node (lf 82814444134824463330082835) (lf 15302197348) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 9076653868811560468630) (lf 1540282755446358086) (lf 8523604031)) (node (node (lf 153933104447496) (lf 17047249022) (lf 153933104447496) (lf 153933104447496)) (lf 34638576148511) (lf 52232909938719) (lf 3309867)) (node (lf 99517413531813) (lf 1630279) (lf 1876137) (lf 3244383))) (node (node (node (lf 10134560903) (lf 109961632350236) (lf 10134560903) (lf 10134560903)) (lf 106114751766697) (lf 8781650092566125265038) (lf 17114800375)) (node (node (lf 1946329093) (lf 12080472116) (lf 1946329093) (lf 1946329093)) (lf 4228341787) (lf 14564384981) (lf 3162371)) (node (node (lf 120407194820755) (lf 138552693194836) (lf 120407194820755) (lf 120407194820755)) (lf 105015911309471) (lf 140202699612375) (lf 3326265)) (node (lf 96218610196615) (lf 127008023044231) (lf 2056427) (lf 3457383))) (node (node (node (lf 110512261111943) (lf 109961766567966) (lf 110512261111943) (lf 110512261111943)) (lf 12550856883) (lf 6107603027) (lf 8523849851)) (node (node (lf 117110136283269) (lf 138550679928886) (lf 117110136283269) (lf 117110136283269)) (lf 68723839311901) (lf 104576584825608357357961242) (lf 3211529)) (node (node (lf 121506572230805) (lf 15772467302) (lf 121506572230805) (lf 121506572230805)) (lf 12953559217) (lf 1053968771944571074) (lf 3375433)) (node (lf 876603) (lf 630851) (lf 69826438291535) (lf 3408249)))) (node (node (node (node (lf 106662426886276) (lf 3211649) (lf 106662426886276) (lf 106662426886276)) (lf 15906218149) (lf 7315496973) (lf 1007715)) (node (node (lf 43433863667727) (lf 1925155) (lf 43433863667727) (lf 43433863667727)) (lf 11437260579666835947558) (lf 119311307415701) (lf 139105067180221)) (node (node (lf 100615985488019) (lf 15301640259) (lf 100615985488019) (lf 100615985488019)) (lf 139100905971885) (lf 14832804045) (lf 3490079)) (node (lf 1581201) (lf 97926681079912863791333380) (lf 16040911047) (lf 3359063))) (node (node (node (lf 13221666949) (lf 15771762704) (lf 13221666949) (lf 13221666949)) (lf 12819226767) (lf 7449731143) (lf 1728691)) (node (node (lf 14161191059) (lf 16644374648) (lf 14161191059) (lf 14161191059)) (lf 4362543159) (lf 12617996332616565440534) (lf 1148555360443678942)) (node (node (lf 153935386148872) (lf 126457259802696) (lf 153935386148872) (lf 153935386148872)) (lf 69823216672815) (lf 69825364418591) (lf 3375413)) (node (lf 99517413499013) (lf 56630687899719) (lf 2039977) (lf 3342687))) (node (node (node (lf 11208417415) (lf 126454307012636) (lf 11208417415) (lf 11208417415)) (lf 12953460905) (lf 1513254010252525584) (lf 17114783975)) (node (node (lf 5704425477) (lf 139650057355316) (lf 5704425477) (lf 5704425477)) (lf 12685107355) (lf 16711885015) (lf 3252619)) (node (node (lf 981871590655615122) (lf 14362173526) (lf 981871590655615122) (lf 981871590655615122)) (lf 140200551833775) (lf 140202699514015) (lf 3375425)) (node (lf 127004935774343) (lf 8486466157489704943750) (lf 13429720636300764741676) (lf 3195245))) (node (node (node (lf 900812294115631238) (lf 126454441230366) (lf 900812294115631238) (lf 900812294115631238)) (lf 31339638464533) (lf 14430150867) (lf 16980599003)) (node (node (lf 954862087519248516) (lf 109964048269376) (lf 954862087519248516) (lf 954862087519248516)) (lf 68723570745373) (lf 16846119067) (lf 3490067)) (node (node (lf 1302559) (lf 16643981419) (lf 1302559) (lf 1302559)) (lf 581699) (lf 1603340847750594628) (lf 3162443)) (node (lf 1925293) (lf 745539) (lf 16040911023) (lf 3506553)))) (node (node (node (node (lf 4630585349) (lf 85771570872336) (lf 4630585349) (lf 4630585349)) (lf 8707709976289488437388) (lf 15906513101) (lf 679987)) (node (node (lf 113811198828687) (lf 12080971828) (lf 113811198828687) (lf 113811198828687)) (lf 11437260579116744491030) (lf 9003002018649834406084) (lf 1139548161054572732)) (node (node (lf 118208171532423) (lf 876611) (lf 118208171532423) (lf 118208171532423)) (lf 9298023808194401632412) (lf 14832738461) (lf 3309861)) (node (lf 417827) (lf 125908377215173) (lf 15504023721) (lf 3539287))) (node (node (node (lf 1543577607) (lf 86871887822876) (lf 1543577607) (lf 1543577607)) (lf 1450033) (lf 14027448519) (lf 16712114357)) (node (node (lf 7748434236364146507923) (lf 105565196386356) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 66524816023605) (lf 122609976533143) (lf 1148553160883421374)) (node (node (lf 50029859676187) (lf 138551887888456) (lf 50029859676187) (lf 50029859676187)) (lf 106115691405471) (lf 17114587355) (lf 3522869)) (node (lf 1026915284316102788) (lf 56630687883271) (lf 1925227) (lf 3375461))) (node (node (node (lf 1140924423) (lf 139648446742556) (lf 1140924423) (lf 1140924423)) (lf 3959857203) (lf 14027432137) (lf 16577781943)) (node (node (lf 46732801187861) (lf 109963377180726) (lf 46732801187861) (lf 46732801187861)) (lf 12550824091) (lf 136903762026697) (lf 3350935)) (node (node (lf 1286173) (lf 139652339056726) (lf 1286173) (lf 1286173)) (lf 9371810785588751483038) (lf 1827025) (lf 3522881)) (node (lf 1035927981531652230) (lf 12101424440460528091144) (lf 16980484301) (lf 3244399))) (node (node (node (lf 42333143965709) (lf 139648580960286) (lf 42333143965709) (lf 42333143965709)) (lf 11363464596172608667668) (lf 14430134419) (lf 16846119099)) (node (node (lf 5838659603) (lf 126456722931776) (lf 5838659603) (lf 5838659603)) (lf 106115557187741) (lf 51133398294557) (lf 3424537)) (node (node (lf 10551960982613777367054) (lf 17046683755) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 1630403) (lf 15906676933) (lf 3293515)) (node (lf 1417261) (lf 1794253) (lf 140203773452495) (lf 3342715))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3506557) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7315234853) (lf 1679437) (lf 16040960209)) (node (node (lf 774704907479523460) (lf 548899) (lf 774704907479523460) (lf 774704907479523460)) (lf 1098977826827436180) (lf 1531274456545771588) (lf 68727731888189)) (node (node (lf 5838659591) (lf 139650862661696) (lf 5838659591) (lf 5838659591)) (lf 106115557138605) (lf 68725718491165) (lf 3326235)) (node (lf 8191210140077751713934) (lf 55530505183301) (lf 56631493189671) (lf 3293521))) (node (node (node (lf 78582687194285503361908741) (lf 105562780467216) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 7449468967) (lf 15906480269) (lf 2007219)) (node (node (lf 1204243) (lf 13423149128) (lf 1204243) (lf 1204243)) (lf 1107989974220161174) (lf 9003002018649834291348) (lf 8523833407)) (node (node (lf 3825393685) (lf 16912449603) (lf 3825393685) (lf 3825393685)) (lf 35738356211743) (lf 9298154428528259072156) (lf 3162411)) (node (lf 55528894275589) (lf 8412670172896167502018) (lf 15503794345) (lf 3277149))) (node (node (node (lf 4764917767) (lf 105563585773596) (lf 4764917767) (lf 4764917767)) (lf 11879702697) (lf 13893165199) (lf 16443547829)) (node (node (lf 29139004465171) (lf 117659824472116) (lf 29139004465171) (lf 29139004465171)) (lf 4228358203) (lf 9076770979996205891734) (lf 8389599297)) (node (node (lf 120407060603027) (lf 14227955796) (lf 120407060603027) (lf 120407060603027)) (lf 106115691307167) (lf 17114587343) (lf 3522871)) (node (lf 10846928735012479320070) (lf 118210990497927) (lf 1941739) (lf 3539301))) (node (node (node (lf 4899086345) (lf 105563719991326) (lf 4899086345) (lf 4899086345)) (lf 12282405043) (lf 1712273) (lf 16712114393)) (node (node (lf 99516339626117) (lf 12214689846) (lf 99516339626117) (lf 99516339626117)) (lf 35738221977645) (lf 8255152219) (lf 3358983)) (node (node (lf 10478164998020038557708) (lf 138553766936676) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 106115691421873) (lf 1859683) (lf 3342661)) (node (lf 11342749833) (lf 13490512009) (lf 139104127393965) (lf 3391859)))) (node (node (node (node (lf 1204359) (lf 3408255) (lf 1204359) (lf 1204359)) (lf 12685025453) (lf 6241755205) (lf 1941713)) (node (node (lf 17043571204103) (lf 14362001443) (lf 17043571204103) (lf 17043571204103)) (lf 31339772796967) (lf 1531274456545656852) (lf 68726792364093)) (node (node (lf 47832447049751) (lf 14228676692) (lf 47832447049751) (lf 47832447049751)) (lf 139101174472877) (lf 14832853149) (lf 3522845)) (node (lf 1581215) (lf 55531042086981) (lf 1612349146650951718) (lf 3473749))) (node (node (node (lf 10000375941) (lf 117657408552976) (lf 10000375941) (lf 10000375941)) (lf 16040468655) (lf 6376005711) (lf 2056419)) (node (node (lf 10134659219) (lf 15436415078) (lf 10134659219) (lf 10134659219)) (lf 35737953558581) (lf 1540282755446358038) (lf 69826438225983)) (node (node (lf 153935386165268) (lf 116561655005256) (lf 153935386165268) (lf 153935386165268)) (lf 69823216705591) (lf 69825364451359) (lf 3326251)) (node (lf 95119098552453) (lf 47834058006599) (lf 16711983273) (lf 3277151))) (node (node (node (lf 11208302727) (lf 116558702215196) (lf 11208302727) (lf 11208302727)) (lf 11879686313) (lf 1712209) (lf 16712130791)) (node (node (lf 3557007381) (lf 15772057652) (lf 3557007381) (lf 3557007381)) (lf 8254906427) (lf 119311441764553) (lf 3187075)) (node (node (lf 120409073901723) (lf 139652204838996) (lf 120409073901723) (lf 120409073901723)) (lf 140200551866551) (lf 122610245099679) (lf 3178813)) (node (lf 127005338443943) (lf 7896134315035445444742) (lf 1941613) (lf 3506535))) (node (node (node (lf 92918464454789) (lf 116558836432926) (lf 92918464454789) (lf 92918464454789)) (lf 12282388627) (lf 5704933395) (lf 8389615707)) (node (node (lf 810733704834072708) (lf 139650191573046) (lf 810733704834072708) (lf 810733704834072708)) (lf 33538661785629) (lf 14832853147) (lf 3178765)) (node (node (lf 12684861589) (lf 136354877866086) (lf 12684861589) (lf 12684861589)) (lf 106115624304816) (lf 1876069) (lf 3408201)) (node (lf 10994736881380318609442) (lf 745549) (lf 69826438291503) (lf 3424633)))) (node (node (node (node (lf 1089541) (lf 3244417) (lf 1089541) (lf 1089541)) (lf 12684992653) (lf 100344827939109294114897932) (lf 1007699)) (node (node (lf 96216999387271) (lf 16643981347) (lf 96216999387271) (lf 96216999387271)) (lf 11437260579666835947542) (lf 134705007206597) (lf 139104127525053)) (node (node (lf 118208171532435) (lf 15302418532) (lf 118208171532435) (lf 118208171532435)) (lf 139100905971869) (lf 16980353237) (lf 3522847)) (node (lf 105563720745104) (lf 117111747322053) (lf 127008828350631) (lf 3408215))) (node (node (node (lf 13221798021) (lf 136349106503696) (lf 13221798021) (lf 13221798021)) (lf 16040583343) (lf 7449862223) (lf 9224480056518695862450)) (node (node (lf 10403111059) (lf 16912810108) (lf 10403111059) (lf 10403111059)) (lf 66524816023607) (lf 119311441748119) (lf 1148555360443678910)) (node (node (lf 1269787) (lf 13422649416) (lf 1269787) (lf 1269787)) (lf 69823216672799) (lf 69825364353055) (lf 3391797)) (node (lf 125906229502117) (lf 47833655336967) (lf 1646761) (lf 3514795))) (node (node (node (lf 13355901063) (lf 10469859356) (lf 13355901063) (lf 13355901063)) (lf 11879653521) (lf 14027448521) (lf 17114783959)) (node (node (lf 5704687637) (lf 105565330604086) (lf 5704687637) (lf 5704687637)) (lf 16845873339) (lf 136903762043081) (lf 3260675)) (node (node (lf 981886983952629915) (lf 15772336214) (lf 981886983952629915) (lf 981886983952629915)) (lf 140200551833759) (lf 9371950412022486253726) (lf 3408193)) (node (lf 100617059360903) (lf 1646665) (lf 13429788191944845393964) (lf 3342701))) (node (node (node (lf 900812294115631236) (lf 10604077086) (lf 900812294115631236) (lf 900812294115631236)) (lf 11363464596172608782372) (lf 14698586323) (lf 16980598971)) (node (node (lf 1237015) (lf 116561118134336) (lf 1237015) (lf 1237015)) (lf 95507501207548606221221916) (lf 9224371956933029675162) (lf 3277079)) (node (node (lf 34636696870927) (lf 16644923512) (lf 34636696870927) (lf 34636696870927)) (lf 680003) (lf 1603340847750594596) (lf 3195211)) (node (lf 1532079) (lf 12175328519692063703106) (lf 17114718415) (lf 3539321)))) (node (node (node (node (lf 2483134469) (lf 86871082516496) (lf 2483134469) (lf 2483134469)) (lf 1433647) (lf 14832738501) (lf 1666398938913718322)) (node (node (lf 783713206245908614) (lf 12215189558) (lf 783713206245908614) (lf 783713206245908614)) (lf 105015642841239) (lf 8117540287063797563540) (lf 1139548160517701820)) (node (node (lf 118209782210711) (lf 1925187) (lf 118209782210711) (lf 118209782210711)) (lf 9298010295745849426076) (lf 16980353181) (lf 3211559)) (node (lf 811043) (lf 117111478853765) (lf 2040039) (lf 3359067))) (node (node (node (lf 2617319431) (lf 10469269532) (lf 2617319431) (lf 2617319431)) (lf 35737416622097) (lf 16040730831) (lf 16980549861)) (node (node (lf 1220629) (lf 12080144436) (lf 1220629) (lf 1220629)) (lf 8120639541) (lf 135804653068439) (lf 9408965512754617893054)) (node (node (lf 10404369013426501156891) (lf 139651399532616) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 140200686117051) (lf 14967070879) (lf 3359031)) (node (lf 1026919682631049348) (lf 98530627489893313900199942) (lf 893035) (lf 3391845))) (node (node (node (lf 4899020807) (lf 10603487262) (lf 4899020807) (lf 4899020807)) (lf 3557187603) (lf 1712333) (lf 16577650871)) (node (node (lf 46732801122309) (lf 116560447045686) (lf 46732801122309) (lf 46732801122309)) (lf 9224227824150620029082) (lf 16711885001) (lf 3391749)) (node (node (lf 33537051025429) (lf 126459138850916) (lf 33537051025429) (lf 33537051025429)) (lf 9371806279240076607646) (lf 1810649) (lf 3547567)) (node (lf 97318121824421) (lf 1477220814650114056) (lf 16980484269) (lf 3285391))) (node (node (node (lf 24740957888517) (lf 1376291) (lf 24740957888517) (lf 24740957888517)) (lf 103915996881045) (lf 14698569875) (lf 9372081034554964132026)) (node (node (lf 2080563207) (lf 12885778496) (lf 2080563207) (lf 2080563207)) (lf 139101174472891) (lf 68725718605853) (lf 3473689)) (node (node (lf 10671579287) (lf 17047576702) (lf 10671579287) (lf 10671579287)) (lf 1728707) (lf 15906676901) (lf 3342667)) (node (lf 3288703013) (lf 1695939) (lf 140203773452463) (lf 3375485))))) (node (node (node (node (node (lf 1106053) (lf 3539325) (lf 1106053) (lf 1106053)) (lf 7315365933) (lf 5436448837) (lf 16040960177)) (node (node (lf 918828892453732493) (lf 1597475) (lf 918828892453732493) (lf 918828892453732493)) (lf 9002857884217955877012) (lf 1531274456545771540) (lf 8389501021)) (node (node (lf 5838921751) (lf 13422362691) (lf 5838921751) (lf 5838921751)) (lf 106115557138589) (lf 12839492372788972978204) (lf 3391773)) (node (lf 12953313437) (lf 55531042054213) (lf 1612349146651181126) (lf 3375445))) (node (node (node (lf 9463472261) (lf 9664225296) (lf 9463472261) (lf 9463472261)) (lf 7449600047) (lf 8707854109071898083468) (lf 2056439)) (node (node (lf 1543675923) (lf 14228455508) (lf 1543675923) (lf 1543675923)) (lf 1107986125593821334) (lf 1761367) (lf 8523735135)) (node (node (lf 3825393673) (lf 16913031292) (lf 3825393673) (lf 3825393673)) (lf 69823350956087) (lf 1826911) (lf 3244331)) (node (lf 10773132750418740527108) (lf 8412634141899923931268) (lf 2040037) (lf 3342685))) (node (node (node (lf 4765048839) (lf 10469531676) (lf 4765048839) (lf 4765048839)) (lf 12953460911) (lf 16040845519) (lf 16443416757)) (node (node (lf 46731190509587) (lf 125356405981236) (lf 46731190509587) (lf 46731190509587)) (lf 4094124083) (lf 9076798002144061472918) (lf 211114689265728)) (node (node (lf 120409073885339) (lf 15772319828) (lf 120409073885339) (lf 120409073885339)) (lf 140200686117039) (lf 14966972575) (lf 3211577)) (node (lf 10847144907794593103878) (lf 127008023109831) (lf 1958123) (lf 3359079))) (node (node (node (lf 9740205138888510980100) (lf 10603749406) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 12550840499) (lf 1728595) (lf 136905708437720)) (node (node (lf 117108525670533) (lf 15772074038) (lf 117108525670533) (lf 117108525670533)) (lf 35738221977629) (lf 6376087635) (lf 3383707)) (node (node (lf 12684861595) (lf 139653278580836) (lf 12684861595) (lf 12684861595)) (lf 12953575613) (lf 6913040483) (lf 3211591)) (node (lf 792726454291169416) (lf 7969930299079227113608) (lf 9298226494919463764140) (lf 3252619)))) (node (node (node (node (lf 1597575) (lf 3539327) (lf 1597575) (lf 1597575)) (lf 12684992677) (lf 7315497029) (lf 15906513073)) (node (node (lf 25840603766799) (lf 15301640227) (lf 25840603766799) (lf 25840603766799)) (lf 31339772698647) (lf 121510599237829) (lf 14020088513050138345532)) (node (node (lf 47832446984199) (lf 14362001475) (lf 47832446984199) (lf 47832446984199)) (lf 139101174472861) (lf 139103053766869) (lf 3408159)) (node (lf 1286289) (lf 55531042021381) (lf 13208364209366475784230) (lf 3490133))) (node (node (node (lf 11074117765) (lf 126453501706256) (lf 11074117765) (lf 11074117765)) (lf 12819226791) (lf 7449747535) (lf 2056403)) (node (node (lf 10403094675) (lf 1376363) (lf 10403094675) (lf 10403094675)) (lf 3825655861) (lf 1540278906820018198) (lf 14093884496544365527102)) (node (node (lf 1261038683465875464) (lf 117661166649416) (lf 1261038683465875464) (lf 1261038683465875464)) (lf 69823216705567) (lf 69825364418639) (lf 3309873)) (node (lf 99517145063557) (lf 56630151028807) (lf 15369576617) (lf 3293535))) (node (node (node (lf 13355786375) (lf 117658213859356) (lf 13355786375) (lf 13355786375)) (lf 12953460909) (lf 44535523123217) (lf 16712130775)) (node (node (lf 5704491029) (lf 136351522422836) (lf 5704491029) (lf 5704491029)) (lf 12819341499) (lf 136903762043093) (lf 3195139)) (node (node (lf 120409073868947) (lf 125358687682646) (lf 120409073868947) (lf 120409073868947)) (lf 140200551866527) (lf 140202699579599) (lf 3277117)) (node (lf 100616656707719) (lf 8486430125394151096454) (lf 68726792429645) (lf 3539303))) (node (node (node (lf 110512261111941) (lf 117658348077086) (lf 110512261111941) (lf 110512261111941)) (lf 837769598330101906) (lf 6107619411) (lf 114248139091603012690067514)) (node (node (lf 954848892909928580) (lf 12885450816) (lf 954848892909928580) (lf 954848892909928580)) (lf 68723570810925) (lf 14967070875) (lf 3244301)) (node (node (lf 14832345237) (lf 138553901154406) (lf 14832345237) (lf 14832345237)) (lf 1597507) (lf 55531981545509) (lf 3457353)) (node (lf 1433773) (lf 647235) (lf 13503584176538449985582) (lf 3449251)))) (node (node (node (node (lf 1409359877) (lf 3309953) (lf 1409359877) (lf 1409359877)) (lf 15906349229) (lf 14027432133) (lf 811091)) (node (node (lf 113809185431687) (lf 16912449571) (lf 113809185431687) (lf 113809185431687)) (lf 11437233557518980268054) (lf 121510330671253) (lf 1139548161054703836)) (node (node (lf 118209782145171) (lf 15435874371) (lf 118209782145171) (lf 118209782145171)) (lf 139100905906333) (lf 14832803997) (lf 3178789)) (node (lf 303139) (lf 125907840344261) (lf 131407143297191) (lf 3473751))) (node (node (node (lf 7231862348606289805445) (lf 138548129792016) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 16040452239) (lf 7449731087) (lf 16980582645)) (node (node (lf 12013756563) (lf 17047027838) (lf 12013756563) (lf 12013756563)) (lf 8120639543) (lf 119311441649815) (lf 1148555360443547838)) (node (node (lf 17044376608787) (lf 15772221512) (lf 17044376608787) (lf 17044376608787)) (lf 69823216607263) (lf 12913288357382577569822) (lf 3473717)) (node (lf 810742502202318980) (lf 56629748359175) (lf 16711753897) (lf 3162467))) (node (node (node (lf 13356032135) (lf 136349911810076) (lf 13356032135) (lf 13356032135)) (lf 1466419) (lf 1712335) (lf 17114783927)) (node (node (lf 29139004465157) (lf 12214362166) (lf 29139004465157) (lf 29139004465157)) (lf 12819325083) (lf 14564368585) (lf 3293443)) (node (node (lf 981886983818403986) (lf 136353804124246) (lf 981886983818403986) (lf 981886983818403986)) (lf 140200551768223) (lf 1827037) (lf 3440961)) (node (lf 127005875364007) (lf 40136939708425) (lf 16980484325) (lf 3162479))) (node (node (node (lf 15944059559941) (lf 136350046027806) (lf 15944059559941) (lf 15944059559941)) (lf 11363464596172608782356) (lf 14295916691) (lf 17114816731)) (node (node (lf 2080563219) (lf 117660629778496) (lf 2080563219) (lf 2080563219)) (lf 95509714830349899919622172) (lf 1810525) (lf 3375385)) (node (node (lf 10551816850382935736334) (lf 16912449643) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 811075) (lf 1603336999258325028) (lf 3244363)) (node (lf 1925295) (lf 1695949) (lf 17114718383) (lf 3187075)))) (node (node (node (node (lf 2483200005) (lf 11275468816) (lf 2483200005) (lf 2483200005)) (lf 3288719399) (lf 15906480325) (lf 2023669)) (node (node (lf 1187857) (lf 12886278208) (lf 1187857) (lf 1187857)) (lf 105015642742935) (lf 9003002018649834406036) (lf 9335178535360133824700)) (node (node (lf 118209782145159) (lf 1597547) (lf 118209782145159) (lf 118209782145159)) (lf 1564735) (lf 139103053717709) (lf 3227943)) (node (lf 1351717) (lf 125908377247941) (lf 1892553) (lf 3391835))) (node (node (node (lf 4764803079) (lf 11275567132) (lf 4764803079) (lf 4764803079)) (lf 35737416605713) (lf 14027448463) (lf 16980549845)) (node (node (lf 1946329107) (lf 13087703092) (lf 1946329107) (lf 1946329107)) (lf 8120705081) (lf 9076798002144061571270) (lf 8523849849)) (node (node (lf 10404369013426501148690) (lf 117661971955796) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 106115691372719) (lf 14967038159) (lf 3408183)) (node (lf 1368103) (lf 98531217785703672605851654) (lf 909419) (lf 3424613))) (node (node (node (lf 1140924421) (lf 11275583518) (lf 1140924421) (lf 1140924421)) (lf 3959873587) (lf 14027432081) (lf 9372063017957162926262)) (node (node (lf 99516339626131) (lf 117659958689846) (lf 99516339626131) (lf 99516339626131)) (lf 1548349) (lf 1117012018962530504) (lf 3416479)) (node (node (lf 51131384569883) (lf 15301697636) (lf 51131384569883) (lf 51131384569883)) (lf 1581121) (lf 1810641) (lf 3178821)) (node (lf 11342766245) (lf 1477224663142154248) (lf 15906480301) (lf 3342703))) (node (node (node (lf 9887797121270329483268) (lf 12080021539) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 846776247694688404) (lf 1744981) (lf 2072701)) (node (node (lf 3691241495) (lf 15772155968) (lf 3691241495) (lf 3691241495)) (lf 103916399665309) (lf 68725718556749) (lf 3490073)) (node (node (lf 10671579279) (lf 138555109113976) (lf 10671579279) (lf 10671579279)) (lf 1859779) (lf 15369543845) (lf 3391821)) (node (lf 7315267629) (lf 1794255) (lf 140203773255855) (lf 3391869))))) (node (node (node (node (node (lf 1204357) (lf 3359103) (lf 1204357) (lf 1204357)) (lf 7315234829) (lf 6241787981) (lf 1958097)) (node (node (lf 918828892453707908) (lf 13422362659) (lf 918828892453707908) (lf 918828892453707908)) (lf 1098981675319459988) (lf 1531270608053633044) (lf 8389500989)) (node (node (lf 30238650327059) (lf 13423370312) (lf 30238650327059) (lf 30238650327059)) (lf 139101174472885) (lf 14832853205) (lf 3440925)) (node (lf 1302685) (lf 46734143692805) (lf 1612349146651181094) (lf 3391829))) (node (node (node (lf 10000343173) (lf 13087408144) (lf 10000343173) (lf 10000343173)) (lf 11879702695) (lf 1695823) (lf 2023635)) (node (node (lf 5570207763) (lf 14362673238) (lf 5570207763) (lf 5570207763)) (lf 1107989974220062870) (lf 52232641372183) (lf 8523735103)) (node (node (lf 1261038683465875464) (lf 17046683715) (lf 1261038683465875464) (lf 1261038683465875464)) (lf 69823350956063) (lf 69825364451415) (lf 3260715)) (node (lf 10773348923200854310916) (lf 8412670172895966150788) (lf 1876169) (lf 3211615))) (node (node (node (lf 79187223900077411688054791) (lf 13087506460) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 11879702673) (lf 14966972559) (lf 9298276040562678857908)) (node (node (lf 46732801122323) (lf 126455917625396) (lf 46732801122323) (lf 46732801122323)) (lf 8254890043) (lf 9076798001593970114710) (lf 211114689232960)) (node (node (lf 102815008776339) (lf 136353669906516) (lf 102815008776339) (lf 102815008776339)) (lf 140200686117023) (lf 17114587295) (lf 3309881)) (node (lf 100617059377319) (lf 118211393151111) (lf 1925347) (lf 3408231))) (node (node (node (lf 92918464454791) (lf 13087522846) (lf 92918464454791) (lf 92918464454791)) (lf 12148170899) (lf 5839167571) (lf 2056315)) (node (node (lf 117110136348821) (lf 136351656640566) (lf 117110136348821) (lf 117110136348821)) (lf 68723839311925) (lf 8255168603) (lf 3490055)) (node (node (lf 103914386186389) (lf 15435915366) (lf 103914386186389) (lf 103914386186389)) (lf 12953575601) (lf 106993846205060452603936802) (lf 3342663)) (node (lf 876591) (lf 647245) (lf 1957999) (lf 3375481)))) (node (node (node (node (lf 1597587) (lf 3178881) (lf 1597587) (lf 1597587)) (lf 11611185293) (lf 7315628109) (lf 130857723101360)) (node (node (lf 43432789811215) (lf 15435874339) (lf 43432789811215) (lf 43432789811215)) (lf 34638307680295) (lf 121510599237781) (lf 139105067180253)) (node (node (lf 84023517546408279781031942) (lf 14362894422) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 103915996946589) (lf 139103053766813) (lf 3440927)) (node (lf 1581213) (lf 97926090784102505085681668) (lf 15504007367) (lf 3539285))) (node (node (node (lf 11074183301) (lf 9664552976) (lf 11074183301) (lf 11074183301)) (lf 16040452263) (lf 6375989319) (lf 2056371)) (node (node (lf 12013707411) (lf 1925288) (lf 12013707411) (lf 12013707411)) (lf 66524279136309) (lf 1540282755446259734) (lf 140203773386943)) (node (node (lf 153935386165256) (lf 125357748158536) (lf 153935386165256) (lf 153935386165256)) (lf 34638307647519) (lf 52232641437727) (lf 3277107)) (node (lf 125906229469349) (lf 43435608825863) (lf 2040009) (lf 3318163))) (node (node (node (lf 13355835527) (lf 125354795368476) (lf 13355835527) (lf 13355835527)) (lf 11879686289) (lf 44535388905489) (lf 16712130743)) (node (node (lf 3556941829) (lf 138550545711156) (lf 3556941829) (lf 3556941829)) (lf 12685107379) (lf 14564384969) (lf 3227907)) (node (node (lf 837756402579759250) (lf 126458199326806) (lf 837756402579759250) (lf 837756402579759250)) (lf 105015642808479) (lf 140202699579551) (lf 3350935)) (node (lf 127005875314855) (lf 8486466154191170060422) (lf 68726792429613) (lf 3178861))) (node (node (node (lf 900799099506311300) (lf 125354929586206) (lf 900799099506311300) (lf 900799099506311300)) (lf 1482805) (lf 5839151123) (lf 17114833147)) (node (node (lf 954862087519248530) (lf 13087801408) (lf 954862087519248530) (lf 954862087519248530)) (lf 68723570810909) (lf 14698569883) (lf 3358995)) (node (node (lf 8117414155484147122316) (lf 139653412798566) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 565315) (lf 59930162274341) (lf 3490121)) (node (lf 1532077) (lf 745551) (lf 17114718439) (lf 3473785)))) (node (node (node (node (lf 2483101701) (lf 3342721) (lf 2483101701) (lf 2483101701)) (lf 15906218125) (lf 14832771277) (lf 811059)) (node (node (lf 113811198713999) (lf 17046683683) (lf 113811198713999) (lf 113811198713999)) (lf 11437260579666835849238) (lf 134704470204565) (lf 1139548161054703804)) (node (node (lf 100615985488007) (lf 15436636262) (lf 100615985488007) (lf 100615985488007)) (lf 7084401006900703232156) (lf 16980353229) (lf 3227941)) (node (lf 319523) (lf 112713432342661) (lf 9076870067985174806694) (lf 3490135))) (node (node (node (lf 1105927) (lf 139647641436176) (lf 1105927) (lf 1105927)) (lf 8781505959783715618958) (lf 100949364644900102929432590) (lf 16712114389)) (node (node (lf 14161240211) (lf 100067638165556) (lf 14161240211) (lf 14161240211)) (lf 4362543157) (lf 118211661586583) (lf 1148555359906676926)) (node (node (lf 32437673631771) (lf 136352864600136) (lf 32437673631771) (lf 32437673631771)) (lf 106115691405495) (lf 14967070935) (lf 3506485)) (node (lf 1026919682631073957) (lf 56630687948871) (lf 1117019166727536808) (lf 3309923))) (node (node (node (lf 1122313) (lf 138548935098396) (lf 1122313) (lf 1122313)) (lf 3691421747) (lf 14027448465) (lf 16577781975)) (node (node (lf 46731190509573) (lf 13087719478) (lf 46731190509573) (lf 46731190509573)) (lf 16845889723) (lf 16711885013) (lf 3326211)) (node (node (lf 981886983952621714) (lf 138552827412566) (lf 981886983952621714) (lf 981886983952621714)) (lf 7084410014100092207262) (lf 1827033) (lf 3506497)) (node (lf 1035923583082487942) (lf 1477224663142154308) (lf 15906676909) (lf 3211631))) (node (node (node (lf 24740957921293) (lf 138549069316126) (lf 24740957921293) (lf 24740957921293)) (lf 11363446580124630417428) (lf 14698602707) (lf 17114816699)) (node (node (lf 3691175955) (lf 125357211287616) (lf 3691175955) (lf 3691175955)) (lf 106115557187765) (lf 68725718605909) (lf 3408153)) (node (node (lf 10551960982613777399830) (lf 16913358972) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 1614019) (lf 1603340847750348836) (lf 3260747)) (node (lf 128655344124076) (lf 1679555) (lf 16040714415) (lf 3219847)))) (node (node (node (node (lf 4630683653) (lf 98965710602256) (lf 4630683653) (lf 4630683653)) (lf 7449485359) (lf 13758931085) (lf 2056437)) (node (node (lf 26939175837705) (lf 1376323) (lf 26939175837705) (lf 26939175837705)) (lf 855784546461073558) (lf 9002984002601856041108) (lf 1139544861982818492)) (node (node (lf 819742003734659206) (lf 16643981379) (lf 819742003734659206) (lf 819742003734659206)) (lf 35738356244535) (lf 139103053717661) (lf 3260711)) (node (lf 55528894341157) (lf 117111747289221) (lf 1892521) (lf 3178845))) (node (node (node (lf 2617368583) (lf 98966515908636) (lf 2617368583) (lf 2617368583)) (lf 1369121227842879504) (lf 14966972615) (lf 16980549813)) (node (node (lf 3556941843) (lf 109963242962996) (lf 3556941843) (lf 3556941843)) (lf 11511308769138242404404) (lf 8191327264458147414166) (lf 8523849793)) (node (node (lf 87421711769747) (lf 125358553464916) (lf 87421711769747) (lf 87421711769747)) (lf 106115691372703) (lf 17114587351) (lf 3473719)) (node (lf 56628540203047) (lf 118211393167559) (lf 876643) (lf 3457381))) (node (node (node (lf 40133315338245) (lf 98966650126366) (lf 40133315338245) (lf 40133315338245)) (lf 3691405331) (lf 1712329) (lf 2039929)) (node (node (lf 117108525670547) (lf 125356540198966) (lf 117108525670547) (lf 117108525670547)) (lf 33539064504349) (lf 1794139) (lf 3514795)) (node (node (lf 10478020865789331144716) (lf 15772450916) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 4362592317) (lf 1777873) (lf 3227973)) (node (lf 11879653543) (lf 1477224663142137864) (lf 139104127590605) (lf 3482023))) (node (node (node (lf 95117487743109) (lf 12214255651) (lf 95117487743109) (lf 95117487743109)) (lf 1098981675319574692) (lf 51132995625029) (lf 8389615725)) (node (node (lf 5838725143) (lf 136352327729216) (lf 5838725143) (lf 5838725143)) (lf 139100906021045) (lf 51132995575837) (lf 3522841)) (node (node (lf 12819095707) (lf 139654620758136) (lf 12819095707) (lf 12819095707)) (lf 1613893) (lf 9003074083391570215076) (lf 3539279)) (node (lf 4094009381) (lf 1794243) (lf 9372022478413690945710) (lf 3416479))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa9a336c5c10cd9 0xa1a14fc29f0c52 0xc3c13ec27d0c46 0xa8a0d8c0e30362) (w 0x6b413e42a784c6 0x119c255498381c6 0xcec1a281f6930b 0x261e3ff87ba8677)) (q (w 0x1bd43728791095d 0x187c34d4989825e 0x34c13a469b8d3e 0x12f24c5c2570d3f) (w 0x1e424c6c6530a9a 0x202439d498f9012 0xa4c4c9c6f51323 0x34c4cac2570256))) (q (q (w 0x1ff63ff87fc932f 0xd44359822f0551 0x1a6c180831503ee 0x1b2c38a81a69333) (w 0x4aa4cdc0030d92 0x254050499d820a 0x1ac2043c401010e 0xe9204ac6270c5a)) (q (w 0x126424e85d50062 0x11cc31e86710d2a 0x26864c786f4933f 0x18c09789a38956) (w 0x269e30c84aa934b 0x126e25186210935 0x18f434a862d0939 0x26a612b82928947)))) (q (q (q (w 0x19bc34a49ab8216 0x119c24249ad8c7a 0x26c632984c0935f 0x12b2403c809100d) (w 0x189c26249b38216 0x14f41df84bf897e 0x26d60658274898b 0x26de30c82b705ca)) (q (w 0x231238fc7db0e3d 0x25f24dcc8cf0baa 0x1a524ddc6390c7e 0x62c43b49bd8c4a) (w 0xd0c0fb49bf9202 0x15942c243398672 0x1c163ff87048687 0x1e124e0c66f0d31))) (q (q (w 0x23fa4e1c7911012 0x271e43a89c58316 0x26b24e4c7ff0ea5 0x22d445988a90baa) (w 0x117c2b049cb914a 0x273e31f89c0939b 0x270c24349d1860e 0x1b943f0861a93a7)) (q (w 0x19bc18886988fc3 0x11c42a789b093ab 0x230c42f88c111a2 0x1f243ef879493af) (w 0x276e4c8873093b3 0xd4c14f49dd8522 0x19541a982a293bf 0x278e3ff878693c3))))) (q (q (q (q (w 0x227447885ad11ed 0x279e157827693cb 0x27261b089c90e65 0x234a4f4c65b0545) (w 0x130a4f5c90313c2 0x18d433249ed8782 0x1e263f6878893df 0x1a5a4f8c3930931)) (q (w 0xf0c25f49f38cde 0x9240fb49f58a7e 0x27e61c9849a93ef 0x1a6a4f3c25713cd) (w 0x1b7c38449fb8baa 0x18d431e89468dbf 0x18fc31e88c08e13 0x1ca43d7877893fb))) (q (q (w 0x19924ffc1eb07e6 0x24dc4968a018c9a 0x28160e682a49407 0x22fa503c64f0cc9) (w 0xa02504c9370c72 0x28360708a0b84ce 0x9f2507c25106d5 0x18f434c4a118352)) (q (w 0x18fc18386989427 0x7ac36c872a942b 0xabc4ee89e68e57 0x285e31084c293bb) (w 0x286639987ff0fd1 0x277250dc4710939 0x195415149dd84ae 0xc4c31f8698943b)))) (q (q (q (w 0x288631e849c943f 0x1ffc3994a238a3e 0x24864908010944b 0x1484513c5d90d35) (w 0x28ae3d987369453 0x1f7c3c54a2d8f1a 0x15d42438a2f8f7e 0x28ce18982809463)) (q (w 0x7da51ac1c7053d 0x1ecc3c64a378696 0x28e62e5869a8f1b 0x1fa23f5c7ed0fd5) (w 0x28f62438a3b93c6 0x1ee43e2c8090f89 0x189c31882a4947f 0x290e33884f29483))) (q (q (w 0xa92522c5170ac1 0x18642434a478caa 0x1ca639481ea9493 0x2702525c6490cc9) (w 0x287a526c63d0a26 0x11042ff4a4f8a36 0x294e311869494a3 0x189434c49999332)) (q (w 0xa4c36e873c94ab 0x279c15782570e66 0x219e433801094af 0x28ca52cc65b0549) (w 0x2002519c2630c7e 0xc941484a5b8fda 0x12c4370879894bb 0x19e431944b18e86)))))) (q (q (q (q (q (w 0x297e30c82748cf3 0x1b3a530c66f0d61 0xc3928a638fca 0xbfc18881f694cb) (w 0xc531877494cf 0xb5c33d4a6387e6 0xb5e13586330546 0xa0a33dc7e50ee9)) (q (w 0x1ffc3b54a6984c6 0x143c2794a6b8f0e 0x95c1484a6d8282 0xc0418a81f694df) (w 0x1b5e36c86d68603 0xfcc37587f50ee1 0x1bae30a85708db3 0x1b743c387bb0906))) (q (q (w 0xd2410681f68f77 0x98c15382830502 0x29ce3d9879694e3 0x3745054a758e82) (w 0x29de06e8a329417 0x28ca53cc26903ed 0x19c43194a7b81c6 0x23dc1c288f094fb)) (q (w 0x2a0653a84ae94ff 0xa52541c67703ed 0x1ecc3b74a8594ea 0x1bfe37086fe8edf) (w 0x20fa543c3850905 0x1e244004a89819a 0x1b4436780028f13 0x1b4637b81308d9f)))) (q (q (q (w 0x2006116822706d5 0x2a2e13b86190909 0x2312546c4770cf1 0x2362547c8bf070a) (w 0x9fa548c8df070a 0x1b843a14a9384c6 0xab412b82768e87 0x1b8439c4a9581a6)) (q (w 0x1ce653281ea8dc3 0x7aa532c1b31525 0x1dd41f947258e4a 0x2a5e17b81f68eeb) (w 0xbf618782fd03ed 0x1bda54cc8fd1086 0x1daa399c7330ffe 0x3344244a9b930e))) (q (q (w 0x2a7e0178280953b 0x9da550c20d0501 0xccc4cb4aa381a6 0x1f7c3b64aa581fa) (w 0x2a22553c6fb0edb 0x2a9c0984a8981a6 0x2aae53584869553 0x1b7636e87870915)) (q (w 0x1bda556c0631039 0x1b240014aaf93c6 0x263c39846c98d96 0x26744d084ac8d97) (w 0x12b2558c467020a 0x41412b8a85950a 0x2ad61a086b29567 0x4aa541c5c91505))))) (q (q (q (q (w 0x121255bc485155e 0x6645514ab9955e 0xac444e4abb832a 0x73c44e4abd9136) (w 0x1be63f686f8957f 0x1aca3f6c323052d 0xc7414b4ac18cde 0x2b1607f88609587)) (q (w 0x4c2563c73304ed 0x186414a4ac980c2 0xb4c18c4acb895a 0x33c0984acd842a) (w 0x1b9439d8294959f 0x1bf451582748dcb 0x28ae553812e8e77 0x126a553c0ff10b9))) (q (q (w 0x9ac3194ad18742 0x2afc4694ad388ea 0x2b5623884c0957f 0x29d614c8a750959) (w 0x9d254bc303152d 0x33455849db93b6 0x2b6640487b895af 0x2b6e199810b14e9)) (q (w 0x2b761d88531095d 0x2b7e25686150b09 0x26ba570c0cd1081 0x2b960668ae38a02) (w 0x144c33286270931 0x15ec13f4ae789ae 0x199431286290d2e 0x13445004ae98c72)))) (q (q (q (w 0x2bae104827e9403 0x2bb656e89a10251 0x1212577c0bb0251 0x4e44ff4af18a02) (w 0x2abc0944af3826e 0x18dc26b866495eb 0x1c002812095ef 0x2bee2fd81f695f3)) (q (w 0x121a535ca6b07bd 0x280257ec0cd15ea 0x296c3de4aff8c72 0x296e29e84bc8f7b) (w 0x2a4a580c18f0635 0x12f254fc263153e 0x130a581c4770a6e 0x2c1632d811508f2))) (q (q (w 0x1ad2583c1151241 0x2c2632d83410a7e 0x2c2e26385570985 0x2c364c289c30909) (w 0x2c3e1838977152d 0xbe617c830903ed 0x4a2184c5470d69 0x2ae40944b118dfe)) (q (w 0x2c4e53f84869573 0x3cc07f89eb10c5 0x9940dc827e93d7 0x1ffc3e34b1583de) (w 0x14c02a82a4962f 0x2c6e0ce827c9633 0xf6a58ec5230ac1 0x17ac4ff4b1f9536))))))) (q (q (q (q (q (q (w 0x18542c445eb8bd2 0x26bc4e184ac9643 0x16224d7c4670762 0x1e5c30b87b30f96) (w 0x1a323cbc4ad14ea 0x1f023c4c4890f12 0x28bc2b84a758f66 0x2c9609c81609647)) (q (w 0x1f22593c5cb0d2d 0x2c5c3c347c98fbe 0x2c5e0468af28f0f 0x4d4045808d0e71) (w 0x2ca60bb8179026e 0x255c4c0853110ed 0x2cb607982a49657 0x1ee424186850aed))) (q (q (w 0x1f7c3df4b2f8f0a 0x1f7e31782808f7f 0x121c27a80bb0d32 0x2c9c2bb4b318906) (w 0xa1c140819d0c5e 0x8bc2ab86b8850f 0x2c9e19e86550542 0x1f9a590cb210959)) (q (w 0xcdc0fb4b33931e 0x19541a082a0966b 0x2ce62ad84c0966f 0xb5a56ac4c915a9) (w 0xa413e42d78b26 0x28ec2424029804e 0x28ee2ea86968b27 0x252259dc263166d)))) (q (q (q (w 0x2b643c84b3d8d7a 0xe1425685750f23 0x9f256cc5650762 0x1b5c0014b3f8176) (w 0x58c03b8af28daf 0x14dc25f4b4182c2 0x2d1629f84be9687 0x23457982f11681)) (q (w 0x1c3c0bc8177011e 0x1af4475408d8e0e 0x187c30e8ab485e3 0xd6616683588e0f) (w 0xa82387c351146d 0xd443598a37845e 0xa9255ac6550cde 0x2d1e13182a7045a))) (q (q (w 0x18943398b4983ee 0x2d362b285869697 0xd661538b4706b1 0x26c2550caa10505) (w 0x2aac1ed49b18a7e 0x1d663ad87589557 0x16225a7c70f054d 0x2d4e1d88b518aca)) (q (w 0xa045a38a7106b1 0x19545a7435984c6 0xd0432a82a694e3 0x98c55a8a66969f) (w 0x2d5e54186b296ab 0x1bf2503c639140d 0x2bd42454b5994ea 0x2bd657a8ae496b7))))) (q (q (q (q (w 0x185437e8a750ae9 0x3b253acafd0252 0x127257ec00b000a 0xbec0fb4b5d8a26) (w 0x3645784b5f8616 0x7b40f9831a96c3 0x2d9631786b296c7 0x12a2586c4671619)) (q (w 0xcfc14f4b678762 0x1c4e3ad871296d3 0x1ae435a85f51505 0xfcc33d875e96d7) (w 0x18ac2bf467b8722 0xd3435a475f8d2a 0x1ae25b6ca8303ee 0x258a35bc6b70c4a))) (q (q (w 0x6e235cc939070a 0x17fa107c02d041e 0xde41e845ff8b8a 0xf361bc83cc87a3) (w 0xf2a2b4c37d0ad1 0xddc1d143cb86f2 0xe9e1bb83a68747 0x13121d2c3770749)) (q (w 0xde41e744c5899e 0x17962e185e4879f 0x2a4a528c5c514a1 0x18e45344b6f8c72) (w 0x1a463488acc94d3 0x17422e9c5bb0ba5 0x65c0e145d18b76 0x7160cb81c48387)))) (q (q (q (w 0xe42130c19904c1 0xdc41dd439186de 0xef61b883bc8777 0x17b20d2c1950349) (w 0xdbc1c745ed8b7a 0x159e2df8566871f 0x262a0d3c195034d 0x18fc4ea498b855a)) (q (w 0x27d626789f493ab 0x1fb2566c0ff15b9 0x18ec3af47ed8216 0x2a961568aa48ebf) (w 0x27aa559c2ad1565 0xffc4cf49eb820a 0x265e1568996933f 0x26622f5c5bd0bd5))) (q (q (w 0x3404349998cde 0x29d60668a74810f 0xa1a56ec63f1661 0x6544cd42878c7e) (w 0x1b5636a80029337 0xa366c6cd0005 0x1b6c01140038da6 0x1b4e37180468047)) (q (w 0x2a2023c6e7008d 0x1bc405446db8dde 0x1b8e39181ea8153 0x9820f5c72703d5) (w 0x1dc41f942618e5e 0x1bbe3b983f28dcf 0xfca378c77707e5 0x1dec1f947238ef2)))))) (q (q (q (q (q (w 0x104e3be841287e7 0x13a221bc77f086d 0x1e7427447278f36 0x1cbe3db856689d3) (w 0x186a2b3c7b50acd 0x1fe4336461b8fc6 0x1b4e40486d28cdb 0x1c9a36dc8090db5)) (q (w 0x1ffc01147279012 0x104e3ff84128047 0x186a274c7ff09d1 0x1ecc37e461b8ffe) (w 0x1c463d987108dfb 0x2a2023c7b3008d 0x1d6c38540a98f66 0x1d6e3fa87d48e17))) (q (q (w 0x1b9a371c7f50dc5 0x1fd42b346e78fea 0x1dc63fb87d08acf 0x1bba366c7f70d99) (w 0x1f9438b46ef8fee 0x1c763f2871c8e2f 0xa3b0c7db0ec1 0x1f6c0f540038fb6)) (q (w 0x1bc63ed86f083d7 0x1eb23b9c7af0f05 0x1ebc36a47778f5e 0x1c8e3d787228dab) (w 0x1d22381c74f0e05 0xfec00847498e9e 0xdee1bd801087f7 0x421bbc3770021)))) (q (q (q (w 0x2474008474f910a 0xdb61b680108ef3 0x421bcc3790021 0xfdc008437d86fa) (w 0xffe1ff801087ef 0x423bdc8a10021 0x241c008477d9226 0x1e0e48580108eff)) (q (w 0x423cdc8ef0021 0x24a4008479d924a 0x1ebe48780108f5b 0x423d9c8d70021) (w 0x22f400847b5922e 0x1f4641380108f6f 0x1002008c8470021 0x24200400f801e))) (q (q (w 0x3600684008013 0x1cba200c639153d 0x66c2b3472f8336 0x1f5631b8ae68acf) (w 0x26623edc3f9133d 0x1404347e38caa 0x34004837a810f 0x11d404a85f30fcb)) (q (w 0x1fd42a187e48feb 0x11d423985c30bb2 0x18f4289849d0946 0x96c12c87388fcb) (w 0x3400789208feb 0xa4a3fbc9730012 0x323fcc3230216 0x1a623ffc5390a86))))) (q (q (q (q (w 0xc641404809842a 0xc6631786771542 0x2872413ca1904e9 0x28f433048478e1e) (w 0xacc15c88b6910b 0x22fc1d888c69143 0x1ad41198356917b 0x233a1abc66f14c2)) (q (w 0x235e33086c30572 0x12bc23783b30d9d 0x113c20948ef8956 0x1734281838300f2) (w 0x14bc29487228827 0x25941c2893a8a07 0x242e0d68282920f 0x2602487c63f04c6))) (q (q (w 0xc62489c6c30d82 0x11542b043198c3e 0x1b6a48ec543122f 0x5e236dc25b026a) (w 0x5e40478177162e 0x95c4ed89aa811f 0x9fa492c3230556 0x2c541328929805e)) (q (w 0x11ac2348a629333 0x28f6066848a933f 0x122a54fcaa907bd 0x2b9e0988aa9955e) (w 0x28944f18a4904e9 0x18dc2668664962b 0x19bc35a44cd8c9a 0xbc10881b8962f)))) (q (q (q (w 0x1a64317827f0502 0x26641404b318d36 0x3dc3674b7184ca 0x2dd631684c296e7) (w 0x2dde2f385250d61 0x29b239cc25d0e71 0x152e338854b08ee 0x43e08780030de5)) (q (w 0x3dc12fc25f0525 0x29b63298b168de7 0x2de6475834710c1 0x2de419f834110f1) (w 0x30407a812a96f3 0x2df630c829296f7 0x1bd44f18991090a 0x2dfe07e812b0dee))) (q (q (w 0xdb25c0c6730d31 0x26325c1c0e101d2 0x14744f84b85877e 0x2e26074849c970f) (w 0x1e6a5c5c0bd0da9 0x2e36004800d001e 0x25ec004800d0f59 0x2dce0808b72971f)) (q (w 0xa4a5c8c11d0f59 0x2ec24f4b9381fa 0x2c1e08e8b06972b 0x2e5e1b9836f0905) (w 0x174a5ccc5db13e5 0x10243e7c6e70f9e 0x1f3a204c5bb03fa 0x1b9c3c047cf8b76)))))))) (q (q (q (q (q (q (q (w 0xe3c36b87628f03 0xa021c7c36f003e 0xd4c58b4b9b84c6 0xdac1818b6a973b) (w 0x4543ce4b9f8682 0xe2c3dd4ba1823a 0x10c2c44ba38b9a 0x87c10e8b4c974b)) (q (w 0x87e3df87ee843b 0x1fbe2b286610ae6 0x1214245838b133d 0x10cc2c24ba7972e) (w 0x18fc1838b9a9753 0x2e960208ba49757 0x4bc5d6c6ff0fe5 0x15942b84baf8cc2))) (q (q (w 0x18fc1838a929763 0x2ed61a0836a9767 0x1a625dbc40f0f9d 0x15c25dcc2850c5e) (w 0x18fc5dc440f881e 0x2eee2f786b69773 0x2e925dec6451291 0xcc1bb4bbf8aca)) (q (w 0x2f0e0ea82a89783 0x1df25e2c5db0371 0x2f1e004800f001a 0x27b623884cb13d9) (w 0xa9a5dec63f1779 0x3a43ce4bc98cb6 0x2f363b787f09797 0x2f3e1548055098d)))) (q (q (q (w 0x15da5c6c8fd1719 0x16fc2b84bd1833a 0x17cc5304bd38b76 0x18fc1888b9897ab) (w 0x2f5e00783789733 0xd045cf824d16d5 0x343d74b9f8caa 0x2f664a9800f0012)) (q (w 0x13025edc33d06d5 0x130a5eec65b160e 0x2f7e32d83c3023a 0x19bc5cc870f0d69) (w 0x2f8e234848297c3 0x2daa5f2c6730d39 0x1db41ef4be78676 0xcec5ab4be98df6))) (q (q (w 0xf6a5abc24d048a 0x106c1d24beb8712 0x3845f6c49d093e 0x19cc34b4bef800e) (w 0x29841198b6c97e3 0x6e25f9cb9914da 0x2fd631c8a930802 0x7dc53385db0d2d)) (q (w 0x12f4029811e97ef 0xdfc1ed4bf98982 0x2f060068bc097f7 0x1f325fec0090749) (w 0xd545b54bff8e86 0xa5a600c30f05fa 0x2e3a4c9c12f1326 0x264a5c7c97b001e))))) (q (q (q (q (w 0x2782601c32301fa 0x9140fb4c058236 0x2e6419d424d849a 0x5b60b680ec980f) (w 0x302607983a9098d 0x2f9a605c9870ae1 0xf0c5eb4c0d8a9e 0x3841bc4bd7877e)) (q (w 0x15a62e38568981f 0xa02608c0e1093d 0x1241f249299252 0x30562f38b4c9827) (w 0x305e1e1811d097d 0x301260cc47906f5 0x14744d64c0584c6 0xd543594c1b8bb2))) (q (q (w 0x2d545fa4c1d8bea 0x39c17e8280983f 0x1a5c1088b6e9843 0x18e43378b55183e) (w 0x307e2138bd896df 0x9fa611c0fd10d9 0x18a434b8929178a 0x3345784bc58c4a)) (q (w 0x309e1d68ba8984b 0x30a61c185cd0ae1 0x30ae07e83230525 0xa52616c41d0749) (w 0x1b545b98c2f8382 0x1612618c7290e4a 0x17b2216c42d0852 0xf5c4824c338fae)))) (q (q (q (w 0xa8261ac37106de 0x152425e4c37838e 0x30ee10181a49873 0x30f61c680d10915) (w 0x16462c884410799 0x22a261fc0b302ad 0x18dc24f4c418b4a 0x311635e88b49887)) (q (w 0x22ca623c6551581 0x1b0445a4c498d86 0x31362aa86989897 0x22aa627c5d50d29) (w 0x18543c44c518b36 0x184c34646118c22 0x1f043c684888f13 0x184434685710c26))) (q (q (w 0x19442f78b568913 0x184e35e88b28c23 0x1622629c38507b5 0x12a42578615051a) (w 0x1992146c98f0f8a 0x18144f94c558c4e 0x2b042fa8b5f06d6 0x8bc2ca81d698af)) (q (w 0x10fc1e6459580aa 0x1d741c84c598982 0x2a840dc4c5b8d92 0xc1c3094c5d8506) (w 0x31864c7898498bf 0x261c24382710ae9 0x8cc51b427193c6 0x318e23884c2946f)))))) (q (q (q (q (q (w 0x28f2632cc0718ad 0xec42574a3d870a 0x17ec5b28b3698cf 0x1440eb4b6583aa) (w 0xc3428f89c098d3 0x2ac028877a98d7 0x1f3a636c2a30542 0x27642c247cf8406)) (q (w 0x1c5c3ba4c6f895e 0x31ce4ec858898e3 0x2a0a63ac4710931 0x1c3c35b86b5146e) (w 0x15941c28a3098ef 0x24a46368b9a98f3 0x2c246224c6d84c6 0x226c31f88b30c3e))) (q (q (w 0x31ee31c88b1056a 0x14942988b9f1169 0x31ec45380ff161a 0x20f442e8501019a) (w 0x18fc459818f0316 0xad444d8645114a 0x2c3263dc6391162 0x12744528501019a)) (q (w 0x229c090862d0156 0x14942aa853f0d66 0x3cc51b81d30316 0x2d3c32a8b3718ee) (w 0x20f41818c7b164e 0x98c18388b3060a 0x2a5c15a889b067a 0x132450d41d3915e)))) (q (q (q (w 0x74c62f88b49437 0x2c9e566885c83a7 0x2b7e4c787c515bd 0x1841c480c90045) (w 0x27fc36b81a100f6 0x4dc21a83f30382 0x16145a981350272 0x1f240bb81791852)) (q (w 0x1e4c3ca8713130e 0x2b3429883330f32 0x22a40c5856510ba 0x16bc45183b10b4a) (w 0x22d444d88ab020a 0x2bdc5258a070c96 0x22b444f887b09ae 0x2a5c10d8305107a))) (q (q (w 0x229c18388b3115e 0x31ec0e988b11402 0x22ac0c58b2680f7 0x263c2d7859b1146) (w 0x140423384850f0a 0x68650088a7019a 0x3cc0828b4f1135 0x207445180630252)) (q (w 0x22d4525819109b6 0x12143c786ff0342 0x229428080cd08ce 0x22c450088a700f6) (w 0xc1c41e88b303a6 0x1ada03dcc7b060a 0xd141b585570456 0x18bc5758a828343))))) (q (q (q (q (w 0x192430486b083a7 0x1ec52581a103a6 0x33457a41a198f6 0x63c44d883d020a) (w 0x31b20e9c36b0682 0x68221ac3410caa 0x207403181d30aae 0xad44588a4b0322)) (q (w 0x31ec03d84351136 0x68463288b28343 0x136c4518649115e 0x22c450088a71496) (w 0x1ec21a889b056a 0x135c45241a198f6 0xad44588a4b0342 0x1ec63d84351136))) (q (q (w 0x18c06681288343 0x6440c7881d107a 0x1bd42988c6083a7 0x74e0c581d310ba) (w 0x229c26d88a3020a 0x68445a8c7b1402 0x182607f81d2886b 0x193c636833f10ba)) (q (w 0x229c45184351136 0x1ec63d8a0109b6 0x2d2221ac1a1116a 0x1a6c31286730422) (w 0x3112325ca930d32 0x192c45989ff8342 0x22c415a889b0ab6 0x22bc63d807b086a)))) (q (q (q (w 0x3fc2988b0c8c97 0x192a57ac8a715d7 0x24a40c780ed0156 0xad444d8b9b04c6) (w 0x31ec45284351162 0x14dc16b443580f6 0x2c1415284c103ae 0x140457a800b0cb6)) (q (w 0xb5e45a88af0cfa 0x13d42aa84c115e9 0xb5c459869b178a 0x20f407680ab0162) (w 0x21740d98211031e 0xcf419f833703ee 0x98c4948a93115e 0x1ec63d8b9b0176))) (q (q (w 0x68445a8435114a 0x89e11381d68163 0x2c05582d7853e 0xdac32c818f01da) (w 0x2e6c49480b118da 0x2c603d8c7b04c6 0x74c21ac5af1145 0x229c0d088b5020a)) (q (w 0xad445888a51402 0x2c663d80b11136 0x9fc10485a50371 0x31ec57b86291252) (w 0x7b41ad41d38162 0x9fc2d289990372 0x2bdc31489290502 0x82644d82b51162))))))) (q (q (q (q (q (q (w 0x1a6a325c4d7140d 0x22c430989998a26 0xcdc0fb82110c96 0x22bc1048a93067a) (w 0x68445a807b18f6 0xdaa0d0c18b0162 0x74e03d81a103a6 0x22cc636851314a9)) (q (w 0x22c415a89ff1136 0x1ec63d81a103a6 0x1824453407b8162 0x27bc26d84d11146) (w 0x22c43278af7114a 0x21741a088b50576 0x2264156889b067e 0x17ac62840b180f6))) (q (q (w 0x1a342088139026e 0x200c0b181610d5a 0x1e143c6870b100e 0x14041778a3d0f1e) (w 0x19a4069889f10f6 0x74e0c7883c8343 0x193c57b88a50342 0x22d418e82bb1162)) (q (w 0x7e419f885d0682 0xcf4457833703ee 0x1ec44c82ad1136 0x226415d88b1086a) (w 0xaec4588c4100f6 0x22ca0d0c07b1132 0x2c72058c1a10162 0xfd41fe8455031e)))) (q (q (q (w 0x4742d7859b079a 0x27bc31084c1097a 0x14c445384d11402 0x193c57b80b10a4a) (w 0xd0445a82bb1162 0xab444d833f10ba 0x121a058c07b1132 0x2c0440041a19646)) (q (w 0x166c0eb81ed03e6 0x188c15182a100a2 0xab444d864f0cca 0x1ec44c82bb1162) (w 0x12b2058c67d0162 0x1e4c092c3db024a 0x15941d882710ed6 0x166c45488ab070a))) (q (q (w 0x119c26d88a30b4a 0x2bdc45284d1114e 0x22c4156889b0c9e 0x82603d88990576) (w 0x1e2c4c7876d0249 0x49623384870f0a 0x27ba058c2090161 0x193c05888b30412)) (q (w 0xaec15688b11136 0x2b6203dc07b1132 0x2ec0918a69033a 0xec42338385024a) (w 0x4961878a648163 0x136c45180b11881 0x193c3328af7114a 0x2af431c8a01114e))))) (q (q (q (q (w 0xaf445882b71132 0x22c4628807b113a 0x1ee03d889d057a 0x121a058c11d18c5) (w 0x6fc39c42098dd6 0x9c614b82930de6 0x14f419fc4530ac1 0x138427284848c13)) (q (w 0x65c0cc82908c97 0x1ce608284ac8523 0x118c1ec80631049 0xf661b783710896) (w 0x200e1b58bdb1669 0x12724f7c9910fcd 0x1a6449149ff8c6e 0x1264018849c94ab))) (q (q (w 0x4aa55ec63714cb 0x5ec08f4af59552 0x193427684c10166 0x16bc2c84b0189de) (w 0x13445804b1d8d62 0x2c8e37f812a9603 0x1272593c0cb0255 0x2cd631c84d71706)) (q (w 0xc1412a8c2b11d9 0xdb40d689830506 0x21140a0814310ca 0x23b20a1c12b019a) (w 0x20940a182b10322 0x242431c8063113e 0x50e27784eb166a 0x2d261b7837107b5)))) (q (q (q (w 0x2d240a180bb090d 0x13bc1b78b351212 0x1bfc3a1810509d6 0x1db43c989e30f32) (w 0xdc41b987390f2a 0x242426b89fe8287 0xab409580bb01a6 0x1e6437f81431176)) (q (w 0xdcc1b889050e72 0x243408284eb09de 0x50c2da889e8287 0x27fe2d8889e8287) (w 0x50e580814311a9 0x2c061b983710e71 0x1ada516ca2d04e9 0x63c4224b358bea))) (q (q (w 0x311624380cd1693 0x31461b783730f0a 0xc741a38b7f10c9 0x140449386530d6a) (w 0x317e06682b50d7a 0x211462f8a151245 0x13ac27684f1031e 0x31444c78b01121a)) (q (w 0x31863f3866098a3 0x31b639c8c65931e 0x127463dc4c9121a 0x31444848b830c8a) (w 0x13ac277837306e2 0x2cc08f4c51856a 0x13bc26489b10316 0xdcc1b88c6c98fb)))))) (q (q (q (q (q (w 0x235463e890d056a 0x50c48f86bd124e 0x1f84340898a98db 0x121c3c787850dc2) (w 0xdcc636890901a6 0x22ec12b837506de 0x50c48f88d518a2 0x117c267856098db)) (q (w 0x31fe3f4866098fb 0x34c4424c8193c6 0xad41b783731907 0x2b401880ea990b) (w 0x13ac277849d0932 0x132439c890c990f 0x1cc44c78c871913 0xc3442280cb04ea))) (q (q (w 0x242431e869905ba 0xdc46368923190a 0xad427584f106e6 0x235462888bb04ae) (w 0x126a628c143123e 0x1272636c0e50736 0x2112643c4c10c3a 0xb7418682750196)) (q (w 0x2112645c9230d32 0x39412b827505ca 0x2b45c1836d1176 0x24425c1c2b30176) (w 0xdbc2e585d50ae2 0x87c2b84c8d86ea 0xacc1ba836f0cc2 0x1a542e585d51222)))) (q (q (q (w 0x248c647c4eb09e2 0x324e64288d49923 0x22ea64ac45f1209 0x18f431f89091926) (w 0x247c46a89231922 0x324662888ed0286 0x26ca649c6c3123d 0x32424d9c37306e2)) (q (w 0x247c62888ed0d86 0x2cd45fb41438286 0x9f2628c66f1236 0x17bc3584c91835e) (w 0x1b0c4914c978ca2 0x326e36089269933 0x324c4914c9d9362 0x249c3f289229927))) (q (q (w 0x32862a186b6993f 0x3c16a8ca38be6 0x146c28b815102a6 0x26cc4e18b96994b) (w 0x3c004836c9367 0x227a654c455194f 0x36413a4cab835a 0xb441828154995b)) (q (w 0x198410f8574995f 0x32ce186869a9963 0x227a654c45b1951 0xc1c13e4cb59922) (w 0x32ae655836c996f 0x18fc65580b50501 0xe6424f4cb9860e 0x32de65c8cb69977))))) (q (q (q (q (w 0x62c0c782d102a5 0x140457a4cb98502 0x219442280fd019a 0x1914484818b031e) (w 0xad41b780b51972 0x248c46a81431956 0x16cc44f4cab996e 0x6f45a88914996f)) (q (w 0x15c12881e50b3e 0x1f143b783db113e 0xdc433087e70fe2 0x241248ac91106de) (w 0x245615a8915196e 0x32ac48a8caf1969 0xa0a65ac8d50286 0x24543218cb5016a))) (q (q (w 0x2452655c8d51956 0x55416c89290c86 0xdb4657802f01c6 0x23540a18cab015a) (w 0x1af41848926922b 0x3bc16a863d1246 0x1874056815502a2 0x1efc2b84cab8c3e)) (q (w 0x121c34d878b0b96 0x5a407289090c8e 0xdd41b783731956 0x59c05d89110cbe) (w 0x1a0452a46479956 0x1b843f082750cce 0x2424243878f0f0a 0xdcc0b3816901ca)))) (q (q (q (w 0x59e05d837506de 0x5a62f985510d6d 0x59c2a8c18b02a1 0x2b445d8257056a) (w 0x2b41b688d50c8e 0x31ea0b3c9150286 0x191e15a837306e2 0x18b43e186e11915)) (q (w 0x191c251849d191a 0x19f412b82b50a26 0x19fc2b84a558c7a 0x1cc439a87e10f7e) (w 0x295449182ef04ea 0xdcc0c788450196 0x95c15a837506de 0x244448a88bb11aa))) (q (q (w 0x320c484416782ce 0xad41b7837302ce 0x59e48a88bb11aa 0x18ec337830b0d2d) (w 0x1cd60c581528cff 0x14fc5f381ef031e 0x29560a1891b0ca6 0x24243f08785172d)) (q (w 0x1a5c4cc84f50cce 0x18ec1ba837313f6 0xc3439a4c838baa 0x1af44918c8305a2) (w 0x235412b8a55124e 0x50c0b389151176 0x19fe2f0867e8e6b 0x1a0413a80cb1691))))))))) (q (q (q (q (q (q (q (q (w 0x32c63588448d03 0x95c4c582751212 0x1a6428d884494ab 0x1cac52a82dd05d6) (w 0x1a04491866d0c76 0xb2c11086a3124e 0x1b8430d82930cce 0x4143cc87930e86)) (q (w 0x1cd44868ab30e72 0x2464441837306e2 0x95c15a83f106ea 0x59c48a88bb11aa) (w 0xf661ec8c9482cf 0xfc60b38c9911d9 0x1b04493866f149d 0xb444e0468191da))) (q (q (w 0x3142351c153194a 0x51c2a38bf706aa 0x1b04493866f0d46 0x50c340863f1236) (w 0x51e1f8816711da 0x29cc31e8c890939 0x30ac4cb87411212 0x146c432832301fa)) (q (w 0x2b41b98371027e 0x288209fc257016e 0x243427a89090992 0x1e3439c8161090e) (w 0x1cc439b898f0dbe 0x211417280cb04ea 0xdbc1b98371027e 0x95c05b80ad0266)))) (q (q (q (w 0x4ce31e8b5c816f 0xad40a380b71175 0xfc40b388ed11aa 0x4fe3238a64816f) (w 0x2e0c3238c8d0945 0x1e643c986e1130e 0x4fc238890d0e72 0xdcc1b8863d0a26)) (q (w 0x176434a413f86da 0x55c0c38154828f 0x249c29f8a6d05aa 0x293c42244a38d82) (w 0x121c06980cd1176 0x243439c879313c6 0x1b04493866f0946 0x24241b7837306e2))) (q (q (w 0x23b446a8143027e 0x2de05b83f102ce 0xdd41b986670fc1 0x50e0c38156827f) (w 0x95c07e82ad0525 0x59e4ff891e82af 0x106c24f40b7816e 0x246c65443f1893a)) (q (w 0x42c25889aa8947 0x14fc432890d0646 0x14941b983710a8e 0x1a0619981568963) (w 0x1a8e25e80530981 0x3408c83c7097d 0x2c28d851702a2 0x1c4638887408dbf))))) (q (q (q (q (w 0xdbc1b980d3090d 0x220e29285608e6b 0xe9448ac41d0d29 0x17641d24a218c4a) (w 0x18c0974a558baa 0x2d261ec85609567 0x2e1a5c1c6411975 0x11c42658b878c7a)) (q (w 0x19cc278815497ef 0xb44647815498a3 0x18f42898c510d32 0x27fc48f80b70016) (w 0x62c0a74c8391aa 0x320c476869905a2 0x2c62885130c7a 0x274c5804c83816e))) (q (q (w 0x32261b78373019a 0x2422645c63b189d 0x21146418c899912 0x191c2b04c8391aa) (w 0x22ec39a84b11212 0x249c33783d9149e 0x278c15a851b0d82 0x1ce43ca876d0f26)) (q (w 0x23b21ecc37106e6 0x247c64183d9031e 0x542258c8d513fe 0x22ea641c4ed0a82) (w 0x242431f8c8d990a 0x53c16886990c7a 0x31460058c510316 0x3144275855b0dbd)))) (q (q (q (w 0x2c48d818f1906 0x1b0453689268dbf 0x320c0aa8c5185aa 0x320c62841558016) (w 0x314636f88ed0016 0x23b40aa84ef1939 0x31440a781190dbe 0x194c5f941558016)) (q (w 0x321449388bb17e7 0x55426489090d82 0x246c6418c51029e 0x55636f88ed0016) (w 0x249c3378a4f1919 0x13244848c518d82 0x24340aa86df11da 0x2dc4ff891f0962))) (q (q (w 0x18b43514c8391aa 0x18f44844c8f8c4a 0x59445d8699190a 0x320c647851b149e) (w 0x247c258890d02aa 0x55646a80b713fe 0x23b40aa853f1935 0x27fc48f80b70dbe)) (q (w 0x556258890d11aa 0x12c60bb87110525 0x324a36fc2570c35 0x9d2388c9ff02aa) (w 0x13ac4e64c8384ae 0x23b4005855109da 0x23b40c780b70e22 0x1db45a445518e22)))))) (q (q (q (q (q (w 0x2094031812f0df6 0x54427684eb0322 0x219407e818f120a 0xad400585510316) (w 0x247c05b871111da 0x2432275c8d513fe 0x13b626784d51912 0x13b44848c5f09b9)) (q (w 0x5442788c7b123e 0xdc42ab818f108a 0x247c15a892306e6 0x1c4447684eb0316) (w 0x2dc00589ff02aa 0xf6449140b791aa 0x556264890d0d86 0x24243618c511245))) (q (q (w 0x22120aac8d502aa 0x21143238909019a 0xad41b7837302aa 0xdcc622415591aa) (w 0x320463d890906de 0x235415a837306e2 0x128a0aac15511da 0x16a444f43d9801a)) (q (w 0x13ae29f85608947 0x1142276c2b50cc1 0xfb438c877300c6 0xf6c10181a507d2) (w 0x1dbc2ba8571186a 0x13b43f487f1130e 0x128c4888cb7120a 0xdd41b7800106e2)))) (q (q (q (w 0x329a000c26f11aa 0x17545f843e9801a 0x115448d83d887db 0xfa648d83e887b3) (w 0x290a251c2290c1d 0x18ec51d44ed8a6e 0x4646890889e3 0x18f4635455191aa)) (q (w 0x1b0c05d8c9e8c8f 0x1d0437e812b0d82 0x23b44328c2b01fa 0x95c0aa818f030e) (w 0x445d88d5055e 0x19d427947118aa2 0x1b2c13a47738a72 0x243416e80bb1602))) (q (q (w 0x19c4276869916ba 0x249c35e89230c7a 0x55405b84730ee6 0x22ec46a82af04ae) (w 0xe9205bc5510002 0x1a542ea841d196e 0x209409f8c60904b 0xabc12b8a650932)) (q (w 0x6f456d413f8c7a 0x111c1b28865046e 0x9142fb85610a8a 0x17645af83d907d2) (w 0x11c434a8699121a 0x23b431e813f0c5a 0xdc435e86c11246 0x4fe12b83731236))))) (q (q (q (q (w 0x42c3cc80cb1645 0x151c48688651602 0xfa422d85610a7e 0x2dc09f8927123a) (w 0x445d82af02aa 0x1c44422855111aa 0x55c06589da816f 0x1adc0c5831d10ca)) (q (w 0x23b449385430be6 0xfa436186bd05de 0x144c28385111246 0x23541578257016e) (w 0x21142a880011176 0x1a8c1bc40018e22 0x4fe3168694816f 0x105420c81558932))) (q (q (w 0x18d450043d98c7a 0x6000816687d3 0x19920b3c4770d45 0x9ca269c64d09a6) (w 0xc4c4fd455185ce 0x20961e684bc8e23 0x1302422c39918e9 0x2ccc256486588ee)) (q (w 0x22161b983710cc2 0x313a46ac65b0551 0x17b2482c63b0cde 0x18f424c49118446) (w 0x144c4d649db8a26 0x28ee0e782a493ff 0xa0a521c64f15ed 0x1ac256dc2630c86)))) (q (q (q (w 0x150c5ea4b018a7e 0x2d260de858c9667 0xa5256dc1af15b5 0x3c3c14bd5934e) (w 0x2fc64a2800d0012 0x12fc26083c91831 0x9044fb4c198cae 0x30d632c82a093ef)) (q (w 0xe9e0188495074d 0x22e224ac65713d9 0x3340698843143e 0x3116189884293db) (w 0x16142c482230385 0x7dc1808be4989f 0x31c06d86d697cb 0x142423b84ec98a3))) (q (q (w 0x311e3878c4689db 0xa4a62fc2bb0cc1 0x26440828c6b934e 0xb340fb4c75931e) (w 0x31ee34c8695042a 0x96016802503c9 0x3216017802703c9 0x21123fac7f504e9)) (q (w 0x11dc61c48458c82 0x14444f84c398ca6 0xa5402284ac93e3 0x1fcc3f38743131e) (w 0x6642a84c89821a 0x2eb43304551832a 0x2b62649c12b191b 0x27642574ad988ce))))))) (q (q (q (q (q (q (w 0x292a64ac3b116a6 0x16c443d4c9989b6 0x327619e8c369937 0x66c0cb83b10b11) (w 0x2c4074874e993f 0x196c3228bef093e 0x1914074890a994b 0x281608e8a049217)) (q (w 0x329e64d86bd1125 0x32a664d86c31125 0x654655c3850ae9 0x3346494caf8336) (w 0x77c54b836a996b 0xd0459b887b038e 0x329c44b8ca91102 0x200a0efc2631122))) (q (q (w 0xc1c5d981a903c2 0x21ec0ef88951122 0x326c330889283bf 0x11c42648ca483c3) (w 0xdfc444888b0752 0x15d46578b530b12 0x167c4468887111e 0x6540cb85a90b66)) (q (w 0x1f143f489870336 0xaf443d81e10fce 0x326c44981df1102 0x78635e889683bf) (w 0x224a401cbad0261 0x4825d6cc9b0d82 0x1d3a652c1cd0166 0x1d3e3ff800f0012)))) (q (q (q (w 0x2c5a65bc5d913e5 0xc7465cc6530a7e 0x65c52e8291112e 0x318252ec2b30332) (w 0x18c41414cbb9322 0x19844f78294997b 0x222a65fc199032e 0x65c52e8295020a)) (q (w 0xad465d82b50332 0x216a52ec1df10fe 0xad465f80fd0316 0x297444081df10fe) (w 0x32ee082829494bb 0x15d4444837f0fa9 0x261c539873908ce 0x2d4c1d887c70f96))) (q (q (w 0x221c446888f1116 0x16d42d585a11402 0x65c52e889310f6 0x77c43f819b032a) (w 0x132c5c147d58c7e 0x19445604a0188e2 0x41465f4a5d8bde 0x330600283a49707)) (q (w 0x2252661c4d11495 0x2202662c7d51952 0x21fa663ccc506d6 0x326c44981df1706) (w 0x22443298c0c9707 0x944663830303c2 0x1d0c148831d10f6 0x198407e87f310b6))))) (q (q (q (q (w 0x22043ea8895197e 0xad45c1888b198a 0x77c43f8c9b1126 0x21f415b855083bf) (w 0x63c44041e183be 0x9dc065883b03c2 0x289464d88930576 0x77c43e81950332)) (q (w 0x32c0c7883a83c3 0x77c15d887c8523 0x7860f087e90cc2 0x7860f08c9b1125) (w 0x6640cb82ad1975 0x32ba2a8c1df10fa 0xabc33047d5947e 0x2e0e5128c7e947f))) (q (q (w 0x77c43e82bb1576 0x1f5464f4c0d9126 0x16d4447888d110e 0x168643d85a10b56) (w 0x30323eac51b0d31 0x17d45af45a18b42 0x14e4448874e90f7 0x311c58b84450bb2)) (q (w 0x27044d682150e1e 0x144c31e88910caa 0x32c5638b268e9f 0x216c07f818f1076) (w 0x21f40ca81990316 0x216e5d6888103be 0x26442a8874f10fd 0x270416e82730e62)))) (q (q (q (w 0x18f40ca81990a26 0x78444a85a11112 0x216c44b81df10fa 0x21f464d88930576) (w 0x176c34d41e183be 0x18f42648b5c8aa3 0x2ec44485a188e2 0x6540cc82771576)) (q (w 0x224c15d81e11116 0x2e0c0ef887d1936 0x21f464d88930576 0xc34514474f83be) (w 0x1d3e3a7889490b7 0x329c3a748879952 0x21fc14889dc9113 0x6540cb831d0682))) (q (q (w 0x77c43e8c9b1126 0x1cc43e285868523 0x17bc177888f04e6 0x63c35b883b0bce) (w 0x6540cc81970a7e 0xaec0f0888b0336 0x77c43e8c9b1126 0x222444b874f0522)) (q (w 0x1cba0cac8871102 0xdd42b3419786ea 0x66e20d83a68333 0x21120efc63513e5) (w 0x190c09241e18996 0xa4620b83d8824b 0xfb21bac6490d69 0x196c05843a78c76)))))) (q (q (q (q (q (w 0xf663228b888163 0x1f6a1f6c65b1409 0x30c36d45678a1a 0xc6633783188187) (w 0x30aa36dc64517dd 0x133c304472f8562 0x1f6e32a8be08e9f 0x2f1241dc6451841)) (q (w 0x18fc59848458c3a 0x21fe32c8b6490fb 0x1ca440c65518ed 0x3c2038c071000a) (w 0x1b6a039c0ef000e 0x13f45d140ef88ea 0x1b6e1a8887e81e3 0x2e2a43fc1a91765))) (q (q (w 0x1c42443c1950192 0x3c5e047118a36 0xc4c3ef8a1e9113 0x147e31e851f01ce) (w 0x317c15d8b150fd1 0x317c15d88269117 0x22360d18276904f 0x50a447c19518b5)) (q (w 0x83c0dc816f000e 0x6e628d88428287 0x83e338850f143d 0x2d4a448c5690c65) (w 0x107434d47878f0e 0x26444c78bd49127 0x11bc07c84ac912b 0x19545ce48978762)))) (q (q (q (w 0x4ac4d0898493bb 0xcc2be83a49343 0xec42c2457d87e2 0x2f1a55dc565140b) (w 0x19543194ac792be 0xc4434d4b318cde 0x13542b04b5d8bb6 0xec0e14b6588be)) (q (w 0x3e41db8a629707 0x298e0ca89850952 0x1e9e37787a70a69 0x303a5c4c3b10959) (w 0x31944c24b8b81d2 0x2e8e1d284a0973b 0x19442cb85c515f5 0x194c29f84c695f7))) (q (q (w 0x2f0626489da975b 0x12fa5e2c3470611 0x12fa5e3c05100aa 0x12aa5eac049009a) (w 0xef25f0c0ff0a52 0x34436b8bef8ece 0x2dec097812b007a 0x1bfc4c78739032a)) (q (w 0x119c33087f30fce 0x1a7a606c2b501fe 0x3fc097469f84b2 0x1eee3dd87e8981f) (w 0x2bca594c1951651 0x6540464af3832a 0x2d060ca8b40811b 0x1b222f5c1950bd5))))) (q (q (q (q (w 0x65400146c9832a 0x1b360ca86cc8007 0x1b5a4cfc195133d 0x65436746d7832a) (w 0x1b560ca86d48d9f 0x23a394c1950e51 0x654395408f832a 0x1c960ca87248e57)) (q (w 0x7aa371c1950dc5 0x65447741eb832a 0x2e9e0ca8ba691df 0xe3a087c195021d) (w 0x6545b9438f832a 0x30860ca8c3096e7 0x1fd2138c19504e1 0x65462847f5832a))) (q (q (w 0x1b5439081c4832b 0x18bc0e382a49857 0x1a7634e8be50c4a 0x19cc15281c703ed) (w 0x1c625f2c6250c5e 0x1c740e14c318daa 0x4144d0471d8e4a 0x316e36b83f298a3)) (q (w 0x1f1414a86170b0d 0x1fcc3f3874318ef 0x196c08a84c09937 0x106c4494c9f88f2) (w 0x21ee43d8ac08837 0x212a449c62f14a5 0x329e0698a538196 0x12fa58fcb1f0ae1)))) (q (q (q (w 0x2682654cc19079a 0x7cc18b49a181fe 0x71c53c4caf83da 0x1aea53cc29f108e) (w 0xb946564cbb8e1e 0x32fe1c08c5a995b 0xf9251dc6591475 0x33161cd849b004e)) (q (w 0x331e32280e90941 0x95c15681050525 0x332e12888ae9993 0x1fa437089e31515) (w 0x1af44bb4a8b8fe6 0x172431f8696999b 0x1bfc0964ccf8b86 0x334e32486b299a3))) (q (q (w 0x31a61508c690545 0x2c9a14bc6ab052d 0x335e39b8cd58dfa 0x7d44bb8b0f199d) (w 0x333e082889483eb 0x12aa5f7c6d717dd 0x1b0c4bb4cd98212 0x337616e828499b7)) (q (w 0x337e01880ad06f1 0x101c270842b18b5 0x12a425683d7014a 0x119c1c284870906) (w 0x1dd2052c91b0b72 0x1ce2203c4f909fe 0x1d0c08285b996fa 0x246e3f3898f0fe6)))))))) (q (q (q (q (q (q (q (w 0x29925bec4711781 0x2f06289863d08e2 0x22ba670ca410981 0x1b044b94ce38b3e) (w 0x339e13182a099cb 0x33a60ff82050ae5 0x17142e486531601 0x2c0631182a08b93)) (q (w 0x2c82675c6a31049 0x22ba590c3b9021a 0x27fc66d4ced8b52 0x336e66588fd0b86) (w 0x1041ed805f0149 0xec45a983851712 0x16cc12989351062 0x1dbc66d894508ce))) (q (q (w 0x1fc44f1898f0f8a 0x22bc33087e90fce 0x338c4b485c912a6 0x23f415e8ced12be) (w 0x16c445740a59996 0x296052897319b7 0x33b608d8a41098d 0x33be30e862904fd)) (q (w 0x2944bd8cdb19c9 0xf32052cccb11fa 0x263c5c4405580aa 0x339636a87209997) (w 0x67413c4cf1989e 0xadc0698b1499e7 0x15c454d83d699eb 0x5be61f816e9537)))) (q (q (q (w 0x239261fc04f0799 0x19840de82b51676 0x1dbc3e287f116a6 0xec403183dd0ed2) (w 0x172423189531062 0x16a44af89350896 0x25cc67189690b66 0x170c2e2860f19b6)) (q (w 0xec44a948e5814a 0x20c403185c907ba 0x1dbc23189350896 0x23944658c5f0fe2) (w 0x170c2e2860f0b66 0x25cc6718969014a 0x33222e4c8af19b6 0x2df466648e5863a))) (q (q (w 0x7d259dc385128a 0x25cc2e4897b0d7a 0x2cec4af41f599b6 0x24d466d89730b52) (w 0x170c2e2860f08be 0x6d259dc37f014a 0x11c42bf849f005e 0x170c0f886410992)) (q (w 0x34c09841f18b8e 0x2cec2db81f1128a 0xf7c1d8837f12a6 0x1fc437f876f07ba) (w 0x232c15d8c5f0fe6 0x24d4418806303ea 0x338c4b4845f08c6 0x170c2e2860f0896))))) (q (q (q (q (w 0x23f42e4897b014a 0x4aa0f8ccdb12e6 0x2f341ee41f581ee 0x15d461d85708aff) (w 0x34c1c28b148b8f 0x232e38c81a48b93 0x23f61c284f717c5 0x1142087c25b021d)) (q (w 0x41462744518f02 0x129e2b28bbf094e 0x7c23c0c52d07e5 0x25ee66d89730d86) (w 0xec44a28b7d12a5 0xf7c1ee837f070a 0x112c231883100c6 0x257c33087f10ede))) (q (q (w 0x167c2d4893512d2 0x25dc457860f0b66 0x17140f882bd12f6 0x336c4b980a50b86) (w 0x7c6069888a814b 0x1b5a2e1c46f0d9d 0x1a6a2e2c0f90206 0xec565483185ba)) (q (w 0x22be082888b807a 0x4ea49ac0450dad 0x146c659413b8592 0x3960728ad08593) (w 0x161a4a2c1c11641 0x15c24a9c221044a 0x6740f244098812 0x151c4ee495f837a)))) (q (q (q (w 0x25ce07f8c9292d3 0x171436b83b90959 0xe442708be292ef 0x120a3b1c76307e6) (w 0x1f82207c38b081e 0x7a62e081e904c2 0x1dd453183b71751 0x119c00186cf03d2)) (q (w 0x1412001c7c5131e 0x14120f4c6f10f46 0x12a42e2864b0f4a 0xdbc3f3898f095a) (w 0x119c24284870816 0x2982130c7e913c6 0xfbc28246f18ca2 0x3e4081800287df))) (q (q (w 0xdbc3f384f91926 0x119c24284870816 0xe33087e913c6 0x25cc4bdc18710b9) (w 0x1594001883d13bb 0x278c2338487071a 0x9bc03d86610fd2 0x22ac2ce88a28007)) (q (w 0x119c24383850006 0x1ec33087e913c6 0x2b2e1a986b68007 0xef2568c5ef0a8e) (w 0xef63b383f311fa 0x146c3b3c9c11895 0xef247ec63f0626 0x23f462443bd8dae)))))) (q (q (q (q (q (w 0xc47ec0cd107a 0x1bfc47e899c8007 0x1ec00186610fe6 0x23f61838c448007) (w 0x21644208b4f1085 0x218c4b489029643 0xbc0764b3b91a6 0x1b9a5d4cbab1766)) (q (w 0x1414130879f085e 0x1214243840b0c96 0x9863f489e308ce 0x74a5e6c30710f9) (w 0x2f345f1c8b315c6 0x15ac233848509ea 0x1ec33087e913c6 0x74a61dc003113a))) (q (q (w 0xc44e8c3b019a 0x30ee0c2885c8007 0x213a622c71112c9 0x27444754cb3831e) (w 0x2e7c42c4ccd91d2 0xf544474cdb9082 0x40c0988ce38032 0xc5ce84a901f2)) (q (w 0x263c3f986ff113e 0x1214243840b0fce 0x19843f489e308ce 0x1ec4ee4cf780f6) (w 0x641ea867a93bb 0x33e6256812d085e 0x25a42e287811169 0x2bc409888b30032)))) (q (q (q (w 0x41444d89dd107a 0x217467b864b19f2 0x22b444f800312e6 0x1f9c4c787f30dfe) (w 0x119c24284870816 0x1ec33087e913c6 0x26143258cf88f03 0x119c24284870816)) (q (w 0x30ee07f8c3a93bb 0x1b0445a89691891 0x1b0c2824c499136 0x2274624885c99ef) (w 0x20f408280ff1876 0x228a61dc781019a 0x25ec60783d50b4e 0x1fcc37f80031152))) (q (q (w 0x12b43c080cd107a 0x19843f3898f1876 0x33da624c46700f6 0x22b444f86e70f3e) (w 0x22744c784ad085e 0xc4c3b34cf789c2 0x13d467b84fd1166 0x22a43218c490906)) (q (w 0x20f43f489e30006 0x30ec4c28781019a 0x1ec33087e7131e 0x20f40c7889d08ce) (w 0x2342001c781019a 0x9e23b3c85f13c2 0x25a446847818d16 0x30ee45b885f119e))))) (q (q (q (q (w 0x7ae17a81eb0e99 0x24006800f0f6d 0x223c1d583f285eb 0xdc408180f90b8a) (w 0xb8c0cf82788e9b 0x95417388269893 0x33de4b489e11166 0x2264069889d1896)) (q (w 0x2174082889b01e6 0xc03d8b9d01fe 0x33e62ea82c89897 0x3fc42e818b1895) (w 0x324a625c07b173a 0x3cc67b4cfb8b8a 0x10bc29684ad116a 0x267444d8cfb07e6))) (q (q (w 0x263c3f986ff071a 0x102c456889f0fce 0x192c2338485090e 0x19843f489e31896) (w 0x1ec44e897310ba 0x33f6001889901a6 0x33fe2e28019159d 0x33dc45a852d07e6)) (q (w 0x277407981051136 0x22744b9885d19fa 0x1f9c4c787f30dfe 0x121c20588ad113e) (w 0x312c3258467090a 0x1fa44f1889901a6 0x33de001807b0cc2 0x102c2968cfb07e5)))) (q (q (q (w 0x121c1c6864b090a 0x1fa44f1846701a6 0x2c5c5f1464b8cc2 0x192c45a86550682) (w 0x1fcc37f899d1136 0x226406988ad113e 0x1ec33087e913c6 0x33dc62585250006)) (q (w 0x312e0c5885c97c7 0x33dc5f189dd01fe 0x1f9c4c787f30dfe 0x226406988ad113e) (w 0x1ec33087e913c6 0x8945a640038006 0x234448288c4844b 0xeac62d4be3919e))) (q (q (w 0x287c4274cf7870e 0x2d2a67dc66f120a 0xcf40fb4b4b814a 0x33f605282a3066e) (w 0x1a6c5dc85cb17a1 0x13e427f8c5a97a3 0x293c42040d781ae 0x98c5234d018cde)) (q (w 0x291e361891311d2 0x2164622831317a1 0x17042df87e097a3 0x1b0435e8900988b) (w 0x25944b4886e9a07 0xeac1c84d0591be 0x1e7c3d186e70ec2 0x65a282c40b0a0a))))))) (q (q (q (q (q (q (w 0x65e1d583b10e46 0x19ec3ae83b70331 0x1a0c3f081970722 0xaa20cbc40b0a0a) (w 0xc3446941998caa 0x29462343919082 0x19ee052870e8a0b 0x2122387c51b109d)) (q (w 0xf9c1f7475d8a36 0x121c205888e87cf 0xb1c33643ef890a 0x2c8441f42c789c6) (w 0x23445d588ea8ec3 0x33cc3af479f9302 0x17544fd82dd0f47 0x2c8628d8852911f))) (q (q (w 0x311e1c083b319ed 0x33ce32a8341162d 0x1ad2054c1090151 0x25e267bc6550682) (w 0x2ccc17a4d078fb6 0x23445f185090a2e 0x341c47142f5814a 0x33cc45c4d07814a)) (q (w 0x35a684c8d1116e 0x17ec53040c5818a 0x42412f40d78ca2 0x97e052833a8213) (w 0x1f8a0fbc0a503ed 0x294043433b814a 0xce60528338810f 0xbf2180c0a50601)))) (q (q (q (w 0x29454b42fd814a 0xbe605282f88fc7 0x299a54bc0a516bd 0x2945b64a67814a) (w 0xd66052835896bf 0x29c25aac0a516a9 0x2944234a71814a 0x260528008908f)) (q (w 0x3a006c0a50019 0x2943ff400f814a 0x1f6e05287da8fff 0x2d5a5b6c0a517e5) (w 0x2945f34b57814a 0x2fce0528c0097cf 0x20ea5fec0a517f9 0x29462b483b814a))) (q (q (w 0x936052824c9803 0x301a5b7c0a516dd 0x2943084c07814a 0x2f5e0528bd68c23) (w 0x31ea440c0a51101 0x2944fb4c57814a 0x2226052888893ef 0x32ea34ec0a50d39)) (q (w 0x29443d4c7b814a 0x29e60528a7890f7 0x1eda052c0a517c9 0x45c14f47b78012) (w 0x32ee190872897cb 0x31ea179cce905e5 0x34244674c7b946e 0x316062848699d3))))) (q (q (q (q (w 0x3426004800f0f65 0x1954685c67b0d69 0x273a686c66f13aa 0x114c5c74d0f8626) (w 0x343da4d1188b2 0xfca689c009001e 0x2e5c060838b12ee 0x119c61e84850906)) (q (w 0x23845cf88f89a2b 0x34662fa87e29a2f 0x1f9c25681230cc1 0xd0c3e587c514e6) (w 0xe2c3d3842f0866 0x119c2428483172e 0x15c42e686c48247 0x12b41b887a70716))) (q (q (w 0x1ddc38f8815094e 0x159423385350f56 0x10bc21983428e3f 0x263c3e287bf0e3e) (w 0x48e09187850f16 0x30d238fcb791775 0x234c55f826306a6 0x1c7e68b871f10c6)) (q (w 0x20e2091c5250246 0x22023bbc18b031e 0x98c32a8bf31422 0x1ddc43188d31086) (w 0x21823d5c0bb019a 0x6f459b88158316 0x2de435b85e70b0e 0x1adc0de8c14957f)))) (q (q (q (w 0x234c32a83530542 0x1f8412a8abf10c6 0x1eac24287850f8a 0x139c38f856508ce) (w 0x240a091c5250246 0xc09188790316 0x21dc0c388568247 0x1ca414782248e3f)) (q (w 0xbcc34685cf04e2 0x1b2436a825d0e96 0x42b283b90c36 0x1ff44c381050512) (w 0xef4457812e844b 0x4137871f044a 0x1bfc3a181050512 0x1ce461e87c50fe6))) (q (q (w 0x30406687e7131e 0x278c241838b090a 0x119c15a86610fd2 0x218c0c38842844b) (w 0x1e9c2738224851f 0x120c39c838b085e 0x1fa43f389e3131e 0xa2400082b50cc2)) (q (w 0x2a4a091c4670246 0x33dc0d483030c3e 0x2082112c2631102 0x16cc46c80630322) (w 0x63c66d80cd1572 0xbce07f8467173e 0x345460643bd8006 0x1f9c4f1898f150e)))))) (q (q (q (q (q (w 0x26cc15a86610fd2 0x2a6413e44e788ce 0x23c23a5c0bb019a 0x345a3d5c9af0b66) (w 0x6a43a587ab0b3e 0x234c131888103da 0x149407f84e7077a 0x48c294852f0006)) (q (w 0x1d2e2d9893a877b 0x33455c883700c6 0x119c0c78cdb0322 0xef448180ff09ce) (w 0x1494091852f0a52 0x19dc4fb41238006 0x2a240c2885e877b 0x62c42f418581a6))) (q (q (w 0x278c3f48c5f0f57 0x48c2338185090a 0x34c2c98c5e830b 0x23424d9c8b90b27) (w 0x63c5444abf8b26 0x231c0de8b4c972f 0x18bc2f785e7166e 0x22dc1a08cf70d6e)) (q (w 0x278c3e287e918be 0x139c5cb84850f0a 0x2afc0c2852f0a52 0x149423381231366) (w 0x95c1578c888247 0x2eee55d88f8830b 0xdaa5f9c1850329 0x270c5c44c0d9a32)))) (q (q (q (w 0x30562cf88f89387 0xa0c181862917cd 0x213c0d786431922 0x2ec292818f019a) (w 0xc1442c4c3d8006 0x2ec4b280cd1922 0xc0918c3d19b7 0x62c1128860987b)) (q (w 0x1f8a179c2b505e6 0x16a44b24d15838e 0x278c3f4866105e6 0x14942338c3d090a) (w 0x1eda179c0030246 0x2e5a3dbc00f001a 0x16a44624c3d85e6 0x12144f187e918be))) (q (q (w 0x119c00182f3187a 0x1d0c4d542f38246 0x16a444e4c3d8fe6 0x48c1798d1791ee) (w 0x195433d8b6a8247 0x33dc6808b9685e7 0x1dda68cc0cd0cde 0x14a42734d1b819a)) (q (w 0x149468c8d1b0a5e 0xdfc0cd828689cf 0x15c03188d907ca 0x3fc2568ab90752) (w 0x62c2ae882110c2 0x3334183855b0322 0x15ac33e82b519d2 0x1e144c7866f19ee))))) (q (q (q (q (w 0x1fa4330878b0f7e 0x317c233848513c6 0x139c24289e30fd2 0x66e091852508ce) (w 0x334273c18f10b1 0x34760c588789a33 0x28c36788130d89 0xf402e818f1752)) (q (w 0x347407f8ab9095a 0xad44758191106e 0x278c4c787e90cc2 0x2afc68c84850f0a) (w 0x119c23e819b124e 0x32ca0cdc1230cfa 0x3345cb83071922 0x33bc58b48138176))) (q (q (w 0xc1c33f81af04be 0x317c15a8ce911be 0x12144f187e90cc2 0x119c3378cf71026) (w 0xc091867d0a4a 0xad463f467f8336 0x2ecc24288eb13c6 0x259455f81af19b6)) (q (w 0x119c001819b0cfe 0x301c507419b8246 0x3c3bd467f860e 0x146c4e048138012) (w 0x2a4c0d48880980f 0xad4469826316aa 0x12144f187e90cc2 0x18fc5278843019a)))) (q (q (q (w 0x227429284671366 0x48c0cd89030cde 0x66e60e8b5e8247 0x299c4d9c3551669) (w 0x66c314828116bf 0x66e31f866f1732 0x307631f8b551735 0x3246314826506ad)) (q (w 0x329266dc0d3116d 0x9a416d82a102f6 0x329632a8a7903ee 0x2fca68cc0d310bd) (w 0x2e946274bf388ce 0x1b5c01e84ac989f 0xaf406080ff181e 0x24d42564d1f88ce))) (q (q (w 0xc8c08587ed0212 0x1ae23f6c7a707e6 0x34862d489358b66 0x120a691c5a912c5) (w 0x19843f489e31a42 0x1b0c45988e90566 0x712690c12308ce 0xd340fb45838b06)) (q (w 0x347c1f94d2586aa 0xba441e4d278f4e 0x34ae36181229a53 0x71c3ce82fd1305) (w 0x278415081170222 0x34b6131865506a6 0x25b249ac9351165 0x25b2697c3b10b3e)))))))))) (w 0x291c51d81bd16a2 0x98c14484ad01e6 0x148f 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1491011),(1,92367097618517),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,702641815212294172),(17,126033025614159698469126149),(18,792726454290980997),(20,103366240837765),(35,129659876868988179732037639),(42,1035941177416278183),(56,109962438246537),(57,116560313417877),(61,1376313),(67,4422080338314117699579800034803847),(70,38365811920806453636391324482660539411576364630033),(71,389300641935232441916208542080267184160785),(74,140203706269907),(82,9335183005420361162902),(84,1062178850868946647605405974547),(88,7969961830873688367239),(91,609133602681357536394053042308),(97,124824616379946375282081811),(98,56494339986559451681841626718876704774),(107,1148557008704356527),(114,8449599696438547423365),(119,8412688192242479177875),(120,1878069770868924493),(132,11437373172956122243091),(135,1744450650321683476025132579864580),(145,311997463817096807981513351232),(146,1031424932129906845),(153,1139529467276443796),(157,10404369016175280226331),(159,1139544861982818515),(161,37887460549781589250162963966414004372),(163,1139548161054572749),(170,76473561164703738397106372),(171,1396149973036736543),(179,9076798003793396162695),(180,140201625632927),(182,995412075881840772),(183,4462669911486872341406305387446412),(194,113945723002602888676941831),(202,15089819494550180372486),(203,309052973786954584626116950843514064108943661542375428),(204,9408695262138332397718),(205,9408979010355534749844),(208,32644723813297375276466196),(210,1315079681447600132),(211,1315106069726666756),(216,99517413433477),(220,1139532214645030940),(225,1324087980348203014),(226,1324114368627269638),(233,12953387036),(239,1148557009912430780),(240,1031445275377049801),(244,307041169708493860410606764060),(245,307041168638452088749129302044),(248,544982288719904821),(250,1261038685680467987),(251,12483674284),(260,107606942218116409841975316),(263,139102919237789),(270,1612345298225864751),(271,3088741),(274,9408839382824302059689),(275,1035925232349929606),(294,12953534641),(303,140200686117036),(304,62642384582627016844557253975935713284),(312,421967749342159460831624699606972778987524),(318,103366241058964),(323,107603732844979539262873668),(326,124825391327875844882767927),(327,105557411479580),(328,1139529467276435661),(331,767561211847313592031891472406),(335,104465886920854),(339,1107989974220185750),(355,15053110685878018875453),(356,139104060186781),(363,69520245214845237038596230),(376,1144014369299832886),(377,140202632208556),(378,76473634699426770881118260),(380,106115557081245),(382,103915996954781),(384,139100905914525),(388,1148555360443285663),(396,9408969986663605567636),(412,106115691282591),(413,77078356115904377541337238),(415,999920078052516041),(417,1612349146651205702),(427,631425893670432554441829171358),(428,628947897897755379059177734292),(438,80273342496835),(442,1148555360644874430),(443,108311694327940),(444,109411205955716),(445,116008275722372),(446,124804368744580),(455,25390246441303524251942918),(456,9334903781686459678748),(465,1026937276964864197),(466,1026932878649892996),(467,139103590383803),(477,12027664488512367419398),(478,1148555906642223273),(485,963883583378350214),(486,1035941177416278150),(487,1035945575462789254),(488,1035945575865442438),(492,8117540287063797440645),(499,1567320846287626268),(500,16980582615),(502,968374537145360519),(503,56494218272293882079899336603882012676),(504,9002984002601856114836),(505,15053020595190753755202),(507,112709740839044),(509,113809252466820),(511,120406322233476),(512,1121499673590669445),(515,119687567270473414545522717),(516,59153161081313119090358125309091921969),(519,107606942186589563183054925),(521,126035128835749417312296977),(525,139101979844796),(534,1612345298024800335),(538,16711483464),(539,130568047225458517709733902),(552,32039854998555396720312336),(580,7707625167042179892444456842395668),(586,1040449725718405270),(589,990910679573102740),(593,1071986467646464175),(595,108209708004950945684971543),(600,232751467802138580158089740310),(607,999917878962077846),(610,118211393167510),(614,16711868629),(617,136905573982409),(627,139650929770524),(628,126035018123768025208995866),(629,1148538865755807952),(630,139102919516314),(632,139105000005820),(641,122407650373614628820762655),(642,1148557009173799084),(655,139102516584605),(677,1139531116677685405),(680,139102986404013),(691,1139531116745236680),(692,15436906723),(702,604180029024783605412608123028),(703,1697901044883308552),(705,10847131410740076142598),(712,131405062922374),(713,544986138151632949),(714,131404995559591),(720,139102651064468),(732,846844681832268996680037621782),(737,14647106653327127003140),(738,1842020080779714564),(739,107605171299158485925003268),(740,126034243319974085320441909),(744,1639370194458083372),(745,1639378441399271468),(754,1135037413527748780),(757,314470321470415540720478142508),(758,1648386740299874350),(767,1144045712428351662),(772,990910679707410633),(776,140203236270257),(777,138549740429433),(781,1878068121400131634),(803,1148557007496159389),(805,21103948867121398545188356270701609013),(822,15053110685878018850874),(828,74357940935341590908985522),(829,140200551833772),(831,1148557006153883817),(832,1396185707164639263),(840,1130533811484336284),(845,139104060407996),(846,42041784859015451887744660783618039958),(847,11363577188362719002677),(849,9076798002144061571207),(859,140203706269886),(860,9298185943824139460677),(868,1751936540138848260),(869,2810165),(870,1769950938648330244),(871,1787965337157812228),(872,228702176837640),(873,124824173590529663033212935),(874,1823994134176776196),(875,1842008532686258180),(876,9924825742699498405954),(877,1148544911525994671),(878,1878051627853185044),(879,15385134050509878386741),(880,3547445),(881,1751958533056086060),(882,15237262836703147900950),(883,14352044320389790793794),(885,1603340847750471748),(887,14499618272979467206722),(888,1148557009174192350),(889,1396149973103861779),(892,3449113),(894,3514649),(895,3547417),(897,3350811),(898,3416349),(899,1148552611127369911),(900,139104663568468),(901,3547421),(903,1139536064882180124),(904,139103590326429),(905,3547423),(907,3252517),(910,32038674285319895036256262),(911,138546786844700),(913,14942340130748496445506),(914,1783483730447679532),(915,124826092304153396034289690),(916,1819512527466643500),(917,1842030525603495980),(919,1396151622304153631),(921,2531609),(922,186922681524277),(924,1540278906820018231),(925,10367340416192292995092),(929,3547447),(932,3350841),(933,139649319157832),(934,2150183033198975158103979327676420),(935,120960709157065),(940,3547457),(941,3187055),(942,1139532215181967388),(943,9335115476717939490980),(944,47153641555681391724101660),(945,555397317154975466006884425784626829082628),(947,55314997876959025681563678),(950,3481929),(951,3514697),(952,3219821),(953,1148538865957093530),(954,14610298737421724516418),(955,12952256540),(956,80273342496875),(957,92368775725188),(958,1026900988382969956),(959,900800198816596040),(960,762608847153466280123480440852),(961,954843394345042004),(963,12581143384562709635110),(964,14020088505352483135548),(966,3514709),(968,2924887),(971,255041945254946268964603609110),(973,864771401797632064),(974,1134987379439861884),(975,76773910655343426886090804),(977,51180409871725902642736388696281882644),(979,311992929939422357805041467422),(981,106114952101918),(982,1143994578694602878),(983,963850593599782998),(985,819735405523927094),(986,1035908187637710950),(987,981897982156111924),(989,13909331475868269846596),(990,3121509),(991,3481957),(994,3383655),(996,3481959),(999,37480722203628425615786021),(1000,657604719426961424),(1002,1139548161054310557),(1005,1148557008100057269),(1007,1130537659506532500),(1008,1860053722890649650),(1009,106115557138606),(1010,1148557007697649812),(1013,3449209),(1014,2096685880954920581944033635560668822988826811491118669828),(1015,4464598511229094789156),(1018,419245489656327940694835022079388746301444),(1019,1117012568181407864),(1020,93694961046367352297766943),(1022,3416445),(1023,140202699489415),(1024,106115489980583),(1025,207261700096008),(1027,3383679),(1028,9335178535360200933549),(1033,981897982156013702),(1034,106115086336030),(1042,4990042282019735149658621567631494),(1043,544968543817842708),(1048,139104060407869),(1053,959366238379032733),(1058,9335165015761937146024),(1059,1148518522240204950),(1069,139101979811997),(1074,9076798003793396162710),(1075,711649014467035166),(1085,9408979023550479843517),(1086,9335079442970970595496),(1087,9334921796642577686697),(1088,1148539963052540076),(1089,120960776274015),(1090,544983388164390934),(1091,1823994134915096582),(1092,981897982156251301),(1093,846844681832205942434681659399),(1094,93091014604860055328292869),(1095,762647537207484560066054889492),(1096,75566940623003356736667826),(1097,139104060407987),(1098,124825059254940277282226198),(1099,1540287703248609299),(1104,819754096348635193),(1111,103374594950220451957252103),(1118,8486403092793753395252),(1125,1819482839713095684),(1130,7932955736241568268438),(1131,1693492010436993089),(1138,1396220893684228149),(1143,983027757818548728225922727940),(1150,1139514621720789020),(1154,140204712960220),(1155,9371972920119111884869),(1157,959366238378991749),(1159,9334876759545986842757),(1160,1648386740299874343),(1161,139654889152577),(1162,9335178535359059960005),(1163,122060556402895),(1165,13909236883231651332151),(1166,140202498261199),(1168,1116972980930379896),(1170,26296534923593984560586772),(1172,1098981675319574661),(1178,1135032458745126981),(1186,13209409044479287418887),(1193,1612345298024652847),(1199,792726452276879397),(1204,140204712583327),(1209,544983387425988628),(1211,1012738319093439253098075930628),(1213,11275575326),(1217,846776247090651269),(1218,1540282755446382614),(1219,3416421),(1220,3468379737511642185736),(1221,1387155418501275701),(1222,9408812373322977894598),(1223,3383639),(1224,3383607),(1225,2287648496958237229064),(1226,2287648496959243862036),(1227,382840056878374934),(1228,139104060350652),(1229,30225580658762184805892100),(1230,1261055728178094100),(1231,262468981064678267941168398340),(1232,3468379745757979467796),(1233,1265563178176757782),(1234,28412966863747916444647441),(1235,1540282755446104086),(1236,11437260579666835972118),(1237,93694961032856553415680031),(1238,1148557009039884501),(1239,31133234447846165530722324),(1240,1148536666665402518),(1241,140202632143007),(1242,11363464596172608782365),(1243,1387154319325175837),(1244,1067452076055625780),(1245,134702322122872),(1246,1139546511787262172),(1247,138546787123230),(1248,1148557009576755388),(1249,12581143376865792696342),(1250,136350113136704),(1251,136347495432222),(1252,11400380605617169432624),(1253,8117324066447155822676),(1254,122060556402889),(1255,1148557007965880501),(1256,1148557007965921461),(1257,1544781406935744532),(1258,1148557007965823149),(1259,534844504167757660019835174942),(1260,2941271),(1261,1139529467276443844),(1262,465562775817001839479646700767040600457236),(1263,1148518521434792086),(1264,1148518522240098454),(1265,3416405),(1266,105559827742784),(1267,11363739315200122454036),(1268,968378385771675798),(1269,7084351434313211314199),(1270,76473782453559626918526997),(1271,3088695),(1272,9002984002601856114889),(1273,1148557009576886460),(1274,1148536115969572999),(1275,106115355779241),(1276,8117540287063462060180),(1277,139103590645948),(1278,139104663273524),(1279,140204713017557),(1280,1031442526463664276),(1281,9002983995448989761608),(1282,13208364209366475923529),(1283,136903694672053),(1284,1103491867922202676),(1285,1098981675319402643),(1286,1098995419684708499),(1287,106115624304809),(1288,846776247359185044),(1289,1139548159443902652),(1290,1139548159443738805),(1291,9076901584935490994326),(1292,3088693),(1293,1098999269787607188),(1294,1148522370866495638),(1295,1139548159443640477),(1296,626472320050801672095499067524),(1297,9335025395928627650708),(1298,3416373),(1299,139102986543292),(1300,139101979771037),(1301,180873421045768),(1302,12580949705037439189012),(1303,2924885),(1304,30528992889958886600376340),(1305,1139511323186667668),(1306,855784546259771542),(1307,1108016912255041711),(1308,139102986403949),(1309,1040432131183288470),(1310,12544240884268099248157),(1311,206716306645045),(1312,116010759012502),(1313,16711852215),(1314,1139532766012637389),(1315,32704912905742937149608801336921514610452421197889),(1316,1531270607113969684),(1317,140204444647640),(1318,140204712829116),(1319,139104999612573),(1320,1144045712428294318),(1321,954848888547090453),(1322,1139541011276013700),(1323,36572293687334791498874900),(1324,968374537145335958),(1325,9076770979996205965510),(1326,140204712976574),(1327,11363568181163262910484),(1328,1148557009711120606),(1329,3813571725788028250200155760373684982306095108),(1330,9003002018649834406021),(1331,139100905971886),(1332,1121496924677243028),(1333,1535771458297954312),(1334,1148557008100319422),(1335,11437260579666835972134),(1336,1148518522441531542),(1337,3514711),(1338,30528513198026485101936648),(1339,1139511323186667667),(1340,9408695262137929769110),(1341,1139511323186667653),(1342,76473634987712128990462130),(1343,8412616123095850721344),(1344,1400671166997774358),(1345,140204578291884),(1346,215426352397754669868924583958),(1347,12544240884268099321929),(1348,98966516178965),(1349,113944653082425120482689044),(1350,74357940935341591244529842),(1351,8412616116498780954676),(1352,8412616117598292582454),(1353,1098981675453816996),(1354,1387155418165714980),(1355,139101174472878),(1356,7084401004151520624668),(1357,32644723813294625893433412),(1358,900805693085909013),(1359,2951807851953479909384),(1360,1098977826827509908),(1361,11363577186163293044772),(1362,572003885611655199),(1363,92369580646423),(1364,1265562078530797588),(1365,25692699261640218597556232),(1366,92368641007625),(1367,2793753),(1368,3210116313280453992468),(1369,1261048031596429329),(1370,1148557005482770607),(1371,3394583760614619004948),(1372,3394583760612337287176),(1373,13208364209366677250121),(1374,9187469459386929922181),(1375,76773430940915567709298770),(1376,1148557009711120574),(1377,11437841544018766643222),(1378,819741999438938135),(1379,1026940575633997924),(1380,1261048031596412933),(1381,1148548761762848927),(1382,12618144960200697258015),(1383,1261038685546151941),(1384,140203236188319),(1385,75566940623001156706558099),(1386,1108007568553975958),(1387,3210116313280453992477),(1388,31133566489239492302766102),(1389,1031424932129874068),(1390,102768029566521018336034884),(1391,15237506057473788264470),(1392,819740899793092629),(1393,12544348967910376710164),(1394,1531292598621872157),(1395,3394583752918037594120),(1396,9335174023512826806453),(1397,4685887373722404511764),(1398,314467903028403915167793053704),(1399,153941627289608),(1400,12544348966810663755796),(1401,2150128559605231334346751075393563),(1402,3394583752918037610516),(1403,16712122581),(1404,117658348609669),(1405,77077544414117043620905126),(1406,116558702747783),(1407,16711868597),(1408,1108020211259728038),(1409,1108005919353659590),(1410,972895730301067411),(1411,9150553435095270719608),(1412,1148555358362935479),(1413,1108003719927611542),(1414,3468402264857574031380),(1415,869298644079460476),(1416,238045743972360),(1417,841868142865338988141386137620),(1418,126033652947595385855451156),(1419,1148557009710989502),(1420,1107994922022486151),(1421,103366240927781),(1422,77078245494001026708594822),(1423,32644723813290777401393160),(1424,139103052849180),(1425,238048025690132),(1426,85837127803408787481796628),(1427,1261038685546323990),(1428,389300641935207681905832873525591345864708),(1429,9372081014208897974367),(1430,1107986125593821207),(1431,124523971561235529494724644),(1432,77078356151936474907336882),(1433,140204713099471),(1434,140202632265903),(1435,1148524020133937318),(1436,9076798004892840640662),(1437,9334917261699016212510),(1438,1135023662853726292),(1439,103366241058837),(1440,3166850113202627131669033295454382120826470417),(1441,986407080079966358),(1442,1148536666665304214),(1443,1107986125795221654),(1444,13208620918393862373446),(1445,9335183005420965167254),(1446,1612349146651205670),(1447,1148524020133961878),(1448,1612345298226036774),(1449,13208332683068834390054),(1450,1148557005885464757),(1451,1148553160883183793),(1452,2924825),(1453,3394583752915755892744),(1454,139102986346669),(1455,9408979010356071800991),(1456,12544348966810663952413),(1457,1135011022027219100),(1458,122060556378313),(1459,12618036868861838114889),(1460,869295344537821334),(1461,1148553159809417388),(1462,9408979010357816631455),(1463,77078356174455570743861416),(1464,9003038032051945513128),(1465,1787965339640979460),(1466,9261373529272213880982),(1467,1148555360442638431),(1468,869299739899117598),(1469,1261054628666269715),(1470,139102651064516),(1471,27808430076882968555806740),(1472,1139544860908814523),(1473,1324087980348203017),(1474,9408812373322977894601),(1475,9335025395928628043977),(1476,12618036865013211799574),(1477,959376134184804486),(1478,981897982156210240),(1479,1144034165945630846),(1480,76774722469722402436710526),(1481,11437260579666835947551),(1482,9002984002601856040981),(1483,106114952372245),(1484,140204712566957),(1485,1098981675453816980),(1486,4464535452037144838166),(1487,1148539963723669685),(1488,9298127387684947132540),(1489,4949472510447701054496573549084804),(1490,1612345298024325127),(1491,6896281739058667973788143892611076),(1492,76472380379407893694480530),(1493,1139516820879220884),(1494,1148536116573946006),(1495,66524211757064),(1496,1603340847884836932),(1497,1139516820879220900),(1498,1148524020469522608),(1499,37480722217145821701881900),(1500,9335043396581295685780),(1501,886434588447005293799973396544),(1502,134702322122836),(1503,1612345298225651719),(1504,1139529467410686085),(1505,74357461157846294518423702),(1506,1148555360443310239),(1507,999917878961823879),(1508,968378385771700374),(1509,76170185763930494244798588),(1510,9335079442971306139816),(1511,4990022472863264925714901640593543),(1512,7221166768912627117355502586593308),(1513,195720251220036),(1514,999917878961578119),(1515,8043748802220925706372),(1516,981902380337037398),(1517,869298094457880751),(1518,614085362838499057492575682680),(1519,7969961829224622252167),(1520,1540281106178916383),(1521,8117378109642684268596),(1522,855784545655709831),(1523,1148553159809441964),(1524,1265555480655724552),(1525,12101519016052702380037),(1526,604183655912936430039030988932),(1527,252563344724350999821138575364),(1528,981901280825409620),(1529,8296438971256370539775313614118933),(1530,75264044833085625088704680),(1531,1139528917520589001),(1532,609133602681357536392912289938),(1533,1477288984572379144),(1534,8412697195593711812805),(1535,2941239),(1536,9408979023553902420158),(1537,2398328961400494612488),(1538,1148536114761867423),(1539,1148557009576493213),(1540,9076798001593969074199),(1541,1878060425020194884),(1542,9408915944018437120176),(1543,1261055728177897480),(1544,73752444949314404689027219),(1545,65289669010057028514799751),(1546,105564458500160),(1547,8191327264457543311495),(1548,8523395679932774531204),(1549,140204712829133),(1550,1148557005482795156),(1551,981902380201853007),(1552,3456759802610970293229149224924313600726810628),(1553,963857187447693335),(1554,1531292598487629853),(1555,13208332681420103868489),(1556,13134644785966536564809),(1557,30830043577577798159613956),(1558,1067478469435760772),(1559,93695551301644764265496583),(1560,1319590975911280644),(1561,1765480330611507246),(1562,1040435979809603750),(1563,9076653868811560542377),(1564,1148538315999994054),(1565,6641395388261832491038),(1566,113944468511401592092008479),(1567,1035941177416278159),(1568,16711483492),(1569,9187451443338951557268),(1570,227056332455986),(1571,2150158273491421285300415744196626),(1572,93091014645394101443600404),(1573,12953387038),(1574,1139548161054597308),(1575,108209708004949294739537943),(1576,3468379745757979664404),(1577,12101519022649973981192),(1578,136905573990611),(1579,9335178535359059845294),(1580,4990042280206309504225034221305990),(1581,262470492037476332790507159556),(1582,73752887527039391577047172),(1583,25233924149),(1584,27649843256),(1585,9076770979996407218326),(1586,23019331640),(1587,12618036868861838041110),(1588,74357424264358147099312296),(1589,846844682090599974905636642838),(1590,8117540287063193264261),(1591,33249260510085932839911446),(1592,10810269458237556883522),(1593,1544791303614152742),(1594,15237433991081979478071),(1595,1022632168259491838595453730838),(1596,31133566480230643780583444),(1597,631424986976067838521608888492),(1598,122060556394697),(1599,27918278712),(1600,22885113912),(1601,11363464596172743024660),(1602,792726454291046533),(1603,549711876332749477534313398420),(1604,113944468601473584639393799),(1605,139105000005852),(1606,18858582072),(1607,1130525566757953671),(1608,631425892784853725417055871134),(1609,66524211757076),(1610,31133566520765789206003734),(1611,140204511650014),(1612,140204444647625),(1613,113945317246276567453450262),(1614,9076667379610442653865),(1615,999917878961954963),(1616,140203706147006),(1617,17114456254),(1618,5172633483635360607152016054386857),(1619,116558701961237),(1620,549710667369995835210221011076),(1621,13134536697925339783204),(1622,93090424349583742737989661),(1623,864795044384989340),(1624,4464566983280709533732),(1625,125357278396444),(1626,544982287914344470),(1627,1148557009576632508),(1628,140204712845502),(1629,122105418783589787358388268),(1630,1098994319703179412),(1631,17614096571487847391846150224063021060),(1632,1026932878649892999),(1633,140204444647639),(1634,66498890031625530464845957),(1635,8117526774614708363397),(1636,1396163717401862197),(1637,15237474523479968129046),(1638,66498041341771702936240182),(1639,15237433991081576816678),(1640,1950089426453561352),(1641,1148555360645005502),(1642,1932075030024527894),(1643,1391643074740068374),(1644,12617996332616565317651),(1645,819754093932625941),(1646,9002826357370357186621),(1647,896324638145159302),(1648,74357129233564150579642518),(1649,247610980067397176060280905734),(1650,1328598175166021636),(1651,1107989974220185766),(1652,67102024384000181699788852),(1653,609136020754362200886062203080),(1654,74357129229051205103435935),(1655,135802303979684),(1656,7261357683376656222105742725922820),(1657,1148557008100139191),(1658,15384967400829850452021),(1659,1148555358832697527),(1660,139103590424733),(1661,9408979009256022638620),(1662,9076667379610442629270),(1663,1012719580152858342397105840151),(1664,9408978988365301334044),(1665,138551351042169),(1666,9335079391288017469470),(1667,9335052399928568274998),(1668,8043708269823003770934),(1669,9408965512753543831724),(1670,9408979010358152192181),(1671,1148557007965823133),(1672,1144034166146932862),(1673,1035947774888738918),(1674,7121294493398921978023),(1675,12885721152),(1676,810734800049782805),(1677,106108576579605),(1678,139650929770526),(1679,556758782458849428188895096625982515355652),(1680,5111617868380148732615220798349397),(1681,138549807513700),(1682,140200551743647),(1683,2096663432289938449837453979513468110619618778522302193668),(1684,756690507694350397),(1685,311998673296368286067478683733),(1686,631425589114503237266213937276),(1687,9297920189662199619655)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720930,get4 s2720930 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720930 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x34bc698c5b31271 0x1e144c787c5148e 0x119c2b589350906 0x348469588b30246) (w 0x24d669588b31a46 0x1fa44f180d30909 0x34ac49a88d7119e 0x299a49ac12308ce)) (q (w 0x2b0c1844a478436 0x21445f78651008a 0x293c2d988489587 0x33454380030cde) (w 0x19843f489e3090a 0x293a690c467057a 0x34ae1898d238fbe 0x2ec0668d2110b2))) (q (q (w 0x19843f489e3090a 0x18fc0918467057a 0x95430d4d21926a 0x1d8c4bb8ac29a5f) (w 0x1d8e08284670e72 0x1d8c1d8859910a1 0x14a4527884f1072 0x1ce433789e307d6)) (q (w 0x169c3ae43eb88ce 0xfac6238cfb0e1e 0x449a8d010e72 0x1f9c4c787f30e86) (w 0x121406080cd003e 0x19843f489e30906 0xfae2338123057a 0x1c840e28b891275)))) (q (q (q (w 0xa5436a83210b5a 0xa1412a8c890526 0x216408281af0626 0x431f88eb12ca) (w 0x1f9c4c787f30e86 0xfac21787388643 0x33406083211a02 0x121424180bb003e)) (q (w 0x1fa43f389e3131e 0x119c69082bd0cc2 0xc8600189350246 0x28cc550888110b1) (w 0x278c24280bb019a 0x98c15e86610fd2 0x48c29284670642 0x12b2190c9350c7e))) (q (q (w 0x14a43f643b38766 0x16cc54843eb8a5e 0x1c3e2d988688b5b 0x237a3aec5650ae9) (w 0x23123b1c89b0b52 0xe2c1f547ed81a6 0x24140c387ed1a32 0x336c55f8a890a36)) (q (w 0x1fcc3a18001126a 0x120c00f87e7131e 0x19843f489e3090a 0x119c09183211142) (w 0x1fb62f386b6803f 0x1a6a1d9c10d0765 0x324c544851b0602 0x19ec07f82bd0bb6))))) (q (q (q (q (w 0xd44144867d1876 0x19ec18085509913 0x278c2428a890a36 0x322415c86610fd2) (w 0x19542338b1706a2 0x48c49a8321003e 0x119c1908abf0a4a 0x48e5af89ce803f)) (q (w 0xc8643b8d2d10ad 0x319249ac18710c1 0x273e2338739056a 0x273c55fc9351081) (w 0x427087a7085e 0x349a5afc01f09fa 0x1f9c06886ff131e 0xaf433089730fe6))) (q (q (w 0x14bc000801f09c2 0x349e0c788d29a43 0x22bc36b4d2d9a42 0x26740978b7b01a2) (w 0x1bfc4c782b50216 0x19843f987e70e86 0xfcc6968d33856a 0x138427e80010a5e)) (q (w 0x34cc4204d2d803e 0x2d7c29783f31a5a 0x400f84e109fa 0x190c0d78cdc96bf) (w 0x103c11e896306c2 0x2fbc12a861704e2 0x22bc03183230ff2 0x6340978901106a)))) (q (q (q (w 0x4144e78467031e 0x1fcc37f87430eb2 0x263c3f4898713c6 0x1c7c15a86610fce) (w 0x121c05d80d10182 0x7a43f4840b13c6 0x273c15a842f0cc2 0x119c5af88e910ae)) (q (w 0xc000801f09c2 0x41415a8c92847b 0x23a438fc0cd04e3 0x8f600f823d0a02) (w 0x8f4292812310c1 0x287a5afc01f09ea 0x2fbe337801f09ea 0x1b3c4bb83b31585))) (q (q (w 0x263c24380d10182 0x1ec43d4874313c6 0x1fcc3f487e70816 0x10bc33081e90a6a) (w 0x20e44e78105056a 0x19f400f84e108ce 0x10bc4e743b38cde 0x2fbc1d984ff0f4e)) (q (w 0x400f84e116be 0x13fc69043b3847a 0x8f44e88d0111a6 0x33ea3d4c01f09ea) (w 0x27b43fc8617081e 0x1d0c4f18987090e 0x102c33087f30fd2 0x138423381e9056a)))))) (q (q (q (q (q (w 0x13d44e8866f0cfa 0x121a4f6c52f003e 0x34cc1f94ac3871a 0x14bc3d489ed09fe) (w 0x7c270823d0766 0x1b0c421423d8002 0x1ea6361879a8767 0x6a433d8c7b1949)) (q (w 0x98c5cd827d0c3e 0x19ec61b49ed8caa 0x98c1878a9916bf 0x92c0f24bef8caa) (w 0xa84024867b0352 0x3743cd81cd054a 0x12945f7898313da 0xbf263dc65504c6))) (q (q (w 0x98c4f6830f16be 0x31ec001430f8caa 0x8f4292801f0a02 0xaf44b949ed831e) (w 0xecc36189ec96bf 0x140411e8003044a 0x28421d9c525003e 0x27b61a8867b05fa)) (q (w 0xc3a508cd0d1165 0x8944808b5f0176 0x12940ac8d0f0642 0x18fc5aa89c0861f) (w 0x278263dc8570643 0xaf443b8c9301e6 0x98c112890116be 0xc3c63d80cd1a1a)))) (q (q (q (w 0x7c27a83b31422 0x1e9a11ec23d0a4a 0x138427e83f31a66 0xc3e4e7842f003e) (w 0x1cbc30b840f17c5 0x61c0c7885f1172 0x26740668a8903d2 0x10bc27084f508ce)) (q (w 0x1fcc37f8743139e 0x19843f4898713c6 0x7c45d830f056a 0x1b0c45c43b3847a) (w 0x273e2d988bc881f 0x1b5c37f8059025d 0xfcc06880c10fe6 0x3fc5af88d7057a))) (q (q (w 0x217c40f88b90a5e 0x22ec0c3818d031e 0x2d7c0688d1e9423 0x7c27083f30f4e) (w 0x19f42708a1097c7 0x7c280883f09fa 0x322435a4a11847a 0x22fa63dc6550cde)) (q (w 0x31ec6744c898b66 0xecc45b8a11119e 0x4aa11ec525047a 0x13843d383b381fe) (w 0x92c0fb4a1189fa 0x4ec0544c7b8486 0x121c01086cf0212 0x61412b8bf304ee))))) (q (q (q (q (w 0x1d0c3f88467055e 0x1fa44f187f30dc2 0x3fc593413b8e06 0x1ec40ca84868e07) (w 0x13843d385350816 0x1e9409d87a0832b 0x614270819507ce 0x4ee3f489e308ce)) (q (w 0x6560c3818f10c5 0x210c4f0862f19ed 0x3cc55f81951072 0x119c3f3898f095a) (w 0x13f43d3842f0a4a 0x8f462f801f09c2 0x1a240f843e78d86 0x8f400f83e706de))) (q (q (w 0x13f600c813087cf 0x1fa437f89e3090e 0x317c15d82610fe6 0x14d611e846701a6) (w 0x14d227ec4fd04c1 0x317c3f489e30e6a 0x9821f3c23d07ce 0x263c4ee8a111586)) (q (w 0x1f9c44286ff13c6 0xaec07f87f30fd2 0x7c23380d318be 0x9861f3852f047a) (w 0x19bc59d8cf71029 0x25a44b643e7937e 0x1adc0c985ef11c2 0x8ec04e8361063a)))) (q (q (q (w 0x57c10087f500fa 0x1b3c3768701027a 0x9e430b80210b0a 0xd741728cad0d3e) (w 0x12b408180f907ce 0x121c3d3842f0866 0x278c4c787c50e6a 0x1f9c3ac86e10e16)) (q (w 0x317c15d87f30fd2 0x564270852508ce 0x13fc280823d01b2 0x25ca29ac01f04c2) (w 0x36429a869f8576 0x2a0a130c23d04c2 0x418745358492 0x1f82187c2610512))) (q (q (w 0x1b34336871b0b06 0x121c06d80c717e6 0x12b419783290816 0x42c4d581e9052a) (w 0x1384187813b0a5e 0x119c0c282af003e 0x1d0c144800104ae 0x263c3f489e30fe6)) (q (w 0x8f41308a3f0fce 0x1f842b681a6818f 0x1b5c364866d0e2a 0xb7c0ae82eb0152) (w 0x279c13a84870042 0x278c06380d90a02 0x1fa43f387f10dc2 0x61412b80010fe6))))))) (q (q (q (q (q (q (w 0x9841448a3f055e 0x7c2708467047a 0x190c0d78a928153 0x7c28084e6818f) (w 0xd240fb40db8152 0xa7c092813b869e 0x162c1a181bd12ca 0x21e40798a3b12de)) (q (w 0x10bc219852f095a 0x1b0c481412584c6 0x36e05480db030b 0x2ea211ec59912dd) (w 0x2854052818f0156 0x11f4468879f10fe 0x23ac481898109ea 0x34c34f8d1c84c3))) (q (q (w 0x22d400f890304c2 0x121a130c0a901b6 0x49405d81e90816 0x138423381591466) (w 0x260449388b5003e 0x31a092c0a901b6 0x162c4b281c3148e 0x1b344b7871b094e)) (q (w 0x40c07c80191476 0x4c4217843301e6 0x3345f184871926 0x98c092885909fe) (w 0x36c4c088b508ce 0x278c3f986ff11d6 0x1f9c3e2898f0fd2 0x249c13082bd0cc2)))) (q (q (q (w 0x13f2092c01f0152 0x249c3f986ff01b6 0x119c06984870152 0xaf433087e913c6) (w 0x80404f807c8387 0x4f418e815f06c2 0x73c37687010552 0x644b786cf0cb2)) (q (w 0x96409882790b0a 0x32b417282550c2e 0x3cc08180f90386 0x2f8c2178433095a) (w 0x34c5af84870816 0x263c3e2812511a2 0x1bfc370870b13c6 0x1fcc3f487e70eb2))) (q (q (w 0x119c13082bd0cc2 0x249c45a801f09c2 0x234204fc0a911d6 0x120406680d317a2) (w 0x1bfc4c3899d0176 0xad433087f30fd2 0x36c4c0801f09ea 0x27aa00fc09f0152)) (q (w 0x924652409f969e 0x2a61a0836b0482 0x168c1c68a6311f1 0x36e478846713ca) (w 0x49608282b51739 0xd04128887b06d5 0x307445c413d8caa 0x1ac20afc90111a6))))) (q (q (q (q (w 0xf4421f81c38882 0x92633d8a788403 0x1b5c2b682c70fc1 0x31ec2fa860e84c3) (w 0x1a5c20b82ff14ce 0x18fc33785d90d2a 0x9d44468260858f 0x2a4a130c48704ee)) (q (w 0x3400842df8352 0x23da187c009001e 0x63c45c43499966 0xdac68a8b36885f) (w 0x98c421834104a2 0x63c2d98a7e887f 0x2ec693842f15b6 0x2b84066843e894f))) (q (q (w 0x2c3400184a71512 0x26143c989e30906 0x27a21fc467003e 0x10bc04fc0f304c6) (w 0x3fc40a44a79a4e 0x18bc18444e191a6 0x3fc1a0876710be 0x138432a809f1172)) (q (w 0x2cba21fc43f01e6 0x5640af8bef1636 0x120456d8349031e 0x57e69381590176) (w 0xc1405483bd06d5 0x16cc58943498682 0x2fbc27ec0c7077b 0x119c252815f0692)))) (q (q (q (w 0x10bc0018d2702b2 0x22dc2808ccc82bf 0xd2627a88d31082 0x1f8c054853506d5) (w 0x98c1a08b37038e 0x14041908900885f 0xc8627a842f1086 0x9241f280530401)) (q (w 0x2a5c18588bf0db6 0x15642ab805700c6 0x64409480a9103e 0x33a4467837f0cde) (w 0x2a2441f8ae3090e 0xd2432a83211172 0x263c37f89e302be 0x12944c287990f26))) (q (q (w 0x30ea054c00308ce 0x1d8404f850101fe 0x2a407984a709c2 0x7c092801f087e) (w 0x18fc5338698813f 0x57e15e8b9c8153 0x3fc43085470335 0x3fc43b419b91d2)) (q (w 0x98c4f08c1d0403 0x19820cdc0f30336 0x12144f187e9057a 0x1b0c0af819b0176) (w 0x57e00f809f08ce 0x66e42080ff1269 0x6406b8a6311c1 0x151c243813114ce)))))) (q (q (q (q (q (w 0x13fc27c80cd0d32 0x19bc680863f10c2 0x13d415e88e901fe 0x119c254804306e2) (w 0x27844ea820081af 0x263c06b82630492 0x1f9c07986ff13c6 0x19845ce87f30fd2)) (q (w 0x57c27a86c3057a 0x35e001809f003e 0x2e7407f86c31875 0x27c00f80d7057a) (w 0x35e33584e8813f 0x27e00f8125013d 0x48a0afc59912d9 0x311c06241238a8e))) (q (q (w 0x31627c84670756 0x9dc130802107dd 0x9ca100c487090a 0x2e72124c2e3033e) (w 0x349c42042618576 0x1a0c2b687e08643 0x28721a4c82704ee 0x3fc07989eb16f2)) (q (w 0xd2401081968757 0x65e1b8882704ee 0x65c12a83ab0641 0x1fcc3708b6109ee) (w 0x278c24384850fce 0x98415d86610fd2 0x27c0698467003e 0x151c3bb8862832f)))) (q (q (q (w 0x80213bc0ff07ce 0x3e41d580c504aa 0x119c242804306e2 0x9dc15d80d309c2) (w 0x1f9c37089e3032e 0xaec33087f30fd2 0x65e04f801f04c2 0x263c13bc7e718bd)) (q (w 0x7c23381970952 0x65e00f8125013e 0x2382190c0d3013d 0x23640108a630b3a) (w 0xb9427c80c504f2 0x1cd43f986e10336 0x1f9c4c784a90086 0x119c24384850816))) (q (q (w 0x3e433087e913c6 0x27820cdc2b9173a 0xd2639a820104aa 0xf4c1d8815f0d71) (w 0x119c24388770692 0x73c2c3887082bf 0x141415485e7037a 0x185c12a86550cf6)) (q (w 0x1f1415c82010bb6 0x166468242018e6a 0x8041d8838510e2 0x57c4b488390676) (w 0x1fcc37080f30006 0x263c25486c30086 0x121427a84870fce 0x19843f489e308ce))))) (q (q (q (q (w 0xae45ce80f901fe 0x27c0cb83210336 0xc7450e415f803e 0x1ca4032823b06c2) (w 0x1b3436a8c490dd2 0x9e4098802119c6 0xb94062825504b2 0x3e40cd815f195a)) (q (w 0xc8424284870816 0x1b8437f875901e6 0x1fa44f187350fe6 0x1f9c4c784a90086) (w 0xae45ce84670cc2 0x49400f809f032e 0x344094065803e 0x3160068d08813f))) (q (q (w 0x3e601082e31335 0x2f6c0afc33703ed 0xc1c128819786d6 0x2b9442c419b90fe) (w 0x29450a4201831e 0x2ea424280ab09ea 0x1e7c43f818f0176 0x1e4c4f182011302)) (q (w 0x23ac233847d130a 0x80646888b5024a 0x80411dc0ff1a39 0xaec11d8b9c8403) (w 0x194481801f0402 0x298a11dc6c30403 0x102c27c82e38032 0x33424384850262)))) (q (q (q (w 0x249c233818710b2 0x33451988588643 0x172c34e433b8176 0x25940ce81a90fde) (w 0x25bc18980c704fe 0xd2631f82631476 0x216427c82e30261 0x121427a840b0692)) (q (w 0x8ec4c0833b090e 0x23441318a3b12de 0x23ac49388b508ce 0x40c0798065024a) (w 0x1fcc37f801f173a 0x1f9c4c787e913c6 0x8ee10082bd0cc2 0xf4c1d8823d120d))) (q (q (w 0x3fc1908878847b 0x1fa44f187e7131e 0x40c33087f30dfe 0x19410082bd173a) (w 0x168c4b74103803e 0x121c11e893b0206 0x263c254823b01a6 0x19843f487e713c6)) (q (w 0x22d400f8467057a 0x28ea00fc20100ca 0x16cc45a406584c6 0x71611081c48207) (w 0x210a100c38707b5 0x8ee46989011466 0x30d211ec5cb0ae5 0xad44ce42e3839e)))))))) (q (q (q (q (q (q (q (w 0xcee35e801e8643 0x18fc47e8d231085 0x2ec68d8901019a 0xeae13888148693) (w 0xc821f3c9bf1756 0xc8633087f30dfe 0x2da416d81c703ed 0x31e438743ef8672)) (q (w 0x2941f7886f10e2 0x67405580ad00ca 0x2ecc43f8ba9018e 0x63c233847d04c6) (w 0xf9c4df83ab060e 0x14c419d83490757 0x1e6a1f3c01f0006 0xa7c08b83ef8222))) (q (q (w 0x2e6c53381c7069e 0x2c42217c63f121e 0x25dc36b879900b2 0xe2c1c683f30b8a) (w 0x19447c85651462 0x67407680a30156 0x31c549892911ee 0x14b4293846708fa)) (q (w 0x9c44698263003e 0x90c64240a391da 0xd3c14f80ab01da 0x208c0518a67038e) (w 0x18fc23e81870312 0x218c13888d3085e 0x2f92051c01f0a62 0x28c480438b839a)))) (q (q (q (w 0x14c4001834907ce 0x22e2051c33b003e 0x7c29880a30f56 0x215c5d588408147) (w 0x49405d80cd031e 0xa1a4c0a30676 0xeae1a4833b0756 0x18fc18387df1429)) (q (w 0xc1c4fd85ac87cf 0x18c698443f91d2 0x129e0c88129106a 0x19cc0fb89f717b5) (w 0x129c183887f142a 0x1bfc4f18487087e 0x2c343cc879309ea 0x119c1d580ff130a))) (q (q (w 0x28c1a4833b0006 0x8ea1a4c0a3024a 0x49405d80cd0d7a 0x1e6c05580a48477) (w 0x18fc13189290d32 0xa7c64283ee8757 0xeac53381c70486 0x13d45ae813b0716)) (q (w 0x7da1d5c42f161a 0x1e6c0e380ad05b6 0x4ec052838b053e 0x98c54989290352) (w 0x28d2052c42f0c7e 0xfbe1888a670276 0x2961d580f3014a 0xeae4698adb0779))))) (q (q (q (q (w 0x4a41dec05703c9 0x299c13d81c70486 0x1bfc4f183ab09fa 0x3fc4c287990f26) (w 0xcec48080a510c6 0xd2409288d30476 0x28c001801f08ce 0x8ee5cb88b8814b)) (q (w 0x1bfc09480631911 0x217c07f89850f32 0x8ec0c8881f0316 0xc05180a51172) (w 0x29635e88ce8147 0x2c7a0afc33d02bd 0x16a40dd423b8b96 0xe1c65f433b83ca))) (q (q (w 0x30406886d68693 0x121c1c289dc8757 0x7c36080a2885f 0x2a240c38d188147) (w 0x1fa462f443f84de 0x121c270c9e3094f 0x28c233843f09d3 0x277221fc01f0a62)) (q (w 0x28c15d864b19fe 0x149c20583f30902 0x1bfc1b7801f0a5a 0x263c3f489e30fe6) (w 0x10fc0518c5f0fce 0x10fe23380a30b26 0x28c23380d309d1 0x1b042d48b1289d3)))) (q (q (q (w 0x210c07f819489ef 0x36e1b780da832b 0x36c07f818b0e1d 0x10e23384a90086) (w 0x1dda06dc4e109ed 0x138615d8b9d01fe 0x2e744c7874d0951 0x13e462f82bb0fce)) (q (w 0xe1c1c280db09c2 0x1204051846707a6 0x10a06dc01f0816 0x317c27c87e7131e) (w 0x65620580a3032a 0x62c41c84f90085 0x3fc3f3898f031e 0x36c130819518be))) (q (q (w 0x10fc051801f0d82 0x28c2c984e90816 0x7fc0d3401f88ce 0xe00f80028087) (w 0x1af447d819b12e9 0x14c4092401f8d82 0x1b0447d818b10e6 0x7c47140a38006)) (q (w 0xc46488ad0146 0x73c2c38966803f 0x28e2df85bd037a 0x23ec3618d0712e9) (w 0x14944718979044a 0xc464801f115a 0x269c0518b2c81b7 0x1f9c30d898f0f8a)))))) (q (q (q (q (q (w 0x6562df85c10fd2 0x8963618b9912e9 0x2cdc15088fb0cf6 0x23ea130c2630caa) (w 0x3cc5a78a71044a 0x28c3e58a73130a 0x22b447180db04c2 0xc00f89791192)) (q (w 0x63c38f885281b7 0x36c00186c311f6 0x28142d98932844b 0x1f9c64b87c512ce) (w 0x16f4159866104c3 0x19bc06d88ad0b7e 0x8944ba801f12f2 0x19fc47d443f8006))) (q (q (w 0x22b41128975087e 0xc00f89791192 0x7e06d81250a4a 0x95c51f8c450fcd) (w 0x25d4337826081b7 0xae436189790cc2 0x22b42df85bd0d82 0x21ca092c003003e)) (q (w 0x9da112c5310316 0x23ec59b80a30f8a 0x33dc31780db11c6 0x49447d822512f2) (w 0x36c47188ad0a4a 0x28e0018467003e 0x652092c0d3003d 0x198432a87e91a5e)))) (q (q (q (w 0x170436082b912f2 0x36c47188ad0b7e 0x28c0018467003e 0x62c34f88728147) (w 0x7c09280a311f6 0x27645a940038006 0x33442a401f9712 0x7dc05982da8147)) (q (w 0x260c30f81a91242 0x73417e8b9b04fa 0x27b415382a1038e 0x36e131897f0caa) (w 0x24ec56c859b12dd 0xa84079835112ca 0x67417e81c7168e 0x18e453482810b6a))) (q (q (w 0x98c56d80db0c9e 0xe5c1f240db8006 0x33945c1412588b2 0x89664e87e2832b) (w 0xb7a0f4c40b03d1 0x98c112426185fa 0x121c06883ea844b 0x278c0788991131e)) (q (w 0x269460786f70dea 0x4141c2846700c6 0x2abc4ce42778562 0xb7e2338487054f) (w 0xa9a1cbcc730e71 0x119c0518af10562 0x303435b42a790aa 0x15143fb43eb84a2))))) (q (q (q (q (w 0x2b644af801e8817 0x90c233859f12d6 0x19c42ec87f6803f 0x17dc307443f8d36) (w 0x299c34982430903 0x13a60518ab689c3 0x13de23389c3150d 0x2b7227ec5b3126d)) (q (w 0x1e62143c287145e 0xac416f453599a2 0x7043cb4583819a 0x6a40fb458b8772) (w 0x164e140827d04ca 0x9dc2ccc18710e9 0xa9c49b818d1066 0x2fa409742778006))) (q (q (w 0x16b61198300854f 0x13f22e0c6bf11fd 0x25ac2b281a1070a 0x2ec32189610b3e) (w 0xd44130867a8c97 0x192c32a82618542 0x3740718921039a 0x23fc35f897f01b6)) (q (w 0x14043428855031e 0x192e131800308ce 0x63c0518aeb138d 0x21d2335c6bf11fe) (w 0x19b607980ff13c2 0x25844b584f709f9 0x25fc33686430b3e 0x982321c00304c6)))) (q (q (q (w 0x3740718921039a 0x25fc32a826301b6 0x26bc27e40db8006 0x36c051859f12d6) (w 0x19ac4bf866d0c86 0x36e13180030c96 0x7dc0798049003d 0x19cc5a58961126e)) (q (w 0x293c38889210b66 0x9865ae8a7b14ee 0x4a44b58ccb0de9 0x190e0f280570b3e) (w 0x6bc4b081e3003d 0x299c63d81c70c86 0x7e001846705fe 0x1a6407680ab1695))) (q (q (w 0x78e1318b9b1252 0x3cc07f83ef10e9 0x13f4001801f07df 0x2d7413080a303c6) (w 0xc4be89bb08fa 0x1efc2b2823c803f 0x2d2c3c5896b0d2e 0x3b4055848500ca)) (q (w 0x24a44b0819d0352 0x11f40638b9b1526 0x1382032c0a304c6 0x145c3fb806508aa) (w 0x7c27a851b0a12 0x239c06d89bb12fa 0x7e2d8800308ce 0x25aa032c6851815))))))) (q (q (q (q (q (q (w 0x16a44b040db8b3e 0xa24000827703c7 0xc35f801f047b 0x18c27e42618b66) (w 0x2ae40c8883304ef 0x140423380a3020a 0x98447f818f10aa 0xb7a130c003003e)) (q (w 0x215418982870176 0xc23383850b06 0x25f449b81e30562 0x1bc2143c5b30006) (w 0x17e43fb42df8bf2 0x19bc35885090a2e 0x25ac4bf865113a2 0x26145c485250a62))) (q (q (w 0x18c09486f5131e 0x28c41984fd08ce 0x271c0c78191020a 0x9844be828711fe) (w 0x8f200fc003003e 0x1943c9423d8006 0x7e2d8801e80cb 0x7c00185b11199)) (q (w 0x13dc0328b88803f 0x18c40f40658aca 0x1eda143c12f04c3 0x4b2270c5090a2e) (w 0xedc63744f780b6 0x2c641bc452d8a5a 0x44408b879c8b07 0x15b62b684868bf3)))) (q (q (q (w 0xaa2321c6bf12f9 0x1afc4bf434f869e 0x78a335c0030c97 0xb9c09586f70b92) (w 0x19b2341c2b701a6 0x151c1a986b50c5e 0x195434180ff10ea 0x7c1e9823d11ce)) (q (w 0x13f4001866b0d42 0xc47f897d0006 0x19ae1d880da847b 0x1404336c18f10a9) (w 0x14040318ab88d07 0x63c0c888551066 0x119c0c5887501fe 0x262a34ec0d30006))) (q (q (w 0x1a7400f46db85ba 0x8f4001897d09fa 0x34c2338ab6847b 0x16c411e469d81fe) (w 0x1ba61918996847b 0xede1dc83b718b5 0x34c13a80f91545 0x145c3fb40f9856e)) (q (w 0x176c0fb46f18a12 0xc7e18f8cba8e03 0x7a2387c5311341 0x121c4d085290a5e) (w 0x4ac55b86f713c6 0x5640c3887501fe 0x247c11e867d08ce 0xc00f82b701a6))))) (q (q (q (q (w 0x1c460c488328a5f 0xe1467a80630da1 0x1b4617282b701a6 0x7c0c4883309fa) (w 0x13f6001852f10aa 0x12b41db85a312d5 0x263c0618937071a 0x13fc27c85c9162a)) (q (w 0x2c9c27486f70dea 0xb9427e887501fe 0x247c233852f10aa 0x7c15b80d30006) (w 0x25fa061c00303c6 0xe36292853119e6 0x1e6437f82770251 0x20cc00f80d3130a))) (q (q (w 0x21d41c680ff0322 0x8f406188ff0316 0xbac4c5423d8006 0xca41978a250e52) (w 0x13fc4cb86f70a06 0x1a740c78855164e 0x41448f818b10ea 0x7fc0f54277855a)) (q (w 0xab413b8c5083d7 0x7c069823d11ce 0x7e00180c311fe 0x65e12885db032d) (w 0x16c400f423d8d36 0x1a6437086da84ef 0x2c3425584f50f32 0x1f521c6c0d308ce)))) (q (q (q (w 0x13c1e544e9861a 0x1acc2228b16809f 0x211444c43cb8cde 0x21f227ec62509e2) (w 0xa92281c3070ab6 0x2612297c1d70156 0x14c462545358a6a 0x3fc29885348d3b)) (q (w 0xd261b783488a6b 0x228c03185351895 0x19940c884db103a 0x14d631a80d300f6) (w 0x226433285a50a05 0x14d62d885350c6a 0x226c082869d0719 0x193c31285b10c6a))) (q (q (w 0xc1c422438d8a6a 0x1a742ad8ae88d3b 0xe3444c8307142a 0xe362d885350c4a) (w 0x14d6150880118d1 0x2ad2274c63509d1 0x262c13a889b04aa 0x13d44e082dd152e)) (q (w 0x289431a8467090a 0x1ec09586f713c6 0x3fc274883d019a 0x19bc3248bc510ba) (w 0x27442ad866489d3 0x22d432484e91132 0xe362d88635071a 0x2272274c7910ae5)))))) (q (q (q (q (q (w 0x6821c6c5b1071a 0x19964ae81a1870a 0x1a5c1b585db0671 0x1b6e00f88b08d3b) (w 0x1c7e0b180791681 0xe361c689710db5 0x22c236dc18b10e9 0x12403747358b66)) (q (w 0x24006877e8e9b 0x10c4c54761801e 0x21ba021c715152a 0xc1c647678316) (w 0x1dde3998278871b 0x2a5a3c8c5f50a09 0xe9c12645f18be2 0x1e5e1578c82874f))) (q (q (w 0x188430f814509e5 0x1e7e2ec8b8e828b 0xc5618083150f21 0x20723c8c4351161) (w 0x20f436887a18312 0x1bfc1d9885d030e 0x34c243838d0f1e 0x2264233807b070a)) (q (w 0x1b4645887911882 0x14862ef85210d29 0xd3a3c8c2cd062d 0x95c65641d583aa) (w 0x1e9663a86f4869f 0x242a0eac65903a9 0x13245e047a784c6 0x148631d85208f63)))) (q (q (q (w 0x2db21b9c373133d 0x11b45f0454f8a9e 0x1f7e32d8cec8fab 0x233a3f0c65b19c1) (w 0x98c64842f585ea 0x7a61b781e89027 0x1ba21b8c371076d 0x4342c543b781fa)) (q (w 0x162e065869e821b 0x1a7e31f83131415 0x15e455e85af0749 0x135c3138499083a) (w 0x2bdc31285130d2a 0x33438746e98c6a 0x21161c284869073 0x2d5433d85e103bd))) (q (q (w 0x193c55a8c6916de 0x166c36888b504c6 0x228c31a8c98910b 0x1e1c422488d916a) (w 0x1ec558478788ce 0x2234455889b0762 0x21f2442c59b110a 0x14ba446c3130a36)) (q (w 0x2fd407681ed0016 0x98c32784010502 0x14ec28485608803 0x1b7636e87c68a5f) (w 0x6f4188813b0541 0x22a444687870802 0x98c327863508fa 0x1c3c42e85a51156))))) (q (q (q (q (w 0x100603d889b0b36 0x80c0848c310349 0x1e3c00b81a10e86 0x211463c85651556) (w 0x119c08683b1070a 0xc942cd88ab1882 0x10d403d889f0802 0xe34368826f110a)) (q (w 0x16d449982768213 0x1a6c3398700821b 0x100618081a18d32 0x1a6451486710189) (w 0x4360868108886b 0x9dc2dd85bf0cc9 0x16d6031813084ef 0x43423385ab04ed))) (q (q (w 0x30c1c641098212 0x18bc15440c392e2 0x14ec205410d8c4a 0x22c408480c284ef) (w 0x16a445840c38212 0x2ffc2c4410992c2 0xe3637286f48553 0x2a12205c0cd1079)) (q (w 0xe5e08283970c2e 0x2ee433982110285 0x293c189820f0d36 0x30c05d840b0a36) (w 0x30e45885a50da2 0x178c00441438b62 0x25c400f80c2841f 0x30e001801f8286)))) (q (q (q (w 0x7da0a1c6c111a1 0x16ee31f8a671702 0x268a2f1c00f10cd 0x2292327c3b301fe) (w 0x268c09546658186 0x9e40d187f48da3 0x147404f46e59892 0x11d4511470f8a1a)) (q (w 0xbc24d478781be 0x19bc40489ac8feb 0x145c5f848098c7a 0x2a9c09548858a12) (w 0x143428e87f691fb 0x147611481f68a1b 0x206a20ac4150749 0x4fc5c3490b80c6))) (q (q (w 0x96413a413f8bb2 0x24d606f8920921f 0xdda4afc0cb1079 0xe841ce800d001e) (w 0x3c1bd84a0873b 0xe86006800917fa 0x260e15d82b711fd 0x4ba202c40507b5)) (q (w 0xa240008c2b0076 0x41415682950dfe 0x1d0c664833104ae 0x167c45a43318fe6) (w 0x265e18a8a28930b 0x33624cec1051589 0xe944ed446f88de 0x26862d888a2933f))))))))) (q (q (q (q (q (q (q (q (w 0xca439582eb04e9 0x1bd45128c75065e 0x95c15687030dee 0x28944db43298196) (w 0x32c381864f0dee 0x143427987f6865f 0x2c5c35b86270be6 0x1e5a327cc1b0cde)) (q (w 0x1c0e157812b0e66 0x28944c789a704e9 0x1cae09586f70dea 0x268e15d80ff0196) (w 0x26961578c3d147d 0x33241568cd50e81 0x2a044d547418216 0x193a4d3c3330216))) (q (q (w 0x202462b81f705a2 0x324a327c66f0c7a 0x263c63549ab8176 0x19843f987e70e86) (w 0x27461c486cc9387 0x9fa4eacc9b0cc1 0xce431789d98352 0xc1c1288a0f0d3a)) (q (w 0x20cc03189368d3b 0x143421f8a1493bb 0x19c043443f860e 0xf9c07080e91242) (w 0xfd4128851f16ba 0x19e21f845707fa 0xd6a043c04d010d 0x21ea1adc1ed03de)))) (q (q (q (w 0x77a21fc30b04be 0x192421f825f0bb6 0x143661684a083bf 0x21ee2ed820b0c1d) (w 0x341bd80eb0941 0x177c1ce800f0012 0xd5462b49e58c7a 0xccc3a043558cde)) (q (w 0x22d442e883d13d7 0x6f40798c9493db 0x4c2505c2a10546 0x28ac1ee47778eee) (w 0xa5430a82a89423 0xaa61cb8619150a 0xe5e42c858b10f1 0x97c2fa85570d6d))) (q (q (w 0x144c4e085db152e 0x288e45a863d13fe 0x14e4515c00f01d5 0x189c2fa8a650d6e) (w 0x1f9421f8a9704be 0x176c48e86471836 0x18f428989c113fe 0x28aa511ca23116a)) (q (w 0x14c44d14a2b8012 0x268e16e818b10ba 0x27b41b5815f1135 0x176c339818b049a) (w 0x20f44d189990d32 0x1a8431e88b1031e 0x268e51188990a26 0x12022bfc57f0cc1))))) (q (q (q (q (w 0x120617d8a97049a 0x27b61688165062d 0x144c45a8a238ee6 0x14e464b4a3188e6) (w 0x28c62ed8a309467 0x2ccc26a86510b6d 0x22d4523c513123a 0x28c62ec8a31013e)) (q (w 0x28c428989ad1169 0x28c6360889c935b 0x26b645889a3135a 0x27044588a311169) (w 0x144c4d1863d135a 0x144c48288b4935b 0x268c4d688b11462 0x14c419989c29347))) (q (q (w 0x62c43349ad8216 0x34004800f149f 0x1b4629886d094c7 0x29a64d185131799) (w 0x53c00380e10a19 0x11cc29c877316ca 0x27fc0918a47013e 0x147c31e88b51836)) (q (w 0x18f44e082ff0a26 0x15140c1450d8a26 0x143445a41838132 0x22c453489a31462) (w 0x30c33e89ca8a1b 0xc1c51885130ad6 0x144c4d1850d13f6 0x2a5c0d0450d9162)))) (q (q (q (w 0x268e15789ac8343 0x26b24e5c34702d1 0x1de41944a31856a 0x3c18780c510ce) (w 0x151c3ff87b70012 0x195435b85250a72 0x270421f85f5068a 0x68460d867f0c8e)) (q (w 0xe5a194c63d0a26 0x1e7a1cbc18b031e 0xc1c50a89990ce2 0x144c194839711a2) (w 0xe5e1a28ca08653 0x234415a8bb311d5 0x15cc62f8661033a 0x1f1c3e289870fce))) (q (q (w 0x24ec4b785651576 0x172c2cf839712ca 0x17dc2f685b30c1e 0x1d6c194842708aa) (w 0x19f4362880f102e 0x68410d825106ba 0x1972194c63d0a26 0x158c13686330b3e)) (q (w 0xdfc1d28571000e 0xb7413a80bb0942 0x11cc34a86990b96 0x144c31e83f90ce2) (w 0x116c307426d83e6 0x16cc1368a630bb2 0x180434a426d84a2 0x158e289863d0ce2)))))) (q (q (q (q (q (w 0x2fc1958c210661 0x12841bf8bd31992 0x9cc05d81a3033e 0x1a5416e862d04ea) (w 0x158c53185d91332 0x1d0c370898704da 0x95c51f87f30fd2 0x86c25289a3055e)) (q (w 0x1a8431e85130342 0x1eaa136c2890002 0x1e5a139c2b5135a 0x9b43b3432b8196) (w 0x10d2136c2731346 0x2052198c8410722 0x144c1ae83310b16 0x1d3419d43318c7a))) (q (q (w 0x71c51a85b315f2 0x9440c5819102be 0xcc445b439183da 0x144c0d0839104da) (w 0x143419484a50c7a 0x3145188a6284db 0x26645ed86710bb2 0x9441368307142a)) (q (w 0xca431e85130342 0x2814438426d8a1a 0x12ac04c861510d2 0x1aa435381bd046e) (w 0x1f146648295063a 0x1f9c0828743131e 0xabc51f82570fe6 0x167c2d982731346)))) (q (q (q (w 0x144c0d085f704a2 0x2b3440a42738c7a 0x238462f87e7131e 0xe4413988b711b2) (w 0x16cc2cf8329094a 0x9ce31e85130342 0x21842b284e91599 0x9c446f88d911c2)) (q (w 0x18bc05d827f033a 0x1a7450a8bdb07ce 0x172c2cf8273060e 0x11542fb860f0b66) (w 0x18f40d0832904da 0x9b628682510a26 0xd143fb85390d6d 0x144c0d08c1b0bea))) (q (q (w 0x14c44d342738c7a 0xab41ae83b1138e 0x271c4f588548653 0x239c466835d031e) (w 0x18f428981a10722 0x9ce139897f094a 0x25fc2cf832912d5 0x17dc2d98397126e)) (q (w 0xe4446688e704e6 0x18f428981a1094a 0x25ac4c78acc84e7 0x18c094859f0dea) (w 0x267441989370176 0x16cc36d8bdb07ce 0xc1c34e806712fe 0x9b40d082730cfe))))) (q (q (q (q (w 0x144c286863d04a2 0x9b622d856080cf 0x1fcc35b874311c9 0xb440fb86610bea) (w 0xad423985390ee6 0xe8405d882684e7 0x9ce16e825704e6 0x1edc194c4731445)) (q (w 0x306c4e0880904e6 0x1b52139c5130c7a 0x4bc05f80cf115e 0x9241af831f104e) (w 0x1b844c780bf9992 0x1fcc3f387430dfe 0x25e446882570cc2 0xad413989651206))) (q (q (w 0x33e1448001020a 0xb7405d87030f6d 0x306c4e087e50a72 0x2492124c5130c7a) (w 0x127443c82dd0176 0x19c4239852f0d32 0x2e3a139c5130c7a 0x2344139831f827e)) (q (w 0x117c5b282491206 0x18f408280cf09aa 0x18c60740cf8a26 0x18f419489c08493) (w 0x3aa139c5131012 0x241d0800f062a 0x22e2194c63d018a 0xca2198c2bb057a)))) (q (q (q (w 0x18f460d89c104e6 0xec44b742738a26 0x21e407f84af130a 0x1f9c4c785250a76) (w 0x92441b43298cc2 0xc5c0a0818d10f2 0x176c19484f305a2 0x19c423986950d32)) (q (w 0x1fcc37f85130c7a 0x25ba0a0c3310cc2 0x183c2cf85e71576 0x1a543398c7b0493) (w 0x5045c785d908b6 0x24ec33087e70f8a 0x144c31e827312ca 0x5ac51541418662))) (q (q (w 0x306c4e087e50a72 0x1caa139c5130c7a 0xb7405d832981fe 0x14bc34c849d10f2) (w 0x144c31e867108e6 0x149413988d1063e 0x50426a845f16ca 0x144c31e80cf0662)) (q (w 0x1c0708ba2819f 0x11cc3b98141829e 0x2ec5af886684e7 0x241d0800d001e) (w 0x306c0918273171a 0x16ec0f9851f0c7a 0xa5218fc51316ba 0x15c430b85651856))))))) (q (q (q (q (q (q (w 0x2f445784a106fe 0x324c09780bb0192 0x1fcc37f8743020a 0x1f9c4c787e9130e) (w 0xef409840c98cc2 0xe9425080bb04f6 0x32447587a7038e 0x11cc34a86990b96)) (q (w 0x144c31e83f90ce2 0x216449382430436 0x19843f986ff0a3e 0x116c124435f92ca) (w 0x1f141af8b8f0bb2 0x24ec15e86610fce 0x90c18f89651206 0x16cc2898b5d0b76))) (q (q (w 0x2b3460a40cf819e 0xc7e29d88630493 0x176c18f89ed09e5 0x19c423986950d32) (w 0x1f9c4c785130c7a 0xc7e47888b918be 0x183c2cf85e71775 0x116c34a867318f6)) (q (w 0x1f1418f8b8d0bb2 0x18f44788c5f0fce 0x16cc45c88f70a26 0x15c5768c14863f) (w 0x128405d827b03ca 0x234c3d381c7074a 0xd7e47880ff1462 0x1e6a064c2b50191)))) (q (q (q (w 0x234c3d3813b0716 0x14ec27981490192 0x1a642e5835f10c6 0xfe433884730d2a) (w 0x147c42188ed0c7a 0x2d742dd82430436 0x234a064c8f70a26 0x1f9c33082b5146e)) (q (w 0x179c47c8abb0f8a 0x224c307859f0c4a 0x2e342ec845b0d2a 0x23dc31e88f10192) (w 0xc7c5ae85bb0486 0x33c36085b30a26 0xf3c66084a08193 0x8c43c8844902d6))) (q (q (w 0x189c32886b718ae 0x2ccc2f988090a86 0x144c31e866f1382 0x2fa067c45507ea) (w 0x1bfc3a18257020a 0x1f9c4c787f30dc2 0x63441b40bf8cc2 0x162c607885900c6)) (q (w 0x52633087f30dfe 0x20dc18fc0cb0b69 0x21e40c3818910b2 0x19843f986ff0292) (w 0x1294067893b11a2 0x21c1e741498662 0x64c11880878892 0xfd42a181230d6e))))) (q (q (q (q (w 0x16ec2fb845507fa 0x1394477435f96ba 0x1f6437785c512ee 0xe0c2f687d70fba) (w 0x15c444b83430712 0x1f9c4c3898f0f8a 0x15941d886610fd2 0x249c49d896f057a)) (q (w 0xd7c4b2890312f2 0x17dc30785cb0b3e 0x12942dd821b0486 0x147c5ae8455084e) (w 0x5262d985130292 0x144c31e8a65133d 0x1f9c4c782488717 0x16d4411424998be))) (q (q (w 0x218c14781890196 0x317c3f986ff0492 0x23c40a488b90662 0x4e409a8c5a8493) (w 0x5dc1c48383007e 0x261c353857102f2 0x1e4c64a8c6f0e26 0x14c456680ff0f32)) (q (w 0x198201fc3b10aca 0x4ec46982b51236 0xf3c0e48237063a 0x218c2a280990892) (w 0x167c47c83b1007e 0x90c2fb860f0b96 0x147c5ae85bb1086 0x144c25288f10492)))) (q (q (q (w 0x23b447d8455084e 0x3240a486c111ee 0x147c13940c98b66 0x193c16889b313da) (w 0x1fdc23985390ee6 0x18f460d89c11012 0x155c2b341498a26 0x92625281778aa6)) (q (w 0x3cc082810d11cd 0xec4119822f18de 0x167c4b585ff0aca 0x19cc63d860f0bce) (w 0x9dc2ec845b0d2a 0x144c31e85250492 0x2622124c93712c2 0x63441980630cd6))) (q (q (w 0x14c407f832f10aa 0x176c18b4273856e 0x13cc34a869905a2 0x144c31e867108e6) (w 0x21ec2cf85fe851f 0x1a54657867303ee 0x1fdc2ec845b1332 0x61c289863d051e)) (q (w 0x2334124827310ea 0x5244bf893711fe 0xa3e1d88c6e8493 0x324252814902ed) (w 0x239a0bbc50d00ce 0xec4637810507de 0x167c2f3896b0aca 0x176422d89990c1e)))))) (q (q (q (q (q (w 0x2584292817704ee 0x2d742dd8243126e 0x144c03380c90492 0x50427941778a1a) (w 0x18f43fb867108e6 0x25ac2b2828e8283 0x116c307859f0bce 0x14c407f81410bb2)) (q (w 0x147c49b896110ea 0x2d742dd824303e6 0xc944c941418a26 0x71c47382b1020a) (w 0x20cc11b8063037a 0x9de0c4817d02fe 0x2d742dd8243126e 0x11cc27986950c02))) (q (q (w 0xa3e289863d0ce2 0xdfc2128cc70105 0x18c3e5876f07b6 0x20cc2b283b1140a) (w 0x18b42f3818912d6 0x116c34a860f0b3e 0x50414787f70bb2 0x2d742dd824302ee)) (q (w 0x5244bf82490a3e 0x2584289863d126e 0x19c28680c911fe 0xd0a041c50d0b66) (w 0x36c1d88b670d4a 0x28944c787c5136e 0x32c2da86f70dea 0x61c0c488551066)))) (q (q (q (w 0x25fc15b827310ea 0x258425288cd019e 0x32449b808311fe 0x21d2067c50d00ce) (w 0x25c448f8545007e 0x167c4b58855084e 0xfd404b8086807f 0x1a9456f408787fa)) (q (w 0x41409789890dea 0x60c09d88e70562 0x9dc22483cf00a6 0x20cc0c980630132) (w 0xec44bf803f010e 0x167c2e5896b06be 0x16ec12185f70c1e 0x24dc067851f16ba))) (q (q (w 0x23fc4b08513094a 0x1154033850d0192 0x16a428685b30106 0x414154403f8a1a) (w 0x19e2fe839680a7 0x28540d7862f04fd 0xc743f64083860e 0x4143f3891b15be)) (q (w 0x25e26a833e810f 0x158204cc0ab01d5 0x276a064c4d508b2 0x17fc30740cf8c5a) (w 0x1a642bc80ce81b7 0x33e289863d1332 0x18f41ce89e502a9 0x341bd413b8a26))))) (q (q (q (q (w 0x1e1c072862d0a42 0x144c1ce813b13b6 0xfe374803e81cb 0x167c4a0413b8cca) (w 0x21ac08589c28283 0x14e45b54149863a 0x176410a8bf10cf6 0x221433786990d2a)) (q (w 0xb7a0aac6551666 0x27441eb41778a86 0x17b4613842d08de 0x2aec5a989450446) (w 0x1dbc0a083b10aca 0x1f9c3f8898f0f8a 0x20444078a3f0eb6 0xd7433f86c51182))) (q (q (w 0x30c01f89090cfa 0x176c30741418d42 0x221463d81f708aa 0x1adc30e8355069a) (w 0x60e2a389b314c2 0x42c3fc86191711 0x2aec2f3818310d6 0x522124c03f0186)) (q (w 0x325c52e81830a4a 0x1f1412489410bde 0x1fcc3f38743131e 0x50447982b30cc2) (w 0x50601f80c30cde 0x28c40a4c18b10d5 0x5044a586c111e6 0x2fc20a0c0c3007e)))) (q (q (q (w 0x92c29c860f08b6 0x179c2828a610bb6 0x19843f387c51576 0x27f409e88f30572) (w 0x167c0aa8b331282 0x30c0a088db0caa 0x66c460413d807e 0x63c435884b0b16)) (q (w 0x252c36088f30316 0xfc0a088db027a 0x24ac4a3813b0186 0xfe061803f127e) (w 0x4ea09ecb5d0b75 0x120201fc03f0b62 0x1494257414188aa 0x4143f38087131e))) (q (q (w 0x4ec2d4803e810f 0x7da01fc13b0b66 0x2aec4b3413b848e 0x88c61941558b7a) (w 0x55455d8b530dde 0x60e1d8808682ab 0xdea111c5e71409 0x312c44e42478012)) (q (w 0x144c31e813e8493 0xb40da413f89aa 0x2a5c1b28c36805b 0x21a0dac6310c4e) (w 0x32c6494273917a 0x1845f542778576 0xec444b8cf0851f 0x1b344438ac88553)))))))) (q (q (q (q (q (w 0x4f2159c71b0e42 0x196467341f383e6 0x77c60042df839e 0x263c3e282a883bf) (w 0x1d402f8022865f 0x8e0d1838901aa 0x17e4b3859f1159 0x35625e86a31639)) (q (w 0x161219fc6c311f5 0x16fc2de87e70f8a 0x2c2447d82bd0cc2 0x14fc32d84bd0752) (w 0x1adc2d98594869b 0x25d419f8341166e 0x12f41a6862f0cde 0x23ea19fc53f0cb6))) (q (q (w 0x317c46486c3173e 0x29843e289750fce 0xcfc1e684410b0a 0x16f425e86a30752) (w 0x14fc2c0865b0b7e 0x16343e28c60867f 0xea425b87e1037a 0xd3629f85bf0b7a)) (q (w 0x17cc62b85170011 0x1ac435a8975146e 0x2d1408e87790d86 0x2c2447d82bd069a) (w 0x18b4310863108ee 0x238c32d8c9f067e 0x12cc520433f8a7e 0x4bc0688194869b)))) (q (q (q (w 0xd3426380f31926 0x6f43ef887316f6 0x16142c383a9076a 0x1fcc3f386ff0f8a) (w 0x16f40f382bd0cc2 0x238c32d89190b7e 0x9dc3f188c8832b 0x63c4fb8853176a)) (q (w 0xa8c0f680f318d2 0x2c2431786771102 0x24cc0ca88fb0682 0xcfc26484cf1286) (w 0x1604471865b0a7e 0x17e02f897912a2 0x292c30f862101a9 0x25c432d84d10a7e))) (q (q (w 0x25e44a888e300be 0x24007877880bf 0x132425e40d5801a 0x16c4456419588e2) (w 0x1ec0cd88c883cf 0x1fa40988c5f067f 0x2f4c3e189870dfe 0x63c42980cd070a)) (q (w 0xd360c8882f00c6 0x9141aaca370c1d 0x30b40d082911126 0x2df4289838b0c7a) (w 0x250c23884c90f62 0x24cc32d856b069a 0x33c0a0839c869b 0x17542648b7d0ace))))) (q (q (q (q (w 0x5064018660819f 0x1ec0678943019a 0x214c1a6895d0b52 0x6444178063031e) (w 0xaec19f40cf9266 0x2a5c1b48354867f 0x3542ec869b1126 0x196c29e85550a6e)) (q (w 0x3cc65a8b20869b 0x145c4a180d5098a 0xd342b085130a12 0xcfc067845f099e) (w 0x1af4360897511f6 0x12f2067c1e712e2 0x76c1b540d58c42 0x2544067805e83b7))) (q (q (w 0x297c242405f91c6 0x1f6208807c819f 0x12a20f3c40d0ba1 0xcfe216842b0c2a) (w 0x1bf43c68a73085d 0x28b45b0434d88ce 0x5940a7435f81b2 0xe0e0bd80b305a2)) (q (w 0x27321cbc45f0acd 0xe5c4a343a18a12 0x15942e58a9a877b 0x258434a896b070a) (w 0x322c30e86570752 0x5ec49b8865097e 0x30c4aa84ed0742 0x15842258671077a)))) (q (q (q (w 0x182c34a43bd8a12 0xfbe33885090c6a 0xef62848561077a 0x5ec25f83a90afd) (w 0x24f403182bd09da 0x159c49588f31052 0x6241de803f0896 0x117c28485610316)) (q (w 0x502208c5090ac2 0xaf4066842f80c6 0x7da21ac84d125a 0x12fc32b8055046e) (w 0x20aa240c3fd10ca 0x180c24088f5086a 0x5fc0be83a10c1a 0xef401f814b02f6))) (w 0x62420881870316 0x1a5434c82150ac2 0xa5c6710a12 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1491011),(1,8120885333),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,702641815212294172),(15,139096274690133),(17,126034243265919892595023877),(18,792726454290980997),(20,103366240837765),(22,810742502202318989),(31,2072663),(33,117277168147375130702946308),(35,129659876868988179732037639),(39,963883583378350223),(41,3800421130838414385190),(42,1035941177416278183),(47,7181353014),(50,2535556246633138652919300956389398),(51,140201625657519),(56,109962438246537),(57,116560313417877),(61,1376313),(62,9887945740058032709636),(65,76473561133178539461746857),(67,113950666802074986660429879),(70,38365811920806453636391324482660539411576364630033),(71,389300641935232441916208542080267184160785),(74,140203706269907),(75,999920077851189449),(76,810733704968315012),(79,119860593524904),(81,1116978477548609557),(82,1135006070667681844),(84,1139548159443640494),(88,7969961830873688367239),(91,609133602681357536394053042308),(95,2454434035858767597927421436158005),(97,16979255381),(98,981897982156128310),(99,1031427681043259561),(100,999920077851173065),(103,841892317396752661897848201236),(106,9076901588234093125830),(107,126035128804232467466305562),(109,76775497444674020832575662),(114,76473007681314534593249460),(119,8412688192242479177875),(120,1878069770868924493),(124,51177306289150289358004946477890289670),(129,17047298174),(132,16643981412),(134,1130507972356915350),(135,1744450650321683476025132579864580),(145,1148557007965823135),(146,7969916788280344510597),(153,1139529467276443796),(157,102266461061265),(158,139102986346670),(159,139102516781257),(160,66524211740680),(161,1144013269519310900),(162,9039904516195933970589),(163,1139548161054572749),(164,116561185243166),(165,76473561101652793857663131),(170,487322567291501352247799435107966036549698),(171,1396149973036736543),(175,106115691372716),(179,9076798003793396162695),(180,140201625632927),(182,995412075881840772),(183,4462669911486872341406305387446412),(187,140204712976591),(193,113950666802074986861756471),(194,1144019866925113465),(202,1108007568553976006),(203,9335119960524209971369),(204,9408695262138332397718),(205,1139516820879220905),(208,1139544860908855470),(210,1315079681447600132),(211,1315106069726666756),(216,99517413433477),(218,9335002866933965447337),(220,1139532214645030940),(225,9408965512753544028359),(226,1324114369768120326),(233,12953387036),(234,8523220018653901873302),(237,7121298999746523095205),(239,9408979025203304497345),(240,1031445275377049801),(241,136350784225380),(243,1639370194458026028),(244,37480611536681379444596764),(245,307041168638452088749129244700),(248,544982288719904821),(249,139102986395829),(250,1261038685680467987),(251,12483674284),(256,12101446958458664452101),(260,107606942218116409841975316),(263,9335119974269313196165),(270,1612345298225864751),(271,3088741),(273,13208945173718406717513),(274,9076667382909313130665),(275,1035925232349929606),(285,71632581495862568285667336),(286,9335043399330544672937),(291,8043730788922128744582),(292,11274813470),(294,12953534641),(303,140200686117036),(304,810727102663262217),(310,122060556402893),(312,66526292402196),(313,62645041885325962690097457306693722164),(315,66524010487830),(318,103366241058964),(323,84631448849449059942301718),(326,124825391327875844882767927),(327,1477236208014245893),(328,1139529467276435661),(331,767561211847313592031891472406),(335,104465886920854),(339,2951807851953479925768),(340,59489889650504704169161518837252800516),(345,730469250679269289357985595398),(355,1148557006959190185),(356,139104060186781),(363,69520245214845237038596230),(367,1040435979809628329),(369,1040435979809603753),(376,1144014369299832886),(377,140202632208556),(378,9076608801475580952628),(380,106115557081245),(382,103915996954781),(384,139100905914525),(388,1148555360443285663),(391,981897982155915292),(394,1148557005885464733),(396,9408969986663605567636),(399,10330505474840029536273),(400,544983387426185236),(404,28412966764659378592407572),(405,11363739317949035880477),(407,8376890211578125316253144548687876),(408,105565196853305),(412,106115691282591),(413,54408155911284314405404804),(415,108211478892374324280942662),(417,1612349146651205702),(420,262470492295739760873408970758),(422,8701416189552167964401425029709844),(423,93090424349583742872231965),(426,74357645706351824906617007),(427,631425893670432554441829171358),(428,628947897897755379059177734292),(429,1144019320927789214),(431,309510702520548154450635014173),(438,80273342496835),(440,262474421489161483201370275844),(441,32039670540121858879045636),(442,1148555360644874430),(443,108311694327940),(444,109411205955716),(445,116008275722372),(446,124804368744580),(449,12684845207),(453,76472970778817538450620616),(454,10367322401243826274326),(455,25390246441303524251942918),(456,7896075758893165568169),(459,1139531116745236689),(462,1031444175731146949),(464,1139532766214029513),(465,1026937276964864197),(466,1026932878649892996),(467,1139536612759666865),(469,1842018981268070406),(473,1261055728177897492),(475,382841706145816607),(477,12027664488512367419398),(478,9335052420825329426552),(485,1148557009710866622),(486,1035941177416278150),(487,1035945575462789254),(488,1035945575865442438),(492,8117540287063797440645),(499,1139531664957284500),(500,16980582615),(501,9408839382824771821737),(502,968374537145360519),(503,139104932815057),(504,9002984002601856114836),(505,15053020595190753755202),(507,112709740839044),(509,113809252466820),(511,120406322233476),(512,1139544860908699805),(514,12101428946259380060168),(515,119687567270473414545522717),(516,59153161081313119090358125309091921969),(517,92369446412309),(519,864790092891234356),(520,9335052420825329426516),(521,126035128835749417312296977),(522,1026935627428962436),(525,139101979844796),(534,1612345298024800335),(535,544975690844504081),(538,529898788861052622952557191185),(539,130568047225458517709733902),(543,1148557009710751933),(552,32039854998555396720312336),(567,1540282755446136851),(580,7707625167042179892444456842395668),(586,1040449725718405270),(589,990910679573102740),(593,1071986467646464175),(595,27918278709),(600,232751467802138580158089740310),(607,999917878962077846),(610,118211393167510),(614,16711868629),(617,136905573982409),(624,1139532215585505332),(627,139650929770524),(629,1148538865755807952),(630,139102919516314),(632,139105000005820),(635,10330505474837949087751),(638,1139546508028608564),(641,9335079441322038698152),(642,1148557009173799084),(654,105015844151468),(662,38387453520385335926317078),(666,609136019684333936175377432744),(677,1139531116677685405),(679,1148557007630278815),(680,139102986404013),(691,1139531116745236680),(692,15436906723),(694,102762421355449467036540948),(702,604180029024783605412608123028),(705,9076694401208206639236),(709,544983387224662045),(712,131405062922374),(713,9002857884217687482516),(716,136349978918942),(720,139102651064468),(726,1139542110183596189),(730,1261048031596412945),(732,846844681832268996680037621782),(736,1116998269227999352),(737,14647106653327127003140),(738,1842020080779714564),(739,107605171299158485925003268),(740,126034243319974085320441909),(745,1639378441399271468),(753,65894058146376852752597022),(754,1135037413527748780),(757,314470321470415540720478142508),(758,1648386740299874350),(760,1139542112867983549),(764,9297983259302731743356),(767,1144045712428351662),(772,990910679707410633),(776,140203236270257),(777,138549740429433),(781,1878068121400131634),(801,1135043454063018049),(805,1144050653183541313),(822,136352394838044),(828,74357940935341590908985522),(829,140200551833772),(832,1396185707164639263),(833,9150454324015550668885),(840,1130533811484336284),(845,139104060407996),(847,139100368904339),(849,9076798002144061571207),(859,140203706269886),(860,9298185943824139460677),(868,1751936540138848260),(869,2810165),(870,1769950938648330244),(871,1787965337157812228),(872,38386604875559259609415700),(873,124824173590529663033212935),(874,1823994134176776196),(875,1842008532686258180),(876,9924825742699498405954),(877,136352394838046),(878,1616842849465696276),(879,15385134050509878386741),(880,3547445),(881,1751958533056086060),(882,419245490366227134823456305071734728589318),(883,14352044320389790793794),(884,16980582613),(885,1603340847750471748),(887,14499618272979467206722),(888,1139547059999326328),(889,1396149973103861779),(892,3449113),(894,3514649),(895,3547417),(896,139104127238318),(897,4464382312055480434708),(898,3416349),(899,1148552611127369911),(900,139104663568468),(901,3547421),(903,1139532216055480488),(904,136350113136656),(905,3547423),(907,3252517),(910,32038674285319895036256262),(911,386578382959305066761281567924922548912145),(913,14942340130748496445506),(914,1783483730447679532),(915,124826092304153396034289690),(916,1819512527466643500),(917,28412966764659378592333844),(919,1396151622304153631),(921,2531609),(922,16644644984),(924,1540278906820018231),(925,10367340416192292995092),(928,3210012722242485739549),(929,3547447),(932,3350841),(933,139649319157832),(934,900802948266795140),(935,120960709157065),(940,3547457),(942,1603338098971279396),(943,9335115476717939490980),(944,981897982156275784),(945,12214632502),(950,3481929),(951,3514697),(952,3219821),(954,14610298737421724516418),(955,2213861519563753160712),(956,80273342496875),(957,92368775725188),(958,1026900988382969956),(959,900800198816596040),(960,762608847153466280123480440852),(961,954843394345042004),(964,14020088505352483135548),(966,3514709),(971,11363739317949035880468),(973,864771401797632064),(974,1134987379439861884),(976,11275591696),(977,51180409871725902642736388696281882644),(978,10367493555622657851447),(979,959367338091946117),(980,7084207323526202368121),(982,1143994578694602878),(983,963850593599782998),(984,139102651064453),(985,819735405523927094),(986,1035908187637710950),(987,981897982156111924),(989,13909331475868269846596),(990,3121509),(991,3481957),(994,3383655),(996,3481959),(999,37480722203628425615786021),(1000,657604719426961424),(1002,188022595969055),(1005,1148557008100057269),(1009,106115557138606),(1013,3449209),(1015,4464598511229094789156),(1018,8117540287062857785477),(1019,1117012568181407864),(1022,3416445),(1024,106115489980583),(1027,3383679),(1028,1148557007966085293),(1033,77078356052838589461323934),(1042,4990042282019735149658621567631494),(1043,544968543817842708),(1048,139104060407869),(1052,4685864854622809874461),(1053,959366238379032733),(1058,12544240880419607224340),(1059,1148518522240204950),(1069,139101979811997),(1074,9076798003793396162710),(1075,711649014467035166),(1086,9335079442970970595496),(1087,9334921796642577686697),(1088,1148539963052540076),(1089,120960776274015),(1090,1139532215988371540),(1091,1823994134915096582),(1092,981897982156251301),(1093,846844681832205942434681659399),(1094,1139536062198382749),(1095,762647537207484560066054889492),(1096,75566940623003356736667826),(1097,139104060407987),(1098,124825059254940277282226198),(1099,1540287703248609299),(1104,819754096348635193),(1111,103374594950220451957252103),(1118,8486403092793753395252),(1125,1819482839713095684),(1130,7932955736241568268438),(1131,1693492010436993089),(1150,10330933372882004672532),(1154,140204712960220),(1155,9371972920119111884869),(1157,711647910860931081),(1159,11363464597822077575188),(1160,1648386740299874343),(1161,139654889152577),(1162,9335178535359059960005),(1163,122060556402895),(1165,13909236883231651332151),(1166,140202498261199),(1168,1116972980930379896),(1172,1098981675319574661),(1178,74961259836229473207877752),(1193,1612345298024652847),(1199,92369446150165),(1204,140204712583327),(1209,544983387425988628),(1211,1012738319093439253098075930628),(1213,11275575326),(1217,136352327213109),(1219,3416421),(1220,3468379737511642185736),(1221,1387155418501275701),(1222,9408812373322977894598),(1223,3383639),(1224,3383607),(1225,2287648496958237229064),(1226,2287648496959243862036),(1227,1148557006959206557),(1228,139104060350652),(1229,30225580658762184805892100),(1230,100066162040855),(1232,16711745608),(1234,4464503913093844607007),(1236,11437260579666835972118),(1237,81921736900630),(1239,31133234447846165530722324),(1240,1148536666665402518),(1241,140202632143007),(1242,11363464596172608782365),(1243,1387154319325175837),(1244,1067452076055625780),(1245,134702322122872),(1246,1139546511787262172),(1247,138546787123230),(1250,136350113136704),(1251,136347495432222),(1252,11400380605617169432624),(1253,140201625657503),(1255,8486313014753892032564),(1257,1544781406935744532),(1258,36574064790940300272254998),(1259,534844504167757660019835174942),(1260,9002857884217955950761),(1262,1117002668415320073),(1263,1148518521434792086),(1264,1148518522240098454),(1265,3416405),(1267,11363739315200122454036),(1268,968378385771675798),(1269,4685864838129934131229),(1271,3088695),(1272,9002984002601856114889),(1273,1148557009576886460),(1274,1148536115969572999),(1275,106115355779241),(1276,8117540287063462060180),(1277,139103590645948),(1278,139104663273524),(1279,140204713017557),(1280,1031442526463664276),(1281,9002983995448989761608),(1282,13208364209366475923529),(1283,136903694672053),(1284,1103491867922202676),(1285,4989943235028163120981304092057673),(1286,1098995419684708499),(1287,106115624304809),(1288,2951807853052991553544),(1289,1139548159443902652),(1290,1139548159443738805),(1291,9076901584935490994326),(1292,3088693),(1293,1098999269787607188),(1294,1148522370866495638),(1295,1139548159443640477),(1296,626472320050801672095499067524),(1298,3416373),(1299,139102986543292),(1300,139101979771037),(1303,2924885),(1305,140204511650011),(1306,855784546259771542),(1307,1108016912255041711),(1308,139102986403949),(1309,1040432131183288470),(1310,12544240884268099248157),(1311,206716306645045),(1313,16711852215),(1314,1139532766012637389),(1316,1531270607113969684),(1317,140204444647640),(1318,140204712829116),(1319,869275001425002526),(1320,1144045712428294318),(1321,954848888547090453),(1322,1139541011276013700),(1323,36572293687334791498874900),(1324,968374537145335958),(1325,9076770979996205965510),(1326,140204712976574),(1328,1148557009711120606),(1330,9003002018649834406021),(1331,139100905971886),(1333,1535771458297954312),(1334,1148557008100319422),(1335,11437260579666835972134),(1338,30528513198026485101936648),(1341,1139511323186667653),(1342,76473634987712128990462130),(1343,8412616123095850721344),(1345,140204578291884),(1346,215426352397754669868924583958),(1348,98966516178965),(1349,113944653082425120482689044),(1350,74357940935341591244529842),(1351,8412616116498780954676),(1352,8412616117598292582454),(1353,1098981675453816996),(1355,139101174472878),(1356,7084401004151520624668),(1358,900805693085909013),(1359,2951807851953479909384),(1360,1098977826827509908),(1361,11363577186163293044772),(1362,572003885611655199),(1364,1265562078530797588),(1366,92368641007625),(1367,2793753),(1369,1261048031596429329),(1371,3394583760614619004948),(1372,3394583760612337287176),(1373,13208364209366677250121),(1376,1148557009711120574),(1379,1026940575633997924),(1381,1148548761762848927),(1382,12618144960200697258015),(1383,1261038685546151941),(1384,140203236188319),(1385,75566940623001156706558099),(1386,1108007568553975958),(1387,3210116313280453992477),(1391,15237506057473788264470),(1392,819740899793092629),(1394,1531292598621872157),(1395,3394583752918037594120),(1397,4685887373722404511764),(1399,153941627289608),(1401,2150128559605231334346751075393563),(1402,3394583752918037610516),(1403,16712122581),(1404,117658348609669),(1405,77077544414117043620905126),(1406,116558702747783),(1407,16711868597),(1408,1108020211259728038),(1409,1108005919353659590),(1410,972895730301067411),(1411,9150553435095270719608),(1412,1148555358362935479),(1413,1108003719927611542),(1415,869298644079460476),(1417,841868142865338988141386137620),(1418,126033652947595385855451156),(1419,1148557009710989502),(1420,1107994922022486151),(1425,238048025690132),(1426,85837127803408787481796628),(1428,389300641935207681905832873525591345864708),(1429,9372081014208897974367),(1432,77078356151936474907336882),(1433,140204713099471),(1434,140202632265903),(1435,1148524020133937318),(1436,9076798004892840640662),(1438,1135023662853726292),(1439,103366241058837),(1441,986407080079966358),(1443,1107986125795221654),(1444,13208620918393862373446),(1445,9335183005420965167254),(1446,1612349146651205670),(1447,1148524020133961878),(1448,1612345298226036774),(1449,13208332683068834390054),(1451,1148553160883183793),(1452,2924825),(1453,3394583752915755892744),(1457,1135011022027219100),(1458,122060556378313),(1459,12618036868861838114889),(1464,9003038032051945513128),(1465,1787965339640979460),(1466,9261373529272213880982),(1467,1148555360442638431),(1470,139102651064516),(1471,27808430076882968555806740),(1474,9408812373322977894601),(1476,12618036865013211799574),(1477,959376134184804486),(1478,981897982156210240),(1479,1144034165945630846),(1480,76774722469722402436710526),(1481,11437260579666835947551),(1482,9002984002601856040981),(1484,140204712566957),(1487,1148539963723669685),(1488,9298127387684947132540),(1490,1612345298024325127),(1491,6896281739058667973788143892611076),(1492,76472380379407893694480530),(1493,1139516820879220884),(1494,1148536116573946006),(1495,66524211757064),(1496,1603340847884836932),(1497,1139516820879220900),(1498,1148524020469522608),(1499,37480722217145821701881900),(1502,134702322122836),(1503,1612345298225651719),(1505,74357461157846294518423702),(1507,999917878961823879),(1508,968378385771700374),(1509,76170185763930494244798588),(1510,9335079442971306139816),(1511,4990022472863264925714901640593543),(1514,999917878961578119),(1515,8043748802220925706372),(1516,981902380337037398),(1517,869298094457880751),(1518,614085362838499057492575682680),(1519,7969961829224622252167),(1523,1148553159809441964),(1526,604183655912936430039030988932),(1528,981901280825409620),(1531,1139528917520589001),(1532,609133602681357536392912289938),(1533,1477288984572379144),(1537,2398328961400494612488),(1538,1148536114761867423),(1539,1148557009576493213),(1540,9076798001593969074199),(1543,1261055728177897480),(1544,73752444949314404689027219),(1545,65289669010057028514799751),(1547,8191327264457543311495),(1548,8523395679932774531204),(1549,140204712829133),(1551,981902380201853007),(1552,3456759802610970293229149224924313600726810628),(1553,963857187447693335),(1554,1531292598487629853),(1555,13208332681420103868489),(1556,13134644785966536564809),(1557,30830043577577798159613956),(1558,1067478469435760772),(1559,93695551301644764265496583),(1562,1040435979809603750),(1564,1148538315999994054),(1567,1035941177416278159),(1569,9187451443338951557268),(1573,12953387038),(1574,1139548161054597308),(1575,108209708004949294739537943),(1577,12101519022649973981192),(1578,136905573990611),(1579,9335178535359059845294),(1580,4990042280206309504225034221305990),(1582,73752887527039391577047172),(1583,25233924149),(1585,9076770979996407218326),(1586,23019331640),(1587,12618036868861838041110),(1588,74357424264358147099312296),(1590,8117540287063193264261),(1591,33249260510085932839911446),(1592,10810269458237556883522),(1594,15237433991081979478071),(1595,1022632168259491838595453730838),(1598,122060556394697),(1599,27918278712),(1600,22885113912),(1603,549711876332749477534313398420),(1605,139105000005852),(1606,18858582072),(1607,1130525566757953671),(1609,66524211757076),(1610,31133566520765789206003734),(1611,140204511650014),(1615,999917878961954963),(1617,17114456254),(1619,116558701961237),(1620,549710667369995835210221011076),(1621,13134536697925339783204),(1622,93090424349583742737989661),(1623,864795044384989340),(1624,4464566983280709533732),(1627,1148557009576632508),(1628,140204712845502),(1630,1098994319703179412),(1633,140204444647639),(1634,66498890031625530464845957),(1637,15237474523479968129046),(1639,15237433991081576816678),(1641,1148555360645005502),(1643,1391643074740068374),(1645,819754093932625941),(1647,896324638145159302),(1653,609136020754362200886062203080),(1655,135802303979684),(1658,15384967400829850452021),(1659,1148555358832697527),(1660,139103590424733),(1662,9076667379610442629270),(1665,138551351042169),(1669,9408965512753543831724),(1672,1144034166146932862),(1673,1035947774888738918),(1675,12885721152),(1682,140200551743647),(1684,756690507694350397),(1685,1139544858291314836)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720930 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23d4415845f0869 0xfc0a584ed02fb 0x10440c3818b077a 0x52e28485610312) (w 0x13cc0bd84c102f9 0x10440a5861d0c42 0x62c0c483bd007e 0x14242b08671030e)) (q (w 0x5ee07e8c928297 0x53c25f800b0799 0xf320bec2d10706 0x1874675417f8d46) (w 0x1a6a0bec17d0d32 0x2c5463f43bd8c16 0x10d606c82e50823 0x18c240c0d30281))) (q (q (w 0x20ac49688c3057a 0x5941de44a991ea 0xef6284856109da 0x287c1de80c30951) (w 0x19c41d0814b0326 0x12a6284856108c6 0x1a6c19b860d06d5 0x2cc1c1811f029e)) (q (w 0x5f432b88650d46 0x19c41fe847709da 0x14240c7814b0ac2 0x18c1c28a9e82fb) (w 0x253446182bb125a 0x63c544817d1056 0x322c23184a9142a 0x14242b0844b0ce2)))) (q (q (q (w 0x64a1d0c3a10186 0x14242b0846302fa 0x25520a5c3bd0296 0x14242b0814b07de) (w 0x158422f83a10186 0x16c4453417d8a12 0x24f21dec9550743 0x15841cb83ef807e)) (q (w 0x52e0a5817d0a12 0x52a0bec03f11e9 0x52e284856108be 0x1dbc0978c0907b9) (w 0xe5e3f987f10dfe 0xfcc07a80fb0dad 0x1134227812f159e 0x13744958063072e))) (q (q (w 0x1fcc37f89091286 0x252c68588da872f 0x133c49e86c1017e 0x250c32f8c5f072e) (w 0x1a6c2ed82bb1212 0x24fc0c7816511e6 0x287c460814b09be 0x13bc41486710a12)) (q (w 0x2fe33885091916 0x2fe05f84ed07dd 0x1b044a5865307dd 0x187434c830d11e6) (w 0x6343388509017e 0x152c1f740bf90d6 0x59427940bf817e 0x2fc31e84730d32))))) (q (q (q (q (w 0x30b205fc5090ce2 0x2b40b2c4a11916 0xb4434a814f000e 0x43a056c63d0d32) (w 0x209c01c806104ae 0x43e15d8c930282 0x85418b818b0159 0x1a6434a84f305a2)) (q (w 0x24f431e84d508e6 0x2fc0a585090ce2 0x189c27940ad807e 0x1b044d98958862f) (w 0x19c4284869914ce 0x1c0708164872f 0x11cc2798397029e 0xbfc01f893d09aa))) (q (q (w 0x2ef40be86990d2a 0x19c433e80ad142a 0x2b605f814b0a12 0xc741938a6d1295) (w 0x43e065810e82cb 0x299c46a81d500a9 0x27f4460869904c6 0x196c08d84c7021e)) (q (w 0x21ac4a5832511b6 0x129418e816514da 0x1b92087c9091256 0x4c401c8361043a) (w 0x1d6437f86e10f8a 0x1fcc3f380cb04ee 0x8cc62b866113fa 0x325c49f8a611282)))) (q (q (q (w 0x252c645865314da 0x24244a1810f0d82 0x27f434c410f857a 0x43e08782dd05ca) (w 0x50403181911051 0x285446080cb0576 0x212c495810f11e6 0x2b426784770992)) (q (w 0x142433883fd017e 0x82446240ad8296 0xb940f8410f951e 0xaf415a88d282cb) (w 0x2a5c1c18a3482fb 0x2f3a0eac23d06ca 0x6dc01a83ff023a 0x21434c863b0746))) (q (q (w 0x7bc16a82d105b2 0x196c33883f9029e 0x2f0c0fb408588ee 0xc2c2a841b782be) (w 0x131c1e681b70413 0x2c059814d016a 0x1cc0ea8071010a 0xff40c58191031e)) (q (w 0x196c2768509142a 0x133c26484770ce2 0x230a038c5370296 0x2552042c8c10186) (w 0x8f403d40b58576 0x1874580414d8a12 0x7942bd81ba836f 0x6dc34a874d03ab)))))) (q (q (q (q (q (w 0x2a5c0e38a3515f2 0x534185836506d2 0x1c43388509142a 0x53603d81910316) (w 0x187434c8391152d 0x1c43388509142a 0x754034812085ab 0x28d41508af904d6)) (q (w 0xd941b48a97038e 0x285434c86950616 0x30c15d894680d3 0x1a431e8085016a) (w 0x1ec0a685af05aa 0x1c43388509142a 0x18f41f740858316 0xeec2188586829b))) (q (q (w 0x1c843b281bd189e 0x1f1436a86cd054a 0xe402e80f301ea 0x19840a08c930fce) (w 0x2a2431182890aca 0x21b4415894d129e 0x5320eac93d121a 0x18f431d81d50186)) (q (w 0x255400f870883ab 0x7542d188a6803f 0x285400f814d0186 0x62c03886710a12) (w 0x16bc1e980850322 0x62c03488a6803f 0x19c4284801f00e2 0xfc453401f807e)))) (q (q (q (w 0x7e038801f05aa 0x229a034c53919ed 0x1bdc2e4894d0b56 0x1a6449e82dd0262) (w 0x5044aa86350dd2 0x20ac49680cb00c6 0x142450a88c3109a 0x2140c8867100e2)) (q (w 0x20a4031892a80e3 0x53607f86d0810b 0x63c00f803f00e1 0x66c1c881a0803f) (w 0xdaa038c63d0a26 0xe9c1b541d593ee 0x2ecc18381b302be 0x24f464f8ba88367))) (q (q (w 0x2f3428185130aaa 0xb5601f81b3111a 0x2df44cc84951859 0x7b418581d7114a) (w 0x196c08a8cfd054a 0x229c135800b000e 0xefc25e42d9807e 0x1ec40758132864f)) (q (w 0x229c1c8c4710992 0xfc16c88a5031e 0xc2c01642d985aa 0x177c212869b0ebe) (w 0x502016c459072a 0x2da185c18f14a6 0x39429e8195193e 0x196c23884c90f62))))) (q (q (q (q (w 0xb64452801f114e 0x1c405bc03f05aa 0xd9420d800e80e3 0x45464f82a30a7a) (w 0x66c0c7839104d6 0x1c432d84c916fa 0xe8a038c0b7003e 0xfea16ac41b0b66)) (q (w 0xefc1f28c1700da 0x1b629e8c9f08a6 0xb6615d80850615 0x133c03688850479) (w 0x23040c882d505b2 0x1b62d483e9128e 0x1bf409385b30109 0x3cc12a82750e6e))) (q (q (w 0x2a5c0e38a350542 0x32c03682dd06ca 0x64432d88c10576 0xfa44a3818f1096) (w 0x2ea408a8cfc80db 0x1b416ac26310fe 0x1c449e865b031e 0xb52036c03f016e)) (q (w 0xcdc0a940718cb6 0x11e408a82a30172 0x1a6a05bc65b04d6 0x130c2aa8379041e) (w 0x83e26784c50982 0x14f4260855b0479 0x7c1078b0b00aa 0x65c34b420f8cb6)))) (q (q (q (w 0xd94107862d0c42 0x28ec1518cfd054a 0x62c05b865b07da 0x2a5a107c01f031e) (w 0x1a6211ec365146a 0x18c411e8c4d1672 0x196c107862f0c46 0x9a414d81d4841f)) (q (w 0xdac16d89f683ab 0x18cc2c785688537 0x119455c42d5897a 0x8440f2805705aa) (w 0x57c1b3829d0bc2 0x1a6427a855b0536 0x54432d8697189a 0x3cc00f818b031e))) (q (q (w 0x9410c42d583aa 0x9625e83790356 0x18b42aa855b0d1e 0x1fdc13b87b68357) (w 0x6ac0d042d9861e 0xdac19e815f053a 0x196c16a867313ee 0x6ae08e818f1512)) (q (w 0x1a6c2aa855b0049 0x57c1b3829d032e 0x6ac30f86210536 0x2dc0a8865b03aa) (w 0x47400f818b031e 0x110411b4025841e 0x12f41bc80090886 0x54628b85550ab6))))))) (q (q (q (q (q (q (w 0x158421c84190011 0x209c40f41ab897a 0x18c41388be83ab 0x220eac9dd03aa) (w 0x6ae0d5853d0bb2 0x6ac1fd83f705b1 0x26e20d5c15107d2 0x43e2e5810f0ad6)) (q (w 0x43e08782bb04e9 0x78c14dc3851761 0x43c49b859f12d6 0x1bdc51289e3130e) (w 0x6ac26781d50252 0x9540a888930b96 0x2a5c0da81c70542 0x9416e836506d2))) (q (q (w 0x2dc10780f3023a 0x64403880731512 0x7c33e818f0316 0xfa432d806d08fa) (w 0x1c6220860e804b 0x230c039c0b50281 0x64441580630336 0x25540c7884d019a)) (q (w 0x9403680c30b62 0x145c60f8ba6816f 0x278c0cb869b09ea 0x5043f4805d00b2) (w 0xa2402f801f18be 0x213406681911056 0x30c2d88955031e 0x43c2d3894c821f)))) (q (q (q (w 0x16c405b892d016a 0x1b4061819b1186 0x16c44aa40b5804a 0x2d411e80f304ee) (w 0x63c426819b1186 0x9603680c3004a 0x1b405ac0c3114d 0x133c19340b7804a)) (q (w 0x94458410f8a7a 0x28f20a8c0b707d2 0x228c45481979902 0x94036807b107a) (w 0x6ae28d84f502a2 0x1a6c24385cb0dd5 0xb740dac9e3130e 0xe1433081f10fd2))) (q (q (w 0x2a2444c88a31152 0x2f340a8806d00f6 0x6ae0c780250356 0x1e8a0eacaad1145) (w 0x7c43f9837f0dc2 0x175434d82dd0cc2 0x63c0a8807b1512 0x1b401281ab0366)) (q (w 0x940d581b31132 0x6ac0d9889883c7 0xbac0d3420f804a 0x11a43ba88270e2e) (w 0x12141c383810c32 0x1fa454589e30916 0x228c44f84270cc2 0x17c00f809f107a))))) (q (q (q (q (w 0x15ac0a8807b0512 0x146c544851709ea 0x940d581b303c6 0x6ae107806d0186) (w 0x2ada016c5170059 0x43c27a80f308ca 0x27c2678609098a 0x6cc544802d03c7)) (q (w 0x196c012807b003e 0x63c03681ab016e 0x6ce03d81e2805b 0x78e05d8bab1511) (w 0xf044558565189d 0x188448a420f8752 0x83c58583e50c5a 0x3d43e286d50e42))) (q (q (w 0x15c02c805d01e6 0x19840a08c930fce 0x227c4548249103a 0x78c0d9851708b2) (w 0xd740c8818f005a 0x9403d801f0512 0x2dc0d584cf0cb6 0x344a00fc15100da)) (q (w 0x2d445240258b3a 0x2f640618bf0805b 0x1764f78a6e80b3 0xf32036c65314c1) (w 0x27a05ac439001a 0x2df205bc5090a2e 0x18744de415186ee 0x52e29b814a8367)))) (q (q (q (w 0x47a06ac61d01a9 0x150408f41e38316 0x8f63128b74841f 0x8f40d98a170d29) (w 0xb66002811e85ab 0xb6e08e811506ed 0x4aa185c2ef0655 0x14a00ac12f002a)) (q (w 0x1262187c1c10772 0x18c41f843278a22 0xf42c4432b8c46 0xee5df812f0076) (w 0xf632280e71435 0x39e31486310979 0xe461bc837b0979 0x2b21cac6c10f59))) (q (q (w 0x9a412643978a76 0x2b7c5bb84ae8747 0x13940aa43b9931e 0x263c3e28c291712) (w 0x1bdc37a842b130e 0x16044c4812f1422 0x2d9a1ddc3b10aca 0x2e221e0c46d0a4e)) (q (w 0x1bd4512898f136e 0xadc065812b0dee 0x8944ec815e8833 0x164a215cbc904c6) (w 0x9440f244318fc6 0x11ce01f88c288a7 0x1b224ac6c10f35 0x16cc3bd44a98a7e)))))) (q (q (q (q (q (w 0x10b41d683d68967 0x12de1e6819487af 0x17cc26ec3cd098d 0x194c35a86b70c5a) (w 0x139621c83cc89bf 0x1ce2274c2af1351 0x14fc56a44ef8d96 0x78e0f184c08a07)) (q (w 0x12de1fe8537096d 0x1ada01ec5150079 0xf340f184410682 0x15c20f1c53f0ca6) (w 0x18fc598450d9472 0x1af43ce451f84c6 0x30406886d48a43 0xa840ed8a928183))) (q (q (w 0x12620edc263044a 0x191424c45278992 0x18dc28a84988a5f 0x136626c84988a77) (w 0x1a8a2a2c53d0d45 0xfc4be454b8a6e 0x2d3c0288b368ac7 0x364524405184c6)) (q (w 0x15e64f18a25195a 0x15944a9821d06c1 0x1f9c3e287f30eb2 0x119c277898a843b) (w 0xd7e177835e89df 0x25641d8828f0551 0x159449388eb07da 0x16c19742a9806e)))) (q (q (q (w 0x16c44bf432f80c2 0x15fe37a81288af7 0x22d22bec57d093d 0xcc3fa457b8af6) (w 0x44c08c87ac8b0f 0x33f413481f68227 0x279c07e8cd68233 0x24ea2c6c0cb0576)) (q (w 0x64441b85b30b6a 0xbbc13c87370dfa 0x674065801f1302 0x1634475458f8576) (w 0x163e0ce88790b1e 0x2ac32d8049023d 0x131408783e50226 0x141c5eb8b8f1a22))) (q (q (w 0x164e265847113e2 0x14dc1ce8327171d 0xc9e32084710a7a 0x23442cac1af1169) (w 0xbc2c945bb8576 0x1904500839903c2 0x144c4fd43999296 0x209a2c9c9031226)) (q (w 0xbbc47585bf84ae 0x21640758981193e 0x2ec19385150a26 0x32a2247c48f11a2) (w 0x3ac04c800b08aa 0xc9c2b0818f0ba3 0xbc2c9848f0992 0x15840b585d08b27))))) (q (q (q (q (w 0x164c24784c9064e 0x15ec4a58595005e 0x111425f402f8732 0x11c42be43278882) (w 0xe64017894b0c82 0x2e42017c94b0992 0xf1452d4399822a 0x1314444448f8cae)) (q (w 0x14dc2838c868b27 0x63c0c2459588e2 0x2e63d680b902a6 0x15942ba8987094d) (w 0x7bc05c83c912de 0x130446881bb0a82 0x187431186450986 0xcc1bf8965033a))) (q (q (w 0x165423881331302 0xfc42c98bec8173 0xcc23885950172 0x8340b788588173) (w 0x23440dd858d03de 0x191424983f9083e 0xcc0ce8bed074a 0x44c47585b310f2)) (q (w 0xcc23880b905b6 0x25bc2b28cb08173 0x2e626480b88227 0x21642c68a3b11d5) (w 0x2e2c06f80af11a2 0x195c26183c90f5a 0x12440198471033a 0x67408988790172)))) (q (q (q (w 0xbc45a837f12ca 0x10aa057c94b0af6 0x23ac48188d10cb6 0x54e15a82bd0576) (w 0x22d405c8497015e 0x2be4a5857b005e 0x3062089c11312c9 0x2bc0a981130a82)) (q (w 0x125c019837f033a 0xbc45a80b90922 0x2e2057c94b0af6 0xb6c47582b51356) (w 0x252c01980af01e6 0xbe45a802f0af6 0x2e52019c6451821 0x18c46881410c8a))) (q (q (w 0x64442c88370b1e 0x1b0c481818b031e 0xbc081893b08e2 0x2be4a5857b116a) (w 0xbc0578b7d1301 0x244c481402f9296 0x252c264802e815f 0x6b41cc842a805f)) (q (w 0xaec48188d10c8a 0xad4475865b057a 0x15ec4a588b5005e 0x28340e687ac805f) (w 0x191411282a10173 0x156c250415384c6 0x3ba019c6450066 0x183a0b7c48d0b66)))))))) (q (q (q (q (q (q (q (w 0x157c49d8c2d0446 0x1f140b7849d09aa 0xcc1bf85750f72 0x256405584310482) (w 0xb7c4b785650c8a 0x57c0a9862712ca 0x16cc154893a8067 0x1f044c787c50ede)) (q (w 0x5be2b285750f72 0x1914250827b141d 0x9ec2be418586fe 0x6142d98a0f0ab6) (w 0x57c0a986270c8a 0x1eb40b781ad0352 0x57c16f896f0066 0x23440d481ad04c6))) (q (q (w 0x16ec15d88b512ca 0x1d2a019c289033a 0x19845d787e7065e 0x57c16f896f0aca) (w 0x249c0d781a912ca 0xcc45a80f30512 0x252c2bd802f12b2 0x32c177827882a7)) (q (w 0x26043f986e109ce 0x234462f819d007e 0x2162019c9590066 0xca0b7c18f0b1e) (w 0x15ec4a5802f02a6 0x22d40c5816e8067 0x1f8c05c415391a2 0x6b40af8a35053e)))) (q (q (q (w 0x54c32288b50352 0xce2bd894b0066 0xa0405cc0bb12e5 0x1fcc3a1829304aa) (w 0x191415a81050cc2 0x283c18e833910f2 0x23ac01789590af6 0x54e0d4894b0066)) (q (w 0x281425784330bd9 0x1fbc206838f07aa 0x1f5c4b781130aca 0x2f445786cd0b3e) (w 0x249c6498baf002a 0x86c4b28105033a 0x263c3f986ff0e86 0xad433087e70f8a))) (q (q (w 0x21642bd802f12b2 0x6bc0a987e3060a 0x21e2089c03311d6 0x63c42c818b0b1a) (w 0x23ac08988d1033a 0x2bc45a857b0066 0x15ec0178959007e 0xb7430a850c805f)) (q (w 0x278c4c38cf5090e 0x44e29b88648067 0x191423a80e10939 0x5be2d888b282a7) (w 0x6165eb83bf0011 0x130a0d7c5b11131 0x1407541bb830a 0x88e04c8bec841b))))) (q (q (q (q (w 0x9e622a845b0f6d 0x2b52154c4730149 0xf6a08dc65b0236 0xe8c1b542db876a) (w 0x3cc07e89d685bf 0x91454b83a6860b 0x30e40b383cc8673 0x18402d86ce82cf)) (q (w 0xe6636188ce871f 0x22621d1c0951319 0x2e9461743a58b66 0xed6022871c874f) (w 0x1c021e4c6c11171 0x143c200869b028a 0x5161808a290f6e 0x1b62f9854d00d9))) (q (q (w 0x120a200c2790ac1 0x2f9a206c0d106e6 0x454152442b8ca6 0x1dd2241c65b04d6) (w 0x4cc052448d8b86 0x124e28887b68923 0x124224bc1ff0aed 0x12460d788cd08e2)) (q (w 0xea415a8b05116d 0x1dbc37e83db0262 0x18c0c8881e8943 0xc407584a10792) (w 0xc60ac80bb06fe 0x23340188b7d0149 0x22da018c491035e 0xcc415a88cf0356)))) (q (q (q (w 0xc43f886610d7a 0x6bc46683a5117e 0x107416483c88063 0x20fc0d788cd16fa) (w 0x6bc46680a50062 0x6ae2f58342814b 0x13ca106c00b0419 0x1eda198c49919be)) (q (w 0x10021e4c5370a7a 0x100635e88cf0a26 0x1af420080bf119d 0xf24018883f08fa) (w 0x13240d788cd014a 0x28442cf807a8063 0xea445f84e500c6 0x64422f881f0896))) (q (q (w 0x65435180f30ac2 0x11c426489b10a7e 0x29601888d10ca6 0x298205fc63709b1) (w 0x19bc35a8c570466 0x124a200c63d0793 0x2efc37244918a0e 0x32c13b86e10f8a)) (q (w 0x212c3f987e7043a 0x1a6c16e83010cc2 0x24fc4fe85d90572 0x2b448283c917e2) (w 0x14fc32988850466 0x24f465c806d0952 0x1b044a4894b007e 0x87648489430d86)))))) (q (q (q (q (q (w 0x147219fc429067d 0x4b2105c2cd0416 0x32c426412d83aa 0x22fa166c8c303ab) (w 0x552143c0cb050e 0x3ec36741558b02 0x11ec33c40f581ea 0x255c35e895888f7)) (q (w 0x128623b8a7c8927 0xd62253c67715f5 0xd661318aa1108e 0x230446680031185) (w 0x251c06189548987 0x141c288809e89b3 0x1fcc3a1888a89cf 0x4c228ec7e7131e))) (q (q (w 0x24441a1455f8196 0x194c281457596a2 0x30423588448a07 0x18438a87190d92) (w 0x1034245457780b6 0x141c28887f6881b 0x1f6103807c8af7 0x46a103c6451419)) (q (w 0xc0c4ec411b8a82 0x32628880c88b1b 0x1a22c7c4d513e1 0x11dc2a540698cea) (w 0x14ee26b853a88ef 0xe8a041c63f0105 0x18ac25343a38a9a 0x14b62f4852c894f)))) (q (q (q (w 0x3e20efc63503bd 0x78c1e740f986de 0xdbe15d8c9283c7 0x233a019c0d30065) (w 0x57c17143cf81a6 0x152e33a8a3285c7 0x2b1a2c9c4550891 0x24fa2cac45b08aa)) (q (w 0xeaa2ddc94d0186 0x170e098812f0202 0x16c36b83ab03e9 0x15ca0fac5c300c2) (w 0xab413a43ab83f6 0x45426e45c384ae 0x23d226ec65b0016 0x174647f88f30006))) (q (q (w 0xa4a2efc2ef1369 0x1a8a161c2c50586 0x1d82162c6530a7e 0x253a2fec5070a22) (w 0x16c44554601807e 0x182629e89168c07 0x1b0447c460b9a26 0x1836301896b031e)) (q (w 0x323c25e84590799 0x18b431283f50ac2 0x14fc306896e8c57 0x182c28d826d0c02) (w 0x9b6300851b0296 0x34aa305c2bd085d 0x2ec06988c70c7e 0x25040c788f90c16))))) (q (q (q (q (w 0x24c40c6882d0992 0x25ac300826d099e 0xfc459426d8c06 0xdcc1c782da8c03) (w 0x11a423583d70eea 0x119c4e98b8885b7 0x5fe0bf80d486e7 0x186a301c51518d9)) (q (w 0x97405386f30596 0x171c38a86e30d92 0x1d745d8801d0406 0x25f200ec9870aca) (w 0x2002053c16f0006 0x16741e842cb96c6 0x147601c851c87a3 0xd22305cb0f1525))) (q (q (w 0x122c242846908d6 0x11ae1318a588693 0x1792306c5b3114d 0xf7210bc2170846) (w 0x1f64377838f080a 0xe62202c5ed0fae 0x263c2dc442388e6 0xe7c24d45b99322)) (q (w 0x18d651b8c688bdb 0x158209dc24f0275 0x18840bf424f8c0e 0x181e2cf889882ff) (w 0x171a086c10d0d75 0x211403085770c2a 0x14fc35b45778262 0x278c4c385768c77)))) (q (q (q (w 0x3343f987e90dfe 0x20fc4608a8f0cc2 0x51415e8401120a 0x14fc2fa84e105ea) (w 0x12a40368655117e 0x233c46883a508e6 0x233445d86c30d82 0x6544614647835e)) (q (w 0x432327c3a9117a 0x16142c485e7037a 0x3fc257410d8caa 0x195e0798c928b13) (w 0x12f444c85b303c5 0x12442618c9f191e 0x1adc67b85f30c5a 0x195430385550ab6))) (q (q (w 0x233c35e88d10682 0x233432388b9003e 0x1b745a6465d835e 0x133c0de88c5151e) (w 0x18bc2b08b370b52 0x18ec584853f0bce 0x23042618a890a02 0x9e41a08607118e)) (q (w 0x234441f865d00d2 0x6bc46688cf0d7a 0x191c45c801f031e 0x1da45fd84248987) (w 0x17cc0318adf0f6e 0x193c10a82130bce 0x2d9417986b7117e 0xd0432a8607118e))))))) (q (q (q (q (q (q (w 0x64440f806904f2 0x1af44688251176a 0x6bc466801f119e 0x130c05288c301fe) (w 0x22e40c5885f0cba 0x273c637463b8c8e 0x193e46188c70bce 0x183c35985dd1505)) (q (w 0x16a446285650c9e 0x18ec29285430f6e 0x130c05288c301fe 0x231c1288bb516c6) (w 0x9e41a086550c0e 0x233c35e88d100d2 0x19740d788cd003e 0x22e40c5885f031e))) (q (q (w 0x230a13cc8990c8e 0x22dc292853f18ea 0x12a423944c384f2 0x2a2454785768c77) (w 0x5142b588bf1182 0xbd41d284e10802 0x22e445088bb119e 0x1a840d788cd04f2)) (q (w 0x194c29f85f30bea 0x261c4f187f30dfe 0x103c46641458fd2 0x19820a2c145035e) (w 0x6bc46682791142 0x23320a2c8b9028a 0x22e40a281af0846 0x51431d8398828b)))) (q (q (q (w 0x50c0d788cd1172 0x50e0d788cd1172 0x6bc46682b504e5 0x5164638279116e) (w 0x20fc08786ff050d 0x64424887f31926 0x11c43308305031e 0x129432984c9014a)) (q (w 0x22dc0d788cd056a 0x29623e88d104f2 0x1a34044815b02e9 0xea438987fd0b26) (w 0x25cc48d87f30fd2 0x199c18e85cb0cc2 0x1ac435b860f10be 0x272c2a1883f16ae))) (q (q (w 0x157424885150be6 0x233415a814309ea 0x9e445b8105035e 0x6441308bae82b7) (w 0x50c2a18097117e 0x22dc0d788cd056a 0x181c0a2409784f2 0xdc40e2417596ca)) (q (w 0x1b3423684030e36 0x225425784ab0f6e 0x149429c84c308de 0x2ebc00a851d02ea) (w 0x56c04b88bb1192 0x230c0828473119e 0x1fcc37f8143014a 0xad433087e7131e))))) (q (q (q (q (w 0x233413c88b711a2 0xe940a24097835e 0x230c04b86510cc2 0x233415a8143014a) (w 0x234413c88b7035e 0x324c07e885e812f 0x2960c78a890316 0xad40a180971182)) (q (w 0x9e445b81af119a 0xad40528142812f 0x9e445b81af119a 0xaa404b80311182) (w 0xc60d788cd012e 0x2eba04bc10109ed 0xa5c66740a580c6 0x4143f987430fce))) (q (q (w 0x5162218c3e8287 0x18fc19c8b710499 0x21f20adc251060e 0x82c307417593f6) (w 0x17cc22a86b7035f 0x142428b8bd90a86 0x19bc64585d509e2 0x17640d7869a838b)) (q (w 0x9863f18030835f 0x24b202ec05d147d 0x64441580a50c1a 0x62c43680fd056a) (w 0x9e600f88dd04e7 0x3f415a80a51259 0xc41668072850f 0x229c1288bb5044a)))) (q (q (q (w 0x1954306892d00c6 0x256432f827311ba 0x644415818f0d7a 0x6ba039c27912ae) (w 0x325c5ec85590aaa 0x29742a585ef02ee 0xe1421a41778cde 0x213445385b3125a)) (q (w 0x2b0401885f50602 0x6cc49e820b0c7e 0x176460d869b0d2a 0x253433782bd0a2e) (w 0x25643618957038a 0x6be03988f50d82 0x14e42848317162d 0x18140d942738cde))) (q (q (w 0x14e428486b7162e 0x298214bcca317b2 0x315c34d861d0c0a 0x8a433785390a12) (w 0x272413a42298416 0x1fba154c25705ca 0xaf4018827f033a 0x5dc4a781c5129a)) (q (w 0x18744f985cb0c52 0x82c1148bd91666 0x1b0c4ab81af052e 0x1cc47a86c112b2) (w 0xb3406c82a8859b 0x195460388dd109a 0x8a45ec8b330c3a 0xc741058a4d127a)))))) (q (q (q (q (q (w 0xaf411c81af052e 0x1b0c4ab86c112b2 0x2f620d7c07311ea 0x328c114c5090a2e) (w 0x48e5cc8d250246 0xd843aa87eb0cc1 0x256415e8a4d05ba 0x23d436189570d82)) (q (w 0x261c14d423980e6 0xd844968753052f 0x1a5416e85cb0b66 0x7144a6866f0d32) (w 0x1eec33042a98c7e 0x183c49685cb070a 0x15745ec85f30b66 0xaa4166c4f50a12))) (q (q (w 0x229c1638239127a 0x253c0e2894d057a 0x21b419181af02ee 0x256436189570246) (w 0x8e603988f50d82 0x7144a682bd0599 0x1b044ac86c312ae 0x6be0d7807311ea)) (q (w 0x24b4330821f0535 0x6bc34a85cb0b66 0x7144a6866f057a 0xb1c31f8177129e) (w 0x1b0c4ab86c112b2 0x1b520d7c07311ea 0x97414983a7020e 0x69438a87190dc6)))) (q (q (q (w 0x15cc2b881fb0042 0x1f9c3a189870f8a 0x19842b287f30fd2 0x27fc09e85cb0436) (w 0x25440d7893d0a26 0x7144a682bd121a 0x21b41918177129e 0x256436189570246)) (q (w 0x8e403988f50d82 0x3132083c8a70062 0x141417985f514ce 0x18fc5cc810711ba) (w 0x1b044ac866f0062 0x1cc47a86c312ae 0x15540a38bd8820f 0x8a41e4866f0a72))) (q (q (w 0xe1449641239666 0x1fa445385b3162a 0x7144a682bd0cc2 0x1b044ac86c312ae) (w 0x36416e807311ea 0x1a6c180884d020e 0x2ccc11482f30bb6 0x1954091863d127a)) (q (w 0x1b0c4ab86c112b2 0x10420a3c07311ea 0x41c03988f5057a 0x25344968385127a) (w 0x255c3608959038a 0x24f403988f50d86 0x213406cc0d90c1a 0x176434d82dd0602))))) (q (q (q (q (w 0x24f40a3853917b2 0x2ccc11481230c7a 0x256436189570caa 0x41c03988f50d82) (w 0x23d417280d88247 0x36623e810700e6 0x21340c383b710d9 0x41c03988f501b2)) (q (w 0xb441398bd881b3 0x202462b81f71946 0x18f42898a4d1836 0x48c46e80d9127a) (w 0x255c36089590cde 0x48e03988f50d86 0x16cc43682871055 0x32bc4538187031a))) (q (q (w 0x237406c893d149a 0x48c0f685f50a0a 0x25644ab810704de 0x1cc47a86c10d86) (w 0x2b629c80ac81b3 0x2f2a083c3070061 0x19143f18431040e 0x2c3c04482368247)) (q (w 0x1c4c507825102f2 0x31bc3cc85e70d4e 0x17e443b8b2b159a 0x26040af829f01e6) (w 0x98c3d38b370b1a 0x24e41d88645094a 0x16a44b185650b66 0x10120a3c03f12da)))) (q (q (q (w 0x225c21986ab08da 0x2b7c3b784af095a 0x1f9c3f8891b131e 0xad40298661037e) (w 0xec40a388e9020a 0x25d44b685b31272 0x2caa0a3c03f1246 0x5de01f84a50316)) (q (w 0x69621880bb0641 0x48a0d7c2b50c8a 0xb8a0e2c1d10396 0x6920e5c2630b1a) (w 0x19140e588e9056a 0x5461541a5807e 0x12bc667846f008a 0xad408285811246))) (q (q (w 0x168c0274015931e 0x1aec11b84a70886 0x5dc32883450bf6 0x86c12080150a4a) (w 0x1f9c37f81a503da 0x23a415a86610fe6 0x191425281c50396 0x14941f54015807e)) (q (w 0x1f9c0a18ccf1302 0x6f44b6866113aa 0x8b401f82b5020a 0x1160d78015028e) (w 0x23a40e381cd0245 0xfc00a8147008a 0x11dc2a2800c802b 0x13e16981f6808b))))))))) (q (q (q (q (q (q (q (q (w 0xc2091c5110bd9 0x16bc4d041438632 0x255c0538948828f 0x6960f3848a82ef) (w 0x6be2ef87330abd 0x21220e2c22d03b1 0x8cc2ff41cb831e 0xb0c11081ea83a3)) (q (w 0x27e20f3c2950526 0x16cc03d41eb8a22 0xa7c165811883f7 0x4660af865b1792) (w 0x2d8c18d82cf18d1 0x88616f8534843f 0x240928057175d 0x7ec29e85370972))) (q (q (w 0x63c08c80f3099e 0x10842f24125803e 0x18d4131821e8453 0x7c1b4860f0b3a) (w 0x654291421f88be 0xff4116c53d0e9e 0x8e62ff8a5107ea 0x9761df853d0891)) (q (w 0xf841f189ab0069 0x240898b0301e6 0x177410b821104ba 0xcf404d82390c1e) (w 0x6441b3815f0682 0x62c32d80050442 0x167400f818f03f6 0x26e26785b308be)))) (q (q (q (w 0xd8c10a82390c1d 0x117c00f815f067a 0x7b411c425d8cb6 0x117c00f860f043e) (w 0x49463e421f8cb6 0x49600f82150452 0x63c12e8369043d 0x1adc3178634843f)) (q (w 0x196c1a0853f1612 0x87c2d381248473 0x167411c865b0442 0x169c04d41258b66) (w 0x63c11c812504ba 0x8b204dc59d0b66 0x4961fa83fd077e 0x229c10fc0031149))) (q (q (w 0x8e604d822d8b66 0x144412ec3d11989 0x117c1fa823909aa 0x2211cc09b000a) (w 0x9ce1a080691946 0x117c004850704b9 0xb5a12ec4d5000a 0x1af443b428786ce)) (q (w 0xdbc07f88b50527 0x2ec07480310926 0x85c2f28211006a 0xa1c30785a707c6) (w 0x117c220818b15f2 0x16cc00f8273000a 0xd61cd825d0b3a 0x1bfc607829310f1))))) (q (q (q (q (w 0x36402b86610fe6 0xd41f2818b003e 0x117c26a839b03f6 0x34c545403584e6) (w 0x2564001894a80af 0x8e401a822c842f 0x1af410b40358136 0x85e00f809b82ee)) (q (w 0x8e642680031095 0x328c5ec800317e1 0x85e10b834100d2 0x19843f986ff11f9) (w 0x98c3228c5c84bb 0x9cc4af803084e7 0x16cc2d3825d0176 0x12c024829e84bb))) (q (q (w 0x62c0c7825c8097 0x7ec01a860d042e 0x2c14089818483f7 0x85e32d84cf022a) (w 0x47423b84c50019 0x12ca12ec65b099e 0xd40fd825d042e 0x18c408e89e883f7)) (q (w 0x36a12ec4cf17be 0x57c19e824d0bba 0x27d412e80db866e 0x9361fa845f023a) (w 0x26c415183f501b5 0xfdc135811508f2 0x133c22f8581049a 0x167445540db8cb6)))) (q (q (q (w 0x7aa06dc0db0b66 0xc4a041eb89aa 0x144090424d929e 0x62c05580990aa6) (w 0xfd40c780c903d6 0x2e7c018425d87f2 0x97612e822c84e7 0x163c0eb822f0e0d)) (q (w 0x11d42d9859d0332 0x2d3c075820d04d6 0x7ac0c585530682 0x974116818f0192) (w 0x7ec1fa83f901b6 0x1af449d4035806a 0x57c0ed865501b7 0xc413186450b1a))) (q (q (w 0x63c42488a30b16 0x21a4496801f1272 0x228a0ccc0350316 0x13cc0a781ef05c6) (w 0x1dfc532861f0c46 0x1d8425b8537193e 0x196c022811b0bfa 0x36a0ebc4710992)) (q (w 0x123c64f819503c6 0x24e402281d70a7a 0x11c4264865b003e 0x14fc06d41d7831e) (w 0x75c22d85110ac2 0xd449c81990992 0x2ed406d4199803e 0x196c00f8939044a)))))) (q (q (q (q (q (w 0x287206dc003125a 0xd04584862f0cae 0xc415d86bd1276 0x2a74451825101b6) (w 0x24b400f8939031e 0xd40cc892b0006 0x66c183817481b7 0x5dc00a88b282eb)) (q (w 0x1844113401592ae 0x66659b836b141e 0x3a0cdc03f04f1 0x2a4424341d788f6) (w 0x237c54886eb19b6 0x1bdc27a81b483b7 0x21320dac13115ce 0x17920f7c84b0186))) (q (q (w 0x1b842ef41fb842a 0x228c1c288a4842b 0x8b60828c22844f 0x32f212ecd291165) (w 0x9e61ec80e90b0e 0xa1212ec25d1139 0x1ac404a862f0afa 0xa1e07e812e812b)) (q (w 0x75e0eb800d048d 0x4ba123c2ad1329 0x13bc4534085810a 0x1ccc2e1412f914a) (w 0x5fa149c2ad0256 0x35630f80d50386 0x151c086417f8a7e 0x3fc3e2885d06a6)))) (q (q (q (w 0x26bc3c2861701e6 0x1ec2808ae506be 0xec4061816f08ce 0x436069859b1156) (w 0x4b20e1c0ff12f5 0x12b43cc86ff031a 0x1ec086883d0386 0x22ac1d883d308ce)) (q (w 0x4aa086c0d30b36 0x12b43cc86ff00f6 0x22ac1d884670386 0x155c440412d8b36) (w 0x18e450382631542 0x4b405d80d30062 0x70e29b809e825b 0x282a151c70f1425))) (q (q (w 0x1adc66985250c5e 0x20f2154c3410c92 0xbe43e68031042a 0x17d4502825504c6) (w 0x1ec15485e70c6a 0x8844558565028e 0x77c459859b0682 0x198c0bf41df8c92)) (q (w 0x51c32483d30b36 0x1cdc3718042842b 0xd340df8227070e 0xb841768a8506e6) (w 0x4bc23380a701a6 0x1ec44f88a5005a 0x41412b83d3115a 0x2292016c8a70762))))) (q (q (q (q (w 0x192403d8af715ae 0x22ac0a388a70762 0x22a2021c1d30b36 0x10c44d85a503be) (w 0x8546614043914e 0x2ab44c440438086 0xec4298810b0322 0x133444d8c4b114e)) (q (w 0x166c455807b1486 0x42e02188b5028e 0x229c28083e91165 0x102c556883915ce) (w 0x9240c78191107a 0x22d40a3835d00f6 0xe1408588a50086 0x22940a385a51152))) (q (q (w 0xe7424c40438216 0x26342208a608217 0xa8a097c6530a9a 0x194c238812f087e) (w 0x4be337803f114e 0x127a0a3c9290061 0x2920e9c61f0c5a 0xd7403d824901fe)) (q (w 0x3f405241df914e 0x6440ef881c842b 0x77e02188b11146 0x77c28180f30149) (w 0x22c403d8191103a 0x77e45188b50086 0x226c5cf84810061 0x228c03d8063042a)))) (q (q (q (w 0x229400188a70a7e 0x77c45a80431162 0x77c0c8881c83bf 0x5ea0efc35d0492) (w 0x36c44d807b0816 0x63c1ae824907a6 0x88602188b103be 0x194c63e812509cd)) (q (w 0x2cfc01841258a7e 0x183c4d2817b0422 0xc7412f836706ca 0x84622f8ca30be6) (w 0x14e404f80b903d5 0x229c10884e716ca 0x229426a812f024a 0x226c124818f0442))) (q (q (w 0x22d40ef83d301b6 0x10c458835d00f6 0x229c35e86008173 0x49602188b10172) (w 0x22c403d840b1925 0x4fc309412f8086 0x3f409788a50172 0x10c45880351136)) (q (w 0x77e0c7818b10ba 0x139c0ef81c316c9 0x63c07e812f114a 0x10c45880351136) (w 0xd6092818b10ba 0x4bc45285130c25 0x1d3c02188b10172 0xd40c784c501e6))))))) (q (q (q (q (q (q (w 0x15b45514035824a 0x1fcc37086170c2a 0x49606987e913c6 0x136c26a821f1161) (w 0xf601e8030825f 0x22d42d7817f1495 0x19341f488b30d7e 0x10c44e859b09a2)) (q (w 0x434016889a8387 0x229452586390062 0x16bc451859b1156 0x22cc44e86bf116a) (w 0xb64538043007e 0x1cb411f85cf0755 0x1ee41b083b3110e 0xc8c2dc87510dea))) (q (q (w 0x62441e825d10ba 0x6fc0318aad031a 0x41418780530776 0x10c44e807b113e) (w 0x22ac2b288b30762 0x139c127410d8b36 0x151c1a981690d6e 0x20f40c68aac82d3)) (q (w 0x217407f84190776 0x226c503803102d2 0xb42d288a9021a 0x1ec44f85af1146) (w 0x1afc45a859b1156 0x2274453803f1166 0x63441e402d8086 0x278c5598c25103a)))) (q (q (q (w 0x1ce43cc87930dfe 0x22ac1d8807b020a 0x229c45284670b36 0x21742da87a0821b) (w 0x26bc3c780ff0dfe 0x20f4205850115ca 0x2294086889b025a 0xb409784d71146)) (q (w 0xfc45986bf116a 0x166c455807b114e 0xb60e18043113a 0x27c021c45b1489) (w 0x22d40a5853f00da 0x22c436186c11166 0x85440e410d805a 0x226c45181910492))) (q (q (w 0x1af4459801f006a 0x1ec086889d0172 0xc201ac02d1162 0x1a6c16e83070b7e) (w 0x216c28b85d90816 0xfca086c01f1136 0xd2427f84f903ea 0x227c41e840b012e)) (q (w 0x63c21388ad00f6 0x1fcc3f486ff13c6 0x226c451807b0cc2 0x261c2864097803e) (w 0x89c41387e905ba 0x95c0698c5f024a 0x285464580311152 0x25c04f86710a12))))) (q (q (q (q (w 0x227400f889b021a 0x2294267807b0d82 0xb445880350992 0xc41138032812f) (w 0x229448280a91152 0x19843f480b70cde 0x32e444e823300da 0x25c45a80b90952)) (q (w 0xd426484cf00f6 0x227201ac02d1162 0x1ee36186bd0172 0x22cc01f8035114d) (w 0xb601688b100f6 0xd62fa84a30d65 0x59a03dcc710b8d 0xc204bc3fd0a92))) (q (q (w 0x6a4018409f84ce 0x2de13f80308153 0xc205cc2830061 0xa04018410d8362) (w 0x4be17b8030825b 0xc20b3c3030061 0x9f40184169850a 0x3ae13780ea8353)) (q (w 0xc2071c0e30061 0x38401840dd81ba 0x3a6074803081c3 0xc20d8c63f0061) (w 0x6b401841c38c8a 0x77e1318030835b 0xc2108c26f0635 0xbfc018421f84ca)))) (q (q (q (w 0x89e13d80308443 0xc2119c3130061 0x26ec01842498622 0x9765498030849f) (w 0xc2131ca990061 0xbf4018426594f6 0x9ee5a7803084cf 0xc2014c0290061)) (q (w 0x299c018427d9542 0xa065a3803084ff 0xc2141c26f11ad 0x1f6c01842859756) (w 0xaa62a780308547 0xc2077c0ef0061 0x301401842c39076 0xb2e50a8030858f))) (q (q (w 0xc2166cb8b0061 0x9bc65742cf99de 0xb4e5a5803085a3 0xc216bc8130061) (w 0x9bc5444225844a 0xb8e137833a85bf 0xc2063c0c70061 0x1a7c01842ed87ce)) (q (w 0x20e041803085eb 0xc2072c26f01c9 0x4f401841f383e6 0x2661378098827b) (w 0xc20a9c1530061 0x2bfc01842f78a5e 0x81e103803085f3 0xc2111c26f0445)))))) (q (q (q (q (q (w 0x147c018405180a2 0xbfe13783ce85fb 0x832180c3590061 0x11ac018420d84de) (w 0xc1630580308607 0xc200ac0150061 0x5d4018415b82b6 0x76e13781da82eb)) (q (w 0xc2137c2790061 0x18645514031812a 0x5e00c8017090e 0x28f200cc0d912a9) (w 0x172c27a829b145e 0x178a04ac6970d32 0x18ca13cc00d0012 0xb210fc677043e))) (q (q (w 0x4d436443078b62 0x190408543118e2a 0xeca085c4c908e2 0x14f42bd43139306) (w 0xc666368934862f 0xc6e5d887bd0911 0xc8623884cb1709 0x2d9219cc53716c9)) (q (w 0x1af44b0433b8a7e 0x4fc1c98963017e 0x2d9429e8537158e 0xcec0f0847112ca) (w 0x1af419d8902827f 0x24041c980bf11fe 0x1cd20f0c47117ee 0x11c41c980bf0d7a)))) (q (q (q (w 0xd3606d897c867b 0x2fc5fb83d3067a 0x25fa19ec4710726 0x2fc1e9833d01b6) (w 0x163c30f8b090726 0x187c532433d88e2 0x11c44bf89211612 0x2f7c1e980db1486)) (q (w 0xd321acc4cf08e2 0xd3600f8a4307a6 0x1cd41a686bd06b1 0xcf410b434d9486) (w 0x190c4bf433d869a 0x78405f8913069b 0x85c29f8bf70726 0xcf423884cf193e))) (q (q (w 0x1b0419d8980842f 0x1b0c19e81e117ee 0xcec1a6833d03c2 0x2fdc1c981e1017e) (w 0x64a0f0c33d08e2 0x2429b856108c2 0x43c267811b0c06 0x78419e84710cb6)) (q (w 0x78631b84d28237 0x1af40a8c1510f39 0xcec3d681e11242 0x133c2388bdf0236) (w 0x1af44b6411b842e 0xcec4b7421797ee 0xce40124217842e 0x85c4b540258e9e))))) (q (q (q (q (w 0x11c40128393017e 0x304c63140258b3a 0x1f240d542178786 0x1cfc0cf8139026e) (w 0x1a0407e8a570962 0x1af443b88570666 0x23a2081c10304ae 0xaec08181ab85e2)) (q (w 0x14843d641038002 0x7ac5fb8c6d01be 0x11c42c7861d042e 0xcec26784590726) (w 0x318c662809885e3 0x40c2a080c88673 0x100c08d83390752 0xcec05d82f717ee))) (q (q (w 0x11c42c7861d027e 0x7ac26784590726 0x271a012c2f1004a 0x1cc44c886810d7e) (w 0x215415682570bbe 0x25f44bf88e70632 0x2fc5fb811b004a 0x187410b833b05ee)) (q (w 0x11641c984710b1e 0x322012c1eb099e 0x3a012c0250a4a 0x3ac26284bf0662) (w 0x18743128a650132 0x2fe0128471099e 0x11408f81130375 0x2d0c00640c9899e)))) (q (q (q (w 0x40e1e184cf098a 0x40e08184bb16c9 0x1874532849906ee 0x46c23884cf0192) (w 0x2fc4324113804a 0x2ac262800f0a6e 0x94267800b02a6 0x44c2a08b648017)) (q (w 0x40a005c00b017f 0x63c24a4103804a 0x194c08189210f5a 0x37c2678c6d0c9a) (w 0x61c06441038016 0x11c400580df0206 0x1eb2005c0250236 0x2cc27940c98d7a))) (q (q (w 0x2fc007853710ca 0x127430e861f021e 0x11c426780250016 0x962d9802c8017) (w 0x16cc45a86131161 0xc840f0800b0a26 0x2fc2d984e6817f 0x7f41d5400b8016)) (q (w 0x19d42a486b0817f 0x29545be40df8ca6 0x40e00589990f62 0x2152053c0c3014d) (w 0x1cec095410f8472 0x28944f180ce8227 0x20143c48484819f 0x46e39b86e10f1a)))))))) (q (q (q (q (q (q (w 0x1ada09fc0d90779 0x340c05741bb84be 0x267411688dc815f 0x7ae082829283c3) (w 0x25520fec0e10171 0x6f41c64217807e 0x34c2da422d8256 0x34c3c080568473)) (q (w 0x2d2178c7f30dc2 0x18b425e85610c56 0x14ac29983f2816b 0x11a41c08c7085ef) (w 0x12142458021034e 0x1fa44f180d300ae 0x29bc02084e88043 0x6142f983a28083))) (q (q (w 0x32e42d6869a80af 0x125a0c2c51b0952 0x30446541a7840a 0x2acc2da8bbf01a2) (w 0x816119869a8183 0x75a18cc68b0915 0x15a410f8a8d0a2e 0xb5c2f783570792)) (q (w 0x12a415182a90362 0x75e29f86531666 0x289a151c0cd0aed 0x28644f343218a2e) (w 0xad40bd4331947e 0xcee06180728673 0xb6219ec35b06d5 0x66c10b4007800e)))) (q (q (q (w 0x1c0c395895485b3 0x78415682dd0dd2 0xb21abc18b0512 0x6f411b82418482) (w 0x1bd418e8991052a 0x19cc0fb812b048e 0xa564cc86990bc2 0x111c22281e106ae)) (q (w 0x95c14485250a7a 0x144c0c582ad0c7a 0x144c12b829486b3 0x8da14ac2ad0c7a) (w 0xd941b48a97045a 0x95c14481e1052a 0x12fa116c18b055a 0x10e411687b10132))) (q (q (w 0xd642b0843d0876 0x8b605d8513031e 0x1a641ab84551105 0x8b41c5862d08e2) (w 0x18f41fa80250176 0x5344e3422d8a26 0xab4381897f12aa 0x53401f81d4829b)) (q (w 0xb741b283cb0dd2 0x1194238869903c2 0x8b424e86270c5a 0xd74144818f0316) (w 0x85a0a6c5130c7a 0x66c0a684d70992 0x25520a6c14d0992 0x91a0cdc93718ce))))) (q (q (q (q (w 0x2a944bf8a6d063a 0x14f406986db01fa 0x7560a684d9128e 0x85e06183e90741) (w 0xc74337854306e9 0x5344f587411296 0xfa40c7893d03de 0x5240ea814d042e)) (q (w 0x7560a681d5042e 0x329a10bc14d0291 0x75410b8339031e 0x10bc40d4217829a) (w 0x75415681910316 0x34c19c821701a6 0x1b7a10bc1d5042e 0x15c423f81e909c6))) (q (q (w 0x24bc09281a3174e 0xb2467c81010b96 0x209c213884903ce 0x1fcc3a1833104ae) (w 0x19843f4898713c6 0x34c0ea8933055a 0x19f41ae814d1256 0x2e9a0d1c025042e)) (q (w 0x3dc5b9899b080e 0x50413b8039002e 0x7fc37089e30346 0x209c19887f30fd2) (w 0x95c14480010cc2 0x75449982ad084e 0x9410b892b01a6 0xfc1de4039829a)))) (q (q (q (w 0x68e29b87f6829b 0x29b20eacaa5128d 0x271a0f3c53f04be 0x79c4bf835d03aa) (w 0x53401c86f10412 0x183c2c882d483ab 0x83404c82910bb2 0x4cc18682450fee)) (q (w 0x132408181a10296 0x75431e87b108e2 0x53401c80250de2 0x16da0a6c14d07d2) (w 0x116c1b4860f0be2 0x68628b85d90d36 0x1a6c16e8ca70f2d 0x1b8428b85d910b6))) (q (q (w 0x53415786610fe6 0x21ac340894a83ab 0x2b65f88397015a 0x21bc1c281250ae1) (w 0xce43f4898710d2 0x9434d89fb0b96 0x1b844c582dd01a6 0x53415786610fe6)) (q (w 0x142419c827883cf 0x34c0a6803903ce 0x1d0c0ea80ad0316 0xabc01c86610fe6) (w 0x8bc17140ad829a 0x30b40fb806f0c1e 0x8341c581a1082a 0x64417d830d06d2)))))) (q (q (q (q (w 0x40c099814b01ca 0x2df43d884710992 0x144c01f820900e6 0x940a6865f015a) (w 0x64404240398072 0xbe44a382b5191a 0x216012803907de 0x21604280fd0291)) (q (w 0x2b604286e905b1 0x106c0a9804506ed 0x2b45be87b10992 0x144c16586250c5a) (w 0x21601c8107010a 0x189429e848f0169 0x83c11e40ad8c5a 0x2400783790722))) (q (q (w 0x18b405685d9008a 0xa24165869b0c4a 0x52c01c8107004a 0x32a2056c555008b) (w 0x34004800f023e 0x6c4083812c816b 0x13f426040e5813e 0x242c4344133820e)) (q (w 0xad45bf81410293 0x24dc04a896a829b 0xc740a6896110aa 0x18942788133141e) (w 0x39405d80ab0982 0x6c40838479091e 0x13d4042803905f2 0x2b405a81910a36)))) (q (q (w 0x940a580450a2e 0x39c09640ab8512 0x2ac07683fb078e 0x11f401c81b1020e) (w 0x2b405a851b010a 0x940a580450a2e 0x71422940ab8512 0x16dc50781ad0052)) (q (w 0xf140ad860f0baa 0x1400384bf064e 0x2b405a84550156 0xbe408380250512) (w 0x11428b814b0072 0x458316 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1491011),(1,8120885333),(3,100066162565253),(4,119860593524869),(5,14430150857),(6,119860593524871),(7,119860593524883),(8,702641815212294172),(10,9298122889581065871412),(11,841892317138367636626013757445),(12,16644751446),(14,38093843182739268985885863052838688003052408053766),(15,16980123831),(16,513163423616188120063032123501390837751852),(17,126034243265919892595023877),(18,201),(20,103363288014900),(22,168),(23,139649050722388),(24,347128892969724888748794257529934626062388),(25,1032518465439120077289545015349),(26,9408965512754483560623),(28,139101173375029),(29,108209191496116882018598919),(30,118211795460148),(31,2072663),(32,93696215411453565665189895),(33,139103120851149),(34,1139529467410522167),(35,129659876868988179732037639),(37,104465886683271),(39,138001394286764),(40,1148524020133584948),(41,3800421130838414385190),(42,1035941177416278183),(43,77077064753744478157242569),(44,9335034403677772824780),(46,4464391319804625461286),(47,7181353014),(50,2535556246633138652919300956389398),(51,140201625657519),(52,140202430963895),(54,140204712845519),(56,1062963875161890992),(57,117660697174102),(61,484579704815126555527389039494553881968644),(62,1207024624592855044),(65,9335083946570933411892),(66,139101173612599),(67,113950666802074986660429879),(70,38365811920806453636391324482660539411576364630033),(71,389300641935232441916208542080267184160785),(74,5132068673494926743586491247173661),(75,77078097834465200302645448),(76,702644564997996597),(77,1144052858180239481),(79,12013690932),(81,1116978477548609557),(82,544975690844520465),(83,8322211925),(84,95119098552372),(87,139654889734265),(88,7969961830873688367239),(91,1098981675118133300),(92,1098976176620339252),(95,1603336999258169389),(96,3992214523903792172986605242658776477795131409),(97,16979255381),(98,981897982156128310),(99,1031427681043161140),(100,9371603588666186768505),(103,126033911278573611454472212),(106,631423778013390785985061249224),(107,126035128804232467466305562),(108,14362288214),(109,106115153993800),(110,86321663205428),(111,140203706245335),(112,117107988783156),(113,86321663090740),(116,117107988668468),(117,702643465285042229),(119,8412688192242478899252),(120,1878069770868924493),(122,1787965338030366724),(124,6247229771624791176886891294375942),(129,139102651064508),(131,139101174472756),(132,16643981412),(133,8449599697538193727694),(134,95118292983860),(135,1117010369560412188),(137,2213861519564692701204),(140,76170259604968678054133910),(141,93394131737687874129592340),(145,972894631258914949),(146,13909299949570896625717),(150,1098981675118002228),(151,106115557187636),(157,12483698833),(158,139102986289204),(159,1753174),(160,66524211740680),(161,9408969986661927780404),(162,126457260597391),(163,1098981675117879348),(164,900806796556615689),(165,139102919524567),(168,7933059298689079607420),(170,59485508650031222213458178638443257922),(171,1396149973036736543),(175,106115691372716),(178,4464494909193795837981),(179,106115557072948),(180,9002857882567748780084),(182,995412075881840772),(183,16913473660),(186,1139531664957300788),(187,138552828133500),(189,544966344928649236),(190,105565331071033),(191,77078097902025242027155656),(193,113950666802074986861756471),(194,1148557009039843485),(202,1108007568553976006),(203,36573732700023321725960221),(204,77076142299432357350228102),(205,846825948168123464490605592598),(209,9150589481488167305336),(210,901323111316264702221071253524),(211,1603336997245001773),(212,103365100077108),(213,1144052856032010294),(214,92919806599220),(215,4611938249146934468616),(216,16980549684),(217,139104798736604),(218,626454483118549452914977570824),(219,134702926586022),(220,1139532214645030940),(221,1148548761762930860),(225,16443416628),(229,109964115378204),(232,1144045712428351679),(233,1130522268021588116),(235,9408979013656351604788),(237,7221379687042859964890011155218485),(239,12282388532),(240,117659959279639),(241,5172583966638990025563275955159174),(245,391846156621488148),(247,1139528367697264668),(248,544982288719904821),(249,139102986395700),(250,123622995615123215393161271),(251,12483674284),(253,1135037413527748797),(254,9002970472558433034292),(256,12101446958458664452101),(258,1139540462862049332),(259,117110606028852),(261,12819341489),(262,85771907293237),(264,9298010295745312423989),(266,4464440859400526356497),(270,954829648368926785),(271,77078097897519442973646900),(272,139100906020916),(273,40546078795684046724134849727345754165),(274,9076667382909313032244),(275,103914923008052),(276,1135037413527888044),(281,139100905775156),(284,10330559527381608341521),(285,71632581495862568285667336),(288,12953460911),(292,139100905906228),(294,1035945576267456614),(295,134698496884788),(302,1098981675453677620),(303,140200686117036),(304,106115557081140),(305,7084401000295847854108),(306,1139511321575858228),(307,103915527053364),(310,139103657238630),(311,9003002018649833775156),(312,66526292402196),(313,1148539963723669556),(315,66524010487830),(317,1148524020133707828),(318,1098976177224319028),(319,139100905914420),(320,1107986125392363572),(321,1693492006477111349),(322,1139516820878950452),(323,1261038685680558088),(326,124825391327875844882767927),(327,1477236208014245893),(329,270246217768943636),(331,15385071002865149583433),(333,13134568225872584286281),(335,104465886920854),(337,484618588364562009499214416030353691410461),(339,2951807851953479925768),(340,1148557007630098484),(345,730469250679269289357985595398),(353,959364588843016244),(354,1148536666665402503),(355,1148536114761687092),(357,1139548159443738676),(358,959376132037197876),(359,135802303840308),(360,864795044049289269),(361,9335183005420361007156),(363,77078356052838589326934068),(365,3992279858616742088600209392421291999455887364),(367,85767611654165),(374,1139531664957014068),(376,113945870675636319490056228),(377,140202632208556),(378,139098758209588),(379,123315119551120690450546719),(380,16711868468),(382,9408979012556504358964),(383,1134975281522974741),(384,74357940782199408342237236),(385,968374536339898420),(386,73751596263959231871287348),(387,249),(388,1148555360443285663),(389,11363757365882650009629),(391,463918594133516295),(392,88556251396616849887117316),(393,84633957822823562935001108),(394,1148557005885464733),(395,9150589484787306242168),(396,102763306844201000429395988),(397,2535568626638510956890274725855252),(399,10330505474840029536273),(400,16980222140),(404,28412966764659378592407572),(405,972894631259168916),(407,1022569605905532875519182684169),(408,544965795038658580),(412,66524144721940),(413,1139528366421909589),(414,76773910835518201797124254),(415,13209409044479287631951),(417,1612349146651205702),(420,841831266642862133021270769670),(422,1144052860461187137),(423,93090424349583742872231965),(426,74357645706351824906617007),(438,80273342496835),(443,108311694327940),(444,109411205955716),(445,116008275722372),(446,124804368744580),(449,12684845207),(453,76472970778817538450620616),(455,1787969188669833225),(456,74357129233564148096352388),(458,9371603588666186735681),(462,1031444175731146949),(474,32039153918684608174850087),(475,382841706145816607),(476,1022615550695204518670360952854),(477,20937876489859058136833828507609120776),(478,14362280022),(480,12618144960200965808201),(484,9408979023553902657756),(486,1035941177416278150),(491,108210962383546307593183300),(500,16980582615),(502,968374537145360519),(504,9002984002601856114836),(505,15053020595190753755202),(507,112709740839044),(509,113809252466820),(511,120406322233476),(514,446471402992814812986318599794018071461906),(516,59153161081313119090358125309091921969),(518,841831266642862133021472489478),(520,36573142296112826927194132),(521,126035128835749417312296977),(522,1026935627428962436),(533,1148539965200146604),(534,1612345298024800335),(539,130568047225458517709733902),(552,32039854998555396720312336),(577,118209782268051),(582,2150158273491347520844867620093956),(583,1040450275608510671),(589,990910679573102740),(592,76473634987712128990503090),(596,140204713033943),(600,232751467802138580158089740310),(614,16711868629),(620,1139547059529613432),(622,569519521387309359252769267859),(623,631418941461494533986939224198),(626,1035942826683719814),(628,11437526295343385714710),(629,1148538865755807952),(630,139102919516314),(641,140202162692246),(659,9003002018100078592196),(662,4685936919365754150934),(669,1121513419298078877),(677,17114652891),(680,139102986404013),(689,136347764326487),(691,1139531116745236680),(692,15436906723),(698,110629920931005530200719430),(700,126033652947598134634520605),(701,1117014217918627960),(702,73752444949314404957331604),(703,226500871880712),(705,9076694401208206639236),(708,1540282755446259743),(709,544983387224662045),(713,1071978770998018190),(714,125358957011044),(716,136349978918942),(720,139102651064468),(730,1261048031596412945),(732,124824800923965350285336598),(733,1139536064413335652),(736,1116998269227999352),(737,1387141674270367764),(738,1842020080779714564),(739,107605171299158485925003268),(740,126034243319974085320441909),(744,1117010369560707136),(745,1639378441399271468),(751,11363757330148387864605),(757,314470321470415540720478142508),(767,1144045712428351662),(772,120960776331471),(781,1878068121400131634),(801,1135043454063018049),(805,1144050653183541313),(811,83021248528404),(822,136352394838044),(829,140200551833772),(832,1396185707164639263),(833,9150454324015550668885),(840,1130533811484336284),(845,139104060407996),(849,9076798002144061571207),(859,140203706269886),(860,9298185943824139460677),(868,1751936540138848260),(873,124824173590529663033212935),(874,1823994134176776196),(875,1842008532686258180),(876,9924825742699498405954),(880,3547445),(883,14352044320389790793794),(887,14499618272979467206722),(889,1396149973103861779),(892,3449113),(894,3514649),(895,3547417),(898,3416349),(900,139104663568468),(901,3547421),(904,136350113136656),(905,3547423),(907,3252517),(911,386578382959305066761281567924922548912145),(913,14942340130748496445506),(914,1783483730447679532),(915,124826092304153396034289690),(916,1819512527466643500),(917,28412966764659378592333844),(919,1396151622304153631),(924,1540278906820018231),(929,3547447),(932,3350841),(942,1603338098971279396),(944,981897982156275784),(945,12214632502),(950,3481929),(951,3514697),(952,3219821),(954,14610298737421724516418),(955,2213861519563753160712),(956,80273342496875),(958,1026900988382969956),(959,900800198816596040),(961,954843394345042004),(966,3514709),(973,864771401797632064),(974,1134987379439861884),(978,10367493555622657851447),(980,7084207323526202368121),(982,1143994578694602878),(983,963850593599782998),(984,139102651064453),(985,819735405523927094),(986,1035908187637710950),(991,3481957),(994,3383655),(996,3481959),(999,37480722203628425615786021),(1000,657604719426961424),(1002,188022595969055),(1019,1117012568181407864),(1022,3416445),(1027,3383679),(1042,4990042282019735149658621567631494),(1043,544968543817842708),(1048,139104060407869),(1052,4685864854622809874461),(1058,12544240880419607224340),(1059,1148518522240204950),(1075,711649014467035166),(1091,1823994134915096582),(1095,762647537207484560066054889492),(1096,75566940623003356736667826),(1097,139104060407987),(1099,1540287703248609299),(1154,140204712960220),(1155,9371972920119111884869),(1159,11363464597822077575188),(1166,140202498261199),(1168,1116972980930379896),(1204,140204712583327),(1211,1012738319093439253098075930628),(1217,136352327213109),(1219,3416421),(1220,3468379737511642185736),(1223,3383639),(1224,3383607),(1225,2287648496958237229064),(1227,1148557006959206557),(1230,100066162040855),(1240,1148536666665402518),(1243,1387154319325175837),(1247,138546787123230),(1250,136350113136704),(1251,136347495432222),(1262,1117002668415320073),(1263,1148518521434792086),(1264,1148518522240098454),(1265,3416405),(1271,3088695),(1277,139103590645948),(1281,9002983995448989761608),(1282,13208364209366475923529),(1284,1103491867922202676),(1285,4989943235028163120981304092057673),(1287,106115624304809),(1294,1148522370866495638),(1296,626472320050801672095499067524),(1298,3416373),(1310,12544240884268099248157),(1311,206716306645045),(1319,869275001425002526),(1330,9003002018649834406021),(1333,1535771458297954312),(1338,30528513198026485101936648),(1343,8412616123095850721344),(1352,8412616117598292582454),(1364,1265562078530797588),(1367,2793753),(1369,1261048031596429329),(1373,13208364209366677250121),(1379,1026940575633997924),(1381,1148548761762848927),(1382,12618144960200697258015),(1384,140203236188319),(1385,75566940623001156706558099),(1386,1108007568553975958),(1391,15237506057473788264470),(1392,819740899793092629),(1394,1531292598621872157),(1395,3394583752918037594120),(1397,4685887373722404511764),(1399,153941627289608),(1401,2150128559605231334346751075393563),(1402,3394583752918037610516),(1406,116558702747783),(1411,9150553435095270719608),(1413,1108003719927611542),(1417,841868142865338988141386137620),(1420,1107994922022486151),(1425,238048025690132),(1426,85837127803408787481796628),(1428,389300641935207681905832873525591345864708),(1434,140202632265903),(1435,1148524020133937318),(1438,1135023662853726292),(1444,13208620918393862373446),(1446,1612349146651205670),(1449,13208332683068834390054),(1452,2924825),(1453,3394583752915755892744),(1459,12618036868861838114889),(1470,139102651064516),(1471,27808430076882968555806740),(1476,12618036865013211799574),(1478,981897982156210240),(1481,11437260579666835947551),(1488,9298127387684947132540),(1494,1148536116573946006),(1495,66524211757064),(1496,1603340847884836932),(1499,37480722217145821701881900),(1507,999917878961823879),(1514,999917878961578119),(1517,869298094457880751),(1518,614085362838499057492575682680),(1523,1148553159809441964),(1526,604183655912936430039030988932),(1532,609133602681357536392912289938),(1537,2398328961400494612488),(1543,1261055728177897480),(1549,140204712829133),(1552,3456759802610970293229149224924313600726810628),(1555,13208332681420103868489),(1556,13134644785966536564809),(1558,1067478469435760772),(1562,1040435979809603750),(1569,9187451443338951557268),(1575,108209708004949294739537943),(1577,12101519022649973981192),(1578,136905573990611),(1580,4990042280206309504225034221305990),(1583,25233924149),(1585,9076770979996407218326),(1586,23019331640),(1587,12618036868861838041110),(1595,1022632168259491838595453730838),(1598,122060556394697),(1599,27918278712),(1609,66524211757076),(1610,31133566520765789206003734),(1611,140204511650014),(1617,17114456254),(1619,116558701961237),(1620,549710667369995835210221011076),(1621,13134536697925339783204),(1622,93090424349583742737989661),(1627,1148557009576632508),(1628,140204712845502),(1637,15237474523479968129046),(1659,1148555358832697527),(1665,138551351042169),(1675,12885721152)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2720930 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xad40a0817b0291 0x3f41c28a748157 0x21d449b89dd12c2 0x2dc0ce80ab10aa) (w 0xb2c04180bb0c5e 0x6440c5855b05da 0xbe40d88107031e 0x11401280850072)) (q (w 0x16ac0164045805a 0x21423e833b09b2 0x18c53a4083808a 0x2dc0c8819d1056) (w 0x16ec1c280950c5e 0x63c0f081ef0106 0x13642cd894f0316 0x30c022833b125a))) (q (q (w 0x41c0d8808508fa 0xe614480250072 0x211403084ff05b5 0x1dbc3c68131147a) (w 0x1ee43e086ff0f8a 0x3341c285650f86 0x20e2d4802c808b 0xb2042c0c70059)) (q (w 0x167c01640ab839e 0x3dc08086c8815b 0x236c00188dc816b 0xe400f88dc818f) (w 0x39e06787e881cb 0xb2039c07311e9 0x2a401640ed835a 0x3de507802c8153)))) (q (q (q (w 0x4b2080c1e50059 0x97a096c61f0c5e 0x89401641338152 0x5362eb860e8293) (w 0x54e48082bd0255 0x56e0ef83ed0059 0x9720bdc1cd0059 0xe43d941a18152)) (q (w 0xfc3ce41ad803e 0x7140a887ae838b 0x7161ca879a82a3 0x2eb407980d31925) (w 0xffc02c837b06f2 0x5443c183fb07ee 0x1e740d6879b0572 0x1e740d6879b072a))) (q (q (w 0x6b41f487f6835b 0x1e741ff815100b2 0x1620d6c3fb07ee 0xfdc3ce83ff07d2) (w 0x29a0e6c15107f6 0x194c04b41cf95ca 0x7560e1826e812f 0x8120f0c2ab069d)) (q (w 0x11e426e41e58a36 0x35630e80d483cf 0x5a0bfc65302fd 0x159401d401781a2) (w 0x9f4027812c8077 0x192027c62f0c3e 0x1961c280a708ce 0xb2053c24b0059))))) (q (q (q (q (w 0x94c01640d184a2 0x7a6121802c825b 0xb2035c06b0059 0x72401641c7838e) (w 0xb60ee802c8393 0x1012018c1c30061 0x75c0e241dd8b7a 0xffc02c81ad0072)) (q (w 0x5443ce83f707f6 0xe5202cc1cd1242 0xdf402c87b305fa 0x24843ce81ad06f6) (w 0x5b40ba41c5839a 0x1ecc0e2879b050a 0x6b40a8879d00b2 0x54635e80598106))) (q (q (w 0xad43cd80db0f65 0x943bf416d857a 0x234c0bd879a82eb 0x7163618058835b) (w 0x24820e6c6c31241 0xc642e441d7860e 0x278c06983850536 0xc640f841ef930e)) (q (w 0xaec06982f10ade 0x5d20ffc7e913c6 0x261c0ff8571070a 0xaec62f87e9024a) (w 0x496041877d00b2 0x13343c141ff83ae 0x714490420583fe 0x5444904209840a)))) (q (q (q (w 0x2640e9420f840a 0x14fc4d88c97031e 0x11c41bb820f0f5a 0x1e6c0ff87830992) (w 0x78c0ca420f8412 0x2c23886530a7e 0x1e6c10780c90992 0x1640ff87830412)) (q (w 0x219a064c2051242 0x1af43d685470652 0x32c29280c90f5e 0x310a0f1c05905de) (w 0xddc0ffc63718aa 0x248415d81e2840b 0x63c0758011040a 0x33dc0f587b283c7))) (q (q (w 0xbbc49086bd0f5a 0x440e982050196 0x1640f1818f01d6 0x74e06487af06ee) (w 0x3ac36181ff1241 0x74c3cd837700b2 0x18dc62a853a83c7 0x1e6c0e6837703c6)) (q (w 0x1e6a0e6c05903a6 0x24840e281d38316 0x1fca0f1c1cd09ae 0x219c07f8c5f1646) (w 0xaec06487af03c6 0x78e0e684d71242 0x3fc052818d0fa1 0x293c06487af0576)))))) (q (q (q (q (q (w 0x78c06580110efe 0x73426a84d71242 0x135c49080590f52 0x4943c140a5839a) (w 0x75a052c1d7014a 0x74c43340c9975e 0x26c2092c0c901fa 0x18b426f81cd899e)) (q (w 0x194c35b83090bde 0x150409283250f5a 0x32407980fd10ce 0x7140eb40c9863a) (w 0x264c07e886703a6 0x5440eb40c98192 0x741c28782824b 0x1fa407987430a06))) (q (q (w 0x5045d7877d0fe6 0x6fc0e080830cc2 0x75c052877906da 0x7609287ad0192) (w 0x1ed42f783790b2d 0x4943d68653003a 0x5d406481bd06fa 0x1b0c139879a803b)) (q (w 0x16435e87ad0a7e 0x743d981d7014a 0x18c0c887d0803b 0x74361879b02ea) (w 0xe4200ec1d700b2 0x11c426484990aaa 0x1ecc32d83770386 0x32605281d7056a)))) (q (q (q (w 0x3cc1d4837b1615 0x1bfc3b6812907b6 0x1404245878f0f16 0x1f440088063019a) (w 0x196c02c8191031e 0xaf43cd82b50f66 0x5b40648783070a 0x75c00e80830efa)) (q (w 0x11b461381548023 0x16e439c84af0d56 0x28141d8898f020a 0x1f7200ec5650f8a) (w 0x5542ba846d12ee 0x263c44b83b10f8a 0xfcc2e28ab28193 0x10b406483c108a2))) (q (q (w 0xa3c00e832f07ba 0x1de41b683b11852 0x1fa44c387f30dfe 0x1fc43b787c5131e) (w 0x1f9c05687b50aca 0x443d780590cc2 0x763be817503ae 0x1eb413d818b0241)) (q (w 0xaf43d9879b0d7a 0x29402c801d056a 0x76041801103ae 0x50442b83d50af1) (w 0x20d43f482ff031a 0x317c3f986ff0472 0x16c1598c4e80b3 0x32b40a0861704b6))))) (q (q (q (q (w 0xbfc491890102a6 0x1f143f986e10dfe 0x48615d86610fce 0x18c092c18d1069) (w 0x215c15d82ff0282 0x5c10041218242 0x1fa44f187f30dc2 0x5a200bc7f10ede)) (q (w 0x28c59241518386 0x7a40fb415390aa 0xe1418d4169814e 0xec42c4416d8a02) (w 0x68a0bac93712aa 0x11c429341a38a7a 0x14942f381ba838b 0x2b342c48adf12fe))) (q (q (w 0x6ee4c783b101fe 0x23744708c6711b1 0x5ec08e829e83a7 0x7fe62c8c6283c7) (w 0x75a04cca650131 0x7fa058c5830162 0x13463141ff88e2 0x71c0fb404d8092)) (q (w 0x211c33d8269053e 0x9ac0bd81d683ef 0x243a0ebc9e113be 0x124080420185c2) (w 0x67c2b94205854a 0x67405b42098b9e 0x1c621c8070841f 0x66210bc0a902bd)))) (q (q (q (w 0x6661a081df00a2 0xd207bc34101ed 0x32dc34a827f082e 0xd60d8866f0bb2) (w 0xa6c3ae83d70f9d 0x260c07342258aca 0x78a073c65f18be 0xaec0a041e38682)) (q (w 0xdac09981a88283 0x183c05685fe8267 0x340078010845b 0x4628b85090012) (w 0x8be46f8a910065 0x34c24386f301f1 0xea42c283430c2a 0x13a402080f3098e))) (q (q (w 0x278c3e2822f04ae 0x1fa43f387430dc2 0x3e615c86610fe6 0x256c428838502c9) (w 0xfc06c80f904da 0x59610e894081f3 0xe1456385950849 0x84c276841106fe)) (q (w 0x1a6c16f814f05ba 0xd2c0f385db030a 0xc7407c82f312d2 0x188448285e71972) (w 0x12a42fa813d0572 0x19bc64b86530792 0x1b429f801118fa 0x2eb207cc03f01b2))))))) (q (q (q (q (q (q (w 0x1f141a183a90cae 0x24c406986610fce 0xae425485e7125e 0x4f4310816501f2) (w 0x4463e89050792 0x12a40368c970bea 0x36429f866f0ca6 0x172c0f240f9807e)) (q (w 0xcc151829b10b2 0x1fa437f89e3130e 0x249c15e86610fe6 0x65a0c2c6c112de) (w 0x13d428d8859057a 0x241c4b281850d82 0x9405686c11276 0x3e436080831296))) (q (q (w 0x616175802081f3 0x23cc01c801f11b5 0x8762a882f2832f 0x223c16e837f03e1) (w 0x7c606982bb13f6 0x11a41eb81a7176d 0x15942e4829b0916 0x7c447b8a7f1626)) (q (w 0x278c4c387c50ede 0x1fa43f387f10dc2 0xaec0698c5f0fe6 0x69e47888ed0cfa) (w 0x224c20184a11719 0x172c10185d30366 0x7d414d8cab0fa6 0x1fcc3f486ff130e)))) (q (q (q (w 0x19f4469817d0cc2 0xd520fac56511da 0x12845c685d903d2 0x3640fa865b03be) (w 0x6c407c8197007e 0xa5c3b541f5827a 0x18c34a83df0b96 0x118c5c688230ce2)) (q (w 0x65c0fa844b08b6 0x183a0fac1b101f2 0x8c4224422f82d2 0x77c14082a1096a) (w 0x19840be81c70cb6 0x172c14d89870fd2 0x115430485f7045e 0x23dc53f81f50a7a))) (q (q (w 0x4f40f980830ad2 0x36447888f9034e 0x69e07c8197007e 0x237c2e588310b91) (w 0x278c4c381f103b6 0x317c3f987e90dc2 0x164a0edc8d90576 0x18c1188c530752)) (q (w 0x1f04410876f06d6 0x14f42fb829b0322 0x1a6c46f80c50b96 0x19c412289fb0642) (w 0x76c165813d020e 0xe400f88d911c2 0x65c01f80d9034e 0x17dc117413d81f2))))) (q (q (q (q (w 0x69e349822104fe 0xbac4f18a3d0041 0xaec62f80e70fd2 0x83c3ae4021819a) (w 0x2543c5862f0f7e 0x23dc53f81a7147a 0x6e401081b10106 0x23b447d88f111f2)) (q (w 0x109c27a80f9032e 0x36409e801108aa 0x28f40c24021807e 0x317c3f489e3019e) (w 0x1c425e40cf8576 0x1894316868f01cf 0x20c46f855b012a 0x34406781b1020e))) (q (q (w 0x2364470884115c2 0xe400f805f0002 0x44213853d0042 0x36409e84f50a36) (w 0x2b407c8197007e 0x1340504011804a 0x8ac0778193003a 0x8bc2ff823505a2)) (q (w 0x1a542a0816b0ce6 0x306c021841f0366 0xe741c58c2d082a 0x11c431e81030c12) (w 0x1ec400585130b42 0x44264814b16fa 0x86056803f01b2 0x2ec0818141020d)))) (q (q (q (w 0x64441080630b42 0x7c008800b11b2 0xfc06c80210072 0x1640f081208023) (w 0x16d441a818d10ae 0x1fcc37f86e105fe 0x1b0c00882b90506 0x30409288568043)) (q (w 0x4436189230546 0x1f144f187f30dfe 0x32ac14d82030fce 0x19843f489870aca) (w 0x20c4b186b9057a 0x8400886c31272 0x1b0c0b2896d1272 0x7bc68b40218022))) (q (q (w 0x240415d8c5f0fd2 0x4745d640598022 0x97400e85830c42 0x194c4218263021a) (w 0x1f204ac1ed03be 0x58c09c801b0db2 0x2ec434380cd02c2 0x1efc1eb8c290eba)) (q (w 0x1e2c38587c50eda 0x28f404e878f0f0a 0x15940ac85010326 0x25406e81a8813b) (w 0x2a404e884304c6 0xb1c179886303da 0x23b4057853f02fa 0x256008890111f6)))))) (q (q (q (q (q (w 0x2ec41eb86850819 0x3c43e2876f0076 0x1fc437f89e3130e 0x19843f987e90fce) (w 0x29fc47b8565012a 0x4448088fb0106 0x23cc47c88f100b2 0x4e403d40218042)) (q (w 0x1a1c0b181610036 0x1efc1eb875d1762 0x1e2c38587c50eda 0x1594245878f0f0a) (w 0x14fc16288248037 0x1efc614403b8ca6 0x33451e878b0036 0x94010401b8aca))) (q (q (w 0x5dc36185d08043 0x86008865f0042 0xb342be869102a1 0x64c09d827700e2) (w 0x3cc0bf82c510ae 0x14542818ca30302 0x1ac433b862f123a 0x11c401d81950882)) (q (w 0x194c010800b0992 0x16600880af0a7e 0x1c416686910061 0x210c0c9813b04ee) (w 0x145433b80590d86 0x328c48e86b10302 0xb1401d80f30882 0x13240058503032a)))) (q (q (q (w 0x2bc29f865308e2 0x198202cc0210022 0x364057807b8306 0x44361896d00b2) (w 0x2b2c43b4095857a 0xcbc55d8c0f0bce 0x1fcc3f386ff0f8a 0x20c4b186610aca)) (q (w 0x248c02c80d9015e 0x25447482bd12da 0x162204ac6c30022 0x14942a3887718ca) (w 0x24e41d882bd012a 0x4405786c312da 0x1ea04ac05901b2 0x32203dc8d302fa))) (q (q (w 0x30a414783dd067e 0x263c3e2832f0ede 0x1fa43f387f1130e 0x81204ec5650762) (w 0x3a4070801d035a 0x77c13e80a70152 0x23dc04e8c5f0386 0x8468182f30106)) (q (w 0x1ec32a828911da 0x25447888f91202 0x44057805901b2 0x19ec2ee822e8043) (w 0x2aec50585e70696 0x317c0ef808311ee 0x1e544c787c90fce 0x218c5c6858908b6))))) (q (q (q (q (w 0x14942a385430a72 0xec403d86550042 0x2bc04a88f111f2 0x9402c80d90022) (w 0xce44df4021815a 0x444a488e905fe 0xd2202cc02106ba 0x1ee06985c30d12)) (q (w 0x25651f89ef02ad 0x1ac2057c6850535 0x11041668067009e 0x13240ca803b058a) (w 0x13e29f865308e2 0x19e15a80870cc1 0x65435b84410075 0x21e29f84710992))) (q (q (w 0x24007800d0149 0x237c0f78c7e814b 0x213a060c8db11c2 0x63c425885103de) (w 0x1fcc3f486e10616 0xaec04180c1147e 0x2122064c0590042 0xb7417782190102)) (q (w 0xcc441385dd033a 0x1ad42158675014a 0x95c06c853f0ca6 0x24ac46c800301a6) (w 0x840688ca30192 0x20c060408180b2 0x5c61040a58576 0x1ec0df8201075a)))) (q (q (q (w 0x21cc435887101a6 0x278c0208b930de6 0x1fcc3f487430dc2 0x29412b805d147e) (w 0xc7402c80010576 0x20412f81f9068e 0x25443440178042 0xc741a3801711b2)) (q (w 0x214200bc0210102 0xdaa020c96d0616 0x1ba02ccb3504c2 0x2bf40ec81010052) (w 0x59c0c8818f0352 0x34412f83450152 0x34402c80170042 0x5e29f8021002e))) (q (q (w 0xc49583b100cd 0x5c06c824d018e 0x534111804e802f 0x13942f98367000e) (w 0xec0c7825f068e 0x65404380d5058a 0x194c23884c90a06 0x16600b80210a7e)) (q (w 0x2364470809d0ec5 0x198400086a111d2 0x16400882bb01b2 0x24e418581ca80bb) (w 0x1b8401080110306 0x63c02040678fe6 0x1b84010801100ce 0x364330805d0fe6)))))))) (q (q (q (q (q (q (q (w 0xa4a020c2bb00b2 0x2acc416405d8196 0x2bbc24d40679262 0x183c3cc841d0dfe) (w 0x15642ab81d3018a 0x2cd429285390aaa 0x267413080630bea 0x62c65188d91042)) (q (w 0x11941f8406f8322 0x14e42ab84ab0ec2 0x9840c18b350a4a 0x2ec37f898f00ce) (w 0x198464987f30fce 0x4140c88ca30386 0xdac03782b50042 0x10406c801701a2))) (q (q (w 0x15fa033c02100b2 0x26741d880630772 0x9c446c88e11042 0x4cc05b80bb0c5e) (w 0x59c0548191059e 0x70c033825f068e 0x5c01080d10082 0x7200bc05901b2)) (q (w 0x26007800d0012 0x183a006c0ad002d 0x324a007c45b0bba 0x137c07982bb194e) (w 0x341a0853f03c6 0x162c43540178042 0x5c06c810f0006 0x8432f818f0316)))) (q (q (q (w 0x19540a481988007 0x2ebc0318818802f 0x10607982bb04ee 0x33dc3178059943a) (w 0x6441a0818f01b6 0x1040fb40678042 0xcaa020c0210322 0x164037c26b01d6)) (q (w 0x17741098425073e 0x63c22d80db0082 0x144403385570322 0x1a41a08ca30012) (w 0x5c001836b0042 0x344010800d0682 0x26a001c0ad0042 0x2cf44a5400d8022))) (q (q (w 0x1af449c40178022 0x10600180111276 0x20da02cc0110355 0x85441a40678322) (w 0xad4020801110ee 0x21e410a883680d3 0x62c0c880690d7a 0xc01082b50082)) (q (w 0x1ee0c8883480d3 0x166001806900b1 0x63c42b831f00f5 0xaec62f87f30dfe) (w 0x1a602080210022 0x63c42c831f00cd 0xaec03486bd0042 0x10462f87f30dfe))))) (q (q (q (q (w 0x8ec03840678006 0xc0c58583a900aa 0xa408040558cb6 0x188402a829d1742) (w 0x57c2b280a9060a 0xdac5ed89630d72 0x5c0688149010a 0x18c00a865b12da)) (q (w 0x4402c8191106a 0xc01080670082 0xdac10b825c8053 0x70c02ac0d10292) (w 0x4400a865b0052 0x46010806700b2 0x2144b289070035 0x5c32d85010292))) (q (q (w 0x25e44938041001a 0x21e40c7885912de 0x8403380590316 0x3600180110d7a) (w 0x740e3804b0201 0xda413080e901c2 0xbc05b80b906ca 0x1af4006847d0386)) (q (w 0x16403381df0022 0x9405680030042 0x6c412481a08007 0x1524287821c801b) (w 0x1b44cb83150012 0x142c02b80088023 0x14fc63e84cf0a32 0xa741058100802f)))) (q (q (q (w 0x861c280328037 0x1b401a80df0011 0x20c00382228053 0x21c48e81810a2a) (w 0x2c238803b01aa 0x1e32984c90a06 0x88c03f806b0141 0xd040b480830326)) (q (w 0x1c1a5867b06a6 0x51404380d50a06 0x194c0ca82c509ca 0x2b401d891d0a2a) (w 0x1e264800b08e2 0x40a017c5c90211 0x251c019c5a102d6 0x1061838643060e))) (q (q (w 0x12e4bf853f000d 0x10618389470082 0x24dc01086f70471 0x20cc041802512c2) (w 0x20ca010c2b7031a 0x16611c8057831a 0x13d40104067856e 0xc1c32183070082)) (q (w 0x25f40f781088043 0x25ac1db88e70022 0x20cc11c86f7015a 0xadc00b818d126e) (w 0x844bf818710ea 0x8b2008c3070082 0xc841688193025a 0x68c1a6845b0bb2)))))) (q (q (q (q (q (w 0xd7429e853f0a82 0x52c3048008802f 0x1c32540218086 0x844be8501128e) (w 0xc1c008801710aa 0x114112404189ea 0x1f1c3b580ad12d6 0xadc172802f070a)) (q (w 0x20c4b08971123e 0x24dc27c84ff0a02 0x10426484cf128e 0x46183801110aa) (w 0x25a017c0990939 0x117c22d80090a96 0x9d2020c4eb123a 0x1cf42588a2502ba))) (q (q (w 0x95c34080fd0666 0x2c1c0fb40438196 0xe400f88e680d3 0x14dc29e810a803f) (w 0xbc1068ca880d7 0xbe2388a65093a 0xe0c08f833706d5 0x1a8c27980b3029e)) (q (w 0xbc30e861f15aa 0x1584304845b0fee 0x251c23884c90316 0x25f427a88550a02) (w 0x4447f80d1003e 0x4447f802f831e 0xcd41da407b87a6 0x17ac5a683430d5a)))) (q (q (q (w 0x1bd412c87c5100e 0x1ddc09881af033e 0x1fe17780cb0cd2 0x1bdc2f589870411) (w 0x1bc58c40818582 0x1be0ff8c63000a 0x247c4b8804300fd 0x21d427d84030a4a)) (q (w 0x21540c889dd0a82 0x25fc1e9801f12fa 0x68c041896112d6 0x10e00888ff00f6) (w 0x3cc10880810251 0x3c0af811906d6 0x3e2b284030bce 0x6f418e81b70389))) (q (q (w 0x15c45a686ad06fe 0x1bd44c387c5100e 0x1ba03fc5650dee 0x1fc094406f8cb6) (w 0x10942e58669001e 0x2c1c1cf81230056 0xab4473806f01e6 0x34448f896b0086)) (q (w 0x258422d852512fe 0x13ec06581a30106 0x13240c889dd00f6 0x25f442a8501128e) (w 0x13d400888ff003e 0x23fc0c780ad07a6 0x14fc017400f8022 0x4447f83d3001e))))) (q (q (q (q (w 0x2c3418946801f 0x24da015c01f12fa 0x4447f802b001e 0x1a044e3400f860e) (w 0x95c2ef87311322 0xab447f801f12fa 0x28f40d2811a8023 0x1c3b881f9128e)) (q (w 0x194c29f881117ce 0x1e34008897f0d8e 0x32c17785df0e6e 0x23fc00f897d001e) (w 0x23fc33682ad04ae 0x113421b4011926e 0x1a942c2402b875e 0xc7438987c51652))) (q (q (w 0x7e41b588050ff6 0x172c11481fb0d1a 0x15942b083f500e2 0x25844b584e5079a) (w 0xea40098083015a 0x6543518bdd01e6 0x196c48f897115aa 0x644419818f10aa)) (q (w 0x7c4be866901a2 0x1324238818b10ea 0x2bcc01586d4805f 0x5cc09a80770e52) (w 0x58c353832d066a 0x1c14011808d02c2 0xbbc37b86ff0df2 0x2b403780f30252)))) (q (q (q (w 0x68c035840312c2 0x13240178525062e 0x24dc48f8971001e 0x7c4be82ef0196) (w 0x21540c8883313ba 0x239c0c58875031e 0xf7a011c8ff0022 0x1e407a8775089a)) (q (w 0x4a40b1815300ea 0x1e2c37f870b0eda 0x258451e83850f1e 0x21d401189470106) (w 0x247c4b8800f0316 0x25f417780cb126e 0x64441989dd003e 0x8e47f818f10aa))) (q (q (w 0x25840948aaf1479 0x137c4a3808301e6 0x2b40f18341000e 0x2774011897f0a7e) (w 0x63c42a80cb0322 0x3c49b801111ce 0x1302003c02511fe 0x13243d88223002e)) (q (w 0x1c4a3870908e2 0x12c35f80068023 0x2df42898a20802f 0x251c38480110f62) (w 0x25ac03e8bb08023 0x96c1c780ad0dda 0x1840318cad02c6 0x2b9c370870b0f7e))))))) (q (q (q (q (q (q (w 0x28f41c2878f0f16 0x32c49b82b7123e 0x5c4be402385ca 0x258401189470022) (w 0x1c00788550106 0x1454020864a8023 0x16200bc0070992 0x2aa403340238dee)) (q (w 0xcc4a380d3070a 0x8a007c007001e 0xb9c00b89470b92 0x20c4b0800f12fa) (w 0x24dc00382b70022 0x29ac2454007804a 0x1e1838006801f 0x2552008c9dd0251))) (q (q (w 0x332a00bc0070ac6 0xc4c08986f50c32 0x3fc17382b706ba 0x172011c00712aa) (w 0x21d407f866d05de 0x23fc00f897d138a 0x2cda015c00712aa 0x1adc31785e71692)) (q (w 0x1854292834119ee 0x2b345c4819b12fe 0x4437a898f0f8a 0x63c0c888550196) (w 0x25ac1d8802b11ce 0x25544e2887501fe 0x2b447f8937000e 0xbbc395402b804a)))) (q (q (q (w 0x2582017c0ff0196 0x1adc2f380831576 0x25fc056835312d6 0x24dc37a87c50d7e) (w 0x32c0f588e70a4a 0xb9c003895510aa 0x1c42019c02b002e 0x24dc15b8033063e)) (q (w 0x25aa019c02b10aa 0x21d40118041815a 0x24dc42a80cb0066 0x61c011c02b002e) (w 0x247c1dd81088067 0x1afc07f89370082 0x1c4aa802b056e 0x6344ee4043802e))) (q (q (w 0x8c01988750086 0x25ac568864a8047 0x28944c789b716ce 0x21d447386f70dea) (w 0x32c01781eb0262 0x24dc15b895510aa 0xac00b82e7000e 0x102019c1870046)) (q (w 0x21d407f89890762 0x24dc15b89550066 0xce011802b000e 0x2154017818910e9) (w 0x5c00382b712aa 0xcc4ee80230056 0x9401989dd031a 0x14a409c80d6800f))))) (q (q (q (q (w 0x25f400f88fe802f 0x75c088801c8047 0xf6a015c1d7022e 0xc1c003402f865e) (w 0x3fc2988988800f 0x10e22e80088067 0x1a025c0c3032d 0x39447a40078006)) (q (w 0x1760e382a080b3 0x8202cc05912ad 0x39a010c4c90a26 0x19e00481fb0a7a) (w 0x239a02cc03f00b1 0x904130406b8562 0x2f545e382cf0202 0x5a037c0070d46))) (q (q (w 0x7f200bc46d09f6 0xa1a03ac007013e 0x1de19985310f4a 0xce0c5803310e9) (w 0x251a03cc99118ed 0x1c05b407b8006 0x1fe00380b880fb 0x59a040c007025d)) (q (w 0x1c0d44085800e 0x23600380e0810f 0xafa04ac00701d1 0x1c0d84099800e) (w 0x27600381c28137 0x89a04fc00703bd 0x1c11940a5800e 0x2de003824e8167)))) (q (q (q (w 0x97205cc0071411 0x1c13240c1800e 0x31600382668187 0x9fa063c00704c1) (w 0x1c14040c9800e 0x33e00381428197 0x3ba069c0070551 0x1c16140d5800e)) (q (w 0x366003814681af 0xb4a06dc007058d 0x1c16b40df800e 0x39600382f481c3) (w 0x81a01ec0070079 0x1c02840e7800e 0x3a6003830080a3 0xc0a075c0070b8d))) (q (q (w 0x1c00a40ef800e 0x37600380dc802b 0x752018c0070061 0x1c07140f5800e) (w 0x3e6003821e81c7 0x3b2083c00703c9 0x1c05440ed800e 0xd600380348153)) (q (w 0x152006c0070019 0x1c0ad4055800e 0x42e00381488213 0xa2027c007009d) (w 0x38c00e4007800e 0x38e12a807e8053 0x25f2086c33316fd 0xc1c4a3411182de)))))) (q (q (q (q (q (w 0x45e183896a8227 0x10a08cc00311fd 0x72021c0a108ae 0x28604e80e701b2) (w 0x46e04680950039 0x27404a80ed00fd 0x23408a80e8823b 0x27c084811d003a)) (q (w 0x72046c65b013a 0x21a061c0e50186 0x42c05040e581da 0x28604f865b0212) (w 0x39c00e809501c9 0xa606e802881cb 0x3763e2876d0449 0x240205fc0bf047d))) (q (q (w 0x544be40e7807e 0x3a60018960802b 0x20c001830712c1 0x216042833c823f) (w 0x20c23880d517f1 0x49618388fe8243 0x120c06f80ab1121 0x36400e8479022a)) (q (w 0x27c32d8109001a 0x10a006c0830136 0x7a404981b3009a 0x30b420f811b0326) (w 0x144c1c585670192 0x40c3d88b7d0b42 0x9423884c9007a 0x2d64559403d8106)))) (q (q (q (w 0x6344b588330536 0x24dc08385cb015a 0x10e08883e9004a 0x264442286190e5d) (w 0x4ac37b86f513c6 0xf44a380430146 0x24dc01c817101fa 0xf608883e9004a)) (q (w 0x941f4818913b9 0x185421484088087 0xd8442283df07b6 0x278c4c3876d0eae) (w 0x1bec37e82dd09f2 0x4c40da8ae70dee 0x251c06683850086 0x15040c3802110aa))) (q (q (w 0x9449b803d10ea 0xa24000811107d2 0x494001811f064a 0x8600181110072) (w 0x13e427f804501b9 0x2bd44b586f50df6 0xe1407980ad0256 0x251c06588550146)) (q (w 0x3404680c90166 0x247c49b88e70cb6 0x44408f83e9004a 0xc1c00f403986ba) (w 0x8402f8039024a 0xc1de80030222 0x1ab201cc6bf0043 0xf62f38525100e))))) (q (q (q (q (w 0x49c30785610dea 0x3d405d8c2d082a 0x11c404e81c5093a 0x1c7a021c0830992) (w 0x1e42b981bf0d0e 0x1bdc37a8705130e 0x1f405d819d024e 0x159408e80c717da)) (q (w 0x25ac31485e70bee 0x109c24781210c1e 0x15ec18b82290aba 0x20cc4ee804309ea) (w 0x27423884c90322 0x25c400086690cfa 0x1a8414480d1010a 0x63c42a833301fa))) (q (q (w 0x10e041818b10ea 0x251c05185010219 0x63c43a88550086 0x3c420640438316) (w 0x10c47f404d93c6 0xc08f80250072 0xe1457340398042 0xe618380388087)) (q (w 0xc010818f0b81 0x28c280804280bf 0x19a021c855128e 0x3d409183690a0e) (w 0x35405880d9012a 0x10c04e84710992 0x1afc47f819113ba 0x196c02f8025126e)))) (q (q (q (w 0xc08f88e7013e 0x20c01c80210cfa 0x30a010c13f060e 0x44447380398212) (w 0x5f202fc2bd0562 0x17c47f89010072 0x63c08c86bf031e 0x30b40e8860e8073)) (q (w 0x1a840e28609082a 0x20c00584c9013a 0x203437f801080bf 0x1b5c09a816080f3) (w 0x15cc17b83890d0e 0x1c144c384130eba 0x1bdc008408d8aca 0x179c03c86ad011a))) (q (q (w 0x1574037860f033a 0x17c27a83170452 0x215448f89710b02 0x21d419980fd0072) (w 0x25f433486a1010a 0xdac0c88833003e 0x239c15888ff01a2 0x145f680bb006e)) (q (w 0x11c4264809d01ca 0x45a01bc0830016 0xde01b805f815a 0x1ee203cc5cf011d) (w 0x2ec42b0822f007a 0x3d41bf8415185a 0x19a427a8685038a 0x20c00584c9013a))))))))) (q (q (q (q (q (q (w 0x12742ae822e807b 0x1c7c34680bb0b96 0x23604e87050ffa 0xb414c811b01c5) (w 0x22411b81bd0392 0x23439e870d02f2 0xccc2f386a50bd2 0xb610d809d0cd2)) (q (w 0x2fb400e80a500dd 0x2745fc8629023a 0x1be04180d508e2 0x1c4c4c380791761) (w 0xb4356880d1016 0x11c43348333007a 0x100c1bf805f0992 0x149418b81a3038a))) (q (q (w 0x31c040836500de 0x280c419803705ba 0x274264800b0322 0xe442a891f12e2) (w 0x7c4be887501fa 0x239c15888ff01a2 0x1bfc0c880108017 0x9449b8a3d0f1e)) (q (w 0x2c08980a30a02 0x3f447f801f12fa 0xe442a88e70562 0x9c080400b90ea) (w 0x32c58380ed00fe 0x3406481e9038e 0x196c04f8111016e 0x1c9a013c5c1003f)))) (q (q (q (w 0xbdc391813908d2 0x122c227844d0f0a 0xe140518501001e 0x1d1c3a4883313ba) (w 0x2640c880b90226 0xd7402a80a1004a 0x196c00f8669004e 0x21d442a800b0512)) (q (w 0xe40018971123e 0x7a005c021023e 0x23fc15888e70d7e 0x84005818b0006) (w 0x255415e80728017 0x2e18380210016 0x28c280838516b5 0x39a007c855128e))) (q (q (w 0x562528059002a 0xc35f803f0221 0x6444ee401f8016 0x62c43a802500ee) (w 0x27741d880328043 0x19644b58025126e 0x84473819100aa 0x21d441c8947013a)) (q (w 0x23fc0c7818b10aa 0xc1c0058003003e 0x9e15e806a8043 0xa3c614848d0c35) (w 0x1ee414581c1002e 0x325429687930ed2 0x15941d881750376 0x25c408f8669094a))))) (q (q (q (q (w 0x2c2988937020a 0x215443a80850082 0x63c0c580d1004a 0x5400188e711fe) (w 0x8400f80010d42 0x104c377402d8016 0x5d42968793002e 0x3fc419896b0aca)) (q (w 0x64432c89370a62 0x943a2885510ea 0x2640c7818b00aa 0xc4b8891f11fe) (w 0x129408f809d002a 0xa2400f80210016 0x14045754015805a 0xc4a388750146))) (q (q (w 0x5dc0c7818b021e 0x129400a804b0ba2 0x2e183801f0016 0x3a200ac10b01c9) (w 0x384250401f8106 0x1b401a86af0012 0x194c04d80071972 0x25fc2c0856906ba)) (q (w 0x20c005895512fa 0x25544be897f01a6 0x25f401f800b0006 0x19c01840078006) (w 0x65422083f502d2 0xb1408d86530a7e 0x25c04184c908e2 0x11c426480f90076)))) (q (q (q (w 0x19f42c08569013a 0x25540128653000e 0x20c005800312fe 0x261c057804c8013) (w 0xa9c37b81c1089a 0xe140318ab31806 0x25c400f805701fa 0x24dc00388e7004e)) (q (w 0xc004807b004a 0x1c52010c0030b32 0x18457a80eb016a 0x10c05180450a02) (w 0x1ec1c2802110aa 0x239c01289370012 0x4013800312e2 0x2600f80070aca))) (q (q (w 0x2fa010c025126d 0xba444383610e5a 0x4ac419818d10aa 0x1d4437a87b91566) (w 0x159400083230b72 0x6fc082830f000e 0x2401383b100a6 0x239c00f8025126e)) (q (w 0x18c1dd402d8006 0xb443a87110016 0x9c0828025126e 0x1c004800311ce) (w 0x2b4a003c001003e 0x172004c01d019e 0x7e32a809f06a2 0x195404e811b0011)))))) (q (q (q (q (q (w 0x2a400d80c08013 0xa9415080490cf6 0x47406b800902f6 0x7c32a809f013a) (w 0x36064800c8013 0x25fc05480ed00d1 0x31404340278016 0x1c40f340298052)) (q (w 0x172c29f8bad014e 0x11e40e6893702da 0x2584583801d03ee 0xa442a82e90146) (w 0x344be8109004e 0x2403d801f0032 0x15a4003800312fe 0x20c005835d0b02))) (q (q (w 0x3ec02d86d2805b 0x1b9c3648091075a 0x4dc38a87170e4a 0x54c0b080eb026a) (w 0x1e2c2e6870b0f7e 0x28f40b6878f0f0a 0x7e40128937070a 0x25c407781f7037a)) (q (w 0x21d44b08565123e 0x140417480a301b6 0x424013802910aa 0x7c00c800d12fa) (w 0xc4bf800900f6 0xd742c08569000e 0x20c005802d0026 0x58418880ea8063)))) (q (q (q (w 0x1e2c02d870b0f7e 0xe1451e800f0f1e 0xc40798025126e 0xba4280802d0026) (w 0x9c01488550146 0x42443a800d12fa 0x159448f801901b6 0x25fc004807b003e)) (q (w 0xd742c08569000e 0x20c005800312c2 0x3fc0328020801b 0x1ec4b0802b10ea) (w 0x1c001897f0012 0x341ae85810ad2 0xba009c0830016 0x9449b83b1070a))) (q (q (w 0x73c3c2878b0eda 0x14076802910aa 0x2403d800d0026 0x25844bf8565003e) (w 0x1c1448003123e 0x2c1ae85810ad2 0x1600180410106 0x1f400e80490035)) (q (w 0x1e04f809d00ea 0x25fa002c3070009 0x552006c00b0006 0x1f1456f828d0866) (w 0x11a009c00b0762 0x1f2c36b81c10116 0x2f4226815507e6 0x1da4008828f07ba))))) (q (q (q (w 0x5c20980130dea 0x277407e883312e2 0x2c49b83b112c2 0x6fc0ee40118106) (w 0x225c5a98abb085a 0x1e4c3e383dd0faa 0xec41dd80110ed6 0x24dc4ee804f12aa)) (q (w 0x25ac07e8565004a 0x63c05689c710aa 0x23fc47381910046 0x34002800312c2) (w 0x20c005800100f6 0x19ec05480068003 0x19540558c35054a 0x52003c09f023a))) (q (q (w 0x1c2b4800900a2 0x3403d80010caa 0x277400740018106 0x271c07e8025126e) (w 0x64401188e712c2 0xc00288ff031e 0x6041800108fa 0x432a810b01ed)) (w 0x14006800311fe 0x60e 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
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
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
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
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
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
  have u76 := (R u12 Z565 12)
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
  have good : Claims4 f s2720930 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3876,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u21 Z1082 21),(R u101 (R Z1904 u69 69) 101),(R u120 (R u116 Z2886 116) 120)⟩,⟨⟨Z293,Z3987,Z293,Z293⟩,(R Z1337 u92 92),Z2135,(R u64 Z3162 64)⟩,⟨⟨(R u12 Z520 12),Z4077,(R u12 Z520 12),(R u12 Z520 12)⟩,Z1536,Z2348,Z3445⟩,⟨⟨(R u80 Z756 80),Z4167,(R u80 Z756 80),(R u80 Z756 80)⟩,Z1723,Z2594,Z3689⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3902,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1140 21),(R u101 Z1939 101),(R u121 Z2933 121)⟩,⟨⟨Z402,(R Z4021 u20 20),Z402,Z402⟩,(R Z1389 u92 92),Z2168,Z3211⟩,⟨⟨(R Z560 u76 76),Z4098,(R Z560 u76 76),(R Z560 u76 76)⟩,Z1558,Z2375,Z3505⟩,⟨Z902,Z1758,(R u116 Z2682 116),Z3745⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3945,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1213,(R u101 Z1996 101),(R u121 Z2980 121)⟩,⟨⟨(R u12 Z463 12),Z4039,(R u12 Z463 12),(R u12 Z463 12)⟩,Z1447,Z2219,(R u64 Z3271 64)⟩,⟨⟨Z648,Z4117,Z648,Z648⟩,Z1586,(R u112 Z2415 112),Z3578⟩,⟨Z956,Z1799,(R u37 (R u21 Z2720 21) 37),Z3782⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3965,(R u12 Z156 12),(R u12 Z156 12)⟩,Z1256,(R u112 Z2055 112),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z495,Z4058,Z495,Z495⟩,Z1507,(R u37 Z2278 37),Z3339⟩,⟨⟨(R Z694 u16 16),Z4145,(R Z694 u16 16),(R Z694 u16 16)⟩,(R Z1627 u16 16),(R (R u112 Z2482 112) u128 128),Z3637⟩,⟨(R u116 Z1028 116),(R u116 Z1847 116),Z2797,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3881,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1103 85),(R u37 Z1908 37),(R u120 (R u116 Z2892 116) 120)⟩,⟨⟨Z300,Z3995,Z300,Z300⟩,Z1341,(R Z2142 u58 58),(R u64 Z3174 64)⟩,⟨⟨Z528,Z4081,Z528,Z528⟩,Z1540,(R u112 Z2358 112),Z3456⟩,⟨(R u112 (R u80 Z812 80) 112),Z1728,(R (R Z2618 u52 52) u59 59),Z3710⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3907,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1157 85),(R u37 Z1959 37),(R u121 Z2938 121)⟩,⟨⟨Z429,(R Z4026 u20 20),Z429,Z429⟩,Z1393,(R (R Z2191 u44 44) u59 59),(R u64 Z3221 64)⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z4102,(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,Z1565,Z2395,Z3524⟩,⟨Z920,Z1765,(R u120 (R u116 Z2686 116) 120),Z3753⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3949,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1219,Z2009,(R u121 Z3026 121)⟩,⟨⟨(R u12 Z470 12),Z4044,(R u12 Z470 12),(R u12 Z470 12)⟩,(R u21 Z1461 21),(R u112 Z2250 112),Z3317⟩,⟨⟨Z657,Z4122,Z657,Z657⟩,Z1591,Z2420,Z3587⟩,⟨Z968,Z1811,(R u101 (R u85 Z2746 85) 101),Z3789⟩⟩,⟨⟨⟨Z177,Z3969,Z177,Z177⟩,(R u121 Z1274 121),(R u57 Z2070 57),(R u57 Z3106 57)⟩,⟨⟨Z505,Z4063,Z505,Z505⟩,Z1516,Z2299,Z3352⟩,⟨⟨Z704,Z4149,Z704,Z704⟩,(R u80 Z1646 80),(R Z2537 u81 81),Z3652⟩,⟨(R u21 Z1057 21),(R u37 Z1874 37),Z2823,Z3859⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3888,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u85 Z1109 85),(R u37 Z1915 37),(R u57 Z2923 57)⟩,⟨⟨Z320,Z4006,Z320,Z320⟩,(R Z1363 u59 59),Z2158,Z3193⟩,⟨⟨Z550,Z4087,Z550,Z550⟩,Z1544,(R u112 Z2366 112),Z3465⟩,⟨(R u112 (R u80 Z823 80) 112),Z1735,(R u116 Z2626 116),Z3716⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3913,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1169 85),(R u37 Z1970 37),(R u121 Z2944 121)⟩,⟨⟨(R u65 Z441 65),(R Z4031 u20 20),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u12 Z1400 12),(R Z2196 u59 59),(R Z3258 u128 128)⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),Z4107,(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,Z1571,Z2401,Z3563⟩,⟨Z926,Z1773,(R u120 (R u116 Z2691 116) 120),Z3757⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3954,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u120 Z1226 120),(R (R Z2035 u48 48) u56 56),(R u121 Z3036 121)⟩,⟨⟨(R u12 Z474 12),Z4049,(R u12 Z474 12),(R u12 Z474 12)⟩,(R u85 Z1481 85),(R u112 Z2255 112),Z3322⟩,⟨⟨(R Z666 u69 69),Z4127,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1597,Z2428,Z3614⟩,⟨Z972,Z1817,(R Z2776 u56 56),Z3811⟩⟩,⟨⟨⟨(R Z192 u76 76),Z3974,(R Z192 u76 76),(R Z192 u76 76)⟩,Z1302,(R u121 Z2093 121),(R u121 Z3137 121)⟩,⟨⟨(R Z511 u76 76),Z4067,(R Z511 u76 76),(R Z511 u76 76)⟩,Z1520,(R u101 Z2322 101),Z3408⟩,⟨⟨Z724,Z4156,Z724,Z724⟩,(R u37 (R u1 Z1672 1) 37),(R (R Z2562 u52 52) u58 58),Z3661⟩,⟨(R u85 Z1064 85),(R u37 Z1882 37),(R u120 Z2839 120),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3896,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1128,(R u101 Z1934 101),(R u57 Z2928 57)⟩,⟨⟨Z346,(R Z4017 u20 20),Z346,Z346⟩,(R Z1367 u59 59),Z2164,(R Z3207 u128 128)⟩,⟨⟨Z556,Z4091,Z556,Z556⟩,Z1550,(R u112 Z2370 112),Z3495⟩,⟨(R u21 (R u1 Z847 1) 21),Z1752,(R u116 Z2677 116),Z3724⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3940,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1182,(R u101 Z1985 101),(R u121 Z2976 121)⟩,⟨⟨Z455,Z4035,Z455,Z455⟩,Z1407,Z2214,(R Z3262 u128 128)⟩,⟨⟨Z622,Z4112,Z622,Z622⟩,Z1582,(R u112 Z2411 112),Z3570⟩,⟨(R Z932 u81 81),Z1785,Z2700,Z3775⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3960,(R u12 Z146 12),(R u12 Z146 12)⟩,(R u57 Z1242 57),(R u112 Z2048 112),(R u121 Z3040 121)⟩,⟨⟨Z478,Z4053,Z478,Z478⟩,(R u85 Z1490 85),Z2263,Z3328⟩,⟨⟨Z671,Z4132,Z671,Z671⟩,Z1603,(R u112 (R u80 Z2470 80) 112),Z3619⟩,⟨(R Z988 u81 81),(R Z1840 u44 44),(R u120 Z2793 120),Z3821⟩⟩,⟨⟨⟨Z262,Z3980,Z262,Z262⟩,(R Z1314 u58 58),(R u121 Z2106 121),(R u121 Z3150 121)⟩,⟨⟨(R u12 Z516 12),Z4072,(R u12 Z516 12),(R u12 Z516 12)⟩,Z1529,Z2336,Z3434⟩,⟨⟨(R Z749 u16 16),Z4160,(R Z749 u16 16),(R Z749 u16 16)⟩,(R u101 (R u65 Z1698 65) 101),(R u116 Z2579 116),Z3668⟩,⟨Z1076,(R u101 Z1891 101),Z2849,Z3872⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3878,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1083 21),Z1905,(R u120 Z2888 120)⟩,⟨⟨(R Z294 u69 69),Z3989,(R Z294 u69 69),(R Z294 u69 69)⟩,(R Z1338 u92 92),(R (R Z2138 u44 44) u58 58),Z3168⟩,⟨⟨(R u12 Z521 12),Z4078,(R u12 Z521 12),(R u12 Z521 12)⟩,Z1537,Z2349,Z3449⟩,⟨Z776,Z1724,Z2610,Z3694⟩⟩,⟨⟨⟨Z61,Z3903,Z61,Z61⟩,(R u21 Z1142 21),(R u101 Z1941 101),(R u121 Z2934 121)⟩,⟨⟨Z406,(R Z4022 u20 20),Z406,Z406⟩,(R Z1390 u92 92),Z2169,(R u64 Z3215 64)⟩,⟨⟨(R u12 Z568 12),Z4099,(R u12 Z568 12),(R u12 Z568 12)⟩,Z1559,Z2380,Z3517⟩,⟨Z903,Z1759,(R u116 Z2683 116),Z3746⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3946,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u120 Z1215 120),(R u101 Z1997 101),(R u121 Z2981 121)⟩,⟨⟨Z465,Z4040,Z465,Z465⟩,(R u21 Z1449 21),Z2220,(R u64 Z3277 64)⟩,⟨⟨Z651,Z4118,Z651,Z651⟩,Z1587,(R u112 Z2416 112),Z3579⟩,⟨(R Z957 u20 20),Z1800,(R u101 (R u85 Z2736 85) 101),Z3783⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3966,(R u12 Z159 12),(R u12 Z159 12)⟩,(R u121 Z1265 121),(R u120 (R u112 Z2057 112) 120),(R u116 Z3092 116)⟩,⟨⟨Z502,Z4059,Z502,Z502⟩,Z1511,(R u37 Z2284 37),Z3340⟩,⟨⟨(R Z697 u16 16),Z4146,(R Z697 u16 16),(R Z697 u16 16)⟩,Z1634,Z2488,Z3641⟩,⟨(R u116 Z1031 116),(R u116 Z1854 116),Z2799,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3882,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1104 85),(R u37 Z1910 37),(R u120 (R u116 Z2897 116) 120)⟩,⟨⟨Z305,Z3997,Z305,Z305⟩,Z1343,(R (R Z2143 u44 44) u58 58),Z3178⟩,⟨⟨Z531,Z4082,Z531,Z531⟩,Z1541,(R u112 Z2359 112),Z3458⟩,⟨(R u112 (R u80 Z813 80) 112),Z1729,(R (R Z2619 u52 52) u59 59),Z3712⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3908,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1159 85),(R u37 Z1960 37),(R u121 Z2939 121)⟩,⟨⟨(R u65 Z434 65),(R Z4027 u20 20),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1395,(R (R Z2193 u44 44) u59 59),Z3231⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),Z4103,(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,Z1566,Z2398,Z3525⟩,⟨Z921,Z1770,(R u116 Z2688 116),Z3754⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3950,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u120 Z1221 120),Z2011,(R u121 Z3027 121)⟩,⟨⟨(R u12 Z471 12),Z4045,(R u12 Z471 12),(R u12 Z471 12)⟩,(R u21 Z1462 21),Z2251,Z3318⟩,⟨⟨Z660,Z4123,Z660,Z660⟩,Z1592,Z2421,Z3598⟩,⟨Z969,Z1813,Z2753,Z3791⟩⟩,⟨⟨⟨Z179,Z3970,Z179,Z179⟩,(R u121 Z1277 121),(R u57 Z2074 57),(R u57 Z3111 57)⟩,⟨⟨(R Z506 u76 76),Z4064,(R Z506 u76 76),(R Z506 u76 76)⟩,Z1517,(R u101 Z2311 101),Z3372⟩,⟨⟨(R u80 Z709 80),Z4151,(R u80 Z709 80),(R u80 Z709 80)⟩,(R (R Z1654 u92 92) u128 128),Z2541,Z3653⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1875 37),Z2824,Z3860⟩⟩⟩,⟨⟨⟨⟨Z35,Z3889,Z35,Z35⟩,(R u85 Z1110 85),Z1931,(R u57 Z2924 57)⟩,⟨⟨Z332,Z4011,Z332,Z332⟩,(R Z1364 u59 59),Z2160,Z3204⟩,⟨⟨Z551,Z4088,Z551,Z551⟩,Z1545,(R u112 Z2367 112),Z3467⟩,⟨(R u80 (R Z824 u76 76) 80),Z1749,Z2636,Z3718⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3915,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1170 85),(R u37 Z1972 37),(R u121 Z2945 121)⟩,⟨⟨(R u65 Z443 65),(R Z4032 u20 20),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1401,Z2200,(R Z3259 u128 128)⟩,⟨⟨Z618,Z4108,Z618,Z618⟩,Z1572,Z2402,Z3564⟩,⟨Z927,Z1774,(R u120 (R u116 Z2692 116) 120),Z3763⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3955,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u120 Z1227 120),(R u112 Z2042 112),(R u121 Z3037 121)⟩,⟨⟨(R u12 Z475 12),Z4050,(R u12 Z475 12),(R u12 Z475 12)⟩,(R u85 Z1482 85),Z2257,Z3323⟩,⟨⟨(R Z668 u69 69),Z4128,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1598,Z2434,Z3615⟩,⟨Z979,Z1818,(R Z2777 u56 56),Z3817⟩⟩,⟨⟨⟨(R Z193 u76 76),Z3975,(R Z193 u76 76),(R Z193 u76 76)⟩,(R Z1310 u58 58),(R u121 Z2096 121),(R u121 Z3138 121)⟩,⟨⟨Z512,Z4068,Z512,Z512⟩,Z1521,Z2325,Z3427⟩,⟨⟨Z738,Z4157,Z738,Z738⟩,(R u37 (R u1 Z1677 1) 37),(R (R Z2563 u52 52) u58 58),Z3663⟩,⟨(R u85 Z1066 85),(R u37 (R Z1888 u5 5) 37),(R u120 Z2840 120),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3897,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1129,(R u101 Z1936 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R Z347 u69 69),(R Z4018 u20 20),(R Z347 u69 69),(R Z347 u69 69)⟩,Z1379,Z2165,(R Z3208 u128 128)⟩,⟨⟨Z557,Z4092,Z557,Z557⟩,Z1551,(R u112 Z2371 112),Z3500⟩,⟨(R u21 (R u1 Z849 1) 21),Z1753,(R u120 (R u116 Z2678 116) 120),Z3733⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3941,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1190,(R u101 Z1987 101),(R u121 Z2977 121)⟩,⟨⟨Z459,Z4036,Z459,Z459⟩,(R u12 Z1410 12),Z2215,Z3263⟩,⟨⟨(R Z642 u5 5),Z4113,(R Z642 u5 5),(R Z642 u5 5)⟩,Z1583,(R u112 Z2412 112),Z3572⟩,⟨(R Z934 u81 81),Z1787,(R u37 (R u21 Z2710 21) 37),Z3776⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3961,(R u12 Z150 12),(R u12 Z150 12)⟩,(R u57 Z1245 57),(R u120 (R u112 Z2051 112) 120),(R u121 Z3041 121)⟩,⟨⟨Z479,Z4054,Z479,Z479⟩,Z1496,(R u112 Z2266 112),Z3330⟩,⟨⟨Z677,Z4141,Z677,Z677⟩,Z1605,(R u112 (R u80 Z2474 80) 112),Z3620⟩,⟨Z1016,(R (R Z1842 u44 44) u52 52),(R u120 Z2794 120),Z3823⟩⟩,⟨⟨⟨Z264,(R Z3981 u20 20),Z264,Z264⟩,Z1331,(R u121 Z2109 121),Z3155⟩,⟨⟨(R u12 Z517 12),Z4073,(R u12 Z517 12),(R u12 Z517 12)⟩,Z1530,Z2339,Z3436⟩,⟨⟨(R u80 Z751 80),Z4161,(R u80 Z751 80),(R u80 Z751 80)⟩,(R u101 (R u65 Z1703 65) 101),(R u116 Z2580 116),Z3670⟩,⟨(R u21 Z1077 21),(R u101 Z1894 101),Z2850,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3879,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1085 21),(R u37 Z1906 37),(R u120 Z2889 120)⟩,⟨⟨(R Z297 u69 69),Z3990,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1339,(R (R Z2140 u44 44) u58 58),(R u64 Z3172 64)⟩,⟨⟨(R u12 Z522 12),Z4079,(R u12 Z522 12),(R u12 Z522 12)⟩,Z1538,(R Z2353 u48 48),Z3452⟩,⟨(R u80 Z806 80),Z1726,(R (R Z2615 u52 52) u59 59),Z3707⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3904,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1144 21),Z1957,(R u121 Z2935 121)⟩,⟨⟨(R u1 Z408 1),(R Z4023 u20 20),(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1391 u92 92),Z2170,(R u64 Z3219 64)⟩,⟨⟨(R u12 Z573 12),Z4100,(R u12 Z573 12),(R u12 Z573 12)⟩,Z1560,Z2382,Z3521⟩,⟨(R Z904 u20 20),Z1761,(R u120 (R u116 Z2684 116) 120),Z3749⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3947,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u120 Z1217 120),(R u101 Z1998 101),(R u121 Z2982 121)⟩,⟨⟨Z466,Z4042,Z466,Z466⟩,(R u21 Z1452 21),Z2221,(R u64 (R (R Z3288 u48 48) u56 56) 64)⟩,⟨⟨Z654,Z4119,Z654,Z654⟩,Z1588,(R u112 Z2417 112),Z3582⟩,⟨(R Z959 u20 20),Z1808,(R u101 (R u85 Z2742 85) 101),Z3784⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3967,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u121 Z1268 121),Z2064,(R (R Z3101 u92 92) u128 128)⟩,⟨⟨Z503,Z4060,Z503,Z503⟩,Z1512,(R u37 Z2287 37),Z3341⟩,⟨⟨(R u80 Z700 80),Z4147,(R u80 Z700 80),(R u80 Z700 80)⟩,(R u80 Z1635 80),(R u57 Z2490 57),Z3644⟩,⟨(R Z1036 u92 92),Z1866,Z2804,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3886,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1107 85),(R u37 Z1911 37),(R u120 Z2901 120)⟩,⟨⟨Z308,Z4001,Z308,Z308⟩,Z1349,Z2154,(R Z3183 u58 58)⟩,⟨⟨Z532,Z4083,Z532,Z532⟩,Z1542,Z2361,Z3462⟩,⟨(R u112 (R u80 Z818 80) 112),Z1732,(R Z2620 u59 59),Z3713⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3911,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1166 85),(R u37 Z1961 37),(R u121 Z2940 121)⟩,⟨⟨(R u65 Z437 65),(R Z4028 u20 20),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u12 Z1397 12),(R (R Z2194 u44 44) u59 59),(R Z3237 u59 59)⟩,⟨⟨(R (R u12 Z589 12) u44 44),Z4104,(R (R u12 Z589 12) u44 44),(R (R u12 Z589 12) u44 44)⟩,Z1569,Z2399,Z3550⟩,⟨Z923,Z1771,(R u116 Z2689 116),Z3755⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3951,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u120 Z1223 120),Z2018,(R u121 Z3028 121)⟩,⟨⟨(R u12 Z472 12),Z4047,(R u12 Z472 12),(R u12 Z472 12)⟩,(R u85 Z1475 85),Z2252,Z3319⟩,⟨⟨Z663,Z4125,Z663,Z663⟩,Z1595,Z2425,Z3602⟩,⟨Z970,Z1814,Z2770,Z3792⟩⟩,⟨⟨⟨Z183,Z3971,Z183,Z183⟩,(R Z1282 u81 81),(R u57 Z2076 57),Z3129⟩,⟨⟨(R Z507 u76 76),Z4065,(R Z507 u76 76),(R Z507 u76 76)⟩,Z1518,(R u101 Z2317 101),Z3375⟩,⟨⟨(R u80 Z710 80),Z4152,(R u80 Z710 80),(R u80 Z710 80)⟩,Z1659,Z2551,Z3656⟩,⟨(R u85 Z1060 85),(R u37 Z1878 37),(R Z2830 u56 56),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3891,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1111 85),(R u101 Z1932 101),(R u57 Z2926 57)⟩,⟨⟨Z333,Z4013,Z333,Z333⟩,(R Z1365 u59 59),Z2161,(R Z3205 u128 128)⟩,⟨⟨Z554,Z4089,Z554,Z554⟩,Z1546,(R u112 Z2368 112),Z3488⟩,⟨(R u21 (R u1 Z836 1) 21),Z1750,Z2639,Z3721⟩⟩,⟨⟨⟨Z87,Z3916,Z87,Z87⟩,(R u85 Z1171 85),(R u37 Z1974 37),(R u121 Z2973 121)⟩,⟨⟨(R u65 Z449 65),(R Z4033 u20 20),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u12 Z1404 12),Z2205,(R Z3260 u128 128)⟩,⟨⟨Z619,Z4109,Z619,Z619⟩,Z1573,(R Z2406 u48 48),Z3568⟩,⟨(R Z930 u81 81),Z1775,(R u116 Z2693 116),Z3765⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3958,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1235,(R u120 (R u112 Z2045 112) 120),(R u121 Z3038 121)⟩,⟨⟨Z476,Z4051,Z476,Z476⟩,(R u85 Z1487 85),(R u112 Z2260 112),Z3325⟩,⟨⟨(R Z669 u69 69),Z4130,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1599,(R u112 (R u80 Z2465 80) 112),Z3616⟩,⟨Z980,Z1822,(R u120 Z2790 120),Z3818⟩⟩,⟨⟨⟨Z258,Z3978,Z258,Z258⟩,(R Z1311 u58 58),(R u121 Z2100 121),(R u121 Z3143 121)⟩,⟨⟨(R u12 Z513 12),Z4069,(R u12 Z513 12),(R u12 Z513 12)⟩,Z1524,Z2329,Z3432⟩,⟨⟨(R Z745 u16 16),Z4158,(R Z745 u16 16),(R Z745 u16 16)⟩,(R u37 (R u1 Z1678 1) 37),(R (R Z2565 u52 52) u58 58),Z3665⟩,⟨(R u85 Z1068 85),(R u101 Z1889 101),(R u120 Z2841 120),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z3900 u20 20),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1130 21),(R u101 Z1937 101),(R u121 Z2930 121)⟩,⟨⟨Z353,(R Z4019 u20 20),Z353,Z353⟩,Z1384,Z2166,Z3209⟩,⟨⟨Z558,Z4093,Z558,Z558⟩,Z1553,Z2372,Z3501⟩,⟨Z883,Z1755,(R u120 (R u116 Z2679 116) 120),Z3735⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3943 u20 20),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1196,(R u101 Z1988 101),(R u121 Z2978 121)⟩,⟨⟨(R u12 Z460 12),Z4037,(R u12 Z460 12),(R u12 Z460 12)⟩,(R u12 Z1413 12),Z2217,(R u64 Z3265 64)⟩,⟨⟨(R Z644 u5 5),Z4114,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1584,(R u112 Z2413 112),Z3574⟩,⟨Z936,Z1788,(R u37 (R u21 Z2716 21) 37),Z3778⟩⟩,⟨⟨⟨(R u12 Z152 12),(R Z3963 u20 20),(R u12 Z152 12),(R u12 Z152 12)⟩,(R u57 Z1248 57),(R u120 Z2053 120),Z3050⟩,⟨⟨Z491,Z4055,Z491,Z491⟩,Z1500,(R Z2273 u76 76),Z3331⟩,⟨⟨Z681,Z4142,Z681,Z681⟩,Z1606,(R u112 (R u80 Z2476 80) 112),Z3632⟩,⟨(R u116 Z1019 116),(R (R Z1843 u44 44) u52 52),(R u120 Z2795 120),Z3825⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3983,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1335 u92 92),Z2117,Z3158⟩,⟨⟨(R u12 Z518 12),Z4074,(R u12 Z518 12),(R u12 Z518 12)⟩,Z1532,Z2346,Z3437⟩,⟨⟨(R u80 Z752 80),Z4165,(R u80 Z752 80),(R u80 Z752 80)⟩,(R u101 (R u65 Z1704 65) 101),(R u116 Z2583 116),Z3672⟩,⟨(R u21 Z1080 21),(R u101 Z1895 101),Z2852,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3880,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1086 21),(R u37 Z1907 37),(R u120 (R u116 Z2891 116) 120)⟩,⟨⟨(R Z298 u69 69),Z3993,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1340 u92 92),(R (R Z2141 u44 44) u58 58),(R u64 Z3173 64)⟩,⟨⟨Z524,Z4080,Z524,Z524⟩,Z1539,(R u112 Z2356 112),Z3454⟩,⟨(R u112 (R u80 Z807 80) 112),Z1727,(R (R Z2616 u52 52) u59 59),Z3708⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3905,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1156 85),Z1958,(R u121 Z2937 121)⟩,⟨⟨(R u1 Z415 1),(R Z4024 u20 20),(R u1 Z415 1),(R u1 Z415 1)⟩,(R Z1392 u92 92),Z2188,(R u64 Z3220 64)⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4101,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,Z1563,Z2394,Z3522⟩,⟨(R Z906 u20 20),Z1763,(R u120 (R u116 Z2685 116) 120),Z3752⟩⟩,⟨⟨⟨Z113,Z3948,Z113,Z113⟩,(R u120 Z1218 120),(R u101 Z1999 101),Z2998⟩,⟨⟨Z469,Z4043,Z469,Z469⟩,(R u21 Z1456 21),Z2222,(R u64 (R (R Z3289 u48 48) u56 56) 64)⟩,⟨⟨Z656,Z4121,Z656,Z656⟩,Z1589,(R u112 Z2418 112),Z3586⟩,⟨Z967,Z1809,(R u101 (R u85 Z2745 85) 101),Z3786⟩⟩,⟨⟨⟨Z173,Z3968,Z173,Z173⟩,(R u121 Z1271 121),(R u57 Z2067 57),Z3105⟩,⟨⟨Z504,Z4062,Z504,Z504⟩,Z1513,(R u37 Z2290 37),Z3347⟩,⟨⟨Z703,Z4148,Z703,Z703⟩,(R u80 Z1640 80),Z2511,Z3651⟩,⟨(R u21 Z1052 21),(R u37 Z1873 37),Z2806,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3887,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1108 85),(R u37 Z1913 37),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z309,Z4003,Z309,Z309⟩,Z1352,Z2156,Z3192⟩,⟨⟨Z538,Z4084,Z538,Z538⟩,Z1543,Z2365,Z3463⟩,⟨(R u112 (R u80 Z819 80) 112),Z1734,(R u116 Z2623 116),Z3715⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3912,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1168 85),(R u37 Z1969 37),(R u121 Z2941 121)⟩,⟨⟨(R u65 Z440 65),(R Z4029 u20 20),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1398,(R (R Z2195 u44 44) u59 59),Z3257⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),Z4106,(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,Z1570,Z2400,Z3559⟩,⟨Z924,Z1772,(R u120 (R u116 Z2690 116) 120),Z3756⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3953,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u120 Z1224 120),Z2024,(R u121 Z3029 121)⟩,⟨⟨(R u12 Z473 12),Z4048,(R u12 Z473 12),(R u12 Z473 12)⟩,(R u85 Z1478 85),(R u112 Z2254 112),Z3321⟩,⟨⟨(R Z665 u69 69),Z4126,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1596,Z2427,Z3613⟩,⟨Z971,Z1815,Z2771,Z3810⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3973,(R Z189 u76 76),(R Z189 u76 76)⟩,Z1288,(R u57 Z2080 57),(R u121 Z3132 121)⟩,⟨⟨(R Z508 u76 76),Z4066,(R Z508 u76 76),(R Z508 u76 76)⟩,Z1519,(R u101 Z2320 101),Z3401⟩,⟨⟨Z722,Z4153,Z722,Z722⟩,(R u37 (R u1 Z1666 1) 37),Z2560,Z3658⟩,⟨(R u85 Z1062 85),(R u37 Z1879 37),(R u120 Z2837 120),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3892,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1112 85),(R u101 Z1933 101),(R u57 Z2927 57)⟩,⟨⟨Z336,Z4015,Z336,Z336⟩,(R Z1366 u59 59),Z2163,(R Z3206 u128 128)⟩,⟨⟨Z555,Z4090,Z555,Z555⟩,Z1547,(R u112 Z2369 112),Z3491⟩,⟨(R u21 (R u1 Z842 1) 21),Z1751,Z2646,Z3722⟩⟩,⟨⟨⟨Z88,Z3917,Z88,Z88⟩,Z1180,Z1983,(R u121 Z2975 121)⟩,⟨⟨(R u65 Z450 65),Z4034,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u12 Z1406 12),Z2211,(R Z3261 u128 128)⟩,⟨⟨Z621,Z4111,Z621,Z621⟩,Z1580,(R u112 Z2409 112),Z3569⟩,⟨(R Z931 u81 81),Z1782,(R u116 Z2697 116),Z3773⟩⟩,⟨⟨⟨Z141,Z3959,Z141,Z141⟩,(R u57 Z1239 57),(R u120 Z2047 120),(R u121 Z3039 121)⟩,⟨⟨Z477,Z4052,Z477,Z477⟩,(R u85 Z1488 85),(R u112 Z2261 112),Z3327⟩,⟨⟨(R Z670 u69 69),Z4131,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1600,(R u112 (R u80 Z2468 80) 112),Z3618⟩,⟨(R Z985 u81 81),(R (R Z1839 u44 44) u52 52),(R u120 Z2792 120),Z3820⟩⟩,⟨⟨⟨Z261,Z3979,Z261,Z261⟩,(R Z1312 u58 58),(R u121 Z2102 121),(R u121 Z3144 121)⟩,⟨⟨(R u12 Z515 12),Z4071,(R u12 Z515 12),(R u12 Z515 12)⟩,Z1527,Z2335,Z3433⟩,⟨⟨(R Z747 u16 16),Z4159,(R Z747 u16 16),(R Z747 u16 16)⟩,(R u101 (R u65 Z1692 65) 101),(R (R Z2567 u52 52) u58 58),Z3666⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1890 101),(R u120 Z2842 120),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3901,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1133 21),(R u101 Z1938 101),(R u121 Z2931 121)⟩,⟨⟨Z365,(R Z4020 u20 20),Z365,Z365⟩,(R Z1388 u92 92),Z2167,(R Z3210 u128 128)⟩,⟨⟨(R Z559 u76 76),Z4097,(R Z559 u76 76),(R Z559 u76 76)⟩,Z1554,Z2374,Z3503⟩,⟨Z901,Z1756,(R u120 (R u116 Z2680 116) 120),Z3742⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3944,(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z1205 u20 20) u56 56),(R u101 Z1995 101),(R u121 Z2979 121)⟩,⟨⟨(R u12 Z462 12),Z4038,(R u12 Z462 12),(R u12 Z462 12)⟩,(R Z1416 u20 20),Z2218,(R u64 Z3268 64)⟩,⟨⟨Z645,Z4116,Z645,Z645⟩,Z1585,(R u112 Z2414 112),Z3577⟩,⟨Z954,Z1796,(R u37 (R u21 Z2719 21) 37),Z3780⟩⟩,⟨⟨⟨Z154,Z3964,Z154,Z154⟩,(R u57 Z1251 57),(R u120 (R u112 Z2054 112) 120),Z3052⟩,⟨⟨Z492,Z4057,Z492,Z492⟩,Z1506,Z2276,Z3337⟩,⟨⟨(R Z692 u16 16),Z4143,(R Z692 u16 16),(R Z692 u16 16)⟩,(R u64 Z1610 64),(R u112 (R u80 Z2479 80) 112),Z3635⟩,⟨(R u116 Z1022 116),(R (R Z1844 u44 44) u52 52),Z2796,Z3830⟩⟩,⟨⟨⟨Z285,Z3985,Z285,Z285⟩,(R Z1336 u92 92),Z2122,(R u64 Z3160 64)⟩,⟨⟨(R u12 Z519 12),Z4076,(R u12 Z519 12),(R u12 Z519 12)⟩,Z1533,Z2347,Z3439⟩,⟨⟨(R u80 Z753 80),Z4166,(R u80 Z753 80),(R u80 Z753 80)⟩,Z1712,Z2592,Z3688⟩,⟨(R u21 Z1081 21),(R u101 Z1898 101),Z2858,Z3875⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

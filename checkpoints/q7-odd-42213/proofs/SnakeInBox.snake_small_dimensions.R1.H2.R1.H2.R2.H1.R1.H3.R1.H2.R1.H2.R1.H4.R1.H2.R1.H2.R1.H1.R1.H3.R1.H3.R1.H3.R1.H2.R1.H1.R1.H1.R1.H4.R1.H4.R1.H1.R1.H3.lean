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
private def s2720930 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 117111747289221) (lf 3441021) (lf 9518817198302440767492)) (node (lf 1237015) (lf 999917878962077846) (lf 117660629778496) (lf 1237015)) (node (lf 127005875364007) (lf 15503794345) (lf 127005875364007) (lf 127005875364007)) (node (lf 35737953542169) (lf 139105067180253) (lf 35737953542169) (lf 35737953542169))) (node (node (lf 79187223900077411688054791) (lf 12175328519692063703106) (lf 109961363914776) (lf 79187223900077411688054791)) (node (lf 1261021641035644936) (lf 1558297154291458074) (lf 17047249022) (lf 1261021641035644936)) (node (lf 12684992653) (lf 139104127393965) (lf 12684992653) (lf 12684992653)) (node (lf 68723570810909) (lf 211114689265784) (lf 68723570810909) (lf 68723570810909))) (node (node (lf 7379454317793767399556) (lf 14027448519) (lf 15435874339) (lf 7379454317793767399556)) (node (lf 10478164998020038557708) (lf 139103053717661) (lf 136354743648356) (lf 10478164998020038557708)) (node (lf 106114751766697) (lf 2056437) (lf 106114751766697) (lf 106114751766697)) (node (lf 9298010295745849426076) (lf 3309867) (lf 9298010295745849426076) (lf 9298010295745849426076))) (node (node (lf 99516071190675) (lf 14430134419) (lf 17047027838) (lf 99516071190675)) (node (lf 864778000343957648) (lf 1827033) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 1098981675319574676) (lf 991335) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 11806208975238779568176) (lf 3473749) (lf 11806208975238779568176) (lf 11806208975238779568176)))) (node (node (node (lf 1204359) (lf 56630151028807) (lf 11275468816) (lf 1204359)) (node (lf 47832447000599) (lf 119311441764505) (lf 139650862661696) (lf 47832447000599)) (node (lf 792726454291169416) (lf 2039977) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 11511308769138242404404) (lf 1139548161054572732) (lf 11511308769138242404404) (lf 11511308769138242404404))) (node (node (lf 11208417415) (lf 1695939) (lf 15771828248) (lf 11208417415)) (node (lf 84122774184073) (lf 51133398294557) (lf 139651399532616) (lf 84122774184073)) (node (lf 11879702695) (lf 17114718383) (lf 11879702695) (lf 11879702695)) (node (lf 139100906021045) (lf 3252619) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 918828892453732493) (lf 44535523123217) (lf 12886278208) (lf 918828892453732493)) (node (lf 10671579287) (lf 69825364418591) (lf 138553901154406) (lf 10671579287)) (node (lf 11879653521) (lf 2056371) (lf 11879653521) (lf 11879653521)) (node (lf 140200686117051) (lf 3309881) (lf 140200686117051) (lf 140200686117051))) (node (node (lf 117110136283283) (lf 1531274456545656852) (lf 126455917625396) (lf 117110136283283)) (node (lf 99517413531813) (lf 122060556402896) (lf 99517413531813) (lf 99517413531813)) (node (lf 105015642841239) (lf 1040471) (lf 105015642841239) (lf 105015642841239)) (node (lf 12953559217) (lf 3359067) (lf 12953559217) (lf 12953559217)))) (node (node (node (lf 1089541) (lf 118210990497927) (lf 85772107743256) (lf 1089541)) (node (lf 118207768879239) (lf 136903762043081) (lf 15435874371) (lf 118207768879239)) (node (lf 1532079) (lf 1925347) (lf 1532079) (lf 1532079)) (node (lf 16845873339) (lf 140204511707358) (lf 16845873339) (lf 16845873339))) (node (node (lf 40133852209159) (lf 14027432133) (lf 11275567132) (lf 40133852209159)) (node (lf 32437673631771) (lf 16980353243) (lf 139652204838996) (lf 32437673631771)) (node (lf 16040452263) (lf 9372022478413690945710) (lf 16040452263) (lf 16040452263)) (node (lf 139101174472885) (lf 3473689) (lf 139101174472885) (lf 139101174472885))) (node (node (lf 10134659219) (lf 1712333) (lf 14228455508) (lf 10134659219)) (node (lf 1302681) (lf 14967038159) (lf 17046683755) (lf 1302681)) (node (lf 12550856883) (lf 16712114389) (lf 12550856883) (lf 12550856883)) (node (lf 105015911309471) (lf 3547567) (lf 105015911309471) (lf 105015911309471))) (node (node (lf 99516339626117) (lf 9003002018649834406036) (lf 12214362166) (lf 99516339626117)) (node (lf 125906229502117) (lf 195719848296484) (lf 125906229502117) (lf 125906229502117)) (node (lf 100617260679318) (lf 16712106200) (lf 100617260679318) (lf 100617260679318)) (node (lf 1630403) (lf 3424613) (lf 1630403) (lf 1630403)))) (node (node (node (lf 11074183301) (lf 8486430125394151096454) (lf 100065759117336) (lf 11074183301)) (node (lf 118209782145159) (lf 136903762026697) (lf 16644595832) (lf 118209782145159)) (node (lf 11879686309) (lf 16980484325) (lf 11879686309) (lf 11879686309)) (node (lf 1548349) (lf 8523849849) (lf 1548349) (lf 1548349))) (node (node (lf 92918464454789) (lf 13758931085) (lf 136349911810076) (lf 92918464454789)) (node (lf 981871590655615122) (lf 14832803997) (lf 136353804124246) (lf 981871590655615122)) (node (lf 1450033) (lf 1958065) (lf 1450033) (lf 1450033)) (node (lf 139100905971869) (lf 3522847) (lf 139100905971869) (lf 139100905971869))) (node (node (lf 29139004497941) (lf 14430150867) (lf 1376363) (lf 29139004497941)) (node (lf 1286289) (lf 17114587295) (lf 139654889193596) (lf 1286289)) (node (lf 1387141674136010772) (lf 16980549813) (lf 1387141674136010772) (lf 1387141674136010772)) (node (lf 140200551768223) (lf 3293515) (lf 140200551768223) (lf 140200551768223))) (node (node (lf 6641530511650192507012) (lf 1540282755446259734) (lf 138550679928886) (lf 6641530511650192507012)) (node (lf 1368103) (lf 15503777959) (lf 1368103) (lf 1368103)) (node (lf 31339772813337) (lf 17114816731) (lf 31339772813337) (lf 31339772813337)) (node (lf 55531042054213) (lf 3252619) (lf 55531042054213) (lf 55531042054213))))) (node (node (node (node (lf 1106053) (lf 125908377182341) (lf 3383707) (lf 1106053)) (node (lf 17044108140563) (lf 999917328870719638) (lf 126456722931776) (lf 17044108140563)) (node (lf 1035923583082487942) (lf 2040037) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 66524816023605) (lf 139104127525053) (lf 66524816023605) (lf 66524816023605))) (node (node (lf 10134560903) (lf 1695949) (lf 117657945423896) (lf 10134560903)) (node (lf 1261038683667218452) (lf 14967070875) (lf 117661166649416) (lf 1261038683667218452)) (node (lf 15906349229) (lf 9298226494919463764140) (lf 15906349229) (lf 15906349229)) (node (lf 106115557187765) (lf 3162371) (lf 106115557187765) (lf 106115557187765))) (node (node (lf 24740957921293) (lf 16040714439) (lf 16643981347) (lf 24740957921293)) (node (lf 12684861595) (lf 139103053652125) (lf 15435915366) (lf 12684861595)) (node (lf 11879686313) (lf 2007251) (lf 11879686313) (lf 11879686313)) (node (lf 69823350956063) (lf 3391797) (lf 69823350956063) (lf 69823350956063))) (node (node (lf 117108257235091) (lf 1744981) (lf 109963242962996) (lf 117108257235091)) (node (lf 303139) (lf 1827025) (lf 303139) (lf 303139)) (node (lf 1098977826827436180) (lf 991319) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 106115691421873) (lf 3490133) (lf 106115691421873) (lf 106115691421873)))) (node (node (node (lf 1597575) (lf 56630687899719) (lf 117657408552976) (lf 1597575)) (node (lf 100615582834835) (lf 14564384969) (lf 14362001475) (lf 100615582834835)) (node (lf 10994736881380318609442) (lf 1646761) (lf 10994736881380318609442) (lf 10994736881380318609442)) (node (lf 12819341499) (lf 1139548160517701820) (lf 12819341499) (lf 12819341499))) (node (node (lf 13355901063) (lf 1794255) (lf 136349643374616) (lf 13355901063)) (node (lf 10268893321) (lf 51132995575837) (lf 117661971955796) (lf 10268893321)) (node (lf 12819243183) (lf 16040714415) (lf 12819243183) (lf 12819243183)) (node (lf 139100906021021) (lf 3547567) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 1171471) (lf 44535388905489) (lf 1376323) (lf 1171471)) (node (lf 12819095707) (lf 69825364353055) (lf 139653412798566) (lf 12819095707)) (node (lf 12282405043) (lf 1728691) (lf 12282405043) (lf 12282405043)) (node (lf 106115691372719) (lf 3326265) (lf 106115691372719) (lf 106115691372719))) (node (node (lf 99516071190661) (lf 1531274456545656852) (lf 136351522422836) (lf 99516071190661)) (node (lf 95119098552453) (lf 1053968771944571074) (lf 95119098552453) (lf 95119098552453)) (node (lf 105015642742935) (lf 1040439) (lf 105015642742935) (lf 105015642742935)) (node (lf 106115624304816) (lf 3318163) (lf 106115624304816) (lf 106115624304816)))) (node (node (node (lf 9463472261) (lf 127008023109831) (lf 86871619387416) (lf 9463472261)) (node (lf 118209782161559) (lf 136903762043033) (lf 15436636262) (lf 118209782161559)) (node (lf 128655344124076) (lf 2056427) (lf 128655344124076) (lf 128655344124076)) (node (lf 12819325083) (lf 140204511707326) (lf 12819325083) (lf 12819325083))) (node (node (lf 40133852209157) (lf 15906513101) (lf 98966515908636) (lf 40133852209157)) (node (lf 50029859676187) (lf 139103053766869) (lf 125358687682646) (lf 50029859676187)) (node (lf 16040583343) (lf 1958125) (lf 16040583343) (lf 16040583343)) (node (lf 139101174472877) (lf 3490073) (lf 139101174472877) (lf 139101174472877))) (node (node (lf 10403111059) (lf 1712329) (lf 14362673238) (lf 10403111059)) (node (lf 1302673) (lf 17114587351) (lf 17047576702) (lf 1302673)) (node (lf 12282388627) (lf 16712114357) (lf 12282388627) (lf 12282388627)) (node (lf 140200551866551) (lf 3408201) (lf 140200551866551) (lf 140200551866551))) (node (node (lf 117108525670533) (lf 9002984002601856041108) (lf 117659958689846) (lf 117108525670533)) (node (lf 1026919682631073957) (lf 15906676901) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 104465886920854) (lf 17114833147) (lf 104465886920854) (lf 104465886920854)) (node (lf 1728707) (lf 3457381) (lf 1728707) (lf 1728707)))) (node (node (node (lf 13221666949) (lf 1646665) (lf 105563317338136) (lf 13221666949)) (node (lf 6715326495144419672198) (lf 119311307448473) (lf 16912449603) (lf 6715326495144419672198)) (node (lf 12685025453) (lf 16980484301) (lf 12685025453) (lf 12685025453)) (node (lf 35738221977629) (lf 8523849793) (lf 35738221977629) (lf 35738221977629))) (node (node (lf 92919001325701) (lf 15906611405) (lf 11275583518) (lf 92919001325701)) (node (lf 981886983952629915) (lf 16980353229) (lf 138552827412566) (lf 981886983952629915)) (node (lf 106114751783081) (lf 1941713) (lf 106114751783081) (lf 106114751783081)) (node (lf 139100905906333) (lf 3178789) (lf 139100905906333) (lf 139100905906333))) (node (node (lf 46731190542357) (lf 14698586323) (lf 1925288) (lf 46731190542357)) (node (lf 1581213) (lf 140202699612375) (lf 1581213) (lf 1581213)) (node (lf 103915996881045) (lf 16443547829) (lf 103915996881045) (lf 103915996881045)) (node (lf 7084410014100092207262) (lf 3342667) (lf 7084410014100092207262) (lf 7084410014100092207262))) (node (node (lf 7822122132367603810436) (lf 999917878962176198) (lf 139650191573046) (lf 7822122132367603810436)) (node (lf 100617059377319) (lf 2040039) (lf 100617059377319) (lf 100617059377319)) (node (lf 35737953558553) (lf 17114816699) (lf 35737953558553) (lf 35737953558553)) (node (lf 117111747322053) (lf 3449251) (lf 117111747322053) (lf 117111747322053))))) (node (node (node (node (lf 1204357) (lf 8412670172896167502018) (lf 3244417) (lf 1204357)) (node (lf 17044108140551) (lf 14564384981) (lf 136352327729216) (lf 17044108140551)) (node (lf 1035927981531652230) (lf 1876137) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 66524279119897) (lf 1139548161054703836) (lf 66524279119897) (lf 66524279119897))) (node (node (lf 13355786375) (lf 1679555) (lf 125354526933016) (lf 13355786375)) (node (lf 1261038683667202056) (lf 9224371956933029675162) (lf 126457259802696) (lf 1261038683667202056)) (node (lf 8707709976289488437388) (lf 17114718439) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 139101174472891) (lf 3187075) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 42333143965709) (lf 13893165199) (lf 12080971828) (lf 42333143965709)) (node (lf 12684861589) (lf 9298154428528259072156) (lf 15772467302) (lf 12684861589)) (node (lf 12953460909) (lf 2007219) (lf 12953460909) (lf 12953460909)) (node (lf 69823216705567) (lf 3506485) (lf 69823216705567) (lf 69823216705567))) (node (node (lf 99516339626131) (lf 186923151433748) (lf 117659824472116) (lf 99516339626131)) (node (lf 55528894341157) (lf 1810649) (lf 55528894341157) (lf 55528894341157)) (node (lf 1098981675319459988) (lf 991287) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 12953575613) (lf 3539285) (lf 12953575613) (lf 12953575613)))) (node (node (node (lf 1597587) (lf 118211393167559) (lf 136349106503696) (lf 1597587)) (node (lf 118207768879251) (lf 16711885015) (lf 14362894422) (lf 118207768879251)) (node (lf 1433773) (lf 1941739) (lf 1433773) (lf 1433773)) (node (lf 12685107379) (lf 1139544861982818492) (lf 12685107379) (lf 12685107379))) (node (node (lf 13356032135) (lf 1794243) (lf 138548666662936) (lf 13356032135)) (node (lf 972861642219094152) (lf 68725718556701) (lf 126458065109076) (lf 972861642219094152)) (node (lf 16040468655) (lf 140203773452495) (lf 16040468655) (lf 16040468655)) (node (lf 106115557138605) (lf 3358983) (lf 106115557138605) (lf 106115557138605))) (node (node (lf 43433863667727) (lf 14027448521) (lf 1597608) (lf 43433863667727)) (node (lf 14966579355) (lf 14967070935) (lf 16643981419) (lf 14966579355)) (node (lf 12550840499) (lf 1126034062429536434) (lf 12550840499) (lf 12550840499)) (node (lf 140200686117047) (lf 3350935) (lf 140200686117047) (lf 140200686117047))) (node (node (lf 117108257235077) (lf 9003002018649834406084) (lf 138550545711156) (lf 117108257235077)) (node (lf 99517145063557) (lf 1876069) (lf 99517145063557) (lf 99517145063557)) (node (lf 104465887019174) (lf 843863) (lf 104465887019174) (lf 104465887019174)) (node (lf 1597507) (lf 3514795) (lf 1597507) (lf 1597507)))) (node (node (node (lf 10000343173) (lf 118211393151111) (lf 11275534360) (lf 10000343173)) (node (lf 118209782145171) (lf 14564368585) (lf 1925187) (lf 118209782145171)) (node (lf 1417261) (lf 1941613) (lf 1417261) (lf 1417261)) (node (lf 12550824091) (lf 140204511576254) (lf 12550824091) (lf 12550824091))) (node (node (lf 40133852274697) (lf 14832738501) (lf 116558702215196) (lf 40133852274697)) (node (lf 120409073868947) (lf 14832804045) (lf 126458199326806) (lf 120409073868947)) (node (lf 16040452239) (lf 16040960209) (lf 16040452239) (lf 16040452239)) (node (lf 103915996946589) (lf 3522841) (lf 103915996946589) (lf 103915996946589))) (node (node (lf 12013756563) (lf 14027399313) (lf 15302197348) (lf 12013756563)) (node (lf 1581215) (lf 14967038111) (lf 138555109113976) (lf 1581215)) (node (lf 1482805) (lf 16980549861) (lf 1482805) (lf 1482805)) (node (lf 140200551833775) (lf 3457353) (lf 140200551833775) (lf 140200551833775))) (node (node (lf 117110136348821) (lf 9003002017000365523092) (lf 126456051843126) (lf 117110136348821)) (node (lf 1026915284316102788) (lf 1892455) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 855784546461073558) (lf 16980599003) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1859779) (lf 3539301) (lf 1859779) (lf 1859779)))) (node (node (node (lf 13221798021) (lf 1477224663142137864) (lf 10201096216) (lf 13221798021)) (node (lf 7895918115861830975622) (lf 16711885001) (lf 16913031292) (lf 7895918115861830975622)) (node (lf 12684992677) (lf 16980484269) (lf 12684992677) (lf 12684992677)) (node (lf 68723839311925) (lf 8523817025) (lf 68723839311925) (lf 68723839311925))) (node (node (lf 7379382255801213173892) (lf 8707854109071898083468) (lf 136350046027806) (lf 7379382255801213173892)) (node (lf 1286173) (lf 16980353181) (lf 139652339056726) (lf 1286173)) (node (lf 11879702697) (lf 15906513073) (lf 11879702697) (lf 11879702697)) (node (lf 7084401006900703232156) (lf 3227941) (lf 7084401006900703232156) (lf 7084401006900703232156))) (node (node (lf 46732801155093) (lf 14295916691) (lf 16644374648) (lf 46732801155093)) (node (lf 1581209) (lf 140202699579599) (lf 1581209) (lf 1581209)) (node (lf 846776247694688404) (lf 16443416757) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 9371810785588751483038) (lf 3375445) (lf 9371810785588751483038) (lf 9371810785588751483038))) (node (node (lf 7822230220957885309074) (lf 999917878962176150) (lf 12885450816) (lf 7822230220957885309074)) (node (lf 100616656707719) (lf 1892553) (lf 100616656707719) (lf 100616656707719)) (node (lf 66524816023607) (lf 2072701) (lf 66524816023607) (lf 66524816023607)) (node (lf 117111478853765) (lf 3187075) (lf 117111478853765) (lf 117111478853765))))) (node (node (node (node (lf 1597573) (lf 8412634141899923931268) (lf 83572547584016) (lf 1597573)) (node (lf 47830836387863) (lf 119311441764553) (lf 138551351017536) (lf 47830836387863)) (node (lf 11342749833) (lf 2040009) (lf 11342749833) (lf 11342749833)) (node (lf 66524816023577) (lf 1139548161054703804) (lf 66524816023577) (lf 66524816023577))) (node (node (lf 13355835527) (lf 1794253) (lf 126454038577176) (lf 13355835527)) (node (lf 10268893333) (lf 1810525) (lf 136352864600136) (lf 10268893333)) (node (lf 1433647) (lf 17114718415) (lf 1433647) (lf 1433647)) (node (lf 103916399665309) (lf 3227907) (lf 103916399665309) (lf 103916399665309))) (node (node (lf 95117487743109) (lf 1712209) (lf 12215189558) (lf 95117487743109)) (node (lf 10551816850382935736334) (lf 69825364451359) (lf 136354877866086) (lf 10551816850382935736334)) (node (lf 12953460905) (lf 2056403) (lf 12953460905) (lf 12953460905)) (node (lf 106115691405495) (lf 3522869) (lf 106115691405495) (lf 106115691405495))) (node (node (lf 117108525670547) (lf 186922681532436) (lf 125356405981236) (lf 117108525670547)) (node (lf 10773132750418740527108) (lf 1810641) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1499191) (lf 1040487) (lf 1499191) (lf 1499191)) (node (lf 12953575601) (lf 3359063) (lf 12953575601) (lf 12953575601)))) (node (node (node (lf 106662426886276) (lf 127008023060679) (lf 139647641436176) (lf 106662426886276)) (node (lf 100615582834823) (lf 14564384921) (lf 15302418532) (lf 100615582834823)) (node (lf 1532077) (lf 1958123) (lf 1532077) (lf 1532077)) (node (lf 12685107355) (lf 2089087) (lf 12685107355) (lf 12685107355))) (node (node (lf 1122313) (lf 1053962173398220994) (lf 139648178307096) (lf 1122313)) (node (lf 17044376608787) (lf 14832853205) (lf 136353669906516) (lf 17044376608787)) (node (lf 12819226791) (lf 140203773452463) (lf 12819226791) (lf 12819226791)) (node (lf 106115557138589) (lf 3408153) (lf 106115557138589) (lf 106115557138589))) (node (node (lf 7674638247921714299016) (lf 1712335) (lf 13423149128) (lf 7674638247921714299016)) (node (lf 12819095703) (lf 17114587355) (lf 16644923512) (lf 12819095703)) (node (lf 12148170899) (lf 16980582645) (lf 12148170899) (lf 12148170899)) (node (lf 140200686117039) (lf 3408193) (lf 140200686117039) (lf 140200686117039))) (node (node (lf 117110136316053) (lf 8117540287063797563540) (lf 105565330604086) (lf 117110136316053)) (node (lf 125906229469349) (lf 195720318328900) (lf 125906229469349) (lf 125906229469349)) (node (lf 104465887019158) (lf 843831) (lf 104465887019158) (lf 104465887019158)) (node (lf 1614019) (lf 3391845) (lf 1614019) (lf 1614019)))) (node (node (node (lf 11074117765) (lf 127008023044231) (lf 98966247473176) (lf 11074117765)) (node (lf 118209782210711) (lf 16711885013) (lf 16643981379) (lf 118209782210711)) (node (lf 7315234853) (lf 68726792429645) (lf 7315234853) (lf 7315234853)) (node (lf 9224227824150620029082) (lf 140203706269886) (lf 9224227824150620029082) (lf 9224227824150620029082))) (node (node (lf 92919001325703) (lf 15906480325) (lf 117658213859356) (lf 92919001325703)) (node (lf 837756402579759250) (lf 16980353237) (lf 14362173526) (lf 837756402579759250)) (node (lf 8781505959783715618958) (lf 16040960177) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 139100905971885) (lf 3522845) (lf 139100905971885) (lf 139100905971885))) (node (node (lf 7748434236364146507923) (lf 1712273) (lf 15436415078) (lf 7748434236364146507923)) (node (lf 1286297) (lf 17114587343) (lf 139654620758136) (lf 1286297)) (node (lf 1387141674337476628) (lf 16980549845) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 140200551833759) (lf 3162443) (lf 140200551833759) (lf 140200551833759))) (node (node (lf 117110136283269) (lf 9003002018649834291348) (lf 136351656640566) (lf 117110136283269)) (node (lf 1026919682631049348) (lf 16040911047) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 35737953558581) (lf 16980598971) (lf 35737953558581) (lf 35737953558581)) (node (lf 1613893) (lf 3482023) (lf 1613893) (lf 1613893)))) (node (node (node (lf 7231862348606289805445) (lf 7969930299079227113608) (lf 13087473688) (lf 7231862348606289805445)) (node (lf 1253401) (lf 16711884953) (lf 17046683715) (lf 1253401)) (node (lf 15906218149) (lf 139104127590605) (lf 15906218149) (lf 15906218149)) (node (lf 68723839311901) (lf 8389599297) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 7379454317793767399558) (lf 1695823) (lf 1376291) (lf 7379454317793767399558)) (node (lf 10478164998020038606868) (lf 139103053717709) (lf 15772450916) (lf 10478164998020038606868)) (node (lf 12953460911) (lf 130857723101360) (lf 12953460911) (lf 12953460911)) (node (lf 9298023808194401632412) (lf 3244331) (lf 9298023808194401632412) (lf 9298023808194401632412))) (node (node (lf 46732801187861) (lf 14698602707) (lf 16912810108) (lf 46732801187861)) (node (lf 1581201) (lf 1827037) (lf 1581201) (lf 1581201)) (node (lf 1098981675319574692) (lf 1040505) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1581121) (lf 3391829) (lf 1581121) (lf 1581121))) (node (node (lf 7822230220957885309060) (lf 972895731106496662) (lf 116561118134336) (lf 7822230220957885309060)) (node (lf 127005875314855) (lf 1892521) (lf 127005875314855) (lf 127005875314855)) (node (lf 66524279136281) (lf 1711436585126035516) (lf 66524279136281) (lf 66524279136281)) (node (lf 125908377247941) (lf 3416479) (lf 125908377247941) (lf 125908377247941))))))
set_option maxRecDepth 65536 in
private def p2720930 : Prog := (q (q (q (q (q (q (q (q (q (w 0x59226dc17d088d 0x5ba0aec15d068a 0x73c08941658296 0xffc1f741c98392) (w 0xe341a0838a87df 0xe3616e827a8717 0x81a1f3c40307cd 0x9b413883190036)) (q (w 0x96c1ab8375070a 0x9dc1a1826e84b7 0xd5c1b9838484df 0xb44106828084ef) (w 0x137e02c815689bb 0x11b6236831908cd 0x13861a9835909a9 0xf3a271c3730711))) (q (q (w 0x94c17443cf87fe 0x139e0eb816e89cb 0xf0a274c3ff07bd 0x9fa0f0c1e1079e) (w 0xd3c1b8420f841e 0x13ae0fd826c879f 0x44a276c373070d 0xd5c25744ef8282)) (q (w 0xfac1ec44f1869e 0xf0608582210782 0x118a279c0fd02e1 0x58227ac4a706a6) (w 0x13e603484f7829e 0xe2227dc14703d5 0x9c227ec3590362 0xd5c13844ff84b2)))) (q (q (q (w 0xffc1e142c18582 0x126624c800e8787 0xf12280c31b0715 0x14161f1850387da) (w 0x5ca283c1b902c1 0x74c089450981f6 0xf8e1f683e28a17 0xa921f6c34b02e1)) (q (w 0xaec174450d86ea 0x144612183308a1f 0x141a289c3450709 0x1002283c14b06b2) (w 0xdcc1c843fb87f6 0x6a40db81128803 0xf7c1ff83d28353 0x6ac0dd811287a7))) (q (q (w 0x6ee0a780568357 0x5840e8811d0225 0x7460a5816502c6 0x44a1efc06509ed) (w 0x1c428343ff82a2 0x141e1bd811289ef 0x10ca1dac3ab0769 0xe9c000443380b6)) (q (w 0x4a40f543a78752 0x7e423343a9825e 0x52c0af446388c6 0xeae1d583c688cf) (w 0x44a085c3bf0215 0x69c08941a38346 0x4740b041a7836a 0xec41fb83d4823b))))) (q (q (q (q (w 0xec602e8432836b 0x10220dac1b50149 0x13a41d743bf806a 0xe941d18000878f) (w 0xc4e18985068003 0x65a1d1c3c704c9 0xdcc1c943a582a2 0xecc281815687ab)) (q (w 0x10ce101826e8767 0x140e12e81530699 0x68a283c25904f9 0x9841a641a3835a) (w 0x82c1648278835b 0x16c15682648417 0xb26146837084f3 0xf0208cc11902bd))) (q (q (w 0x87a28ac0b10166 0x28210fc28b04a6 0xa5c1b84517878e 0x43c0ee451986a2) (w 0xc04e451b821a 0xf4c10e451d800a 0xfc61fd83f087a7 0x9fa1fdc0db0381)) (q (w 0x126228fc09504c2 0xb4c1ca4521812a 0xb8413f4523839a 0xb641ca45258506) (w 0xe8e1d180a08a4f 0x14a6015802d02e1 0x5bc294812f0205 0x14ae049827f02e2)))) (q (q (q (w 0x5c2296c0b3017d 0xfca17cc27f05f2 0x7340b643f387ee 0x14be172827c87ef) (w 0x1452298c2850a0d 0x10e05f80c10086 0x772299c2d30501 0x75428545358316)) (q (w 0x14de08881be8a17 0xe4c29cc13102d9 0x5c229dc37303aa 0x4be0a58165025e) (w 0x14fe1bb853d8226 0x14d60b2812f0a69 0x9f208ec11d02c5 0x74429a454185a6))) (q (q (w 0x7460a58161025e 0x6a20b2c1cd02c9 0xe4a29ac14b0a76 0xd4c1b8453b8626) (w 0x151628b826a8a87 0x9c213cc51704f1 0x6940894517856e 0x4440e041a58366)) (q (w 0xd241c94547821a 0xee61e883b88a93 0xe5c1ca83290625 0xcc618783308a97) (w 0xbaa10cc1f10431 0x7bc10241f583ea 0x81e0f78206840b 0xc8a175c28b09b9)))))) (q (q (q (q (q (w 0xc3c288430d861a 0x38e07180e68647 0x96a043c0870415 0xeb401040e7845a) (w 0x82e1eb82208043 0x88212dc3d90441 0xfa4150422187b6 0x8620180208543)) (q (w 0xeda150c4030541 0xff410543ad87a2 0xede1fc83bc8417 0xf2a12dc3eb04b5) (w 0x8a400743bd879a 0x7ce0f9800e8453 0x3a0f7c1ef001d 0x7c400741ed83da))) (q (q (w 0x896112800e83e3 0x3a116c22d001d 0x123c00743cb889a 0xf4624e800e879b) (w 0x3a1ebc4a1001d 0x124c00743d9891a 0x3e20f800e87b7 0x8ba006c00d045d)) (q (w 0x2c1174007800e 0x39e11380e68017 0x1c005800d0931 0x6fc0b0422f899e) (w 0xfa61a4837b023a 0x58a1f5c50b02dd 0xfe61ac814b01da 0xe7c1fec39d09b1)))) (q (q (q (w 0xfa61a083e88807 0xb5c20fc24f05d1 0x123600c815e889b 0x872247c05b04d5) (w 0xf1c13541b5836a 0x55a249c0a5043b 0xdcc1ca449d8786 0x6408f80f48943)) (q (w 0xe241a4815f02c2 0xddc1c4415f8716 0xe36106838c89bb 0x9c2288c2bf09d5) (w 0x2c1eb454d80ee 0x14822a7c4d3000e 0xc7427645218132 0x154e0a581608aa3))) (q (q (w 0x6a22aac1d70941 0x154a098c30f0262 0x119a187c3590362 0xe5a2abc3590362) (w 0x4040ba4559864a 0x3400583cc8ab7 0xa1c10743cd800e 0xb4141420f84b2)) (q (w 0xc9c200417582ea 0xd640db85508abb 0x157e00681f08aa3 0x9fa2b0c1cb03d5) (w 0x14ea2b1c2110132 0x14ee0a2813f0392 0x9c41398235040d 0x1596002806904e7))))) (q (q (q (q (w 0x153a2b3c377070d 0x139a269c4d3001a 0x4fc08944e7812e 0x15440e4413f828a) (w 0x153e10b827e828b 0x84610682110abd 0x5820fac31103e9 0x9840f94311891a)) (q (w 0x139e0a584e6891b 0x9de18d82bf04ed 0x1d603a81a702c1 0x5b215fc237040d) (w 0xb6c13d455181f6 0x38e08b80e28abf 0x45e17b82430431 0x1182149c29306e1))) (q (q (w 0xe7c22e42f78732 0x15ae16f83888ad3 0x52c1f5811f09d9 0x3d22b6c35908ce) (w 0x5ba07ac11f0632 0x52c1bb812f03ba 0xd6407a838683bb 0xc44053856d03ba)) (q (w 0x52c22d816108ce 0x29e06e80d106b2 0x24c07ac36908a5 0x6a429a8461025e) (w 0xf3a053c45b014e 0xc641c241dd853e 0x60c06e84488a6b 0x29c22281dd08ba)))) (q (q (q (w 0x136c0ee845c814f 0x29e05380dd0892 0xdb40eec2fb08ad 0x24c17c852a89b7) (w 0x5dc22384db08a6 0xd0c1a28353088a 0x374224829f06e2 0x117c06e84490ad2)) (q (w 0x146422e40a7814e 0xbe6192853a853f 0x9f2295c39908bd 0xcdc276453b8126) (w 0xf5419481a503d6 0x13b60d8852a866f 0x9fa29cc1330a71 0x51419b456984b2))) (q (q (w 0xcde0fc848e828b 0x404197854907ed 0x123e01481028203 0x5b402880290795) (w 0x52c188855302de 0xd0429182f68a93 0x5fc223835908be 0x29c20a835308ba)) (q (w 0x15b41b184528adb 0x115a2b6c35308ba 0x72c080856f86c2 0x29c20a817f088e) (w 0x1182080c45b0346 0x10ea080c10109da 0x40414f4087810e 0x115c06a80868877))))))) (q (q (q (q (q (q (w 0xf9c18382fb089e 0x16c156826507ba 0xb2422980a7082a 0x2240b28446810f) (w 0x113c01a80a10102 0xdc406f829d0812 0xf941da808708c2 0x1144156805b04ca)) (q (w 0x117416484530876 0x6c4218845f0202 0x15b40538415035e 0xb840968396810f) (w 0xc4a080c1cf03d6 0xe4208cc3490232 0xdc408081190672 0x9e2080c56d010e))) (q (q (w 0x111c218808900b6 0x10540f581cd01b6 0x7342a44089814e 0x22417081008233) (w 0xdc406f8409006a 0x464223817f08ba 0x15b40538415010e 0x2240a2845e8113)) (q (w 0xdc414e844f08b6 0x5fc22e82c908a6 0x10540438119088e 0x1142044c56d014e) (w 0x11741b88089052e 0x105408c844702fe 0x226043856d014e 0x11842b682c901e9)))) (q (q (q (w 0x47c29e40f58112 0x119c1c4838b06ee 0x117c04482f68203 0x5fc22382e50202) (w 0x29c20a80f508ba 0x14422d856d010e 0x52c18880db00f6 0x11740bf84470aa6)) (q (w 0x15b4053841501ea 0xd7c22e4101810e 0x118408085430233 0x4a408141018112) (w 0x111c0bf829e8253 0x150a0a2c0a7082a 0xadc1c541af852e 0x6bc22e852b039f))) (q (q (w 0x72c0e38113023e 0x15b422d814508ce 0x4040448461010e 0x5fc2a484468113) (w 0x105404480f508ba 0x21e043856d014e 0x734230836703b9 0x61422e8179088e)) (q (w 0x21c22280a7082a 0x4441fd83a88113 0xa417d8103021a 0xdc41a2816f02da) (w 0x61422e8179088e 0x29c20a8087088a 0x114a044c37d0112 0x117414680f589b6))))) (q (q (q (q (w 0x10540438445030a 0x2260448101814e 0x22422f8101079d 0x21c222818508ba) (w 0x114a043c0a7082a 0x11141a982c906da 0x11240c3845d0302 0x7740538415010e)) (q (w 0x21c224818708ba 0x15a2043c0a7082a 0x93417440898132 0x6c13840a785a2) (w 0xc1c08b401b84da 0xc2422541018722 0x5162828156822f 0x6be129828b05d1))) (q (q (w 0x77603981fd04dd 0x7b2126c3250721 0x55a0f6c00d000e 0xd5c28b427980be) (w 0xa7608b8496852f 0xae13d802b04f9 0x81a10ac2150501 0x144214fc3190636)) (q (w 0xb8612c828706ae 0x11c217bc3550a69 0xe7c23e431386ca 0xf3e16982e8876b) (w 0x7b21dac0dd0769 0xc642b341ed8016 0x7b624a81ec8633 0x85616880910429)))) (q (q (q (w 0x99a1f3c2cd0a19 0xac0f84145828a 0x9b41a3838487f7 0xb261a782c88813) (w 0xaa14ec3130539 0xa441b8431384be 0x10ee10c827a8523 0x1be037828909fd)) (q (w 0x148a225c25f04f9 0xdcc29a445786e6 0xed424b447186aa 0xc841c243b5822e) (w 0x12840f6850b0576 0xb4c109834304be 0xa3c1b985410a66 0x122c24f84910126))) (q (q (w 0x12541b1835f06c2 0x45e08b8497053a 0x7b615b835704d9 0x45e1da81170935) (w 0x1572109c0ff02e1 0x85c246429d85ae 0x13ba10bc28104fa 0x3400743b58276)) (q (w 0x10a621480070016 0xf9e158825f07cd 0x44a23ec3470a4d 0xe241c281230316) (w 0x5c00981088917 0x6400a81088027 0x123612f855e802f 0x1246049828f0501)))))) (q (q (q (q (q (w 0x10fa24ac2b509d5 0x72c2a8449b8612 0x13ae04c84f2893f 0xfe2248c2d30921) (w 0x14c04e44ed80d6 0xadc037409d81fa 0xb4c250406f86b2 0x13fe1a5816289df)) (q (w 0x10fa149c3530525 0xc741c5435385fe 0xd5c1428516887f 0xd4c220450d84b2) (w 0xd4e24d844306c2 0xc6208bc1170839 0xd742a6431986aa 0x39e15980e6883b))) (q (q (w 0x15921f4c37307d1 0xa2c053444186ba 0x1d61ae8074814f 0x1020afc35902bd) (w 0x1fa01fc03f0006 0x1102020c07d000a 0x3a42ab407d84ba 0xd360fa834c80ff)) (q (w 0x131a11bc2370715 0xf321b6c36306da 0x6dc1c543cd897e 0xa541744441863a) (w 0xd9423d444384a6 0xb4c141447b86be 0x12fe14281ec8937 0x10a288c3530a29)))) (q (q (q (w 0xd4c000404386a6 0xe9e1a983a68003 0xf02085c3530215 0x25413e435386a6) (w 0x8d411b43c184c2 0x8de1a48512846b 0x144e1af83610995 0x10d602e80590869)) (q (w 0xa02283c0930a0d 0x6f210bc2170432 0xffa088c10d0222 0xffe0b983eb01f6) (w 0x9ba13cc19b04f1 0x1b60fe806d0536 0xa6e0b6848f02dd 0x12fa247c06303e1))) (q (q (w 0x96400d44bf84b2 0x9f228ac2b706ae 0xbfc22d43ed87da 0x14ce1a2816c8a2f) (w 0x116a29ac02b0875 0xb410c445b8612 0x127602e849c805b 0x1312013c0270431)) (q (w 0x116c267851706c2 0xbc407182ee88b7 0x1ce039843281c7 0x1552082c2ff0209) (w 0x6403d42d985b2 0x57a03dc30f0aae 0x116c29f42f18362 0x71c0e58112861f))))) (q (q (q (q (w 0x5c2219c45b02de 0xe6424344c58296 0x116c28544cf873a 0x145e06d84108a17) (w 0x72229ec1cd0729 0x116c08941c988b6 0x6ae22d81aa8227 0x68a0d3c45b034d)) (q (w 0x116c0d241a388b6 0x6a622d81a8834b 0xfaa0e8c45b03a1 0x116c00343eb88b6) (w 0x2e22d800a800f 0x1d2006c45b0019 0x116c09f407588b6 0xbe622d82f8827f))) (q (q (w 0x122a108c45b0421 0x116c1da448b88b6 0xffe22d83fe876b 0x1c006800b07b5) (w 0x14fe285854a88b7 0xf2e003800d0795 0x65c0b680c90139 0x2761ff811302a2)) (q (w 0xec4208805f082d 0x10460d5838a87ff 0x10660c3817d0831 0x119a2a1c39f0835) (w 0x272077c35b01de 0x7340f5813b0282 0x4ee1218390813b 0x50619a83290821)))) (q (q (q (w 0x13ca197c32f07a9 0x2c1e543358296 0xf2e0e3811286b7 0x51c1eac1eb0ac2) (w 0x5a208c07f0362 0x72c1e54017827a 0x42418280f68797 0x152606a841a89e7)) (q (w 0x152e21c805b0855 0x68e0a5849f0345 0xf42195c32b067d 0x44a24fc03b006e) (w 0x5840ae814d01d2 0x6ae09981aa829b 0xdb22a6c39b0909 0x374242436d85fe))) (q (q (w 0xdb6184836c8aa7 0x10022aac3050981 0x14a40f8432d865a 0x141628282788a53) (w 0x135a2aec39b09a9 0x12741d7455f8736 0x159606d84388ac3 0xaec1174567855a)) (q (w 0x154c215456d8562 0x15ce18e81128ae3 0xf560a3831d07a9 0xe2a04ec3730139) (w 0xb940af457587aa 0xea414d45778362 0xdb422e43a982da 0x30402280428af3)))))))) (q (q (q (q (q (q (q (w 0x1161bb83a48087 0x6940d981c9065d 0xcbe185845c8183 0x4fa01ec0230079) (w 0xb0c1c243198632 0x62c0de42c3863e 0xa261448506837b 0xb0a1d2c2850a29)) (q (w 0x6e41ef42c386aa 0xaf40af43df86b2 0xddc2b9415f8372 0x136a0dcc3890716) (w 0xd4052436d86da 0xdb61b6857889b7 0x141e260830508b9 0x145620a805b0861))) (q (q (w 0x532190c321000d 0xd8c1b6414d8352 0x5361ac814c8ae7 0xd640d484dd0225) (w 0x19c12e82c089bb 0x30606084e280cf 0x44a00cc01904dd 0x8c4103412b8256)) (q (w 0x2c00681ee8463 0x7b20ffc20303fe 0xc242274203840e 0x9761d980a2840f) (w 0xb062068035094d 0x76e086810f03b5 0x2c0f9807904e9 0xc7c0ff800d000e)))) (q (q (q (w 0x764245427586ae 0xb3c12641d986e6 0x6e60d281b8863f 0xc2c28e803d09e5) (w 0x37c1e580fb0a12 0xece086814701aa 0xadc1ab801b0405 0x138e02880788407)) (q (w 0xd5c0ff82750811 0x2c0f94275856e 0x19c03983470586 0xadc0ff827503da) (w 0x1ce16b832c80cf 0x11f20f6c44109b9 0x7942a841d983b2 0x11620f9c34b034a))) (q (q (w 0x40213ac4c305fe 0x9d2080c27b0056 0xd0c080427586c2 0xa3416983710682) (w 0x12dc13a84cd0203 0xa1413d427589a2 0xc2422c42c384b2 0xb5c1af84cc85af)) (q (w 0xcb61a1827a85af 0x2da13ac2d704e9 0x324029818f0186 0x39e12980e685af) (w 0x112a204c2b109c9 0x15cc25c83e70192 0xd3c19d83848883 0x110422cc3750562))))) (q (q (q (q (w 0x12f2220c2b105d2 0x112c23ec35f0a4e 0x11042b980c90196 0xd7c25e44b786ea) (w 0xf9c15281d90987 0x11042b98375096e 0x9f423e41d98562 0xd0c15280c90196)) (q (w 0xdd4220857303b2 0xac10c40c98562 0x76619d838a8197 0xba41f3844b05ae) (w 0xd8425a433b8562 0xe7425e824d0883 0xdd406e833b0902 0x30c0ec433b8ae6))) (q (q (w 0x76615882e907ce 0x15cc26181410801 0xcec06480e103b2 0x50615882e904ae) (w 0x26c1c583d50829 0x112c015805305ae 0x324211825f07ce 0xcec15881410ae6)) (q (w 0x71c19e81ea88fb 0xb5c04d80b70716 0xf9c225802b00a6 0x36c06482e904be) (w 0x7e40da433d8562 0x11940c284a3006a 0x11f419e840b0966 0x50427e80db07fe)))) (q (q (q (w 0x91c1ba82f704ae 0xcec2b982b105d2 0xcf407041418812 0x32415882e904ae) (w 0x116425c40c983b2 0x15cc15882e90192 0xc2422941b58282 0x11da123c4b903b3)) (q (w 0xbde26b825786d6 0x934225809305f6 0x1024123825f0a6a 0x8ac2b98141036a) (w 0xe74278414186ea 0x112c25882d70712 0x14d4073824d08fe 0x97c1f380c901ba))) (q (q (w 0xac417483750456 0x15cc25540c98282 0x50415882e901ce 0xac417482530192) (w 0x39e23182668193 0x5060c3817f08dd 0x7940d282d70a11 0x2640ba417f8aea)) (q (w 0x814079801f045a 0x654024838906aa 0x2dc0878193031e 0x7e12f8375044e) (w 0x1261e5855b0225 0x124079c1b3087d 0x2d402a82830432 0xfc00f800900a6)))))) (q (q (q (q (q (w 0x37c06d804102fe 0xac427e822b01aa 0xa3c12f837507ce 0xb34064828b050a) (w 0xfe2b98464803f 0x12621181850971 0x1561588575010d 0xf408482f301ed)) (q (w 0x142428e8533070a 0x7940f481a501f6 0xac427e80550366 0x37c06a801f06ea) (w 0x12201ec08701ba 0xf4183803f0ae6 0x7c1ba82b109fa 0x15cc220403d81ba))) (q (q (w 0x1261b684b8807f 0x15cc01f830108a5 0xc1c00f804900ab 0x3de167853c816b) (w 0x12ac0cc85610149 0x12e41a785190712 0x16401a84bd06be 0x10dc20584230946)) (q (w 0x7c15884fd08ca 0x37406f837501ee 0x36c05a8573007a 0x10441d981b8803f) (w 0x7aa01ec357056e 0xc640f540b5876a 0x155c0d880f10796 0x12ac1e0807a81e3)))) (q (q (q (w 0xbc42bb82b705be 0x3c62b980f102be 0x12fc0e7820f057d 0x4340d9810308a2) (w 0x1404a843302e2 0x15cc22981530012 0x40e106827a81ef 0xa141d28079052d)) (q (w 0x36c229810f84b2 0x3c42b980f708a2 0xb0c1e083fa81ef 0xa141d2806705a2) (w 0x114400f845304b2 0x19e2b980f101ee 0x8d4006403d807a 0xf040b782d103ca))) (q (q (w 0x36c0878153012a 0xf414284bf0822 0x12c201ec067003e 0xb24257845706be) (w 0x1ec04a843280cf 0x12aa03dc14b00fe 0xf62b9803d00ce 0x5bc02b81c70175)) (q (w 0x15e0a98261012a 0xb7c0f883210715 0xa2c175827d04fe 0x9f4172857480cf) (w 0x19c292802d05a2 0xf541c34067803e 0x79403383470686 0x84c0b7843302e2))))) (q (q (q (q (w 0x36c06a805709d6 0x14240d24067803e 0x14bc1c4407f83ca 0xd141a5807f0ad6) (w 0x2d2033c0670692 0xed205ac15102d2 0xe8a078c1eb032e 0x5ac08f8109005e)) (q (w 0xa9c07883cb03ce 0x36c05c83870712 0x2d4040801f01aa 0x3ac0098124805f) (w 0xe0407bc27b03e2 0x43e1a382df05ca 0x47e117835f09a5 0xf2c0b5810f0371))) (q (q (w 0xddc1da81eb0396 0x26406d83b1005e 0xb7c17280f6805f 0x79c0b583d50716) (w 0xd041a180f10796 0x15c05c80b5005e 0x26400f80d501b6 0x90c09b402f80ce)) (q (w 0x9ec0f88007048a 0x2d615d82df05ca 0xba41208233000d 0xd7c20740f184f6) (w 0xd41af84a881ef 0x1a01ac2c101ee 0x3c607882d10636 0x3c41148225023d)))) (q (q (q (w 0x11b2078c0b50592 0x55a073c0e705da 0xbba073c0e7030a 0x129c2aa80f783f2) (w 0xf0c27483ef01ce 0xa2c01a80a1075e 0x2d411b831501e2 0x6940f980fb02da)) (q (w 0xbc0cc81e503d2 0x15c03380810132 0x37c03d80410762 0x7c1be80db01aa) (w 0xb2422b803d04c6 0xed40f48044805f 0xb941f6403583ce 0xd241a2856b0712))) (q (q (w 0x26427580fd00fe 0x4c1ea8124808b 0x90c19f401381d6 0xb9c214828100cf) (w 0xe2c15d82df05ca 0x15c05c803507aa 0xf4131807b0082 0x145c05e81df0a92)) (q (w 0x4c0b5802f003e 0x2e401a81eb0796 0x10402b8045001e 0x152401e826300f6) (w 0xbc28b80bd03be 0x7140634013803e 0xaac154851106a6 0xeb40ac804301ca))))))) (q (q (q (q (q (q (w 0x12c1fa83b90756 0x10a409b80f7047e 0xc6c1998421084a 0x8dc18a830b060a) (w 0x3ec05a808102da 0x6940f9807f024e 0x9d4009819903ca 0x115c21781170ae6)) (q (w 0x37c20383ff0826 0x11405c8035082e 0x98c03d804100ae 0x2f40ef8549007a) (w 0x4e00f802f0a2e 0x12f4184835f0971 0x7e0098573013a 0x12e2017c18504b9))) (q (q (w 0x1fc040802f0612 0x1044232801f0332 0x108c06d843700b6 0x4e01e85730026) (w 0x4c00fc57308a5 0xb441458102805f 0xb24009845c806b 0xd7c230403d805e)) (q (w 0xf401784570026 0xbe17e845a8027 0x12fa009c0dd0025 0xb34064403d83de) (w 0x10e001809a8083 0x1002022c151027d 0x864141404b85a6 0xe5c1a3832700af)))) (q (q (q (w 0x90410c405b872a 0x1fe169853080f7 0xaa04ec29904d9 0xb3401540b585a2) (w 0x59401483f68173 0xe7c25d40298296 0x60c23284ed017b 0x61c211817d08e6)) (q (w 0x23c19a40c7810e 0x22c04783d881cb 0x4bc0a680bc8117 0x31c1ec808b00c2) (w 0x108c239846501ca 0x61c043817d0306 0x6600e80188117 0x112a00ec4e904cd))) (q (q (w 0xc2422f408f859a 0x8441068006817b 0x39e1848444818f 0x1e2075c0c704fd) (w 0x138c13940798006 0x25e04b853081e3 0x862022c04503d5 0x100207bc48d0626)) (q (w 0x5c2081c32705ba 0x1e2087c153012a 0xd4404e40798012 0x122c0998400813b) (w 0xd5c08bc373072a 0x62c08d812a823f 0x20c04283a6824b 0x49e26784d88107))))) (q (q (q (q (w 0x52c08e83eb03a1 0x4ae2b98422823b 0x4ce15782b506b5 0x25a09bc35d09f1) (w 0xa5424a409785aa 0x2e612f80b8827f 0xc7a00ec05d0039 0xe7c216414d86f2)) (q (w 0x566086853682a7 0x57e128824f0799 0x26004809500ad 0xaa02bc1a109bd) (w 0xb4420f416585a6 0x32e065832c82d3 0xff20bac2b903b9 0x6fc0c883390726))) (q (q (w 0x574084811b024a 0x46e0ef806b01da 0x46c0ae81590209 0x121c035800301da) (w 0xd8c25d809308be 0x1352001c0d701ba 0xf42082c0bd06c6 0x396072806b00c2)) (q (w 0x46e048808d07a1 0x52c03580610a51 0x5f61a184fe82b3 0x9f406682a30175) (w 0x127c0dd818f0186 0x57408284bb015a 0x2ac00140bb82fa 0x41425d80bb0236)))) (q (q (q (w 0xe08284bb051e 0xa3c06e8541024d 0x3b408d83d104c2 0xe08284bb0006) (w 0x24401b828f0159 0xe08284bb0006 0x12ec001829309a9 0xa4c25d4003820a)) (q (w 0xd9423c40ab820a 0x2ac26a800301ca 0x804137400388be 0x2ee29c829a8157) (w 0x1112061c3430195 0xd8423440cb85fe 0x32e073846b0196 0x114a013c245004d))) (q (q (w 0x3361b084b505fe 0x17c0cd81e102ad 0x2e405a800a81cb 0x2e61a1811c816b) (w 0x153a055c2b50155 0xfa406540e78122 0x46e1838206820b 0xa6a08ec2d30a7d)) (q (w 0x49e2a381c1031a 0x144a022c0450751 0xc3208ec11d05fa 0x52c09341578476) (w 0x7a419f82fd0176 0xb12093c2530026 0x8ac16880a70586 0x5f619883230446)))))) (q (q (q (q (q (w 0xbf402281cd0a25 0x5f419f417f8616 0xf2c0e581e30246 0x5f20c5c2530026) (w 0x4c19f8127021a 0x48c08e410d84a6 0x62c0f4810c823b 0xd2405d410d81b6)) (q (w 0x7341698523072e 0x11408e810c8177 0x11618582fd0176 0x2ec022818b02fd) (w 0x15417e830b01b6 0x147c04780c6808b 0x129202ac28b012a 0x113c17f80bb86c2))) (q (q (w 0xc2164045808a 0x13ec17c81288007 0xc32063c3f703d6 0x6427f410d8246) (w 0x30a00cc41d00ee 0x4761a0832d0276 0x35c162412385a6 0x49e115822305d2)) (q (w 0x117a00fc101003d 0x124c22982ad0592 0x10c428a83bf06d2 0x37406d80df082a) (w 0x7c230811b010e 0x11540fc851908a2 0x1464228811b0606 0x40618880ca803f)))) (q (q (q (w 0x111c0e685590add 0xd8c22982d306ca 0x46e230801f08ba 0x1184183812306e1) (w 0xa34164845f0736 0x3d400f844905f6 0x3d6128850e803f 0x15ba08cc01f0231)) (q (w 0x464230804b064a 0x112208cc01f08ba 0x46e1cf83990236 0x117c2b9811908a5) (w 0x7e00f845d0236 0x3de11582db01ed 0x32a08cc14f0195 0x58c06540e981d2))) (q (q (w 0x48e0b080ca8237 0x32a094c15d0195 0x194065407180e2 0x18603080ca80cb) (w 0x32a034c0690195 0x1dc065406b80d6 0x4ee1ac80ca80ef 0x32a0a7c35d0195)) (q (w 0x52c06540ed81da 0x56e0ad80ca8297 0x32a0aec1b70195 0x119c065416189c2) (w 0x5f627b80ca82c7 0x32a0bfc1a70195 0x4bc065418b8352 0x6361fc80ca825f))))) (q (q (q (q (w 0x32a03ec07d0195 0x1d406541318262 0x63e27380ca80eb 0x442037c06f0195) (w 0xc3c065411182aa 0x64e26280ca8323 0xffa0cac1a30195 0x3bc065419782aa)) (q (w 0x6861ef80ca81df 0x32a0d1c1550379 0x55427141a583da 0x4de09b80ca834f) (w 0x32a078c15501e1 0x55403c40298052 0x5560ac80ca80f3 0x32a001c0030195))) (q (q (w 0x6406540b98172 0x32e06684b88033 0x20acc309003d 0xdfa0d4c3bb015e) (w 0xe320d8c2ef07e2 0x110a0d9c259050e 0xb4c22141b5859a 0x12141cc8489036f)) (q (w 0xb8424381fb013a 0xe6419741b984b2 0x6ee12c81fb013a 0x6ec0dec04509a9) (w 0x7ec04e82e10436 0x11426b41bb84b2 0x7ec04e821b0376 0x96409f83410a46)))) (q (q (q (w 0x148c1a0801a827f 0x146412c84d70932 0x9642b1821b008a 0x86c0de40458516) (w 0x1120ddc0130a32 0x146419781bb0732 0x11409f8054808b 0x4fe2ae84d6808b)) (q (w 0x7ec0dc809d0806 0xf0402a82d305c2 0x15602282590516 0xb841ce81b709b1) (w 0x6e41cf80450372 0x2740db813f008a 0x96417081fb0372 0x95407041b9808a))) (q (q (w 0x1b400382cd05d2 0xd4145809702ea 0x1160dc804504b2 0xf4204bc3510521) (w 0x25c24c8399007a 0x158c02281b707ae 0xf602a828b04b2 0x11617083990991)) (q (w 0x11602281b70995 0xbe05381b5005d 0x7ec04e8045098d 0xbe17e8259005e) (w 0xba022c06d091d 0x27401e82f706c2 0xbe0fd8259036e 0x2d404d808f01d5))))))))) (q (q (q (q (q (q (q (w 0xbc01e82590516 0xbac047800c807b 0x146017828b00a2 0x14401e82d50885) (w 0x15a4054821e807b 0xa2c05a804503de 0x18c036802f04b2 0x7f40f7403d807a)) (q (w 0x96401e80b504de 0xa92022c28b005e 0x34166844b00a6 0x9c41a08035008a) (w 0x964145802f007a 0xd6185801e805f 0xc2c230852b08b9 0x6cc04b802f056e))) (q (q (w 0xf41858132807b 0xa7c25f402f805e 0xf601781cf074a 0x11629d80930171) (w 0x1461e283e304c9 0x48a02ac0cd048d 0x17426d406d8232 0xb1c1658220811f)) (q (w 0x13bc0d5838a812f 0x140204ec2bd0096 0x15cc06640a78576 0x1600280428153) (w 0x1cc021c36f098d 0x762039c36b09ae 0xd9403985730592 0x2d62b9824680e7)))) (q (q (q (w 0x128205cc2cd045d 0x135a075c2d30392 0x15b407980eb06d6 0x2d416480b500e6) (w 0x3b4094407386ca 0x3c0c881ac816b 0x58c08081f501d2 0x84c09d818b01de)) (q (w 0x54c097814b09d6 0x106c20c80870306 0x4ec0a940eb8256 0x13ac04a800f0202) (w 0x52c04385730116 0x3ac20d84190306 0x63407d801681df 0x3c2a1842d0316))) (q (q (w 0xd8c04584eb012a 0x10640c1814b010e 0x3e07780eb0836 0x7a00bc305003d) (w 0xbfc00f408781fe 0x3ae076801e8117 0x7a05ac0b5003d 0xdc00f40e981d2)) (q (w 0x3b627d801e806f 0x3be03081190235 0x1262030c06100d9 0x7a036c08d0122) (w 0x65400f408d8212 0x52c275801e8123 0x3f607e801e81e7 0x6207fc0e902c5))))) (q (q (q (q (w 0x5dc13c4019829e 0x2613080088213 0x392022c0dd0089 0x50c00f40e582ee) (w 0x48e0a3801e8233 0x7a095c149003d 0xec00f4133827a 0xe601c801e8077)) (q (w 0x7a07dc0fb003d 0x56424c401f820e 0xd8404583da820f 0xa2c2a0413d820e) (w 0x10e42a5852c8287 0x4640998112828f 0xab40fc81b08293 0x2e616880b882a7))) (q (q (w 0x26607e809902e5 0x2d20bac01b034d 0x224083406b80d6 0x942b440898a52) (w 0x3ec08940258046 0xfac285815102e6 0x7c077813c816b 0x19a00fc0370076)) (q (w 0x3a41e540378482 0x52c01480c68077 0x7340764029839a 0x2660e6809880cf) (w 0x31e19f808b0661 0x1c005800d0279 0x2e15d82b1000f 0x361b0836508e9)))) (q (q (q (w 0x8f2076c3610959 0x7dc0fc83cd02be 0x66409083e7028a 0x2741c58197016e) (w 0xb640e98009063a 0x11c4277800d0a7e 0x12c19481a50306 0x93408b80c3051e)) (q (w 0xb4c00581af06e6 0x2ec2b980cd0206 0x93400581af01da 0x33416983730206) (w 0x554022404b8ae6 0x12c0458512808b 0x120c00984748097 0x93404ec36106ca))) (q (q (w 0x15cc06682d306e6 0x52419f404b8096 0x30e01b827a8177 0x12e045804b0a25) (w 0x38409e8025009d 0x444096806f00fa 0xddc05d8331026a 0x8e41c282d5018a)) (q (w 0xafc118827701ea 0xf40b481ff0406 0xadc286825906ae 0x10425f83a5005e) (w 0x15cc066804b050a 0x77c04e40258116 0x30423d406f804a 0xadc012801300de)))))) (q (q (q (q (q (w 0x1322012c04b06ae 0x96012839f06c2 0x9601283610905 0x10ea025c24f024d) (w 0x92037c2d302ca 0x90c03740258116 0x96414282c3072e 0xd84213409d85a6)) (q (w 0x36045800c8183 0x972066c0dd0049 0x2040608185086a 0x334169809900b6) (w 0x664012800d039a 0x7340f580db0152 0x940918025001a 0xa604880288153))) (q (q (w 0xa4054809d007d 0x22c012800d039a 0xec0b1400d8a26 0x96091809103d6) (w 0x3601a808b0019 0xa609d815d01fd 0x124201dc0f5000d 0x23201fc2d3008a)) (q (w 0xfb2022c16b024a 0x72054c28f0126 0xb4c054401d83f2 0xfe147803e8153) (w 0xb4c14e80c90075 0x47c15980068077 0x3c2060c2770206 0x55c0ed80dd000a)))) (q (q (q (w 0xdec0a48037002e 0x113406783910572 0x1bc08e809d064e 0x1fc01780c104b2) (w 0x13a002c2c3050a 0x38407880470072 0x7341448149002e 0x140e9850b03ae)) (q (w 0x9c04e811d00fe 0xae4161816500f6 0x964045806f089a 0x3a002c285005e) (w 0x39c08340278282 0xf201cc25900c6 0x12bc01ec50d018a 0x11e0ac855d02b2))) (q (q (w 0x13e26b82d30009 0x11e0ac84af008e 0x129c00e83af011d 0x103400b80350982) (w 0x103200ec18101b2 0x604031c08f01b2 0x74215406f8856 0x7606b8159008e)) (q (w 0x31a023c51b0345 0x29c08880e10256 0x2e409f82510636 0x77c16882d305aa) (w 0x1040b4800680f7 0x142af409d81ea 0x27426a82ad095e 0x56400e807b0872))))) (q (q (q (q (w 0xd9c26340c1854e 0x10141d080c58116 0xcc069843d0106 0x28c04780a5081a) (w 0x129c156849d075e 0x304142828b095e 0x1640c0819b092e 0x56400e84390856)) (q (w 0x20e0ba82708067 0xe41bb83310175 0x13c428683a5070a 0xc6c17182d1095e) (w 0xe6147809d0172 0x11dc19f813901c9 0x8dc045816f0662 0x24c12b408f8636))) (q (q (w 0x4440238039011e 0xb8c21e80a70386 0x27416882d50172 0xe3c147843903be) (w 0xcc00e82a70073 0x760ac855d02b2 0x944003814d01ed 0x11e1e7844d04a6)) (q (w 0xcc147801d09ae 0x2d200ec2a702b2 0x4c23b40338a42 0x1e410b401380e6) (w 0x96400d82710106 0x26c0e381ea8037 0xa9402980b705ae 0x6c1a085310056)))) (q (q (q (w 0xba40b48251045e 0x12bc12c828501aa 0x13541538439055a 0x7424281230026) (w 0xd9c26b401b81b6 0x14e04584c70057 0x86c02982d30035 0x12ba00dc01d090a)) (q (w 0x4c26a802f0ace 0xbc00d84a6805f 0x3740ac801d090a 0x6e0ac801d090a) (w 0xb4c0028051095d 0x16402b836b09ae 0x121400984d50036 0x12142b2842b02f2))) (q (q (w 0x2841e383368027 0x12bc00b80810982 0x2640e6800500b6 0x31426b82d30116) (w 0x10e402c80df0582 0x129c009847701b6 0xd4242842b0036 0x3c403d827c800b)) (q (w 0x13c412c8285074a 0x12009c005095e 0xcda00ec04f0736 0x10ac25381810a0a) (w 0x4c00e84d4805f 0x5c260802f095e 0x4e002801b0872 0xa1415c80470abd))))))) (q (q (q (q (q (q (w 0xebc031401d800a 0x7e410e806e805f 0x6c01e84af00ba 0xba01ec0050856) (w 0x67400e84af093a 0x5c260803d09aa 0x10ac00281810026 0x154c002c035094e)) (q (w 0xadc01c84d68027 0x76002828f0076 0x7426a839b009d 0x9a40fc8506803b) (w 0x17c08483c507c6 0x10e400d801d095e 0xaa00dc013094e 0x1414784c70076))) (q (q (w 0x24c03f855e803b 0x12c016402b800a 0x135c16984910152 0x7426a802b0736) (w 0xa3c00d84770026 0x4e01a808b000a 0x1200dc28f0429 0x9aa002c01301ae)) (q (w 0x564002401387a6 0x22c26340058092 0x340ac8004803b 0xae07d816c800b) (w 0x1c08682d10185 0xbe00684ae805b 0x4a201cc0050235 0x14034403b800a)))) (q (q (q (w 0x11e0028076807b 0x4ea024c0050311 0x140a7404b800a 0x146002814a809f) (w 0x582029c00502b5 0x1427a4057800a 0x16e002816280b3 0x5fa02ec00502f9)) (q (w 0x140c5405f800a 0x1a6002812e80c7 0x1f2037c0050209 0x140984073800a) (w 0x1d6002807480ef 0x63a03cc0050201 0x140c8407b800a 0x1fe002819280fb))) (q (q (w 0x4da041c0050341 0x14071408f800a 0xe00280028127 0x62032c00500c9) (w 0x140384019800a 0x186002806080e3 0x3a204cc00501d5 0x1400f409b800a)) (q (w 0x1ae002806a803f 0x92014c0050051 0x140794025800a 0x24600280908143) (w 0x4f2002c005007d 0x2f426a403f80e2 0x28e0ac84ae80e3 0x1212052c1590855))))) (q (q (q (q (w 0xd7c12b40a9801a 0x23c03c813c816f 0x11c09e408f809e 0x26401c403d807a) (w 0x4f205dc04f008e 0x23a02ec08300ba 0x20e02880a10122 0xa01fc065007d)) (q (w 0x56426040658736 0x4f2047c017001a 0x1ac03080070036 0xa3c020804b014e) (w 0xe0c127832a800f 0x2b2005c0630016 0x23404c805300da 0xc6c19f801f00ee))) (q (q (w 0x2c04e80b905c6 0xb2400380630266 0xc02b8007851e 0x3412380a50736) (w 0x3740ac84848007 0xe001800d014a 0x43c03e80870699 0x1e409e8261012a)) (q (w 0x12c02880a10052 0xb24062400b802e 0x34123800d00e2 0x7e0fc84928037) (w 0x3400d80db0a99 0x152c156801e8053 0x7e21c809f095e 0x2ac0f482af0059)))) (q (q (q (w 0x22403c80470032 0x13c12c828500e6 0x121406f82c1003e 0xa401a84a70736) (w 0xc047847700a2 0xdac00d837d001a 0xe02a8159002e 0x36c06b800f0855)) (q (w 0x66050805c801f 0x61c0bd807108ee 0x121c00c80268037 0x3c04f801b090a) (w 0x36c054839b01b6 0x12c003842a801f 0x15c2003c065001a 0x232003c007001a))) (q (q (w 0x148404c8039002a 0x18c09980fb00d2 0x14403880570016 0xa8200cc54d002b) (w 0xf7404b825b0166 0x4c135824b0492 0xb040fc854b055a 0x28c1e483bd081a)) (q (w 0xd402480df00b2 0x640ef80250106 0x10e405b8167002a 0x342668497087a) (w 0x23c0078007013e 0xe6c00a40078006 0x10ac242817b08ee 0x1c06880d5001a)))))) (q (q (q (q (w 0xe0ac80cb0006 0x152c15681f90a89 0x1e21c809f095e 0x11da001c5730005) (w 0x140a007c00d06de 0xaa009c13d00de 0x4a00ac05103aa 0x16a009c04f007a)) (q (w 0x8c285809b008a 0x4c07e817102da 0x14402780bb00ea 0x18c0054013802a) (w 0x135c002842a8017 0x16001800d001e 0x135c04d80990065 0x17c01d40198006))) (q (q (w 0xdc004401b807e 0xc54169849b0232 0x9840a184a702a6 0x1304290813d016a) (w 0x6400d8439033e 0x32c00584d50142 0x135c009802f002a 0xbd40fa800f001a)) (q (w 0x2600b800303be 0x82404280310041 0x42c1058001009a 0x2bc05883bb076e) (w 0xfcc0a380bf0126 0xf741f08317075a 0x7e419b815307ca 0x3e408a8035094e)))) (q (q (q (w 0x125c266807f016a 0x152c03d843d0982 0xab40cf8005013e 0x28400c801b0872) (w 0x54065800b09aa 0x3426b8013005e 0x77c17a81f5001e 0x5c00180090022)) (q (w 0x2fc0d480928003 0xf8401883ad07e6 0x7e419b800707ca 0x40408035094e) (w 0x67c15680090022 0x6400d84390a96 0x2c26a8005013e 0x32c03d80a1087a))) (q (q (w 0x4c0178015092e 0xbd40fa800f09ae 0xc00684c103be 0x3400e8573002e) (w 0x3426b400182b2 0x22c02140038006 0x19a002c00d08ee 0x3424280050122)) (w 0xac80010006 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2720930 : (runProg 5 (evenMask 217) (s2720930,get4 s2720930 0) p2720930).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1.H3 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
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
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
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
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h44 h58 h59 h64 h80 h81 h92 h112 h116 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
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
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2720930 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1756,Z3876,(R (R u1 Z18 1) u5 5)⟩,⟨Z512,(R Z2221 u123 123),Z4069,Z512⟩,⟨Z980,(R u116 Z2683 116),Z980,Z980⟩,⟨Z1406,Z3192,Z1406,Z1406⟩⟩,⟨⟨Z113,(R u37 (R Z1888 u5 5) 37),Z3928,Z113⟩,⟨(R (R Z587 u16 16) u44 44),(R (R Z2299 u41 41) u61 61),Z4102,(R (R Z587 u16 16) u44 44)⟩,⟨(R u85 Z1110 85),Z2799,(R u85 Z1110 85),(R u85 Z1110 85)⟩,⟨Z1519,(R u64 (R (R Z3285 u48 48) u56 56) 64),Z1519,Z1519⟩⟩,⟨⟨Z193,(R u101 Z1985 101),Z4003,Z193⟩,⟨(R Z697 u16 16),Z2374,Z4145,(R Z697 u16 16)⟩,⟨Z1219,(R u121 Z2931 121),Z1219,Z1219⟩,⟨Z1551,Z3524,Z1551,Z1551⟩⟩,⟨⟨Z488,(R u121 Z2106 121),(R Z4033 u20 20),Z488⟩,⟨(R u80 Z824 80),(R u112 (R u80 Z2468 80) 112),(R u80 Z824 80),(R u80 Z824 80)⟩,⟨(R Z1337 u92 92),(R u59 (R u57 Z3001 57) 59),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R Z1627 u16 16),Z3712,(R Z1627 u16 16),(R Z1627 u16 16)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1771,(R Z3900 u20 20),(R u65 Z25 65)⟩,⟨Z522,Z2253,Z4078,Z522⟩,⟨(R Z1036 u92 92),(R u120 (R u116 Z2691 116) 120),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R Z1416 u20 20),(R Z3207 u128 128),(R Z1416 u20 20),(R Z1416 u20 20)⟩⟩,⟨⟨(R u65 Z128 65),(R u101 Z1894 101),Z3935,(R u65 Z128 65)⟩,⟨Z593,Z2336,Z4113,Z593⟩,⟨(R u85 Z1156 85),(R u120 Z2841 120),(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨Z1533,Z3322,Z1533,Z1533⟩⟩,⟨⟨(R Z297 u69 69),Z2018,(R Z4019 u20 20),(R Z297 u69 69)⟩,⟨(R u80 Z751 80),Z2401,Z4152,(R u80 Z751 80)⟩,⟨(R u120 Z1227 120),(R u121 Z2941 121),(R u120 Z1227 120),(R u120 Z1227 120)⟩,⟨Z1583,Z3586,Z1583,Z1583⟩⟩,⟨⟨Z495,(R (R Z2142 u41 41) u58 58),Z4043,Z495⟩,⟨Z920,(R (R u112 Z2482 112) u128 128),Z920,Z920⟩,⟨Z1379,(R u59 (R u57 Z3011 57) 59),Z1379,Z1379⟩,⟨(R u80 Z1646 80),Z3733,(R u80 Z1646 80),(R u80 Z1646 80)⟩⟩⟩,⟨⟨⟨Z35,Z1800,Z3918,Z35⟩,⟨Z547,Z2257,Z4089,Z547⟩,⟨(R u85 Z1066 85),(R u101 (R u85 Z2745 85) 101),(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨(R u85 Z1482 85),(R (R Z3258 u123 123) u128 128),(R u85 Z1482 85),(R u85 Z1482 85)⟩⟩,⟨⟨Z150,(R u101 Z1932 101),(R Z3943 u20 20),Z150⟩,⟨Z621,(R u112 Z2358 112),Z4123,Z621⟩,⟨(R u85 Z1168 85),Z2858,(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨Z1539,Z3436,Z1539,Z1539⟩⟩,⟨⟨(R u65 Z434 65),(R u120 (R u112 Z2051 112) 120),(R Z4023 u20 20),(R u65 Z434 65)⟩,⟨(R u112 (R u80 Z810 80) 112),(R u112 Z2413 112),Z4160,(R u112 (R u80 Z810 80) 112)⟩,⟨(R u121 Z1274 121),(R u121 Z2975 121),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1591,Z3620,Z1591,Z1591⟩⟩,⟨⟨Z502,Z2166,Z4051,Z502⟩,⟨Z927,(R (R (R Z2565 u49 49) u52 52) u58 58),Z927,Z927⟩,⟨(R (R Z1391 u92 92) u123 123),(R (R (R Z3101 u92 92) u123 123) u128 128),(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z3778,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1814,Z3924,(R u65 Z69 65)⟩,⟨Z558,Z2263,Z4098,Z558⟩,⟨(R u85 Z1103 85),(R u120 Z2790 120),(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨Z1500,(R u64 Z3265 64),Z1500,Z1500⟩⟩,⟨⟨Z179,(R u101 Z1938 101),Z3958,Z179⟩,⟨(R Z666 u69 69),(R u112 Z2368 112),Z4130,(R Z666 u69 69)⟩,⟨Z1182,(R u120 (R u116 Z2892 116) 120),Z1182,Z1182⟩,⟨Z1545,Z3467,Z1545,Z1545⟩⟩,⟨⟨Z471,(R u121 Z2093 121),(R Z4028 u20 20),Z471⟩,⟨(R u112 (R u80 Z818 80) 112),(R u112 Z2418 112),Z4167,(R u112 (R u80 Z818 80) 112)⟩,⟨(R (R Z1313 u25 25) u58 58),(R u121 Z2979 121),(R (R Z1313 u25 25) u58 58),(R (R Z1313 u25 25) u58 58)⟩,⟨Z1599,Z3668,Z1599,Z1599⟩⟩,⟨⟨Z506,(R (R Z2192 u41 41) u44 44),Z4063,Z506⟩,⟨Z936,(R u116 Z2630 116),Z936,Z936⟩,⟨Z1397,(R u121 Z3143 121),Z1397,Z1397⟩,⟨Z1726,Z3854,Z1726,Z1726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1758,Z3881,(R u65 Z19 65)⟩,⟨Z513,(R Z2222 u123 123),Z4072,Z513⟩,⟨(R Z985 u81 81),(R u120 (R u116 Z2684 116) 120),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1407,Z3204,Z1407,Z1407⟩⟩,⟨⟨(R u65 Z116 65),(R u101 Z1889 101),Z3930,(R u65 Z116 65)⟩,⟨(R (R Z588 u16 16) u44 44),(R u101 Z2317 101),Z4104,(R (R Z588 u16 16) u44 44)⟩,⟨(R u85 Z1111 85),Z2804,(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨Z1527,Z3317,Z1527,Z1527⟩⟩,⟨⟨Z261,(R u101 Z1996 101),Z4011,Z261⟩,⟨(R u80 Z700 80),Z2375,Z4148,(R u80 Z700 80)⟩,⟨(R u120 Z1221 120),(R u121 Z2933 121),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z1563,Z3564,Z1563,Z1563⟩⟩,⟨⟨Z489,Z2117,Z4038,Z489⟩,⟨(R u21 (R u1 Z836 1) 21),(R u112 (R u80 Z2470 80) 112),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R Z1338 u92 92),(R u59 (R u57 Z3002 57) 59),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z1634,Z3713,Z1634,Z1634⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1773,Z3908,(R u65 Z27 65)⟩,⟨Z541,(R u112 Z2254 112),Z4083,Z541⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u120 (R u116 Z2692 116) 120),(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u85 Z1475 85),(R Z3208 u128 128),(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩,⟨⟨(R u65 Z129 65),(R u101 Z1895 101),Z3937,(R u65 Z129 65)⟩,⟨(R u80 Z596 80),Z2347,Z4114,(R u80 Z596 80)⟩,⟨(R u85 Z1157 85),(R u120 Z2842 120),(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨Z1536,Z3339,Z1536,Z1536⟩⟩,⟨⟨Z300,Z2024,(R Z4020 u20 20),Z300⟩,⟨(R u80 Z753 80),Z2402,Z4153,(R u80 Z753 80)⟩,⟨(R u121 Z1265 121),(R u121 Z2944 121),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z1584,Z3587,Z1584,Z1584⟩⟩,⟨⟨Z499,(R (R Z2143 u44 44) u58 58),Z4047,Z499⟩,⟨Z921,(R Z2537 u81 81),Z921,Z921⟩,⟨Z1384,(R u59 (R u57 Z3012 57) 59),Z1384,Z1384⟩,⟨(R (R Z1654 u92 92) u128 128),Z3756,(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1808,Z3919,(R u65 Z62 65)⟩,⟨Z548,Z2259,Z4090,Z548⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 (R u85 Z2746 85) 101),(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩,⟨(R u85 Z1487 85),(R (R Z3259 u123 123) u128 128),(R u85 Z1487 85),(R u85 Z1487 85)⟩⟩,⟨⟨Z156,(R u101 Z1934 101),Z3944,Z156⟩,⟨Z622,Z2361,Z4125,Z622⟩,⟨(R u85 Z1170 85),(R u120 (R u116 Z2886 116) 120),(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨Z1541,Z3437,Z1541,Z1541⟩⟩,⟨⟨(R u65 Z443 65),(R u120 (R u112 Z2054 112) 120),(R Z4024 u20 20),(R u65 Z443 65)⟩,⟨(R u112 (R u80 Z812 80) 112),(R u112 Z2414 112),Z4161,(R u112 (R u80 Z812 80) 112)⟩,⟨(R u121 Z1277 121),(R u121 Z2976 121),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z1592,Z3653,Z1592,Z1592⟩⟩,⟨⟨Z503,Z2167,Z4055,Z503⟩,⟨(R Z931 u81 81),(R u116 Z2580 116),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R (R Z1392 u92 92) u123 123),(R u121 Z3132 121),(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z3780,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1818,Z3925,(R u65 Z70 65)⟩,⟨Z559,Z2264,Z4099,Z559⟩,⟨(R u85 Z1104 85),(R u120 Z2793 120),(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨Z1512,(R u64 Z3268 64),Z1512,Z1512⟩⟩,⟨⟨Z181,(R u101 Z1939 101),(R Z3963 u20 20),Z181⟩,⟨(R Z668 u69 69),(R u112 Z2369 112),Z4131,(R Z668 u69 69)⟩,⟨Z1213,(R u120 (R u116 Z2897 116) 120),Z1213,Z1213⟩,⟨Z1546,Z3488,Z1546,Z1546⟩⟩,⟨⟨Z472,(R u121 Z2096 121),(R Z4029 u20 20),Z472⟩,⟨(R u112 (R u80 Z819 80) 112),Z2420,(R u112 (R u80 Z819 80) 112),(R u112 (R u80 Z819 80) 112)⟩,⟨Z1331,(R u121 Z2981 121),Z1331,Z1331⟩,⟨Z1600,Z3670,Z1600,Z1600⟩⟩,⟨⟨Z507,(R Z2217 u123 123),Z4064,Z507⟩,⟨Z967,(R u120 (R u116 Z2678 116) 120),Z967,Z967⟩,⟨Z1400,(R u121 Z3144 121),Z1400,Z1400⟩,⟨Z1749,Z3861,Z1749,Z1749⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1759,Z3889,(R u65 Z21 65)⟩,⟨Z517,(R u112 Z2250 112),Z4076,Z517⟩,⟨(R Z988 u81 81),(R u120 (R u116 Z2686 116) 120),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1410,(R Z3205 u128 128),Z1410,Z1410⟩⟩,⟨⟨(R u65 Z118 65),(R u101 Z1890 101),Z3932,(R u65 Z118 65)⟩,⟨(R (R Z591 u16 16) u44 44),Z2325,Z4107,(R (R Z591 u16 16) u44 44)⟩,⟨Z1128,(R u120 Z2837 120),Z1128,Z1128⟩,⟨Z1530,Z3318,Z1530,Z1530⟩⟩,⟨⟨Z262,(R u101 Z1997 101),(R Z4017 u20 20),Z262⟩,⟨(R u80 Z709 80),Z2380,Z4149,(R u80 Z709 80)⟩,⟨(R u120 Z1223 120),(R u121 Z2934 121),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z1569,Z3569,Z1569,Z1569⟩⟩,⟨⟨Z491,(R (R (R Z2140 u41 41) u44 44) u58 58),Z4040,Z491⟩,⟨Z901,(R u112 (R u80 Z2474 80) 112),Z901,Z901⟩,⟨(R Z1340 u92 92),(R u59 (R u57 Z3003 57) 59),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R u80 Z1635 80),Z3715,(R u80 Z1635 80),(R u80 Z1635 80)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1796,Z3915,(R u65 Z32 65)⟩,⟨Z542,(R u112 Z2255 112),Z4084,Z542⟩,⟨(R u85 Z1060 85),(R u101 (R u85 Z2736 85) 101),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨(R u85 Z1478 85),(R Z3210 u128 128),(R u85 Z1478 85),(R u85 Z1478 85)⟩⟩,⟨⟨(R u65 Z130 65),(R u101 Z1898 101),Z3938,(R u65 Z130 65)⟩,⟨(R Z615 u92 92),Z2348,Z4117,(R Z615 u92 92)⟩,⟨(R u85 Z1159 85),Z2849,(R u85 Z1159 85),(R u85 Z1159 85)⟩,⟨Z1537,Z3340,Z1537,Z1537⟩⟩,⟨⟨Z320,(R u112 Z2042 112),(R Z4021 u20 20),Z320⟩,⟨(R u80 Z754 80),(R u112 Z2409 112),Z4156,(R u80 Z754 80)⟩,⟨(R u121 Z1268 121),(R (R u121 Z2945 121) u123 123),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1586,Z3613,Z1586,Z1586⟩⟩,⟨⟨Z500,Z2164,Z4048,Z500⟩,⟨Z923,Z2541,Z923,Z923⟩,⟨(R (R Z1389 u92 92) u123 123),(R u59 (R u57 Z3013 57) 59),(R (R Z1389 u92 92) u123 123),(R (R Z1389 u92 92) u123 123)⟩,⟨Z1659,Z3763,Z1659,Z1659⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1809,(R Z3922 u20 20),(R u65 Z63 65)⟩,⟨Z554,(R u112 Z2260 112),Z4092,Z554⟩,⟨Z1076,Z2753,Z1076,Z1076⟩,⟨(R u85 Z1490 85),(R (R Z3260 u123 123) u128 128),(R u85 Z1490 85),(R u85 Z1490 85)⟩⟩,⟨⟨Z159,(R u101 Z1936 101),Z3950,Z159⟩,⟨Z663,(R u112 Z2366 112),Z4126,Z663⟩,⟨(R u85 Z1171 85),(R u120 Z2888 120),(R u85 Z1171 85),(R u85 Z1171 85)⟩,⟨Z1543,Z3439,Z1543,Z1543⟩⟩,⟨⟨(R u65 Z449 65),(R u112 Z2055 112),(R Z4026 u20 20),(R u65 Z449 65)⟩,⟨(R u112 (R u80 Z813 80) 112),(R u112 Z2415 112),Z4165,(R u112 (R u80 Z813 80) 112)⟩,⟨Z1288,(R u121 Z2977 121),Z1288,Z1288⟩,⟨Z1597,Z3656,Z1597,Z1597⟩⟩,⟨⟨Z504,Z2168,Z4058,Z504⟩,⟨(R Z932 u81 81),Z2594,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R Z1393 u123 123),(R u121 Z3137 121),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z3783,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z1844 u44 44) u52 52),Z3926,(R u65 Z71 65)⟩,⟨Z560,(R u112 Z2266 112),Z4100,Z560⟩,⟨(R u85 Z1107 85),(R u120 Z2794 120),(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨Z1513,(R u64 Z3271 64),Z1513,Z1513⟩⟩,⟨⟨Z189,Z1957,Z3978,Z189⟩,⟨Z671,(R u112 Z2371 112),Z4132,Z671⟩,⟨(R u120 Z1215 120),(R u120 Z2901 120),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z1547,Z3491,Z1547,Z1547⟩⟩,⟨⟨Z475,(R u121 Z2100 121),(R Z4031 u20 20),Z475⟩,⟨(R u112 (R u80 Z822 80) 112),Z2425,(R u112 (R u80 Z822 80) 112),(R u112 (R u80 Z822 80) 112)⟩,⟨(R Z1335 u92 92),(R u121 Z2982 121),(R Z1335 u92 92),(R Z1335 u92 92)⟩,⟨Z1603,Z3707,Z1603,Z1603⟩⟩,⟨⟨Z508,(R Z2219 u123 123),Z4065,Z508⟩,⟨Z970,(R u120 (R u116 Z2679 116) 120),Z970,Z970⟩,⟨Z1401,Z3158,Z1401,Z1401⟩,⟨Z1753,Z3866,Z1753,Z1753⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1761,Z3895,(R u65 Z23 65)⟩,⟨Z519,Z2251,Z4077,Z519⟩,⟨(R u116 Z1031 116),(R u120 (R u116 Z2690 116) 120),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1413,(R Z3206 u128 128),Z1413,Z1413⟩⟩,⟨⟨(R u65 Z127 65),(R u101 Z1891 101),Z3933,(R u65 Z127 65)⟩,⟨(R u80 Z592 80),Z2329,Z4111,(R u80 Z592 80)⟩,⟨Z1129,(R u120 Z2840 120),Z1129,Z1129⟩,⟨Z1532,Z3321,Z1532,Z1532⟩⟩,⟨⟨Z285,Z2011,(R Z4018 u20 20),Z285⟩,⟨(R Z745 u16 16),Z2398,Z4151,(R Z745 u16 16)⟩,⟨(R u120 Z1226 120),(R u121 Z2940 121),(R u120 Z1226 120),(R u120 Z1226 120)⟩,⟨Z1580,Z3570,Z1580,Z1580⟩⟩,⟨⟨Z492,(R (R (R Z2141 u41 41) u44 44) u58 58),Z4042,Z492⟩,⟨(R Z904 u20 20),(R u112 (R u80 Z2476 80) 112),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1341,(R u59 (R u57 Z3010 57) 59),Z1341,Z1341⟩,⟨(R u80 Z1640 80),Z3716,(R u80 Z1640 80),(R u80 Z1640 80)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z1799,Z3917,(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z546,(R u112 Z2256 112),Z4088,Z546⟩,⟨(R u85 Z1062 85),(R u101 (R u85 Z2742 85) 101),(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨(R u85 Z1481 85),Z3211,(R u85 Z1481 85),(R u85 Z1481 85)⟩⟩,⟨⟨Z141,(R u101 (R Z1904 u69 69) 101),Z3939,Z141⟩,⟨Z619,(R u112 Z2356 112),Z4121,Z619⟩,⟨(R u85 Z1166 85),Z2850,(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨Z1538,Z3433,Z1538,Z1538⟩⟩,⟨⟨Z402,(R u120 (R u112 Z2045 112) 120),(R Z4022 u20 20),Z402⟩,⟨(R u80 Z756 80),(R u112 Z2411 112),Z4157,(R u80 Z756 80)⟩,⟨(R u121 Z1271 121),(R u121 Z2973 121),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1588,Z3615,Z1588,Z1588⟩⟩,⟨⟨Z501,Z2165,Z4050,Z501⟩,⟨Z924,(R (R (R Z2562 u49 49) u52 52) u58 58),Z924,Z924⟩,⟨(R (R Z1390 u92 92) u123 123),(R u59 (R u57 Z3014 57) 59),(R (R Z1390 u92 92) u123 123),(R (R Z1390 u92 92) u123 123)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z3776,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1811,Z3923,(R u65 Z67 65)⟩,⟨Z557,(R u112 Z2261 112),Z4097,Z557⟩,⟨(R u21 Z1083 21),Z2770,(R u21 Z1083 21),(R u21 Z1083 21)⟩,⟨Z1496,(R (R Z3262 u123 123) u128 128),Z1496,Z1496⟩⟩,⟨⟨Z175,(R u101 Z1937 101),Z3951,Z175⟩,⟨(R Z665 u69 69),(R u112 Z2367 112),Z4127,(R Z665 u69 69)⟩,⟨Z1180,(R u120 Z2889 120),Z1180,Z1180⟩,⟨Z1544,Z3458,Z1544,Z1544⟩⟩,⟨⟨Z455,(R u120 (R u112 Z2057 112) 120),(R Z4027 u20 20),Z455⟩,⟨(R u112 (R u80 Z816 80) 112),(R u112 Z2416 112),Z4166,(R u112 (R u80 Z816 80) 112)⟩,⟨(R (R Z1311 u25 25) u58 58),(R u121 Z2978 121),(R (R Z1311 u25 25) u58 58),(R (R Z1311 u25 25) u58 58)⟩,⟨Z1598,Z3661,Z1598,Z1598⟩⟩,⟨⟨Z505,Z2169,Z4062,Z505⟩,⟨(R Z934 u81 81),(R u116 Z2626 116),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1395,(R u121 Z3138 121),Z1395,Z1395⟩,⟨Z1712,Z3830,Z1712,Z1712⟩⟩⟩,⟨⟨⟨Z87,Z1866,Z3927,Z87⟩,⟨Z565,(R u112 Z2268 112),Z4101,Z565⟩,⟨(R u85 Z1109 85),Z2796,(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨Z1516,(R u64 Z3277 64),Z1516,Z1516⟩⟩,⟨⟨Z192,Z1958,(R Z3981 u20 20),Z192⟩,⟨(R Z694 u16 16),Z2372,Z4143,(R Z694 u16 16)⟩,⟨(R u120 Z1217 120),(R (R u120 Z2909 120) u128 128),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z1550,Z3521,Z1550,Z1550⟩⟩,⟨⟨Z478,(R u121 Z2102 121),(R Z4032 u20 20),Z478⟩,⟨(R u112 (R u80 Z823 80) 112),(R u112 (R u80 Z2465 80) 112),(R u112 (R u80 Z823 80) 112),(R u112 (R u80 Z823 80) 112)⟩,⟨(R Z1336 u92 92),(R u59 (R u57 Z3000 57) 59),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z1606,Z3708,Z1606,Z1606⟩⟩,⟨⟨Z511,(R Z2220 u123 123),Z4068,Z511⟩,⟨Z971,(R u120 (R u116 Z2680 116) 120),Z971,Z971⟩,⟨Z1404,(R (R Z3183 u58 58) u61 61),Z1404,Z1404⟩,⟨Z1755,Z3875,Z1755,Z1755⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2720930 ok2720930)

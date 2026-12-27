import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s2742456 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 126454038577176) (lf 155653) (lf 155653)) (lf 55528894308389) (lf 47833655336967) (lf 68726792429645)) (node (node (lf 110512261111941) (lf 16107462768) (lf 110512261111941) (lf 110512261111941)) (lf 11879686309) (lf 7449731143) (lf 208915598770268)) (node (node (lf 17044108140551) (lf 123158724870216) (lf 17044108140551) (lf 17044108140551)) (lf 20670021685) (lf 6376104027) (lf 3326247)) (node (lf 86441664369572614550798350) (lf 139100905971885) (lf 1603340847951945764) (lf 3539297))) (node (node (node (lf 4630585349) (lf 123155772080156) (lf 4630585349) (lf 4630585349)) (lf 8412526037914533249156) (lf 40136939708425) (lf 9298240007368015970476)) (node (node (lf 112710479126669) (lf 131952670539816) (lf 112710479126669) (lf 112710479126669)) (lf 4228243495) (lf 53331750395921) (lf 17181819070)) (node (node (lf 10671546503) (lf 125359358771296) (lf 10671546503) (lf 10671546503)) (lf 104465954029718) (lf 15101305051) (lf 3473717)) (node (lf 53328528793625) (lf 12953575583) (lf 1071984270166999206) (lf 3539313))) (node (node (node (lf 9597689991) (lf 117658348077086) (lf 9597689991) (lf 9597689991)) (lf 10920940892388331929636) (lf 876623) (lf 13577312605488510992464)) (node (node (lf 6493974569610265067656) (lf 12885450816) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 62126769446957) (lf 123709085556881) (lf 3260675)) (node (node (lf 828750302635278472) (lf 15436021862) (lf 828750302635278472) (lf 828750302635278472)) (lf 12819341499) (lf 9298167940976811278492) (lf 3195205)) (node (lf 123705863954589) (lf 11806208975238779502624) (lf 66527500738601) (lf 3539325))) (node (node (node (lf 40133852209157) (lf 1335363) (lf 40133852209157) (lf 40133852209157)) (lf 10994736881380318609442) (lf 7315497029) (lf 2056371)) (node (node (lf 12147990675) (lf 15033172035) (lf 12147990675) (lf 12147990675)) (lf 106114751766673) (lf 1810643) (lf 3375385)) (node (lf 1286173) (lf 68723570810909) (lf 12986944728738600452128) (lf 3342667)) (node (lf 7084274890716363292816) (lf 1728707) (lf 1080992019110461640) (lf 131951059927056)))) (node (node (node (node (lf 1204357) (lf 10201530392) (lf 1204357) (lf 1204357)) (lf 88255274378863047984037892) (lf 127007486189767) (lf 110016824868412175078228012)) (node (node (lf 110512261243017) (lf 16912769148) (lf 110512261243017) (lf 110512261243017)) (lf 12684992677) (lf 14027448463) (lf 1711436585126035516)) (node (node (lf 10256777031044682629126) (lf 15772221512) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 12148170917) (lf 16846135515) (lf 3522857)) (node (lf 720663361889681550) (lf 9298023808194401697948) (lf 1062977070778040516) (lf 3178861))) (node (node (node (lf 11074084997) (lf 15771861020) (lf 11074084997) (lf 11074084997)) (lf 10847144907794593103878) (lf 12101532530700077023240) (lf 13503516619794991923246)) (node (node (lf 87420906365063) (lf 12080144436) (lf 87420906365063) (lf 87420906365063)) (lf 12819243183) (lf 62128917192721) (lf 17249050817)) (node (node (lf 7895918115861830975622) (lf 131956428636256) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12416622745) (lf 14832853149) (lf 3178813)) (node (lf 18143888220177) (lf 12953575583) (lf 1908841) (lf 3424633))) (node (node (node (lf 11208351879) (lf 10604077086) (lf 11208351879) (lf 11208351879)) (lf 92919941079177) (lf 1794253) (lf 132507192107217)) (node (node (lf 7674638256168252850312) (lf 123158187999296) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 62126769446929) (lf 132505178546321) (lf 3350935)) (node (node (lf 50029859676187) (lf 983147) (lf 50029859676187) (lf 50029859676187)) (lf 1548349) (lf 53332690001951) (lf 3293511)) (node (lf 106113677910161) (lf 106115557105825) (lf 62129453998121) (lf 86871082516496))) (node (node (node (lf 40134926082057) (lf 14362001443) (lf 40134926082057) (lf 40134926082057)) (lf 1925293) (lf 15906513101) (lf 137454121795762)) (node (node (lf 1286297) (lf 15435874371) (lf 1286297) (lf 1286297)) (lf 132504104607913) (lf 1761367) (lf 3490073)) (node (lf 10478164998020239958028) (lf 106115557187741) (lf 140752589652176) (lf 3359063)) (node (lf 8265006124671490523280) (lf 11953832472922519257092) (lf 1080992018976014504) (lf 86871619387416)))) (node (node (node (node (lf 1335431) (lf 10940022812) (lf 1335431) (lf 1335431)) (lf 125905692598437) (lf 127007083520135) (lf 139104396091597)) (node (node (lf 1155085) (lf 13087604776) (lf 1155085) (lf 1155085)) (lf 15906349229) (lf 1712209) (lf 1153060609606910140)) (node (node (lf 87421443301511) (lf 123159664394326) (lf 87421443301511) (lf 87421443301511)) (lf 12819308711) (lf 68725987057755) (lf 3260715)) (node (lf 855771350710796430) (lf 35738356244511) (lf 1062977070777794724) (lf 3211631))) (node (node (node (lf 1351813) (lf 10603487262) (lf 1351813) (lf 1351813)) (lf 15503532199) (lf 128106595147913) (lf 16175194319)) (node (node (lf 113810124955783) (lf 123157382692916) (lf 113810124955783) (lf 113810124955783)) (lf 16040583343) (lf 114912858284177) (lf 141304224686305)) (node (node (lf 1261025489527685128) (lf 15301697636) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 106115288703145) (lf 15101304989) (lf 3350935)) (node (lf 53328528777233) (lf 12819226783) (lf 62129454243881) (lf 3539321))) (node (node (node (lf 13356032135) (lf 138549069316126) (lf 13356032135) (lf 13356032135)) (lf 8560118009301034123428) (lf 1794243) (lf 9445818464107210014928)) (node (node (lf 1237139) (lf 15772155968) (lf 1237139) (lf 1237139)) (lf 97318524493969) (lf 8855378520966094717072) (lf 3383707)) (node (node (lf 120407194837147) (lf 16107110512) (lf 120407194837147) (lf 120407194837147)) (lf 68723570860085) (lf 12913148743045081579550) (lf 3457353)) (node (lf 123705863938201) (lf 9445602264933595480224) (lf 128108608659625) (lf 98965710602256))) (node (node (node (lf 92919001325703) (lf 15301640227) (lf 92919001325703) (lf 92919001325703)) (lf 1053944579064430754) (lf 14832738445) (lf 25233924200)) (node (node (lf 12147990661) (lf 1925315) (lf 12147990661) (lf 12147990661)) (lf 1482931) (lf 5839052823) (lf 3490077)) (node (lf 14832345229) (lf 139100906021021) (lf 140752589553824) (lf 3211615)) (node (lf 1351843) (lf 15369576645) (lf 1958123) (lf 98966247473176)))) (node (node (node (node (lf 873787397950718084) (lf 10469531676) (lf 873787397950718084) (lf 873787397950718084)) (lf 125905692565637) (lf 7896134315035445444742) (lf 139104127590573)) (node (node (lf 86321394720901) (lf 125355600674856) (lf 86321394720901) (lf 86321394720901)) (lf 3288719399) (lf 53331750395977) (lf 16846282943)) (node (node (lf 14429659287) (lf 15772336214) (lf 14429659287) (lf 14429659287)) (lf 12819161239) (lf 53332555702301) (lf 3211569)) (node (lf 35736342749213) (lf 12953575611) (lf 128108608413863) (lf 3408241))) (node (node (node (lf 1543577607) (lf 105563719991326) (lf 1543577607) (lf 1543577607)) (lf 8486285992611741450374) (lf 8560226109437932765320) (lf 16040714415)) (node (node (lf 44533509398537) (lf 15772057652) (lf 44533509398537) (lf 44533509398537)) (lf 35737416622121) (lf 123709085556937) (lf 3162371)) (node (node (lf 153933775577096) (lf 138553766936676) (lf 153933775577096) (lf 153933775577096)) (lf 4228358203) (lf 16980353229) (lf 3506497)) (node (lf 53330676293657) (lf 1581121) (lf 66528037642341) (lf 3391869))) (node (node (node (lf 40133852209159) (lf 12080930868) (lf 40133852209159) (lf 40133852209159)) (lf 8560118009301034107016) (lf 6241787981) (lf 9445818464106941382832)) (node (node (lf 12013723795) (lf 13422362691) (lf 12013723795) (lf 12013723795)) (lf 132503030849681) (lf 1728659) (lf 3522833)) (node (lf 120409073901723) (lf 35738221912093) (lf 53332689952801) (lf 3195211)) (node (lf 106113677861009) (lf 565315) (lf 132506789388489) (lf 109960827043856))) (node (node (node (lf 92918464454789) (lf 1925155) (lf 92918464454789) (lf 92918464454789)) (lf 7315267629) (lf 6376005711) (lf 2056411)) (node (node (lf 810733705035399300) (lf 1597560) (lf 810733705035399300) (lf 810733705035399300)) (lf 1466515) (lf 14430126230) (lf 3178789)) (node (lf 34636696838159) (lf 106115557073053) (lf 1876069) (lf 3440993)) (node (lf 1351717) (lf 8412634141899923931268) (lf 68727060930661) (lf 109961363914776))))) (node (node (node (node (node (lf 286725) (lf 10201423896) (lf 286725) (lf 286725)) (lf 55528088969221) (lf 98531217785703672605851654) (lf 68726792429613)) (node (node (lf 92919001391241) (lf 983075) (lf 92919001391241) (lf 92919001391241)) (lf 12685025453) (lf 7449862223) (lf 208915598770236)) (node (node (lf 47830836387863) (lf 125357748158536) (lf 47830836387863) (lf 47830836387863)) (lf 20669964324) (lf 6241869851) (lf 3408169)) (node (lf 86441664369572614550765582) (lf 139100905971869) (lf 1603338648727093284) (lf 3391845))) (node (node (node (lf 4630814725) (lf 125354795368476) (lf 4630814725) (lf 4630814725)) (lf 8412526040113556504708) (lf 12101532530700077023300) (lf 9298226494919463764140)) (node (node (lf 112711552868493) (lf 11275272232) (lf 112711552868493) (lf 112711552868493)) (lf 7449468967) (lf 62128917192777) (lf 16779165886)) (node (node (lf 118208171532423) (lf 126458870415456) (lf 118208171532423) (lf 118208171532423)) (lf 104465551376534) (lf 139103322218715) (lf 3506485)) (node (lf 35736342749201) (lf 1581247) (lf 1044962122311188646) (lf 3252619))) (node (node (node (lf 10134560903) (lf 123155906297886) (lf 10134560903) (lf 10134560903)) (lf 10920940888539839889416) (lf 12175328519692063703106) (lf 13577312605488510992432)) (node (node (lf 7674566190327676371080) (lf 13087801408) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 35737416572945) (lf 132505178579089) (lf 3293443)) (node (node (lf 1269787) (lf 138553901154406) (lf 1269787) (lf 1269787)) (lf 12819325083) (lf 53332690034775) (lf 3227973)) (node (lf 88521357598865) (lf 1441187619047604256) (lf 57731139051561) (lf 3383707))) (node (node (node (lf 22541666230281) (lf 1597603) (lf 22541666230281) (lf 22541666230281)) (lf 1433773) (lf 7315628109) (lf 1859795)) (node (node (lf 1286291) (lf 15033983072) (lf 1286291) (lf 1286291)) (lf 132504104607917) (lf 1728709) (lf 3408153)) (node (lf 51131384569869) (lf 95507501207548606221221916) (lf 1585320401457250336) (lf 3178833)) (node (lf 8264866511433774596240) (lf 1859779) (lf 1080992019110461608) (lf 9664659472)))) (node (node (node (node (lf 1335429) (lf 138548666662936) (lf 1335429) (lf 1335429)) (lf 88255274414894044026257412) (lf 113812943986823) (lf 139104396091621)) (node (node (lf 6198790635083801870468) (lf 98967321215016) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11611185293) (lf 16040714439) (lf 1711436585126035516)) (node (node (lf 87421443301523) (lf 131954818023496) (lf 87421443301523) (lf 87421443301523)) (lf 12685090997) (lf 14832853147) (lf 3162411)) (node (lf 855771900802187414) (lf 9298010295745849426076) (lf 1062977070778040484) (lf 3195245))) (node (node (node (lf 13221568645) (lf 131951865233436) (lf 13221568645) (lf 13221568645)) (lf 11745435815) (lf 12101532530700077006856) (lf 16175194343)) (node (node (lf 113809185431687) (lf 13087703092) (lf 113809185431687) (lf 113809185431687)) (lf 16040468655) (lf 101553901283135817486237712) (lf 17248952545)) (node (node (lf 1253401) (lf 15033368672) (lf 1253401) (lf 1253401)) (lf 12953526441) (lf 139103053766813) (lf 3195197)) (node (lf 35736342732825) (lf 12819325087) (lf 66527500755045) (lf 3449251))) (node (node (node (lf 13355835527) (lf 15771877406) (lf 13355835527) (lf 13355835527)) (lf 97318121808009) (lf 1695939) (lf 141303419363537)) (node (node (lf 7674638256168252833928) (lf 125357211287616) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 91882494582086001678942224) (lf 132506252353681) (lf 3416479)) (node (node (lf 10404369013426366930962) (lf 1925240) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 35738222026805) (lf 53332689936415) (lf 3342663)) (node (lf 123705863954577) (lf 7121298999747529801888) (lf 66527500509225) (lf 9663963152))) (node (node (node (lf 79791760605864921497911300) (lf 14362632278) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1433763) (lf 14027432077) (lf 991335)) (node (node (lf 12147957893) (lf 15436636262) (lf 12147957893) (lf 12147957893)) (lf 132503030800529) (lf 6376054855) (lf 3522841)) (node (lf 10805813403) (lf 139101174472891) (lf 123709823778976) (lf 3359067)) (node (lf 1335331) (lf 11953940561512599404548) (lf 893035) (lf 10200834072)))) (node (node (node (node (lf 1597575) (lf 92369446043676) (lf 1597575) (lf 1597575)) (lf 125906229469349) (lf 127008023109831) (lf 139104396091565)) (node (node (lf 24740957921293) (lf 109962437656616) (lf 24740957921293) (lf 24740957921293)) (lf 15906218125) (lf 53331750412361) (lf 1153060609606779068)) (node (node (lf 10671562903) (lf 125358687682646) (lf 10671562903) (lf 10671562903)) (lf 12819308695) (lf 53332555816989) (lf 3309867)) (node (lf 1318945) (lf 35738356146207) (lf 1892455) (lf 3244399))) (node (node (node (lf 1613957) (lf 10940039198) (lf 1613957) (lf 1613957)) (lf 127004935774343) (lf 128107132035209) (lf 16175194287)) (node (node (lf 927837190414786694) (lf 125356405981236) (lf 927837190414786694) (lf 927837190414786694)) (lf 16040452239) (lf 132506252353743) (lf 141304224686273)) (node (node (lf 153933775577110) (lf 15772450916) (lf 153933775577110) (lf 153933775577110)) (lf 106115288703129) (lf 139103322218701) (lf 3408193)) (node (lf 53330676293661) (lf 1564847) (lf 66527500755017) (lf 3187075))) (node (node (node (lf 7305658333200028598407) (lf 11274616867) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8560081976655523119240) (lf 1053962173398220994) (lf 9445818464107210014896)) (node (node (lf 1269907) (lf 131954281152576) (lf 1269907) (lf 1269907)) (lf 132503030849705) (lf 8855446076609906966672) (lf 3293449)) (node (node (lf 120407060603027) (lf 138554572243056) (lf 120407060603027) (lf 120407060603027)) (lf 35738221977645) (lf 1843297) (lf 3490121)) (node (lf 106113677893777) (lf 9445602264933327044768) (lf 132506789404873) (lf 105562780467216))) (node (node (node (lf 110511187370119) (lf 15302156388) (lf 110511187370119) (lf 110511187370119)) (lf 1417261) (lf 15906480269) (lf 2072827)) (node (node (lf 1286277) (lf 16107044931) (lf 1286277) (lf 1286277)) (lf 12550840499) (lf 1540282755446259734) (lf 3522845)) (node (lf 8117414157133615939724) (lf 106115557138605) (lf 1153045214430625952) (lf 3318163)) (node (lf 1368227) (lf 13490495621) (lf 1925347) (lf 105563317338136)))) (node (node (node (node (lf 1089541) (lf 13087506460) (lf 1089541) (lf 1089541)) (lf 125906229436549) (lf 8486430125394151096454) (lf 130307497500845)) (node (node (lf 95117487743109) (lf 126455112319016) (lf 95117487743109) (lf 95117487743109)) (lf 4228259887) (lf 62127843418185) (lf 17181917422)) (node (node (lf 10671546515) (lf 131955757547606) (lf 10671546515) (lf 10671546515)) (lf 104465954128038) (lf 68725987057693) (lf 3309873)) (node (lf 53328528793629) (lf 106115691405471) (lf 131407143526599) (lf 3441009))) (node (node (node (lf 4764803079) (lf 10603749406) (lf 4764803079) (lf 4764803079)) (lf 1384489) (lf 1044945627757707400) (lf 8855513644349823500462)) (node (node (lf 82209907429036952849072136) (lf 131953475846196) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 62125695688745) (lf 132505178579145) (lf 3187075)) (node (node (lf 10805780631) (lf 15435915366) (lf 10805780631) (lf 10805780631)) (lf 4094124059) (lf 14832738461) (lf 3522881)) (node (lf 53330676293649) (lf 11806208975238779502624) (lf 62129454227529) (lf 3416479))) (node (node (node (lf 13745036271621) (lf 12885426211) (lf 13745036271621) (lf 13745036271621)) (lf 483373) (lf 7315529805) (lf 9445818463007429755056)) (node (node (lf 10537345171) (lf 13423370312) (lf 10537345171) (lf 10537345171)) (lf 106114751766697) (lf 14698602707) (lf 3490067)) (node (lf 837756402579759250) (lf 68723839311917) (lf 1585320401457348688) (lf 3244363)) (node (lf 123705863905425) (lf 581699) (lf 132506789388457) (lf 117657408552976))) (node (node (node (lf 110510650499205) (lf 1335403) (lf 110510650499205) (lf 110510650499205)) (lf 4094009381) (lf 7449747535) (lf 2056379)) (node (node (lf 1237015) (lf 16912449603) (lf 1237015) (lf 1237015)) (lf 1482805) (lf 118211594469526) (lf 3309861)) (node (lf 52231030431767) (lf 139101174472877) (lf 59930430971941) (lf 3473761)) (node (lf 29140078370853) (lf 1630279) (lf 62129722662957) (lf 117657945423896))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15771828248) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 55528894275589) (lf 98531217821735768159698950) (lf 110016382146554406048989228)) (node (node (lf 110511187435657) (lf 1335416) (lf 110511187435657) (lf 110511187435657)) (lf 11879686285) (lf 14027448519) (lf 208915598639164)) (node (node (lf 47830433718279) (lf 126457259802696) (lf 47830433718279) (lf 47830433718279)) (lf 169328817643556) (lf 6376087579) (lf 3424553)) (node (lf 88521357615255) (lf 139100905906333) (lf 13134568226422339960868) (lf 3424613))) (node (node (node (lf 9463472261) (lf 126454307012636) (lf 9463472261) (lf 9463472261)) (lf 1368103) (lf 99135754491495030974873608) (lf 1957999)) (node (node (lf 918828892453707908) (lf 138549740404776) (lf 918828892453707908) (lf 918828892453707908)) (lf 7449600047) (lf 53331750363153) (lf 17249050865)) (node (node (lf 14429708439) (lf 15033262176) (lf 14429708439) (lf 14429708439)) (lf 12953526453) (lf 123709890977949) (lf 3522869)) (node (lf 53328528793617) (lf 106115691307167) (lf 1071984270166769830) (lf 3375481))) (node (node (node (lf 11208302727) (lf 125354929586206) (lf 11208302727) (lf 11208302727)) (lf 10920940892388331929608) (lf 1695949) (lf 13577312605488242360368)) (node (node (lf 7674638247921714299016) (lf 109964048269376) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 62126769446953) (lf 132506252353737) (lf 3318163)) (node (node (lf 17044376608787) (lf 16107044971) (lf 17044376608787) (lf 17044376608787)) (lf 12550824091) (lf 53332690034719) (lf 3293509)) (node (lf 106113677910169) (lf 1441187618913386528) (lf 66528037642313) (lf 83572547584016))) (node (node (node (lf 40133852274697) (lf 13422362659) (lf 40133852274697) (lf 40133852274697)) (lf 1417379) (lf 14027432133) (lf 1859763)) (node (node (lf 1482899) (lf 15301640259) (lf 1482899) (lf 1482899)) (lf 132503030833297) (lf 1810629) (lf 3424537)) (node (lf 10478164982626875817996) (lf 95509714816837451367415836) (lf 1585320401323032608) (lf 3211601)) (node (lf 8265006124671624773784) (lf 1613893) (lf 1049465172316979368) (lf 138548129792016)))) (node (node (node (node (lf 1597573) (lf 86871887822876) (lf 1597573) (lf 1597573)) (lf 99517413531813) (lf 127008023060679) (lf 132507057823949)) (node (node (lf 7379382255801213173892) (lf 105564391079976) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 15906218149) (lf 13893165199) (lf 141304224768221)) (node (node (lf 10268893331) (lf 13422755912) (lf 10268893331) (lf 10268893331)) (lf 12416622757) (lf 1126020867820241050) (lf 3195179)) (node (lf 855771900802187406) (lf 9298023808193998979228) (lf 1044961022799544484) (lf 3309933))) (node (node (node (lf 1155205) (lf 10469965852) (lf 1155205) (lf 1155205)) (lf 127005338443943) (lf 110514274869385) (lf 132507192058063)) (node (node (lf 96217938927759) (lf 109963242962996) (lf 96217938927759) (lf 96217938927759)) (lf 11745419407) (lf 123709085573321) (lf 17248952513)) (node (node (lf 18143619768329) (lf 138553498501216) (lf 18143619768329) (lf 18143619768329)) (lf 12953526425) (lf 15101305037) (lf 3211583)) (node (lf 53328528777241) (lf 1564859) (lf 66528037642343) (lf 3473785))) (node (node (node (lf 11208417415) (lf 131951999451166) (lf 11208417415) (lf 11208417415)) (lf 101716168319113) (lf 1794255) (lf 141303419363505)) (node (node (lf 1812127763) (lf 126456722931776) (lf 1812127763) (lf 1812127763)) (lf 91882494649641645491191824) (lf 8855446076609906966728) (lf 3514795)) (node (node (lf 87421711769747) (lf 16912449643) (lf 87421711769747) (lf 87421711769747)) (lf 35738222026781) (lf 52232909938719) (lf 3408201)) (node (lf 123708011454623) (lf 9445602264933595545776) (lf 132506789404901) (lf 10939924496))) (node (node (node (lf 92918464454791) (lf 15033172003) (lf 92918464454791) (lf 92918464454791)) (lf 1532079) (lf 15906480325) (lf 991319)) (node (node (lf 1253509) (lf 1925187) (lf 1253509) (lf 1253509)) (lf 132504104607889) (lf 52232641372183) (lf 3277083)) (node (lf 14832345243) (lf 103916399665309) (lf 140752589652128) (lf 3178845)) (node (lf 303139) (lf 13758963909) (lf 909419) (lf 10939990040)))) (node (node (node (node (lf 1335443) (lf 98966515908636) (lf 1335443) (lf 1335443)) (lf 125905424130181) (lf 127007486173319) (lf 132507057627309)) (node (node (lf 42333143965709) (lf 117659019165736) (lf 42333143965709) (lf 42333143965709)) (lf 8707709976289488437388) (lf 62127843434569) (lf 1139548160517701820)) (node (node (lf 10268893319) (lf 126458199326806) (lf 10268893319) (lf 10268893319)) (lf 12416508055) (lf 68725718605853) (lf 3326251)) (node (lf 18144022470681) (lf 1432179870104240174) (lf 13208364209916567142438) (lf 3285391))) (node (node (node (lf 13221798021) (lf 92369580261406) (lf 13221798021) (lf 13221798021)) (lf 15503581351) (lf 1044949476249747652) (lf 16040911055)) (node (node (lf 927837191354310790) (lf 126455917625396) (lf 927837191354310790) (lf 927837191354310790)) (lf 8781505959783715618958) (lf 123709085573265) (lf 141303419248833)) (node (node (lf 153933305790472) (lf 131956697071716) (lf 153933305790472) (lf 153933305790472)) (lf 106115288604825) (lf 123709890863261) (lf 3440961)) (node (lf 35736342700049) (lf 1564831) (lf 66527500754985) (lf 3219847))) (node (node (node (lf 1122313) (lf 11275624488) (lf 1122313) (lf 1122313)) (lf 8560118005452542083208) (lf 1679437) (lf 8892402629997261095088)) (node (node (lf 1466515) (lf 12885884992) (lf 1466515) (lf 1466515)) (lf 106114751783057) (lf 1761491) (lf 3195149)) (node (node (lf 102815008776339) (lf 16912449656) (lf 102815008776339) (lf 102815008776339)) (lf 35738221977629) (lf 53332690051153) (lf 3539273)) (node (lf 123705863938193) (lf 9445602263833815416992) (lf 132506789404841) (lf 9664225296))) (node (node (node (lf 110512261111943) (lf 15435874339) (lf 110512261111943) (lf 110512261111943)) (lf 3288703013) (lf 8707854109071898083468) (lf 16980599003)) (node (node (lf 1482909) (lf 16107724912) (lf 1482909) (lf 1482909)) (lf 12148170899) (lf 118211661586583) (lf 3359007)) (node (lf 1302559) (lf 106115557138589) (lf 15504023779) (lf 3375457)) (node (lf 1466531) (lf 15369609413) (lf 2056427) (lf 10201096216)))) (node (node (node (node (lf 872488965) (lf 109961632350236) (lf 872488965) (lf 872488965)) (lf 6641602578041397330052) (lf 8486466157489704943750) (lf 139104127393965)) (node (node (lf 112709673787525) (lf 11275165736) (lf 112709673787525) (lf 112709673787525)) (lf 3288719375) (lf 44535388905489) (lf 140754267521214)) (node (node (lf 118208171532435) (lf 14362280022) (lf 118208171532435) (lf 118208171532435)) (lf 104465954128022) (lf 12839366271999406604316) (lf 3391797)) (node (lf 18144022437905) (lf 12953575611) (lf 131407143297191) (lf 3457393))) (node (node (node (lf 2617434119) (lf 13087522846) (lf 2617434119) (lf 2617434119)) (lf 26940786647049) (lf 1044949476249747592) (lf 1974385)) (node (node (lf 82209907429036952849055752) (lf 12080578612) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 62126769446959) (lf 114912724066449) (lf 3227907)) (node (node (lf 10805780617) (lf 15772467302) (lf 10805780617) (lf 10805780617)) (lf 4228341787) (lf 16980353181) (lf 3547567)) (node (lf 88521357631633) (lf 1441187619047702576) (lf 62129454227497) (lf 3441021))) (node (node (node (lf 40133315338245) (lf 12886237248) (lf 40133315338245) (lf 40133315338245)) (lf 385059) (lf 5436448781) (lf 2056419)) (node (node (lf 12147957907) (lf 14362001475) (lf 12147957907) (lf 12147957907)) (lf 97318390276241) (lf 14430134419) (lf 3277079)) (node (lf 981871590655615122) (lf 68723839311901) (lf 12986944728738600452128) (lf 3260747)) (node (lf 123708011454617) (lf 1614019) (lf 128108474212521) (lf 123154966773776))) (node (node (node (lf 92919001325701) (lf 1925283) (lf 92919001325701) (lf 92919001325701)) (lf 7315234853) (lf 5436465167) (lf 2072701)) (node (node (lf 17044108140563) (lf 16913031292) (lf 17044108140563) (lf 17044108140563)) (lf 169328817643556) (lf 14430027926) (lf 3162407)) (node (lf 86441664234464075638292494) (lf 139101174472861) (lf 59930162274341) (lf 3490145)) (node (lf 55528357437477) (lf 47834058006599) (lf 68727060930637) (lf 123155503644696))))) (node (node (node (node (node (lf 1106053) (lf 131951596797976) (lf 1106053) (lf 1106053)) (lf 88253503491431971867082756) (lf 118211393167559) (lf 110016824881924623630434348)) (node (node (lf 110512261177481) (lf 16912449571) (lf 110512261177481) (lf 110512261177481)) (lf 15906250925) (lf 16040730831) (lf 1711436585126035516)) (node (node (lf 47830836371475) (lf 13422649416) (lf 47830836371475) (lf 47830836371475)) (lf 169328817643556) (lf 1558297154291458074) (lf 3457321)) (node (lf 7010483411371519295630) (lf 7084401006900703232156) (lf 130307497435301) (lf 3359079))) (node (node (node (lf 1122437) (lf 10469859356) (lf 1122437) (lf 1122437)) (lf 56628003282983) (lf 12101532526851584983048) (lf 62129856897071)) (node (node (lf 17043571204103) (lf 105565196386356) (lf 17043571204103) (lf 17043571204103)) (lf 11879702695) (lf 62127843385361) (lf 17249050849)) (node (node (lf 14429642887) (lf 15772418144) (lf 14429642887) (lf 14429642887)) (lf 12416622761) (lf 16980353243) (lf 3391803)) (node (lf 53330676293663) (lf 12953575599) (lf 1071983720075411622) (lf 3408249))) (node (node (node (lf 13355786375) (lf 126454441230366) (lf 13355786375) (lf 13355786375)) (lf 10920940892388331913224) (lf 1679555) (lf 13577312604388730732592)) (node (node (lf 7674638256168252850316) (lf 117660629778496) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 62125695639569) (lf 123709085524113) (lf 3326211)) (node (node (lf 32437673631771) (lf 16108052592) (lf 32437673631771) (lf 32437673631771)) (lf 9224227824150620029082) (lf 53332690001999) (lf 3227975)) (node (lf 123705863954585) (lf 106115557171377) (lf 66528037642281) (lf 85771570872336))) (node (node (node (lf 40134926016521) (lf 13423108168) (lf 40134926016521) (lf 40134926016521)) (lf 1532077) (lf 14832771277) (lf 1728691)) (node (node (lf 10537345157) (lf 15302418532) (lf 10537345157) (lf 10537345157)) (lf 106114751733905) (lf 14765670596) (lf 3473689)) (node (lf 10478164998020239958042) (lf 106115557187765) (lf 123709890896033) (lf 3293521)) (node (lf 8265006124671624773776) (lf 55530505183301) (lf 1080992019110232232) (lf 85772107743256)))) (node (node (node (node (lf 1204359) (lf 10469269532) (lf 1204359) (lf 1204359)) (lf 95119098552453) (lf 118210990497927) (lf 132507057823917)) (node (node (lf 7379454317793297612932) (lf 11274838056) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 12684992653) (lf 16040714383) (lf 1153060609606910172)) (node (node (lf 118207768879251) (lf 138551887888456) (lf 118207768879251) (lf 118207768879251)) (lf 846777897163571364) (lf 1810525) (lf 3244331)) (node (lf 855771900802154638) (lf 1564735) (lf 1062975421309026468) (lf 3162479))) (node (node (node (lf 11074117765) (lf 138548935098396) (lf 11074117765) (lf 11074117765)) (lf 11342766215) (lf 114912455614601) (lf 132507192058031)) (node (node (lf 113810124972175) (lf 117659824472116) (lf 113810124972175) (lf 113810124972175)) (lf 16040452263) (lf 132505178595529) (lf 17248821441)) (node (node (lf 1261025489527685128) (lf 126459138850916) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 12416524441) (lf 16980386013) (lf 3277119)) (node (lf 35736342732817) (lf 12819325087) (lf 62129454243913) (lf 3506553))) (node (node (node (lf 13355901063) (lf 10604183582) (lf 13355901063) (lf 13355901063)) (lf 6789194545579406164104) (lf 1925327) (lf 141303419347153)) (node (node (lf 150634838016019) (lf 12885778496) (lf 150634838016019) (lf 150634838016019)) (lf 106114751783081) (lf 8265082710607389065360) (lf 3547567)) (node (node (lf 102815008792731) (lf 16913358972) (lf 102815008792731) (lf 102815008792731)) (lf 68723839311931) (lf 52232641437727) (lf 3424585)) (node (lf 106113677893785) (lf 9445602264933595545760) (lf 128108608659657) (lf 92368640737296))) (node (node (node (lf 110510650499207) (lf 15033720928) (lf 110510650499207) (lf 110510650499207)) (lf 1532067) (lf 15906611405) (lf 843863)) (node (node (lf 1482905) (lf 1597547) (lf 1482905) (lf 1482905)) (lf 8855234388183685070992) (lf 6376054807) (lf 3440925)) (node (lf 14832378013) (lf 139100906021045) (lf 1153045214430625952) (lf 3277149)) (node (lf 319523) (lf 125907840344261) (lf 1941739) (lf 92369177608216)))) (node (node (node (node (lf 1597587) (lf 105563585773596) (lf 1597587) (lf 1597587)) (lf 125906229502117) (lf 127008023044231) (lf 139104127590605)) (node (node (lf 9887797121270329483268) (lf 123156577386536) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1433647) (lf 62128917192783) (lf 1153060608667254972)) (node (node (lf 118207768879239) (lf 14362173526) (lf 118207768879239) (lf 118207768879239)) (lf 12013854871) (lf 68725987057741) (lf 3178801)) (node (lf 18144022470673) (lf 1432179320012783646) (lf 131407277777095) (lf 3309935))) (node (node (node (lf 1105927) (lf 98966650126366) (lf 1105927) (lf 1105927)) (lf 15503515783) (lf 936859236700815496) (lf 16040911023)) (node (node (lf 44532435656713) (lf 12080472116) (lf 44532435656713) (lf 44532435656713)) (lf 1450033) (lf 132505178595473) (lf 1157563658807279808)) (node (node (lf 1261025489527685128) (lf 15301804132) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 864792845361676440) (lf 139103322218653) (lf 3473729)) (node (lf 53328528744465) (lf 12819226783) (lf 57731273269289) (lf 3375485))) (node (node (node (lf 22541666164743) (lf 12080021539) (lf 22541666164743) (lf 22541666164743)) (lf 8560118009301034123400) (lf 5436448837) (lf 9445818464107209818288)) (node (node (lf 10403111059) (lf 138551351017536) (lf 10403111059) (lf 10403111059)) (lf 132504104607919) (lf 1794259) (lf 3457297)) (node (lf 120407194820755) (lf 68723839311925) (lf 53332690051105) (lf 3162443)) (node (lf 123708011454621) (lf 1597507) (lf 128108608430249) (lf 13087408144))) (node (node (node (lf 84122371432581) (lf 15436374118) (lf 84122371432581) (lf 84122371432581)) (lf 4094042157) (lf 1695823) (lf 16980598971)) (node (node (lf 1482885) (lf 983107) (lf 1482885) (lf 1482885)) (lf 1532083) (lf 14430126278) (lf 3522847)) (node (lf 34636696870935) (lf 139101174472885) (lf 8634112179769926238370) (lf 3408225)) (node (lf 1859747) (lf 15369543813) (lf 1941613) (lf 13087473688)))) (node (node (node (node (lf 2483101701) (lf 117658213859356) (lf 2483101701) (lf 2483101701)) (lf 8412490009117514285188) (lf 1646665) (lf 8855504637150434525356)) (node (node (lf 95118293082253) (lf 15771959336) (lf 95118293082253) (lf 95118293082253)) (lf 7449485359) (lf 62128917192781) (lf 17181917374)) (node (node (lf 14429642899) (lf 138552827412566) (lf 14429642899) (lf 14429642899)) (lf 101167016493206) (lf 12839492372788972978204) (lf 3424565)) (node (lf 35736342749209) (lf 12953575599) (lf 1071984270166999238) (lf 3482023))) (node (node (node (lf 4765048839) (lf 109961766567966) (lf 4765048839) (lf 4765048839)) (lf 57727649128457) (lf 1044949476249731208) (lf 62129722499121)) (node (node (lf 97316511015053) (lf 138550545711156) (lf 97316511015053) (lf 97316511015053)) (lf 35737416605737) (lf 132506252353741) (lf 3252619)) (node (node (lf 12416458905) (lf 131956831289446) (lf 12416458905) (lf 12416458905)) (lf 1414164371881811994) (lf 139103053652125) (lf 3178821)) (node (lf 106113677910173) (lf 1441187619047702560) (lf 66527500738633) (lf 3506557))) (node (node (node (lf 22541666164741) (lf 1597475) (lf 22541666164741) (lf 22541666164741)) (lf 483375) (lf 6241755205) (lf 2056403)) (node (node (lf 1253523) (lf 14362894422) (lf 1253523) (lf 1253523)) (lf 132503030833321) (lf 14698569875) (lf 3293463)) (node (lf 981886983818403986) (lf 68723570810925) (lf 1585320401457348640) (lf 3293515)) (node (lf 123708011454609) (lf 1630403) (lf 132506789159081) (lf 9664552976))) (node (node (node (lf 110511187370117) (lf 16107044899) (lf 110511187370117) (lf 110511187370117)) (lf 7315365933) (lf 6375989319) (lf 68726792364093)) (node (node (lf 47830433718291) (lf 117661166649416) (lf 47830433718291) (lf 47830433718291)) (lf 169328817643556) (lf 118211594469526) (lf 3227943)) (node (lf 86441664369572614550798358) (lf 103915996946589) (lf 1603340847951945796) (lf 3514795)) (node (lf 29139809902597) (lf 56630687899719) (lf 68727060930605) (lf 125354526933016))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x255e37287ab0ef1 0x9c24acc2f10639 0x15ca1cec39d074e 0x1eec3c1495b8d5e) (w 0x1b443b484f28f07 0x257609b86d18dc2 0x1524279495f8a92 0x258e3e1876892c3)) (q (w 0x1ddc4b2c7bb0f71 0x25a62af868112cf 0x1a6a4b5c6650b41 0xcc1fc496d8cbe) (w 0x19d434784e70c16 0x34c0ad496f89ae 0x19cc347415b82d6 0xbe417b815e92e3))) (q (q (w 0x2586081896092e7 0xe961cd83a504e1 0x1a4a4bac1c50281 0x23524bbc6730d52) (w 0x25e6495884f039a 0x1bbe38f87ab0ddd 0x1d624bdc7bb0e65 0xcd4451497d8f6a)) (q (w 0x19cc349497f91aa 0x260e1bb89769303 0x15b24c2c7c30ee9 0x26260e689878d5e) (w 0x1a9c33983810d25 0x1c7e3d5871e9317 0x23524c6c4d509f1 0x26464aa898f8d52)))) (q (q (q (w 0xe8c4c9c62b0d39 0x211c428884d0ce6 0x265e1da8320932b 0x16224ccc3b50639) (w 0x17742c4499b8c16 0x1da64c28768933b 0x10344c2c2310b45 0x1df63bf877c933f)) (q (w 0x268e2b189a18e72 0xeec4d2c97b0e39 0x263448e42fd85fa 0x26a63be8560934f) (w 0x13ea4d5c7770ac1 0xfb427349ad881a 0x26c63398690935f 0x26024d9c40f09f9))) (q (q (w 0x16ac49049b58d4e 0x26e60778814936f 0x1a524ddc2db04e1 0x1a5a4dec50f0bee) (w 0x1b1436f49bf8c16 0x1b3636686f08d8b 0x110c38987730ebd 0x18cc13846df84c2)) (q (w 0x8bc18f46f18be2 0x270e07280189383 0xf4a4e2c40f0031 0x1c524e3c1c50752) (w 0x1a4a38ac2610d92 0x19dc13849c98706 0x27361c783c29397 0x222a4dcc0e91371))))) (q (q (q (q (w 0x9c24e7c329065e 0x1eec38e49d18502 0x221447c801893a7 0x14fc308869691f3) (w 0x275e3bf872293ab 0x1ffa4ecc40f09f5 0x27224edc8070b72 0x624e4c53d0ce6)) (q (w 0x8c42d249dd85f2 0x27861d6827093bf 0x27124f1c9a50789 0x7cc12a49c587be) (w 0x1eac3d449e583e2 0x1e1a4f3c7350f53 0x199c18f47878f86 0x1c4e389826093d3))) (q (q (w 0x15c24f5c52f1369 0x8cc12b49ed838e 0x277418f49ef8bae 0x14324eec2310822) (w 0x620a9c4df02a6 0x5a226fc833107a 0x7d418f48338a36 0xa34329483d83e6)) (q (w 0x1c7e38f87bc93e3 0x27d634289f38602 0x1a124fbc51b06c2 0x27ee18389f98e3e) (w 0xc1a4e1c0f71385 0x80416289e393c6 0x27fe28d868493fb 0x502500c9a50601)))) (q (q (q (w 0x25ec3dc4085810a 0xbfa501c3bf12f7 0x1eac39a4a058e3e 0xfc42c64a078e0a) (w 0xd8428d89fa9413 0x28360d387e89417 0x1de4507c7ab0e9d 0x284e2b184291423)) (q (w 0x1f1250ac6730d35 0xa343104a1780ce 0x9c250cc5890b1a 0x1eac3824a1b8702) (w 0x286a50ec79b0e0b 0x17dc341436f86de 0x1b2c3dc86849437 0x28864b38684943f))) (q (q (w 0x1ee43414a238aca 0x185c2c447b98d96 0xdc41c28270944b 0x1b1e36486c686e3) (w 0x902364c2f70cd1 0x28a62de8a278402 0x1592515c2f704e1 0x280c3424a2d92ce)) (q (w 0xc044d283be9407 0x28c62518564945f 0x194c242861508a5 0x157a519c3df0cb2) (w 0xa1c3284a359442 0x19443118a378cb2 0x28e633d82708ca3 0xf1451dc97b0d05)))))) (q (q (q (q (q (w 0x40c4af4a3d86ae 0x1d4e3bf875292bf 0x4e4375c6cf0dd5 0x1afc35e8004947f) (w 0x1afe37181388d7b 0x194c32c84690c45 0x290e0a7818a9483 0x291648185f91215)) (q (w 0x4ca523c063026d 0x28ac18e4a4981f6 0xc3a525c1f3046a 0x1b3c3844a4d85e2) (w 0x293e11682708e13 0x294625185c90851 0x53c0b94a5380d2 0x1b3e367872482e7))) (q (q (w 0x98252ac4a30845 0xe3c351470f8e1e 0x2966034842694af 0x9c23adc75b0885) (w 0xdb4138436786ce 0x25ec345436d86fe 0x1e763cf879c86ff 0x5442864a5b8ef6)) (q (w 0x15409c4a5d8cf2 0x1c743dd86e294bf 0x1d463cf875094c3 0x27c14a4a638dce) (w 0x299e531813894cb 0x1f3a534c7350785 0x2942535c06900ca 0x1592528c06914ce)))) (q (q (q (w 0x29b609c8a6792ae 0x29be0dc81ad102d 0x1ae635d86b90009 0x1c1a35dc14d0315) (w 0x29c637387078f3e 0x1a72539c1ad0abd 0x17d451c4a758746 0x287e50f87329473)) (q (w 0x257a53bc6790d45 0x1eac372495f8342 0x4cc53cc7350dcb 0x29f6339869c94f7) (w 0x4e453fca610605 0x1b2c38e83009503 0x163238ec7770d97 0x1a409b4a8387ee))) (q (q (w 0x2a1e1da86a2950b 0x2a2610085c30485 0xc02545c38f145d 0x4cc4ebc6e913ae) (w 0x13cc3b48562951b 0x298e53181368ed3 0x19a2547c9f7103d 0x2232548c4d905f2)) (q (w 0x28fc3c04a938462 0x2a5e3918300952b 0x133254cc9a10ac9 0x2a6e06480c108d6) (w 0x1544221897d0ee1 0x2ce15680b292fb 0xf1254ec2c90781 0xdcc1b34a9f8586))))) (q (q (q (q (w 0xe24133838c86cf 0xe363de86828713 0x2a862c6846d0b15 0xf12551ca1d0489) (w 0x29ec1e24aa586ae 0xd740d583c494f7 0x1cf43928302954f 0x196423486528e4b)) (q (w 0x91453881389553 0x912555c0690b92 0x2abe2e48aad80d2 0xf3c1ea82e10739) (w 0x2ace25384289563 0x1b7a55ac0ad0191 0x168a0a3c1470292 0x18dc13841498aea))) (q (q (w 0xaac14182ee956f 0x13da155c3d3079e 0x137427d4ab989b6 0x135427d4abb823e) (w 0x2afe08f88f8957b 0x1f62560c3a30d3d 0x9c23ecc06900c6 0x1d02561c36906f2)) (q (w 0x2b163b287418f6a 0x99c179821f061d 0x13c028831e843f 0x270e1ef89c2958f) (w 0x1e6a564c5750b41 0xe7c5614acb8f56 0x1e12566c3d307aa 0x12cc2b847858f56)))) (q (q (q (w 0x2b3e29a85728f57 0x169a568c5f90d05 0x3ec18f4ad387f6 0x2b2c3a74ad5844a) (w 0x2b2e15383d28e9f 0xe641cf82e304e1 0xc6a56bc3cf07aa 0x1abc5604ad98746)) (q (w 0x172c2da890495b7 0x2b7e305869095bb 0x15ca154c2a913a1 0x1b1c00249d188d2) (w 0x5a404981468d8f 0x168a049c19702ce 0x163a570c5750b9a 0x19c2154ae3850e))) (q (q (w 0xe7c565831a95cb 0x171c2e089349597 0x2ba611b831e95cf 0x322575c0ad031d) (w 0xecc4f04aed8152 0x1a74157831a93c3 0x10a2577c6730766 0x1894351474f8e9e)) (q (w 0x2bce2fc8a3a95e3 0x191a39dc73d0e75 0x27844ac4af5894e 0x2be61d1895895ef) (w 0x2bee1788aef06dd 0x9c257eca390d39 0xe2a57fc37b06d6 0x1a721c5c26304da))))))) (q (q (q (q (q (q (w 0x15d42cf4b018cc2 0x1bde39e86f69607 0x28e2582c9e70785 0x2c1e350869f0c66) (w 0x2c262e585c71215 0x2c2e17881131331 0x1a7a586c65d0b1d 0x2c3e51c8271075e)) (q (w 0x1072059c0490165 0x17c431d441d87be 0x106e1ef841a8c77 0x10622bbc3e30aed) (w 0xf741fc441987be 0x8e60f9823887f3 0x188230fc5ef0c3d 0x17bc31146218bde))) (q (q (w 0x8760f8821c8c47 0x88a110c1f10441 0xc9457c422383e2 0x2c2e1948b0a95f3) (w 0x1822154c1f10551 0x17ac30346098bd6 0x18162f586048c0f 0xfaa114c1ef0451)) (q (w 0xf6c20243eb87b2 0x100e1ed8402880b 0xfa2103c1ed040d 0x17b431443e987b2) (w 0x8260f682088c53 0x26ca105c1ed0415 0x1d44f74b118246 0x9a61348a3293df)))) (q (q (q (w 0x25ba10fc26f043d 0xf7c4ee426f88a2 0x1b0e361800492df 0x33a002c6c10009) (w 0x1c2c13040cf8db6 0x1b6e38682608d83 0xcfa130c71104c1 0x1d5c221433f8e4e)) (q (w 0x1c363ac84428e17 0x110a388c75d0885 0x1d8422147278ebe 0x141e3b585068887) (w 0x141a37ac7c30de9 0x1eec19f45078f86 0x1b5e3cf86d6867f 0x33a374c77f0dd1))) (q (q (w 0x1cf437940cf8efe 0x1b6639e86d88de7 0x1e3a37ec7b30df9 0x1ecc360473d8f66) (w 0x1c2e3d9870a8d83 0x1caa36ac7b50da9 0x1ed43c5472b8f6a 0x1b6e3da86da8eaf)) (q (w 0x1bfa386c7b50e19 0x1e8c3a146ff8f46 0x1d1e3d187468e87 0x982002c7950009) (w 0x1e5438842618f2a 0x1b4e3b986d28e23 0x1d223a2c7730e89 0x1dcc3b347498ee6))))) (q (q (q (q (w 0x1b0e3b986c28eb3 0x1c02393c7730e4d 0x23c400c47018e62 0x112e22580188e63) (w 0x621f0c3e10031 0x217c00c43dd87ba 0x1d7e47780188ebb 0x621ebc3d70031)) (q (w 0xf8c00c43df87be 0x111e223801887c7 0x62228c4510031 0x239c00c47619122) (w 0x1dae46d80188ecf 0x623b9c8c30031 0x23d400c477f91fa 0x1e3e46f80188f17))) (q (q (w 0x623cac8eb0031 0x238c00c479f8fee 0x1ece45580188f47 0x623dac7d70031) (w 0x5c22940199036 0x1eee4318452802f 0x114a006c00d08a5 0x21f43dd40138026)) (q (w 0x1cc643e873088a7 0x1d722bbc1f70aed 0x21ec3af475d83d6 0xf5e43083d68ebf) (w 0x1d821f1c1f707c5 0x21cc3b3476190aa 0x1dae433876a8ecf 0x1dfa3b9c85d0ee5)))) (q (q (q (w 0x22043c5477f9112 0x1e3e435878e8f17 0x1e7a3cac8770f29 0x21bc3d1479f8fda) (w 0x1ece42c87b28f47 0x623dac7cd0f69 0x292c19040199022 0x9be224826e8f77)) (q (w 0xbfa3e1c2010605 0x170448147cd8402 0xfc421f47d78b96 0x1f323fbc4c50bb2) (w 0x5c47c481b93a6 0x217e4a5800d0026 0x23e2431c7830b01 0x1a0a43ec115021a))) (q (q (w 0x224610085f9140a 0x187c455c2910d25 0x95414082229187 0x236e11985d713de) (w 0xefa46fc9e10639 0x3b43b048e393ce 0x17e457a48e781be 0x118436f48eb8592)) (q (w 0x16042c185eb04f2 0x153c2a6872688c3 0x16e42e289028a9b 0x24e42dc89528a9f) (w 0x16ac2dc893e91df 0xd5c1ae881491e3 0x230e461868e91eb 0x230a47ec4b30ad1)))))) (q (q (q (q (q (w 0x25c433984e708da 0x16fc45949dd8a5e 0x16fc48749ef915a 0xeb41544a059272) (w 0x25ac12b82550636 0x28ce118862b0baa 0x292e31585d512d5 0x1e6457ac96515a1)) (q (w 0x2c5611885a09627 0x176c2ba8b178c56 0x91c50e86469633 0x287616380630952) (w 0x28c258dc3a707a5 0x3ec27d4b1d8372 0x2c86018830e963f 0x87e138821f05e6))) (q (q (w 0xbce1628af30789 0x272a591c4a30855 0x272e34b8693050e 0x902592c6730d3d) (w 0x293418d81f9044a 0xb541384b2785e2 0x127c2214b2985c2 0x198434a4b2b892e)) (q (w 0x15944de8646965b 0x2cbe2a2855e937b 0x1cb41b283970a26 0x1b0436d8b2b0e52) (w 0x1a6a1b2c3390e2a 0x26c42fb86430c4a 0xb141e247298ce6 0x17ac2f686429663)))) (q (q (q (w 0x7bc0f682409667 0x2cde37587a0966b 0x22144a58b290fc5 0x42400286dc9673) (w 0x2c9e1928b268dbb 0x1826393878d0c11 0x1e3609283a10639 0x1eb259dc2f1064a)) (q (w 0x110a59ec6710e0e 0xe844204b3f8906 0x2d060c981a10796 0x2d0e2e385bd126d) (w 0x9061208ad50265 0x23942bf85f71361 0x3f40994ad587b2 0x2d1e1928a4c968b))) (q (q (w 0x2d26348846f0c3d 0x63a5a5c6770d25 0x1b9409c4b4d8152 0x2d4605483dc969f) (w 0x20325a9c0f51045 0x3d440f4b5581ea 0x1aa41d48b2496af 0x2d660d681a116aa)) (q (w 0x2d645adc0f514dd 0x276607d89d896b3 0x15fc2c0820307d1 0x29340fc824096bb) (w 0x1e7435487288483 0x1ca65a186710f5a 0x19a42bb840d09ed 0x128c40e882905e2))))) (q (q (q (q (w 0x1ebc3be8673137a 0x3d433887ad0f3a 0x3dc3b94b5f89aa 0x2c464628b1101ca) (w 0x19a427f859b0aed 0x1a8c2f882f1024a 0x1cec58883c3071e 0x13ea588c4d50f62)) (q (w 0x15dc2068b619492 0x234446282f10cd2 0x103421b4b6389aa 0x1a5433484e50aee) (w 0x20fc02a85f705e2 0xe4c12286431096 0xbec1b282a1054a 0x13545998b350cfa))) (q (q (w 0xf0c4de84a30922 0x2c445b183c506b2 0x1c24375873b16be 0x26f425187290f62) (w 0x1e743d7877d0ce6 0x2d0c5ac86710f5a 0x2c4609284f88e53 0x27641eb4b5f89aa)) (q (w 0x236407280f70266 0x135439483db14a6 0x1d4c3d886eb16b2 0x1ca65a186710f5e) (w 0x1c243758b590481 0x2d0c17886710f62 0x2d9620584368483 0x149c272878f0026)))) (q (q (q (w 0x1a5407280f70a72 0x91432180550bee 0x2d9e48c82a1054a 0xd9413f827b0b01) (w 0x124425188ff16ce 0xf0c1e28673137a 0x244c1208325118e 0x2cd4599872911ba)) (q (w 0x1c243c1877d0f3a 0x1e9c3d787ad0e76 0xbec5ac86710f62 0x20b2120c67d1686) (w 0xd960d6827b81ea 0x217a394c40709ed 0x26c4349846f0a4e 0x14e44d74b598ce6))) (q (q (w 0x34c07b89c496cf 0x217c293850d09ee 0x1354442872916ce 0x1e6c4de4b698ce6) (w 0x1a42518b4f0ef2 0x2d0c3398b69121a 0x906120891d06ca 0x3400980170ee5)) (q (w 0x91c2be86468f37 0x26f603484a30856 0x26f45b1c67316c5 0x1e741e288cb118e) (w 0x1cec37587090ea6 0x19c43d887af0f5a 0xe0c53783491686 0x24325b5c24106ee)))))))) (q (q (q (q (q (q (q (w 0x24dc5a189bd16d2 0x1cdc3828a0f0f3a 0x247446a83c50e6a 0xddc1c18a6f16d6) (w 0x32a120c2410692 0xf425b5c09900f6 0x1bc5764b6d8d52 0x2dbe1d483d095db)) (q (w 0xc725b8c3250795 0x2cec5374b73864a 0x2dde59d88ca96eb 0x2dc25a0c3251681) (w 0x127c2b24b798742 0x2db61d18b6c96f7 0x2df602b8101026d 0x2dfe0f6858110e1))) (q (q (w 0x2d525c0c4830c81 0x6b40d08b5b16f2 0x2de612082b70326 0x20e25c1c2b716d9) (w 0x1a409c4b85824a 0x20742068824970f 0x2e1c1628b629713 0x2d0c33887b10dd6)) (q (w 0x231a5c1cb8316c7 0xb1415b8b8316da 0x1f225b6cb790482 0x2b025c1c1d3037e) (w 0x2d8c5c5c6730d52 0x1d6c3a18b5c971b 0x125c24f85450e87 0x17dc2b2855f0946)))) (q (q (q (w 0x1aa44bb89b10a1e 0x231c3ed81c91082 0x2e3446e89171226 0xb141638b7916da) (w 0x1df43d387830482 0x2db65a186710f5e 0xe0c4638a6f16c5 0x9041628b6d06ee)) (q (w 0x10c013808e8707 0x122c24784ff018a 0x187c1498a15090e 0x25dc4d88b590a72) (w 0xddc26a899116d2 0xe0c48e88d50fc6 0x90415b82c7058a 0x18f411d812b0cfa))) (q (q (w 0x23ec2fc857e811f 0x2032120c3d911ca 0xe0e0d681a116ea 0x23962f586831299) (w 0x21425acc3a30795 0xb1446b81a11676 0x2da6335894296c7 0x2e1c4878b61081a)) (q (w 0x19c43d886eb16c6 0xe0a5b0c4d51686 0x120c3a14b6381ea 0x1e0c2b186410bda) (w 0x17e43d6879d0f4e 0x1df43d886eb170e 0x1d0a5b6c6710f5e 0x209a5bac4970bf2))))) (q (q (q (q (w 0x209e1208b7501ea 0x2db25bac0f5102d 0x146c2888517104e 0x9045b085f90d02) (w 0x2e1c3d389650f06 0x19c43d886eb16c6 0x2ddc42248279686 0x2dde1628b6d8342)) (q (w 0x18fe340863f0ac9 0x18fc5a9c51b16a5 0x25945b0882716ee 0x19c43d387af0efa) (w 0x20ba31fcb43011e 0x1dfa413c1ad01ea 0x39407b813313b2 0x24e44de890f104e))) (q (q (w 0x1d4c3d887090dd6 0x19c43d6879d0f5e 0x14443a1482789aa 0x191c24b849f0d02) (w 0x25943c185f9137a 0x1c243d787530f4e 0x1eb43ce8b330f62 0x6e45b647438ce2)) (q (w 0x1541f9843e937b 0x103409b87670bc6 0x13dc07d811f024e 0x159424884d509f2) (w 0x2e1c481863d0476 0x1df43d886eb137a 0x18fc41387430f5e 0x19c43d387830482)))) (q (q (q (w 0x1d0c5a98b43011e 0x1e0c120863f104e 0x2d0c04786710f4e 0x1d0e28d8b568c7f) (w 0x247c48985f90d02 0x19c43d389650c7e 0x23e231fc08f1686 0x4d2413cb6b15da)) (q (w 0xfec27f89bd81f6 0xd924ecc06914a6 0x29244d343658c7e 0x17e434087c10dd6) (w 0x18fc0478955126e 0x146c13d436586ca 0x23c31f895506ca 0x47409188f8811f))) (q (q (w 0xd960938abe84f7 0x2c9231fc6a91361 0x269e31f8613073a 0x15c09b803d0485) (w 0x2c9201ec7090dd6 0x1d5c38c4a49876a 0x181a38cc2cd0c0e 0x2afe2f5870b0f12)) (q (w 0x1c5a576c6ad16dd 0x1d8a5a9c2cd0d82 0x2d725b0c4ab0e16 0x2d7625587650e82) (w 0x2d74303c2790c0d 0x11e425587650eae 0x2d763d38783083e 0x2d7422b845b0afd)))))) (q (q (q (q (q (w 0x2d7633887a70f06 0x26325b6c6a51429 0x2dde09b8b6f81f6 0x23c5ae8b7980c6) (w 0x157c2b287b10dd6 0x19c43d7877d16c6 0x19a4315857696bb 0x19cc3528a1505e2)) (q (w 0x242c4848b8d89aa 0x234c4688b8c971f 0x17c4157836e971b 0x19cc3514b9183e6) (w 0x23c5c38b8e9727 0x2d7433887b10dd6 0xdcc5834b5d96c6 0x1ab419283a3079a))) (q (q (w 0x49c08f877e971f 0x2d744c680f7172b 0xe8c1ba8b7096bb 0x2dac054877296e3) (w 0xed4070818f0992 0x231441c87d3024a 0x64c1c18b7111a6 0x2dae0db81a10372)) (q (w 0x13545cbc12509fd 0x1a4214883907f6 0x64c1c18b6b16e2 0x1a025b5c1a10372) (w 0x15645b54b718bd6 0x19c43d78753056e 0x7bc0f682428ab3 0x9de13b868a96d7)))) (q (q (q (w 0xd3c3424b998c06 0x2e765c384aa9737 0x1c6c3ac86810c02 0x2e643d886eb059a) (w 0x159423c87a712ca 0x2e7e33887af0efa 0x2dde3d886eb16ed 0x1cac04b816506c5)) (q (w 0x17c25587650daa 0x1a142828b7700d2 0x1ec437982fb12fa 0x19c43d3896516e2) (w 0x724576409788f2 0x23043ea883b06ce 0x25c43088ed11e6 0x40410186bc812f))) (q (q (w 0x1a409b824301fa 0x1c2c3ad87630956 0x17dc315865682cb 0x16542bf86ad11d2) (w 0xf6c1ec88f31182 0x1e943c387a70f06 0x25c2a281648407 0x2dc43d887090dd6)) (q (w 0x80c23c87a712ca 0x1ebc3be85650922 0x180434040978ce2 0xa7c14c809682cb) (w 0xadc5cf829704be 0x25942ac81651732 0x1c6a04bc6710f4e 0xb3403483e90e8a))))) (q (q (q (q (w 0x7b412e8b6b0b06 0x1ec438480970006 0x1e0c4b281651732 0x2e7204bc6710f4e) (w 0x1ec437587130eb2 0x15940b2847916e2 0x25945cd87af0efa 0x12aa101c6710f4e)) (q (w 0x160c03483e9158a 0x80c00181ed16d6 0x1ec438480970572 0x15940b284791732) (w 0x25943d7877d0ab2 0xe33887a70f06 0xa04bc1bf15d9 0x1bac047855916f2))) (q (q (w 0xe3388b5d0f62 0x1df40018b630abd 0x2652001c6710f5e 0x292441c41659676) (w 0x269a0b2c16511ae 0x221c43f885b06ee 0x4e212ec1eb10f2 0x2e3446b429f80be)) (q (w 0xddc1ba882e86c7 0x254c4448b8e8a0b 0x165637587b08ab3 0x2d5236ac3b50d3d) (w 0x141628283d10752 0x141446b89c914dd 0x1962282c1ad0326 0x52c0c0471b8c56)))) (q (q (q (w 0x1cae03482428297 0x23ec460837715a9 0x984397839486ef 0x5f60c1817d067a) (w 0x2afa1cac3a30799 0x11842c0825b08c6 0x117c231858484b7 0x23cc35988c088c3)) (q (w 0x9e438c474591f6 0x49419288388e33 0x1d6617883230636 0x1d8e4a68983119d) (w 0x1e1e35286a911a5 0x4dc07d8af906c5 0x19c43d886eb047a 0x2d1436343638aae))) (q (q (w 0x1e96280897d0886 0x5943c3855911ad 0x18c38c85808ab3 0x1ec42ab86eb0272) (w 0x1e9c3c1836308c2 0x19ac2ac47d58ce2 0x90c02f87a50a96 0xf423087d50532)) (q (w 0x143c3b182b706c6 0x1ec438486eb0aae 0xd8e33887a70f06 0x976443878704b9) (w 0x9741b1874506ed 0x97633887a70f06 0x1e1c4a986ad11ad 0xadc0d0850486c7))))))) (q (q (q (q (q (q (w 0x5921bbc08f06c6 0xc2c57d416586c6 0x217446886730d26 0xd8e1b18af911ae) (w 0x60e14d829d0305 0x19c2282c4630afd 0x1d1609b85598b2a 0x1e1e287836301f6)) (q (w 0x250c3d2c62b0d41 0x8f43c347d592a6 0x29c11482428f0f 0x5f438c86fd00c6) (w 0x9e430381830f12 0x1184335858102ca 0x1b9c3c186f50e0e 0x143c3b186e30dc2))) (q (q (w 0x2be45ba40a78266 0x29c07d836282cb 0xddc12e87870a1e 0x216a053c08f0006) (w 0x143c05388871306 0x132432a40a78006 0x250c487862b0ba6 0x167a0bec9530fca)) (q (w 0x18ac2e98183881a 0x1a945af884c84bb 0x1f541da885086c7 0xefc19d818086ef) (w 0x2df435e870f0722 0x1bac11e81388303 0x29c0dc86710f62 0x96e280825a8677)))) (q (q (q (w 0x1d5c1f486070b09 0x12ae25587650e82 0x19c43d886eb0265 0x158c23084aa8c0f) (w 0x132421c425b84b6 0x12ae2fb858088c3 0x5f615b836302fa 0x1a4c1c78349077d)) (q (w 0x5f41bb8673164a 0x1cec287854b0cd6 0x19c43d387830f62 0x6060c086dc86c7) (w 0xe3c53e8b910645 0x19cc3498349077e 0x3f4178817d06ee 0x158c23e866b0302))) (q (q (w 0x1a412d844106c6 0x1cec15f850f0272 0x1ebc3be86f70dd6 0x1e9c3c187b1007a) (w 0xae430380fb0ce2 0xcec14f81b90586 0x1bac0dc8003011e 0x29e05386710f62)) (q (w 0x1a9433985f70d1d 0x221c43f8b7f02fb 0x23cc0be857e8303 0x60405383d911f6) (w 0x23c33887a70f06 0x10a2053c0030a1e 0x180c2c2417d80d2 0x1c5c39f82cd07d2))))) (q (q (q (q (w 0x96e2f585808303 0x203a166c0f51031 0xbc45b9433b81ea 0x4dc07d816486c7) (w 0x19c43d886eb16c6 0x4e20b2c23d0a36 0x1bac11e81650372 0xf720b2c6710f62)) (q (w 0xe441df423d806a 0x2dbc0994377869e 0x1ec40dc83e98dd6 0x2cec5aa44418ce2) (w 0xa6c14e814a88fb 0x110c0c0854b04be 0x1436386b90dda 0x1a45ba847d01fa))) (q (q (w 0xa7c12d833b0272 0x52e0318138800b 0x2d8c01e8133000a 0x10aa002c6f70dd6) (w 0x1104002403d894a 0x1e9c3c182cd02ca 0x144428d86710f62 0x23c00180a70a2e)) (q (w 0x47c07b87668007 0xe001898d024e 0x1ada002c27904ed 0x29e34f86a30c56) (w 0x59633883e90f61 0x181a0c0c4d51359 0x29c4123425b81f6 0x1d4c3d7425f8272)))) (q (q (q (w 0xa762ac813884ef 0x18ac2d242cd80d2 0x3240728b508677 0xbb426a80f709ce) (w 0x207440887c70992 0x621f4c0f51056 0x1f1c03d806f01ca 0x2d541f480f5103a)) (q (w 0x8f60f8823c87d3 0xf14220c9e70ce1 0x1566092832288fb 0x2dd2301c8d10f35) (w 0xe8c3ac43e987d2 0x91411281a10372 0x1a433887b10e12 0x6e40d081b707d2))) (q (q (w 0x5945ad8193035a 0x11f21f4c08f0006 0xe4c1e146ed86ba 0x1bf60fc85828def) (w 0x15fa38cc069147d 0x18c450a47418bd6 0x1d6630989b08eaf 0x5b40c547638702)) (q (w 0x64c41c8125076a 0xfa40dc8a6f0342 0xdd4593416d82ca 0x1ec438483830746) (w 0xc0b681650ce2 0x5b635289808007 0xf421c1c01707bd 0xea40df8b0705c6)))))) (q (q (q (q (q (w 0x135427b43e98d5a 0x1a8c18c84fe8ecb 0x1e6e20687648f0f 0x17043eb85b5125e) (w 0x19ac48a40038006 0x1f9631585a08fab 0x18cc1df838f14f9 0x5b4352836f0692)) (q (w 0x21ac48c8743123e 0x231c33887b10e76 0x18cc1b747438b82 0x20460b686a5142a) (w 0xb0c15c82bf0405 0x19c43d7877d0abe 0x1bb45ab42038b82 0x204448f82038406))) (q (q (w 0x21ac48c891b0e86 0x1bb62e088c710d2 0x1d0e15c82bf0e25 0x204631782350b41) (w 0xc489808f0dd9 0x231c43482028ddb 0x278459242038b82 0x1d8c352886b1232)) (q (w 0x246c101891f0d4a 0x244c376850f011e 0xb8c58342038006 0x1bb635683a3171e) (w 0x1e3a41dc91b10d6 0x246400b800d0026 0x260e1ce8b0691db 0xc047883b0405)))) (q (q (q (w 0xdd41768b408407 0x6dc40f88c70fb6 0x246c10181ad0372 0x10aa001c08f0006) (w 0x1cd2047c5631422 0x209a101c3c5169e 0x1cbc1cb4827837a 0x13fc331859e8e5f)) (q (w 0x20ee2e9840d0c56 0x24744c680f706c9 0x281c12240038006 0x197435149958786) (w 0x20ec2cf8319134f 0x20ee206862b0676 0x13ea4e4c36509f1 0x10da508c40f024e))) (q (q (w 0x2a542b14abf87da 0x87e1b7821e958b 0x2b563728735077d 0x2bf24c1c6ad1305) (w 0x1ab417182d7073a 0x2bf629c885e95db 0x91a41dc5d31075 0x9c21b4b278e0e)) (q (w 0x2d06316885e9677 0x2d162e9840d0879 0x2d3e25784bb10bd 0x16825a8c51b1469) (w 0x2c1a5aac69b0cba 0xd745014b57876e 0x28ec1df4a038a36 0x1546280855096b7))))) (q (q (q (q (w 0x2c7a5aeca070775 0x4944cc4b1f87f6 0x29c6538813696c7 0x122c3514b6b848a) (w 0x2dd624284cc96e7 0x157a250c4a10ac9 0xb5c1384b798a36 0x17d434d4b7d85c6)) (q (w 0x255c2b14b7f8be2 0x2e3e20b84fa971b 0x2e4607a80f70031 0xe0e203840f0705) (w 0x251c00b80130f15 0x191c52d85609733 0x17fc1bf83c4973b 0x3945c8437f86b6))) (q (q (w 0x29a63728a688bff 0xf7a2bbc5f30aed 0x2e4607b840f01ca 0x13f25cfc2b10c75) (w 0x13741f04ba1824e 0x194631886509747 0x2e96308853912e1 0xf25d3c0a90181)) (q (w 0x11fc2b1403d80ca 0x15fa5d4c4930846 0x158a5d5c3e70c02 0x8ac18d4bad8a96) (w 0x1034118833a975f 0x175458b4bb18bbe 0x2ece1ab8682962f 0x2925dac77d0f5d)))) (q (q (q (w 0x9606380c9004a 0x2925dbc4ad0ae1 0xa14016847102e2 0x2c6a016c0c30192) (w 0x2b5c1b58aff16fa 0xa163c2857e82e3 0x196a2bfc62b15d9 0x259c2b047858c1a)) (q (w 0x2b5e08c84f892cf 0x2282576cbb50ac5 0x29f25dcc8990b72 0x1acc0b84bbb8d52) (w 0x2ef603983e082e3 0x2efe44985b31135 0x1a2a4e3c6ad138d 0x17144504a2d945a))) (q (q (w 0x69c2a485629783 0x2f162ba858a9787 0x2b62279c3ff09e5 0x2f1e11a86371602) (w 0x25da5e4c2250641 0xf325e5c37d0a7a 0x13542734bcd850e 0x2f461f884e6979f)) (q (w 0xf125e9c4c50cb5 0x15c2002c35b000a 0x15d43344bd5898a 0x2f661ab889097af) (w 0x15925edc03309cd 0x6e40994bdd835a 0x2f8631986a097bf 0x23725f1c4c50ad1))))))))) (q (q (q (q (q (q (q (q (w 0x171452a4be58cda 0x15ba5f3c3d907b6 0x10242cf4be98996 0x18ac34d4beb8c6a) (w 0x2fbe13b842697db 0x109a5f8c6310d41 0xf661ec83db0b96 0x169a5f9c28d0439)) (q (w 0x9dc3384bf58c6a 0x1a42e583d917ef 0x2fe633588e887b3 0x1a425fdc53d0d29) (w 0x18643398bfd86f6 0xc04377816697ff 0x300638182468ddf 0xf0a601c41309ed))) (q (q (w 0x14c42b64c058586 0x30260e58570980f 0x302e27b804f09f1 0x302a606c46d0c3d) (w 0xbac1294c0f89aa 0x48c27f4c1180aa 0x305602684fa9827 0x1a7a60bc065026d)) (q (w 0x16225cfc69b173e 0x17145fb4c1987e2 0xd541804be797ce 0x306e26a8b6697ef) (w 0x10ea60ec4af087d 0x197c6054c1f8822 0x308e0d583be9843 0x1632612c5310add)))) (q (q (q (w 0x19e42864c278aea 0x30ae24386a09853 0x15c2616cc0b07bd 0x129c3224c2f83ba) (w 0x136c6054c318592 0x30d650787349867 0x32a61bc2c50c89 0x196261cc4c30142)) (q (w 0xfc421a4c3b895e 0x30f620384af0bb2 0x10f22f2c23b0bc9 0x6cc1df4c3f8812) (w 0x310e2a4855e9883 0x2f3a622c41b09ed 0x4644c64bcf87e2 0x16345f98588988f))) (q (q (w 0x131421f4bf38cc6 0x2f966238be49893 0x952625c5311369 0x1cc0a04c4d8462) (w 0x2f965f288f6989f 0x26fa628c9cd0645 0x1e9c33849bf8d62 0x31561d1832098a7)) (q (w 0x25c262bc52f09cd 0xc7a62cc52f0d4e 0x206c6294c5b8462 0xd744dc4c5d8b82) (w 0xd5c1804c5f86ae 0x2f365e689b098c3 0x87237fc6ff0451 0xed41914c638516))))) (q (q (q (q (w 0x2f941ec87f498cb 0x175c040825487b3 0x31a61ab83be98cf 0x1942635c07b086d) (w 0x194635584450966 0x13f427c84171745 0x26ee16789ba9747 0x10fc24580470839)) (q (w 0x14042214c6d886a 0xd410e4c6f88c6 0x31c62c48289006b 0x2832639c5751309) (w 0x17143384a0d8372 0x4c00b879e98eb 0x57a63bc805001a 0x12e400943438686))) (q (q (w 0x171449f4c79895a 0x278453e4c7b8b66 0xa441a0827098fb 0x2e6263fc6930d1e) (w 0x4ca5ccc947001a 0x9c1274c81832a 0x622642c0311907 0xd844ff43438686)) (q (w 0x12940d28562990f 0x83c16e82529913 0x10340a44c8b80f2 0x2c2457385b5127e) (w 0x186c2c74c8d8b52 0x31ce2e88c72991f 0x18ea4d7c52d135d 0x2b2a648c2b3091e)))) (q (q (q (w 0xd7451a4acb8cc2 0x3443ae4c938a36 0x434075875c992b 0x2b540994c97822a) (w 0x2ebe1cf8bae95ab 0x1caa64cc11909f5 0x2702395c1ed03de 0x3943ae49c1824e)) (q (w 0xc9c17889c11937 0x270433688689383 0x66456a49c19106 0xe3c42d883106ba) (w 0xc6c56c80fb0242 0x19ac43a4831863e 0x203c4188237193b 0xbc407780f50fd6))) (q (q (w 0x2aea418cc9b1106 0x2cf43954b919722 0x2e44508875c9937 0x21a464d84d510ca) (w 0x20c419487eb0cda 0x16a40f589c110a6 0x19b444148319106 0x20c607b88309723)) (q (w 0x325264fc5d31939 0x175464e4c959642 0x3dc4e04ca19106 0x8bc08a831e9383) (w 0xbc406e80eb0eba 0x2b7c10f4ca3864e 0x1a9457d8aef0ec6 0x19cc178887903d6)))))) (q (q (q (q (q (w 0x85c11b85e2843f 0x1d7408a8af7063e 0x7ac590830f01ba 0xca410f82f110f2) (w 0x2bda3aec831110e 0xca43ae8381192e 0x221c43c81eb0fd6 0x216a3aec9c11062)) (q (w 0x1c2459a82c51716 0x87c43f86710f62 0x214c41888870b52 0xa3b1c8831382) (w 0x21fc2ec8aef8cda 0x1cac59a8865058a 0x216c33887b10e12 0x214c2d48763064a))) (q (q (w 0x1d76441875d1382 0x1d8e4188b8b110d 0x8ec418821f110d 0xb1459e8b34843f) (w 0x16a4441821f10fe 0x220a10fc76310b6 0x2cf62d48af78ce2 0xb144328c9f10fd)) (q (w 0x1ec43848b350e56 0x87c19487eb167a 0x1d8c42d85a91106 0xc3c3538afa843f) (w 0xbc443c81eb0426 0x1d744368831110e 0x6ac099430f864e 0x3d407d880f0ebb)))) (q (q (q (w 0x107c2f08231063e 0x1ec4375832705e2 0xc3c3b1885b1942 0xc3e10f8853167a) (w 0xc3c43285d71939 0xc3e10f88531106 0x214c1878ca30fd5 0x35c094421f843e)) (q (w 0x6641df40d7845e 0x178611a8ac8861f 0xbc411a83b30635 0x21c23b1c883193a) (w 0x13242f086550956 0x219443f87cb0c5e 0x1cac15b82c50586 0x1e9c3848783166a))) (q (q (w 0x18be33881ed0f62 0x2194438840d15c1 0x171c2e585c1191a 0x87c44182350c5e) (w 0xc9442d89c110a6 0x21a43b183290fd6 0x21d43358882846b 0x21a211acb91046a)) (q (w 0x21c42ba866d04ba 0x21942da88750b82 0x214c2e3887f0b96 0x972317c8831382) (w 0x49c64a472b8aea 0x1d8e138839906c6 0x21fc2648b451939 0x203e441885b058a))))) (q (q (q (q (w 0xd9c5a382170ec5 0x21e40f5880f064a 0x8d44e0885305e2 0x8d6263843e83d7) (w 0xc2c1886d07ca 0x2e4443481eb10e2 0x326c03188650f96 0x90c02a80ef0fd6)) (q (w 0x1e9c3848783166a 0x7b40f786710f62 0x2704429821f1106 0x18ac53e41eb8c5e) (w 0x17dc1a4869483df 0x1594323847d0a1e 0x87e16484a90376 0x166e334859b09fd))) (q (q (w 0x13f2317c5750305 0x197c27f476387f6 0x12942b247cb8d46 0x1ab43158a408fd7) (w 0x20c60d48138901f 0x216e2d0848b0831 0x684621486d930a 0x221e3188c3a90f3)) (q (w 0x2bfa4e0c2f70635 0xb4455a4ac98c66 0x187e143861e956b 0x2fb24cfc575133d) (w 0x18dc2f04ae18ce6 0x2cd630986968bc3 0x2bda59ecb1910e1 0x15c257bc9d30f4e)))) (q (q (q (w 0x21fa5a2c1db0996 0x17142df8875167a 0x2cf644186710cd6 0x21a459e879b10c9) (w 0x1c943d84b3d9722 0x215c0f68b3d0e4b 0x2cf64418c9d03d6 0x219443f872b10e1)) (q (w 0x21a42e585c70b82 0x21d459e88531722 0xc0c57b88830cd6 0x7ae0f5885703da) (w 0x2ffa0f6cbe50fe9 0x1a940f7472b8d52 0x1fd635588fc83df 0x267a429c5eb18dd))) (q (q (w 0x149c13748578ba2 0x21962dd88ea84df 0x236a227c44f0ca1 0x1a9c4ee4651800e) (w 0x18262f5860890d3 0xdfa438c1b31405 0x1d4328437f8582 0x21d61d98bc68ca3)) (q (w 0x21fe45180870fc5 0x220e451807511f1 0x1fe246dcadd177d 0xc0a3ecc7d9142e) (w 0x1a9c50a48eb840a 0x267e3558be891fb 0x277625185f91459 0x19b4501c66f1281))))))) (q (q (q (q (q (q (w 0x2b763398668942f 0x2bde30983810d2d 0x2cf6038822f04a9 0x242a5c8c2a30c51) (w 0x153e2a789350b7e 0x1a8a5a8c19b16a1 0x19b44954bbf8c6e 0x2f963368910978f)) (q (w 0x2fa63e481b11019 0x2fa40cd81a50f8d 0x169c2f88ab6834b 0x2b3e25f8ace956f) (w 0x2fa61d0832b0641 0xa8e14c82a30c89 0x2b625ffc3a90d3d 0x182261dc32b0462))) (q (q (w 0x1826320864504f2 0x31be021804709f9 0x31aa646c40d1571 0x1a9c5244c6b87e6) (w 0x40c0cf8136992b 0x158c22c855e992f 0x51e0f581469937 0x1ae2049c1eb0125)) (q (w 0x7ac36346b983d6 0x1af60f586bc8d8f 0x1c4a361c1eb0d85 0x7ac38a471383d6) (w 0x1c3e0f5870e8e2b 0x1b6a360c1eb0d81 0x7ac13046db83d6 0x1b760f586dc84c3)))) (q (q (q (w 0x1d0a36fc1eb0dbd 0x7ac5a9474383d6 0x2d4e24986de83d7 0x1dba64ec0e30ec1) (w 0x173c31747118e22 0x1dbe4b5831e8c5f 0x254264fc0d30a19 0x1952650c90d0946)) (q (w 0x1bea651c28d0502 0x1912104c2090d86 0x4c3d14ca58946 0x329e4938017001a) (w 0xf425bcc1b316f1 0x47c27c4ca983a6 0x2b245dd44dd89ba 0x32ae23384369593))) (q (q (w 0x32b61f68bdb004e 0x32be12b802904a1 0x2032658c6610d1d 0x293a659c19d0352) (w 0xcb418e4a4f83e6 0x147265ac6670232 0xf4228ec70b0eda 0x1642385c291050e)) (q (w 0xc9c52642198432 0x8cc20b85a28edb 0x151c2a1875a996f 0xc741158a2a9973) (w 0x27843514a2b8642 0x2cee1f98b3a9977 0x3062569c22515a5 0x32f62f985ef0b9e))))) (q (q (q (q (w 0x246265fc0470831 0x17c458a4cc18cda 0x17342d04b158be6 0x331610082469987) (w 0x331e3ad87470805 0xc7a609c4171825 0x3440a04cc98232 0x17cc2f78c189997)) (q (w 0x3336335894a9833 0x4d260ccc191211 0x33463d88ccf8dd6 0x303c669c4d51889) (w 0x1cc606f873099ab 0x19a260ccc191265 0xbc42f985f509aa 0x17c42fa869c99af))) (q (q (w 0x2fec4144cd98746 0x32f44844cdb929e 0x162c01a8588997b 0xcc06983de99bb) (w 0x34e336894a8067 0x336a582cb050ce1 0x17bc2fa835706aa 0x135462b4cdb8692)) (q (w 0x338626a8bda99bf 0x3b43984ce38a5e 0x17c42fa86a28e63 0x16ac2d98c1899cb) (w 0x26964d283bc99cf 0x1b7a4f1c20113c5 0x6e41e1435b86b6 0x33ae08c832099d3)))) (q (q (q (w 0x3052676c069048d 0x14420d4c1580a2 0x8042fc886299df 0x2a5654a8a3099e3) (w 0x29d2679c04b0835 0x29d62f886ad0bea 0x234267ac0310439 0x2c5253ac94714ea)) (q (w 0xd5c3e64b158baa 0xb362e582cc99ef 0x333449e8b15113e 0x252c53a89470372) (w 0x1b043c44a75900a 0x7f415f82468f13 0x29d4355892683fb 0x9746604a75928e))) (q (q (w 0x252c2f98ccd127a 0x2dfc53a89471212 0x10ac22f856484bb 0x14142b249478932) (w 0x2fea1f3c49907ce 0x6b4468882906fa 0x14162f785f50372 0x3362414c5ef18b1)) (q (w 0x4143634a758d52 0x7fc1214b1581fe 0x90e2be82fe83ff 0x249a4acc32712b1) (w 0x2a1a414c94f1052 0x3062666c5f10bea 0x30662d485b90b8a 0x31a2660ccc11295)))))) (q (q (q (q (q (w 0x32f44994c698372 0x29ce28d8a72997b 0x2462048c0910195 0xefa66bc0d319ae) (w 0x17c42fa8cdb14ae 0x295c53a88d094af 0x252c33887b10e76 0x335c45c88050a0a)) (q (w 0x252c60c894f1052 0xe3c1df450584ba 0x11e423f84229053 0x253e220894a88ff) (w 0xefc0cf8ccd1095 0xe3c4688357129e 0x22e45bf8ce50d5e 0x1414402892719ae))) (q (q (w 0x1a8c1d186b6900b 0x18f42f885f50d36 0x141440285530cfa 0x252c12e8c1904ba) (w 0x10c4216859084bb 0x1aac2658656885b 0x128628b84a08a0b 0xc022fac8e30ce1)) (q (w 0x201633887b10d9e 0x212e66b88b91296 0x234466d8cd71171 0xcb462a484b9096) (w 0x972468c25d1173 0x13544688c150e62 0x2346251855a8e63 0x34c48c87311095)))) (q (q (q (w 0x34c48c825d0232 0x1cc60dd8c0481a7 0x24f42e085cb1979 0x34c2d4894b19ce) (w 0x162c06f823c9097 0x24242df89330b12 0x227c6608cb70306 0x16a4673893d1096)) (q (w 0x17cc4a5825d01a6 0x2c92069c5f10bde 0xab411c41838d4e 0x203212ec18f0092) (w 0x1aac35045ef98ca 0x17ce31583b50be3 0x61a425c6411289 0xb24323489f829e))) (q (q (w 0x22fc64a88b091c7 0xd541834909906e 0xde458349198402 0x2c2c42143e987d2) (w 0x174c2628434924f 0x24f637f870e9267 0x252e19683a30639 0x9c24a7c2370b45)) (q (w 0xc7c1cc839f03e6 0xcea52bc0d3063a 0x2a40294a758ba6 0x17343158b0296ff) (w 0xe8c42e89e0982b 0x32f61918c1981a6 0x330630585d90b21 0x1c3a666c35105fd))))) (q (q (q (q (w 0x8a266bc3910726 0xff41ff84430e02 0x1c061be83d08453 0x318a66cc0490471) (w 0x232a631c58f005e 0x7cc18d4cdb9716 0x1a9c4644ce583ea 0x18ac6614ce78d52)) (q (w 0x41c0674cc38aea 0x249c3fe40cf828a 0x51631b88fc820f 0x87247ec5cd0b11) (w 0x15d447e49278c32 0xe76069839c91fb 0xe92138c0d304e1 0x34c3dd43a581a6))) (q (q (w 0x29060698a408f77 0xdb21b8c0d306e1 0x34c50c436d81a6 0xd9e06983669433) (w 0x2b32561c0d31585 0x34c1544acd81a6 0x278606989e08553 0xdba57fc0d315fd)) (q (w 0x34c587436f81a6 0x2bee0698afa961f 0x28ca46fc0d311bd 0x34c0064a3381a6) (w 0x2ac60698ab0801b 0x2ca24e5c0d31395 0x34c0094b2981a6 0x5e06980168027)))) (q (q (q (w 0x2df24c1c0d31305 0x34c2bf4b7d81a6 0x5c606981708aff 0x31fa1c1c0d30705) (w 0x34c63e4c7f81a6 0x26ee06989ba98fb 0x203a63cc0d318f1 0x34c65d480f81a6)) (q (w 0x293e0698a4e9977 0x28aa564c0d31591 0x2dc44a640d381a6 0x82e13e820a929b) (w 0x21cc4408cc310ed 0xaec323427d83e6 0x22c2515c6410c52 0x343d94107820e))) (q (q (w 0x33ee090832099f3 0x1e5267ec2c50c8d 0x33fe00680170026 0x340646981bf1055) (w 0x340e35786ad1251 0x33e2682c5d50675 0xe7267cc0170026 0x341e1e783d505b6)) (q (w 0x342600680170ec1 0x342e1ce89bb07a5 0x3436683837b06d6 0x63a5f0c3b717c1) (w 0xd0e08880b10686 0xd1c18d818501ad 0x35e069827105ee 0x309a0c2c3570d15)))))))) (q (q (q (q (q (q (q (w 0xd4c3894c278ba2 0xd744094d0f8696 0x1f1e0da87c69a23 0x137a689c3b7177d) (w 0x17d268ac0150016 0xde4685434f869e 0xda63578d0706d2 0x1e8a683c0ad0181)) (q (w 0x9c2685c0db01ce 0x9c268bc2d305be 0xec61d883ab8756 0xf3416782db01ad) (w 0x278406940d78746 0x3466234843881a7 0x1f9c07080f10f3d 0x13142ef86589a37))) (q (q (w 0x347e17c8c5a9a3b 0x175431582df0ca5 0x34260098d089a43 0x2612313c6270c89) (w 0x316e2eb8c5b0cca 0x1eca691c2310635 0x31b468e4d2581a2 0x9c2636c2e90bbe)) (q (w 0x345268ec3b11486 0x345600881f317d2 0x32be657822304a1 0x108a4b7c96f18b5) (w 0x46c47c445988b2 0x216c2d14c5b8242 0x349e52d864490b7 0xd9a694c28313c1)))) (q (q (q (w 0x23e2695c2f1175e 0x1faa088c10b0222 0x3243f147eb8376 0x182c2ed858a9a5b) (w 0x34c60e983ca9a5f 0x190a699c73b0f41 0x1a8a23dc64708f6 0x199c52e885f0c72)) (q (w 0x2d5e5ab8b0e8c73 0x4a69ac63510bd 0x121420e4d378816 0x1a8a69cc43b087e) (w 0xf12648c18f1922 0x4ca4d0c5651342 0x2b1c1ef4d3b94c2 0x31362e88c4c9a7b))) (q (q (w 0x181262ac32b18a9 0x12a42b246058f12 0xebc5214789836e 0x290e259885e875f) (w 0x80a69fc6bd19ad 0x35060da80650592 0x196a6a1c4bf0ae5 0x19e45ff4d458976)) (q (w 0x15c42338c2b10be 0x351e1d481cd0ada 0xc7a6a4c19f0265 0x75c1b44d4b821a) (w 0x73c56183d486d3 0x353e25486449a9b 0x6ec6a8c2c90785 0x355605780c89aa7))))) (q (q (q (q (w 0x355e291853310bd 0x14de29b83711369 0x26d62a48a49109d 0xcac686867301ad) (w 0x35260818d4881af 0x158a6acc3710d25 0x291a52dc64114b6 0x2d244e54a47836e)) (q (w 0x2ca416a82e10cee 0x6dc0a549cb87a2 0x356e1a483069693 0x2ac41e9836b1651) (w 0xc826aec3a10392 0x184c1ce4d5f855e 0x358e0e688349ac3 0x19626b2c2890439))) (q (q (w 0x217c5a78b7d0c5a 0x2ff444286750cee 0x16242c583ef006a 0xd62e785750c16) (w 0x1cae395839d1649 0x249c2c64d67910a 0x358432949278b12 0x35862bf862b03de)) (q (w 0x35a649b85bb12a1 0x35ae44b85c11241 0x224a573cae71771 0x26ec12b4bb99612) (w 0x18dc5dd49e593ca 0x35b631b85a09777 0x201a6b7c5c10ffd 0x24fa6b8c7ef0b8e)))) (q (q (q (w 0x24a6b9c89b0b8e 0x3582049c169012a 0xe7418d40958ba6 0xdec1ce8bba82d3) (w 0x80449b4bbb95fe 0x34009876a9ac3 0x8ac6574d75802e 0x29841834caf8656)) (q (w 0x24d42d6892e94c3 0x34863098d209aef 0x293e1388a4f1ad9 0x9c2512c3ef1449) (w 0x174c4864d6d8c26 0x184c14186529af3 0x35f63198c7c9af7 0x20826bfc371070a))) (q (q (w 0xa042c54d818356 0x17345e24cdd99ba 0x361631b8c7c9b07 0x274634789d11185) (w 0x4da3ddc3b10f75 0x1a45624d8780ae 0x6e45284d898372 0x230e23488c294a3)) (q (w 0x1a3a6c5c341070d 0x6ac101468f9186 0xa242c7420380d2 0x363615e8d0e9187) (w 0x335a6c7c635150d 0x324237fc3930dfe 0xf126c8c3b50226 0x364e0dd89a39346)))))) (q (q (q (q (q (w 0x2cf20fdc1fb05fd 0x1a9c3ab4b3d865e 0x2d163558b448eaf 0x34aa5ffc6af17fd) (w 0xcac6864d2b8662 0x35fe3528d7e9a1b 0xd0a663c3db198d 0x1abc6a34343801e)) (q (w 0xfa61d483e89a8f 0x8a206bc6a901ad 0x198431c42298802 0xd0e22683428803) (w 0x8a21f4c6ad07d1 0xedc200422987b6 0x2c940a28c7e87b7 0x1a5c33b8d6c828b))) (q (q (w 0x34ba200c3710d26 0x19409c46398426 0x19841914d2f836a 0x36565f084009adb) (w 0x228a4cdc5d91335 0x2bac68e4d97970e 0x8946284aeb8762 0x15b45db8d5698a3)) (q (w 0x2ede49586a7121a 0x355e0d981b90fcd 0x366616082bd0e29 0x1fba6cdc7d71125) (w 0x16d44504d6f9ade 0x16fc44c4d9d8b5a 0x2ee26cdc7d71b36 0x1a425dccb091782)))) (q (q (q (w 0x18ac4f086131af6 0x1a4633986a503de 0x2f0644e85c71289 0x31c62ba8c711b05) (w 0x27826bdc41107bd 0x348635281ef1a42 0x367e68b8269149d 0x348669081f7162d)) (q (w 0x368645985ab1169 0x20024dbc9b71245 0x208a6d1c7ff0b56 0x2d2c1384da58b56) (w 0x16ac43b4b4b86de 0x16ac4824da790e6 0x16cc4974da98b7e 0x1f92497cda91206))) (q (q (w 0xf8a3f2c1f303ee 0x36a60098017001a 0x293a478c8f11aed 0x36ae3328d7785ee) (w 0x36b611889e10636 0x36be44085b910e5 0x100a6d8c34b0601 0x16b448247498e92)) (q (w 0x274c3e14db39216 0x1a409c86e31b6b 0x1a40dc8a809b6f 0x98c2004a818402) (w 0x213c07d882d0f76 0x365c6a481350356 0x1ac42978db50dc6 0x24dc0348a811256))))) (q (q (q (q (w 0x35e419b88bd1146 0x202444283b90d22 0x1eee69d83028803 0x1b440994a8181fe) (w 0xf0c1508a288da3 0x343c6da87330e06 0x97c02b805f0d86 0x2d0c16289fd1502)) (q (w 0x228c49b89510402 0x22f40dc894911ee 0x312c416425f8802 0x3522150c34906aa) (w 0x32546da884f0dc6 0x228c45e89371256 0x249a12fc80904be 0x10061f88a090062))) (q (q (w 0x9c436484d710bd 0xa3433985e117d6 0x28941f88a090b12 0x1c0e44285750b9e) (w 0x28a644285cd0d21 0x362415185010451 0x128c5558b1d128e 0x254416285c914a2)) (q (w 0x1d443ce87811452 0x1a409c86e70dd6 0x25240dc8703121a 0x15d42e784008453) (w 0x182c63889be8547 0xa841e244018b9a 0xb146cb86e90e72 0x1c0e64a884e8543)))) (q (q (q (w 0x10044a882a1033e 0x24ac29782a3121a 0x3422114c25f0452 0x228a12fc5270a72) (w 0x8a640488bd0452 0x2dfa150cd270ac5 0x8dc208812100de 0x10064ab81328547)) (q (w 0x251e2a481030ac6 0x24324dfcbbb12ed 0x25446db8885012a 0x9bc1fa8b40812b) (w 0x182c2c48cdd0ca6 0xd62ba80350b9a 0x20b41d082ed0e01 0x6dc0d6884f0fc6))) (q (q (w 0x24dc04a81930342 0x202445e8951006a 0x356c4e540359146 0x1e043f186cf0392) (w 0x2214562856300c6 0x297a04ac9370402 0x2b439180c90dd2 0xd2457f83c7060e)) (q (w 0x1f8c6ae81c91396 0xe8404a84910952 0x24dc100863d110a 0x213c08187ba812b) (w 0x26d449b8201012a 0x202445188bd1ace 0x19dc59c4035806a 0x14f41be869307a2))))))) (q (q (q (q (q (q (w 0x6b4427882d0742 0xd40c981a1036e 0x8a446a898f1012 0x2560188a82806b) (w 0x24ac137c52f137d 0x8a401a888511aa 0x35244ab8878806b 0x19cc45589708453)) (q (w 0x19de1a58742878f 0x1a4e45d87c31269 0x1c061df8d8d0785 0x28223ddc0af031d) (w 0x163a3e1c5750b9e 0x3e230bc61707ea 0x135c54888ab97b6 0x19b401a49358cea))) (q (q (w 0x25c65fb882c806b 0x34d24c7c53d11aa 0x272e30e86a314ba 0x81449b861707b5) (w 0x9c414b8d0f0d86 0x7e41aa882d1396 0xbdc34a83030602 0xc8c6b686650cce)) (q (w 0x235444288f71292 0x3fc082884f076a 0xf6e11880fb0206 0x22144e58d1304e1) (w 0xc8c17b86671ada 0x17542eb8ca08c2f 0x2f0c4b083fb130a 0xd544168617109e)))) (q (q (q (w 0x35b433286950602 0x1b844b182310646 0x6e409986eb0f02 0x140c595461791aa) (w 0x8a45e1817f0e2a 0x254442782bd0a92 0xd4c1a58d21076a 0x25241c78ad519d2)) (q (w 0x1ce437086f511ee 0x4cc37587810dd2 0x3cc62d417f8372 0x986130872e8453) (w 0x187a1a5c22912e1 0x175c21c825307da 0x243463981f9010e 0x128c1fd83030fc6))) (q (q (w 0x2f0c4b084910952 0x1a544a8834b109e 0x5fc30b86731a42 0x1b8437589630f02) (w 0x23540dc83db0266 0x5fe01a8231131e 0xc021a5c52715f9 0x5fe0bf83db8692)) (q (w 0x9c41c381bd1569 0xc8c17b8cb10522 0xefc05c838f0fc6 0x12444c08349078a) (w 0x213c02a80fb0a1e 0x4e4099855f0ac6 0x221446a81b91a92 0xd2a1c3c231136a))))) (q (q (q (q (w 0x217a281c68d1b1e 0x185e4e5861d126a 0x185c34a83851155 0xbdc17c82710c6a) (w 0x344c35186650cce 0x140c33983b518ca 0x3524099884f01f6 0xe1c44288d50372)) (q (w 0x274c374877d0e66 0xd4118817f0e46 0x21b20bfc8bd1256 0xf6c4f543858462) (w 0x1c0c6a486e313a6 0x5fe0bf88bd11aa 0x316c17b89bb1909 0xcac1d08be90636))) (q (q (w 0x35a1c3c8850462 0xe1206bc88509d2 0x32bc043806d0aea 0x2bfc1e481e313ca) (w 0x35c1be837b06d6 0x2214118832b1a1a 0x19f44c884e9070e 0x1bf412740d78772)) (q (w 0x19421087e305ce 0x1bac3c1813100aa 0x158c3b487810eee 0x254448689370946) (w 0x16a42ea85d70ba2 0x152408181a101ae 0xcac4958387109e 0x5fc442826f0462)))) (q (q (q (w 0xa1c1294035806a 0x15d410a8a8281af 0xf8c1ef89848263 0x14dc1e38d8482ff) (w 0x1c4a137c52f0d4e 0xfe21a6c34d06b2 0x842c1436b88ca 0x19cc353814486fb)) (q (w 0xd63368034828b 0xd41c3c66d1011 0x5162978144806b 0x23e21e4c0e30f65) (w 0x9d41e243db81c6 0x356213ac353060e 0x5c1ee44218a7a 0xfdc1fa84530026))) (q (q (w 0x14de0dc85f48a07 0x2bb22c1c193026d 0x361a30bcc750946 0x6d460b461f820a) (w 0xf1c6c284208d1b 0x5a210c6730a7a 0x35fc4ea46e182a6 0x1bf65c681368deb)) (q (w 0x2a1a348c7e50d21 0x2ed458e47038c4a 0x19b445e472f98ea 0x128c16289a28ed3) (w 0xcbc0868d1e90db 0x169c24780529157 0xcb40a04053882a 0x30e05480c2926b)))))) (q (q (q (q (q (w 0x139a3e6c9a50f99 0x265a4b8c52709ae 0x19ac46649818226 0x263e4eb8138930b) (w 0xd1a4d1c6670635 0x194486415d82ba 0xe7456443478fc6 0x135c33449a586f6)) (q (w 0x7d40fb84531397 0x279617b8adc93ab 0x4e2514c9e11649 0x10a2528c35514c2) (w 0x275c5ef4a6194c6 0x163a540c35514c7 0x1a464b4ab599ea 0x2d2a564c90d158b))) (q (q (w 0x2bdc3ab89d51afa 0x1d5e5d286730a5e 0x2b562938539194d 0x2a32576c1a9182d) (w 0x31ec6d94af78206 0x2d0631d86a095fb 0x15a25a5c0d101f1 0x8045284b7f8972)) (q (w 0x114c1f04bbb8356 0xb1c0318c0097bf 0x63a5f4cdb50402 0x2f841d54c018096) (w 0x1c9c3a143ab97e2 0x146628c85648e4f 0x69c62147438932 0x31c147802497c3)))) (q (q (q (w 0xb6616c8270804b 0x310e16285c708f9 0x1462625c40b0875 0x1c4428f4519893e) (w 0x1c4602f8b148a3f 0xd661ac82bf0789 0x163c2c885750bcd 0x91c1f285f703f2)) (q (w 0xb1c0338ae50c8e 0x177421f45e7883e 0x212a572c3f10112 0x19c22f6c5eb0bda) (w 0x12c461f484b976a 0x2ed63318a24962b 0x365261fc4b11aa9 0x8141be4c718d4a))) (q (q (w 0x2e2c467437d8272 0x7c010858498f7 0xfc46bd843a8043 0x7c4098808901be) (w 0x16b44034c858f86 0x16fc4624c959002 0x2ed45b34ca19196 0x10ec242841d0026)) (q (w 0xfc40448ae512e2 0x20942d6882a976b 0x23342d988c4995f 0x337600683e09963) (w 0x33d645a85b31159 0x343640085b30ff1 0x2ad252cc3ff14b1 0x358c44648c39186))))) (q (q (q (q (w 0x343e0768bf2956b 0x10d252ec4d714b9 0xc8a68fc43f008e 0xd541874d278242) (w 0x12bc25d800c861f 0x40c0ca81369a6b 0x349e11b8d269a77 0x355643985bf10cd)) (q (w 0x20b26acc6b311a9 0x15f41234d5b81d2 0x128c1628b2319fa 0x33f63ce87510e0e) (w 0x278e0d9835513c5 0x1c1c39c8c51155d 0x314616286e70dd2 0x16746aec48b0c75))) (q (q (w 0x197c6b684ff055e 0x245a157c69f0d42 0x24ec4a289071762 0x19ac2e085b9113a) (w 0x9a41384bb18cda 0x19e433d88110b3e 0x18ac2bf869d0cba 0x24c2408c3a30d5a)) (q (w 0x17142dc890710ae 0x204442bc9451782 0x10d25e0c87b0b52 0x13da3a0c74107ca) (w 0x2f3a6b1cadb0cbe 0x24c463d894d0a1e 0x1e0c1dc840d0e82 0x17b424887a712ca)))) (q (q (q (w 0x2f0433887ad0f3a 0xd244724741922e 0x1abc0ef8b8b07a2 0x128c25389250fbe) (w 0x46440147df8746 0x80445b800306c6 0x249444e89310b02 0x1d046b185d70b9e)) (q (w 0xadc3ef8907081a 0x25943ce8b330bda 0x19c43d387ad0f06 0x2f041d185eb128a) (w 0x1e922c0c9171276 0xe8c2c087418d5a 0x172c48345819276 0x18ac58c862f113a))) (q (q (w 0x16fc5d8462f90ae 0x181a317c62f1262 0x160446787a5833e 0x49408c88491006) (w 0x245c49d862f01f6 0x10342eb85a28b03 0x251425185ec8c5f 0x245c2c0898c8bdb)) (q (w 0x16064a4866b1292 0x233a3efca3f0f41 0x2c0a401c8b71766 0x152c2b0462d8c5a) (w 0x215e68784e69093 0x278a467c5c91949 0x46419148e5858a 0x24ee28d89dc9263)))))))))) (q (q (q (q (q (q (w 0x10a24a2c66d118d 0x1bac3a98137163e 0x1b1a4a6c7b10f5e 0x277622180fd0202) (w 0x278e0fa81f70cd1 0x1a5a51fc0510645 0x21aa34bc61306f6 0x2c7e4428b038cda)) (q (w 0x1a45448299048d 0x338c4e442998402 0x30b24e4c91d09aa 0x1354671876509ba) (w 0x2cce24586569513 0x1f6653587d91125 0x33fc1ee83831265 0x4c00b800d1732))) (q (q (w 0x29762948a5c9763 0x2f061f885dd0b21 0xd2c11980d70c41 0x143206bc419197e) (w 0x94c1438a4f068a 0xfd4442858701ae 0x292c023841707e2 0x140c26b86790cd2)) (q (w 0x35e2ba85d10466 0x35c2c582111aed 0x19e433485d1110a 0x35e28184d70aea) (w 0x23e420c80d91745 0x135c33c866901ae 0x4c42ba88850a06 0x167a06bc3f10ba2)))) (q (q (q (w 0xf7206cc6350826 0xc021a2c127023e 0x19cc34a458786c2 0x30540288cc2949f) (w 0x140c29684e6985b 0x7ee1af81fa98f7 0x32fe1ef83e109ed 0x179a142c2850719)) (q (w 0x2d74123438d894e 0x93a2f3c2c300ce 0x6d454f4b5d841e 0x2cf403e817e9a1f) (w 0x22ac197823104aa 0x7cc0fb85a282ff 0x22ba435c86b081a 0x1a43a248ab8cda))) (q (q (w 0x19cc26a89e28e8b 0x2cf61ab83bc93c7 0x19b46b3c9e30f1d 0x216a6bcc8891aef) (w 0x35ee0fb81f30022 0x1162581cc471605 0x69c2fa445988be 0x35f61ae85f488bf)) (q (w 0x162a4eac67913a9 0x1fb26c2c1f703e2 0x2b7a581c8851606 0x1f2a56fc6730d4a) (w 0x1f2e0c7848d091e 0x7dc0f885d91411 0x18c420d84fe9b0f 0x362634f86a10cbe))))) (q (q (q (q (w 0x156a6c6c4850835 0x1abc2b84d8f8a96 0x7dc0f88aa09b2b 0xddc33685509543) (w 0x1c3430486df0ee2 0x118c2e8863b08ee 0x190442a82c1057a 0x1cec3ce8c37194a)) (q (w 0x31d428087b10f5a 0x2184135872f0c2e 0x15e42d4862510f6 0x22042518b030372) (w 0x2a843104463910a 0x2e4c35b45518b16 0xe3c31286098d42 0x540058d768ee3))) (q (q (w 0x118c6c24aa18022 0x1adc2fc86a110e6 0x19042fb8aa11112 0x154c31e838f0ee2) (w 0x19c43d6879d0946 0x2c47c85c50772 0x1b7a231c011002a 0xd3c28b867f1702)) (q (w 0x6e42fa887b10c2 0xb043d6879d0a02 0x1ec439d8ce9057a 0x1cbc6bc8b030ce2) (w 0x2c00a85c50c2e 0x2c0c0dc84a30022 0x1d121a7c463110a 0x23e43b08bb90342)))) (q (q (q (w 0x4943cf832b09be 0xc8c4988ce501f6 0x2c0fa80150c7a 0x217420f81f30022) (w 0x99460c8b1f069e 0x9942a8434f869e 0x2242132c1f703e2 0x17fc42c446386c2)) (q (w 0x113422489d48aa3 0x2c55088f88bff 0x218a397c011002a 0x286c2c747458402) (w 0x275633587949263 0xd3c43381f10f86 0x4400a800b11f2 0x36d4629487390e6))) (q (q (w 0x2c7c5778858963f 0x16e458185790ec2 0x5400588f910e6 0xc9c41e4aef8022) (w 0x1ecc1c78c689703 0x4cc07d8b810646 0x19c43d8873b0dd6 0x2c0c0f981f50372)) (q (w 0x1cbc44488730b72 0x4400a800b11f2 0xcac1274b8195de 0x7cc0f887b505ce) (w 0x2bbc00880150016 0x2e4e02a8b8110ba 0x306607d80fd1a29 0x30645c981b70c0d)))))) (q (q (q (w 0x2c0c5778b8110ba 0x2c47c88730b72 0x19c2629c011002a 0x2c0c60c8c5319a2) (w 0x2c47c88730b72 0x21745778011002a 0x175c43b4c199702 0x1ed417382530cd6)) (q (w 0x181c09a81b700aa 0x7c4008800b002a 0x1ec4375886703e6 0x144459f4c538ce2) (w 0x12843c485630c82 0x4b43638b930952 0x1df443d88610072 0x19c43d6879d0f5e))) (q (q (w 0x2e0442e8c1918a6 0x22242fc8b0315de 0x23e443985b90e5e 0xd3c00880150016) (w 0x4e40d08d14825b 0x1bac62980fb025a 0x16e458186710f62 0x5400588f910e6)) (w 0x2174577834f0022 0x12d9702 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,8412530502476195242009),(2,114859759342597481028755488),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(16,13134568226422339477509),(18,515044718533180521813973803150),(22,8154397717272777048200),(25,896324638614970502),(26,1139537711398584407),(30,99135754568056224505602065),(41,69823804943402543954854023),(66,7416419867933875028113),(71,257520848090832965900827885576),(72,7674638256168252801037),(73,386578382959305066761281567925472439017489),(74,127558718603397),(75,8892199941621991858333),(83,9298285040065083605182),(89,113260906021007),(97,62870046294216368882516103),(103,1932092070978363411),(105,828756900778885270),(107,69823915619381531681038456),(108,1044962122311327951),(131,1008859096579031064),(136,716156463525953656),(150,89617781760004),(152,1044962122512277637),(162,139103724904610),(163,2150128559605231334346751075393563),(164,1044962122512515238),(165,1261030437799796753),(169,1126020867819806867),(173,102265387204763),(174,5071142200200959281524266887250066),(178,968340447317721113),(180,7121271972651402051746),(182,139104395952316),(184,9335137974922450845856),(185,66497856896837421320347788),(190,99135754491495030974652441),(191,8560329674634894262425),(192,127008023060630),(193,16980385982),(194,14020088505352482988085),(210,711654512695975969),(245,277330607695589446404865884176),(246,548888),(247,139104396042430),(253,1387177408263987241),(254,89464348029149190027550728),(255,89464347812963213304201221),(257,22065294554938933353095193),(259,10773132750418941878276),(260,247607956756593339174915981316),(261,10773389486384832880644),(268,8707908163811694452869),(270,810742502202318980),(271,61151627840759837748313717404443615249),(272,1026919682362613892),(273,1026919682631049348),(276,87421711736952),(282,8560302670631463428232),(284,1035923583082487942),(286,108312969494662),(288,13135216812939207835715),(289,11363685297294435385397),(301,680110071166009369),(302,69520245147285744533102742),(303,1139532215585407016),(304,3910993502291873857566),(306,1135039063063830691),(308,633898146676441616215547707565),(311,1139537714418565277),(312,102266259734690),(314,11807303351597028188192),(315,3088713),(317,968361341193584760),(318,89617714692196),(322,4612172464368527114300),(332,732891939054826197901163962393),(334,544992731664162824),(335,1261030437799796741),(336,279807698175895012607363776544),(337,1040442025512673415),(340,105015844151461),(341,5192891141994123632034088530215056),(343,1153053460432142486),(358,544975689837969433),(364,8892168410377017901201),(377,37783101282017120587423776),(382,19647332235247981995261984),(391,11806208975238309601309),(413,1085495069048881318),(415,1878035133500973082),(417,7637672709877778292871),(418,968382232652865668),(419,900799098364567561),(421,139103053660280),(422,14905446628856040898589),(423,89617781760073),(428,11806208965891655467037),(429,20771337592410081520240230993746149422),(433,106115624247446),(434,118207634505848),(435,869298644079460514),(436,8301904129063793213597),(437,1026935627428962436),(438,851279847053607069),(439,1139514621721690274),(440,1139514621251829917),(443,11806479192865621934111),(446,881497936615941439803562860549),(447,4612194975767178092576),(449,65894390187793823386845316),(450,70126220951341722898866310),(451,10201260056),(452,1135012671898681500),(453,1135011022027219100),(454,500950148459636122885829694159596319744017),(458,1153027620096901296),(462,106115691282594),(466,869299742987010207),(469,9445818447060484243615),(471,842261101920100502),(472,105014904504479),(483,140754468700333),(484,810734253583138868),(491,80273342496835),(492,66525352976425),(493,86320656449656),(494,887298196832829572),(495,896305396087570564),(496,950348591616016516),(497,124804368744580),(499,881519697280694527320983674912),(500,1085473623941308573),(501,1459221259950268420),(508,1026932878649892996),(512,194065949990934),(513,12027736546106405347334),(514,12027736550504854511622),(524,963883583378350214),(525,1035941177416278150),(526,1035945575865442438),(528,1153060608331235485),(534,8707894637619850805385),(544,21542936680),(545,15053020595190753755202),(547,923326993851793540),(549,932334193106534532),(551,9298244508218461790415),(552,986377388634980484),(553,119860593524899),(556,12101532537847171063878),(559,36573843402994766265679903),(560,72846340826363998915141768),(561,4612194980714175078429),(573,13577312604388730724400),(574,4464580475937112850464),(575,12101532538946816909380),(592,12987070831176427241489),(597,1603411766451937316),(622,1761427),(623,711649014467035166),(633,12618036868861838041110),(641,125908712800453),(642,8892402629996791070865),(643,1860038329325281306),(652,12987016787980898795549),(654,262472305979671133941301526556),(655,307041169708493860410606764060),(667,36573843402994766265679897),(678,122407650373614628820762655),(679,1080989268317249641),(680,89619190677532),(684,968378385436033183),(699,15436906723),(703,1085494516742758562),(704,876630),(705,1261096408027676680),(707,169333179719709),(714,3088665),(717,75566682310031282101698710),(752,127558852845743),(754,1049465172316979241),(755,2109551357672841624852033526038545),(758,13577884560991651110985),(759,6567788573550717419548),(760,132507124900030),(761,132506655137951),(762,4464580475937247166496),(767,1794211),(769,981897982156210240),(770,277331515939669825596911108140),(771,544992731664162838),(772,1080994767486582974),(779,4464621025928227135520),(783,10330568516987066195975),(784,1135039063399170220),(785,1135037413527748780),(787,111225344837137533896097839),(788,1648378493358686254),(790,8892375605650516467910),(791,8523413693780588830886),(796,9335137994716478873769),(797,1080995317645164718),(799,139104060186812),(808,69823878703367138647023751),(827,122105418783588687511167017),(838,10330505479785952755729),(839,77380587633869427754893521),(840,139104396050663),(841,11364275338672058794025),(843,9445872508950931841197),(860,1751936540138848260),(861,7010483411371720622227),(862,1787965337157812228),(863,228700566265864),(864,1751958533056086060),(865,1823994134176776196),(866,3318039),(867,1842008532686258180),(868,137454121795771),(869,27984887861),(870,3514653),(871,3547445),(872,3468379737510031597590),(873,3318025),(874,17181917343),(875,3481873),(876,3547409),(877,1769972931565568044),(878,25994340227052891329839108),(879,262470492037476332793191841836),(880,9224362942036186472595),(882,3449113),(884,3514649),(885,3547417),(886,132504104640674),(887,3394471154679405584410),(888,1085498914319466658),(889,3547421),(890,9445872508949924954269),(891,11806208967541325561887),(894,29319919473846178935914504),(895,262474118335261271873208705030),(896,1000352269977598010409617891360),(897,16778518639),(898,3449129),(899,3481897),(900,3547433),(901,9445800424966601416864),(902,14499618272979467206722),(903,1783483730447679532),(904,123615875086324775648419849),(905,1819512527466643500),(906,1842030525603495980),(908,1950098773577564185),(909,9445818460808339390640),(910,23689920565),(911,3121461),(914,25300475940),(915,2150158270771006118245676664365097),(916,118211594543305),(917,1153060608197271714),(919,2072739),(920,11806353092076256960529),(925,3547457),(926,3187055),(928,132506654875838),(929,12986944719391476154397),(930,15385071003414905135145),(931,3252551),(932,14942322109752514502662),(935,13614165544744260255752),(936,3481929),(937,3514697),(939,1153060609002840245),(940,1153060609002537133),(941,14610298737421724516418),(942,1261043631738003478),(943,80273342496875),(944,756685010740740136),(945,14429634631),(946,1761478),(947,1026900988382969956),(948,12080308276),(949,900800198816596040),(950,103366241099940),(951,8781695141205238923414),(952,1080987068757041215),(953,864771401797632064),(958,3514721),(959,1134987379439861884),(961,3416421),(962,77380144830940816776732848),(963,9224444011777684455591),(964,12987016787981905371153),(965,1080944183911415920),(966,968380035106226335),(967,963850593599782998),(970,1035908187637710950),(973,15503909065),(974,3481969),(975,684627416702812184),(977,1008886589873487968),(978,4464580475935166504982),(980,3449209),(981,1153054010859184288),(985,810728206269186100),(986,657604719426961424),(988,229256563884092),(989,7637807818416556523665),(993,127008962584740),(995,5756032705080064180249),(997,7933032301282316247190),(998,30527775301255134706008105),(1002,126458199482454),(1003,1026930674324283433),(1004,7379454317793766481929),(1007,202862043013128),(1010,132506722295971),(1013,12986944727637813633041),(1018,132506252443855),(1019,1085493419378811016),(1025,14020390286112150356075),(1026,66527433293877),(1031,623994626140793147029368209580),(1032,1085495069048840354),(1037,1878056573977665577),(1043,515043811359123902082040602744),(1044,1441256888481579040),(1048,1261023840260202504),(1049,85838345315539250143535116),(1053,132506655056073),(1054,12349366422),(1060,106389051208812818512216095),(1061,23690420328),(1065,15053034108739421585474),(1067,70126147137333933349601433),(1069,70126220951341722898841734),(1071,119860593524856),(1073,1878060425221546020),(1074,111225787599526599590420497),(1076,1139542662422733010),(1077,1044962120633180246),(1078,279803768797938281253037219872),(1080,563003284097843229),(1081,89617781784673),(1082,1153048511153373359),(1084,12986944727638752878617),(1086,84122774044792),(1087,905298849701363728),(1089,7416248718502241697832),(1091,9445818460806728720560),(1096,4612194980714644938793),(1103,57430876234641815261855886),(1109,117659824758836),(1116,106114013405334),(1121,71335072983970160892608680),(1127,111225344864155832655675433),(1128,12987016787982040137801),(1133,1035937876733272169),(1135,828760199515095190),(1137,111225344855152482161532945),(1138,34155881083301065054822429),(1139,92369245487144),(1141,169331569106949),(1142,981902380337037398),(1143,9298240002412830990441),(1144,1080990369707925609),(1146,810733703222796349),(1148,80273342496888),(1150,1085497268072390852),(1156,810716109090488350),(1164,11363649248705133223965),(1171,626467786025566774630070681732),(1175,1035953272043544681),(1176,114856402490096809503858748),(1177,8892371098750475092164),(1178,869282699281612936),(1181,309519165702428374188352077853),(1182,32040297616812779986280454),(1186,117660630065216),(1187,3579060207449847095321),(1189,106114818711702),(1190,7647000798266015276209788128796680),(1191,1044962122311188615),(1195,2892057),(1196,104465752727702),(1197,1013430876397641888),(1198,28412966809682178847457288),(1199,3579060201952221798408),(1200,12618009843414641926169),(1201,3383639),(1202,3416445),(1203,14056855885013754445856),(1204,4612172460519766851616),(1205,1071984270166614182),(1206,17181819091),(1207,69822882502617717120614532),(1208,16980336836),(1209,119858781192347),(1210,7121271962204766388360),(1211,139102986444988),(1212,725145517147291678),(1213,3121473),(1214,262472003637517751443241058334),(1215,833250051756654632),(1216,101166211129497),(1217,132504104566946),(1218,126456723087424),(1219,123709823656096),(1220,123709823656095),(1221,1139534415548293293),(1222,1761430),(1223,270245116848054280),(1224,141295566651456),(1225,1153058959735447742),(1226,257511175503540295367743766536),(1227,101166211129494),(1228,101167016435862),(1229,9335137994716479037636),(1230,8707894651363880632489),(1231,1085491220019675281),(1232,29319845686888028388589600),(1233,116011228922022),(1234,1139543209829441698),(1235,15973769406),(1236,15827743316089871400992),(1237,15348127970173423058976),(1238,1040449725517078678),(1239,123709152665801),(1240,140754468831420),(1241,118210990096519),(1242,9445872442422223167575),(1243,8486529217774857560160),(1244,10268082204),(1245,869296994543542434),(1246,153941761531912),(1247,1139537714083274914),(1248,104466155503782),(1249,109413554995334),(1250,7933005284632488460420),(1251,8892199939422968602777),(1252,139103321391190),(1253,137454121869490),(1254,1441256888481480736),(1255,101715093651496),(1256,633901773896658352168423358624),(1257,3416373),(1258,1035908187637710969),(1259,18858082357),(1260,6653323661407258657766007189610521),(1261,8855464059666629992472),(1262,2150158270771006118226982751887364),(1263,1071984270166769833),(1264,12819202210),(1265,16980304035),(1266,139103389237435),(1267,3088705),(1268,116010826121366),(1269,16980385980),(1270,1153045213624918169),(1271,8412616116501197168692),(1272,77380144857964061660651685),(1273,25568968757),(1274,68725651243061),(1275,68725986730013),(1276,169882935853116),(1277,563000534983155748),(1278,34155880939183128199897120),(1279,1711436584387575837),(1280,21542436917),(1281,15436021847),(1282,9298185943824139755625),(1283,2629929),(1284,1044961022799585444),(1285,563003283292323869),(1286,711652310518341665),(1287,3449161),(1288,118211594494087),(1289,257520848090832965900962103304),(1290,17181941998),(1291,1884247),(1292,76171182117838041390874820),(1293,208923115102268),(1294,279807093712985176152765308945),(1295,176480005619772),(1296,194072191664188),(1297,4612122918174146920480),(1298,9335097462319832735945),(1299,89464348029142593159110694),(1300,140754468307106),(1301,7464832940408710983637451789680681),(1302,37782916796576829731733536),(1303,292768064666509344),(1304,12987016787981905764384),(1305,1085494516138713224),(1306,4612122919274463854624),(1307,9445818464106941382829),(1308,138000387637410),(1309,176480005750844),(1310,4612172442924828983328),(1311,896320791397974151),(1312,633901471333153050184327233708),(1313,8892344073304957091960),(1314,8855464086055177527368),(1315,10330613552982870114321),(1316,17181941919),(1317,1085494515803168934),(1318,103366442524836),(1319,139104060407996),(1320,19647000085756718019190792),(1321,99136086609449551411879961),(1322,99136086640987943144570948),(1323,869295895099048086),(1324,812120101642940573180854870041),(1325,279807698323500492044639010848),(1326,14698143901),(1327,153940822065177),(1328,257515709381291294091886379016),(1329,3578961117264337903638),(1330,71333560125763489279221905),(1331,1265564827779727392),(1332,1265547233580154912),(1333,756683907134595081),(1334,3579082725447983898632),(1335,864776896871931929),(1336,1337586683192983560),(1337,12987070831177568067609),(1338,1085494517279801510),(1339,15973703870),(1340,2629913),(1341,2398346971950310694934),(1342,140754468847806),(1343,18858024996),(1344,3578961113414436593686),(1345,1044961022799282309),(1346,10330505466592283009046),(1347,16779165855),(1348,139103322169506),(1349,860223266982633504),(1350,270245116848054294),(1351,7895909093815544889397),(1352,16779067539),(1353,1040437078246555688),(1354,34155733486834873878650888),(1355,28723085365),(1356,1445708812874547232),(1357,4868332964281059952614886513688712),(1358,96718234826099057001496593),(1359,11806208974137992675345),(1360,16979878009),(1361,13614165527149926465544),(1362,11806479192865219412000),(1363,11806479192864883712025),(1364,9445818464106941358256),(1365,34154847844943360432537625),(1366,89464347903039054343880729),(1367,89464679944432381115809817),(1368,77378373745326614956474513),(1369,99136086640974748803276808),(1370,8301791526421677801502),(1371,69823804902881143901438114),(1372,14698602694),(1373,14430027923),(1374,14430027926),(1375,936861435925414024),(1376,17181917377),(1377,869298643609600157),(1378,84628017435291377369079833),(1379,109413756452999),(1380,693306872718404111996998115353),(1381,9445863475360981967008),(1382,77378373727307818400481437),(1383,9445818456958303469725),(1384,1711436585461653564),(1385,1071983720074371111),(1386,1139533865859792992),(1387,14430126233),(1388,106115221569702),(1389,16779059393),(1390,139103389237426),(1391,139104396026044),(1392,140754468872423),(1393,8449626707038779580580),(1394,1031438677367398553),(1395,1080989266169765993),(1396,1040432680938946695),(1397,51989787709172298498097297),(1398,10330505459994743455761),(1399,92369916403809),(1400,16778772591),(1401,1445724207446794300),(1402,1878069771674361916),(1403,3210003713942310084633),(1404,12953493654),(1405,9445872480361213501602),(1406,1080990367828877417),(1407,1139516821281816738),(1408,140753461821619),(1409,1335320),(1410,4464580475937247068192),(1411,1153054008510087330),(1412,1080973869852729385),(1413,12148007065),(1414,1130533264211607716),(1415,1153017173662515359),(1416,14430126239),(1417,1661896989560578108),(1418,8560329695528098078856),(1419,132506655146153),(1420,132506655170729),(1421,9445602261634255282336),(1422,106389641527147772022104089),(1423,544992736294903849),(1424,846777897163571333),(1425,99136086640987943144554504),(1426,17181941950),(1427,15680200863405396230152),(1428,869296994543485073),(1429,123314603042287727034376258),(1430,1139540462862303411),(1431,12986944727639021322271),(1432,11806425149670160670752),(1433,77380144848943670346965168),(1434,9445872508950931800237),(1435,3023129),(1436,869296994543140880),(1437,114362699792517),(1438,11806479192865823432752),(1440,9445813956107522523310),(1441,125351909728297),(1442,132506251894929),(1443,106115490029732),(1444,1261061224729354257),(1445,810733705035440260),(1446,7010483411371250819207),(1447,1085487370991116408),(1448,4612122919272316133405),(1449,17614238560735380151456110419145769004),(1450,1153052362061701286),(1451,1153054007302045855),(1452,869298094524989600),(1453,4612172442925433061408),(1454,55617081735402543207481477),(1455,1761439),(1456,2271892346101135253292025345753104),(1457,118209849475231),(1458,7674777890300112208007),(1459,139102315454665),(1460,138553901154425),(1461,257506036793998641153001570312),(1462,16980517102),(1463,1761303),(1464,208915598762076),(1465,137452846637246),(1466,8855446076609772716231),(1467,1697975259166351368),(1468,12987070831177568362525),(1469,12987016787981905797152),(1470,1085473625552068770),(1471,1153045214430601417),(1472,89617781760065),(1473,869283249304879120),(1474,968379483134885918),(1475,1261048030589878297),(1476,7932996253789706584092),(1477,2072769),(1478,1265564827913945120),(1479,1040449725516660871),(1480,1648378493358686247),(1482,1135025313731870844),(1483,118211594469535),(1484,1080983771162443888),(1485,1711436584052072507),(1486,2292179711696774801765023678332960),(1487,1153058959668330702),(1488,14430027911),(1489,1040449722295435396),(1490,140754468872397),(1491,53198639737299335484866695),(1492,871608923411475773052359835680),(1493,13134644787616005333065),(1494,12986944721041146249247),(1495,869295895099072681),(1496,4564081967666118052877509807964262),(1497,1711436585125814325),(1498,626467786062473783473385840793),(1499,1139498674708807752),(1500,1080973873006977129),(1501,30527775260712291088408584),(1502,63778253305456582278062212),(1503,137454457176239),(1504,1062975419631083684),(1505,12986944724889504325663),(1506,1062977070912282788),(1507,15033172055),(1508,104465953898535),(1509,16980123805),(1510,77380587377136758519431341),(1511,125908847091913),(1512,125908847050953),(1513,77380144848956865694474416),(1514,1153054010859135136),(1515,1126026915805282482),(1516,4612194980714980483113),(1517,14765670533),(1518,12986944727638283100185),(1519,65894242622850078675615876),(1520,12986944727638753157151),(1521,1153054010859290825),(1522,123159664599136),(1523,544997683828957251),(1524,34155991781773307946410001),(1525,1044962122311262409),(1526,140754267545831),(1527,13909313446075121041416),(1528,140753663287486),(1529,70126147096801536703266948),(1530,1040455772629680294),(1531,169329153187869),(1532,15436030019),(1533,1139548160517439645),(1534,9445872513899807908013),(1535,137454054547615),(1536,7342659913237203697799),(1537,127008023134415),(1538,11806208975237504303121),(1539,140752589160605),(1540,1153045213624918161),(1541,14430126215),(1542,1080994217999245484),(1543,1761415),(1544,72846340682231216505757705),(1545,1040449725516734599),(1546,132506655170758),(1547,10330505461644010897425),(1549,139102650998985),(1550,8892375592454497796232),(1551,8560329692229227577479),(1552,16846086279),(1553,11806208975238779346969),(1554,1153045213624926365),(1555,1040457421158686884),(1556,120960977617050),(1557,140751515803838),(1558,132506655170695),(1559,1153045213625196697),(1560,111225344864159680946511889),(1561,14698602631),(1562,2695489),(1563,111225344864159681416273961),(1564,72845344589573134576918664),(1565,127006546477225),(1566,1085493418707771593),(1567,62569327548896197049720968),(1568,11806353092076257116189),(1569,4464621008333759127584),(1570,8486470663288825380998),(1571,1761433),(1572,8892375602350102446216),(1573,8560221605838170685575),(1574,8523427187534893187208),(1575,7416419867933875028103),(1576,5699797850618992513014803787415577),(1578,106114214838422),(1579,139103322128580),(1580,16980476129),(1581,87421308928120),(1582,544991084275998761),(1583,84121028665405),(1584,169333179818037),(1585,71335072983970160288530573),(1586,97867676246166),(1587,69822882502617717389164677),(1588,96718677692073663508422681),(1589,936859236700397701),(1590,42540184495352216030265569345459986601),(1591,14429528199),(1592,9335137989764381401245),(1593,127008962560169),(1594,206716307120201),(1595,981897982155882520),(1596,1013429776953188487),(1597,8449622215535994978509),(1598,1153060608801079458),(1599,77380587633858430155210914),(1600,1261024940040331286),(1601,6789194545579406164101),(1602,8560329707622726181017),(1603,1711436584387518493),(1604,12986944728737324982289),(1605,8560068465856640852101),(1606,127008291610825),(1607,8449626711987856973988),(1608,75566719199002082642485398),(1609,4612122919272651685917),(1610,8855473066865884733464),(1611,10330568530181138620424),(1612,118211594469529),(1613,1585320401457225760),(1614,756691058054692904),(1615,1126020867820241043),(1616,8412616123098266935360),(1617,8892402627796626940069),(1618,111225344864159682557190192),(1619,1008926177124515936),(1620,77378373754336014173970577),(1621,8154384229017440518280),(1622,945868635180155013),(1623,8855473069064907989020),(1624,8486403099393105141824),(1625,711654505246302225),(1626,968389931314954393),(1627,8560329705974398263431),(1628,119687567288493311217205314),(1629,137454926790818),(1630,801735302813237312),(1631,968362990125498500),(1632,9335137994714801275044),(1633,132506655170726),(1634,89464348029142593159110664),(1635,262474119257666047147497807878),(1636,968375086901149849),(1637,828750302635253896),(1638,1387177408666705956),(1639,238045945315336),(1640,207259619737608),(1641,1035946125621264518),(1642,126458267287752),(1643,14610298723676822274079),(1644,1035923583082487951),(1645,139103522553920),(1646,65894242622850079749456006),(1647,139103322169540),(1648,14765711493),(1649,139103322169477),(1650,12752191651),(1651,141304223498304),(1652,11806353092076257017881),(1653,968378385838686361),(1654,89464347903039054343864345),(1655,1035941177416278183),(1656,126035128889807458126962729),(1657,1035941177416278159),(1658,8486403092796035375156),(1659,11363757354888204820521),(1660,981897982156111924),(1661,855785095411523719),(1662,8620303887436636415292257262182408),(1663,1035947774888738918),(1664,8855162322339282550812),(1665,141300197097568),(1666,1085494517078237350),(1667,53199193144132843315757192),(1668,981897982156013608),(1669,1008892638462525536),(1670,8486403077402872586264),(1671,11806208974137992618001),(1672,6198808639032118452264),(1673,137454457053343),(1675,1085469776657326242),(1676,71637415024765417651994760),(1677,815235104430587928),(1678,52594619562868836421312662),(1679,1044949476249731207),(1680,139104396042409),(1681,1040435979876712617),(1682,810730955048255540),(1683,1040435979473903751),(1684,105016045478050),(1685,869298644079419554),(1686,62870636594528677679530000),(1687,1261048032200433681),(1688,58337681405931764137042065),(1689,3023169),(1690,1085487370991116421),(1691,981896882443313287),(1692,70126184003803232857030790),(1693,10330568511489306730504),(1694,7342632901535245418628),(1695,2150098845719631791801134055735300),(1696,4169292959169311350801),(1697,9445818456959310471328),(1698,77380144848956864352297136),(1699,123708011438200),(1700,1261055728781877273),(1701,828760199112368275),(1702,633883637574105654933947916441),(1703,111225344864159682556985361),(1704,11806425149670294814737),(1705,11806425167262682431505),(1706,1026930677142986857),(1707,702645111263600673),(1708,1157564208629350464),(1709,10268639260),(1710,1080995317645107374),(1711,1076464776895651990),(1712,1026886689295245349),(1713,123709488152769),(1714,851279296895164548),(1715,9334786668309637005398),(1716,1080989262948409417),(1717,8412724196295184293984),(1718,138001461330070),(1719,8412471985919958523928),(1720,8855193843688987762712),(1721,8855473075661977755750),(1722,981897982156275784),(1725,1044962121505898659),(1726,37783396443433098956505117),(1727,1139543209560785053),(1728,8264843959344669401113),(1729,1085497268072390820),(1731,132506520723619),(1732,633898146381217139946320740486),(1733,7084410015749225414812),(1734,1035942826683719814),(1735,12986944727638283509791),(1736,9224453027219920642201),(1737,29319919473864323226796049),(1738,123709018349728),(1740,15089945617330784911409),(1741,1026930677478531177),(1742,1080956277666685031),(1743,348489191548201966848297795505104807600290),(1744,8486529193585601749044),(1745,8486529178192438960152),(1746,8412417925680926089244),(1747,1035953269560516713),(1748,124809201172684),(1749,8560329680132989329570),(1750,8560329682881768399010),(1751,1080989265834221673),(1752,169329153237045)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2742456,get4 s2742456 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2742456 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x93c19888eb0f65 0x6dc3da808705ce 0x1b3c3c180210272 0x4b43d887a70dd6) (w 0x2bbc5c0885d0ce2 0x21cc2dc85f91606 0x5447c872f1112 0x7cc0f880110016)) (q (w 0x1542010c34f10ce 0x15c2096c35706ba 0x27cc568434f839a 0x44096455186ae) (w 0x16a41328dae825b 0x7d41928ad884cb 0x14842b641f583e6 0x21ce33688f890c3))) (q (q (w 0x21ee00880150016 0x1cbc31e826502c9 0x2c0c3b988f90356 0x6443d878f03ea) (w 0x59600580150022 0xf120fac12518c9 0x52a132c2c9036a 0x67c26f414b836a)) (q (w 0x219c317885495df 0x16b42e285c710ee 0x2c47c81f703e6 0x5920fbc011002a) (w 0x2bbc1df416581ea 0x2c00a838f076a 0x14842294aef8022 0x7dc4024b3f8a5a)))) (q (q (q (w 0x22243b9835711f2 0x1ecc43d878f13c6 0x54005801102ca 0x7de1d186a082cb) (w 0x9ac3cd87290c76 0x7da135c6af09aa 0x7de357841b0916 0x137c0eb8c810031)) (q (w 0x104c59f89890ada 0x31d43d886eb03ee 0x1d9431e826b0ed6 0x21ec3c7898d01f6) (w 0x4400a800b11f2 0x8443781650d5e 0x49457540219606 0x9ae0108cbe82cb))) (q (q (w 0x106e1f083df1931 0x2b7231dc5fd0d01 0x19b4476480585e2 0x1144223844b04d6) (w 0x14c4273487b8042 0x278e2e38b1e9313 0x23e2140c28115c5 0x8c42f4487b90f6)) (q (w 0xd0a2f4c5a70b3e 0x7744c34343838e 0x19ec6cf859e930f 0x18ac2ea865d0cf2) (w 0x2c9a56ec6ab17da 0x254403486e7058a 0x173c2e6890d1592 0x27841914ae38b52))))) (q (q (q (q (w 0x19e44e54b27809e 0x162c236885f1397 0x15d419b82f10b1a 0x35c2c6446d8256) (w 0x1f0c2ba8385082a 0xe162e4895081af 0x1d4449584270be2 0xc4403486e712be)) (q (w 0x16844868ac907ca 0x11b424584090b1a 0x24742ba80d71146 0x190a06bc8d507f6) (w 0x1e5c0118b910416 0x153455684270df6 0x125438387510f3a 0x1b9c162849b12ba))) (q (q (w 0x2b8c17d806914c2 0xcdc4868ac912a2 0x17442e785cd1146 0x23540cf80d70b52) (w 0x164c2bc88f71292 0xfec48e81030256 0x874014843881af 0x28642c4828d08d2)) (q (w 0x2be40268ad88053 0x1e3a105c2f1064a 0x30a21cc10d022a 0x25ec59840c380de) (w 0x11b61ae81ab0d0e 0xe5a24dc1bb153d 0x29c412343978536 0x126428b8564848f)))) (q (q (q (w 0x1bee03486fc8a9b 0x2942316c4130c59 0xd844fd46fd8356 0x32c24480c08f2f) (w 0x288451840c183a6 0x257616a8ac28913 0x25ee2528a990935 0x6124fdc2c51679)) (q (w 0x9c2528c5f90f82 0x286252bca5705ee 0x1a44a64a718a5a 0x14ec294800c9533) (w 0x2b262968d42953f 0x33b257cc361060d 0x115c1f54b3d8b96 0xd740d783c487d7))) (q (q (w 0x1ec43678c6088af 0x2e06298856a967f 0x2e4e01880d507bd 0x1c6a60cc1a31809) (w 0x18546a2471b8d56 0x1114226854098a7 0xe0c203800c9933 0x34562908cf88707)) (q (w 0x1a72159c2b30169 0x43c3d942ab8556 0x1c07c4d43822e 0x12cc25f8cf89a8b) (w 0x49c08f87b29aef 0xd3e265834e9af3 0x2e32510ca210ab5 0x2e360db8a470952)))))) (q (q (q (q (q (w 0x15c26c2cac307a1 0x2c6c6a64d979856 0x25745584b1b839e 0x12ec3c2495d959a) (w 0x37c60587b28f0b 0x26e2566c4d501da 0x31ec67c4d4d82c2 0x36be30688fc9b3f)) (q (w 0x13743d94db38a06 0x15d44458cb70262 0x16a44568cf50b96 0x10062008564996f) (w 0x1e6c67ac66b1169 0x368265bccb71b6b 0x32de65b89ef0f36 0x26346058bdb1a49))) (q (q (w 0x13546018d9f0a42 0x6b4166888a9a4b 0x20543f88c27115a 0x14a407680310f36) (w 0x303c3d983f717b6 0x349445884d509ba 0x105c6a184fa87ef 0xb3227dc7b301f2)) (q (w 0x37c3f88c27835a 0xc444588ad09f6 0x16242c785d10b9e 0x139c29d846f102a) (w 0x13541fb8cf90a06 0x300c69288b10aea 0x2b343f843f789aa 0xace24782b289f7)))) (q (q (q (w 0x16603080590d79 0x123e45685c51175 0x1062566c84b0ac9 0x33e2692cc15185a) (w 0x22aa6a1c4ad191a 0x1e6c4554d9f996e 0x119c5ba87649b43 0x300c68a4b759b42)) (q (w 0x22ac2338b7509aa 0x2dd42908d7696eb 0x34563568bec96eb 0x20540d68ad70fe1) (w 0x1d926bbc4d50a52 0x35dc5664db7890a 0x143c2488db719f2 0x2dd44588d9f08ce))) (q (q (w 0x2a40c44b759156 0x25b64b684f69aef 0x2dd645e8b7519e9 0x22f266ac44d19a9) (w 0x26fc45a4d9f8cd6 0x36de45e88590cd6 0x13fa395c6a90e55 0x302218bc667062e)) (q (w 0x368445e4c09898e 0x2ef26dcc8bd19ea 0xbb4654407f80fe 0x2db63188b6c977b) (w 0x2e92316c5cd0c59 0xec2024ba58d4a 0x59201dc4230856 0xa3c0524165837a))))) (q (q (q (q (w 0x15c45ba856c814b 0x48c1d48b4c880b 0x6840db88370fa2 0x47c18f41238326) (w 0x1abc202442b85f2 0x2dd62a286de969b 0x32a60ec82ed0195 0xf7a1e4c0f30791)) (q (w 0x1d94607898d01a2 0x35160078d449b77 0xce27380330a19 0x5ca286c1b7182d) (w 0x5ce16a8b291586 0x2d3445881230791 0x205462387f10326 0x64c5a688b1035a))) (q (q (w 0x22fa091cc470fe2 0x2054287851b1b6e 0x22b40328a6085ab 0x1f4424883fb0fe2) (w 0x2e7e33c8b9e94c3 0x12e46a184c519f2 0x15a424281df14c2 0x1abc3b2840501f6)) (q (w 0x32dc62384d509f2 0xf22530c123117a 0x298445882d5181e 0xe4c1ad42d58a1e) (w 0x6e41bb8ce9078a 0x31fc1588a1486b7 0x36ea158c6730d3e 0x143c530c4d517b6)))) (q (q (q (w 0x124c5d64c1790b2 0x33e635282b098ff 0x1e62378c6f11975 0x17e42dd86410f72) (w 0xfcc1a281808f33 0x16ee2dd8c30868b 0x1ee635186610635 0x227a061c4bd0185)) (q (w 0xe6e0de8b290736 0x11d244fc5cb0ce1 0x1f6409a4c6398c6 0x350e1c387fa8fb3) (w 0x1062649c1b31925 0x40469f4b7396e6 0x4dc15f8d3f81fa 0x1ec439d86eb078a))) (q (q (w 0x172c0cf889f0bea 0x3f408086bc857f 0xe4c1c886c09b6f 0x36f6208894e8d83) (w 0x844408d871af5 0x163454183dc9b7f 0x8dc1ef821b1b83 0x3942ba85a10b3e)) (q (w 0x21ec3c54dc39b7e 0x37166e0821b0f17 0x19a410b84e30b19 0x13c191869913c2) (w 0x15d46e282370b46 0x370c6df80e505e2 0x167a271cdc30c56 0x371410d83df0c56))))))) (q (q (q (q (q (q (w 0x36fe2ba80e51b82 0x1a42e58bef113d 0x84661888097df 0x253a6dfcdbf03e6) (w 0x138c6df894f882e 0x8444044e38aea 0xc7c1d081289b7f 0xbc4192831b158e)) (q (w 0xca46a58d3c958f 0x213a6a5c2f101d6 0x202445188d515c6 0x23fa571c5d1123a) (w 0x22543fd891d17de 0x202406b884e9b83 0x13c08d83de81af 0x86c10b83b10646))) (q (q (w 0x19b44a8421b85e2 0x371627185cd1b87 0x246a563c0e5158d 0x371627185cd1b8a) (w 0xc6a6e3c26313c1 0xbc46e38dc98616 0x138c2e68dbf0b32 0x16641788dc89b8f)) (q (w 0x279c1de4dc989c6 0x30d421349e78ce2 0x228c4868069077a 0x35f21dec9e71012) (w 0x22943f788130356 0xf941de82c51146 0x9c410b82910b1e 0xdbc6e4838f0682)))) (q (q (q (w 0x15d41a48dc706da 0xfec2e885cf0b52 0x17346df85991a96 0x228a1a0cdc509c6) (w 0x86c571436d8cda 0x16646a58ac703f2 0x86e27185cd1b7e 0x20b40d58c510271)) (q (w 0x35c07b80f518b6 0x2434034821b149a 0xd0433688091146 0x2b1c2e885cf05e2) (w 0x17346df85991a96 0x190a06bcdc509c6 0x1cfc2fb873d1722 0x8c24a83eb0b1e))) (q (q (w 0x2abc676817d03f2 0x1eb438487530f3a 0xf9433887b10f5e 0x247447f8dc1058a) (w 0x15e406b88950ff6 0x173c2d485750b26 0x16646a583fb0ba2 0x371427185cd1b7e)) (q (w 0x8c4a288d48047 0x36fc2cc8d4b158e 0x270a011c4e30b9a 0x17346df8023082e) (w 0x19b43fd402389c6 0x86e29c869481af 0x22521a0c66d1081 0x19b447f43bd8cda))))) (q (q (q (q (w 0x166615c826087d7 0x57239ec217191d 0x278418d8d270616 0x8dc6df82f10cf6) (w 0x3d42238237156e 0x138c2e68dbf01ee 0x1cf422480e50046 0x2d1a0aec57507ea)) (q (w 0x85e1ce8367042e 0x4a185c19f1019 0x8dc2d386351396 0x15d4178815d0046) (w 0x57608a8ae88047 0x8c39ec0f70f15 0x8e07284e30b9a 0x38607080f10f15))) (q (q (w 0x2432271c5030b11 0xe165dc88a3070a 0x247a39fcd6d0d45 0x14ec6a249458cda) (w 0x2fd24e5c66709ce 0x351220ac237082a 0x279e26b84e70a52 0x2b1e06f80ed0895)) (q (w 0x2b8e290852d1a11 0xaa2574c36d1129 0x116c36f42a985ee 0xf141df868b0536) (w 0x2232002c0051736 0x217446488d315ba 0x22042e987e488b7 0x19ac43b468b8042)))) (q (q (q (w 0x16cc13e468b8d16 0x267a43bc0210b7e 0x4b4577488183aa 0x21dc33887b10e76) (w 0x1a2c4338aa11112 0x2d4a096cb0310ba 0x326c2af85630a22 0x219e1958bae8d17)) (q (w 0xe8c61d86af1681 0x14b442f486790ce 0x53c0c648778a42 0x24d60898934829f) (w 0x9f24cfc1730195 0x1f946df40218042 0x1f966c38dbe84fb 0x2b52550cd9d1ae5))) (q (q (w 0x17440984ad58a5e 0x10e608c84388263 0xf22577c1f11725 0x72c3dd43c981ea) (w 0x2d1e2968b7e9683 0x1d625a9c5dd1909 0x19e456047598d4a 0x1e162ec878496ff)) (q (w 0x24d210bc39f042d 0x1a943ab439f838a 0x24d62db8a588eaf 0x2ed252cc1bd15d5) (w 0x114c5d84aeb96a6 0x5ce0e9817288a7 0x1f624a3c1a1128d 0x6ec4bd47d98256)))))) (q (q (q (q (q (w 0x24e0cb80928377 0xafa4bdc5c319f9 0x2dc400242bf80d2 0xe3611d838c800b) (w 0x2d4e48785b31285 0x2dc64a185ab1271 0x250a5c8c4c50e35 0x171c4464b938b5a)) (q (w 0x2e4c4a94b9b91a6 0x200e2f588029727 0x2fb25d7c3ef1b5d 0x250a5d8c6ab0cf2) (w 0x278458345b58b6a 0x27064f089c0960f 0x2ed61d1812d13c1 0x168261ac57f0e35))) (q (q (w 0xa9e32e8a39054e 0x314640e85b31049 0x321648785c512a5 0x27b2647c00d0f15) (w 0x140434249ed8d56 0x5a619281689937 0x35d2061c0a10185 0x3012676c5210a5a)) (q (w 0x1643874c05835e 0xdc61b88bfa80b3 0x28e2662c5c31989 0x14845e84cfd8c6e) (w 0xb0c4ca4d7389ae 0xaac56582ee932b 0xe8c1e983cf0506 0x2b2e33c869e8557)))) (q (q (q (w 0x15d43e183f10051 0x361e0d086069afb 0x34661f78d190b11 0x313a5fac3fb17e9) (w 0xbc418f4c4f822e 0xdee1bd8bcc9b3b 0x4e25e6c0231229 0x27b2388c1330e22)) (q (w 0x11cc3114daf898a 0x311c45742938526 0x212e42588bc8c47 0x22f41d1874119e9) (w 0xb540918a311176 0x48c6da88ac8247 0x22f465b884b117a 0x1e7457886448247))) (q (q (w 0x1aac20242d58f5a 0x212e3558be2880b 0x21222bc2c908ad 0x48c458408583b2) (w 0x36d65c588be996f 0x1eb44bd806909f5 0x36e445685bd0ce2 0x21a227dc8bd1156)) (q (w 0x229c27d88b109aa 0x22ac31e85791b6a 0xf2227dc8bf117a 0x11b440a84d51816) (w 0x22ac6238c170fe2 0x13ee45e84fb0bf2 0x16f645e8da11169 0x3ec3b4898d115d))))) (q (q (q (q (w 0x1a43d886eb026e 0x22f42de88ad18ea 0x48c5a688b08b7b 0x1fc42de81931156) (w 0x13ee27d88a7117a 0x13ec2dec7690c45 0x3ec2c144fb9b3e 0x101626a84f9080a)) (q (w 0xb6227cc3e51269 0xd7449d42d985ca 0x146c4d045838366 0x284a311c1b306ba) (w 0x319a3b4c49307fa 0x23d461148b5841e 0x5fa47ac8a7102a 0x22f20bfc5d10422))) (q (q (w 0x1e45ae49359156 0x24d427f84170f66 0xf0c15b82c90fa2 0x22b463a87b10e76) (w 0xbe44f4885901a6 0x67c45d8321071e 0x315445385bd0fe2 0x292c45e8997106e)) (q (w 0x25ba2dec231063e 0x34c2de8231116a 0xac10c40d390b2 0xb74143842d011a) (w 0x8440bf8251189a 0x31cc2e8804f1b5a 0x1654346402b8462 0x229c45d808d98ea)))) (q (q (q (w 0x5fe45e82db05be 0x19b44578adb196d 0x229c61d8661117a 0x9442ea88bb011a) (w 0x1e43f887d102fe 0x3ec11888bd00fa 0x22aa10cc8ad01a6 0x1f440bf87f10232)) (q (w 0x3ec118824f05ba 0x22aa0bfc8bd01a6 0x8642dec7b3023e 0x34c456817f0086) (w 0x10c2de417f917a 0x49c1354219917a 0x28cc45d89350856 0x8c40bf820f0432))) (q (q (w 0x2efc138417f81a6 0x2784691866105ee 0x16f20bfc85902fe 0x175c3288dad116a) (w 0x2164069802b02fe 0x20da015c231117a 0x3ec45e80d38f4a 0x27846d585590646)) (q (w 0x273c3f8823110b2 0xac19588a70476 0xce40bc826082ff 0x99405d83c3054a) (w 0x19416481b50b76 0x322c3e884a7011a 0x8c445b817f04e6 0x1e743d886d90e76)))))))) (q (q (q (q (q (q (q (w 0x273c3f88c750f5a 0x22f419588a70476 0x2366dc88ad0056 0x191a05dc3b50e7d) (w 0xe4c31485fb092a 0x36dc1e1879319ae 0x189405d8837033e 0x8c42c988a9116e)) (q (w 0x1eb43ce87b10e76 0x8ec4e787f118ea 0xac45e832b114e 0x5e607d8db9115a) (w 0x24240c1819f1399 0x190c45885f9117e 0x1ec439d8179194a 0x1fc463a87ad0f3a))) (q (q (w 0xcac453823b139e 0x36e4456802b117a 0x12ac3398bfa82f3 0x22fc1a4834d102a) (w 0x1be41bb85f5040e 0x1ae4361870f19ae 0x67c08080fd1b6e 0x1e0c3d8873b1152)) (q (w 0x36e44568c750f4e 0x22f411d89cf0fe2 0x5e415e82c1116e 0xcac45388b30036) (w 0x13fa0bcc8bb0056 0x319405d86670b2e 0x2ec0bc88368177 0x22ec046823101f6)))) (q (q (q (w 0x494069408d9166 0xcac453808d131a 0xac11d89cf0fe2 0x35e44c6408d917a) (w 0xf2447a408d811a 0x1ec439d86a3071e 0x197420b88bf0ce2 0x2c5c3158d051a42)) (q (w 0x1fc41958231011a 0x22f411d802b139e 0xac1fb88bc8057 0x123c66189ee8057) (w 0xac455408d917a 0x22f41188db9011a 0x2363578b7e8057 0x1b2205dc51b17b9))) (q (q (w 0x2862069c2711472 0x2dbc542417988de 0x22c409188a70372 0x311c3f88069080a) (w 0x48c2ca889e8247 0x16743514123917a 0x48c456417f89fe 0x22cc27d88bb1076)) (q (w 0x22ac44588bd07ee 0x22f467a802b117a 0xe8c65a8ad68057 0xda44ae82aa8247) (w 0x101c43342078d5e 0x86656d8d630cc2 0x2e02135c5cf1af9 0x11345cf42ab8382))))) (q (q (q (q (w 0xf0e2468cf286d3 0xf2648e866b1799 0x30d21b3c3670055 0x31b21fbc4c50ba6) (w 0x14421d4405898a 0x6842a486fa891b 0xb841d2814e891f 0x6ac53443a59652)) (q (w 0xd1421d44ab8eba 0x2042eb84fb881a 0x16565c7878a8ab3 0x3cc2cbc0e30f15) (w 0xda45a383828b3b 0x36fc4948d0309ee 0xd4418045bb89aa 0x17ee0eb8c068b7b))) (q (q (w 0x1e2a314c521130d 0x194607580dd189e 0x1942346c40b0869 0x36fc39543338666) (w 0x1ae6077802a8ca3 0x24fa364c66d1235 0x47c39e46d98cd6 0x36fc10b8363024e)) (q (w 0xaa37cc9510d92 0x82c01546fb81ee 0x1cac37d878a8e57 0x1b6239fc02b01ca) (w 0x40c48d87938302 0x74c3f08a4701f6 0x1bac36785871056 0x242c4a986710f62)))) (q (q (q (w 0x1a4a3d2c9511142 0x1b3c45082fb0ca2 0x1cfc3d286710f62 0x1a4e4948951100e) (w 0x1944135840d0d91 0x242c3498ae71542 0x194639f895105f6 0x19b448d81190f25)) (q (w 0x194648589510ca2 0x1a4e485879312a1 0x47c3c585590db1 0x28444a88dbf0d26) (w 0x1b24328890b09aa 0x3cc3c5455992a2 0x20ac2068abb1742 0x246c33589f7127e))) (q (q (w 0x254448589530cda 0x1b22328cb8b1252 0x2d62199c9510666 0x228469583991376) (w 0x24a46df800306c6 0x201c37c866d064a 0x1cf2199c9510666 0x394336891b024e)) (q (w 0x1944015833312a2 0x246a199c90b0ab2 0x19b4199884d16be 0xc94015433392a2) (w 0x14402284368733 0x10342f1843e8ab3 0xfcc25c8b3b004e 0x2e6464685ba8ca3)))))) (q (q (q (q (q (w 0x16ee11d85530ca2 0x16ec6b989af1731 0x1ca450884dd0f16 0x47c3c545bb89aa) (w 0x16ec48d4651824e 0x86436445bb9b86 0xccc4a885bb1142 0x101c3b242199216)) (q (w 0x16ee33687d48667 0x2f4a349c4091265 0x10c19046d98bb2 0x174c43546f9808a) (w 0x1bb6376802a8e7b 0x13da39fc66b1209 0x197c610879383ee 0x1e961d18adb0e82))) (q (q (w 0x110a07ac0f50055 0x3bc40547b38a8a 0x1f46336891481df 0x13323eac66d1225) (w 0x178406944cd890e 0x1c7e38f8bb28fc3 0x1fc607980e310f5 0x20564bd86e7170d)) (q (w 0x25b2235c46b0999 0x15ca266c6350826 0x75c10345738982 0x80e1628202906f) (w 0x1afa2cac6510b29 0x20aa35fc0691036 0xa8c3f8485981e6 0xdee1d1837a90cf)))) (q (q (q (w 0x1bfa001c0030055 0x40c247403f807e 0x80453f8134891f 0xe8467d46ff80d2) (w 0x229e07488129117 0x32454c51b08d9 0x2902292c5350a4a 0xd447f48ab93e2)) (q (w 0x2a7c5ed48ad921e 0x22c64f98686915f 0x1e2a459c2c91b25 0x18d435048b5822e) (w 0x22d645a8ba2916f 0x43e45a810f1745 0x1fe2326c64d0195 0x140428f48b58f86))) (q (q (w 0x14f440f48bb8ac6 0x12b463c8cdc917b 0x345ef48bf8972 0x241668888a491eb) (w 0x2232484c2c5154d 0xd7440f4905920a 0x4c6474933918e 0x7542b94935802e)) (q (w 0x15ce00988f483ab 0x231c48d85831225 0x20a247ac91f103e 0x14fc49a48298e76) (w 0x14e449a453f8a56 0x13344df85398a4e 0x24fe25c89349277 0x1c7e1ab871f05fd))))) (q (q (q (q (w 0x255e5a489570f11 0x25761b089f30d05 0x240a4b6c1951519 0x6ac3e3490395ea) (w 0x10fc26c88be8f8f 0x25be1f88d7317a2 0x34e20eac53503a9 0x149c019453587e6)) (q (w 0xdd401540338cea 0x146c0d88a2286eb 0x13dc2458a148ceb 0xea408e86ba92f7) (w 0x1d8235dc1bf023b 0x63c025898781e6 0xe8c092811d172e 0x229426a851b1026))) (q (q (w 0x36dc099411d9716 0x4724d0c54b0eb6 0x229428d8813037e 0x204446d411d9716) (w 0x26821c2c5a9070a 0x25343d880610dd6 0x1fbc08e88350ce2 0xdb444a812309aa)) (q (w 0x14045c588a50a2e 0x227444785550aae 0x215445183851126 0x66c45387ee9023) (w 0x286c32b48a78342 0x2ef41a48ac30c66 0x1ab442a851b1026 0x2e2c45249a185da)))) (q (q (q (w 0x158c45084911342 0x32243e788a70c2e 0x1e9c4b288110746 0xe1433887af0efa) (w 0x2046451889310aa 0x20d41b6811d1129 0x3cc328411d9022 0x3272453c98d1023)) (q (w 0x135450889a181e6 0x204c1b68895135f 0x4745c588a50a36 0x1f3c1bc8bbc823b) (w 0x228425286ad160e 0x21540d08a31159a 0x19c43d7877d0746 0x48c3f7436d9146))) (q (q (w 0x21541c2811d06da 0xdb645189af1126 0x1e243e780a9130d 0x63c09188a10fde) (w 0x6fc09283e90d76 0x1ebc3be836d106a 0x21544d783850ce2 0x47608e83a31146)) (q (w 0x82c08f80f70ec1 0xe8c4fb802b06c6 0x4744098b8b114a 0x476590802a81ef) (w 0x3de45180f70779 0xadc44c88c307a1 0x1e7432086450bf2 0x224c1c28c750f5a))))))) (q (q (q (q (q (q (w 0x342425c846508d2 0x189461284911856 0x2dfc34f865d0d42 0x81c19283a30d5e) (w 0x229442a81d70c7a 0x228c07b88971716 0x3dc6ca88968247 0x30ac571856c840f)) (q (w 0x3dc44b86af0746 0x1e6c1de4207840e 0x19ac44d420b9146 0x228c105c20b064b) (w 0x3ec3b1889486db 0x1d4c5768d3b0852 0x129c3d887af0dd6 0x224c5dc8c7514d6))) (q (q (w 0x204c31e88a306da 0x1fbc1dc8ab50246 0x81c0ef87cf03ba 0x2ba2091c0f7112e) (w 0x228407b88970f4a 0xfdc19242078246 0x225c09188a1040e 0x3de451885501ee)) (q (w 0x48e46d862d1b35 0xaa103c4171341 0x1b3c42a89c317ee 0x3dc44686710f62) (w 0x81c40984171146 0x12103c8a3077a 0x215467c40059936 0x81e103832486db)))) (q (q (q (w 0x2e421c2c3f110ad 0x2aec3b043f78ba6 0x32aa232c4d5195a 0xfb423284e70086) (w 0x13543948d09157a 0x303c47344659572 0x32e400e86bc8973 0x29cc419810501fe)) (q (w 0x1ddc36681330272 0x763658a970dc6 0x2252316c35713ad 0x5ac0c744b98972) (w 0x17f4516416b8322 0xbd40154191893e 0x17f62888a3485eb 0x1a5a394c3b51595))) (q (q (w 0x6ac13a46978d66 0x94c18682568ec3 0x1e9653786068ec7 0xaf419e817704c1) (w 0xdfc55383bf0eba 0x1bcc0b386eb0e76 0xaa0bbc35d0356 0x3c4015420d841a)) (q (w 0xdce1b9802a81e3 0xaa07cc2fb01f1 0x39401540dd81ba 0x3ae075802a81cb) (w 0xaa186c30d0055 0xc9c01543318662 0xca6194802a864f 0xaa178c2f10055))))) (q (q (q (q (w 0x84c01543098612 0xcde17d83368427 0x88210ec2fb0439 0xbec111422185f6) (w 0xe2617d83888447 0xaa1c0c3810055 0x293401547cf9316 0x230e585802a90af)) (q (w 0xaa1b7c36f0055 0xbec1c548e795f6 0xd8e1b1802a8717 0xaa4c3c2fb17e5) (w 0x1db4015498b9386 0x25664ac802a8edb 0x249a4ddcd1b0055 0x18e4015492785f6))) (q (q (w 0x1d5e3ab802a8c73 0x362a01ac2fb0069 0xbec5a549bf85f6 0xa617d80289387) (w 0xaa4e6c2fb1ac9 0x8c0154805900a 0x85e10b802a8047 0x272a401c2fb1005)) (q (w 0xbec63149cb85f6 0x275e17d89e6939f 0x3512070c0e10055 0x352c01549e785f6) (w 0x5a60b4802a93df 0x9aa4f8cd9d0055 0xf24015426b85f6 0x3be077802a8793)))) (q (q (q (w 0xe12456c2fb1159 0x1d8c01542fb85f6 0x91456984288057 0x48408d878e870b) (w 0x27ce0ca82cc8ec7 0x284e294853b1269 0x365a50dc0691529 0x1692519c3a30d5e)) (q (w 0x18d432e86630f0e 0x23e23c3c41301b2 0x2cc2520c06f18d6 0x12b449f4a019402) (w 0x103433184f6895b 0xb2451e462f8c5e 0x1bec47c493f836a 0x352446a4a4b81ca))) (q (q (w 0x12442548d2c949b 0xf6e07983da94d3 0x198c07689cd0b1d 0x9c1ef49cd89ce) (w 0x136445f843513ce 0x35cc5e883f112de 0x3384425878a92df 0x29ae26e84d51422)) (q (w 0x114e229863d1269 0x234a539cbdb1385 0x19ac22942198432 0x1484296833310ee) (w 0x704567445394d6 0x29ae33c869a8383 0x247a216c42d09ed 0x78253fc85116be)))))) (q (q (q (q (q (w 0x15a42b882d90a4a 0x180c30a84bf0cae 0x99c32e85a70826 0x2c1c5f686a10632) (w 0x217431586ab1762 0x47c0938773024a 0x15ac29288168b4f 0x10a40c981950922)) (q (w 0x1ebc3758753026e 0x23140348c750f62 0x3ec1fd840d0826 0x47c0938773170a) (w 0x169c5cd888d11a6 0x19b4463866b119a 0x8c00141378256 0x14966c388d48853))) (q (q (w 0x149446481370ec9 0x1fcc5c280fb1736 0x205a09bc8d50232 0x1ec43758c8101e6) (w 0x2b745c286510ce2 0x154c22d85c510ba 0x8ec549862f118a 0x311c07d87f311aa)) (q (w 0x169c09b445b931a 0x277a09bc98d08b6 0xdea22dc40d0bae 0x17642c4437b8d52) (w 0x246a1f7c3ef0c1a 0x1d4c3d88709071a 0x172c3d6879d0f5e 0xd5445e891e8a4b)))) (q (q (q (w 0x84c2c845a786ae 0xb5c1e646038bba 0x34d421f42d78d5a 0x3a440f462f8bb2) (w 0x22f61d1874090bb 0x247a549c91b0b76 0x2a4c4634a8f951e 0x169c4634a93923a)) (q (w 0x10dc2058ac6952b 0x1f9406f807f07e2 0x10742ac89ee953f 0x10fc2e784d5153e) (w 0x1f9403f83f1086e 0x2c9c20e49ef81be 0x2a9e28d88b09543 0x13844e7861b1541))) (q (q (w 0x15cc20e855913de 0x10fc21b85cf153e 0x198c33383f115ca 0x1f9403f84d509ae) (w 0x6cc500455981be 0x163c0fc8a0a8c37 0xd8428d88b10bee 0xfc44aa892b105a)) (q (w 0x1f942ac88bf0cc6 0x1502458c0df09ae 0x26a454b49ef88ce 0x444427819b0a92) (w 0x186a4d4c51b06c2 0x287c24d461b86c2 0x22c607488b08937 0x16ea505c4850019))))) (q (q (q (q (w 0x15cc257848504d6 0x135c2ac84d508ce 0x189a135c8b101be 0xd8436546278576) (w 0xbec2e785ba943f 0x9ae45884d504d6 0x10ec23484850ae5 0x198c1f885dd133a)) (q (w 0x37c3f2807f09ae 0x289450542fb8ab2 0x22c6331843b130e 0x14e423489cd0435) (w 0x86e26b865f0ae6 0x197c27089cd0d29 0x26441c7873089c3 0x1e8439d8a150d46))) (q (q (w 0x25443f182c70c8e 0x17dc2dd88a31256 0x86c24384b109c2 0x22c42d485d90b9e) (w 0x197c1f8826b0cfa 0x22fc248807f09aa 0x37c26b87e50ab2 0x247a03fc6b905f6)) (q (w 0x24d210dc81f143e 0x35cc2968c7916ca 0x1e2c0398bd107e2 0x9ae03f80ed01be) (w 0xb217dc4b116c9 0x307a016c4370096 0x45c4d944e18b9e 0x2122acc5bb022f)))) (q (q (q (w 0x13842ac4731866a 0x37c3c5855980e6 0xda2458c3f101da 0x134c39883698d6e) (w 0x326423389ef009e 0x17745758ae50876 0x9ac08b807309c2 0x2f4407680df0f16)) (q (w 0x1cc61f8807f01d2 0x287c0cd85491355 0x24ac4168955109e 0x247409f8189117f) (w 0x264404283689323 0x14e426989350a16 0x1ae4242804f0096 0x45c03984e10a1e))) (q (q (w 0x3b406f878b04d6 0x124445883f101d2 0x12e03f8bd108ce 0x23540ec8d77117d) (w 0x2554285861b1352 0x143c29c84d3126a 0x254449584670922 0x2352042c8a3105a)) (q (w 0x24c1a483550c7e 0x17dc379879d0c4e 0x15845ce87810ef6 0x6c416389490a92) (w 0x24c543884e8127 0x326424387e30ce6 0x228c04284770962 0x24ac4a88941105a))))))))) (q (q (q (q (q (q (q (q (w 0x1244025843b0b52 0x143c35c812b03da 0x22c448e807309c2 0x37c3c5826b022e) (w 0x1fc0748bd101da 0x1592025c73107e2 0x1f8c3bb84a90362 0x143c0e2802d143e)) (q (w 0x764016408580e6 0x21445f84a90fc6 0x14e44aa861b11aa 0x24ac4a8882d1146) (w 0x1cc402584370816 0x9ac08b88b1123a 0x1ae406f878b00e6 0x143c07680e907e2))) (q (q (w 0xf7a016c07f17a2 0x12e21f843500e6 0x21607680df11f1 0x10ec2078a171239) (w 0x1764042807309c2 0xfc42ac802d07e2 0x1504044892680e7 0xf7c22883e30876)) (q (w 0x12c23384c500e6 0x2f44076802d0bb2 0x37c03f86b901d2 0x138a016c3f10fca) (w 0x12e2a08da90c16 0x1ce324864f0d35 0x2f041268249063d 0x22c4e180d500e6)))) (q (q (q (w 0x12c284802701f2 0x119c26284c9095e 0xb41f8843b086a 0x2bbc5eb40738bb2) (w 0x150403fc4d70a12 0x326420e87c3175e 0x24e3358824810b 0x12a06ac66b1001)) (q (w 0x17641f88c1b12e2 0x27dc5b48117987a 0x24e2a9840d0126 0x2a3c30588fd0b75) (w 0x1cc1f8866d0126 0x6c62978be48127 0x24c0d8808500e5 0x93635a8404810b))) (q (q (w 0xfc447686930b75 0x9c04543699ae6 0xfc4126857103be 0x1ad43fb84c5005a) (w 0x14b43368368849b 0x92c10e4085810a 0x1016335892286d3 0x214229840b881a)) (q (w 0x20b2042c0730126 0x16442fb895512ba 0x36ec2ec83f10062 0x21422981170fca) (w 0x11145d7841c8127 0x1f042fb8184822f 0x2be412586cf0caa 0x93465188d5043a))))) (q (q (q (q (w 0x10bc0138c990916 0x17641f88d39083a 0x20b404980730a1e 0x616042895503f2) (w 0x102443b807f0095 0x1cc08b85d9030a 0x195203fc093010a 0x122c69c8ca306d2)) (q (w 0xd2c01a8b4f0062 0xfc403f89710c16 0x247401680730bb2 0x28f203fc093010a) (w 0x1aac32c85f7056e 0x122c12688d50356 0x10744aa842f1932 0x1f0c66085911a72))) (q (q (w 0xfc4404882d00fe 0x21403985d9005a 0x1ce01689e70126 0x198c26c809501f1) (w 0xb41f8807309ce 0x307400940738bb2 0x261c1f083ef00ea 0x3cc071866309ae)) (q (w 0x17641f887e509ce 0x12bc346407f80e6 0x275447c40858026 0x192404582490b4a) (w 0x10d450485890992 0x38c1ef83e30876 0x14a4042802d0fca 0x1764039807f0a76)))) (q (q (q (w 0x9c317408b87e2 0x1cc03f85290116 0x1fe07a807387e2 0x10d427384c50095) (w 0xf7c223844b07c2 0x1cc07285d90fca 0x347a025c07f07e2 0xfc402580850976)) (q (w 0x12e2ec80730df6 0x2162c8830d1a79 0x1f942ec86fb0cca 0x22e1f8807301ca) (w 0x142404586490d35 0x176437d84511a3e 0x1cc27380e50fca 0x22e02584d707e2))) (q (q (w 0x347c045864f0109 0x176437d84510cca 0xfc403980e50fca 0xc342c840858096) (w 0x32cc0d287dc8117 0x2d22049c1930312 0x24ac3f1809314ce 0x1042dd88831012)) (q (w 0x302c042843b0086 0x35cc03f802d0aea 0x135c273850b0a1e 0x114468f84c90922) (w 0x3943f286fb0096 0x1fe1f885d900e6 0x2162078c6f0875 0x1fc50483090cd1)))))) (q (q (q (q (q (w 0x12c26b84e70a12 0x12e2ec83f100e6 0x1f6a039c66d103d 0x1fe33687fb036e) (w 0x24e26c84d70ae5 0x19a204ac04f147d 0x39447c411785ea 0x6263e18a16830b)) (q (w 0x6e463483970789 0x19bc48e424986ae 0x35cc25682aa8497 0x67c495882d109e) (w 0x12c46a81b90356 0x256a126c02d1012 0x35cc25681930a62 0xbd6126804b1256))) (q (q (w 0x213c1268d471255 0x202417a882d032a 0x1bc17d42f5805a 0x2bc1d2882685f7) (w 0x30c04943098962 0xc2450984e70fe2 0x25441f887e501c6 0x1f8c12681930096)) (q (w 0x20b40d0884f036e 0xb440482f5035a 0x1ec0378596849b 0x255c44142f58096) (w 0x14c449580e301e6 0x202402589510a1e 0x251a184c7e3005a 0x256c49543698952)))) (q (q (q (w 0x12c4a88369072f 0xc245e7891d0fc6 0x213c016880905ea 0xda61b4891c8613) (w 0x38c07988f9010a 0xc2425684331256 0x12c4a883f1109e 0xbd43f1802d1012)) (q (w 0xea40b54085889a 0x38c07988f90162 0x38c07988f90086 0xa45044085810a) (w 0xa602583f1144a 0x12a43238b371691 0x17dc1cb80b1858e 0xa42d48433139e))) (q (q (w 0x1d4023880907e2 0xbd43f1895111f2 0x284c07180f31106 0xb407a804b010a) (w 0xa44eb89348053 0x23e407a802d07e2 0x12c04280e301e6 0xa43318bd08053)) (q (w 0xa602580851426 0x2554042c3571401 0x3cc27388830a7a 0x25441f8866301c6) (w 0xbd646a824d0096 0x228c520849b0fc5 0xd5c21985dd0862 0x14f449589551432))))) (q (q (q (q (w 0xfc428785310a76 0x38c17a88d50096 0x11419b831e85eb 0x1fc4333804300ea) (w 0x25441f882f509ce 0xbd607a802d0096 0x1f8c0b78bcf06d1 0x6fc0e9892b109e)) (q (w 0x254417a802903ae 0xa601688090096 0x25540b7c035142d 0x4e43718a1f03a7) (w 0xa44168055049a 0x292a17ac02d1012 0x52a184c8a300ea 0x2f21b4c7350dca))) (q (q (w 0x255c37381630dae 0x12a41b482650272 0x1bc0c240bd858a 0xc2405e87e300f6) (w 0x20b402a824d11aa 0x254401688090052 0x61205ec2f50096 0x85c1cc86fb0df2)) (q (w 0x2f605e82f50fca 0xd2c0b1c9f712a9 0x34448e84fd080e 0x2f3c014882d01ca) (w 0x1e2a0c2c0bd123a 0x2474013818518de 0xc8205ec04b017a 0x213a0c2c2170732)))) (q (q (q (w 0x1b940978103076a 0xc8c1c78c050e6a 0x1f8c178818511aa 0x1e2c0378043008a) (w 0x1f9401380f91106 0x154126802d1012 0x24740258029105a 0x11605e892b08a6)) (q (w 0x202402a824d131d 0x315c4aa8361005a 0x394014882d09b2 0x2f449583f1008a) (w 0x11632883628053 0x12c37d80e50f15 0x1c1788d3c817b 0x1f944c587e5001e))) (q (q (w 0x4be2e78a16801f 0x4bc21d4217923a 0xfc45e7891d001e 0x138450b400f8052) (w 0x135437d88f9123a 0x99601483f109b2 0x2fac2c4853902f1 0x19bc4a085750b9e)) (q (w 0x3e025800f07e2 0x24740bcca110179 0x23e2007c265001e 0x39401586fb091a) (w 0xae2378621050e 0x39437d8c4b11f1 0x180c01582658696 0xa402583f10bba))))))) (q (q (q (q (q (q (w 0x1440c288d48057 0x20b421d846d009e 0x39407a86fb11f2 0xfc43f2826512aa) (w 0xb4404804b12a2 0xac451850f0052 0x3c1f8808b0bee 0x13540bc402b825e)) (q (w 0x622015c02b123a 0x2f3c48e800f061a 0x85c21f400f8056 0x24ac6b98453095a) (w 0xae014804b07e2 0x3a00ec1910039 0x285a045c02b02c6 0x4be2ee8a190aea))) (q (q (w 0x1c420b1c04b07e2 0x150c2218a970dd2 0x23dc4a4819108ee 0x24740b188a3146a) (w 0x20b4509853b0666 0x93401688090116 0x2554015804b12a2 0x29a2045c50f001e)) (q (w 0x1f8c5c180af074a 0x21e43c48565109e 0x2bc52387e282c7 0xea40c5818d01f6) (w 0x19bc2014179837e 0x50c0bc884f12c2 0x1d2c22185430a0e 0x252447b861f0e22)))) (q (q (q (w 0x228a0a1c96308ee 0xfc420f8143025e 0x58c3ba87810dd6 0xa40158333123a) (w 0x25440168809049a 0x259431d87e50096 0xccc48e81630eee 0x23544168a130a76)) (q (w 0x1f94045835706c2 0xa4126802d1012 0x2554015804b12a2 0x72045c50f001e) (w 0x7244cf882d06c2 0x764a4880911ee 0x1adc3048637161d 0x1df43c487e3003a))) (q (q (w 0x213c1d886810f7e 0x25442a989690a92 0x20b200ec80912aa 0x104400e851b0b3a) (w 0x346423984690bee 0x1f0c50c8589051a 0xfc43f285750b9e 0x25540258029049a)) (q (w 0x22c5e7891d001e 0x247450b802d0056 0xd2a00ec08b179e 0xa600e8bcf0666) (w 0xa4015c16f1239 0x3e016800f003a 0x366c0918db31a11 0x34465f402991b6))))) (q (q (q (q (w 0x2b8c4c68c3317b6 0x21545dc81230052 0x15a2045c4d508a6 0x342425f80d18d56) (w 0x13546018ae31762 0x72c2b54123864a 0x204c2c388a4825f 0x302c4c589a10066)) (q (w 0x15ac26089350eca 0x215409987d90326 0x2dbc571845309aa 0x19c43d886cf0dd6) (w 0x48c62387ef0116 0x135460183248117 0x1aac5f8408b8116 0x22e04583bc8247))) (q (q (w 0xd5c04589ff112d 0x224a0a1c0f7111a 0x144436f89af18fe 0x2ecc34282790a2e) (w 0xddc1e283bf0536 0x225c447889d034e 0xd5c33688950116 0x50c40980f7111a)) (q (w 0x2ee20b1c7770e66 0x2d7c41a40298052 0x58e336889502c6 0x15ec2fb8bc51131) (w 0xbfc5d9889b03f2 0xd5c338866b0b52 0x58c4e980f7111a 0xf1413c8bb282c7)))) (q (q (q (w 0x31fc429416f86ae 0xd5c5d986850492 0x1c5436d872d0372 0xa6c447889d0d16) (w 0x5bc6348357078a 0x3dc44688970372 0xddc588883482f3 0x82c4494185911a)) (q (w 0x1fbc0dc818502f2 0x1ebc39d877d01d2 0x50c40981630f62 0x22c44b80f7111a) (w 0x50e336889509aa 0xf633882770079 0xa633680291129 0x27fa0a1c14301e9))) (q (q (w 0x3dc0a18813120a 0x50e33e808b112e 0x29c3cd86790051 0x2234438889b071e) (w 0x225c33880f70cd6 0x19f433688950116 0xa60a187bd0f52 0x366c5dc8c2d1341)) (q (w 0x19ac44d8671135e 0x1ef43d480291026 0xa633688950286 0x6e4103825b09fd) (w 0x2f2c1b6888d1772 0x14f4045889709aa 0xa445280e90fde 0x97a045c66d112a)))))) (q (q (q (q (q (w 0x1d720a1c36d16da 0x1ec43758abd01f6 0x22845dc8c75040e 0x229433688950286) (w 0x22c40988930052 0x12e2045c0f7111a 0x22e04587ef0cda 0x103c019c0330705)) (q (w 0x22945b3885508ca 0x225426a808b0052 0x12014c8a30cda 0xf12002c47906ae) (w 0x2472045c0b70172 0xa205bc90d09e6 0x6e455240b9866a 0x234c403892912a6))) (q (q (w 0x113422484d081ef 0x16cc02587f88287 0x2d6a0b1c5931b46 0x19420bcc35d0332) (w 0x7e44c683131906 0xb74336871f0ff6 0xd5c5ad81a30f8a 0x1fcc1da87e9071e)) (q (w 0x8c43f689e10746 0x3d41ab88910052 0x17e40bc87e70c7a 0x1fcc1da87e90ffe) (w 0x26320c2c38f0746 0x27ec01481310ca2 0x1fcc011863d071e 0x35c0c284410746)))) (q (q (q (w 0x84445a413181aa 0x276c64a8d710b8a 0x1fb44f0863d0262 0x1fe420680d68263) (w 0x35bc2df82311a0a 0x172c01441858ffe 0x6140258b190ff2 0x6140b18800830b)) (q (w 0x2dd20b1c131100e 0x1f9a0c2c68b18fe 0x14143fe418981ea 0x6240bc88710bee) (w 0xe8c3f9838f05b2 0xed43f487ed075a 0x4c440380d50c56 0xa4033899482f3))) (q (q (w 0x30620c6c2250462 0xc9c12841918882 0xa42ea8d17041a 0x20ec3fc818d0322) (w 0x1fec0bc87c50346 0xe8c3f9838f0cda 0x27841da87e9075a 0x58c09888070fda)) (q (w 0x330c3ff417981aa 0x68c161818d0f9a 0x1ffc100871e831b 0x1c6c32b85cd0bee) (w 0x6343e282d90996 0x1ff43558add0052 0x1fec41d87f908be 0x18ac0bc83570cda))))) (q (q (q (q (w 0x4c4403816301aa 0x1fb41da83ad0fd2 0x4c61d187f3071e 0xc8a0b1ca3905a9) (w 0x2e2c463417989ea 0x6462be8640831b 0x6084800100d5 0x2b82035c4a711c5)) (q (w 0x70c3dd41098d62 0x81e12c80288347 0x1f72105c2130051 0x6944218821032e) (w 0x1c60388028834b 0x1a1a109cc7b10bd 0x195a10bc3610a36 0x95401442498c1e))) (q (q (w 0x15fc2428658849b 0x1ab460a862b1a4a 0x197468a42518b9a 0x8343b6425581b2) (w 0x208212cc34906ae 0x67c0cc87fd1a16 0x210c1c782590bea 0x16fc5438cbb134e)) (q (w 0x21bc22d84171202 0x248431585d513be 0x24b458b865d1632 0x24ac45e88c91a42) (w 0x208212cc92b17ca 0x24b41ab835d01ea 0xe3c352819f0bea 0x2a1c4d38bed1086)))) (q (q (q (w 0x18ac32e85751ad6 0x22f4464892b04b2 0xcb467542598ffa 0x135460d803284b7) (w 0x184c5fe4033881e 0x24c4f2827084bf 0x7bc30886330aee 0x16bc2e2894084cb)) (q (w 0x49433787fa84ef 0x97419142799002 0xbc41da827912b2 0x6640c4425d8326) (w 0x62635c825d0fd2 0x336212ec0eb09bd 0xed40c78959015a 0xbc43e3880d0bde))) (q (q (w 0x6240d5819f0326 0x19bc40f427981ea 0x3d4412880d024a 0x6240cf81ab04f2) (w 0x6ac039882c8313 0x17cc07082799a86 0x44c1da8d27024a 0x213a070c18905e2)) (q (w 0x350c070819f0682 0x6643f442d59a9a 0xc2c3f342f58356 0x6644dc42ff85ea) (w 0xc2607082d505fe 0x434184825d05fd 0xb5417f832902ba 0x976070818905e2)))))))) (q (q (q (q (q (q (q (w 0xbd4093819f1375 0xb56070825d0232 0xbfc16a80f109bd 0x97408c811f024e) (w 0x67c3fe40e181c2 0x494078ca0d1086 0x69c406425d8232 0x66441042d58366)) (q (w 0x4ac46182d5020e 0x1ff2083c0f501c2 0x41c16acd571b02 0x9e2070c0e101ea) (w 0x38607a80e1131a 0x37400c819909bd 0xca40ae8d4d01d6 0xbc40c480e11186))) (q (q (w 0x213c0cf880881bb 0x20b40d5880881c3 0x41e335884681d7 0x23620aec12d19c9) (w 0x4b4091418987b2 0x17fc3b2850303ee 0x1e2c47c845307ba 0xf740f9878b1986)) (q (w 0xdac29680d0825b 0x1e2c229812d07f2 0x7de439878e825b 0x359c444412d825a) (w 0x21ac6d3427987ba 0x109a17ac5a91aaa 0x2fbc3a980291822 0xf41fd87af0f6a)))) (q (q (q (w 0xf8c3c585a30ce2 0xf740f9823d07ca 0x7aa0f9c12d0f46 0x333414c8cf704fe) (w 0x1e0c40d8b3d0b0a 0x1e9c10087090d9e 0x227c001803d0f62 0x1dac0f985d50052)) (q (w 0x1d7c43d878b0e7a 0x1e8c13c876707ca 0x27541ee82f5025a 0xf7458183dd110a) (w 0xf61ee88850cda 0x15e4010c66b0041 0xf647c803d07ba 0x26c2096c72f0efd))) (q (q (w 0x269453e8adf04ca 0x112c339825f073a 0x1dfc3c586b3025a 0x19b420d878e83d7) (w 0x97e096841a83e7 0x1e3c132c66d10bd 0x111c228844b04be 0x1144132425f825a)) (q (w 0x99609684470896 0x9e6273853d01f1 0xc166899b1ae9 0x3ec27e427f8372) (w 0x1e6c6ba42998f4a 0xa642d585bf19fe 0x9fc01486390ece 0x114422583df07c6))))) (q (q (q (q (w 0x97c3cf88f9088e 0x337c3d1878b025a 0xf407a81eb0ee6 0x9e4132878f0efe) (w 0xf843bf803d04be 0x177c014412d825a 0x97e26284ac83d7 0x30a132c1250ec5)) (q (w 0xe9c16b40c3837a 0x5a6178816884f3 0x2c1a13fc83d14ad 0x36fc08742998d56) (w 0xb5e2f58604821f 0x1da2184c5b10c4d 0xd5c365430b8a8e 0xc9625488b2861b))) (q (q (w 0xa219ac83d11bd 0xb7401442db85b6 0xb7e16f802885bb 0xa2107c20f0051) (w 0xb3c014420d841a 0xb9e1738028859f 0xa2174c2e90051 0x174401443418bb6)) (q (w 0xda62ea802886c7 0xa21b5c5d70051 0xcc4014432b8656 0xbae17580288663) (w 0xa2169c2d30051 0x20c01442d185a2 0x21e04380288107 0xa2044c0890051)))) (q (q (q (w 0x1e4014407d80fa 0x1b6036802880f3 0xa203ac0750051 0xc9c014432f865e) (w 0x8ae1158028864f 0xa2116c22d0051 0x8c401442338466 0x84610880288463)) (q (w 0xa210ac2150051 0x8bc01440818102 0x93e1278028845f 0xa212bc2570051) (w 0x8ec11c402984a6 0x87611d821c8473 0xbba110c23b0441 0x8ec2f142538476))) (q (q (w 0x8ee11d833685df 0x3e219bc63d0719 0x144459740f99312 0xf7c60a878a86db) (w 0xe3612f84348707 0x27521cbc04b0ed5 0x82c2c643838706 0xe0e1c188f88417)) (q (w 0x10ea1ccc2310b45 0x143c53643a58112 0xe9e1f0803d09ce 0xef60f5808708c1) (w 0x10d402a8491074d 0xef43da81b70876 0xe3465383a50f3e 0x1e2c01e876b03d6)))))) (q (q (q (q (q (w 0x112c228844707be 0xe961a0858c871b 0xc6a1d3c66d0f1d 0x2e458d43bd9602) (w 0x172c1cb8766877f 0x7ca1cbc78b0b82 0x24c20f9c12b1606 0xc1e4b2830703f2)) (q (w 0x23e2105c3410415 0xbd41c641f383e6 0xbd63b384e90b7e 0x18ac13e83df0b3d) (w 0x23e213ec3e30f16 0xf660f9879f059a 0xf643b5879b13a9 0x21ac4ea43d991f2))) (q (q (w 0x13a43b5838d03d6 0xe363c583d911f2 0xf76118832b0641 0x137c3ca83e18742) (w 0xf5c3ad8db70cd6 0x3ec0f9879f0ebe 0x1a0c1a4809687af 0x31fc5d484df0afa)) (q (w 0xf6417489f70032 0x1d4c3d389650f16 0x16fc33887af0efa 0xfbe47c812d071a) (w 0xf5c2a2809709bd 0xf5a04bc78b05d2 0xd2404b855f0a22 0x181c33887af0efa)))) (q (q (q (w 0x16fc0f9879f025a 0x27dc00c83ef0602 0x19c43d886cf07b2 0x23e4096838d0b7e) (w 0x1df42a68725040a 0xe342df86710f5e 0xe0a04bc12d11f2 0x25c3b383a503e2)) (q (w 0xf8c01e878b07b2 0x1d9c0108382812f 0xe5c58f402191f2 0x2b0a010c02111f2) (w 0x20f419083cb0456 0xbb419581250742 0x137c3c581b70f6a 0x27dc00c81930342))) (q (q (w 0x4b43b98021012e 0x9f2010c1f30f3e 0x275404bc78b06d2 0x23e401081b907b2) (w 0x3e2010c1f30f3e 0x1e8c0f984d5007a 0x13543c940218042 0x40c4b640f988a6)) (q (w 0x8601081f6825b 0x1daa0f8c32b07a5 0x82c17a41f788a6 0xf43c58671113e) (w 0x2ddc47c802107c6 0x7cc3cf84530ed6 0xc9c0ae8cbe807b 0xf403488f90042))))) (q (q (q (q (w 0x2920aec1f30f3e 0xf54065847106ea 0x1ad419881df0ade 0x132c02a802102ba) (w 0x1a403287b505d6 0x1e2c0f9879f007a 0x1ad41a7403d83ee 0x6a43b984df0f6a)) (q (w 0x3d400c81ab032a 0x7cc3cf878b007a 0x10a404b40198042 0x23e4274866b0f2a) (w 0x1e8c0f9879f0042 0x35ec1ef403d8032 0xda401e83e30732 0xf41d340658f16))) (q (q (w 0x6e423e40a591f2 0x7e00f830282bb 0x65611883690051 0x171c11884110291) (w 0x254c6428b9311de 0x8c42088a748353 0x24e45b885c103ef 0x8dc2da42058352)) (q (w 0x12c102420b845e 0x330c5a942058352 0x82c102827d940a 0x10ac01e41a98352) (w 0x360a01ec32f00fa 0x9f464242058c1e 0x1f8213ec04b0417 0x85410880a509b2)))) (q (q (q (w 0x2e4c2e385750f86 0x82c444827d12a6 0x10ec0408b9484fb 0x251420683450302) (w 0x17045b8820b1112 0xe720c0c27d1272 0xcac126831b041e 0x9f61978cc88417)) (q (w 0x8c40c0c1a90301 0xf14338823f0b52 0x1ba439987a70272 0x2fdc4a1872313a6) (w 0x6a61aa81ab0cd6 0x8fe16f82d304e1 0x14d2169c4971091 0x28441ed42ed800e))) (q (q (w 0x1a9437a42f589aa 0x8c41958ad8868b 0x18341fa8590869f 0x1f8c1a38ab286eb) (w 0x4b44274383921a 0xe360548238825b 0x31a035c5f700d5 0x1a7a020c0cb0082)) (q (w 0x872063c6a119fa 0x163c23a828b005e 0x87625f860d005f 0x332c0a081150149) (w 0xa2c37c80a48517 0xe9607180a4872f 0x83c12743a781e6 0x14842968c7687ab))))))) (q (q (q (q (w 0x8bc093832087af 0x135450883a487b3 0x7c61d181f087b7 0x339c4bb897b15a9) (w 0xd841aa892d1192 0x3121efc4d50692 0x8bc45c43e38986 0x8545414115822a)) (q (w 0x13ea10ac3630aea 0x21bc20283ef86d6 0x1121fcc9011256 0x27bc21b40458746) (w 0x329c60d83ed09ce 0x100e19984d51572 0x21bc201840f1315 0x13544d684048807))) (q (q (w 0x101c0138650880f 0x22f420244078c7a 0x24ac20389290813 0x102c49544079192) (w 0x2f3c44889208817 0x24b425d84671252 0x2ae46538abf1836 0x101c20183df0816)) (q (w 0xbca1efc8210666 0xbce1ae81ab8356 0x88c13882f70415 0x95c12682db059e) (w 0x8fa105c36b0462 0xcbc13e825705ee 0x100e076828a84fb 0x95a01ec2310079)))) (q (q (q (w 0xaa6190831f0552 0xbdc190822b04e1 0x23e2203c8df13c2 0x26644cb82f9045e) (w 0x8c41b482568817 0x103e17c894a84af 0x29416d807d07a9 0x199433382f901a6)) (q (w 0x2e41a781150462 0x16841b58b728173 0x18dc3308665156e 0x454118826304da) (w 0x2e61d180b9069e 0x52208ac10d081d 0x2cc2136c23106c6 0x2e9a207c0dd18be))) (q (q (w 0x104616e809f00da 0x6f40718a5911f2 0x936154824c8837 0x2402154c22f00ea) (w 0x16b42d989290096 0x2cca20ec923136e 0x8e2213c4ff090a 0xb8c4e0827f009a)) (w 0xf3413c82e916fa 0x4d8746 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,46196027622608639522112334557918339078),(1,8412152194057900466201),(2,63144820480370397701593152072028954656),(6,119860593524869),(7,15369576568),(9,119860593524871),(11,119860593524883),(12,1013428123457339524),(14,138553834676344),(15,169328347521029),(16,80273342496821),(17,15504023604),(18,515044718533180521813973803150),(20,8560081975006121230376),(21,1139528363670437941),(22,15369576601),(23,4787215711312213236697871264686121),(25,1139528916715233442),(26,1139537709519003701),(29,6653437518339196800118881595760708),(30,8523364120095532040232),(31,262474118556631218402674139167),(32,7674638256168252833927),(34,1080982121021997108),(37,16175112393),(38,77380144821913824970342562),(41,69823804943402543954854023),(44,2150116177182228783602249391816713),(50,8523296562252629442600),(53,111229919670200759797424145),(54,79723788034088),(56,84121834545192),(57,117658214146076),(58,110510113611816),(60,79723788017704),(62,84121834528808),(63,7895891089864006574113),(64,110510113595432),(65,84122371432488),(66,4612194960922965778464),(67,110510650499112),(68,110511187370024),(69,11806281034482084618249),(70,15101288641),(71,257520848090832965900827885576),(72,7674638256168252801037),(73,14161658060),(74,109414159106183),(75,1040411787265081384),(82,9798992004),(83,9298285040065083605182),(88,34156139369260885760745489),(89,113260906021007),(91,103371053684300245210218518),(92,8523359638487815102504),(93,12987070831176628543513),(94,125907571359796),(96,62569032400989367489888392),(97,7564070381167729320071),(99,1153048510951948450),(103,1932092070978363411),(104,132506252443856),(105,1017928976185000098),(106,126454038732824),(107,117657945710616),(108,1044962122311327951),(110,4362502177),(112,711652312061845537),(114,1204276),(117,702645112807104545),(119,138546787024920),(120,1008893188150665249),(122,1286196),(123,6490995067492148550319140787101744),(124,1035951623783325830),(131,126454441386014),(132,139104396042465),(135,1080990918591586436),(136,716156463525953656),(138,12953264275),(139,1126024165750628404),(142,846777896961876020),(145,132506252337342),(150,47756997485201699180355609),(151,1013430876397363345),(152,860271100101074968),(155,8523409190180357341248),(161,1080984321119551632),(162,139103724904610),(163,2150128559605231334346751075393563),(164,1044962122512515238),(165,1261043632543309841),(167,7010605009111549714574),(169,1126020867819806867),(173,102265387204763),(174,36573843402994766131363865),(177,7646938890386227757175569608474672),(178,7932874659902128365713),(180,869289297223893044),(181,855771350912123022),(182,139104395952316),(183,114859759342582636816474144),(184,9335137974922450845856),(185,544751954487240799467821211788),(187,1072093857122443868025108275225),(188,7933050320630641475750),(190,99135754491495030974652441),(191,75566387090065758589608086),(192,9298203939530951565417),(193,16980385982),(194,3925101313739088668212658934113614508121653279),(196,109959283499049),(198,139102582915136),(200,911158025127196121707995242533),(202,8892371071809956675624),(209,7637807817866398056593),(210,1008893188419747873),(212,76166901973223210572029977),(213,309519165702284251852175548441),(216,1139532216121892960),(221,29319845655362830996938769),(224,9445818456958303461533),(233,684615321135013941),(234,1153045213423575185),(245,132506789158952),(246,548888),(247,139104396042430),(248,1153027619291398184),(249,84122438516868),(250,118209446723743),(251,1085494517279285288),(253,1387177408263987241),(254,89464348029149190027550728),(255,89464347812963213304201221),(257,34154847921514999659601945),(258,1085494519158644900),(259,8560118009300698333224),(260,247607956756593339174915981316),(261,4685801179857093708936137968885800),(262,95118829191208),(263,95118829854760),(264,125905692565544),(265,8449622215535994978424),(266,127008962027560),(267,14020088505352818434077),(268,131948912115776),(269,15385719582238077272117),(270,4888627759330656110301540145078313),(271,61151627840759837748313717404443615249),(272,1026911433608568873),(273,1026915284114505781),(276,87421711736952),(277,11745419304),(278,127005338427432),(279,11208286248),(280,15503515688),(281,127004801294376),(282,8560302670631463428232),(284,1035923583015108649),(285,864792843481686057),(286,108312969494662),(287,1085469776657268776),(288,13135216812939207835715),(289,11363685297294435385397),(291,257506036793989633953746829320),(292,77380144857962414540718253),(293,14362280039),(294,8560118003802200670248),(295,6789194543930004275240),(296,72846304058985437424263330),(297,8855234388183684874281),(298,8892375605649576943809),(299,8892371076208808493096),(300,8892371099851529846880),(301,968380035508781209),(302,1008924524164948001),(303,123709689569481),(304,3910993502291873857566),(306,87421308928086),(308,633898146676441616215547707565),(309,1080989819751440537),(310,127008962560040),(311,1139537714418565277),(312,102266259734690),(314,11807303351597028188192),(315,126451421356105),(316,1085473625686343855),(317,968361341193584760),(318,596757224565938579297472151592),(320,1031448572636569773),(322,4612172464368527114300),(325,828750302635163780),(329,138554371768461),(332,132506252050594),(334,544992731664162824),(335,1261030437799796741),(336,279807698175895012607363776544),(337,1040442025512673415),(339,75868876875959185482023074),(340,8560194574891470610472),(341,123709018071197),(343,1153053460432142486),(344,140754468700322),(345,131402243891334),(351,20106723552424035064771149813984206852),(358,544975689837969433),(359,106114751782952),(360,97318524297256),(361,106389641527147772424486943),(362,1008892088639037473),(363,33853944789819433645621292),(364,1085469776657268881),(365,106114751766568),(366,97318390079528),(367,132503030833192),(371,106114751537192),(372,132504104607784),(373,132503030603816),(374,8560325195776761331845),(375,1080992019110461481),(376,1466420),(377,37783101282017119312257049),(378,118210990153848),(381,932355636938809479),(382,19647332235247981995261984),(383,711654513232584737),(387,1032535088501744182747610972213),(388,13577312601638340780073),(389,31435650370187261385113608),(390,229256563531829),(391,11806208975238309601309),(395,118210789007527),(402,4169401061503622676497),(403,12415565864),(404,12416393268),(405,12953526312),(407,12416393256),(408,106115287646248),(409,14430101705),(410,101167016542358),(411,7464738912278545694705177598435345),(413,1085495069048881318),(415,1878035133500973082),(416,132506789388328),(417,8301967165713808564359),(418,1139543210634526877),(419,900799098364567561),(421,139103053660280),(422,14905446628856040898589),(423,127006546477096),(428,11806208965891655467037),(429,3568289390562598732611920067987327424508715033),(433,128108608659496),(434,118207634505848),(435,869298643609600052),(436,132506789404712),(437,128108608430120),(438,12987070831177366765599),(439,1139514621251829812),(440,9335178530957926088861),(441,106115557072948),(442,1085495068914720932),(443,11806479192865621934111),(445,139101174431917),(446,881497936615941439803562860549),(447,4612194975767178092576),(448,139100905906228),(449,812149117375392979105582989337),(450,446499651663900788226638423720145010892808),(451,10201260056),(452,1135012671898484789),(453,1135011021691519029),(454,69519654846967387146805289),(458,1153027620096901296),(459,7010591498312264859780),(460,1044962122311188520),(461,477898356109135971996419629198),(462,106115691282594),(463,106113543643272),(466,10537189508),(467,1286278),(469,9445818447060484243615),(471,842261101920100502),(472,105014904504479),(478,1153052359242743974),(479,77378373691271324464521256),(481,126457260597391),(483,140754468700333),(484,125908443381812),(490,55617081735400891926749224),(491,1013431426018902040),(492,968378385838432296),(493,118210990153860),(494,1040437629546577960),(495,67707778903680222342152233),(496,1040437627466203176),(497,72845344589564887233036424),(499,881519697280694527320983674912),(500,1085473623941308573),(501,117661166936136),(503,8523364146485488844840),(507,1085494518890438832),(508,8265109693714997510184),(512,3579082725447983898646),(513,101165808427144),(514,126458870571104),(515,828756900309024808),(516,1085490668451602528),(517,6789117973938098339880),(519,96719710835868969290072105),(520,52291945372594961009139752),(522,127008761307271),(524,963883583378350214),(525,401140633322746149389367967784),(526,1035951067718557792),(528,1153060608331235485),(531,633898146602578074329534562454),(533,118209849376915),(534,71335072934438262378102921),(540,84122774044758),(545,15053020595190753755202),(551,9298244508218461790415),(553,15101255881),(555,11806479219254303629329),(556,12101532537847171063878),(559,36573843402994766265679903),(561,4612194980714175078429),(565,8855513638850856026253),(573,13577312604388730724400),(574,4464580475937112850464),(575,12101532538946816909380),(580,37783101264017566357487648),(583,29319661219451688064376857),(592,12987070831176427241489),(597,2398355979149364109334),(614,140752992264399),(622,1761427),(625,8707908163813708087502),(636,99139185689483229163495449),(641,125908712800453),(643,1860038329325281306),(646,10330613570575056158737),(652,12987016787980898795549),(654,262472305979671133941301526556),(655,307041169708493860410606764060),(658,7647062701014435656743972065583121),(667,36573843402994766265679897),(668,139104328851662),(671,1139542661952815261),(678,12987070831176427577376),(679,1080989268317249641),(680,563012082606809141),(699,15436906723),(703,1085494516742758562),(704,876630),(705,37783101282034713646080029),(707,169333179719709),(714,8855477605106101403780),(716,262462935697620345009482309662),(717,75566682310031282101698710),(718,16107413638),(723,8154424698183241670709),(733,15436791929),(734,169333179768885),(752,127558852845743),(754,1049465172316979241),(755,2109551357672841624852033526038545),(756,72544330867513709645332678),(758,13577884560991651110985),(760,132507124900030),(761,132506655137951),(762,4464580475937247166496),(765,140752589430941),(766,4612122919274396745760),(771,544992731664162838),(772,1080994767486582974),(779,4464621025928227135520),(785,4612122911576070422557),(788,123709756547225),(790,154489772843061),(806,636374026791797746632246788232),(808,131955824976004),(826,4612122911575734722577),(827,122105418783588687511167017),(839,77380587633869427754893521),(840,139104396050663),(843,1139543211641413805),(860,1253428),(861,968380033428332691),(862,1787965337157812228),(863,30528070440149265707958297),(864,14352044306644888551455),(865,1823994134176776196),(866,3318039),(867,1842008532686258180),(868,131955757621360),(869,27984887861),(870,3514653),(871,3547445),(872,3468379737510031597590),(873,3318025),(874,17181917343),(876,77380144848955216427032752),(878,25994340227052891329839108),(879,262470492037476332793191841836),(880,9224362942036186472595),(884,3514649),(885,3547417),(886,132504104484916),(887,3394471154679405584410),(888,1126032410477428898),(889,3547421),(891,11806208967541325561887),(892,104465953792135),(893,1089588),(894,2398315440155648008200),(895,3726571094801937276950),(896,1000352269977598010409617891360),(897,16778518639),(898,3449129),(899,3481897),(900,3547433),(901,9445800424966601416864),(902,14499618272979467206722),(903,1783483730447679532),(904,123622995624126564679286809),(905,1819512527466643500),(906,1842030525603495980),(908,1950098773577564185),(909,8892375605650248040624),(910,23689920565),(915,2150158270771006118245676664365097),(916,17181663391),(917,12953116724),(925,3547457),(927,126457259958344),(928,132506654875838),(929,12986944719391476154397),(930,15385071003414905135145),(931,3252551),(932,14942322109752514502662),(935,13614165544744260255752),(936,3481929),(937,3514697),(939,139104395993140),(940,139104395690157),(941,14610298737421724516418),(942,1261043631738003478),(944,96725429056282854917644313),(946,1761478),(951,8781695141205238923414),(952,1080987068757041215),(958,3514721),(961,3416421),(962,9445818459157327061168),(963,127558852731087),(964,12987016787981905371153),(965,131951194325124),(966,968380035106226335),(967,963850593599782998),(971,563000534513254429),(972,37783101322569309785497660),(973,15503909065),(974,3481969),(981,1153054010859184288),(985,1010191112170186327141122588703),(988,130854635896998),(989,7637807818416556523665),(997,7933032301282316247190),(999,1139534415548227636),(1000,126458199482470),(1002,125358687854692),(1003,1026930674324283433),(1007,202862043013128),(1013,12986944727637813633041),(1016,10537189489),(1018,132506252443855),(1025,1711473419906539573),(1026,139103389237300),(1031,623994626140793147029368209580),(1032,131955825025175),(1034,2292162378419719047767606014713864),(1037,1878056573977665577),(1043,515043811359123902082040602744),(1044,1950163646374445088),(1048,1261023840260202504),(1049,85838345315539250143535116),(1051,8855450571411964575901),(1061,132506252443849),(1067,103366442385460),(1068,131950321729564),(1069,70126220951341722898841734),(1070,117658012532764),(1071,119860593524856),(1072,140752589643936),(1073,1878060425221546020),(1074,111225787599526599590420497),(1075,8523301073000626004081),(1076,1139542662422733010),(1078,279803768797938281253037219872),(1082,1153048511153373359),(1083,123709890871416),(1084,12986944727638752878617),(1086,84122774044792),(1087,905298849701363728),(1088,1085491220019650705),(1091,9445818460806728720560),(1093,869295894293635207),(1096,4612194980714644938793),(1103,206716306792489),(1107,16107888797),(1108,309519165960682786820964196377),(1109,633901471333153050184327233701),(1110,69823362190011879207272501),(1111,115462546628741),(1115,140752992198846),(1116,106114013405334),(1117,479138177808791629217637021399581699866652),(1118,16175128769),(1127,111225344864155832655675433),(1128,12987016787982040137801),(1138,34155881083301065054822429),(1139,9445872480361213345844),(1141,169331569106949),(1144,1080990369707925609),(1146,5111761500255745718640966422413385),(1148,80273342496888),(1150,1085497268072390852),(1153,126038929310911355553382460),(1156,96718677764131256136867865),(1164,11363649248705133223965),(1175,1035953272043544681),(1177,7896071240446439505981),(1178,131956026753228),(1181,77380587588828482806227106),(1182,32040297616812779986280454),(1183,37783101313542317509124113),(1186,138552827412601),(1187,436896997979709465),(1189,106114818711702),(1190,7647000798266015276209788128796680),(1191,1044962122311327879),(1197,1013430876397641888),(1199,3579060201952221798408),(1201,3383639),(1202,3416445),(1203,14056855885013754445856),(1205,1071984270166614182),(1207,4706086072595375068549585390731317),(1209,119858781192347),(1210,7121271962204766388360),(1212,725145517147291678),(1214,262472003637517751443241058334),(1215,833250051756654632),(1216,101166211129497),(1217,132504104566946),(1218,126456723087424),(1221,109412279697460),(1222,1761430),(1225,1153058959735447742),(1227,101166211129494),(1228,101167016435862),(1233,116011228922022),(1235,15973769406),(1242,9445872442422223167575),(1246,153941761531912),(1247,7084410015748688412725),(1249,702645114888028213),(1250,7933005284632488460420),(1251,8892199939422968602777),(1252,139103321391190),(1253,7564047874164373119029),(1256,633901773896658352168423358624),(1257,3416373),(1260,6653323661407258657766007189610521),(1262,2150158270771006118226982751887364),(1264,12819202210),(1265,544997684097228841),(1267,85772108619829),(1268,116010826121366),(1269,16980385980),(1270,1085491219214360729),(1271,9298167940976811319452),(1272,101166211055668),(1273,4464440851152578519065),(1274,68725651243061),(1275,68725986730013),(1276,169882935853116),(1277,96718677764131257546350633),(1278,34155880939183128199897120),(1280,4169256927623043686432),(1281,15436021847),(1283,2629929),(1287,3449161),(1289,131956228079773),(1291,1884247),(1293,34155733486834874482688025),(1294,279807093712985176152765308945),(1295,229256563433501),(1296,4612122919274464018492),(1297,4612122918174146920480),(1299,89464348029142593159110694),(1300,140754468307106),(1301,7464832940408710983637451789680681),(1302,37782916796576829731733536),(1303,292768064666509344),(1304,12987016787981905764384),(1305,123708951240864),(1306,4612122919274463854624),(1307,9445818464106941382829),(1308,138000387637410),(1309,176480005750844),(1313,8892344073304957091960),(1314,8855464086055177527368),(1315,10330613552982870114321),(1316,17181941919),(1318,10331041438382340431897),(1319,139104060407996),(1320,130568600713360667660787765),(1321,99136086609449551411879961),(1322,99136086640987943144570948),(1325,279807698323500492044639010848),(1326,14698143901),(1327,153940822065177),(1328,14765711522),(1329,3578961117264337903638),(1330,71333560125763489279221905),(1333,17181819099),(1334,3579082725447983898632),(1335,864776896871931929),(1336,623994323909329235075456016580),(1337,8117513234126059266101),(1339,15973703870),(1340,2629913),(1341,2398346971950310694934),(1343,138546787303454),(1344,3578961113414436593686),(1346,10330505466592283009046),(1347,16779165855),(1348,139103322169506),(1349,860223266982633504),(1350,270245116848054294),(1352,16779067539),(1353,117655261069376),(1354,8154424756458767228981),(1355,28723085365),(1356,7647000798266015276209788732833817),(1357,4868332964281059952614886513688712),(1358,96718234826099057001496593),(1361,13614165527149926465544),(1363,4612172460517484830749),(1364,9445818464106941358256),(1365,34154847844943360432537625),(1366,89464347903039054343880729),(1367,89464679944432381115809817),(1368,77378373745326614956474513),(1371,69823804902881143901438114),(1373,14430027923),(1374,14430027926),(1376,17181917377),(1377,869298643609600157),(1378,84628017435291377369079833),(1380,1153054010859167904),(1381,17181663422),(1382,4464580493531446640672),(1384,1711436585461653564),(1387,14430126233),(1389,16779059393),(1400,16778772591),(1401,1445724207446794300),(1402,1878069771674361916),(1403,3210003713942310084633),(1404,1387177408263913501),(1406,1080990367828877417),(1407,1139516821281816738),(1410,4464580475937247068192),(1411,140753663000738),(1412,1080973869852729385),(1414,1130533264211607716),(1417,1661896989560578108),(1418,8560329695528098078856),(1421,77378373727307818400456857),(1422,106389641527147772022104089),(1425,99136086640987943144554504),(1426,17181941950),(1428,869296994543485073),(1429,123314603042287727034376258),(1430,1139540462862303411),(1432,11806425149670160670752),(1434,9445872508950931800237),(1435,3023129),(1436,869296994543140880),(1439,207266330976309),(1440,8301967182756440096913),(1441,125351909728297),(1442,132506251894929),(1443,140752589529289),(1444,1261061224729354257),(1447,1085487370991116408),(1448,4612122919272316133405),(1449,9298194951023394496617),(1450,1153052362061701286),(1451,1153054007302045855),(1455,1761439),(1456,2271892346101135253292025345753104),(1457,118209849475231),(1458,7674777890300112208007),(1460,138553901154425),(1461,257506036793998641153001570312),(1462,16980517071),(1463,1761303),(1464,9298194966416557285481),(1465,9224335917139552092294),(1468,12987070831177568362525),(1469,12987016787981905797152),(1474,968379483134885918),(1476,7932996253789706584092),(1477,2072769),(1478,34155733495824480477560849),(1481,9298240003512342618217),(1483,118211594469535),(1490,16980517069),(1493,13134644787616005333065),(1494,12986944721041146249247),(1496,132506655138011),(1497,1711436585125814325),(1498,12819202169),(1499,1139498674708807752),(1501,30527775260712291088408584),(1502,77380144655278989489971345),(1505,12986944724889504325663),(1507,15033172055),(1508,104465953898535),(1511,125908847091913),(1513,77380144848956865694474416),(1514,1153054010859135136),(1516,4612194980714980483113),(1517,14765670533),(1520,12986944727638753157151),(1521,1153054010859290825),(1522,123159664599136),(1523,544997683828957251),(1524,34155991781773307946410001),(1525,1044962122311262409),(1526,140754267545831),(1527,4464440867097980248089),(1528,140753663287486),(1530,1040455772629418055),(1531,169329153187869),(1532,15436030019),(1535,137454054547615),(1536,7342659913237203697799),(1537,127008023134415),(1540,1153045213155156113),(1541,14430126215),(1542,1080994217999245484),(1545,1040449725516734599),(1555,4464548955136492544025),(1556,120960977617050),(1558,132506655170695),(1559,1153045213625196697),(1560,111225344864159680946511889),(1563,111225344864159681416273961),(1564,72845344589573134576918664),(1567,62569327548896197049720968),(1568,11806353092076257116189),(1569,4464621008333759127584),(1570,8486470663288825380998),(1571,1761433),(1572,8892375602350102446216),(1576,8486403079601895841820),(1577,77380144830927622167199917),(1580,16980476129),(1581,87421308928120),(1582,544991084275998761),(1583,84121028665405),(1584,169333179818037),(1586,97867676246166),(1588,96718677692073663508422681),(1592,9335137989764381401245),(1594,206716307120201),(1598,1153060608801079458),(1599,12986944720490987782175),(1600,1261024940040331286),(1603,1711436584387518493),(1608,75566719199002082642485398),(1609,563003286044024861),(1611,10330568530181138620424),(1615,1126020867820241043),(1616,8412616123098266935360),(1617,8892402627796626940069),(1620,72845455346594921403482248),(1623,8855473069064907989020),(1624,8486403099393105141824),(1628,119687567288493311217205314),(1629,137454926790818),(1630,801735302813237312),(1633,132506655170726),(1634,89464237222577361335427080),(1635,262474119257666047147497807878),(1638,1387177408666705956),(1639,238045945315336),(1640,207259619737608),(1641,1035946125621264518),(1642,126458535796936),(1643,14610298723676822274079),(1645,139103522553920),(1649,139103322169477),(1652,11806353092076257017881),(1654,1013431426019295304),(1655,1035941177416278183),(1656,126035128889807458126962729),(1660,139104395952290),(1664,8855162322339282550812),(1667,53199193144132843315757192),(1670,8486403077402872586264),(1671,11806208974137992618001),(1673,137454457053343),(1678,52594619562868836421312662),(1679,1044949476249731207),(1682,8892371100950370828488),(1683,1040435979473903751),(1684,105016045478050),(1687,1261048032200433681),(1688,58337681405931764137042065),(1689,3023169),(1691,981896882443313287),(1695,2150098845719631791801134525636612),(1696,4169292959169311350801),(1697,14362542104),(1699,123708011438200),(1703,111225344864159682556985361),(1704,11806425149670294814737),(1705,11806425167262682431505),(1708,1157564208629350464),(1709,10268639260),(1710,1080995317645107374),(1711,1076464776895651990),(1712,1026886689295245349),(1716,1080989262948409417),(1718,138001461330070),(1727,1139543209560785053),(1729,1085497268072390820),(1730,633883637795466583818462560413),(1731,4464580493527352549398),(1732,633898146381217139946320740486),(1734,1035942826683719814),(1735,12986944727638283509791),(1736,9224453027219920642201),(1738,123709018349728),(1740,15089945617330784911409),(1746,8412417925680926089244),(1751,1085491218744598681),(1752,169329153237045),(1755,14647012049144898576388),(1758,1044962122311213191),(1759,1966243),(1761,16107044951)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2742456 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdcc1b3822b02d1 0x19cc5f6840482d3 0xcac026427f925a 0xe8c19583d885c7) (w 0xdce1d4874086cf 0xef2214c8bd16d1 0x2d4a1dec6330456 0x9e2217cb710096)) (q (w 0x5c00c42798716 0x14cc291800d0026 0x2cd458340198562 0x183c16f865a8563) (w 0x302c62243418682 0xa9e51b82a68863 0x9c2219c62b0e36 0xf4433d863705b6))) (q (q (w 0x10c221ac69f0d42 0x13543b286a10916 0x3b408a83968877 0xcac1d1839783ba) (w 0xe8c19683968883 0x22dc5658934872f 0xd3c3308ada888f 0x196412485e48893)) (q (w 0x3612124c4b30c62 0x34052444b83ae 0x195a006c0170026 0x872009c4bf0c2a) (w 0x5e32e852d07ea 0x3210ecac90019 0x2b242b684b30a42 0xe321fac1dd185e)))) (q (q (q (w 0x218410e438d815a 0x148412f421d8f56 0x28cc49a425f8ada 0x97c2b84451811a) (w 0x1864108858a84bf 0x1c403e802088b7 0xa1c146820680e3 0x118617c807080fb)) (q (w 0x1196117806d049d 0x1c02233c3b51921 0x1162234cd3f0d86 0x17b4483445987f6) (w 0x8bc09389f088db 0x2f1c488446f864e 0xed409282ae88e3 0x11d66cc844288e7))) (q (q (w 0x9fa23cc4931b1d 0x24d213fc92d0d4a 0x10406480a10156 0x48c565800c8083) (w 0x2bc00640a18d56 0xb6c16781628157 0x2b0a0b1c3cb056e 0xb3e1d182e3077a)) (q (w 0x2eb2171c32b106d 0xb246a743bd892e 0x3429582b0890b 0x1a945b683451afe) (w 0xcbc073828a8563 0x93a073c1d10112 0x202a145c3191a52 0x34c21a2c8510342))))) (q (q (q (q (w 0x10b4103448785ce 0x136c4c182110c1e 0xba44438785001a 0x32216c6ad03d6) (w 0xea45ab8acb18a6 0x196a246c6ad110e 0x132404380c50526 0x123421680b503c6)) (q (w 0x1ab40f582e9110e 0xcbc01e824c816b 0x15d44a782310232 0x199c0bc403d86c6) (w 0x15d422d8bb501a6 0x8c41b181490bc2 0x1c411f825682f3 0x1dbc18d810d075a))) (q (q (w 0xda4118896b065e 0x12fc00642578c56 0x2fb432e843301b2 0x2d5206ccbb10d56) (w 0x1aac1b4862b0462 0xd3c33283988527 0x19941bd80d28733 0x8c41a788751346)) (q (w 0xdee35483a30656 0xc841cc804f10b5 0x199419582310746 0x9540064399869e) (w 0x95631586ad14d6 0x25e03a8081012d 0x6f404f82dd0195 0xda45548254813f)))) (q (q (q (w 0x95617486ad0c56 0x11d200cc6a70031 0xe44280854b0a2e 0x117c30b8acd08fa) (w 0x10b60d384a30b8a 0xe8c118825b0171 0x11c027824c8173 0x15d41b1814910b6)) (q (w 0x2cfc63a40478462 0x2b416882b48293 0x8b631b822d076e 0x98c1d98d5f1975) (w 0x2c1433b85f484b7 0x1a8c6ae8316876f 0x198412d8321063a 0x35b41c680b2862f))) (q (q (w 0x49423387cb031e 0xab411c40b3876a 0x190c2fb8a4e855b 0x116e5c586090c4a) (w 0x182422d86350a7d 0x207441f83b51716 0x117e17b8cbc88b7 0x27ec35b838f055d)) (q (w 0x5fa157c67d0772 0xeda0bfc9970cce 0x1af4361827519ae 0x40402f873b0d9e) (w 0x181c14e87b101fa 0x5fa02fc1a10ce2 0x5fe5b181250cc2 0x612063c3a3018d)))))) (q (q (q (q (q (w 0x171c30343b78a9a 0x123628b8b7a88cf 0xef41b689dd08cd 0x12343d886eb053e) (w 0x171c33887af0efa 0x12415644678342 0x44c0c78d911ada 0x1abc0ea84508093)) (q (w 0x2b5c40041d583ae 0xfdc2e982a6855b 0x1314355862b1326 0x114630786d8854f) (w 0x1ec20c2c3910309 0x1d92249c1a10e32 0x1d6a019cdbf0066 0x3ec6db84ff08b2))) (q (q (w 0x1b403c878a88b3 0x1e2c03a843680db 0x39450989ef138a 0x36fc26a86fb09ce) (w 0x35221bc93507da 0x1164099449b988e 0x5ae0b589e6895b 0x13a42c083bd0959)) (q (w 0x2f9c3a987b10dd6 0x1df451886170a02 0x128c4a680610f5e 0x11a2256c6710372) (w 0x9d4303846981fa 0x19c43d886cf0e76 0x4e40808061095f 0x19c43d886eb0c0e)))) (q (q (q (w 0xf6e07983da8973 0x32ba25dc66b1711 0x23c44fb8bcf1426 0x149c00644cb9726) (w 0x13465d28b6d19f2 0x5400580110149 0x139c07985408017 0xf94330831d0ca2)) (q (w 0xfec2458a550d46 0x46226844509aa 0xbc40b4811d0089 0x3cc17f8132802b) (w 0x19c43d886eb0256 0x19445af80fb130a 0x1164c6849b15fa 0x28c44a6806108b1))) (q (q (w 0x13540d08d8706da 0x19c43d7877d0ea6 0xd9c669411d8946 0x2640604169808a) (w 0x1145c58b688133 0xb9c03680988183 0x1e2c07d850d0f92 0x4744068abb09fe)) (q (w 0x13544fb801117ce 0x1ebc3a987b10dd6 0xe8c57e849b0ce2 0x1145c583670656) (w 0x5a423b84e90b02 0xc5c18e40118182 0x4420240998016 0xe8c1958099024a))))) (q (q (q (q (w 0x361c4264011808a 0x2bf424d80111252 0xcac04c812501f6 0x3e439f80450746) (w 0x52008c04506ce 0x114008800b0662 0x27dc6c3880c8023 0x3ec0198b6901aa)) (q (w 0x311c04083f916be 0x19440798453083e 0xfe42658011131a 0xcc19986510102) (w 0x4420f8453131a 0x19e42bb8116802b 0x1bec21b80bd138a 0xcc60584f7002a))) (q (q (w 0x135400884530666 0x1aa449d40118016 0x2c00c40158016 0x105c07180648033) (w 0x1e6c26a865109fe 0x26600880f3008b 0xc8c20b82f900c9 0x2f6118865109fe)) (q (w 0x3060f282b31535 0x5d44be824308fd 0x2f400380790182 0xadc30486250c82) (w 0x3104280847d071e 0x146430b8acd06aa 0x1f1404c82d50fce 0x19cc0bc821f0ffe)))) (q (q (q (w 0x13a42c084d51016 0x1cec40384a303da 0x1df43a987b10d9e 0x19c43d6879d0f5e) (w 0x1ff4008879b0ff2 0x2660058c470fe6 0x1adc21684730fd1 0x13a42c0867d06ae)) (q (w 0x1ff43f9880703da 0x1b41ea86508183 0x13fc3e2831305ba 0x87c3048cbb1576) (w 0x26433986350826 0x1df43ce80c11016 0x1fcc33887af0f5a 0x13543fe87f9100e))) (q (q (w 0x311c00882310f36 0x327c49a40998016 0x1941a48a4f0c3a 0xe3c4f084170a6e) (w 0x135432880bd09fe 0x14e400886730f36 0x13545ed80f98016 0x116208bc5390132)) (q (w 0x28c464083bd0a26 0x205c537883911d6 0x135405e8045076a 0x231446084e90b02) (w 0xef422c40458f36 0x64418141699462 0x108c0b4897d0906 0x144c07d84ff07f6))))))) (q (q (q (q (q (q (w 0x146451886170266 0x6c079881714de 0x231466d84a3008a 0x1e6c26a81171182) (w 0x1bac04c84e90b02 0x1df43a987b10d9e 0x19c43d6879d0f5e 0x6e005801102f2)) (q (w 0xdc4032861d0dc1 0x13fc1d989e1082e 0x1e6c26a8651017a 0x3cc00585390ce6) (w 0x6c4648bf71042 0x19c43d886cf0022 0x11cc25688508037 0x1adc49688d7121e))) (q (q (w 0x443cd84d50036 0x216407c401b8132 0x24a4469895317ee 0x19c43d886cf0036) (w 0x10b4422401b8132 0x2ecc5688241148a 0xd5c1c780bd042a 0x443cd84d518d2)) (q (w 0x1ec439d84e90b02 0x19c43d389650f06 0x19f435b84730132 0x6841de811c808b) (w 0x11446088c51072 0x13a42c080110f36 0x26433887af0efa 0x11633e86b708e6)))) (q (q (q (w 0xa6c1bb816f076d 0x3dc42681b918d2 0x11447988d31216 0x13a42c080110f36) (w 0x1e9c4b287b10e76 0x26433887af0efa 0x19f435b8473188e 0x24040a488c8808b)) (q (w 0x443cd80451252 0x1df445d8acc808b 0x6a04cc6710f5e 0x4426a80451806) (w 0x83c013824e8037 0x199431b80d305b6 0xcac1a780bd0f72 0x1e6c26a801b0746))) (q (q (w 0x6e00580110462 0x20ba022c3d717b5 0x263432884d5115e 0x52448140198032) (w 0x22bc41540f986ae 0x1b3c5fb801901f2 0x1e6c33887b10f4e 0x19442248137042a)) (q (w 0x311c00d8c03131a 0x166a00cc4d50022 0x1684032869905f2 0x15d432880bd129e) (w 0x642d4854f042a 0x443cd84d50462 0x10ac37d80648033 0x64118832708de))))) (q (q (q (q (w 0x2712008c0110f36 0x6600580f301c6 0x27dc6288ac314c9 0x194c1ba8631099e) (w 0x24bc30782110682 0x1074268842f0b52 0x260c13186ad05d2 0x209200dc00b0022)) (q (w 0x13dc00c89f71b4a 0x134421784d50096 0x13445b440658016 0x41a05ec00b0022) (w 0x11f42fa829b030a 0x25943d8873b02de 0x1df42a683570f4e 0x13a42c086710f5e))) (q (q (w 0x311c0788bf90e7e 0xde41e640f9817a 0x1ab44c183a30656 0x2c466882505d2) (w 0x2f407c89f70cd6 0x2f65af84050022 0x146c37581330fcd 0x311c3388acd0f62)) (q (w 0x1ab40f840f98922 0x2da407c8404820f 0x20421f84c9034a 0x3ec010801907e6) (w 0x2d7c60584f709ba 0x135405e81eb131a 0x86005801109a2 0x12446518a5f0329)))) (q (q (q (w 0x1df463f83e70132 0x1e9c3d786eb0f06 0x235c0d486710f62 0x243c40583451272) (w 0xda449688fb10a2 0x36dc303409985be 0xdb41be8c7f0eb6 0x20e44658bab0342)) (q (w 0x1df463488c51182 0x1ebc39d86eb0f06 0x19c412c87b10f4e 0x32ec1c780990262) (w 0x25ac32e89a703ea 0x1e6c1188cc30b42 0x84315836904aa 0x1604623801109a2))) (q (q (w 0xc8a010c00b09d2 0x1bc431882f719de 0x28e204cc00b1976 0x2c04c8d6d0456) (w 0xc8c3188cee8133 0x8442c58665134e 0x26627f80990c1e 0x135404c80fb1519)) (q (w 0x32c41ab81b91516 0x194497801b1a1a 0x44268842f083a 0x2c01085a9188e) (w 0xe3c0788a2e8037 0x32844d381f506ae 0x330c2d0896b0302 0x18ac12a879b0462)))))) (q (q (q (q (q (w 0x134401085a90036 0x6e0058c470022 0x2c26a898b09fd 0x47c37d80a48043) (w 0x6e00d846f0042 0x86005836901b1 0x270c04d80790189 0xe8c623823f03c2)) (q (w 0x26341d689e1076a 0xf0c355843b043a 0x14c43b28c0b1b1a 0x135401084310fea) (w 0x1d944c5800b08a6 0x1354008801b1816 0x3c458240118016 0x18943518a87071e))) (q (q (w 0x19cc25182c5186e 0x1e7440587f90fe6 0x4462386710f5a 0x6845c284fe8037) (w 0x294c54c83fb0372 0x863d787530946 0x19c426a801b0e7e 0xd12032c0111612)) (q (w 0x294c54c83fb172e 0x2e2c487880b0946 0x1ebc3a984d500ca 0x445848c470ce2) (w 0x2660dc82cc80cb 0x242c4038b8b11a6 0x2f60088c4712a6 0x17c1a4835508b5)))) (q (q (q (w 0x243c46282c502ba 0x160426a801b0042 0x1eb43ce818909d2 0x1940088b090ce2) (w 0x128c54c401b817a 0x2d7c487880b068a 0x2f4032801b002a 0x4426a8b090ce2)) (q (w 0xcc5b44015988e 0x265c078401b8f36 0x2ab411282cd04ba 0x8ec4648709058a) (w 0x1ff43388b8b0f62 0x544948901125a 0x311c008801b1612 0x6e06087f8802b))) (q (q (w 0x6c2338021107d 0x160426a86b708e6 0x19c400a867d09d2 0x4462381891612) (w 0x862ba83068037 0xf942fc867f0ffe 0x1d1c3c8803b1456 0xdb41de875b0e1a)) (q (w 0x1b3c3d3848d159a 0x1ebc3be87530f62 0x128c33887ad0f3a 0x105c2ce403b8b26) (w 0x2044032c4d509fe 0x1fa401d819b0fce 0x2c240c484e90b02 0x126c62387f90022))))) (q (q (q (q (w 0x19464387e68077 0x259424d803b024a 0x2c2462386710f4e 0x13544ec403b8022) (w 0x20740df80b2817b 0x2f2060c0bd107e 0x1ebc3a987b10dd6 0x316609859c817b)) (q (w 0x30405e883f103a 0x6c01d89f708ce 0x54274858109aa 0x1d4c3d886eb0312) (w 0x4458486710f5e 0x15340c2884c8037 0x5bc63484730572 0x234c35b80f70372))) (q (q (w 0x201c33e84e90b02 0x340406280b28077 0xec1dc8493109a 0x242c40389f71056) (w 0x1cec4b2877d0036 0x6243d887a70f5e 0x4426a8b090ce2 0x203200dc015188e)) (q (w 0x27dc40c882b08ce 0x2d7c27b801901aa 0x4426a801b0f36 0x542748581188e) (w 0xf1201dc4050037 0xb141ab82af04ba 0x19c43d8873b002a 0x6c00889290b8e)))) (q (q (q (w 0x224401089208167 0xf94032882106c2 0x135427f83fb17de 0x1e9c62387fd002a) (w 0x171c33887b10d9e 0x6c48080111252 0x240403489bd0076 0x1ec43758c470ffa)) (q (w 0x4449485c70ce2 0x229c1ef40158036 0x4400d80b3002a 0x6e04c8010802b) (w 0x243c405809911ad 0x13442148c470022 0x8e2010c00b002a 0x265c330805104b6))) (q (q (w 0x20e45c28b9716c6 0x135406a801b0926 0x311c008889f0476 0x1c9c23e403b8016) (w 0x31fc1b683770a9a 0x5fc1ab87e901e2 0x13a42c081310fe6 0x172c11d80210312)) (q (w 0x1ebc3be87b10e76 0xec6238011113e 0x20e41da817e80cb 0xec032801b0926) (w 0x44623823b113e 0x19e429481528037 0x23f46c184e3047a 0x15d461680d30c1e)))))))) (q (q (q (q (q (q (q (w 0x16a43eb87870bc2 0xee005801109aa 0x17c1c7817f107d 0x207439f803b0a6e) (w 0x1fe446289f706ae 0x160400a823b0036 0x44623818909d2 0x1d0421d401b8042)) (q (w 0x6c010c6ad0746 0x27dc25d401b802a 0x1e6c27b801916d2 0x134426a801b083e) (w 0xafa00cc00b002a 0x210c078801b853e 0x1ec437588e1124a 0x8e201dc7fd113e))) (q (q (w 0x1984028825b02fe 0x4945cb8b63132e 0x311c11d803b076a 0x135420488c906ae) (w 0x134400c892d0022 0x101200ac00b002a 0x6400a89010f36 0x302c4c584f6802b)) (q (w 0x5600a800b09aa 0x17ea00cc00b1511 0x300c022403b8d5e 0x47c0528c47055a) (w 0x11626a8c0b131a 0x5402285930935 0x1a4668889e808b 0x263407d8011008a)))) (q (q (q (w 0x300c6768bda8023 0x29439f845309aa 0x1354605898d023e 0x4600a84530022) (w 0x37c00ac0ed03e5 0x1461b3859c808b 0x1b0438b8d2f0595 0x1bac4b283c502de)) (q (w 0x1ec43d383930e76 0x67c1ab86710bea 0x266118833a80cb 0x1c2059c3a107b1) (w 0xda4118827d0856 0x30e405580c8817b 0x2bfa055c2eb037a 0x34cc24240c18456))) (q (q (w 0x1b3c13a40c59aa6 0x2c05e40c98e76 0x21fc05587e2817b 0x2c67c40ab969e) (w 0x143c0058a6081ab 0x3c63678bf681b3 0x4e207bc39108e9 0x29e468740f98c5a)) (q (w 0x130400641178296 0x2ec466a411d896a 0x1fd426284bf001a 0xb4468340d181a2) (w 0x2ce19580b28263 0x2af209bc6250bd1 0x6fc13d80a51802 0x1fc20a5c3a90d76))))) (q (q (q (q (w 0xb8a003c14b000e 0x224449b414b8016 0x6743ef864482a7 0x5a603482c7094e) (w 0x1b9c38387510709 0x5a40ce86250272 0x172403482c7094e 0x5e628d8d5a82d3)) (q (w 0x24320bfc081040d 0x17e455341818912 0x3640c0800f126e 0x2e2c4aa8361035a) (w 0x25444958809105a 0x3041e6405180a2 0x4941d080c18642 0x3020c0c00b0656))) (q (q (w 0xd2a060c00b0656 0xe7434b8613084e 0xee46ac82e90182 0x93a060c00b09aa) (w 0xba457f822b0062 0x3041b280790656 0xc641ea40318016 0x1e401883cd073a)) (q (w 0xcac17480c106ca 0x78c00583b91ab2 0xba41dc8d590302 0xc6005832b02e2) (w 0x83c01081eb02fd 0xbdc11588f904e2 0xe843c6832105f2 0xcac17481250166)))) (q (q (q (w 0xf8c42f40218016 0x19e414786310566 0x1e456089830d42 0x2d40f18d8906ca) (w 0x1341b383a304f2 0xba401086ad020e 0x2c02880310656 0x29b2010c05104aa)) (q (w 0x24343f18347094a 0x1ab412a82ce8063 0x144010800b0656 0x13601989548043) (w 0xa6c19e80cd00b1 0x59c1e284010272 0x6e41aa8c410ec2 0x2c079841a80a3))) (q (q (w 0x164234884e80b3 0x4e407d803900c2 0x6e401884010192 0x1b3c3798051105a) (w 0x2c743c0873b0dd6 0x235448689510946 0x3644a488f71256 0x25540bb8a5080a3)) (q (w 0x36400789370066 0x16640489511292 0x16403cc2f51059 0x202401088d500a2) (w 0x2db41a580d480a3 0x1b7406686ee80b3 0x287c26889548167 0x2ca05ac00b0dc6)))))) (q (q (q (q (q (w 0x2ce47b80d909d2 0x157c3a184790f65 0x32469f8c408183 0x1b1c06087810e76) (w 0xe403080b301fa 0x36405a875d0272 0xd540dc88f71292 0x2024010882d11aa)) (q (w 0x18648680511256 0x1592059c53d01a9 0x1ce43c0855f000a 0x1b8c37486eb12ca) (w 0x213c04f8164800b 0x157c2b2817b0922 0x1ccc3bb805518d2 0xc436581330272))) (q (q (w 0x23dc0dc800506ae 0xac44aa800b01b2 0x184005892b11aa 0x186404802100a2) (w 0x235405a8b6f0eb9 0x2024028806100f2 0x286c48640218042 0x24dc231804c80a3)) (q (w 0x20b40d68051001e 0x84495880901b2 0x284c0b9404d92a2 0x2c1cd80bf015e) (w 0x1e606c805080c3 0x1e40d08007109d 0x2544010892b1012 0x235402682f5009a)))) (q (q (q (w 0x24dc5ec8954800f 0x1364a8800f0066 0x1c02681b900a1 0x2024495802112a2) (w 0x2d409c400781b2 0x1c010890d00d2 0x136404892b035a 0x2be203cc059000d)) (q (w 0x1e5c4aa409f93f2 0x3c49b820100f2 0x8406c882d009a 0x1e606c89f4809b) (w 0x2c00383e90099 0xde41d18bbc816b 0x68401889830d5a 0x202406c80b5109e))) (q (q (w 0x2c02680071256 0x2d607980a48063 0x13446a82f50061 0x1405989548063) (w 0x36448680690272 0xc417a81b911ee 0x1c010892b1012 0xd8403c4007809a)) (q (w 0x864168b8b12aa 0x2354010803b000d 0xc6005839c8043 0x28e2026c00b04e1) (w 0x2c56140bf8016 0x32600589e08183 0x239a066c00b06dd 0x2c55840d98016))))) (q (q (q (q (w 0x41e0058b2881fb 0x15fa092c00b0dd9 0x2c63e41658016 0x5c60058ab682cf) (w 0x34720b9c00b0761 0x2c0a241778016 0x5ee0058420828b 0x2c6a0bfc00b04dd)) (q (w 0x2c58341818016 0x34e00580d2830b 0xa620c8c00b05b1 0x2c4b741958016) (w 0x6a60058250834b 0x28a20f1c00b18e1 0x2c1d541e58016 0x7ce005825683e3))) (q (q (w 0x10d20b1c00b02c5 0x2c22541f58016 0x8e600583be8457 0xfba11ec00b0515) (w 0x2c105423f8016 0x90600584328417 0x101a121c00b06f5 0x2c05c42518016)) (q (w 0x31e00580c68173 0x1a005c00b054d 0xd5c03c40078032 0x1e00389550042) (w 0x1a010c0df00e1 0x105c00a4007988e 0x8c421589e909fe 0x2f200ac119065e)))) (q (q (q (w 0x36c0384079865e 0x1ab411c40bd8282 0xaec1138aa281b7 0x14b400640df8612) (w 0xf9404382348233 0xd5c100809e8283 0x8d64e5800c813f 0x8e618a838d031d)) (q (w 0x77c0b4c1690fc5 0x95e49588d512f2 0xf2c16d822902ed 0x5de1d0832b0182) (w 0x2552114c4ed0269 0x30212cc8d51716 0x75c0fa86a10c6e 0x18dc3dc41f58d5e))) (q (q (w 0xe8c118832b02ee 0x13ac0be4177837e 0x172438886e70ea2 0x20b4221884f02ee) (w 0x146c2ab85470a92 0x252447b84a30a2e 0x25444048007123a 0x1e64027813682fb)) (q (w 0xd8c19089370b3a 0xd3c1cc832b0cca 0xe8c48689510462 0x217c28189ca826f) (w 0x38c3c584151a4e 0x213c2ba80f314ba 0x4dc448848f126e 0x2474251851b105a))))))) (q (q (q (q (q (q (w 0x24344a88809000e 0x4740b441378746 0x95c6a3895b109e 0x112444889370aea) (w 0x254409b892b011a 0x143c12c8809121a 0x6dc047413791aa 0x139c3f1834707ca)) (q (w 0xcac33385a9090e 0xe8c486834f0732 0x2a462d818e811f 0xe8c4a880f30fe2) (w 0x2c43f14169837e 0x1724247884f02d2 0x2474251817d011e 0x2024003890d12a2))) (q (q (w 0x20b433f83490a1e 0x12543a740b186c2 0xadc28e847b07fa 0xf4422a80690b92) (w 0x1abc223814b03ae 0x19fc41680b11256 0xe8c09b834906c2 0x254448e894911ee)) (q (w 0x2024003890d11aa 0x1672058c94104b2 0x2ffc0bec6611a4e 0x1a466742578746) (w 0x1a7433d8b3884b7 0x190c3238625094e 0x213c081825b0f42 0x17241e882b704ae)))) (q (q (q (w 0x4dc0a583490cfe 0x20b435781d70746 0x2c428885151256 0x243446a8951123a) (w 0x250412c8809000e 0x24746a3812c8163 0x7543f1412d800e 0x40c546819d026f)) (q (w 0x121a0eac007123a 0xe8c195822d0182 0x1a41148a52845b 0x1e2441687e3045a) (w 0x1b8c3a687770176 0x152442784a30d96 0x25444958007123a 0x24da114c809121a))) (q (q (w 0x2b04448865f0426 0x1abc04688b70892 0xe8c4a089510452 0x8a6090859c8427) (w 0x5a43f181b700a1 0x24ac2a4884f02ee 0x20240038951123a 0x20b401d8361105a)) (q (w 0xee4a0821306c2 0x2544028c4a31441 0x95c0ea884e82d3 0x5a4495812d105a) (w 0xe0a096c809121a 0x16a42438a1317ea 0xe64195808f0cca 0x128c1d18231069e))))) (q (q (q (q (w 0x4d2047c951121a 0x23c0348a5309e2 0x1e043bc86eb141e 0x247449584a30ab6) (w 0x2024003890d12a2 0x4b41b0882d0692 0x1c1c19b8136811f 0x4d437f86e7126e)) (q (w 0x24344a885c900d2 0x40c12d87550f42 0x23c0a58257109e 0xec0968361105a) (w 0x2024003890d123a 0xcac023403b9282 0x96401d88d4811f 0x1c125403b8162))) (q (q (w 0x2474337803a8163 0x272c632403b800e 0x1c4459b8a2a825b 0x20b43c881771686) (w 0x155c2aa870d0886 0x252447b85170a36 0x254449b85f91282 0x152442785470a86)) (q (w 0x24209bc007123a 0x20cc0e482e7010e 0x1bac37987e30e22 0x1f0424884a91656) (w 0xd840d68217145a 0x1c48e894911ee 0x287443387e2810f 0x2460bb8b430402)))) (q (q (q (w 0x213c09b8087105a 0x235440485430a92 0xec00e89370bf2 0x250401a895512a2) (w 0x82a043c007123a 0x202204bc32b012e 0x24dc2fc88d50122 0x20b44a8803b003a)) (q (w 0x250401a89550a36 0x25a048c007123a 0x91a04bc34f05f2 0x331c36f80570576) (w 0x120424b8a5a826f 0x40c0d086d1026e 0x144428b8091109e 0x202420f894911ee))) (q (q (w 0x8045a180870bf2 0x24dc448835f06a2 0x235401d801d012e 0x250401a895512a2) (w 0x213a043c007123a 0x1ddc3f1887910ce 0x118c4318a1d105a 0x25c5a18201010e)) (q (w 0x202400e89370bf2 0xd44aa803b11aa 0x2544003891d1282 0x2d0c5f487e2810f) (w 0x7422481df126e 0xec4a8880904be 0x1c48e8941006a 0x2354043892b0d5e)))))) (q (q (q (q (q (w 0x76003891d0cde 0x213c1da817d0d3d 0x36c4130403b8a92 0x31a41e2829b0582) (w 0x1e04081873b0d9e 0x20b401d8563151a 0x1c48e89490a36 0x6e41ab89510946)) (q (w 0x6e44a8890d0912 0xd5c2a983b90d6e 0x1c48e803512aa 0x167201dc809003a) (w 0xed434f865d1b7a 0x21e48e8549109e 0x2464aa835714c5 0x40c42782a30b39))) (q (q (w 0x21c19287e30122 0xee435b851b105a 0x2f641b583570aa6 0x2554404800f126e) (w 0x74003891d006a 0x21e4a0803b12a2 0xadc42780e3104d 0x1df41e2882d17c2)) (q (w 0x1efc3f1873b01e2 0x1a1c24884a90f82 0x24dc2fc8087145a 0x25541ab803b001e) (w 0x24744a88941006a 0x202400e81b9000e 0x2c44a0403b8162 0xae003802a810f)))) (q (q (q (w 0x167409080a902d5 0x6d43f180eb076a 0x2a34048c01d1012 0xac4aa83571012) (w 0xd8c2d04137803a 0x2a320a5c5750462 0xd5c404813701c2 0x4de00e802b12aa)) (q (w 0xb1411d8bc91555 0x63c054841904da 0x35043f181cb1682 0x1c1dc880912a2) (w 0x74015895506ae 0xec49583b5121a 0x154449b40918122 0x3ec081884f0122))) (q (q (w 0x20244a8891d026e 0x740158955000e 0x4bc42740919282 0x2c542638a4d10ee) (w 0xdac3f1887f0dc6 0x2f642fc893f061a 0x2504048800f126e 0xee44048951123a)) (q (w 0xec4958007003a 0x76058802b12aa 0xae46a8087117a 0x2dca01dc6a51491) (w 0x16844b580950cba 0x8c41da833b0123 0x1c00e83690c56 0x25457b884e812b))))) (q (q (q (q (w 0x21c01a895506ae 0x24ac0dc8007123a 0x247204ac8090056 0x4e2097c00703a6) (w 0x160dc851b000a 0x38c61680f311f1 0x6e435f8937003a 0x14416808706ae)) (q (w 0x243404a8069025e 0x23dc404802b1256 0xed40e080a0810f 0x9a419d40958d56) (w 0xda4118862b1762 0x61416f866f1282 0x74003891d0d56 0x13e458640a1810e))) (q (q (w 0x1b543a8860f1282 0x7e437381850be6 0x2eec37e8139126e 0x1c48e882d01d6) (w 0x243405080690056 0x21c00e86ab1012 0x256043801d012a 0x24dc0fc82051281)) (q (w 0x1a45dd86fd0cde 0x1aac48680a1030a 0xac4048087003a 0x217a09bc007123a) (w 0x48c34f80170cf2 0xeec662838f126e 0x14c444087e30586 0x1c1c39c8137105a)))) (q (q (q (w 0x2b1437386e90d56 0x1a404a884f01c2 0x243400e891d0142 0xd5c0438809000e) (w 0x2f8a00bc02b025e 0x24aa043c52f0d62 0x247404386a5136a 0x25600b801d000e)) (q (w 0x2ec045845d16c1 0x1b343be87331066 0x151c0028a970d96 0x113a002c3550a86) (w 0x24dc43b8bbb03d6 0xac00e804b1096 0x1a7a050c809002e 0x217c01486790622))) (q (q (w 0x314c227828d00fa 0x7ac16f834117a6 0xa63558185098a 0x1ba46048a4d109d) (w 0x114449b89190e46 0xa403187e305ca 0x24740c280a100aa 0xac00b83b9000e)) (q (w 0xa600e86ab1012 0x2544aa80051256 0x252447b882d01d6 0x7431e8007123a) (w 0x5c20f88090056 0x15240f1884e800b 0x2554043853d1256 0x1c742504055923a))))))))) (q (q (q (q (q (q (q (q (w 0x16e02d86bd1972 0x6f441383af0321 0x41407f805b0fc6 0x18b409c813301f6) (w 0xd5c4a488f701c6 0xac52e8b4f0372 0x213c002880900aa 0x5c003891d0a92)) (q (w 0x14c44254055803a 0x7400280551256 0xec00e4005802e 0x20b45408103109e) (w 0x2024003891d0056 0x255438e8b788077 0xac1aa80050076 0x21c00e403b905a))) (q (q (w 0x15601d892b002e 0xec49580291059 0x6e407c402980aa 0x8c46b680a68077) (w 0x1ccc045856280ab 0xc0439189d30efa 0x5c00e80ab0076 0x40c427802914ba)) (q (w 0xd5c00281b9151a 0x1c48e802b025e 0x64441340059012 0x45c4cc87e305ee) (w 0x29745a780050476 0x3ec081884f01c6 0x1c48e81b9151a 0x5c40483b9003a)))) (q (q (q (w 0xac09783570052 0xee26282aa800b 0xec42780e115ed 0x202400e8007123a) (w 0x4bc1ab8029002e 0x16002892b0056 0x5e6878a79148d 0x44200ec32d0009)) (q (w 0x25fc014c97501da 0x24742a4884f000a 0x20b2015c8d5000e 0x1f8c0c5814d0cea) (w 0x1403880830216 0x254448684a30056 0x152442783a9038a 0x9640028007123a))) (q (q (w 0x5e42ad402b91aa 0x250405b89630eea 0x254448684a3000a 0x3a4002403b800e) (w 0x1405c803a80b7 0xae12c88d50056 0x146c10b84a912cd 0x73c0ec882d0fc6)) (q (w 0x152420180050326 0xa449b884f0bf2 0x1c48e8005001e 0x23544a8802b0112) (w 0xa6002897f04b2 0xae00282e9138d 0x18ac0d488ab040d 0xee35682e906d2))))) (q (q (q (q (w 0x32a41e9828f0061 0x12943f181d901fa 0x258c3ba855d0922 0xba401d8941016e) (w 0x1c2018c6ad121a 0x146c0cd8031022a 0x213c2a4867d000a 0xae003891d0056)) (q (w 0xac41682e901b5 0x1f4329402b800a 0x1ab4174862b101e 0x88c14483948063) (w 0x1c007803105da 0x7ac1748089040e 0xa401580050d5a 0x19f446a800512fe))) (q (q (w 0xe7c002402984b2 0x9c3c5402b91aa 0x7401581150df2 0x9e46a80050752) (w 0x213c2a4817900a1 0x1c48e8951121a 0x3b43c5402b800a 0x964013802a8063)) (q (w 0x9c0078152804f 0x9e014825912a2 0x1c48e83731405 0x6045a8882c8053) (w 0x1ab4058894102ca 0x213c2a4801d000a 0x9c003891d0052 0xc200ec8d504b2)))) (q (q (q (w 0x22e408a8a03046e 0x23540028007123a 0x280a013c01d01f6 0x252c1d186611326) (w 0x1c48e80270d5a 0x7407d88d5000a 0xd8402d882c803b 0x93200ec01d04b2)) (q (w 0xda4118831f08c2 0x20a43c04027865e 0x143c1a587eb17e2 0x1d62014c6a501aa) (w 0x5640264025804a 0x63c0c5885f015a 0x92015c1c30346 0x7c425b80af05ca))) (q (q (w 0x3543f1834b0386 0x963528ba50052 0x102a014cc9312a9 0xc6089832f01da) (w 0x255446786730e05 0xb1439b86230f3a 0xee0d984a31662 0x274261864d150d)) (q (w 0x2b40c2802b017e 0xed408981c3031e 0x192c53b402b80ee 0x26c0af80cb0e52) (w 0x1dc015826705ca 0x44c0e1818b0012 0x88414a4009876a 0x8e405186151a4a)))))) (q (q (q (q (q (w 0x3194026819110be 0xbe40aa81571332 0x2b40548009014a 0x70c3dd818f0316) (w 0xe2428d81bb0fc6 0xec4a8802512aa 0xed40d981610772 0x141aa80310226)) (q (w 0x26003890d003a 0x243413b80471ad1 0x1dc454e402592a2 0x34a015c3b91862) (w 0x93c332887d041e 0x18dc18d83211346 0xa844a082b70462 0x19cc35186250cde))) (q (q (w 0xa448684a3065e 0xac3f180830a92 0x1dec3ce832f004a 0x128c5e187810e76) (w 0xd54004884f12a2 0x1c48e890d0366 0xa60028553003a 0x23e4029834b1659)) (q (w 0x199417c828d0512 0x3b443e831f049e 0x20c01480c905ba 0x1cec1aa802b0fc6) (w 0x8c43bd879d0f02 0x11c49b858312aa 0x2f0c012824b1282 0x213c19781b30946)))) (q (q (q (w 0x7448680050012 0x25442a98007123a 0xa40f98a168053 0xa6003891d000a) (w 0x2552015c5491925 0x2544015803b80b2 0x213c2a4802910da 0x740d983550012)) (q (w 0x356c003891d121a 0x27f40184009800a 0x24dc41681b306aa 0x74002800f01d2) (w 0x24742a4884f0012 0x2cb2014c951000e 0x119418f828d0512 0x94402282dd045e))) (q (q (w 0xae19780ed10fa 0xd2c02284e505f5 0x3a40f3402b8056 0xcbc20180310056) (w 0x51c283402b8112 0xe4c38a849f1656 0xc3c1bb82d30ac2 0x1edc3df873b0efa)) (q (w 0x146c10b837f0f82 0xa44a488f71ab6 0x100c0c98031109e 0x25542fc8089065e) (w 0x154c00e83b90056 0x3c49b8951000a 0x23946ad40298012 0x1400789370052))))) (q (q (q (q (w 0xa64a88009003a 0xbb443e82a90089 0x2240f9832f03d6 0x140048029000e) (w 0x20b428d809e8057 0x3c49b802b003a 0xa402c89550012 0x97a004c00501d2)) (q (w 0x2184521400f8d5e 0x71c35589ed1592 0x71c0108402803b 0x1ac62c4029865e) (w 0xcbc39b879d004a 0x110446a890d12a2 0x14004892b000e 0x2a741c781828057))) (q (q (w 0x6641aa89510056 0x2354014884f105a 0x2449580050882 0x109402e82088057) (w 0x274c50780cf060a 0xf9439987350e72 0x19941c7858f153a 0x93c18f8321050e)) (q (w 0x9cc1088037045e 0xd541978251008a 0x4ec2bc84a70332 0x23dc023894107fe) (w 0x76c3f18025121a 0x213c48e89510806 0x24ac22088d50052 0x1c002832f0012)))) (q (q (q (w 0x24dc5898864804b 0x1f8c0158955004a 0x2544197840303b6 0x23544168355121a) (w 0x2449580050882 0x1c2010c0050042 0x74405e8403021a 0xcbc004892b0042)) (q (w 0x21f419a4021800a 0x1a9c0768667078e 0x96135852f10d2 0xc841c78a3b0781) (w 0x100c0c98045045e 0x17e4164832f0112 0x1f8c01289550276 0x24dc46a81db06aa))) (q (q (w 0xcbc13584410806 0x39c416808912a2 0x14004892b0042 0x24740138a168043) (w 0x860028021000e 0x1401080ed10f9 0x3654314811c8043 0x1aac1fa402783ba)) (q (w 0x349c0a189728053 0x63c2b580450152 0xae08981c70316 0xac43b83430089) (w 0x840e383b50092 0xae004892b000a 0xd5401081991401 0x2544416802b109e))))))) (q (q (q (q (q (q (w 0x24ac002839711aa 0xae00280e90012 0x24ac01580290009 0x56c2b640298012) (w 0x99c42f80931852 0x742b48185097e 0x24ac3fa86ab000a 0xcfa018c02b0012)) (q (w 0x127411382d7028e 0x1c143448425048a 0x8041f28965141e 0x179414087330e6a) (w 0x9241dd85e70cba 0xe3c34d8a3704e6 0x12cc0918631030a 0x7443b884f08ee))) (q (q (w 0x18f4002894911ee 0xffc1aa802b0d56 0x243403385b7123a 0x23540d780210586) (w 0x2554287882d0052 0x24ac4a080310a5e 0x1f8a003c0070012 0x14003801d968a)) (q (w 0x1e01580091256 0x16a42e68d610bcd 0x48c5f6838f0482 0x1aac48680210966) (w 0x17cc427819906aa 0x24495802b000e 0x1e416802911aa 0x24ac00388770061)))) (q (q (q (w 0x24ac002801d0012 0xc2003c02b0012 0x2449580070a62 0x2f641358936800f) (w 0x2edc09f80248053 0x24aa012c92b083e 0x254401289550052 0x1400480070042)) (q (w 0xe2c14182528057 0x1abc19683d3079e 0xac46a81dd0746 0x244958005004a) (w 0x2352012c0070042 0x2edc4aa80270052 0x84002802503b6 0x1c20f80091256))) (q (q (w 0x289a012c05b12a2 0x16a41c787071792 0x246462482fd0e42 0x12c49b84e50402) (w 0xd54010813b027e 0x15a441681dd11aa 0x1c01284c50d56 0x65c004892b000a)) (q (w 0x840ee88d50586 0x944168daf109e 0x244958005000e 0x1aac12f8005027a) (w 0x244958007004a 0x24ac0128005003a 0x7445ea401d8012 0x1c01286ab003a))))) (q (q (q (q (w 0x1600280091256 0x1e0ed80830805 0x4c4020846b0569 0x5cc0a7804d05a2) (w 0x6f420880a9037a 0x76258800c8013 0x38c052822f1115 0x1d4052402181e6)) (q (w 0x6e404240258102 0xa62a185fc804f 0x12015c6671a4d 0x309c0024031859a) (w 0x2974004859c806f 0x2425c88408013 0x207c3ed80e300da 0x231c0dc8bf7043e))) (q (q (w 0x19b43e882310486 0x1b3c5f380110ce6 0x11b43d7877d0f62 0x107c63a87ad0f3a) (w 0x12020c0050b8a 0x10448f80498cda 0x1e3a020c0050022 0x341f28265025a)) (q (w 0x297423b847f01e6 0x207c4be823101c6 0x5d40028011122a 0xd3c3338a72809b) (w 0xf82028c81707c2 0x19b402640538452 0x1e74236875317ce 0x27dc2e2841f0f5a)))) (q (q (q (w 0x28c428886170a9a 0x1463a87af0efa 0xe8c1ee404d8082 0x5246c388c701f6) (w 0x171400889151082 0xde40b8405b800a 0x134336805a80bb 0x82026c0050082)) (q (w 0x8641288cd0656 0x30434385f91045 0x19840b18d130692 0x2594047834f0656) (w 0x2d202dc3b50f4e 0x15453781210236 0x19f4008855700b6 0x2202ac3b50326))) (q (q (w 0x38c02987d300da 0x154468850f00a2 0x171420f80210462 0x31d43d7877d0946) (w 0x6e4002804113ee 0x172004c04d036e 0xbe42438129009e 0xf74118866505ee)) (q (w 0x1f241d1834f0656 0x2441c8847101a 0x1340dc81a1036e 0x14008804113ee) (w 0x2600280110d92 0x14008866d0319 0x349c3dd82348043 0xed452e859d0242)))))) (q (q (q (q (q (w 0x1f440398021068a 0xc40c981b900fe 0x2c8c1f280370022 0x1ebc3a980690b96) (w 0x860028009113e 0xae273802b0b39 0xac50984150b39 0x210448983b50aea)) (q (w 0x33c43368915103e 0x2c8c1f280210926 0x1e9c01b80690022 0x172c44f87af0ea6) (w 0x246a004c0050012 0x1400880090092 0x445f280050cd6 0x1400880d7000a))) (q (q (w 0x24f40ff8db68013 0x12010c1010e1e 0x51448f402b8cd6 0x7d2018c0050022) (w 0x318440f88c70752 0x10600280110b0e 0x474385852d005d 0x23406384470a06)) (q (w 0x231a017c5750d5e 0xed45a0802f18c2 0x244c07d85250fb6 0xb344f181350326) (w 0x1b3c375804100d2 0xc40088c750f62 0x231a017c009000a 0x4448a81490892)))) (q (q (q (w 0x89422f4041800a 0x8ac55782e1020e 0x8435782970576 0x3ec46387db0746) (w 0x4d40cf819d103e 0x1a416681fb13e6 0x1bac2e285bd0082 0x31d43d886cf0e12)) (q (w 0x4442088dd122e 0x2454018802f000a 0x19ac00280110012 0x26002866d000a) (w 0x135467180e30b29 0xbe00880048043 0x2600480050d92 0x24002801101ad))) (q (q (w 0xc600887fa8013 0x4448a4041800a 0xbc348891e809b 0x24002804d06d2) (w 0x146008891e809f 0x13e002866d009d 0xdc352817b103d 0x13c004802f17ca)) (q (w 0x4240028051009a 0x24002804d00a2 0x44420404f8092 0x15600888c680a7) (w 0x18f402dc0111525 0x24202ec0050012 0x443158099076a 0x1341b4841f0462))))) (q (q (q (q (w 0x444884067800a 0x16fc0a5891280d7 0x18f448b80650c56 0x19c0298011000a) (w 0x1eea032c005009a 0x2a1469281bd01f6 0xdc0dc8913103e 0x17cc1da89111036)) (q (w 0x107c029802f0fb6 0x1cec68786eb009a 0x227c3d887a706ae 0x13c02e800900ca) (w 0x67c00d4037800a 0x1bac4b28803006e 0x62444f87b10f4e 0x1741dc835700ca))) (q (q (w 0x13c0028009083e 0x12004c0050cda 0x4446e401b84fe 0x143358008806f) (w 0x1433680050062 0x4cc01c829c8013 0xe633887b10dd6 0x1402882430099)) (q (w 0x13c02a8004809f 0xa7401c8000809f 0x19c43d886eb0266 0x207401089008003) (w 0x1f6c15183a68043 0x17647f8841103e 0x29fc02e879b0041 0x1760a289108043)))) (q (q (q (w 0x1cec1308d530001 0x1b1436986710f62 0x244a032c1b90e26 0x7c25740678022) (w 0xa7401c8065003f 0x1ec43678db10372 0x2032c0050ce2 0x1ec439d82611aa2)) (q (w 0x1c4c36286d30ce2 0x36c414e8039003e 0x1433887b10d9e 0x3c431e80208003) (w 0x67c0da86710f62 0x1340328001000a 0x8541d24001800a 0x1a5400885a6803f))) (q (q (w 0x190c1188d6d0bee 0xe3c152834901f6 0x6e4674815d0266 0x1e743d886eb0e76) (w 0xaf400286710f5a 0x14c5af805c8043 0x8600280510042 0x134010819f0ded)) (q (w 0x1cec0278001057a 0x1400486710f62 0x2a4c12a80548003 0x240028219009a) (w 0x4448d40218002 0xd2454a816c8073 0xbc0f7838f0a6e 0x13e002804d0772)))))))) (q (q (q (q (q (w 0xe402781090035 0x14010804d00a2 0x114c48540018002 0x62c080008037) (w 0x103455d8025047d 0x8647488d911ba 0x7e2ba8dbd003d 0x8546de8a910149)) (q (w 0x246c2dc80670aea 0x9633985a90d22 0xbc48a88ff123e 0x2400280210002) (w 0x7e1b5801e8003 0x865f58635134d 0x2027c1f7074d 0x207a000c0050cda))) (q (q (w 0x1ec448880f102fe 0xb04002867102ba 0x7bc463891b06a6 0xd401280c90486) (w 0x24456800104e6 0x2514002802f0fa2 0x72000c005005e 0x219c3ed401d897a)) (q (w 0xd540298063103e 0x171c621805f053a 0x6e4002891711ba 0x17e2e98690804b) (w 0x17c48d802500b9 0x22b40008035031a 0x24002802f0fa2 0x9603188308003)))) (q (q (q (w 0x251201ac5cf0349 0x6002802f0002 0x30fc0c381510019 0x48403780a900c2) (w 0xe8431e87f10186 0x19ac000405d837e 0x4447f4001800a 0x186008881e80bf)) (q (w 0x13402a801f012d 0x27dc030800900be 0x19c2032c0050002 0x19c2dc806d967e) (w 0x44027801f1236 0x13402f806100ca 0x1400089f70012 0x1433580050cda))) (q (q (w 0x1abc0e6825e809f 0x14c02f80111222 0x1124035406580aa 0x1402a8005009e) (w 0x1c4015804c80e3 0xae002866d000a 0x212c22785210231 0x1f6a038c1eb0096)) (q (w 0x16e449f82850282 0x114c1ab80050bf2 0xd41f88a7080eb 0xdac03a80670aea) (w 0x246c01580010cfa 0x17c027806b08a6 0x16ec02480050012 0x433e845300e2))))) (w 0x124035800900be 0xd60b08005009e 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,83571205644313),(1,8412152194057900466201),(2,983093),(3,1013411081496961064),(4,10201145397),(5,1085494518890438846),(6,14631420108),(7,123708548587680),(8,1761401),(9,77380144857960215316136109),(10,127008022667304),(11,29318849472622859036835857),(12,16980386007),(13,1080987620056367176),(14,119860794826897),(15,1040457421494132776),(16,1044962121036144830),(17,15504023604),(18,1261030437598470161),(19,37783101264002721608179737),(20,4612122917624860868640),(21,684582331289501721),(22,15369576601),(23,1761333),(24,83571004588056),(25,139104328802505),(26,684576283103043609),(27,8120877123),(28,131949516423254),(29,16174252152),(30,1040457422433624104),(31,262474118556631218402674139167),(32,83568655507480),(34,1253510),(35,8523427204029648142376),(36,712757),(37,16175112393),(38,126451958202454),(39,684600473231360025),(40,138546787590230),(41,86869539471390),(42,105561237143616),(44,16980516984),(45,66527970377792),(46,7416460399781033943153),(47,109959283654728),(48,85770027843612),(50,4464544458685771415582),(51,125352446558294),(53,123153423269974),(54,563016480854646837),(56,1135039612349653032),(57,117658214146076),(58,315819425117086194352625189313842728206361),(60,8892371093249694539816),(68,110511187370024),(82,9798992004),(89,16980517021),(92,127006546272296),(98,34156213156237182209867793),(100,1564844),(102,139100905914420),(104,132506252443863),(108,1153060605512843316),(110,4362502177),(111,34155991790795351010910216),(114,1204276),(119,138546787024920),(122,1286196),(123,18777495598732707710884520403459776543),(135,1080990918591586436),(145,132506252337342),(146,16174817332),(174,36573843402994766131363865),(179,140754468847788),(183,114859759342582636816474144),(198,139102582915136),(200,132503634845841),(202,16175079596),(213,309519165702284251852175548441),(216,1139532216121892960),(242,17181941932),(246,548888),(249,1085494514057388072),(254,89464348029149190027550728),(257,34154847921514999659601945),(262,95118829191208),(266,127008962027560),(269,15385719582238077272117),(270,140753663434912),(279,11208286248),(280,15503515688),(281,127004801294376),(286,57733181584610906826932264),(292,5192893615155299776852430391975977),(294,8560118003802200670248),(303,140752589496480),(304,3910993502291873857566),(329,132506655137832),(335,1261030437799796741),(358,544975689837969433),(375,1080992019110461481),(376,1466420),(377,37783101282017119312257049),(389,31435650370187261385113608),(391,11806208975238309601309),(403,12415565864),(404,12416393268),(407,12416393256),(422,14905446628856040898589),(428,11806208965891655467037),(429,3568289390562598732611920067987327424508715033),(437,128108608430120),(438,12987070831177366765599),(443,11806479192865621934111),(448,139100905906228),(451,10201260056),(475,479138343962291096286975437379767795712031),(484,125908443381812),(493,14430052509),(499,881519697280694527320983674912),(501,117661166936136),(507,1085494518890438832),(519,96719710835868969290072105),(522,127008761307271),(540,84122774044758),(544,123708011388968),(553,15101255881),(555,11806479219254303629329),(563,2535600816102031415762283099578393),(568,15034138720),(574,4464580475937112850464),(583,29319661219451688064376857),(597,2398355979149364109334),(614,140752992264399),(655,307041169708493860410606764060),(679,1080989268317249641),(699,15436906723),(704,876630),(716,262462935697620345009482309662),(733,15436791929),(760,132507124900030),(761,132506655137951),(839,77380587633869427754893521),(860,1253428),(871,3547445),(872,3468379737510031597590),(884,3514649),(885,3547417),(893,1089588),(899,3481897),(916,17181663391),(917,12953116724),(925,3547457),(930,15385071003414905135145),(932,14942322109752514502662),(939,139104395993140),(941,14610298737421724516418),(958,3514721),(961,3416421),(999,1139534415548227636),(1002,125358687854692),(1026,139103389237300),(1034,2292162378419719047767606014713864),(1037,1878056573977665577),(1061,132506252443849),(1067,103366442385460),(1070,117658012532764),(1076,1139542662422733010),(1083,123709890871416),(1108,309519165960682786820964196377),(1146,5111761500255745718640966422413385),(1156,96718677764131256136867865),(1177,7896071240446439505981),(1187,436896997979709465),(1199,3579060201952221798408),(1202,3416445),(1216,101166211129497),(1222,1761430),(1247,7084410015748688412725),(1252,139103321391190),(1256,633901773896658352168423358624),(1269,16980385980),(1275,68725986730013),(1281,15436021847),(1283,2629929),(1291,1884247),(1297,4612122918174146920480),(1306,4612122919274463854624),(1309,176480005750844),(1315,10330613552982870114321),(1339,15973703870),(1341,2398346971950310694934),(1352,16779067539),(1353,117655261069376),(1400,16778772591),(1401,1445724207446794300),(1402,1878069771674361916),(1426,17181941950),(1432,11806425149670160670752),(1441,125351909728297),(1443,140752589529289),(1444,1261061224729354257),(1455,1761439),(1456,2271892346101135253292025345753104),(1458,7674777890300112208007),(1461,257506036793998641153001570312),(1477,2072769),(1478,34155733495824480477560849),(1496,132506655138011),(1526,140754267545831),(1542,1080994217999245484),(1568,11806353092076257116189),(1569,4464621008333759127584),(1580,16980476129),(1582,544991084275998761),(1583,84121028665405),(1588,96718677692073663508422681),(1599,12986944720490987782175),(1608,75566719199002082642485398),(1609,563003286044024861),(1611,10330568530181138620424),(1638,1387177408666705956),(1679,1044949476249731207),(1683,1040435979473903751),(1691,981896882443313287),(1697,14362542104),(1755,14647012049144898576388),(1761,16107044951)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2742456 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0xdac00f807500cd 0x19f400280711236 0x1422985bb08a6 0x17c035803500c2) (w 0x24027802b0092 0x3200fc001000a 0x1ca41da8b470246 0x3174033402b8d56)) (q (w 0x2a4c1ab80050096 0x7c00080390022 0xd6002800900be 0x19400285c700d9) (w 0xd42a980090002 0x2cc2027c01f000a 0x1f6a032c357033e 0x75c0ef881f004a))) (q (q (w 0x19402a8453001e 0x19c43d8873b0dd6 0x401a85c7009e 0x14004805f003e) (w 0x5740b78598801f 0x1cec1ab81b918d2 0x1b3c66687a712ca 0x142e086710f62)) (q (w 0x12c033805b0402 0x17c00280390b02 0x36dc5234025800a 0x15942a5875b16c2) (w 0x1d1433f86010abe 0x1df414f836d1036 0x1ec43d387af0dd6 0x12c03385c10ce2)))) (q (q (q (w 0xe402f80370b02 0x9601281a1000a 0x14c1ed805d0fb5 0x1ec4375805f1692) (w 0x1402a85c70ce2 0x160423389f700c2 0x140128027006e 0x14004800f00d6)) (q (w 0x14336801f0002 0xd5c57a40018082 0x1433680008013 0x23fc2df89128003) (w 0x4002854f00f2 0x7e10a810e801f 0x11c448d82931229 0x115c3ed4025805e))) (q (q (w 0x3a41978007103e 0x1e00080090e66 0x26fc119813b0645 0xa44074804513a2) (w 0x21a44f581b10cce 0x247c62c86a70ce6 0x244c31e83b9000e 0x1e0008471000a)) (q (w 0x24540038441118d 0xbc012800108e2 0x261978046800f 0x1c0008915005a) (w 0x9c00f804c804f 0x400280250c7a 0x7cc0004007800e 0x143368006803f))))) (q (q (q (q (w 0x9340768438800f 0x2241b5832f0462 0x3a447a40258002 0x9e1dc80010cfa) (w 0xd5418780f708f9 0x15942a283e70a3e 0x21040d38c7f0ac6 0x4ac0f680271302)) (q (w 0x8c4000832f00ce 0x1cec00f80390946 0x1df43d387830f62 0x5400286710f5e) (w 0x14012805f001e 0x22007c5810002 0x3c0168001007a 0x19b42c980070002))) (q (q (w 0x2e402a4007800a 0x1c00080050092 0x2c92003c0050b76 0x207c1aa8c41071e) (w 0x2646386a50166 0x1e0028011000d 0x19c43d8873b0011 0x247c002891b1716)) (q (w 0x1ca004c02f08e2 0x14017800101d2 0x5601687d4801f 0x3c0d983551885) (w 0x1c2388009031a 0x26017891f000a 0x1a9c62c829103c9 0x247c004800f93d6)))) (q (q (q (w 0xbc42e4009805e 0x86c3d3401f8002 0x19f401780050ce2 0x19b4004801f02c2) (w 0x541f54009800a 0x17042e5802f0002 0x600380050012 0x19b41e440058d72)) (q (w 0x2600080f4800f 0x17a003c001000d 0x4400340158cda 0x6e00d891a800f) (w 0x39200fc0010df5 0x49c05240258002 0x24744c6801f023e 0x40118a17000e))) (q (q (w 0x1bc03d80a4800f 0x9e00082f08047 0x1f3a016c0010701 0x442b402f8002) (w 0xde00080cc806b 0x49201ec00101b1 0x400140418002 0x11600087568007)) (q (w 0x2012023c0010e55 0x407740498002 0x13600083288097 0xc9a027c00101b9) (w 0x410640538002 0x6000840e80b7 0x29202ac05511a9 0xd6200fc025003e)))))) (q (q (q (q (q (w 0xd2012c1fd140e 0x10c064805b047a 0x7c117831f0636 0x21da01ac053004e) (w 0x7a021c56716ca 0xc44044047808e 0x141c34031800a 0x19b400140058062)) (q (w 0x14e0038035000a 0x14e029866d00d5 0x28d201dc03b12a1 0x11545b0405b8a92) (w 0x29dc0108017001a 0x18ac2e9854709de 0x146c50b8c931446 0x6e4001835d0052))) (q (q (w 0x213c1da8007006a 0x20b428d835d00b6 0x6e44a488f70012 0xd401d80050006) (w 0x860298951000e 0x24aa014c04711a9 0x8602980290042 0x8601080531219)) (q (w 0x2c1fb83ad0321 0xee409581e10b76 0x1aac12f8453000a 0x2e010802b0012) (w 0x212a01dc4e51095 0x7c037803b0086 0x2401581e10016 0x1409586ab04be)))) (q (q (q (w 0x6a005c3b90042 0x2e010800b1b86 0xa400dc66d1525 0x2e01084530016) (w 0x2c00ac0151219 0x13c00282cd0017 0xae41ad4021806a 0x7f41bb836d076e)) (q (w 0x126438387390f02 0xc2c37386e90dd6 0x25542e18c97091e 0x252449b88f7109e) (w 0x1c01a800300d2 0xae02c892b009e 0x285c01dcd27003d 0xc01583b5004e))) (q (q (w 0x844958007006a 0x6a015c00b000a 0x10446a40118022 0x254200dc02b0022) (w 0x6c015cdc30072 0xb9426682488037 0x34410e81e110ee 0x1aac004819516be)) (q (w 0x18ac2f84039806a 0x3420a801e8083 0xd741dd82b70026 0x2fb432e8009105a) (w 0x1144aa804f0d56 0xe3c0648bb10c56 0x325c37487390082 0x247450185f3109e))))) (q (q (q (q (w 0x4ac20f80210072 0xee4005800500d2 0xa2005c0350036 0x2e015800b0022) (w 0x360038b430069 0x60008c5f15e5 0xbc3478c0d1a3d 0x14bc62c801f0ce6)) (q (w 0x1aa008c0070d4e 0x19b401a80070006 0x2444019892c8027 0xd400380031202) (w 0x6e02989548007 0xfcc1f68d370149 0x8c00e843d087e 0xbbc0248a9109ae))) (q (q (w 0x1c01a86730aee 0x40c16284aa803b 0xfc4af401f806a 0xd4081802516d6) (w 0xd3424b87488043 0x15c53d89470da2 0x164c00f83930042 0x40c5c687e3003a)) (q (w 0xb14006863d0a92 0x24dc4a4892b009e 0x1c01a8009105a 0x3457880c4803f) (w 0x5c07d8c908043 0x37c01082610672 0x7a403184a9004a 0x18f42c9801d0fc6)))) (q (q (q (w 0x13c09583b9001a 0x20b449b89491256 0x213c1da86730012 0x2502006c007006a) (w 0x213c1da800d0076 0x14c00d8027003e 0x14005863d0006 0x20b2001c053121a)) (q (w 0x24dc2fc88a90012 0x14005800300a6 0x2082006c007006a 0x34490800905e6) (w 0xd40058003000a 0x27ac0284003800e 0xbbc31b8166801b 0x1a9c008802d006e))) (q (q (w 0x1c01a8051001a 0xc005863d0cda 0x3e0078954801b 0xfaa006c003001a) (w 0x34487890d0032 0x28ec484400d8006 0x17e4004882d06ba 0x6aa00bc9370023)) (q (w 0x244c004881f1266 0x1c01a84530772 0x6c33680168037 0x2c0068003000a) (w 0xe00a8007006a 0x360038067126d 0xc03488150015 0x24ac49b81b9006a))))))) (q (q (q (w 0x160028013000e 0x350a009c9c912a9 0x644f5803d009a 0x24da00ac04b0d4e) (w 0xc433688090002 0xd4002800b002a 0x13c1664001800e 0x4e0098035000f)) (q (w 0xd400180070001 0x340098011000f 0x400280030016 0x19b4007400d806a) (w 0x20b41ae8202801f 0x3400780070012 0x14001800b0002 0x11c02a4001806a))) (w 0xa2001c66d0002 0x30002 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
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
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h44 h59 h64 h74 h91 h106 h108 h111 h122 h124 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2742456 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3933,(R u1 Z5 1),(R u1 Z5 1)⟩,Z898,Z1774,Z2770⟩,⟨⟨Z183,Z4010,Z183,Z183⟩,(R u85 Z1103 85),(R u37 Z1970 37),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z517,Z4105,Z517,Z517⟩,(R (R (R (R Z1311 u10 10) u25 25) u28 28) u58 58),(R u37 Z2278 37),Z3506⟩,⟨Z748,Z1544,(R (R Z2563 u49 49) u58 58),Z3764⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3952,(R u1 Z39 1),(R u1 Z39 1)⟩,Z933,Z1822,Z2803⟩,⟨⟨Z288,Z4030,Z288,Z288⟩,(R u21 Z1140 21),Z2026,(R u127 (R (R Z3262 u111 111) u123 123) 127)⟩,⟨⟨(R u91 Z555 91),Z4133,(R u91 Z555 91),(R u91 Z555 91)⟩,(R (R u91 Z1392 91) u123 123),(R u106 Z2356 106),Z3568⟩,⟨Z784,(R u91 Z1585 91),(R Z2642 u123 123),Z3832⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3971,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1011 u28 28),(R u37 Z1880 37),(R Z2880 u64 64)⟩,⟨⟨Z400,Z4065,Z400,Z400⟩,Z1197,Z2052,Z3323⟩,⟨⟨(R Z616 u108 108),(R Z4151 u124 124),(R Z616 u108 108),(R Z616 u108 108)⟩,(R u85 Z1475 85),Z2379,Z3633⟩,⟨Z807,(R Z1630 u64 64),Z2662,Z3879⟩⟩,⟨⟨⟨Z156,Z3991,Z156,Z156⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1911 37),(R u121 Z2941 121)⟩,⟨⟨(R u74 Z491 74),Z4085,(R u74 Z491 74),(R u74 Z491 74)⟩,Z1222,(R u106 (R u74 Z2150 74) 106),Z3432⟩,⟨Z671,Z1519,(R Z2459 u64 64),Z3670⟩,⟨Z824,(R u101 (R u65 Z1703 65) 101),(R Z2694 u124 124),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3937 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,Z906,Z1797,Z2778⟩,⟨⟨Z187,Z4014,Z187,Z187⟩,(R u85 Z1107 85),(R u101 Z1988 101),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R Z538 u27 27),Z4109,(R Z538 u27 27),(R Z538 u27 27)⟩,(R u74 Z1322 74),(R u101 Z2310 101),Z3515⟩,⟨(R Z772 u111 111),Z1549,(R Z2588 u122 122),Z3810⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3956,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z962 u27 27),(R Z1843 u44 44),(R Z2832 u63 63)⟩,⟨⟨Z331,Z4036,Z331,Z331⟩,(R u85 Z1157 85),Z2031,(R u127 Z3294 127)⟩,⟨⟨Z560,Z4137,Z560,Z560⟩,(R u91 Z1423 91),(R u106 Z2362 106),Z3598⟩,⟨Z788,(R u127 Z1589 127),Z2647,Z3860⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3975,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1018,(R u101 Z1891 101),Z2888⟩,⟨⟨Z404,Z4070,Z404,Z404⟩,Z1202,Z2056,Z3328⟩,⟨⟨Z622,(R Z4156 u124 124),Z622,Z622⟩,Z1500,Z2389,Z3649⟩,⟨Z811,Z1646,Z2666,Z3897⟩⟩,⟨⟨⟨Z161,Z3997,Z161,Z161⟩,(R u85 Z1064 85),(R u101 Z1934 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u106 (R u74 Z498 74) 106),Z4089,(R u106 (R u74 Z498 74) 106),(R u106 (R u74 Z498 74) 106)⟩,Z1226,Z2170,Z3437⟩,⟨(R Z697 u10 10),Z1529,(R (R Z2482 u108 108) u111 111),Z3716⟩,⟨Z829,(R Z1734 u42 42),(R Z2699 u124 124),Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3942,(R u65 Z26 65),(R u65 Z26 65)⟩,Z922,Z1801,Z2793⟩,⟨⟨Z247,Z4021,Z247,Z247⟩,(R u85 Z1111 85),Z2011,(R Z3206 u122 122)⟩,⟨⟨Z543,Z4124,Z543,Z543⟩,(R u91 Z1372 91),Z2332,Z3522⟩,⟨(R Z776 u111 111),Z1556,(R Z2593 u122 122),Z3820⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3961,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,(R u91 Z971 91),Z1854,(R u127 Z2840 127)⟩,⟨⟨Z344,Z4041,Z344,Z344⟩,(R u85 Z1170 85),Z2044,Z3304⟩,⟨⟨(R (R Z587 u10 10) u44 44),Z4142,(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,Z1431,(R u106 Z2368 106),Z3613⟩,⟨Z792,(R u91 Z1596 91),Z2654,Z3864⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3979,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1037,(R u101 Z1898 101),Z2906⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4074,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,Z1214,Z2060,Z3341⟩,⟨⟨Z648,(R Z4162 u124 124),Z648,Z648⟩,Z1507,(R Z2408 u63 63),Z3656⟩,⟨Z816,Z1656,Z2677,Z3901⟩⟩,⟨⟨⟨Z175,Z4001,Z175,Z175⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1940 101),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u74 Z502 74),Z4094,(R u74 Z502 74),(R u74 Z502 74)⟩,(R u121 (R u91 Z1265 91) 121),(R u59 Z2190 59),Z3456⟩,⟨(R u74 Z715 74),Z1536,(R (R Z2486 u108 108) u111 111),Z3752⟩,⟨(R u85 (R u65 Z862 65) 85),(R u106 Z1752 106),(R u101 (R u85 Z2742 85) 101),Z3923⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3947,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z928,Z1813,Z2797⟩,⟨⟨Z284,Z4026,Z284,Z284⟩,(R u21 Z1130 21),Z2022,(R u127 Z3252 127)⟩,⟨⟨(R u91 Z548 91),Z4128,(R u91 Z548 91),(R u91 Z548 91)⟩,(R u91 Z1384 91),Z2344,Z3546⟩,⟨Z780,(R u91 Z1580 91),Z2630,Z3827⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3966,(R u1 Z90 1),(R u1 Z90 1)⟩,Z985,Z1867,(R u127 Z2852 127)⟩,⟨⟨Z372,Z4045,Z372,Z372⟩,Z1187,Z2048,Z3317⟩,⟨⟨(R (R (R Z591 u10 10) u28 28) u44 44),Z4146,(R (R (R Z591 u10 10) u28 28) u44 44),(R (R (R Z591 u10 10) u28 28) u44 44)⟩,(R u21 Z1449 21),(R u106 Z2372 106),Z3618⟩,⟨Z796,Z1606,Z2658,Z3874⟩⟩,⟨⟨⟨Z150,Z3984,Z150,Z150⟩,Z1041,(R u37 Z1907 37),Z2910⟩,⟨⟨(R u65 Z446 65),Z4079,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1218,(R u121 (R u106 Z2100 106) 121),Z3399⟩,⟨Z660,Z1514,Z2444,Z3663⟩,⟨Z820,(R u37 (R u1 Z1666 1) 37),Z2685,Z3906⟩⟩,⟨⟨⟨Z179,Z4006,Z179,Z179⟩,(R u21 Z1080 21),(R u37 Z1960 37),(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨(R u74 Z506 74),(R Z4098 u124 124),(R u74 Z506 74),(R u74 Z506 74)⟩,(R u121 (R u91 Z1277 91) 121),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3488⟩,⟨Z741,Z1540,Z2541,Z3760⟩,⟨Z883,Z1761,Z2764,Z3928⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3934,(R u1 Z6 1),(R u1 Z6 1)⟩,Z899,Z1788,Z2771⟩,⟨⟨Z184,(R Z4011 u124 124),Z184,Z184⟩,(R u85 Z1104 85),(R u37 Z1972 37),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z519,Z4106,Z519,Z519⟩,(R (R (R (R Z1312 u10 10) u25 25) u28 28) u58 58),(R u37 Z2285 37),Z3509⟩,⟨Z749,Z1545,(R (R Z2565 u49 49) u58 58),Z3776⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3953,(R u1 Z45 1),(R u1 Z45 1)⟩,Z934,(R Z1839 u44 44),Z2804⟩,⟨⟨Z289,(R Z4031 u124 124),Z289,Z289⟩,(R u21 Z1142 21),Z2028,(R u127 (R (R Z3263 u111 111) u123 123) 127)⟩,⟨⟨Z556,Z4134,Z556,Z556⟩,(R (R u91 Z1393 91) u123 123),Z2358,Z3569⟩,⟨Z785,(R u127 (R u91 Z1586 91) 127),(R Z2644 u123 123),Z3854⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3972,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1013 u28 28),(R u37 (R Z1888 u5 5) 37),(R Z2881 u64 64)⟩,⟨⟨Z401,Z4066,Z401,Z401⟩,Z1199,Z2053,Z3325⟩,⟨⟨Z618,Z4152,Z618,Z618⟩,(R u85 Z1487 85),Z2383,Z3635⟩,⟨Z808,(R (R Z1631 u28 28) u64 64),Z2663,Z3881⟩⟩,⟨⟨⟨Z158,Z3992,Z158,Z158⟩,(R u85 Z1060 85),(R u37 Z1913 37),(R u121 Z2942 121)⟩,⟨⟨(R u106 (R u74 Z492 74) 106),Z4086,(R u106 (R u74 Z492 74) 106),(R u106 (R u74 Z492 74) 106)⟩,Z1223,(R u106 (R u74 Z2152 74) 106),Z3433⟩,⟨Z691,Z1521,(R (R Z2460 u44 44) u64 64),Z3689⟩,⟨Z825,(R u101 (R u65 Z1704 65) 101),(R Z2695 u124 124),(R Z3915 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3938,(R u65 Z22 65),(R u65 Z22 65)⟩,Z908,Z1798,Z2790⟩,⟨⟨Z188,Z4017,Z188,Z188⟩,(R u85 Z1108 85),(R u101 Z1996 101),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z539,Z4110,Z539,Z539⟩,(R u74 Z1326 74),(R u101 Z2311 101),Z3517⟩,⟨(R Z773 u111 111),Z1551,(R Z2589 u122 122),Z3811⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3957,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u91 Z967 91),(R Z1844 u44 44),(R u127 Z2837 127)⟩,⟨⟨Z333,Z4037,Z333,Z333⟩,(R u85 Z1159 85),Z2034,(R u127 Z3298 127)⟩,⟨⟨Z565,(R Z4138 u124 124),Z565,Z565⟩,(R u91 Z1425 91),Z2365,Z3599⟩,⟨Z789,(R u91 Z1591 91),Z2649,Z3861⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3976,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1027,(R u101 Z1894 101),Z2893⟩,⟨⟨Z405,Z4071,Z405,Z405⟩,Z1205,Z2057,Z3331⟩,⟨⟨(R Z643 u5 5),(R Z4157 u124 124),(R Z643 u5 5),(R Z643 u5 5)⟩,Z1501,Z2391,Z3651⟩,⟨Z812,Z1653,Z2667,Z3898⟩⟩,⟨⟨⟨Z164,Z3998,Z164,Z164⟩,(R u85 Z1065 85),(R u101 Z1935 101),(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨(R u74 Z499 74),Z4090,(R u74 Z499 74),(R u74 Z499 74)⟩,Z1227,(R u59 Z2187 59),Z3439⟩,⟨(R u74 Z698 74),Z1530,(R (R Z2483 u108 108) u111 111),Z3733⟩,⟨Z830,(R Z1737 u42 42),(R u37 (R u21 Z2710 21) 37),Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3943,(R u65 Z27 65),(R u65 Z27 65)⟩,Z924,Z1808,Z2794⟩,⟨⟨Z261,Z4022,Z261,Z261⟩,(R u85 Z1112 85),Z2016,(R Z3207 u122 122)⟩,⟨⟨(R u91 Z544 91),Z4125,(R u91 Z544 91),(R u91 Z544 91)⟩,(R u91 Z1373 91),Z2333,Z3524⟩,⟨Z777,Z1561,Z2594,Z3821⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3962,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,Z972,Z1863,(R u127 Z2841 127)⟩,⟨⟨(R Z349 u69 69),Z4042,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1171 85),Z2045,Z3305⟩,⟨⟨(R (R (R Z588 u10 10) u28 28) u44 44),Z4143,(R (R (R Z588 u10 10) u28 28) u44 44),(R (R (R Z588 u10 10) u28 28) u44 44)⟩,Z1432,Z2369,Z3615⟩,⟨Z793,(R u127 (R u91 Z1597 91) 127),Z2655,Z3866⟩⟩,⟨⟨⟨Z139,Z3981,Z139,Z139⟩,Z1038,(R u101 (R Z1904 u69 69) 101),Z2907⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4075,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,Z1215,Z2061,Z3357⟩,⟨⟨Z651,Z4163,Z651,Z651⟩,Z1511,Z2435,Z3658⟩,⟨Z817,Z1657,Z2679,Z3903⟩⟩,⟨⟨⟨Z176,Z4002,Z176,Z176⟩,Z1076,(R u101 Z1941 101),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨(R u106 (R u74 Z503 74) 106),Z4095,(R u106 (R u74 Z503 74) 106),(R u106 (R u74 Z503 74) 106)⟩,(R u121 Z1268 121),(R (R Z2192 u41 41) u44 44),Z3458⟩,⟨Z721,Z1537,(R Z2487 u108 108),Z3756⟩,⟨(R u85 (R u65 Z868 65) 85),(R u106 Z1753 106),(R u101 (R u85 Z2745 85) 101),Z3925⟩⟩⟩,⟨⟨⟨⟨Z35,Z3948,Z35,Z35⟩,Z929,Z1814,Z2798⟩,⟨⟨Z285,Z4027,Z285,Z285⟩,(R u21 Z1131 21),Z2023,(R u127 (R (R Z3258 u111 111) u123 123) 127)⟩,⟨⟨(R u91 Z550 91),Z4129,(R u91 Z550 91),(R u91 Z550 91)⟩,(R (R u91 Z1389 91) u123 123),Z2345,Z3550⟩,⟨Z781,Z1582,Z2632,Z3828⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3967,(R u1 Z92 1),(R u1 Z92 1)⟩,Z989,(R Z1868 u108 108),Z2855⟩,⟨⟨Z378,Z4046,Z378,Z378⟩,Z1189,Z2049,Z3318⟩,⟨⟨(R u74 Z592 74),Z4148,(R u74 Z592 74),(R u74 Z592 74)⟩,(R u21 Z1455 21),(R u106 Z2373 106),Z3619⟩,⟨Z797,(R Z1627 u28 28),Z2659,Z3875⟩⟩,⟨⟨⟨Z152,Z3987,Z152,Z152⟩,(R u21 Z1046 21),(R u37 Z1908 37),Z2911⟩,⟨⟨(R u74 Z486 74),Z4080,(R u74 Z486 74),(R u74 Z486 74)⟩,Z1219,(R u121 Z2102 121),Z3408⟩,⟨(R Z665 u69 69),Z1515,(R (R Z2456 u44 44) u64 64),Z3665⟩,⟨Z821,(R u37 (R u1 Z1672 1) 37),Z2686,Z3908⟩⟩,⟨⟨⟨Z180,Z4007,Z180,Z180⟩,(R u21 Z1081 21),(R u37 Z1961 37),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z512,Z4099,Z512,Z512⟩,Z1288,(R (R Z2220 u108 108) u123 123),Z3495⟩,⟨Z743,Z1541,Z2554,Z3761⟩,⟨Z894,Z1765,Z2766,Z3930⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3935,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z903,Z1791,Z2776⟩,⟨⟨Z185,(R Z4012 u124 124),Z185,Z185⟩,(R u85 Z1105 85),(R u101 Z1985 101),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z521,Z4107,Z521,Z521⟩,(R (R (R Z1313 u10 10) u25 25) u58 58),(R u37 Z2291 37),Z3510⟩,⟨Z751,Z1546,(R Z2567 u58 58),Z3778⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3954,(R u65 Z62 65),(R u65 Z62 65)⟩,Z936,Z1841,Z2806⟩,⟨⟨(R Z298 u69 69),Z4032,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1144 21),Z2029,(R u127 Z3292 127)⟩,⟨⟨(R u91 Z557 91),Z4135,(R u91 Z557 91),(R u91 Z557 91)⟩,(R u91 Z1421 91),Z2359,Z3570⟩,⟨Z786,Z1587,(R Z2645 u123 123),Z3858⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3973,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1014 u28 28),(R u101 Z1889 101),(R Z2884 u64 64)⟩,⟨⟨Z402,Z4067,Z402,Z402⟩,Z1200,Z2054,Z3326⟩,⟨⟨Z619,Z4154,Z619,Z619⟩,(R u85 Z1490 85),Z2386,Z3639⟩,⟨Z809,(R (R Z1632 u28 28) u64 64),Z2664,Z3895⟩⟩,⟨⟨⟨Z159,Z3993,Z159,Z159⟩,(R u85 Z1061 85),(R u101 Z1932 101),(R u121 Z2943 121)⟩,⟨⟨(R u106 (R u74 Z495 74) 106),Z4087,(R u106 (R u74 Z495 74) 106),(R u106 (R u74 Z495 74) 106)⟩,Z1224,(R u106 (R u74 Z2161 74) 106),Z3434⟩,⟨(R Z693 u10 10),Z1525,(R (R Z2461 u44 44) u64 64),Z3690⟩,⟨Z826,Z1712,(R Z2697 u124 124),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3940,(R u65 Z23 65),(R u65 Z23 65)⟩,Z920,Z1799,Z2791⟩,⟨⟨Z189,Z4019,Z189,Z189⟩,(R u85 Z1109 85),(R u101 Z1997 101),Z3187⟩,⟨⟨(R u91 Z541 91),(R Z4111 u124 124),(R u91 Z541 91),(R u91 Z541 91)⟩,(R u74 Z1328 74),(R Z2325 u111 111),Z3519⟩,⟨(R Z774 u111 111),Z1552,(R Z2591 u122 122),Z3816⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z3958 u124 124),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,Z969,Z1848,Z2838⟩,⟨⟨Z334,Z4038,Z334,Z334⟩,(R u85 Z1167 85),Z2042,(R u127 Z3299 127)⟩,⟨⟨Z570,Z4139,Z570,Z570⟩,(R u91 Z1426 91),(R u106 Z2366 106),Z3608⟩,⟨Z790,(R u127 (R u91 Z1592 91) 127),Z2652,Z3862⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3977,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1029,(R u101 Z1895 101),Z2894⟩,⟨⟨(R u1 Z417 1),Z4072,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1206,Z2058,Z3337⟩,⟨⟨Z645,Z4158,Z645,Z645⟩,Z1503,Z2395,Z3653⟩,⟨Z813,Z1654,Z2674,Z3899⟩⟩,⟨⟨⟨Z173,Z3999,Z173,Z173⟩,(R u85 Z1066 85),(R u101 Z1937 101),(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨(R u106 (R u74 Z500 74) 106),Z4092,(R u106 (R u74 Z500 74) 106),(R u106 (R u74 Z500 74) 106)⟩,Z1228,Z2188,Z3446⟩,⟨(R u74 Z704 74),Z1532,(R (R Z2484 u108 108) u111 111),Z3742⟩,⟨(R u21 (R u1 Z836 1) 21),(R u106 Z1749 106),(R u37 (R u21 Z2716 21) 37),Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3944,(R u65 Z31 65),(R u65 Z31 65)⟩,Z925,Z1810,Z2795⟩,⟨⟨Z262,Z4024,Z262,Z262⟩,Z1128,Z2017,(R Z3209 u122 122)⟩,⟨⟨(R u91 Z546 91),Z4126,(R u91 Z546 91),(R u91 Z546 91)⟩,(R u91 Z1375 91),Z2339,Z3525⟩,⟨Z778,(R (R Z1575 u27 27) u63 63),(R Z2617 u49 49),Z3823⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3963,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u91 Z980 91),(R Z1865 u108 108),(R u127 Z2849 127)⟩,⟨⟨(R Z352 u69 69),Z4043,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1180,Z2046,Z3310⟩,⟨⟨(R (R (R Z589 u10 10) u28 28) u44 44),Z4144,(R (R (R Z589 u10 10) u28 28) u44 44),(R (R (R Z589 u10 10) u28 28) u44 44)⟩,Z1437,Z2370,Z3616⟩,⟨Z794,(R u127 (R u91 Z1598 91) 127),Z2656,Z3868⟩⟩,⟨⟨⟨Z141,Z3982,Z141,Z141⟩,Z1039,Z1905,Z2908⟩,⟨⟨(R u74 (R u65 Z440 65) 74),(R Z4076 u124 124),(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,Z1216,(R u121 (R u106 Z2093 106) 121),Z3373⟩,⟨⟨Z656,(R Z4165 u124 124),Z656,Z656⟩,Z1512,Z2437,Z3660⟩,⟨Z818,Z1658,Z2680,Z3904⟩⟩,⟨⟨⟨Z177,Z4003,Z177,Z177⟩,(R u21 Z1077 21),Z1957,(R u121 Z3137 121)⟩,⟨⟨(R u106 (R u74 Z504 74) 106),Z4096,(R u106 (R u74 Z504 74) 106),(R u106 (R u74 Z504 74) 106)⟩,(R u121 Z1271 121),Z2211,Z3460⟩,⟨Z724,Z1538,(R u121 Z2516 121),Z3758⟩,⟨(R u85 (R u65 Z873 65) 85),(R u106 Z1755 106),(R u101 (R u85 Z2746 85) 101),Z3926⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3949,(R u1 Z36 1),(R u1 Z36 1)⟩,Z930,Z1817,Z2799⟩,⟨⟨Z286,Z4028,Z286,Z286⟩,(R u21 Z1132 21),Z2024,(R u127 (R Z3259 u123 123) 127)⟩,⟨⟨Z551,(R Z4130 u124 124),Z551,Z551⟩,(R (R u91 Z1390 91) u123 123),(R Z2351 u42 42),Z3564⟩,⟨Z782,(R u127 Z1583 127),Z2639,Z3829⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3968,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1001,(R Z1869 u108 108),Z2859⟩,⟨⟨Z379,(R Z4047 u124 124),Z379,Z379⟩,Z1191,Z2050,Z3321⟩,⟨⟨(R u74 Z602 74),Z4149,(R u74 Z602 74),(R u74 Z602 74)⟩,(R u21 Z1461 21),(R u106 Z2374 106),Z3620⟩,⟨Z805,(R (R Z1628 u28 28) u64 64),Z2660,Z3876⟩⟩,⟨⟨⟨Z154,Z3988,Z154,Z154⟩,(R u21 Z1049 21),(R u37 Z1909 37),(R u121 Z2939 121)⟩,⟨⟨(R u74 Z488 74),Z4083,(R u74 Z488 74),(R u74 Z488 74)⟩,Z1220,(R u121 Z2106 121),Z3427⟩,⟨(R Z666 u69 69),Z1516,(R Z2457 u44 44),Z3666⟩,⟨Z822,(R u101 (R u65 Z1692 65) 101),Z2689,Z3909⟩⟩,⟨⟨⟨Z181,Z4008,Z181,Z181⟩,(R u21 Z1083 21),(R u37 Z1962 37),Z3158⟩,⟨⟨Z513,Z4100,Z513,Z513⟩,(R (R (R Z1309 u10 10) u25 25) u28 28),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3498⟩,⟨Z746,Z1542,Z2560,Z3762⟩,⟨Z896,Z1770,Z2767,Z3931⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3936,(R u65 Z19 65),(R u65 Z19 65)⟩,Z904,Z1796,Z2777⟩,⟨⟨Z186,Z4013,Z186,Z186⟩,(R u85 Z1106 85),(R u101 Z1987 101),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z525,Z4108,Z525,Z525⟩,(R (R (R Z1314 u10 10) u28 28) u58 58),(R (R Z2299 u41 41) u61 61),Z3512⟩,⟨Z771,Z1547,Z2586,Z3784⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3955,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,Z943,(R Z1842 u44 44),Z2813⟩,⟨⟨Z305,Z4035,Z305,Z305⟩,(R u85 Z1156 85),Z2030,(R u127 Z3293 127)⟩,⟨⟨(R u91 Z558 91),Z4136,(R u91 Z558 91),(R u91 Z558 91)⟩,(R u91 Z1422 91),(R u106 Z2361 106),Z3591⟩,⟨Z787,(R u127 Z1588 127),(R Z2646 u123 123),Z3859⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3974,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1015 u28 28),(R u101 Z1890 101),(R Z2885 u64 64)⟩,⟨⟨Z403,Z4069,Z403,Z403⟩,Z1201,Z2055,Z3327⟩,⟨⟨Z621,Z4155,Z621,Z621⟩,Z1496,Z2387,Z3645⟩,⟨Z810,Z1643,Z2665,Z3896⟩⟩,⟨⟨⟨Z160,Z3994,Z160,Z160⟩,(R u85 Z1062 85),(R u101 Z1933 101),(R u121 Z2944 121)⟩,⟨⟨(R u74 Z496 74),Z4088,(R u74 Z496 74),(R u74 Z496 74)⟩,Z1225,(R (R (R u106 Z2164 106) u108 108) u122 122),Z3436⟩,⟨(R Z694 u10 10),Z1527,Z2476,Z3694⟩,⟨Z827,Z1724,(R Z2698 u124 124),Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3941,(R u65 Z25 65),(R u65 Z25 65)⟩,Z921,Z1800,Z2792⟩,⟨⟨Z191,Z4020,Z191,Z191⟩,(R u85 Z1110 85),(R u101 Z2000 101),(R Z3205 u122 122)⟩,⟨⟨Z542,Z4112,Z542,Z542⟩,(R Z1336 u122 122),Z2329,Z3521⟩,⟨(R Z775 u111 111),Z1553,(R Z2592 u122 122),Z3818⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3959,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u91 Z970 91),Z1851,Z2839⟩,⟨⟨Z335,Z4040,Z335,Z335⟩,(R u85 Z1168 85),Z2043,(R u127 Z3300 127)⟩,⟨⟨(R (R Z586 u10 10) u28 28),Z4141,(R (R Z586 u10 10) u28 28),(R (R Z586 u10 10) u28 28)⟩,(R u91 Z1428 91),(R u106 Z2367 106),Z3610⟩,⟨Z791,(R u127 Z1595 127),Z2653,Z3863⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3978 u124 124),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1036,(R u101 Z1896 101),Z2899⟩,⟨⟨(R (R (R Z429 u10 10) u25 25) u41 41),Z4073,(R (R (R Z429 u10 10) u25 25) u41 41),(R (R (R Z429 u10 10) u25 25) u41 41)⟩,Z1213,Z2059,Z3339⟩,⟨⟨Z647,Z4159,Z647,Z647⟩,Z1504,Z2400,Z3654⟩,⟨Z815,Z1655,Z2676,Z3900⟩⟩,⟨⟨⟨Z174,Z4000,Z174,Z174⟩,(R u85 Z1069 85),(R u101 Z1939 101),(R u59 (R u57 Z3013 57) 59)⟩,⟨⟨(R u106 (R u74 Z501 74) 106),Z4093,(R u106 (R u74 Z501 74) 106),(R u106 (R u74 Z501 74) 106)⟩,Z1231,(R u59 Z2189 59),Z3454⟩,⟨(R u74 Z710 74),Z1533,(R Z2485 u111 111),Z3746⟩,⟨(R u21 (R u1 Z842 1) 21),Z1750,(R u101 (R u85 Z2736 85) 101),Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3946,(R u65 Z32 65),(R u65 Z32 65)⟩,Z927,Z1811,Z2796⟩,⟨⟨(R Z270 u5 5),Z4025,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1129,Z2019,(R Z3210 u122 122)⟩,⟨⟨Z547,Z4127,Z547,Z547⟩,(R u91 Z1381 91),Z2343,Z3545⟩,⟨Z779,(R (R Z1579 u27 27) u63 63),Z2626,Z3824⟩⟩,⟨⟨⟨Z88,Z3964,Z88,Z88⟩,(R u91 Z982 91),(R Z1866 u108 108),(R u127 Z2850 127)⟩,⟨⟨Z371,Z4044,Z371,Z371⟩,Z1182,Z2047,(R Z3316 u124 124)⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R Z4145 u124 124),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,(R Z1446 u124 124),Z2371,Z3617⟩,⟨Z795,(R u127 Z1599 127),Z2657,Z3873⟩⟩,⟨⟨⟨Z149,Z3983,Z149,Z149⟩,Z1040,(R u37 Z1906 37),Z2909⟩,⟨⟨(R u65 Z443 65),Z4077,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1217,(R u121 (R u106 Z2096 106) 121),Z3395⟩,⟨Z657,Z1513,Z2439,Z3661⟩,⟨Z819,Z1659,Z2683,Z3905⟩⟩,⟨⟨⟨Z178,Z4004,Z178,Z178⟩,(R u21 Z1078 21),Z1958,(R u121 Z3138 121)⟩,⟨⟨(R u106 (R u74 Z505 74) 106),(R Z4097 u124 124),(R u106 (R u74 Z505 74) 106),(R u106 (R u74 Z505 74) 106)⟩,(R u121 (R u91 Z1274 91) 121),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3467⟩,⟨Z736,Z1539,Z2537,Z3759⟩,⟨(R u85 (R u65 Z875 65) 85),(R u106 Z1758 106),Z2753,Z3927⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3951,(R u1 Z38 1),(R u1 Z38 1)⟩,Z932,Z1818,Z2802⟩,⟨⟨Z287,Z4029,Z287,Z287⟩,(R u21 Z1133 21),Z2025,(R u127 (R (R Z3260 u111 111) u123 123) 127)⟩,⟨⟨(R u91 Z554 91),Z4131,(R u91 Z554 91),(R u91 Z554 91)⟩,(R (R u91 Z1391 91) u123 123),(R Z2354 u42 42),Z3566⟩,⟨Z783,(R u91 Z1584 91),(R Z2641 u123 123),Z3830⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3969,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1008,(R Z1870 u108 108),Z2875⟩,⟨⟨Z382,Z4048,Z382,Z382⟩,Z1193,Z2051,Z3322⟩,⟨⟨(R u74 Z603 74),Z4150,(R u74 Z603 74),(R u74 Z603 74)⟩,(R (R Z1470 u25 25) u61 61),Z2375,Z3632⟩,⟨Z806,(R (R Z1629 u28 28) u64 64),Z2661,Z3878⟩⟩,⟨⟨⟨Z155,Z3990,Z155,Z155⟩,(R u21 Z1050 21),(R u37 Z1910 37),(R u121 Z2940 121)⟩,⟨⟨(R u106 (R u74 Z489 74) 106),Z4084,(R u106 (R u74 Z489 74) 106),(R u106 (R u74 Z489 74) 106)⟩,Z1221,(R u121 Z2109 121),Z3428⟩,⟨(R Z669 u69 69),Z1518,(R (R Z2458 u44 44) u64 64),Z3668⟩,⟨Z823,(R u101 (R u65 Z1698 65) 101),Z2692,Z3912⟩⟩,⟨⟨⟨Z182,Z4009,Z182,Z182⟩,(R u21 Z1085 21),(R u37 Z1969 37),Z3178⟩,⟨⟨Z516,Z4104,Z516,Z516⟩,(R (R (R Z1310 u25 25) u28 28) u58 58),(R (R Z2222 u111 111) u123 123),Z3501⟩,⟨Z747,Z1543,(R (R Z2562 u49 49) u58 58),Z3763⟩,⟨Z897,Z1773,Z2768,Z3932⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

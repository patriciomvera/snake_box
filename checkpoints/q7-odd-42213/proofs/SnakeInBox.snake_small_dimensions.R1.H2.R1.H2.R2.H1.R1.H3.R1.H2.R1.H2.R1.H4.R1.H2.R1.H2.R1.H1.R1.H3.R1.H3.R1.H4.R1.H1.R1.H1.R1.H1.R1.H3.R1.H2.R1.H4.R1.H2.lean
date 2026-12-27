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
private def s2743023 : Store4 := (node (node (node (node (node (lf 57349) (lf 62126769446957) (lf 1126020867820241050) (lf 3227973)) (node (lf 1269907) (lf 35738222026805) (lf 1044962122311188646) (lf 131951059927056)) (node (lf 52231030431771) (lf 1614019) (lf 1974385) (lf 15033172003)) (node (lf 11342766215) (lf 14832771277) (lf 17248952513) (lf 16913031292))) (node (node (lf 13221568645) (lf 8855301943827363070096) (lf 123709890863261) (lf 3318163)) (node (lf 12147990661) (lf 103916399665309) (lf 16175145191) (lf 10201423896)) (node (lf 18143888220177) (lf 15369543813) (lf 2056403) (lf 13087604776)) (node (lf 101716168319113) (lf 62127843434569) (lf 3449251) (lf 125359358771296))) (node (node (lf 22541666164743) (lf 12819308711) (lf 141302345474257) (lf 3408241)) (node (lf 10268893319) (lf 1432179320012783646) (lf 1958123) (lf 10469859356)) (node (lf 123708011454623) (lf 8486466157489704943750) (lf 2056411) (lf 125356405981236)) (node (lf 3288702989) (lf 114912724066449) (lf 3227941) (lf 16108052592))) (node (node (lf 7379454317793297612932) (lf 1515689) (lf 130307766132901) (lf 3383707)) (node (lf 828750302635278472) (lf 12819226783) (lf 139104127590605) (lf 15771877406)) (node (lf 29139809902597) (lf 1695949) (lf 17249034431) (lf 138551351017536)) (node (lf 7449600047) (lf 14430134419) (lf 3375413) (lf 7449600047)))) (node (node (node (lf 1597573) (lf 62126769446929) (lf 68725987057741) (lf 3424585)) (node (lf 14161207443) (lf 35738221977645) (lf 62129454243941) (lf 10200834072)) (node (lf 855771900802187406) (lf 1613893) (lf 13577312605488510992432) (lf 15435874339)) (node (lf 8486285992611741450374) (lf 13758931085) (lf 17249050817) (lf 126457259802696))) (node (node (lf 1105927) (lf 1466515) (lf 16980353181) (lf 3473761)) (node (lf 810733705035399300) (lf 106115557073053) (lf 16175145189) (lf 86871887822876)) (node (lf 53328528777233) (lf 56630151028807) (lf 1728691) (lf 125355600674856)) (node (lf 10994736881380318609442) (lf 62128917192777) (lf 3383707) (lf 131956428636256))) (node (node (lf 22541666230281) (lf 12819161239) (lf 140752589652128) (lf 3506545)) (node (lf 14429642899) (lf 12953575599) (lf 68727060930661) (lf 10603487262)) (node (lf 123708011454617) (lf 12101532526851584983048) (lf 208915598770268) (lf 131953475846196)) (node (lf 12685025453) (lf 123709085524113) (lf 3408169) (lf 12685025453))) (node (node (lf 112710479126669) (lf 12416622745) (lf 1062975421309026468) (lf 9663963152)) (node (lf 87421711769747) (lf 1441187619047702560) (lf 9298240007368015970476) (lf 11275624488)) (node (lf 55528894275589) (lf 1794255) (lf 140754267521214) (lf 14362894422)) (node (lf 12819226791) (lf 1761367) (lf 3506485) (lf 12819226791)))) (node (node (node (lf 1335443) (lf 132503030849681) (lf 139103322218715) (lf 3162443)) (node (lf 12147990675) (lf 68723839311917) (lf 62129454243881) (lf 105563317338136)) (node (lf 18144022470681) (lf 11953940561512599404548) (lf 132507192107241) (lf 1925283)) (node (lf 10920940892388331929636) (lf 6376005711) (lf 17248821441) (lf 138551887888456))) (node (node (lf 11208302727) (lf 20670021685) (lf 53332690001999) (lf 3391845)) (node (lf 17044108140551) (lf 139100905971885) (lf 128108474212521) (lf 98966515908636)) (node (lf 53330676293657) (lf 113812943986823) (lf 2097384) (lf 131952670539816)) (node (lf 1925293) (lf 101553901283135817486237712) (lf 3408153) (lf 15772450916))) (node (node (lf 110510650499207) (lf 104465954029718) (lf 15504023779) (lf 3187075)) (node (lf 7895918115861830975622) (lf 12953575599) (lf 68727060930605) (lf 105563719991326)) (node (lf 319523) (lf 128107132035271) (lf 1711436585126035516) (lf 109964048269376)) (node (lf 15906218149) (lf 8855378520966094717072) (lf 3522857) (lf 15906218149))) (node (node (lf 927837191354310790) (lf 1531963) (lf 128108608643271) (lf 105562780467216)) (node (lf 10478164998020239958042) (lf 106115557171361) (lf 13503516619794991923246) (lf 12886237248)) (node (lf 125906229502117) (lf 1679437) (lf 2105597) (lf 15302418532)) (node (lf 8781505959783715618958) (lf 14430126278) (lf 3375425) (lf 8781505959783715618958)))) (node (node (node (lf 872488965) (lf 132504104607913) (lf 15101305037) (lf 3342667)) (node (lf 1286297) (lf 68723570745373) (lf 57731139051561) (lf 117657945423896)) (node (lf 35736342749209) (lf 15369576645) (lf 141303419347153) (lf 16912769148)) (node (lf 92919941079177) (lf 16040714439) (lf 3293443) (lf 14362173526))) (node (node (lf 13355901063) (lf 12416622757) (lf 1585320401457348640) (lf 3178861)) (node (lf 118207768879251) (lf 9298023808194401632412) (lf 8855486620552901755048) (lf 117658213859356)) (node (lf 123705863954589) (lf 127008023109831) (lf 17181769912) (lf 13087703092)) (node (lf 1532067) (lf 132506252353743) (lf 3522841) (lf 15772467302))) (node (node (lf 110511187435657) (lf 12416622745) (lf 1603340847951945796) (lf 3441021)) (node (lf 153933305790472) (lf 12819325087) (lf 139104396091621) (lf 123155906297886)) (node (lf 1859747) (lf 1044945627757707400) (lf 1153060609606779068) (lf 126456722931776)) (node (lf 3288719399) (lf 1761491) (lf 3260715) (lf 3288719399))) (node (node (lf 7674566190327676371080) (lf 16845873339) (lf 127008828350631) (lf 123154966773776)) (node (lf 10805813389) (lf 9445602263833815416992) (lf 16175194287) (lf 13422362659)) (node (lf 8412526037914533249156) (lf 5436448781) (lf 2105585) (lf 1925315)) (node (lf 62126769446959) (lf 1794139) (lf 3506497) (lf 62126769446959))))) (node (node (node (node (lf 9518817198302440767492) (lf 35737416572945) (lf 1810525) (lf 3293509)) (node (lf 1466515) (lf 68723839311931) (lf 1071984270166769830) (lf 138548129792016)) (node (lf 52231030431767) (lf 1630403) (lf 62129722695729) (lf 15033720928)) (node (lf 15503532199) (lf 15906513101) (lf 17248821441) (lf 117661166649416))) (node (node (lf 1351813) (lf 1482931) (lf 139103322218653) (lf 3375457)) (node (lf 1286277) (lf 139100906021045) (lf 15638257865) (lf 15771828248)) (node (lf 35736342732825) (lf 8412634141899923931268) (lf 2056371) (lf 109962437656616)) (node (lf 6789194545579406164104) (lf 62128917192783) (lf 3482023) (lf 126458870415456))) (node (node (lf 40133852209159) (lf 12819308695) (lf 123709890896033) (lf 3441009)) (node (lf 118207768879239) (lf 12953575611) (lf 1925347) (lf 15771861020)) (node (lf 88521223381137) (lf 1646665) (lf 2056379) (lf 126455917625396)) (node (lf 7315267629) (lf 132506252353741) (lf 3211559) (lf 16912449643))) (node (node (lf 1155085) (lf 1515673) (lf 1062977070778040516) (lf 83572547584016)) (node (lf 17044376608787) (lf 1581121) (lf 139104127590573) (lf 131951999451166)) (node (lf 55528894308389) (lf 1679555) (lf 17248936127) (lf 13422362691)) (node (lf 12819243183) (lf 14698569875) (lf 3391797) (lf 12819243183)))) (node (node (node (lf 1204359) (lf 106114751783081) (lf 53332555702301) (lf 3457353)) (node (lf 10537345171) (lf 35738221977629) (lf 57731273498697) (lf 10939990040)) (node (lf 855771900802154638) (lf 55530505183301) (lf 13577312605488510795824) (lf 15436374118)) (node (lf 1384489) (lf 15906611405) (lf 141304224686305) (lf 13422649416))) (node (node (lf 2617319431) (lf 1482805) (lf 9298167940976811278492) (lf 3490145)) (node (lf 1237015) (lf 139101174472877) (lf 132506789388489) (lf 10469269532)) (node (lf 53330676293661) (lf 56630687899719) (lf 137454121795762) (lf 126455112319016)) (node (lf 1433773) (lf 62127843385361) (lf 3178765) (lf 138553498501216))) (node (node (lf 40133852274697) (lf 104465954128038) (lf 1153045214430625952) (lf 3539313)) (node (lf 10671546503) (lf 12953575583) (lf 62129722662989) (lf 10940039198)) (node (lf 8265006124671490523280) (lf 12101532530700077023240) (lf 208915598770236) (lf 138550545711156)) (node (lf 15906250925) (lf 132505178546321) (lf 3424553) (lf 15906250925))) (node (node (lf 112711552966797) (lf 12953526441) (lf 1062977070777794724) (lf 10939924496)) (node (lf 120407194837147) (lf 11806208975238779502624) (lf 1957999) (lf 12080021539)) (node (lf 88253503491431971867082756) (lf 1925327) (lf 17181917374) (lf 15033172035)) (node (lf 11745419407) (lf 52232641372183) (lf 3522869) (lf 11745419407)))) (node (node (node (lf 1597587) (lf 106114751766697) (lf 123709890977949) (lf 3195211)) (node (lf 1286291) (lf 68723839311901) (lf 57731273269289) (lf 10201096216)) (node (lf 35736342749213) (lf 13758963909) (lf 132507192107217) (lf 16107044899)) (node (lf 10920940888539839889416) (lf 14027448519) (lf 3195139) (lf 123159664394326))) (node (node (lf 13355786375) (lf 20669964324) (lf 53332690001951) (lf 3424613)) (node (lf 47830836387863) (lf 139100905971869) (lf 16175145161) (lf 105563585773596)) (node (lf 53330676293649) (lf 127008023060679) (lf 17181769912) (lf 138549740404776)) (node (lf 1433763) (lf 123709085573321) (lf 3424537) (lf 131956697071716))) (node (node (lf 110511187370119) (lf 104465551376534) (lf 8634112179769926238370) (lf 3219847)) (node (lf 1253401) (lf 12953575583) (lf 68726792429645) (lf 13087522846)) (node (lf 1351843) (lf 114912455614601) (lf 141304224768221) (lf 117660629778496)) (node (lf 15906349229) (lf 8855446076609906966672) (lf 3162411) (lf 15906349229))) (node (node (lf 26939175837705) (lf 4228341787) (lf 131407277777095) (lf 13087408144)) (node (lf 10478164998020239958028) (lf 9445602264933595545776) (lf 16175194343) (lf 1597475)) (node (lf 125906229436549) (lf 5436448837) (lf 17249050865) (lf 15435874371)) (node (lf 1450033) (lf 14430126230) (lf 3408193) (lf 1450033)))) (node (node (node (lf 4630585349) (lf 8855301943827497320616) (lf 16980386013) (lf 3293521)) (node (lf 12147957893) (lf 106115557187765) (lf 62129453998121) (lf 123155503644696)) (node (lf 53328528793625) (lf 13490495621) (lf 141303419314385) (lf 98967321215016)) (node (lf 128104447402149) (lf 13893165199) (lf 3326211) (lf 15772336214))) (node (node (lf 13356032135) (lf 846777897163571364) (lf 12986944728738600452128) (lf 3309933)) (node (lf 87421443301511) (lf 1564735) (lf 893035) (lf 123155772080156)) (node (lf 88521357598865) (lf 127008023044231) (lf 2072827) (lf 109963242962996)) (node (lf 1053944579064430754) (lf 123709085573265) (lf 3391773) (lf 131956831289446))) (node (node (lf 110512261177481) (lf 1515701) (lf 1603340847951945764) (lf 3473789)) (node (lf 1261025489527685128) (lf 12819226783) (lf 132507057823949) (lf 125354929586206)) (node (lf 1351717) (lf 1044949476249747592) (lf 1139548160517701820) (lf 12885778496)) (node (lf 4228259887) (lf 1794259) (lf 3309867) (lf 4228259887))) (node (node (lf 7674638247921714299016) (lf 12819325107) (lf 131407143297191) (lf 125353990062096)) (node (lf 12684894365) (lf 1597507) (lf 16040911055) (lf 13423108168)) (node (lf 1368103) (lf 6241755205) (lf 2105569) (lf 16107044931)) (node (lf 35737416605737) (lf 6376104027) (lf 3522881) (lf 35737416605737))))) (node (node (node (node (lf 1106053) (lf 62126769446953) (lf 68725987057755) (lf 3342661)) (node (lf 1728659) (lf 68723570860085) (lf 1071983720075411622) (lf 85772107743256)) (node (lf 720663361889681550) (lf 1728707) (lf 62129722499121) (lf 15301640227)) (node (lf 15503581351) (lf 14832738501) (lf 17249050865) (lf 123158724870216))) (node (node (lf 1613957) (lf 12550840499) (lf 16980353229) (lf 3408225)) (node (lf 1482909) (lf 139100906021021) (lf 15638257833) (lf 131951596797976)) (node (lf 53328528777241) (lf 1630279) (lf 1859795) (lf 117659019165736)) (node (lf 8560118009301034123428) (lf 53331750395977) (lf 3514795) (lf 15033262176))) (node (node (lf 22541666164741) (lf 12416508055) (lf 140752589652176) (lf 3457393)) (node (lf 14429659287) (lf 106115691405471) (lf 2056427) (lf 131951865233436)) (node (lf 106113677893777) (lf 44535120453701) (lf 2072701) (lf 12080472116)) (node (lf 90673421238059478307602444) (lf 123709085556881) (lf 3227943) (lf 16913358972))) (node (node (lf 42333143932933) (lf 12953526453) (lf 1062977070778040484) (lf 85771570872336)) (node (lf 32437673631771) (lf 11806208975238779502624) (lf 130307497500845) (lf 138549069316126)) (node (lf 55528088969221) (lf 1794253) (lf 16846282943) (lf 13423370312)) (node (lf 11879702671) (lf 1728709) (lf 3424565) (lf 11879702671)))) (node (node (node (lf 1335431) (lf 106114751783057) (lf 68725987057693) (lf 3490121)) (node (lf 12147957907) (lf 68723839311925) (lf 57731273498665) (lf 92369177608216)) (node (lf 855771350710796430) (lf 55530236715013) (lf 13577312605488242360368) (lf 1925155)) (node (lf 26940786647049) (lf 15906480269) (lf 17248952545) (lf 15772221512))) (node (node (lf 4765048839) (lf 169328817643556) (lf 53332690034775) (lf 3514795)) (node (lf 17044108140563) (lf 139101174472861) (lf 15638241481) (lf 10940022812)) (node (lf 35736342700049) (lf 118211393167559) (lf 843863) (lf 11275165736)) (node (lf 1417379) (lf 62128917192721) (lf 3326221) (lf 126459138850916))) (node (node (lf 40134926082057) (lf 104465954128022) (lf 140752589553824) (lf 3252619)) (node (lf 14429708439) (lf 1581247) (lf 62129722662957) (lf 92369580261406)) (node (lf 1335331) (lf 12101532530700077006856) (lf 208915598639164) (lf 12885450816)) (node (lf 12684992677) (lf 132506252353681) (lf 3457321) (lf 12684992677))) (node (node (lf 87420906365063) (lf 12953526425) (lf 1892455) (lf 92368640737296)) (node (lf 837756402579759250) (lf 1441187619047604256) (lf 62129856897103) (lf 12080930868)) (node (lf 99517413531813) (lf 1794243) (lf 17181819070) (lf 15033983072)) (node (lf 16040452263) (lf 1540282755446259734) (lf 3277119) (lf 16040452263)))) (node (node (node (lf 873787397950718084) (lf 106114751766673) (lf 16980353243) (lf 3244363)) (node (lf 1482899) (lf 68723570810925) (lf 62129454227529) (lf 13087473688)) (node (lf 53328528793629) (lf 125907840344261) (lf 132507192074449) (lf 16107462768)) (node (lf 10920940892388331929608) (lf 16040730831) (lf 3227907) (lf 125358687682646))) (node (node (lf 11208351879) (lf 169328817643556) (lf 53332689936415) (lf 3457381)) (node (lf 47830433718279) (lf 139100905906333) (lf 16175145129) (lf 13087506460)) (node (lf 88521357631633) (lf 118210990497927) (lf 2097336) (lf 105565196386356)) (node (lf 1532079) (lf 132505178595529) (lf 3473689) (lf 138553766936676))) (node (node (lf 110512261111943) (lf 12953526453) (lf 1876069) (lf 3391869)) (node (lf 1261025489527685128) (lf 12819325087) (lf 68726792429613) (lf 109961766567966)) (node (lf 1368227) (lf 1044949476249747652) (lf 1153060609606910172) (lf 123158187999296)) (node (lf 15906218125) (lf 8855446076609906933904) (lf 3195179) (lf 15906218125))) (node (node (lf 44533509398537) (lf 12819341499) (lf 131407277777063) (lf 109960827043856)) (node (lf 10805813403) (lf 9445602264933595545760) (lf 132507192058031) (lf 1335363)) (node (lf 6641602578041397330052) (lf 6241787981) (lf 17249050849) (lf 15436636262)) (node (lf 35737416622121) (lf 118211594469526) (lf 3440961) (lf 35737416622121)))) (node (node (node (lf 4630814725) (lf 8855301943827497320592) (lf 15101304989) (lf 3342673)) (node (lf 1253509) (lf 106115557187741) (lf 132506789404901) (lf 125354526933016)) (node (lf 53328528793617) (lf 125907571875973) (lf 9445818464107210014928) (lf 105564391079976)) (node (lf 128104984289447) (lf 1712209) (lf 3350935) (lf 131955757547606))) (node (node (lf 7305658333200028598407) (lf 12819308723) (lf 1585320401457250336) (lf 3285391)) (node (lf 10671562903) (lf 35738356244511) (lf 909419) (lf 125354795368476)) (node (lf 106113677910161) (lf 7896134315035445444742) (lf 16980599003) (lf 117659824472116)) (node (lf 1417261) (lf 123709085556937) (lf 3490077) (lf 138553901154406))) (node (node (lf 110512261243017) (lf 12953526425) (lf 1603338648727093284) (lf 3506557)) (node (lf 153933775577096) (lf 1564847) (lf 139104396091597) (lf 126454441230366)) (node (lf 29140078370853) (lf 1044949476249731208) (lf 1153060608667254972) (lf 15772155968)) (node (lf 7449485359) (lf 1728659) (lf 3326251) (lf 7449485359))) (node (node (lf 7674638256168252833928) (lf 16845889723) (lf 1071984270166999238) (lf 126453501706256)) (node (lf 14832378013) (lf 565315) (lf 16040911023) (lf 14362001443)) (node (lf 10847144907794593103878) (lf 7315628109) (lf 2105537) (lf 16107724912)) (node (lf 62125695672361) (lf 14832853203) (lf 3547567) (lf 62125695672361))))) (node (node (node (node (lf 1335429) (lf 62125695639569) (lf 53332555816989) (lf 3408201)) (node (lf 10403111059) (lf 68723570860061) (lf 1908841) (lf 86871619387416)) (node (lf 855771900802187414) (lf 1859779) (lf 13577312605488510992464) (lf 15302156388)) (node (lf 15503515783) (lf 15906480325) (lf 17249050849) (lf 125357748158536))) (node (node (lf 13221798021) (lf 1532083) (lf 14832738461) (lf 3440993)) (node (lf 1482885) (lf 106115557138605) (lf 128108608430249) (lf 138548666662936)) (node (lf 35736342732817) (lf 47834058006599) (lf 1859763) (lf 123156577386536)) (node (lf 8560118005452542083208) (lf 62128917192781) (lf 3547567) (lf 15772418144))) (node (node (lf 40133852209157) (lf 12819259559) (lf 123709823778976) (lf 3482023)) (node (lf 10671546515) (lf 12953575611) (lf 1941613) (lf 138548935098396)) (node (lf 123705863938193) (lf 12101532530700077023300) (lf 68726792364093) (lf 15772057652)) (node (lf 11879686309) (lf 132506252353737) (lf 3309863) (lf 138554572243056))) (node (node (lf 9887797121270329483268) (lf 12416622761) (lf 1044961022799544484) (lf 86871082516496)) (node (lf 50029859676187) (lf 1441187619047702576) (lf 8855504637150434525356) (lf 11274616867)) (node (lf 55528894341157) (lf 1695939) (lf 17181917422) (lf 14362001475)) (node (lf 16040468655) (lf 14765670596) (lf 3473717) (lf 16040468655)))) (node (node (node (lf 1597575) (lf 132504104607919) (lf 15101305051) (lf 3539273)) (node (lf 1253523) (lf 35738221912093) (lf 62129454243913) (lf 98966247473176)) (node (lf 1318945) (lf 11953832472922519257092) (lf 13577312604388730732592) (lf 1335403)) (node (lf 57727112224777) (lf 8707854109071898083468) (lf 17248952513) (lf 131954818023496))) (node (node (lf 10134560903) (lf 169328817643556) (lf 53332690034719) (lf 3539297)) (node (lf 47830433718291) (lf 103915996946589) (lf 15638241449) (lf 92369446043676)) (node (lf 53328528744465) (lf 127007486189767) (lf 17248886969) (lf 15771959336)) (node (lf 1532077) (lf 101553310987325458780586000) (lf 3375385) (lf 15301697636))) (node (node (lf 84122371432583) (lf 101167016493206) (lf 1153045214430625952) (lf 3449251)) (node (lf 14429642887) (lf 106115691307167) (lf 68727060930637) (lf 98966650126366)) (node (lf 303139) (lf 114912455614661) (lf 1711436585126035516) (lf 13087801408)) (node (lf 11611185293) (lf 8855446076609906966728) (lf 3506473) (lf 11611185293))) (node (node (lf 96217938927759) (lf 12416524441) (lf 61029808136231) (lf 98965710602256)) (node (lf 1286173) (lf 1441187618913386528) (lf 62129856897071) (lf 12885426211)) (node (lf 125906229469349) (lf 1053962173398220994) (lf 16779165886) (lf 15301640259)) (node (lf 16040583343) (lf 118211661586583) (lf 3350935) (lf 16040583343)))) (node (node (node (lf 1089541) (lf 132504104607917) (lf 14832853149) (lf 3293515)) (node (lf 10537345157) (lf 68723570810909) (lf 62129454227497) (lf 109961363914776)) (node (lf 18144022437905) (lf 112713432342661) (lf 141303419347177) (lf 16912449571)) (node (lf 10920940892388331913224) (lf 14027448463) (lf 3252619) (lf 126458199326806))) (node (node (lf 11208417415) (lf 12685090997) (lf 1843297) (lf 3539301)) (node (lf 10268893331) (lf 7084401006900703232156) (lf 15638012073) (lf 109961632350236)) (node (lf 106113677910173) (lf 127007083520135) (lf 1900728) (lf 12080144436)) (node (lf 1925295) (lf 114912858284177) (lf 3490073) (lf 15435915366))) (node (node (lf 92919001391241) (lf 12416622761) (lf 59930162274341) (lf 3416479)) (node (lf 153933775577110) (lf 1564859) (lf 110016382146554406048989228) (lf 117658348077086)) (node (lf 1466531) (lf 936859236700815496) (lf 1153060609606910140) (lf 125357211287616)) (node (lf 8707709976289488437388) (lf 8855446076609772716176) (lf 3244331) (lf 8707709976289488437388))) (node (node (lf 6493974569610265067656) (lf 12685107355) (lf 128108608413863) (lf 117657408552976)) (node (lf 12684861595) (lf 9445602264933327044768) (lf 16175194319) (lf 1597603)) (node (lf 8412490009117514285188) (lf 7315529805) (lf 17249050817) (lf 1597547)) (node (lf 62125695688745) (lf 14430027926) (lf 3473729) (lf 62125695688745)))) (node (node (node (lf 1122437) (lf 8855301943827497287824) (lf 139103322218701) (lf 3359063)) (node (lf 1482905) (lf 139101174472891) (lf 15638257893) (lf 126454038577176)) (node (lf 53330676293663) (lf 15369609413) (lf 2056419) (lf 11274838056)) (node (lf 101716168335497) (lf 53331750412361) (lf 3416479) (lf 138552827412566))) (node (node (lf 1122313) (lf 12416606375) (lf 1585320401323032608) (lf 3342703)) (node (lf 118208171548823) (lf 35738356146207) (lf 1941739) (lf 126454307012636)) (node (lf 123705863954577) (lf 8486430125394151096454) (lf 16980598971) (lf 123157382692916)) (node (lf 4094042157) (lf 132505178579145) (lf 3522845) (lf 16107044971))) (node (node (lf 6198790635083801870468) (lf 1581241) (lf 130307766132933) (lf 3539325)) (node (lf 12416458905) (lf 1564831) (lf 139104396091565) (lf 10604077086)) (node (lf 55528357437477) (lf 12175328519692063703106) (lf 17249034479) (lf 131954281152576)) (node (lf 4228243495) (lf 14698602707) (lf 3522861) (lf 4228243495))) (node (node (lf 1237139) (lf 1548349) (lf 1071984270166999206) (lf 15771762704)) (node (lf 34636696870935) (lf 581699) (lf 8855513644349823500462) (lf 14362632278)) (node (lf 11745435815) (lf 14027432133) (lf 17248952545) (lf 16912449603)) (node (lf 35737416605713) (lf 16846135515) (lf 3178821) (lf 35737416605713))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f262d9864f0c4d 0x6ea3e5c2230499 0x113a163c2c705a2 0x195c31845838b06) (w 0xfb23e6c6410c63 0x36c2d785a90c3e 0x10cc1f645a98866 0x1f3e330861e8b5f)) (q (w 0x18943e8c6570ca9 0x1f5621c85490fa7 0x159a3ebc52708fd 0x9419147d98a42) (w 0x14f42aa83e709b2 0x20407647db87b6 0x24c00a40ed81ea 0x155207ac3e7004a))) (q (q (w 0x2fc1f947dd8a76 0x1f863e886408fbf 0x1c722d7c0b30b5d 0x15c43ee47e384de) (w 0x16242c387548fcb 0x1eac2c887608fcf 0xb3c0dd47e78fce 0x195c2dd42c5858a)) (q (w 0x16ee32b85f2859f 0x1d823f1c26d0fc5 0x15623f4c57d0ae2 0x198431147eb8a76) (w 0x19862b885308c47 0x193c2f247ed8946 0x1fc61ec83f28fdf 0x9323f9c2df04a1)))) (q (q (q (w 0x12b434e47f585be 0x188c30f47f78d2e 0x188e0c184808c3f 0x17e4315c62d0c55) (w 0x178a3fdc43d0ff3 0x8b417287fd8b76 0xb9619983f4845b 0x1f8c346826b0d21)) (q (w 0x1ffe18983e68fc7 0x1faa400c53b0aad 0x12cc29c48038aea 0x201e04f86b0900b) (w 0x156e20184c70ab5 0x14da404c09f0e35 0x16942de480b896e 0x16f618c87408b4b))) (q (q (w 0x185a406c09f0e91 0x6a41af85db0c42 0x20460c0824e901f 0x1772409c3350029) (w 0x15622eec1a90b3a 0x14fc0dd42b38566 0x201e04c8806902b 0x205e20b842706dd)) (q (w 0x178a0e3c1c70375 0x18b42f448198cae 0x10a429d82b29037 0x207616b81ba8567) (w 0x204a40fc7fd05dd 0x5540d348138606 0x14a4127482182a6 0x176e2ed81a89047))))) (q (q (q (q (w 0x52412c2df0215 0x3ca365c6cb0da6 0x55c12746d3881a 0x9141f9482782aa) (w 0x1962414c53707b2 0x20ae11887ef8fde 0x20be14b882d8a9a 0x205c07a4831881a)) (q (w 0x20ce3278658902f 0x8d441ac7ef0a99 0x207e40f8234906f 0xcf241cc163040a) (w 0x11dc01d83031052 0xf7405180149053 0x1ff4118483b902e 0x20fe320850e907b))) (q (q (w 0x2106131825b0d1d 0x1a722a9c5530a55 0x210e26384c908ca 0xba42ddc5bb0ca9) (w 0x178c32b85c8908b 0x81424b822f0322 0x1fbc117484782c6 0x172c32785f49093)) (q (w 0x213641e82ee9097 0x119a427c2090266 0x58c34e88518632 0x213c352485382b6) (w 0xd741e083bf0cc6 0x103441b46638626 0x213e3478853052e 0x1f8c346819f0cc5)))) (q (q (q (w 0x67e3478297109e 0x67e0cf85710d4d 0x14c2331c25b0a6d 0x14aa0cfc537033e) (w 0xdbc1ed8541047e 0x20ec3428663033e 0x554181832f0a6e 0x1a8c23c84770076)) (q (w 0x213e120856e833f 0x162435348538a6e 0x215614582970d22 0x167c0ad85e30469) (w 0x1a9c206882c90af 0x20b629888550cc2 0xfcc012807f0029 0x21561ec83ff07ce))) (q (q (w 0x20b634784771059 0x644287815b1085 0x210e1d482050936 0x1a9242cc11f0d0d) (w 0x172432088430af2 0xa342a686550b3e 0x97c13086910d1a 0x3d420184290d4e)) (q (w 0x5ec0aa83030a42 0x67c34b84790076 0x1a3c23b85310a6e 0x213a0cfc82d0d0a) (w 0x67c23b853708f6 0x20b620183e6833f 0x67e23b8663033d 0x189c304c64f0c11)))))) (q (q (q (q (q (w 0x159a427c34b1087 0x744274485b8a76 0x6ea42ec46308ce 0x193c2e542b18562) (w 0xac2430c64310bf 0x148c2b742a38546 0x167c32a854c8563 0x21963e9854c90c7)) (q (w 0xc8442e4867887e 0x21ae146822e90d3 0xa9615282b50375 0x166a22ec16308b9) (w 0x89c295459b8b3a 0x125c0b181908b3b 0x21be11381ba90db 0x10fa438c53d0a55))) (q (q (w 0x1fe417448738fa6 0x2116422854c90eb 0x10e243bc3a9087d 0x11dc298486590ca) (w 0x9ee13d852a90f3 0x152a43dc5430375 0xa34177887d8b76 0x16a605985a890ff)) (q (w 0xd2c2e7862d0c19 0x81424d83a9032a 0x16e62d385b88b9f 0x132443f460d81ba) (w 0xaa41624881840a 0x220e09b82f905ee 0xa442c0ab01b5 0x3722cac5970b2a)))) (q (q (q (w 0x1342e745978b62 0x1e1c264878e910f 0x222e111823a9113 0xd2a2e8c5a70ba1) (w 0x134446c3a90936 0x22462d385ea911f 0x1d22421c843087d 0x173e02687350b9e)) (q (w 0xd222ebc5d70351 0x12643d94893809a 0x185630a835e912b 0x6ea14dc29b0375) (w 0x1542150c2af0542 0x13439842af8b76 0x81439148978752 0x191244bc8970f1e))) (q (q (w 0x226631486458c8e 0x223244dc43f0a1e 0x1f1a44ec3a91086 0x100244fc5710af2) (w 0x16c2450c54101d6 0x181a32bc5e30cae 0x81443648a38c62 0x183c2e8819290db)) (q (w 0x1d7c026849b111a 0x192a452c7510e3a 0x169e2fd850f0b4e 0x182a074c0e90295) (w 0x182e2da814b8c8e 0x4d433648a781ba 0x96c44548a98216 0x22b62fa82ec9157))))) (q (q (q (q (w 0x229e02688a71119 0x1192457c25b0f95 0x49435948b189c6 0x191c2e648b38262) (w 0x1ed245bc5b5116b 0x22e60ad816308ce 0x17ca43dc4c510f5 0x1d5a45dc2ef10c6)) (q (w 0x22f60ad816308ce 0x16ca45fc11b0b51 0x23062fa85b38c9e 0x14ec2b448c381ae) (w 0x231e12f8752918b 0x374464c6570465 0x1cd40b188a49197 0x178c11848cd8e3a))) (q (q (w 0x234631288cf8b3e 0x198a469c57110f1 0xc8423348d588ee 0x230646080da91af) (w 0x21fa46cc04d01b5 0x12640c948db840a 0x205c35948dd82c6 0xc0c41d48178eba)) (q (w 0x8c241dc03b02aa 0x35c40dc5b71036 0xfb430f843c91bf 0x182e30580da87db) (w 0x11dc30fc25f0a6d 0x22f4190801491c3 0x233445280870eae 0xe6c19781090216)))) (q (q (q (w 0x22cc368883b05be 0xc94181810f0236 0x11dc01d817b02aa 0x1d7446a819f08f2) (w 0x14da043c1830e3a 0x1ec07448e3848a 0x1840ea810d0216 0x11940e586d1002a)) (q (w 0x56c43d85a910d2 0x22942b7804d0eae 0xe4c1978751119a 0xc9418183610736) (w 0x18638e875d086e 0x168445e85e50469 0x15341b786590626 0xa5c2b7875d0a82))) (q (q (w 0x20ec19e86b3081a 0x238c29b824100c2 0xc0c3a98579010e 0x11dc01d817b02aa) (w 0x234c0cf847908f6 0x1c743ae818511aa 0x16c2030c18311c2 0x103414b80dd10c6)) (q (w 0x20ec40b804d1166 0xccc19c83d90ea2 0x23843ae871d00c2 0x67c01d81550606) (w 0x187c3b040618306 0x186469847700c2 0xcbc3c88887113d 0x67c030817b064a))))))) (q (q (q (q (q (q (w 0x21e46981830e66 0x1ed42f9885710a1 0x227c102883905de 0x20ec19e86c70516) (w 0x11dc01d8303010e 0x67c030813108f2 0x234c0c187330f8a 0x22e418f87b4810f)) (q (w 0x178c2e6823511ba 0x16d41b7859f0b46 0x14ac06e88550b62 0x134363823f0516) (w 0xf643c8883b0a6e 0x1ccc04383330672 0x5ec0aa83030f8a 0x234c23c84770076))) (q (q (w 0x67c03081310306 0xccc19c8828810f 0xfc2cf859681d3 0xe042a6835d0caa) (w 0x148418983e70806 0x7542a0836e83ab 0x4c401d8303067a 0x1aa20eac4c5051a)) (q (w 0x542d48081021a 0x1adc3578025009a 0xc9418180f50d72 0x1b3207ac03b02aa) (w 0x40c03a818d1152 0xba4177843f046a 0x18942f280d701ba 0x167c2d085b10be6)))) (q (q (q (w 0x153443286550cb2 0x4c421b84030856 0x3d41f34075851a 0x14dc122824100ea) (w 0xda41b085210262 0x3a40ea832f0736 0x234c0c18061010e 0x14da03ac477033e)) (q (w 0x225c06e40e98482 0x67c098832f0af2 0x16c431282ef087e 0xa340cf81310be6) (w 0x21c1468863010e 0xf74114852a81eb 0x103403a88528207 0x11ec23b808701ea))) (q (q (w 0x1c6c2bc85ce81eb 0x5ec17180f50e76 0xcbc46a819f064a 0x1842be873481eb) (w 0x21e40c188d501ea 0x436306862e81eb 0x22ea0c6c0f51051 0x15e43a481d5840a)) (q (w 0x1ac420682930483 0x1c6c39a883b0262 0x14c446a819f0e8e 0x14dc12f826101ea) (w 0x17a4118459f88ee 0x168e418859e8b43 0xefc35e88390d89 0x7c011835d10a2))))) (q (q (q (q (w 0x541ed831b06de 0x1d435781030a56 0xc0c0aa883b0b46 0x4c411f826108f2) (w 0x14c4030828d033e 0x63429b803b01ea 0x1f0203ac59f08ee 0x3d62bc88bb040a)) (q (w 0x3d420680a30d85 0x13143978103002a 0x184098828d00ea 0x11e418181550b3e) (w 0x98401d8531033e 0x1d2a030c4770a6e 0x23542988061010e 0x14da030c47711a6))) (q (q (w 0x21e23b807584c6 0x9bc29b406180c2 0x636264854881eb 0x67e2a182d70add) (w 0x1aca16bc20305dd 0xa344234543852e 0xa6e153829a8b3f 0x1192153c25b0a65)) (q (w 0x3622d1c467070e 0x6542e686470b6a 0x15f43aa8205009a 0x1e142bc87a90936) (w 0x5ec043869b065e 0x16a643c857b00c2 0x43c39f828d05dd 0x1b6416f810b115e)))) (q (q (q (w 0x17d42d480ab0166 0x126c0ca85cb0c9e 0xcbc3c98785009a 0x1eac0bd839b0672) (w 0x15e43d482050ae2 0x21c34d857d0eaa 0xe6e03088790af6 0xfcc23183150679)) (q (w 0x14842a0836f09ca 0x5540cf856f0376 0x11e423b803b0606 0x21e42bd87a708f6) (w 0x2ac0c2839b00c2 0x1eac39f859f0f42 0x1ea42be87550ae2 0x21e42bd817b0af2))) (q (q (w 0x198c23b80e900c2 0x20ec35d40e988ee 0x11e646182ee833f 0xa3423c8123033d) (w 0x8142b887ab0f4e 0x15f43aa85790f52 0x21e42bd80870d36 0x21e074839b00c2)) (q (w 0x11dc04386630e7d 0x21e03088790af6 0x3a6149812305dd 0x15ec04381830e4d) (w 0x932043c06110f2 0x8ca0cfc263017a 0xe6e32f85fd0bd6 0x126c0ca88b701b9)))))) (q (q (q (q (q (w 0x1340ca447b809a 0x3406845a98936 0x85416345cb8022 0x14d22e6c2f505f2) (w 0x114424045cf8b22 0x20cc31945e3893e 0x17ae01188aa8bcb 0xfd232ac3df07e1)) (q (w 0xfd240bc0c907c2 0xb342b5482987b2 0xa7415481ba9067 0x20ee25685368553) (w 0x6bc11281770475 0xe401d824e835f 0x2156228847e90a7 0x62242bc4a30a6d))) (q (q (w 0x208c126886383d2 0xc407048698a52 0x934429886290f3 0x218e06283f5049e) (w 0xbdc17c82c90551 0x107c1de844e910f 0x18ce3278632912f 0xbd417c82170589)) (q (w 0x229608080f08c9f 0x218c454c0c5104d 0x22e6210844e90c7 0x121245dc4c90a95) (w 0x11dc12748bd864a 0x233606288c387ea 0x38231ac6470c69 0x127c29b4647803e)))) (q (q (q (w 0xbe410a82c491a7 0x1bc0f842f985ea 0x23560c2824a83e3 0x92a470c41b0ab9) (w 0xdc43c48e3859a 0x71e0f181c690f3 0x143a472c0330901 0x113a3f0c5490fc2)) (q (w 0x166c00148e78706 0x23a60c3824e8b37 0xae240ec2dd1039 0x7b412548eb836a) (w 0x14ec16e856911db 0x1f2c0f4824e91df 0x132443e41e98446 0x17ee2fe85fa91e3))) (q (q (w 0x1f2a479c3ab0a1d 0xb343e548f5903a 0x88c47782a291ef 0xc401a807691df) (w 0x216042852a80ef 0x21ea47cc0370495 0xabc17548fb83ce 0xa4c35b42eb8992)) (q (w 0x17ec17648fd8f22 0x88c05e87f491ff 0x6ec16c856a9203 0xc0c1a042d990f6) (w 0x13fe26084fe8683 0x114a19fc303067d 0xc0c19e4453860e 0xc8e1808322867b))))) (q (q (q (q (w 0x139a0c4c1550311 0x12fc27444e7897e 0x5de0a9817689d3 0x5e20bac15302e9) (w 0x95447b417982a6 0x96612c890091ef 0x135a0e3c153038d 0x5440be44d78976)) (q (w 0xc4617e831082fb 0xc3a0b5c14f02d5 0x12f4278430f85fa 0x2406130880a89e3) (w 0xbe20d7c1b9035d 0xdb43ed42f9827a 0x16662cc80028fb7 0x6a2001c5930005))) (q (q (w 0x17540d445938ba6 0x6a62ec81a88ba7 0xd7a0e2c5df0389 0x184c1af45d58c22) (w 0x177e30b835e8bb3 0x16da1afc61906bd 0x17f42df45b78c5a 0x7162fe81c48b7f)) (q (w 0x17522c9c6510b25 0x194c00145d58ca2 0x174e32985d28007 0x17022ecc6530bb1) (w 0x19342e245c18c9a 0x17f632686008b8b 0x180a0d4c63d0351 0x188430d46018c42)))) (q (q (q (w 0x166631085988c07 0x16b22efc6210bbd 0x1de400a45ad8bde 0xd9e1b380148bdf) (w 0x52182c3050029 0x1bcc00a43018602 0x184e3bb80148c23 0x5217dc2fb0029)) (q (w 0xc1c00a43038606 0xd8e1b18014860f 0x521b6c36d0029 0x1dc400a46178e42) (w 0x186e3b280148c33 0x52310c74f0029 0x1df400a462d8f02 0x19363b480148c7b))) (q (q (w 0x52328c7750029 0x1db400a46538d2a 0x1bce39c80148d2b 0x52339c6730029) (w 0x4c1b740158d6a 0x1ad637b836e8027 0xdba004c00906dd 0x1c4435a400f801e)) (q (w 0x17be38885ee86df 0x1842229c15908a5 0x1c3c3094611829a 0xbee37a82fa8c27) (w 0x185a183c159060d 0x1c1c30c46178dd2 0x186e37d861a8c33 0x18b2310c6f10c41)))))))) (q (q (q (q (q (q (q (w 0x1c5431e462d8e32 0x193637f864c8c7b 0x194a328c70b0ca1 0x1c0c34a46538d16) (w 0x1ad637686f28d2b 0x52335c66b0ce5 0xd943ed40158d5a 0x1bce0b182328ce7)) (q (w 0x1b1a37ac163045d 0x1bd237bc28b051a 0x18c422d470f9032 0x1324424854a8e43) (w 0x74c2ac473982c6 0x9323b2c4e70e9f 0x27430b4769903a 0x1324479476d811e))) (q (q (w 0xcac3a147718412 0xa4c35847758e76 0x6041824777851a 0x1d942aa47799046) (w 0x1df61f383870ecb 0x1e0620d87dd0a76 0x1ad23edc7d11175 0x143a424c0c1016e)) (q (w 0x1241d6819710c2 0x23ce0e488fa90c3 0x1572430c20710c1 0x4c444048fb8852) (w 0x241609888769207 0xbba483c0ab07e9 0x8c11d490984fe 0x6be0d782251217)))) (q (q (q (w 0xbba112c5ff061d 0xd32478c20511e2 0x210c1a6490d8752 0x243e09888f09087) (w 0x15742ac81cb1029 0x205629d856a8397 0x8ec01181d102ed 0x24462ae85590a46)) (q (w 0x85610a820d0375 0x244e1d183a706bd 0x156e21f855b0a1d 0x142248ac20505dd) (w 0x64248bc4bb097a 0x222a0c8c151029e 0x16cc06e425584aa 0x246e05286b89233))) (q (q (w 0x24762bb82d31029 0xfca48fc0a70c41 0x1562490c3d9019a 0xcb41f8438b8716) (w 0x1ffe21287fe9247 0x2400780130c41 0x65c22b850e924b 0x249e02683a9069a)) (q (w 0x24a625d84bd0a0d 0x24ae0a7845b0e09 0x372496c0cd0da1 0x15dc419492f809a) (w 0x132422c49318a76 0x24ce17e876f0efe 0x36249ac0a50d81 0xb7c40a49378156))))) (q (q (q (q (w 0x7c616d81f09273 0x152249dc0ab0fe1 0x53c0c9493d8976 0x6fc2a8493f82a2) (w 0x250e141854c9283 0x15aa4a2c9390da1 0xdcc187494785be 0x252e02681929293)) (q (w 0x1b924a6c37900cd 0x1341a5494f85be 0x254e25d845a92a3 0x6fe26a81bf0a95) (w 0xc0226ac13101b9 0xaf41744955804e 0x24ec06b49578506 0x4c007861892b3))) (q (q (w 0x70c4a0495b8012 0x59402281968387 0x25761ec82e49283 0x65a4afc0a70c59) (w 0x25524b0c0dd116e 0x1d74492495582a6 0xec42d6861c924b 0x1832033c37900ce)) (q (w 0x4c18143b1809a 0x18761ec83f08b5b 0x1f2406d49638666 0x7d40fd85da92cb) (w 0x24007864c92cf 0x1ea4b4c79b0026 0x24642fa407180e2 0x17b4160407b85de)))) (q (q (q (w 0x17b602688848583 0x2216176884b0329 0x246619a80cf07e9 0x10f2427c84f087d) (w 0x17d4174496b821a 0x52c1a6496d8b66 0x14841f3496f8b6a 0x25ce2f2845892e3)) (q (w 0xdce26983730a92 0x14d24bac4a10a6d 0x25e612d89778af2 0x14c20d7c279035d) (w 0x17ac0bb42798af2 0xd220bbc25b1116 0x147c23f43498612 0x12842bc84f30ace))) (q (q (w 0x159c28f847c92f7 0x12844bd84f300c2 0xa4c422497b8af2 0x21f41744845881a) (w 0x241e192890690fb 0x15e44bec4a10a61 0x26063fc843892ff 0x20024c1c0cd0fe9)) (q (w 0x126c44a49858ae2 0x14ac2b0824a912b 0x14dc25c847108ee 0xfc4111825b0a6a) (w 0x36a23bc18b07b2 0x2ac0ca8987916e 0x88c12587cb02f6 0x11de4bc84769313)))))) (q (q (q (q (q (w 0x217c3048645124d 0xf3a493c5f50bee 0x103421c49798726 0x85c10781ba9317) (w 0x263e2628566931b 0x26460ab81530475 0x14d24c7c4c1131d 0x265613289938afa)) (q (w 0xfd24cbc7c90879 0x29c00a49998676 0x18c422c499b814a 0xcb419a85ac933b) (w 0x267e149890e8b5b 0x1f04009800f0c79 0x134415782ee9343 0x1441ad42af8522))) (q (q (w 0x269604a899a9347 0xc0c0ab887106dd 0x16cc4564871860e 0x114e2618452915b) (w 0x247c30c899f0c79 0x246404a899b12be 0x12cc2b880a707b2 0x11de23b825b0a6e)) (q (w 0x21a61f7882710d1 0x29c19a80950605 0x257e12d8534923f 0x261227fc1ef09fd) (w 0x11dc4af438b8716 0x266e06783f688ef 0x11da4d3c3e10609 0x88c4c14477932a)))) (q (q (q (w 0x137421287dc932b 0xbb415d89889353 0x14bc3ce8205124e 0x126402681310af2) (w 0x1d4c3c1866312be 0x5da493c4770f2a 0x246a0bbc25b11de 0x198c259879d133e)) (q (w 0x1e543a989270f3e 0x744455491b88ee 0x14ec47781770aae 0x1bfc0bbc25b0ae2) (w 0x246c23b818b0f36 0x246e132853488ef 0x14d2493c2650a6d 0x15f423b49898b12))) (q (q (w 0x11de23b82650a6a 0x247e1ec891f07e1 0x134e18584d308b1 0x1d8a4cfc3870645) (w 0xbfe17f82fd068e 0x10f20ffc1ff05dd 0x21c23f49ab886a 0x152a4d7c47d135b)) (q (w 0xe6419f49b1851a 0x161c29a49b388e6 0x26de2bd8534936b 0x23924dcc4d90aa9) (w 0x25cc2a848e58062 0xfca4b9c28d0992 0x208c1fa49bb818a 0xeb42874823818a))))) (q (q (q (q (w 0x4ec05d80e0937b 0x226421f404f809e 0x21cc2a840bb8a1a 0x11f4030847e90e7) (w 0x47c219843c80c3 0x27062548532937f 0x114423149c38af2 0x271e26389c5893e)) (q (w 0x185a476c1ef11d9 0x178a4e4c0a7012a 0x23e445749cb830e 0xdc0c448f98446) (w 0xa7410a8882939b 0x1fc01b8616853b 0x1824e7c24d0496 0xf9a4e8c49f08a2))) (q (q (w 0xa7417c49d387b2 0x15b40f382a8853b 0x220c09b82d305ea 0xbe62be856a83cf) (w 0x116a4eac31907cd 0x1f4c2a849d78912 0x1f4e20484cf10ee 0x70e14881c305dd)) (q (w 0x14aa4ecc3c70899 0xa3439c49db88a2 0x277e01283e693bb 0x10fa4f0c4b31365) (w 0x4c406b49e3824a 0x279e1e3844493cb 0x15b24f4c3cd0895 0x7440ba49eb89ee)))) (q (q (q (w 0x14ec155855693db 0x224431b42ab89c6 0x27c6259827893df 0x14c24f9c5711029) (w 0x27bc11749f58946 0x27e6146883693ef 0x11224fdc33907e1 0x164429c49fd883a)) (q (w 0x15ec29849ff84da 0x280e2c685349403 0x14c2502c5fb0c6d 0x4fc2264a07893e) (w 0xfc401c83f29413 0x14c2506c3d91417 0x13642324a0f8b1a 0x8141d4883e9423))) (q (q (w 0x116438f87630c62 0xbf424384a50946 0x13940ba42fd8992 0x284e09c8448907f) (w 0x28562b384ff0ad5 0xd7250bc3d90ffd 0x14845054a19876a 0x112e20e844a9437)) (q (w 0x155250ec3950ad9 0xdfc1c183e70a42 0x28861ef8a0a943f 0x287a511c4a50a6d) (w 0x18242fa4a1f8702 0x289e1378534944b 0x1dca514c2050a19 0xf841724a2b8a5a))))))) (q (q (q (q (q (q (w 0x28be2598530945b 0x14b43b34a318b0a 0x28d618c83549467 0x274a51bc33f07e1) (w 0xf7c1f94a398632 0x28f606287f09477 0x149423389ed08c5 0x14e02980e093db)) (q (w 0x81451fc5fb05dd 0x28cc06087f09483 0x1dcc047809d05f6 0x14d217dc26311a6) (w 0xbf45154a338ae2 0x28cc2be877f0e9a 0xbec29b85350ede 0xbf62c2853285f7))) (q (q (w 0x1dec29689750ee5 0x1d9a17dc26305f6 0x1daa17dc2fb147a 0xbee13182fb136e) (w 0x1f723b5c41b07cd 0x93a521c41b0aea 0xcc4114a458306 0xaec47f48238062)) (q (w 0x291e12e899291ff 0x8c2524c293100d 0x98c5194a4b851a 0x293e2568074949b) (w 0x5f2528c05d01c1 0xb7c1294a538b8a 0x295e14682e894ab 0xfdc1f9833b134d)))) (q (q (q (w 0x29660138174934f 0x194a42cc13110b1 0x1a8c004800f0026 0x297640e88c494b7) (w 0x15540e982750375 0x244d042758ab2 0x53c43549a18f82 0x297e2bd870090d7)) (q (w 0x642530c5790e25 0x212e10282ed1096 0x1c02531c2930d55 0x14b43844701936e) (w 0x20740b6817694cb 0x1c3416e82a30476 0x299e12d8223029a 0x1844229827d0109))) (q (q (w 0x5b40c081830376 0x216111870d029a 0xa8c11d81711039 0x88c0a6870d05ba) (w 0x14da13ec25b14ce 0x29c30842a3890e 0x23e4534c07f14cf 0x9f612d827d115e)) (q (w 0x1aac06580a10c21 0x1fc08c81230d92 0x25b64b680d68143 0x1aac14980a10156) (w 0xaec13e8717014a 0x1fc533825b11f2 0x29ae12d89b68143 0x1c14373890f0e25))))) (q (q (q (q (w 0x243e25684b70966 0x22fa45bc8b7127d 0x213a536c04d0656 0xdc5344a6f8752) (w 0x1bbc12d822311c6 0x25453340a18142 0x284111824f0302 0x22dc06e4a6784b6)) (q (w 0x243c38048b7809a 0x243c45b86f8921f 0x299c3738537090e 0xa8437786ab0246) (w 0x1c340a6827f0536 0x96c0f4827d0e2e 0x298c17448b78142 0x24fc45a85f7014a))) (q (q (w 0x212c389490f809a 0x121c48786f90966 0x18440e780769097 0xb5404881bb038e) (w 0x4b436486ab0cd2 0x53408781190246 0x212c37340778e1a 0x5bc04240918336)) (q (w 0x5340b888f4810b 0x88c45b823b0e1a 0x24aa0cdc0a104b6 0x132424b82ed140a) (w 0x66c5308705040a 0x1c5c03b80910a66 0x21437382bb04fa 0x22dc2f5823b049e)))) (q (q (q (w 0x22bc12d81e90446 0x23dc37740778142 0x116a03bc0a100ee 0x127c38280858992) (w 0x1894318852d0e12 0xea4243814f137e 0x214c3bc88688123 0xfdc1f989a7011a)) (q (w 0x88c0a680c50136 0x28603b868904b6 0x24437c84a314c9 0x1c4c29b80a10dfa) (w 0x257c2be85790dde 0x1b2413e871704b6 0x1c0403b868904b2 0x3141fa407784b6))) (q (q (w 0x28646688628123 0x5360a781511295 0x35a0cdc0cf1021 0x131c49541c78246) (w 0x61442a41cf8c62 0x61416e824a83d3 0x96610281908477 0x214213ec5750a61)) (q (w 0x96437346118a4a 0x19a639085c884b3 0x1b2638284c91255 0x1c0623f83990679) (w 0x1c1449584c90e25 0x1c3624384af096a 0x1de603b886b0dd5 0x297c298484b9032)))))) (q (q (q (q (q (w 0x121c10282ef0262 0x215413c871290ab 0x27c43894855890e 0x6440a682050df2) (w 0xe0c231485590aa 0x22de27989ae90d3 0x14da466c2270495 0x98c4da48f584c2)) (q (w 0x243e211855891ef 0xa2c2ac84290d55 0x24ae03b86eb04fe 0x261249fc25f1325) (w 0x9fc38b85c9039e 0x1b9c423859f10da 0x121c24f84a50e0a 0x1bbc03b86eb02a2))) (q (q (w 0x1c244ba8713127e 0x21520e7c5370a5a 0x179c40c88b50be6 0x1dc375828d10d6) (w 0x98437382630d12 0x167e49f86ef039e 0x5444238a070e09 0x14b438480770dd6)) (q (w 0x1bbc0e782610dce 0x167c38b8571127e 0x1c5c29d85711256 0x54649f86ef0b3e) (w 0x1c240a8897f0e25 0x128445b41518a5a 0x5341318688839f 0x1be411985e7116a)))) (q (q (q (w 0x14d429884870966 0x1dc375814f0af2 0x211e25a82788b3f 0x14c22cfc59f0dce) (w 0x53c1194855896a 0x1bba435c0770dd6 0x167c38982051262 0x1b24256861e916f)) (q (w 0x1be437788b70e2e 0x1c4c0c8814d040a 0x179c31a88b50b3e 0x9142f1414d90d6) (w 0x1be4384895d0666 0x126c24885370e0a 0x1bf40a68487092e 0x5362cf871302a2))) (q (q (w 0x5460a688f50dcd 0x1bbc3bc89ef0e19 0x1b262b8857d0e2e 0x54436482610a69) (w 0x289a0a6c14d0dce 0x53434481518ae2 0x1be613689888d93 0x64445a85e7045d)) (q (w 0x1be437782050516 0x26435586c90dce 0x1c4c03b86eb029e 0x121c0a686890b3e) (w 0x1dc3bc871680ef 0x18d43868258829f 0x212c2e4814f0bce 0x1c5c243859f0e26))))) (q (q (q (q (w 0x291c377407780ee 0x1d40a6868900ee 0x28b203bc14d0d12 0x13f40f440b98172) (w 0x53e17d8692829b 0xaaa0c8c25b11f1 0x105433941e98aee 0xaae24a877084b3)) (q (w 0x1e0217dc53b0715 0x4ac422438b8aea 0xdce1ba83728aef 0x882157c201055d) (w 0xf5210fc21f0356 0xbea110c3d706c2 0x5a411942fb8ae2 0xf5e130853287ab))) (q (q (w 0x157217ec4b505f9 0xf24227459f870e 0xea426488728ce7 0x1a4e3d8895a8d13) (w 0x1892355c53b0a55 0x1b2626488770e42 0x1ae4373c52d0d7d 0x1bbe29687bc8dd7)) (q (w 0x1bf63cd852d0f71 0x216a382c55f0a55 0xf0c45c47098ae2 0x7fe09681fe8e1b) (w 0x1c4e017803307ed 0x24e2082c13f0209 0x46406d47178aea 0xdd421c47718166)))) (q (q (q (w 0x16142984375887a 0xe03b80028ef3 0x16522cdc0770b35 0x1dc2cc459580ee) (w 0x176e03b85da8b33 0x175a2eec0770bb9 0x1dc2c945d780ee 0x174e03b85d28b27)) (q (w 0x203a0d4c0770351 0x1dc4b3478180ee 0x203e1cf878080ef 0x2152422c4af11e9) (w 0x984511484b8b0a 0x1e540b1872490ab 0x22de1d4850c90d7 0x4c004800f0d29))) (q (q (w 0x4ac4c548f98f4e 0xf8406483f29257 0x167e1c2859e9297 0x7c4adc38106ad) (w 0xada4b3c31313be 0x18520dac1ab036a 0x21ba4bac431085a 0x984128824d02fe)) (q (w 0x21be0bd88bc82ff 0x16a245ec17b0909 0x130c260895110de 0x127624e847e8b53) (w 0x382437c163032d 0x16e406c498980fe 0x28341ec8a369317 0x13462688780934f))))))))) (q (q (q (q (q (q (q (q (w 0x273612589cd0499 0x14da4f7c32b068d 0x97c29c4a05895e 0x174430485a88a73) (w 0x16a6287864b0c86 0x118a513c4770e8d 0x12fc0d8846514b2 0x20418141b18986)) (q (w 0xf643b54025804a 0x12fe1ec89de8103 0x2212261c163103d 0x1e0240fc131009a) (w 0x98c29a48858522 0x296609882ec945b 0x262402780970bdd 0x297e02681968bdf))) (q (q (w 0x1e0231fc5dd0c7d 0x16642e34a6189de 0x240c130872e8b8f 0x19843e286630e8e) (w 0x1e9c2bc87c10a6e 0x187c3ae85310af6 0x6c230fc0750d46 0x187c3d8866304c2)) (q (w 0x26436141b18a6e 0x228c1a3461f881a 0xdac4d348a388b2 0xf9c04c842a86d7) (w 0x14b41b5879a94c7 0x1cbc25b84a50f72 0x25dc3e0436b8362 0x1e6e4c082ee8e5f)))) (q (q (q (w 0x1b8436180590bdd 0x4cc08f812b0cfe 0x128c37e45ef821e 0x240c513467f8362) (w 0x247c3a346fd8f62 0x15bc15d82eb051a 0x1bf435185ef0c3e 0x130426285710f8a)) (q (w 0x1ec41b582050e22 0x14d41f481b1095a 0x1cbc4c9875d0cfe 0x12e426485a88bdf) (w 0x14040c5848708aa 0x11bc45b45a98f1a 0x17dc304864512a2 0xaec40f82ed0bea))) (q (q (w 0x1ec424f87b90ade 0x131438487c50b52 0x8140d884870982 0x4c41b5872f0752) (w 0x17bc3c689930eba 0x220452488f08b53 0xdac26087090f8a 0x1a8c39789930eba)) (q (w 0x264351467f8b52 0x1d7409586c30b52 0x1c2233fc67f1326 0x187c21f46c38982) (w 0xaec17685f90c56 0x131436187c50ade 0x1d741b582050982 0x17bc3c683a91326))))) (q (q (q (q (w 0x13062d486a30e5e 0x2f43f988790311 0x1b841b5818b036e 0x43c4c9875d023e) (w 0x127c2d486a30982 0x6de0d8867f0f62 0x6de0db89b70f4d 0x6c40db852f131d)) (q (w 0x43608688768363 0x5d2042c1630109 0x164c31c41b78046 0x57c0fd819686d7) (w 0xd341bd843e8983 0x1341a6437b874a 0x10f42028912869b 0x2d42cd43a58872))) (q (q (w 0xa142a544c5815e 0x95e12b87ca8b37 0x10fa2d4c13114ad 0x2d406c45ef8806) (w 0x15d440a461f8082 0xd40f581888aeb 0x295435446398216 0x65c0ec817c8cff)) (q (w 0x1240cb41938326 0x1b0e28387be8d47 0x1b860b1828b0469 0x1bf614481670469) (w 0x175a388c2830a95 0x61c240472f94a6 0xb240aa81ba8e8f 0x6c4126824f0586)))) (q (q (q (w 0x1d762e181928587 0x1e360ae82890469 0xf23d3c2cb05e9 0x1bc440e403d80da) (w 0x175a3d8c1b1059a 0x94a3dcc1fd03ee 0xa1411747c18f62 0xaf415f85d68f8b)) (q (w 0xd601a81888f97 0x92a40fc9390dc5 0x127243cc15702aa 0x238a24ec45109e6) (w 0x138c0ba488184ba 0xb1e0d882c69207 0xb120ddc1b10375 0x6c444142c58362))) (q (q (w 0xa960d882a49107 0x2172150c1b10541 0x6c414d485d8362 0xaa60d882a88537) (w 0x193a443c1b1110d 0x6c440e464f8362 0xb660d882d8903b 0x1da2477c1b111dd)) (q (w 0x6c400447698362 0x17360d885cc8013 0x8520e5c1b10395 0x6c400742158362) (w 0x4e0d88012801f 0x5da48fc1b11319 0x6c42d641778362 0xa760d8829c8b5b)))))) (q (q (q (q (q (w 0x9d20f3c1b103cd 0x6c452e42758362 0x5fe0d8817e92a3 0x6c6367891d0e69) (w 0x1c1c38a849d0e15 0x2435a491d82aa 0x2636102850e9303 0x7c2397c1df0e5d)) (q (w 0x6160c2821109ea 0x24009800f0ca1 0x1d7c09b86c483e3 0x4c00789808423) (w 0x55c0aa888089eb 0x2400986169103 0x263e14685509303 0x1992513c2930d5d))) (q (q (w 0xb540dd4665825a 0x3c00a42d585b6 0x157216dc0090026 0x3c4c041cd839a) (w 0x2926277850c9303 0x186c32884a70c45 0xab43d344a7860e 0x1c0638084808f4f)) (q (w 0x14b43a14a53894a 0x7260e4881c94af 0x243a3f5c5710fd5 0x162c4f4490f8b0e) (w 0x27a627181ba8b17 0x13a252ec20905d5 0x119c2328a65870e 0x29a62fd864a94cf)))) (q (q (q (w 0x1d62451c4c91145 0x133c2684a718afa 0x29ce53482ec89a3 0x36a53ac2d305f1) (w 0x29de0258209115a 0x29da4b7c96f01b5 0x1fd43714a77825a 0x1ea253cc0ab0166)) (q (w 0xe4c1a04a7b936e 0x1f5a53ec35906ba 0x60c52282510ac6 0x10fc3fc82ee8307) (w 0x291632b80d68ff3 0x60a53fc8530605 0xdac26b4183894a 0x141c18489c686d7))) (q (q (w 0x12c104807a938f 0x46406b404b825a 0x67e16f819e9503 0x6960a981550349) (w 0x26f2541c6450a1d 0xb844624a858412 0xa9440148c589fa 0x23dc3d14a878846)) (q (w 0x2a060598a809513 0x226628388990879 0xa942ab84e305b1 0x72a16cc68b0a76) (w 0x14ca0e5c2f503c6 0x72c44341e38946 0x128425487ac8397 0x7a60f482c68aaf))))) (q (q (q (q (w 0x6ec1fe827b0ad5 0xbec2ac84e3124a 0x9ee29d86f11002 0x1b8c36282110f4d) (w 0x1b6c14e86bc8423 0x178a14ec7070cf6 0x1ee23d3c32502f6 0x17160c981970b8a)) (q (w 0x173417b829f0429 0x9ea09ec2cb027a 0x274427d84fd054a 0x14c210ac6f108a2) (w 0x195c06c427b895a 0x118c4818466853f 0x17602e88209003 0x4c004800f0c35))) (q (q (w 0x195e32b82349207 0x2542545c4df0375 0x13e615282b509f2 0x1aea288c51112a1) (w 0x137c2884a8d8246 0x2a26544869e8a23 0x2542547ca2d0d49 0x239c3b2495189fa)) (q (w 0x24e436648e78aaa 0x1e40f2821a9523 0x2f4070407d80fa 0x4b44b040bd84c6) (w 0x10cc40f41e58092 0x27a629f89e89527 0x38254ac04101b5 0x21260a180971092)))) (q (q (q (w 0x2a5e098804d12d5 0x229a462c8c50549 0x23142ac48a78262 0xe0e1c18764918b) (w 0xa942ac89e90ab9 0x2a1c0d5895093d3 0xe0c2aa49518dd2 0x134091807a8707)) (q (w 0x138c0e688b080f7 0x138e3e6898c839b 0xbba458c4ed14c1 0x57411747fb8ff6) (w 0x2a1e091883894c3 0x229c54b83eb08f1 0x2a661d482050262 0x1172173c83d05cd))) (q (q (w 0x16344ec445d891a 0x216244808493b3 0x13e20c1c2610305 0x145c28844f98ae6) (w 0x134625d84d08a23 0x1b2228bc4bd1161 0x1c540bb46c9892a 0x2a6e2c389f49163)) (q (w 0x1eea47fc8ff0c5d 0x2a2a54ec49b0926 0xa942ac855d0a7e 0xa2c48786ae854b) (w 0x97c4da453f84fe 0x13c631f84f08abb 0x1a12083c0eb020d 0x26ba31fc12b0262))))))) (q (q (q (q (q (q (w 0x243e228849f09f6 0x1772545c58512f9 0x2a861008a9f83f2 0x3c0098009060d) (w 0x2a9640c86f29547 0x13406e8aa78b62 0x10a40c282a49553 0x1e84554873e830b)) (q (w 0x4c446542a58e4e 0x8ca465c163009a 0x1e3a555c0af148a 0x1ada465c7b31196) (w 0x134556c5590852 0x20e44b0827f0516 0x2abe1028163092e 0x2a5c21989390db5))) (q (q (w 0x2ac655787870752 0x2a42559c53b0262 0x2a0631785b91502 0x15c454089bf1521) (w 0x2a4655285f29503 0x1e1255ac27d0f51 0x15c45584ab784fa 0x4c425188cb0a76)) (q (w 0x1c8c1d48a809197 0x232e46587310946 0x1914317853b0ab5 0x37413f85b50b72) (w 0x1cec02683a91532 0x1d2438d84a3040a 0x156e24381311196 0x374465c10f0891)))) (q (q (q (w 0x161c20d8aa50b62 0x1ecc3c787a9009a 0x15c449c86d89503 0x2a6420d88e69533) (w 0x15c4557810f0232 0x232a557ca810a76 0x24244014ab18836 0x2ac406e85b70bf2)) (q (w 0x161c20d8909809a 0x81455787a10f0e 0x2a062ad84a31502 0x1400f80710cd9) (w 0xd8450f838d0436 0x6d40e980a90096 0x254429f876507ba 0x1c5c521838b1006))) (q (q (w 0x161c20d87230a76 0x2a0439387310946 0x1cea038c55b05c6 0x8142c3841b1212) (w 0x1d2438d873f0946 0x2a2c330855b00e2 0x170c015817c80e3 0x10a43f5402b8ba6)) (q (w 0x20e413f828b0d0a 0x14ec2b888c482fb 0x216409586850852 0xaa0bec68b02fa) (w 0xae140828903be 0x232c102883905da 0x17cc2e4886d032e 0x1a6c2c3841b154a))))) (q (q (q (q (w 0x125c0b1820502fa 0x1a3434e86a50d42 0x2a2c23680710d1e 0x2144011880080e3) (w 0x127c228817d8632 0x9c40fa878083a7 0x9fc0dd840700f6 0x27a42ac81cd0d8a)) (q (w 0x10e41ba839f0806 0x14ec0a68a93152e 0x2064317878d113e 0x13406e85b10b72) (w 0x1e3c3bd87bf0e2a 0x4c424f84510a8a 0x229c3d3847a83bf 0x2ab210dc2050262))) (q (q (w 0x1b52138c27f0516 0x9c423c80b31272 0x81410d853b0ae2 0x4c40e98a8b03be) (w 0x9c6192834883bf 0x56c0a585e308ce 0x11ec4b085b502f6 0x13424f845101ba)) (q (w 0x9f454c43498936 0x2ad410283490232 0x77c0e98ab71516 0x16720e9c071093e) (w 0xeec22341df87b6 0x105421289808693 0x6ec0ef89808717 0xe2c2aa81cd09c2)))) (q (q (q (w 0x14ec0a6890f0ae2 0x11440e986e9093e 0x86c3a441cd80e2 0x9f439d8a8b0e7e) (w 0x73438d849f02fa 0x27ca0e6c07108a2 0x77e17681d38576 0x1a140a6857105b1)) (q (w 0x26fc34381df0256 0x192c32485fb0c56 0x126c1d484eb0a1a 0x1a6c35289d1040a) (w 0x5f413e86971516 0x11440e6868d093e 0x15143f4407180e2 0x77e2518531039b))) (q (q (w 0xcdc06580510079 0x1c40ef403d830e 0x1d44554875680a3 0xb662c4853883bf) (w 0x16140c2438d83be 0x1bc445986d10ce2 0xb64097811b0ebe 0xc342e34185871a)) (q (w 0x3644868193015e 0x16c42e486070c3e 0x58c552838d809a 0x1d443ab889508f7) (w 0xb64280846d0e9a 0xb6439a4185830a 0x4941084185830a 0x97c2c48aa90236)))))) (q (q (q (q (q (w 0x8463c787b30ebe 0x1d5a270c93103bd 0x121c3a6875108f6 0x1b5409e867488f7) (w 0xbfc1c6450d8df6 0x14341d48aa50c0e 0x162412f829d02c6 0x46c097812508f6)) (q (w 0x846243821109c2 0x19ba0d8c4330361 0x46c09786cf027a 0x1341d481b112d6) (w 0x1cec3a4825f0b12 0x128410886ed0e6a 0x1c42368051030a 0x15143f3853080a3))) (q (q (w 0xe74186834c830b 0x2bc2e1844f0006 0x37406c8193021e 0x16c42e486070c3e) (w 0x106c0268163154a 0x1d343aa87510eae 0x1e120d8c5450fce 0x84612f89b5054a)) (q (w 0x44433c813d0db1 0x72a088c7030242 0x44435d8429055a 0x43c12f89b50e06) (w 0x15143f381b10422 0x1cd42ae873e8223 0x27d40c284870222 0x11b42a280510fce)))) (q (q (q (w 0x1f2406b405180e2 0x10cc059843d0223 0x4f6498871c8243 0x22ca0d8c1211289) (w 0x1d441d481b1042a 0x1fa424f81850ebe 0x127c228817d0a8a 0x14424f8a8b05b2)) (q (w 0x1a42028c071027a 0x14603880511262 0x1f72038c02311ad 0x296a09ec53b0e9e) (w 0xf5a0bec415084a 0x6a41604185894a 0x14642a80508353 0x6c618383030c45))) (q (q (w 0x1ad20e5c37f0645 0x215c3c242118126 0xa9644886f2842b 0xb8427d817d04e9) (w 0x10cc4f987090d0e 0x5f62b8853b0d16 0xdbc00780130601 0x1d72156c321063e)) (q (w 0x2d454a40038006 0x1e3c24b87868583 0x126c1a642d9912a 0x36e4cb80da85ff) (w 0xe361d482050ff5 0x1daa03cc06d00f1 0x9bc51143d78646 0x13861ed83e688f7))))) (q (q (q (q (w 0x14aa27dc08f0c79 0x55c0ac836f07b6 0x14e644886f48a1b 0x25ec29fc52d0ca1) (w 0x10540098009001e 0x13e40da881504ea 0x6d629d89a90a1a 0x137c2adc81d1029)) (q (w 0x14ec28681b5130a 0x13dc38441b59352 0x1bca0dac1b509bf 0x183a27bc125148a) (w 0x195c06e450d8a72 0xbf22aec28b0a73 0x182c1a542fd84de 0xa2c40d89e48b13))) (q (q (w 0x174e25482788b8f 0x73e0ac81cf0e15 0x182e20d82f10891 0x4f609e87030ab5) (w 0xd6a2adc04d0ee1 0x277c1eb435b876a 0x5242c143d78836 0x195e03f80a88c47)) (q (w 0x1722336c3bd0889 0x58c2ae46798e1e 0x97c29a47178246 0x37c29d88e68e9f) (w 0xf5a06fc9b50836 0x156426e875d8a42 0x137620d860b11c2 0xe0c178c2f1089d)))) (q (q (q (w 0xbc42cf460b8ab2 0x14841eb83e7143e 0xbc620d84dd0c16 0x267c1ebc5210ed5) (w 0x29c26ec8e10ab2 0x1444521460b846e 0x4e42c5867c8f1b 0x1dc40cb86dd0406)) (q (w 0x1c5c2d885c90d7e 0x1cac0268163154a 0x2a2c20d852d0f12 0x182e20d860a8b17) (w 0x106c1c18a1f0eb9 0x156422f83d68ebb 0x9f41ebc41b11c2 0x1e3c248878888bf))) (q (q (w 0x123c3ac47a7953a 0x1a7a3e4c75f0ea2 0x10fa3fdc6bf024a 0x14b43ac440b8816) (w 0x232e4b88558918b 0x102a473c9910dd9 0x114262440b874e 0xa3c0fd82ee9213)) (q (w 0x10e42038912851f 0x27427d4407887a 0x12ec25e86c289f7 0xd1c00d83108d87) (w 0x14434f401b8696 0x224e19588928697 0xd52450c3db1141 0x94a4a8c35d0066)))))))) (q (q (q (q (q (q (q (w 0x29c329496b8196 0xed41df800892e3 0x1a8e10386a29323 0x1d9644b853b0ec9) (w 0x275a44bc18712d5 0x1e8a271c48d09c6 0x1614516496b8a5a 0x1d624cbc0750972)) (q (w 0x6d24dfc52d1262 0x2acc34f41b585c6 0x6d429687bb0e56 0x4f20dac997137e) (w 0x13438b86bb0852 0x6d43d087270d36 0x1caa09ec9bf132e 0x15c409e41b58a5a))) (q (q (w 0x265e2968788827b 0x2a2209eca57027a 0x9f43ac84b90b16 0x161c4da849905e2) (w 0x10dc29687ad0e56 0x162c34b49bf827a 0x9f43a884b9145a 0x161c4da848d05e2)) (q (w 0x26fc3c487870e46 0x5da09eca57027a 0x4f6296813d0e16 0x115c0cb42f19516) (w 0xea4102890d131a 0x115e322814b116a 0x21dc13f84031221 0x4c42fb862905de)))) (q (q (q (w 0x115c3838176891b 0x96c4588205091a 0x2052246c895009a 0x5f4095843d11fe) (w 0x1a9434283a9040a 0x5f602882b3091a 0x1440be86e902ed 0x5f437d817682fb)) (q (w 0x5f609e805105e2 0x1440be870302ed 0x1ff437a417d827a 0x4ac14584c28567) (w 0x15c4516817c85e3 0x123602784fa82fb 0x5da0e6c17d0399 0x5f4028891b0de2))) (q (q (w 0x734516813d039a 0x182c06f805082fb 0x4f42c389b512fa 0x167c27340df82fa) (w 0x33c0538612827b 0x60c299417d8192 0x14ca0c1c4a504c2 0x7363eb82510ac6)) (q (w 0x21f227dc52907e5 0x14c42b887c3051a 0x1b7c3ad86a10232 0x295415d82cd04c6) (w 0x12ec27d8253049e 0x1bcc3d744fb8f32 0x254c31b88910e5a 0x13ec24f87af02c6))))) (q (q (q (q (w 0x60e3db81830e5a 0x60c043c08707ed 0x1efa0c1c7b70f32 0x15c42bc87c311b6) (w 0x984396858b8976 0x97c3ad81190a62 0x1a8406686df0a6e 0x262c31b47d7818a)) (q (w 0x1cb4026816312a6 0x128c25287af0f16 0x31435087d7093e 0x1edc3cc81830156) (w 0x5f4043824e8307 0x60c3a2822304b6 0x13ea0bec7b70f32 0x198c3a287d7010e))) (q (q (w 0x1edc3cc817d090e 0x81425987be810f 0xe6443f8a01067e 0x27cc2b681190f86) (w 0x282c06682430dbe 0x15ec25d83f307e2 0x96c3a282610e5a 0x1e2a0bec25f0eb6)) (q (w 0x191448086c30752 0x26c4102865b0e5a 0x1f0c3df813110fe 0x24fc51985790eb6) (w 0x60e15184bb0a6a 0x20ec48084770e59 0x21dc20689348547 0xea449486490c56)))) (q (q (q (w 0x15e43df82a30f16 0x14dc29a87c3090e 0x265436f811b1466 0x144427342a38f32) (w 0x261417d846103a2 0xa9e15388ef1156 0x1e940c182a30e89 0xa9431b4183936e)) (q (w 0x1cb43d7816312a6 0xa8e12d874504c2 0xea4494860d0c95 0x12a43c587bf009a) (w 0xa8c2438131095a 0x4c42c58531090e 0x97c39687450eb6 0x1a840c1826104b6))) (q (q (w 0x11b41f7817c8547 0xa8c3d287f10c3a 0x21c3cc86a10306 0x11f2043c799147a) (w 0x244c21d417d8946 0x10d421d41838bba 0x4ac20682408547 0x1cd4137871b0526)) (q (w 0x1cfa120c26904da 0x1ac43a582410af6 0x16343e3424184d2 0x126c45b42a58f56) (w 0xbc610282f085f7 0x14221f7c40d0d11 0xf42230c4c9092e 0x9661b2836904b2)))))) (q (q (q (q (q (w 0x9641e389d50705 0x11141ed84110a7a 0x9662088449027e 0x3b21b2ca690a15) (w 0x14f41ed840104ee 0x112429e85590822 0x14aa076c2590822 0x199a12cc15702b2)) (q (w 0x19c213bc12d0232 0x45e13b86d1022e 0x114a01dc03b04a5 0x1344b2427788e2) (w 0xf4620b88a08707 0x104618c84b108d5 0xc02229c48f13dd 0x8c2238c0cf0192))) (q (q (w 0x250c2eb44b1852e 0x127c23e44e78386 0x10641f344fb88a2 0xa545304511855a) (w 0xc0c18283f08c1b 0x14c44f083f08ccf 0x1b7e14588388d43 0x15a23d2c49f08cd)) (q (w 0x91e291824708ea 0x3422b4c5170a0d 0x163c3a747d780fe 0x205609682d68ffb) (w 0x22a243ec58d12f9 0x127c533487f84c6 0x6b42a289dd0e0e 0x225638a815902a6)))) (q (q (q (w 0x96629d83d904b1 0x98c4bb48a18e32 0x21fc29686fe9163 0x11943308a6491b7) (w 0x5640a981ad08ce 0x236e46d868a91df 0x17247fc2050c2d 0x34529826f094a)) (q (w 0x198202ec15902aa 0x1fb406f8911893e 0x17430b88950e32 0x1ad445888db0e16) (w 0x1a2c43f86ff013e 0x3400380110c42 0x21fe12c864c80bb 0x5640aa800d0e01))) (q (q (w 0x1324282801a8e03 0xdbe1ef836e8037 0x5640a984d908d1 0x54c255885088d3) (w 0x12b4428450582b2 0x174440868a912b 0x5640a985a29103 0x22de53988b68b47)) (q (w 0x13a623285a309d1 0x18642fb84c91505 0x20840f984af05da 0x2ac2c4803f0346) (w 0x5540a98261104e 0x3400382e300ba 0x289417641f38022 0x168e0988205111e))))) (q (q (q (q (w 0x121419c836f10e1 0x55400680070022 0x23fc45b433982b2 0xc942d1861686df) (w 0x4423f8485094a 0x5640aa800d000e 0xdba242c2e300ba 0x1c0088487094a)) (q (w 0xb8c02e8131001a 0x1214275866106df 0x1944296887e9043 0x1c008882110e3) (w 0x23fc52c4821801a 0x34003801104ce 0xae243fc2e300ba 0x21fc45bc8e7014a))) (q (q (w 0x18bc2fd85a90dda 0xb8c02e81b9035a 0x1ba243fc8210e32 0xea419588a703e6) (w 0xb8c02e848f0262 0x19320f9c8210e32 0x17d42d981f312b2 0xb8c02e81310b52)) (q (w 0x4400388210e32 0x29437641f3801a 0x21dc20686ad03e6 0xb8c02e813110fe) (w 0x1c120f9c8210e32 0xdbc380853107b2 0x7cc385848509d6 0x7ce1a1815902ae)))) (q (q (q (w 0x2ac30b820508f1 0x4443c825304c2 0x554006800702ae 0x4c414682e300ba) (w 0x27cc38c82e300ba 0x21e21b7c1f30576 0xaec1b786ed04b6 0x97c43c41f383e6)) (q (w 0x22a21b7c1f30de2 0x1ec41b7425d84ba 0x13a20f9c1f3035a 0xdbe0ac8153035a) (w 0x1522242c1630e41 0xaec2d444e9880a 0x1ab6256836e8a93 0x69c0d2805b0439))) (q (q (w 0x69640c83d480b7 0x69e0ac81531129 0x5540a981ad00b5 0x8144b0405b8366) (w 0x97c47141b38262 0x1bb210ec15502ae 0x54c13f828d1156 0x12dc130805a82a7)) (q (w 0x18840a988f10dd2 0x1bec35686190e32 0x1c008850103e6 0x8743108131001a) (w 0x16e008800d000e 0x21c40f987ed0df5 0x44006800700b6 0x173c381405b9102))))))) (q (q (q (q (q (q (w 0x1d3a0f9c25f00b6 0x127c500421d8b22 0x16c500870287ab 0x277453586ec8d5b) (w 0x7cc310805b0e06 0x1c2e00680070022 0x2a42cf80fb089d 0x107c040860b0eba)) (q (w 0x1c644da85870672 0x17406989b30e16 0x129430b84a303e6 0x1c0c1ea86190d5a) (w 0x1c008850100b6 0x90c1fb4339801a 0x1bb220fc9b50aea 0x18842bac9dd12be))) (q (q (w 0x7cc00680070022 0xce420f87190af6 0x186435684a50c2e 0x4402d870307aa) (w 0x1c0a19cc00d000e 0x185a20fc05b0af6 0xf5430c841f0aea 0x7cc310805b0e06)) (q (w 0x61400680070022 0x294c06f4185883e 0xf540c287191536 0x1c0c0ac8155001a) (w 0x56619c86ff00b6 0x1bb40dc81ad116d 0x61611581f304b6 0xa3419cc82b1175)))) (q (q (q (w 0x440f98621083f 0x61435a800d000e 0x3400380110e32 0x444af80a8830b) (w 0x21322bac0d3000e 0x1ad450986cb0232 0x15ec2ba80a5083a 0x12bc30b820500ba)) (q (w 0x16c381850106de 0x1c640c2870702a6 0x1c00881f30c42 0x3ec2244185801a) (w 0x9f425c83d7056e 0xdbe20d858704b6 0x161c305823708bd 0x140425788ee87af))) (q (q (w 0x113c07d84dc8aeb 0x137620d875d0152 0xf5c26e857506dd 0x440d685010686) (w 0x17406981b9000e 0x161c4da815903e6 0x56602d8703030a 0x106c470813d1195)) (q (w 0xadc07d8764827b 0x1bec0d3813d046e 0x6b4280841b02b2 0x161c4da81f30372) (w 0x16e02d8703030a 0x4b6104812d05dd 0x24209ec05b0ccd 0x1aaa048c3050606))))) (q (q (q (q (w 0x12940d841598446 0x20cc291824c830b 0xbd20d8c2cd04be 0x6e62b682f711e6) (w 0x1ce413f82cd05e9 0x27fc2c884ad0c32 0x20ec34941498292 0xdb40a4862113ba)) (q (w 0x52602d836306ce 0x1a4c0f9c4ad10b9 0x524136862113ba 0xc041b683070a02) (w 0x151402d836306ce 0x275420e80a88293 0xf9a104c05b060a 0xa5c16d8237883a))) (q (q (w 0x52410486190e72 0xd8c1b383050602 0x526115805b06da 0xc040a4876b0c59) (w 0x6320a4c05b060a 0x7cc30c81630736 0xd8c18385010a8a 0xc0418283e70806)) (q (w 0x1be4492420980b6 0xdb41b3836305e2 0x12b4400426d80b6 0x54054826d0d26) (w 0xf9c104862d0852 0x8ac1828301060e 0xd9c0a488f90316 0x240c02d836d06c6)))) (q (q (q (w 0x16c1b1836706da 0x4f429689688293 0x16c1b1836706da 0x82602d8303094e) (w 0x26920a4c1490c2e 0x1c14299426d881a 0x3420bec17d0946 0x16407d80f70212)) (q (w 0x6ac0f583570572 0x92c4e6866b073a 0x1584542898d049a 0x4f449f85350c42) (w 0x5f44db88f90c2e 0x140418081f3035e 0x96c111852b0412 0xdb448181490d6a))) (q (q (w 0xc0c182836306ce 0x56c455830700b6 0x19140be865113ae 0x63432c865b0c66) (w 0x1864264825b0446 0xc04183850103e6 0xdb448183050606 0x1ad402d836306ce)) (q (w 0xc0441685450292 0x257a068c05b060a 0x285207bc2230aa6 0x3dc1f341098946) (w 0xc0418380d10c5a 0x52435a805b060a 0x1a4c0ac81f281a3 0x82430b80d1092e)))))) (q (q (q (q (q (w 0x140448181490d6a 0xd9c180836d060e 0x34602d830506c6 0x25a429f805b0309) (w 0xdb41b18367027a 0x9b408640f780b6 0x26940ac862d024a 0x3dc30b804d060e)) (q (w 0x344182809f0ca6 0xd8c1b38a6b11f2 0x142086c05b06da 0x20bc316414988f6) (w 0xf9c3b580150806 0x16c1828301046e 0x171200ac10d0d6a 0x2374446850708de))) (q (q (w 0x181c320804d0c3e 0x2a9432985b10b92 0x25a424d86130132 0x5447c83a9027a) (w 0x16c1b6836306ce 0x43435a816301a2 0xa1416d80f70c2e 0xd8c1b38739052e)) (q (w 0x43435a805b06da 0x5626480f70c2e 0x1a4c42e849f0a7d 0xc1c2808545002a) (w 0xd8c09e89690602 0x5602d836d06ce 0x15c4400849f1429 0x5431680df0a76)))) (q (q (q (w 0xc1c280810d01ee 0xd9c09e89690602 0xd0c02d836d06c6 0x21a442e401581a2) (w 0x26c32640d186aa 0x30432640f7811a 0x15ec50940b7816e 0x4f62bd8448821b)) (q (w 0x5662a785bb1229 0xb5a0bec2930246 0x261c0cb41338266 0x6be204843e830b) (w 0x157206dc04d01b5 0x27b44ea41eb8246 0x8c0bc84ad0632 0x9b648a889e8413))) (q (q (w 0xade098828d0a71 0xae612f858f1381 0xfb2106c20d0551 0x275a16bc431073e) (w 0x14c216dc4c913ee 0x89c0dd42f7896e 0xe641fb42278586 0x1344c388dc8587)) (q (w 0xdbe14b823486af 0x49e149812705dd 0x292a1cdc4510f49 0x12a43bc43d79122) (w 0x111e20e844687db 0x11be22889ad09f5 0x10dc51989b70f55 0x137613089b6894f))))) (q (q (q (q (w 0x159c121847307ed 0x90c2b644738ad6 0xfcc1f889b309f7 0x27d423985211436) (w 0x562239c9b70af6 0x100c21081598eee 0x13d43a084450992 0x46425683510e92)) (q (w 0x1b3c4d986a10732 0x1d2c12180cd0ada 0x150429d83f307e2 0x1c6c2bd85211436) (w 0x97c39a884109ba 0x90c3f84421936e 0x26dc210856b0aa7 0x10aa210ca010af6))) (q (q (w 0x28d22aec36106d2 0xcb40044561895a 0xeec27a432d8b5a 0x14b439e4575878a) (w 0x16b62bd8a2c8b3f 0x1d0c0a489f501bd 0x1d2c2b884550a5a 0x1d045038a568293)) (q (w 0x5263a585710292 0x168a2ddc9f30e95 0x90c39f83f5064a 0xaec38d868f0842) (w 0x16ec0f482630e6a 0x12bc25687490e76 0x14c41ec86ed0952 0x7a63a585710a6a)))) (q (q (q (w 0x90c295827707e9 0x14d4298853b047a 0x7a41ec874b0ae2 0x1cf20f4c74b13e6) (w 0x16220a4c1e90292 0x1fc41f880ab064a 0x1405441e987b2 0x9de02684d4847b)) (q (w 0x192c2dc871b0d1e 0xee41e184f487eb 0x286c4d983f08787 0x12a450044d58a42) (w 0x59433489408b47 0x193c10782a882cb 0x17322ddc883026e 0x1ad2106c887041a))) (q (q (w 0x44421f45cd9296 0x11c02185948c17 0xe044bc861c8087 0x187e1c9861c8c27) (w 0x19ba327c7d907e1 0xf243a4874114ba 0x110c20189d904f6 0x15ac15d81490eee)) (q (w 0x1ac4091844107fe 0x1a3c49f87350826 0x103c39f44138b5a 0x2cc16f86ce8887) (w 0x19bc39d82bb14ee 0x15d41d98a1d0e92 0xe0422184f50786 0x1a3c220893f0e6a)))))))))) (q (q (q (w 0x193a1e1c73f0b5a 0x28021cac3950726 0x1cea221c3431366 0x19542b384430826) (w 0xe5427a83ff1442 0x1cfc22083c30e7a 0x4241e743958702 0xffc29885670a2a)) (q (w 0xe041ca843706d2 0x2fe05f8a3a8213 0x295a1e1ca2d0d1d 0x1cec497871b094a) (w 0x10fc31785b9076e 0x13d41c9861d0e7a 0xf0c098839d0806 0x424298893f0e6a))) (q (q (w 0x1c6a1dbc381072a 0x1cec110892f096a 0x10dc21f862f0b72 0xf0c098839d0806) (w 0x104e49f8735072a 0x1d243a084c91509 0x19bc20983b5095a 0x19142988487076e)) (w 0x42427a843f0c52 0x4c41ce84030702 0x1cd40a483950786 0x109927e))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,49183545467200383874201322732220628996),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,80273342496881),(13,54504919637412299927881254596147462193),(18,896324638614970502),(21,262474118335261281219997130761),(26,1035923583082487951),(29,896320791397974151),(30,1040442025512673415),(33,14647043593583743614985),(37,4169292959169311350801),(39,828749752879423623),(40,1139537711398584407),(41,7416419867933875028103),(45,1335409),(46,12886237208),(48,1071984270166999137),(51,277323052425788736680382013444),(56,127558718603397),(58,1900697),(59,14905446628855839596585),(60,62870046294216368882516103),(61,22065294554938933353095193),(62,4868293345967529398097962876371080),(64,139103322169540),(66,107599010140683813456879657),(67,876630),(72,7932829618957179732100),(80,70427862038360933298143385),(91,963854443031330902),(92,1040449724912705683),(93,279807698175895011507852148768),(94,87971601784968),(95,120410952949913),(104,623994323909329235073845215428),(109,240188780329932554224498057238),(111,1139536063473451095),(116,11806479192864883712025),(118,140754468741339),(122,15570641049),(123,963869836328353878),(129,16779067539),(130,8301750990182512992398),(131,8080529676185585819798),(132,1153043014668943412),(134,123709823377565),(136,194065949990934),(139,864777999537676313),(144,3579060207449847095321),(147,11806479192864883712017),(150,11806425149670160539665),(153,11806353092076122742801),(158,15101296800),(164,12080611380),(165,3481929),(166,127558852845743),(167,548888),(168,16979927193),(169,89618586804285),(172,3651220003732659028513435479777312),(178,32644834507252272698957829),(181,10773132750418941878276),(186,810742502202318980),(187,1139536062198382754),(188,1026919682362613892),(190,309519165960660268822827343897),(191,855778498543108246),(193,3925084980185476507737997389529068100477354016),(194,257506036793989633953746829320),(196,1035923583082487942),(198,1711436585461653596),(200,12752167047),(201,732949363142068955020605325318),(205,968375086901174407),(207,11946680473),(210,229254952820741),(211,15369576611),(212,3910993502291873857566),(215,12987070831176628936736),(216,17181450390),(217,279805884528767029303581024264),(218,126455112196136),(219,98967590600869),(220,77380513590160463412609184),(221,102266259734690),(223,1711436584655921197),(225,114859759342597481028755488),(226,130870204740245898366582796),(227,1261043631738003478),(228,105016045478050),(229,1026935627428962436),(230,8560329682882238136470),(231,16174571622),(233,2072639),(234,37783101241484723941089312),(239,564561111288952120633165348889),(241,140752992149688),(242,31434469602905265302347793),(243,9445602261633315627165),(244,64983600087381754238935048),(245,2398315440155648008200),(248,1035947774888738918),(249,76171182104325591764902084),(255,11806208974138261053457),(260,990902431021072549),(262,77378373727300121684844689),(264,810734253583138868),(266,1040454671573712968),(269,571997513322419674482397749273),(270,1843393),(271,1080969475564830864),(272,1080987069898621072),(274,1747438441694011396),(275,7121271970452378763414),(278,19647332235247981995261984),(283,123709152592029),(285,127005942497455),(286,810733705035399303),(288,9482761462708102701108),(291,1153049613215096999),(298,106115490029732),(299,104465752727702),(300,16980304035),(302,118210453332121),(310,96723547754106312634736672),(312,12101960436988187844616),(314,77380587633858430155210914),(315,10330613570577740668953),(316,1974504),(317,17181745353),(318,16980443361),(327,11806208965891655467037),(333,869298644079460514),(334,633894216007104664372227833872),(335,169876224393224),(336,851279847053607069),(337,106389051208812818512216095),(338,1157563651021733984),(339,1153060605177274530),(340,869298643609600157),(341,111225787599526599590420497),(342,125908712800453),(343,4612194975767178092576),(344,15973466291),(345,1445711009750097961),(347,37782510824070576615923720),(348,16175112385),(352,10330568516987066195975),(353,131406069620886),(354,869299742987010207),(355,106115691282594),(359,3416349),(362,105014904504479),(363,29319661214948090383171606),(364,1080989268317118505),(365,37783101291044111051563044),(370,1040449725517078678),(371,292768064666509360),(373,2535581005434108737882547498123296),(376,34155881083301065054822429),(379,17181515945),(380,16778797246),(381,111225344864155832655675433),(382,139104395534489),(383,99136086532888357612363801),(384,887298196832829572),(385,896305396087570564),(386,950348591616016516),(387,124804368744580),(391,1459208065542299652),(392,1459221259950268420),(401,1026932878649892996),(406,8043748802220925706402),(412,563012082606768181),(414,963883583378350214),(415,1035941177416278150),(416,1035945575865442438),(420,1013430876330262673),(421,9334863232799689334808),(422,99135754491495030840434713),(427,250085952787394322802864758806),(429,8892375592454497812616),(431,15053020595190753755202),(433,923326993851793540),(434,11843318662559812943920),(435,932334193106534532),(437,277331515939669825596911108140),(438,986377388634980484),(439,1387177408263913501),(441,563007134804615245),(442,1585320401457225760),(445,871608923411475771952847912968),(449,13023730101353877544982),(453,1139532215585407016),(454,279803768797938281253037219872),(458,995410428694364212),(461,127008962543780),(466,8276094665860639745236720700375072),(472,1950098773577564185),(488,14698143901),(490,15504023777),(491,238052656554037),(502,16980517093),(503,309519165702428374188352077853),(506,913654156853283910429398540340),(515,8276094662233603991441753449431069),(517,12987016787980898795549),(520,1062975419631083684),(527,563012082606809141),(528,123709488005172),(547,123709018079389),(549,1153045213624926365),(553,99136086636478846428848196),(555,8620303887436636415292257262182408),(558,13134545706772720951337),(559,1153060608197533884),(560,111225787599531549271654441),(564,1139543212245418147),(567,130857454854373),(568,968382232652865668),(569,128108608626903),(571,8412530502476195242009),(572,2398346971950310694934),(573,15503532185),(578,15385071003414905135145),(582,8855265905133464199280),(590,132506655170726),(595,15101001852),(600,169333179719709),(607,14765711493),(608,89464348029149190027550728),(609,30527775292244086824968224),(610,15089828501747556081668),(616,309519165997544756919495245870),(617,13134644787616005333065),(618,1130534913747640520),(619,13429734148748914294828),(622,1843369),(623,16980517071),(624,14765744324),(625,279807093676109723846278717476),(627,8032775134194596109512938606673952),(628,1711436585126076507),(632,33551602663459632861003820),(634,981897982156111924),(635,30528955852333008499712022),(636,1139543209560785053),(637,140753461780631),(639,1080995317645164735),(642,132506520723619),(646,1481739806769061929),(648,8449622215535994978509),(651,279808000370424893023302664236),(668,2213847999418753818632),(671,1035908187637710935),(673,7084252354570109820981),(676,96721112788409775122980889),(681,14429970617),(683,132506788348004),(685,84628017435291377369079833),(686,1135030266232430748),(688,125908041670854),(692,500914421643819640010504582637496452988972),(699,563003284097843229),(705,1013430876397641888),(708,257515709381291294091886379016),(709,9482108374784523182112),(713,1751958533056086060),(714,1787965337157812228),(715,228700566265864),(716,1823994134176776196),(717,1711436585125765173),(718,137454121795771),(719,117659824611380),(720,28723085365),(721,16175112417),(722,3514653),(723,11843318661460032880688),(724,96718677692073663508422681),(726,1843353),(727,12618009843414641926169),(729,3449113),(731,3514649),(732,3547417),(733,77380144655275689210273949),(734,905331839077220404),(735,3547421),(736,3252517),(738,49183728018801824099406388264465137670),(739,3578961113414436593686),(741,963859941059395735),(742,968372884924825652),(743,15101075640),(744,3547433),(745,1974501),(746,14352044320389790793794),(747,1783483730447679532),(748,14499618272979467206722),(749,1819512527466643500),(750,1842030525603495980),(751,14942340130748496445506),(753,127008962560166),(754,3121509),(757,12617949317),(758,10330856764956007989273),(759,1585388571379499040),(765,3547457),(766,3252549),(768,3318085),(769,3318097),(772,3449161),(773,3579082725447983898646),(774,1387177408263987241),(776,1044961021792952484),(777,8855446083207580754120),(778,14610298737421724516418),(779,756685010740740136),(780,1026900988382969956),(781,900800198816596040),(782,1761478),(783,14430118095),(784,864771401797632064),(785,1013430876397641881),(789,3514721),(790,1134987379439861884),(792,3416421),(793,3449189),(794,3481957),(796,69520245147285744533102742),(798,1080944183911415920),(799,702645111263600673),(802,3481969),(803,828750302635278469),(806,963850593599782998),(808,1035908187637710950),(809,684627416702812184),(810,14698602694),(811,810733705035440260),(816,2072808),(817,1900725),(818,5756032705080064180249),(822,1153045214430601417),(825,9445746396615218036881),(828,1337624618693206057),(831,6567788573550717419548),(836,309519165702428384634585186336),(842,1008886589873487968),(849,89464680084040120937947153),(858,810728206269186100),(865,1657456611449176144),(868,309519165702428384634584989728),(873,85838345315539250143535116),(879,34155880939179279103819805),(880,11363649248705133223965),(883,126454306889756),(885,126458199769116),(887,138553901154391),(889,169331569106985),(890,1387164214594281513),(891,1134992872366907445),(894,1387164214929825837),(896,1044962121505898659),(898,1157556511042060466),(900,2072814),(902,9445818456958303469725),(903,1878056573977665577),(904,1711436585125814331),(905,14429528199),(907,30527775260712291088408584),(912,1878060425221546020),(919,32040297639337375192899590),(924,4612194980714644938793),(931,1044962122311188615),(935,2097345),(942,77380587588826834210005192),(948,828760199515095190),(950,92369245487144),(952,10330568530181138620424),(954,8486403092793753395252),(955,810733703222796349),(956,16980517096),(958,633901773896658357116427010258),(960,262470492037476332793191841836),(966,1139543212514091170),(973,29319919527907518755242016),(979,1080990367828746281),(988,14610330271413866733609),(992,801735302813237312),(994,1387177408666705956),(996,8855473093258928529472),(997,14610298723676822274079),(998,3023205),(999,3383639),(1000,3416445),(1001,37783101264009320020279328),(1002,4612172460519766851616),(1003,963857191877664902),(1004,17181819091),(1005,1878069771674361916),(1006,140754468831452),(1007,118211594150041),(1008,37783101313563760603562032),(1009,101709120864280),(1010,16980476124),(1011,141295566454848),(1012,17247993920),(1013,16980345020),(1015,3121461),(1016,1761430),(1017,101166211129494),(1018,101167016435862),(1019,1049422282772512792),(1020,29319845686888028388589600),(1021,8486204919017993150497),(1022,1974465),(1023,139102315454665),(1025,139103322210492),(1026,140753663238328),(1027,10268082204),(1028,92369244815400),(1029,13490389161),(1030,131951663906868),(1031,17614238560735380151456110419145769004),(1032,828760199313670279),(1033,7933005284632488460420),(1034,11806208974137992618001),(1035,14430027923),(1036,3416373),(1037,18858082357),(1038,12819202210),(1039,1153060608934805534),(1041,968375085223190663),(1042,87971601760398),(1043,12349366422),(1044,14430027926),(1048,68725986730013),(1049,17181917377),(1050,169882935853116),(1051,563000534983155748),(1052,34155880939183128199897120),(1053,15369576632),(1054,21542436917),(1055,71637304344289428509073540),(1056,12415565848),(1057,257520848017045989605989679112),(1058,1876137),(1059,1974441),(1060,55617229237288741343658036),(1061,16980517033),(1063,257520848017045989606123896840),(1064,1044961022799585444),(1065,109413756452999),(1066,1892521),(1067,15503794360),(1068,711652310518341665),(1069,17181941998),(1071,3449129),(1072,279807093712985176152765308945),(1073,69521167673649961417113753),(1074,4612122919274463854624),(1075,4612122918174146920480),(1077,8412679160296561352741),(1078,89464680070542517336350758),(1079,89464348029142593159110664),(1081,37782916796576829731733536),(1082,1589806406750928928),(1083,12987016787981905764384),(1085,138000387637410),(1086,16175128801),(1088,1335320),(1089,77378373727307818400473245),(1090,20771337592410081520240230993746149422),(1092,8855464086055177527368),(1093,103366442524836),(1095,99136086609449551411879961),(1096,3547445),(1097,812120101642940573180854870041),(1099,1040435979473903751),(1100,279807698323500492044639010848),(1101,279807093712985204193264795680),(1102,279803768724151307705702940680),(1103,17247993968),(1104,14429741180),(1105,309519165813126856878282293316),(1106,703178657696796512912180240413),(1107,34155733401264833905893401),(1110,1265547233580154912),(1111,12752167062),(1112,1974425),(1113,864776896871931929),(1114,3481897),(1116,9445746390018416705693),(1118,1071983720075411495),(1119,3579060201952221798408),(1120,1445673074249875464),(1121,70428452356703584194543766),(1122,126456722808896),(1123,117660160016448),(1124,18858024996),(1126,104466155503782),(1127,27984887861),(1128,23689920565),(1129,15504023736),(1130,1040435979876712623),(1131,1044961022799282309),(1132,10330505466592283009046),(1134,89464237222577360865640456),(1135,270245116848054294),(1137,106115221569702),(1138,1044962122310688903),(1140,1040432680938946695),(1141,9298023808193663434908),(1142,131403989008559),(1144,37783101282017120587423776),(1146,1900713),(1147,16980385945),(1148,1008926177124515936),(1149,1153060608666992797),(1150,9298059818841827450941),(1152,1646761),(1154,106389641527147772022104089),(1155,118211593429015),(1156,123615875086324775648419849),(1157,846777897163571333),(1158,99136086640987943144554504),(1159,15504023759),(1160,16980435173),(1161,123314603042287727034376258),(1162,11806425149670160670752),(1163,1657386792460812336),(1164,118211594494087),(1166,89617714692196),(1167,1085473625552068770),(1168,1761439),(1169,118211594543305),(1170,981897982156210240),(1171,15570837685),(1173,12987070831177568362525),(1174,968379483134885918),(1175,1261048030589878297),(1176,2072769),(1177,13135216812939207835715),(1179,153941761531912),(1180,17181941919),(1181,1761303),(1182,208915598762076),(1183,193),(1184,89464348029139843910148101),(1185,1711436584052072507),(1186,1153060605713186846),(1187,17181917343),(1188,1459210814321369092),(1189,1761427),(1190,9887819639268466335748),(1191,138551283908638),(1192,1044949476249731207),(1193,1603340298196131876),(1194,108312969494662),(1195,11806479192865621934111),(1196,153946056556569),(1197,8154384229017440518280),(1198,127008023060630),(1199,2097333),(1200,31433842382078812738494472),(1201,15503909065),(1203,945868635180155013),(1205,126458870366295),(1206,2398355985746635202582),(1207,257515709381282286892631638024),(1208,815235105236762648),(1209,309519165813126863475016474677),(1210,119687567288493311217205314),(1213,16175128673),(1215,1974503),(1216,981897982156013608),(1217,118209849475231),(1220,828750302635253896),(1222,111225344855152482161532969),(1223,14020088505352482988085),(1224,1085487370991116421),(1225,1581240),(1227,126457259679816),(1228,1040449725516660871),(1229,14430027911),(1230,1878060425221546052),(1231,1067478469435760772),(1232,1080983771162443888),(1233,8560226109437932347527),(1235,126458267287752),(1236,140754468872397),(1237,12986944721041146249247),(1239,130857454854370),(1240,1711436585125814325),(1241,1076488417469587590),(1242,16980385976),(1243,1843384),(1244,9445872513900143747292),(1245,14430126233),(1246,111225344855152483302244369),(1249,16175112376),(1250,129757876101316),(1251,911193692829240380157581721669),(1252,99517077700648),(1253,127008962560135),(1255,7010591508208876027944),(1256,130857387728993),(1257,14765711556),(1259,13134590746619634556964),(1261,1126026915805282482),(1262,4612194980714980483113),(1263,14765670533),(1265,12986944727638283100185),(1267,1153054010859290825),(1269,140753663287486),(1270,70126147096801536703266948),(1272,1974473),(1273,2072766),(1274,17181761737),(1276,563000535318700068),(1277,127008023134415),(1278,140752589160605),(1280,1900769),(1281,16175079608),(1282,15369437353),(1283,17181761765),(1284,1153045213624918161),(1285,14430126215),(1286,1761415),(1287,16175136993),(1288,9335137996365948010660),(1290,1153058959668330702),(1291,139102650998985),(1292,8892375592454497796232),(1293,16846086279),(1295,140754468610253),(1297,15503655081),(1299,6198808639032118452264),(1300,111225344864159681416273961),(1301,15435751491),(1302,2097305),(1303,17181843657),(1304,16980517065),(1305,2072760),(1307,8486470663288825380998),(1308,125908847091913),(1309,14698602646),(1310,1761433),(1311,1950094376806252576),(1312,15975389310328519335968),(1315,1581209),(1316,111225344837137533896097839),(1317,169333179818037),(1318,2072729),(1319,15369576601),(1320,7416419872882147139734),(1322,97867676246166),(1323,126455917502516),(1324,11806353092076257017881),(1327,89464347903039054343864345),(1329,76170591758966841065111705),(1333,1843381),(1334,31133418915280303409061913),(1335,279805884528888644087987830792),(1336,141302680043584),(1338,16778797215),(1340,72542338380399187759144983),(1341,131953744281696),(1342,70126184003803232857030790),(1343,7342632901535245418628),(1347,279804976653788186213557182489),(1350,8264843959344669401113),(1351,140753595400216),(1352,176478394687529),(1354,10330361346455935041543),(1357,139103724904649),(1359,123616834497173789994262572),(1360,15089945617330784911409),(1361,124809201172684),(1362,229254952820777),(1363,154488162132009),(1364,3726571094801937334297),(1365,3209972179399069605907)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743023,get4 s2743023 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743023 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d041dbc4c91319 0x121c28d84ad0e92 0x24fc39a8149073a 0x9e43a443c38212) (w 0x11064bd83948827 0xff4240823f0e09 0x243c0f984f5069e 0xe0446989d108a2)) (q (w 0x4240a48545072a 0x1d0424b83b683e7 0x1d0c220874903e6 0x240438d83c30a5a) (w 0x100c21f86290c8a 0x5241ca8131073a 0x20920f9c93f0e6a 0x8841cb855d026a))) (q (q (w 0x1b3c2bc8381079e 0x13446c87710156 0x16e408484370a8a 0xe74201843f0c5e) (w 0x1cd40a483950262 0x295a09ac73b127e 0x88638d82611446 0x157209ac1f3026a)) (q (w 0x10dc0a485450132 0x7ce09a868f072a 0xf0a11fc0591091 0x153c38d865b0c8a) (w 0x8fc3bb80751016 0xf4c52787410992 0xe042018749079e 0x1cd40a48395086e)))) (q (q (q (w 0x146c03a423f927e 0x1a3c42081f3047e 0x184a09ac109026a 0x4d439e81090af2) (w 0x1b3a0f9c395086e 0x4c408f868f017e 0x13d40668a3a817f 0x4d439e83810c3e)) (q (w 0x1ddc45282e8847f 0x52420184170d62 0x17ec2df862b0876 0x2fc201865f0cba) (w 0x1d0205fc93f0e6a 0x153c26384c908d6 0x1ddc12086570046 0x1d2405f84170a6e))) (q (q (w 0xd3c11f86cf0af2 0x7cc1f88a3b06a2 0x1cf430f84f507fa 0x15141ca8109026a) (w 0xe0449f81490e6a 0x269a05fc39d0806 0xd6c27a410986d2 0x28e209ac6ed065a)) (q (w 0x15cc4d441f3817e 0x113405f8448847f 0x8a4064824e8483 0xd464ce8640869f) (w 0xc0a108c0a30421 0x187450687f100fe 0x8f6005823c86b7 0x961f380250801))))) (q (q (q (q (w 0x22121cac5411429 0x255c52c82ef057e 0x7bc42d43978262 0x7be29d856b04ea) (w 0xede1ec89df06b5 0xf3e37683c38806 0x7ba1e9c39f1355 0x14bc27d43fd8ae6)) (q (w 0x44443b44019366 0x1a3c13c81118e92 0x110605583cf147a 0x100429a85790221) (w 0x108439f81310882 0x28343f887350156 0x28f4347893f0c3a 0x1422088c73b079e))) (q (q (w 0x2572200c48906a2 0x22f2220c31b08e2 0x814514819509d6 0x2b405885948887) (w 0xafc15e85928163 0x51c20e8672889b 0x13ee19b8746894b 0x16c38a85050e01)) (q (w 0x119c46b83008a0b 0x61c18181730a2b 0x254228847f08fa 0x5431e447f8a0a) (w 0x15ce28a81730a37 0x14ac0b883e508cd 0xe41298565103a 0x11442b981870902)))) (q (q (q (w 0x11fc28280950446 0x11f21f2c47f09e6 0x15cc0b9830309e6 0x5ce22880950a2a) (w 0x55402d849d0e29 0xcec3a3417382e6 0x11441f281730677 0xf9602d871482e7)) (q (w 0x41223ec8c11229 0x740c940eb81d6 0x170c2ff83110002 0x5ca000c5d90baa) (w 0x2054340401d893e 0x1e3a082c7310ebe 0x5ce3ce87310ab6 0xb1c14d817104a9))) (q (q (w 0x30606088e882e3 0x13940c9c2ad08c5 0x127c0e6885284ab 0x146c01c818704c6) (w 0xf9c213823c839b 0x13944e242c78a52 0xab41638253103a 0x3c0c383e5003a)) (q (w 0x7360e6851b0072 0xf6c1f384170479 0x64c41f839a858f 0xc4624f8451055a) (w 0x49a23fc09512e1 0xddc3c041278406 0xbbc174855103b6 0x11ba0e1c1c31286)))))) (q (q (q (q (q (w 0x10144074377893e 0xdd61ba8439087a 0xf9202dc05b1239 0x11a41f241cf839e) (w 0x2de06280b688d3 0x11fa108c0a50421 0x1064336446f813e 0x117e2c3845e88ff)) (q (w 0x5c20d8c57d0361 0x15c415341718592 0x12062498892854f 0x79216bc32705ad) (w 0x46c09041e58406 0x115e24c84568243 0x6a24ec93d09cd 0x24f40e1401b8a06))) (q (q (w 0x139e40e88cc8387 0x23aa281c0090a35 0xfec2a641ab8356 0x43620e810c87f7) (w 0x9a639d8269136d 0x14162c384230891 0xee43ae80fb08bd 0x141407681f10766)) (q (w 0x200a076c587143e 0x161c076844f01f6 0xe0c48240ed8846 0x12cc50740fb8262) (w 0x280450689b28707 0xee630e857b0ace 0xee419989f11429 0xcce1b0861d0af6)))) (q (q (q (w 0xcfa1dcc57b08fd 0x286c50083b908e6 0xcce1b0861d0666 0x150426a832d07e1) (w 0x90c2b5856d0a42 0x1fc42bd8a01136e 0x1bba199c3330e32 0xccc3cf87331446)) (q (w 0x21ba19fc73304c2 0x98c25343b98932 0x1f1c1528a2e8847 0x1d843f3874e88bf) (w 0x1b1c08789fc88ff 0x1d2c0b1871712c2 0x108c353804d12be 0x1e4419f87b50932))) (q (q (w 0x15ec253c43708fe 0x10dc23f833f040a 0x51c1e6844a8a0b 0x1c5c34186c7079b) (w 0x257c253874b0406 0x13428287c7054a 0x108c353833f0f22 0xa9621b847f0f6a)) (q (w 0xa942bd8a070ddd 0xa94199879e854b 0x112e2bd8946854b 0x117e152843708bd) (w 0x35c363810f088d 0x11fc21186a7038e 0x2a9c15283c9086e 0x117c24b81e50d06))))) (q (q (q (q (w 0x11fc0b184230d4e 0x1b1a253c33f086e 0x11fc19f86e1088e 0x4fc15283c9086e) (w 0x21b40bd8a54888f 0x1b9422385e7116a 0x1a0c25380ab0166 0x125c21186a703ca)) (q (w 0x117c21b847f02c6 0x11341124447867e 0x11744eb84cd0996 0x111c3cf422582c6) (w 0x464112822c888f 0x129437287bd0dee 0x1a0c2bd844b13ea 0x22d431a86a31282))) (q (q (w 0x111c29182330bce 0x125c0b1847f040a 0x1a9c19f84370f86 0x117c15283430846) (w 0x8b62568a00844b 0x89611287b5054a 0xccc1128a6b0291 0xa962a0856a844b)) (q (w 0x101a07ac4b501e9 0x30c029433392ea 0x35c48480dc80a7 0xcfe4f8873a8187) (w 0x10b41af8913035d 0x279a0d7c3a50862 0xd4423043a58afe 0x120c1f384eb0612)))) (q (q (q (w 0xcdc27d81870a4a 0x28c25180930d6a 0x1ac420184c9092e 0xfd21a8c149081a) (w 0x1cec1d4850f100e 0x125c0c5840d06a2 0xd4610281490992 0x1dc4358810d0d9d)) (q (w 0x1a3c2fd85b901d2 0x2cc23e44078b5a 0x51c36787770847 0x19bc2278a09021e) (w 0x192c4c682ab073a 0x27d439d804d080e 0x1cfc2d6857b0d1e 0x100c1e7873d06a2))) (q (q (w 0x5243a184c9092e 0x197c0c64351840a 0x11cc026873d080e 0x15ec50089f50e76) (w 0x5242d6868f040a 0x1ac40958158880f 0xcde19b89a282b3 0x1cec33784a30422)) (q (w 0x1f841ce83a9075a 0xd44203873f02b2 0x8140a484c9092e 0x24fc39a43518e86) (w 0x10340ac435186a2 0x1cfc26480990d62 0x52449f87350b5a 0xd441e7859e82b3))))))) (q (q (q (q (q (q (w 0x25220c6c149031a 0x11840f085db0c02 0x191452c8941131a 0x197c32d85fb0ba2) (w 0x23c41418291031a 0x132424b87450262 0x8140a481590d1e 0x7860878240831b)) (q (w 0x167a120c0d50d1d 0x1cd40c6873f0842 0x244a0c6c351127e 0xeba141c4c909d2) (w 0x2c4120804906e6 0x15ec0f082ed0352 0x175c30182830e7e 0x1cdc3a285db0bba))) (q (q (w 0x1a3c24b84c902ca 0x1cd4102814902b2 0x43c03e4165927e 0x2454031866f007e) (w 0xa440e281ff0982 0x1c440b281bd02be 0x190432d898d073a 0x13bc2fd85b90ba2)) (q (w 0x18dc318863509da 0x14040c684590802 0x1a3c1a884c9092e 0x8140a481590316) (w 0x2632031c93f0e6a 0x1f61d4818b07ea 0x1cfa0afc4210e79 0xd0c03e84b91402)))) (q (q (q (w 0x56449f873500c6 0x524264835108da 0x62c22a8501092e 0x1d24256874100c7) (w 0x4f620e813c80fb 0x56c2f182710735 0x217c0ca8a5f02f6 0x16220b2c04d0c12)) (q (w 0x295a0c6c0b30756 0x1c6c031874107aa 0x21f43a4419589ba 0x22e20caca57032a) (w 0x6540af41a98272 0xfc429280d082bf 0x1a3c04b86b081a3 0x24fc39a81310256))) (q (q (w 0x12720cac15f0e7e 0x7e42fd87d10b82 0x18bc312829102d6 0x132434486c91136) (w 0x121c3a483a910ee 0x240439d8537108e 0x1cfc13088450e82 0x24fc39a814902be)) (q (w 0x65400b818b079e 0x5ae0cd85cc802f 0x8a44238a0b0a35 0x5c130816b0a52) (w 0x5ae0318748802f 0x17320cac343067d 0x1d240318741063a 0x5c38d8335032a))))) (q (q (q (q (w 0x1d0409a816a832b 0x11c418e8021062e 0x6541f883f707be 0x8600b871b0dda) (w 0x4d603181f30e81 0x1ad409a801f06b9 0x1d0406883351296 0x5242a2874900c6)) (q (w 0xcfc01080170e36 0x12cc03e40218686 0x5c38d802100fb 0x22743a440178222) (w 0x24fc39a813104f2 0x86026815f0e7e 0xd1421f83b10c5d 0x1cd40af873f0262))) (q (q (w 0x8601080d1927e 0x4463a484a114ad 0x121c068884f0752 0x1cd439e81310042) (w 0x57c39f8017127e 0x229c0884021809a 0x57c39f80170e7a 0x1d22068c93f0e6a)) (q (w 0x1dd41a284a10886 0xd0c24380d1064a 0x191445a83e70a4a 0x8420180dd0b6a) (w 0x5c39e804d0612 0x1cd40af873f0262 0x18c20940d1927e 0x28c06889ed0e82)))) (q (q (q (w 0x100c20683e70d62 0x5240c583090042 0x13d2010c15f0e7e 0x2fc1c983c109c2) (w 0x1241ae83590cde 0x1842068c07d007e 0x3a2088c3e70412 0x37435885b70bf2)) (q (w 0x15841ae80330422 0x8143a08111017e 0x1cd40c5813100c6 0x57c39f8149127e) (w 0x104c019c0d100fa 0xc24010873b00fa 0x8600b873d0442 0x1d043ba84871145))) (q (q (w 0x524422885511ea 0xd0c01080170e7a 0x1f60af873f0752 0x26343078547147d) (w 0xfd4102849b069a 0x34c0a4807d0e36 0x8449f87350262 0x1f60af873f0752)) (q (w 0x1d0c17f88550e35 0x21dc313860908a6 0x24fc39a813100fa 0xea401080170e7a) (w 0x863a4815f0e7e 0x1d2403185bd0065 0x1cea019c0210e76 0xcc38d80211202)))))) (q (q (q (q (q (w 0x844bf8a568043 0xfba010c0170e7a 0x295a019c12b0526 0x1fe2031c71b08f6) (w 0x1f60958293081a 0x18a05fc0211081 0x14d42bc874902b2 0x1cf405f80210d1e)) (q (w 0x295a010c741002e 0x1cf405f802111a6 0x10344f14017802e 0x6ec43d859c8043) (w 0x2fe1cf843c80c7 0x36a068c3690729 0x186209ac11b0866 0x24120a4c0930196))) (q (q (w 0x22b20acc13110ea 0x146a0afc1c70246 0x23428d416b9332 0x66e049851a832b) (w 0x13cc1bb41bb8146 0x7161428230837b 0x5a0e3c33106a9 0x29c00b41e1813e)) (q (w 0x266c051851a83e7 0xf8443141ff902e 0x191c28d82290172 0x14e062805314a2) (w 0x2e606780c90a35 0xc6018802f04a1 0x1a9a104c0a5002d 0xd941774211813e)))) (q (q (q (w 0x126c4e3890c8443 0x114403084eb0752 0x86c3924241893e 0x13ec19d87830f3a) (w 0x1c2138c49f08a2 0x146c141c49f08a2 0x211408182710523 0x127c22880610abe)) (q (w 0x1ada138c1bd140e 0x16bc25886d507a2 0x17c42f987cf1032 0xa3409889150436) (w 0x10341e886ae8437 0x18ac2d789050d9a 0x8c42f085e90f9e 0x86e146821b0e46))) (q (q (w 0x22fc37183d10479 0x86c398878f009a 0x13ec4e58325039a 0x9c414181030a36) (w 0x7400b884500ea 0x127c22880610abe 0x86e0de8a07121e 0x272c3c88325114d)) (q (w 0x1f1c24f845109f6 0xa42118c733037a 0x8c4138c4510206 0x1842af88450436) (w 0x6f4503849f08a2 0x8c62af82708437 0x6f4503845100c2 0x18241a34291893e))))) (q (q (q (q (w 0xbec16386430612 0xc940e683a90936 0x1427d89cb0d2e 0x1a3410282910016) (w 0x1d4487821b0d4a 0x184275801d108a 0x160de849f08a2 0x4a10dc0750d4d)) (q (w 0x40c2a0890f0622 0x276a081c01d08a2 0x5fa148c54107c6 0x207403181750112) (w 0xc544e2839b09ca 0x243c0a682910026 0x8a400e849f08a2 0x9fc2f7855880c7))) (q (q (w 0x142c324862b0442 0x1648880048113 0x255411483e113b5 0x53624f84510676) (w 0x114427d823113e9 0x12c4359417f893e 0x73445f86d107a2 0x40c13889cb064a)) (q (w 0x1d8450382830abe 0x211438e804d002e 0x34c028817f0ea2 0x127c2288061003a) (w 0x9544924103921e 0x9020e6c87b0a82 0x40c2f3814b0c8a 0x1d44422871d009a)))) (q (q (q (w 0x127c228806102fe 0x1d434841038ebe 0x9c2081c49f0206 0xf644fd84fd039a) (w 0x18408187530676 0xf94002849f08a2 0x97c4694005837a 0x6da002c00500c3)) (q (w 0x744e2839b03a2 0x40c19080b88207 0x11942af814c836f 0x536503849f08a2) (w 0xe1c5008a3b11f1 0x6dc1bb82c3029a 0x536002849f0206 0x46435d81070db1))) (q (q (w 0x17d417780e9021e 0xab43c2849b02ca 0x1a6c102828d02fe 0x1eac39387a90eaa) (w 0x1984487857b0ac6 0x5c030849f00ea 0xc0a00eca07003a 0xe419e831d00c6)) (q (w 0x7412285e30732 0x40c4d788d307ca 0x1eaa00ec49f08a2 0x53400e4061844a) (w 0x1fbc4d84005800a 0x21140de8004803b 0x28c0498014800b 0x694303890c80c7)))))))) (q (q (q (q (q (q (q (w 0x11e24a8047061a 0x40e22b85b5125d 0x223a083c04d0262 0x181c46e85c5005a) (w 0x58c02684970b92 0x53621687d4805b 0x2420b2c59103c5 0xf644cc809d011e)) (q (w 0xa1c0fb8780811f 0x226c18583270532 0x210c5378873029a 0xea424b840d024a) (w 0x1aca0a6c4c9009a 0x69614b817f8132 0x164438e86910e72 0x97c34841b78a6a))) (q (q (w 0x107c0db81bd84c6 0x6de42a8a6b002e 0x23405b88e90029 0x1a72046c2230136) (w 0x6de00281b70b5a 0xcda0e6c3d70cbd 0x128c50041e38792 0x149c29788e48443)) (q (w 0x19ec44b825100f2 0x6a4173804b0576 0x540c381390292 0x26643ca41498126) (w 0x16cc06a80ab0166 0x1b6c08c89150bea 0x541bf83890292 0x81411b89df0646)))) (q (q (q (w 0x1e1c026841d0126 0x108a0a4c28d0442 0x43436d41878232 0x5241ec8795030e) (w 0xa341108787009a 0x1d5a0a4c41f0e52 0x5920d4c149043a 0x128c0f1416584be)) (q (w 0xa42e2804d0ea2 0x1a8c33880a3002a 0x1ce414284850b92 0x58c24b84c908da) (w 0x524049875b0352 0x8740028855036e 0x5410e871c802b 0x6dc42a80050292))) (q (q (w 0xce439440158412 0x3a2014c6af052e 0x5943ab8205107a 0x5c14b87390f0e) (w 0x27740b286b28293 0x5c0a486bd0d6e 0x1af44ee86b28293 0xa5c102807a82cb)) (q (w 0x6a439c87568353 0x52410e8165052e 0x6dc42a80050052 0x565358017002a) (w 0x297a014c47304f9 0x1e0c55282050b92 0x231c3ca869910d6 0x121c00b80290e4a))))) (q (q (q (q (w 0x26d413e80df12be 0x89447b8a9b0b0e 0x5642a8005002a 0x23dc02880290f39) (w 0x10dc1318a7a8053 0x1b1408686e28293 0x2804239871702e6 0x1cc4026821d0ebe)) (q (w 0x52435285b10f1e 0x1c3c3d980170442 0x89410e875f051a 0x1cc43d980170052) (w 0x2154002801514d6 0xa604f86a4802b 0xb3447184750ad9 0x88c12d857d124e))) (q (q (w 0x16e446c878e8293 0xa4c2a6865f10ae 0x29e405286c5081a 0x1ea40a4875f0262) (w 0x11dc12d82230f8e 0x1cc43d483e502ee 0xb2446a40298052 0x59642b80de8293)) (q (w 0x5ec2fc85490495 0x29e446c83570b6e 0x1ecc09888570f1e 0x24fc3af41738f8e) (w 0x5c3d481730353 0x59439880150052 0xdd20b9c00510aa 0x255c17781fb03ea)))) (q (q (q (w 0x1c3c2f98625036f 0x10cc08f88570f1e 0x1d7c146819f0dc6 0x1ecc0b986a5127e) (w 0x1cc43df877b0f52 0x1f1c00a8029002e 0x5ce002885502ca 0x6de219811f036d)) (q (w 0x1b8c24682770d49 0x17cc0998681036e 0x17a440c85b70c56 0x1dec3af828d045e) (w 0x4ce3e387310f7e 0x78e2198a750dc5 0x18bc3e2860d06e9 0x16c42dc81d91032))) (q (q (w 0x2cc46c8357030a 0x1dec53a86e30236 0x1340f181630f7e 0x291c35241d98e62) (w 0x1e3c16c813303b2 0x1cc43d9816310ae 0x5cc29181650f8e 0x5401480170f52)) (q (w 0x1532099c00510aa 0x5c448865f051a 0x1400a88550052 0x5ae05c816a82e7) (w 0x5ca047c0c5011d 0x1bd40b589df0806 0x4cc3ce85290452 0x540148017051a)))))) (q (q (q (q (q (w 0x143d988550e62 0x2ac42c88d882e7 0x230c2d889830d4a 0x14dc1ec870f0142) (w 0x1d7c3e3828d0f52 0x1e743d981730e62 0xa400b87c70266 0x1d7c0028855002a)) (q (w 0x28442b878e8143 0x23e1f2808e8143 0x10a404989df02d5 0x13438b86c502e7) (w 0x1e3c1ec808f0d4a 0x1ecc3af80a110ae 0x5401480170e62 0x4cc3ce800510aa))) (q (q (w 0x5ac11488c28143 0x264c05041338172 0xfcc2d885ec8143 0x10a43e3828d0e1e) (w 0x1e3c02687170d8a 0x4c43d989df12c6 0x1b120ecc3d90ebe 0x1e3c02680930e2e)) (q (w 0x76405c816b05ca 0x7663af87b307b2 0x78e026870f0b2d 0x1b8c049803d0a35) (w 0x17cc2d881050ee2 0x1c5c362870f0ebe 0x4163af828d0e62 0x1b12110c28d0e1d)))) (q (q (q (w 0x1b8c418803d0336 0xbbc2d481fb0f96 0x165434082210be6 0x41402280410092) (w 0x78c3c781631556 0x1cc43af8131051a 0x1382082c77b0f7e 0xf044d0843f0806)) (q (w 0x1a04312832f073a 0x124110835906ba 0x78c3c784a3007e 0x1b1201fc131051a) (w 0xc6c01f87170146 0x1cc40f1878f020a 0x1f1c14687a90262 0x7643ce80510ebe))) (q (q (w 0x284131825f0d4a 0x1ea43988029002e 0x5442a80050f66 0xfe1f5847c8053) (w 0x134453862b087a 0x1e1c3ca85f90752 0x4c44ee828d122a 0xfac314843c8093)) (q (w 0x1344538457030a 0x1e7c3c881630752 0x12409882050f6a 0x21ac02681b28093) (w 0x5c02480510f06 0xa14242802c8093 0x1d84016c7390992 0x1d4446380510143))))) (q (q (q (q (w 0x11b402487570eb6 0x97c131802910aa 0x1416c825b002e 0x277402886a6820b) (w 0x66e34e81bd0d32 0x98c0148005020a 0x6ba082c25b002e 0x18bc2cd850f153e)) (q (w 0x16d42dc87d10c8a 0x6ba0ecc1310b62 0x4c406b84c511a2 0x1bf2023c047051a) (w 0x11c2d881d91032 0x14439980478992 0x1c8c39284950752 0x1c7c394868d0e3a))) (q (q (w 0x215400281050e5a 0x5c12f82630052 0x166c550410584b6 0x17cc32f81af05de) (w 0x17a440c88910c56 0x1324525828d0262 0x1c7439280510e66 0x1cb438f87290d1a)) (q (w 0x98c0148855000a 0x76612d801704be 0x1d9c4ee80510efd 0x1b920f1c0170ede) (w 0xcdc01e839d0242 0x79437b868300c6 0x1ed40b184971072 0x5c02881310946)))) (q (q (q (w 0x6ba0f2c25b04c6 0x16cc31581af8186 0x1ebc48a85f50bf2 0x5c0f289dd051a) (w 0x98c12d81e30262 0x22d4397886c83c7 0x2a4417682330bce 0xa241408087040a)) (q (w 0x6cc02081311072 0x78c4358795092e 0xa442a800508da 0x764082825b002e) (w 0x1b4401e80628083 0x16c431281af0236 0x1d343ad8105154a 0x19c439c82970d66))) (q (q (w 0x125c3b084c910c2 0x98c46380510052 0x5c002875702c6 0x10412f81d904b6) (w 0xa400281d90336 0xf612d801704c6 0xbb4436802b032d 0x58c2f985c9122a)) (q (w 0x1a12015c205092e 0x5ca020c63f0dbe 0x1a9c020810587b2 0x1a3434e81bd13ba) (w 0x98c0148855000a 0x10601e825b002e 0x1c72015caa50055 0x1ea0b9c8b303be))))))) (q (q (q (q (q (q (w 0xac35e87870516 0xae1f48087040a 0x277c1f3899f0fb9 0x5cc01589fb0716) (w 0x414459857113ea 0x2154002846d07b2 0x96c00b825f0052 0x1aba015c041007a)) (q (w 0x110404987230066 0xf944ef83e702d6 0x258c391416b87b2 0x263c32e862b10ee) (w 0x4c4264816b0806 0x5ae394871d0e66 0x5ce3c389dd0f21 0x13407d890714dd))) (q (q (w 0x1d4207dc13102e6 0x21c07d87570142 0x258c16c83c307d2 0x5ac1f2846d07b2) (w 0x5c01e80410056 0x2154014825f04b6 0x1340f4402b800a 0x1aba020c3a9007b)) (q (w 0x215c3918033014a 0x1c740b58017010f 0x28cc4c987330e52 0x284047868c8143) (w 0xac0148855000a 0x27744c986908143 0x3ee34e846f002e 0x33c07d8a330d4d)))) (q (q (q (w 0xa400287f1018a 0x14ca07dc0a10056 0xb341268251048e 0x11dc00b416b8afa) (w 0x4c41028184832f 0x46c01e4185809a 0x2ac0b18185125a 0x5ca0c2c3a9092e)) (q (w 0xf20cdc7511466 0xea40c287570262 0xa405380170336 0xb643f880b901f6) (w 0x284002802b10ae 0x17ac0a4829a807b 0x264c01e40a18446 0x2cc09a403d8056))) (q (q (w 0x18bc1bd80008173 0x16e421688b50296 0x25bc06d82d70b6a 0xa72000c04d11b2) (w 0x409781250afa 0x1ebc3b7802b08da 0x1e5401483a90172 0x5aa000c005007a)) (q (w 0x1d5c3c380010156 0xf406980490056 0x215401482d90456 0x1f344a94001800a) (w 0x58c236802d0d86 0x362016c0290752 0x402681631192 0x179c45a88dc81b3))))) (q (q (q (q (w 0xb2c12886f302f6 0x14405c87610dca 0x2ac02680d30456 0x36c0b5875281b7) (w 0xea401580d90156 0x34c0248001005a 0x2154014822b007a 0x832016c00505b2)) (q (w 0x19d435b81450afa 0x132439c8861052e 0x1d443c180510f22 0x1240008163005a) (w 0xa442a83e501a6 0xb64115803d0056 0x37c0b94001800a 0xb63c1893f0ea2))) (q (q (w 0x1263a989dd0f3d 0x1a9c04c82f10d8d 0xac40cf40d993ba 0x141c36884eb05be) (w 0x1c843448641022a 0x5fc26483a9081a 0x3643488761034a 0xb416c81631466)) (q (w 0x1442a802b007a 0x1af206cc0010052 0x37c3da807d0132 0x1a743ab8795040a) (w 0x401683a901b2 0xa40028855007a 0x60158857127e 0x1aba016c1650e49)))) (q (q (q (w 0x24fc38e80330132 0xea424a804681b3 0x11c4c9871c808f 0x215c39180d90d1a) (w 0x1ccc392871f0e5a 0xa4015803d005a 0x215400280010e52 0x1abc11d82a08003)) (q (w 0x284399871d0066 0x65439180df0bd6 0x88c1f288570182 0x21c399402d8e52) (w 0x1c8a023c72902ee 0x1b3409083a910ae 0x1c7405089cf0596 0x1c94016868d008e))) (q (q (w 0x1f2016c22307ca 0x1af4023c2050752 0x5f2043c7570f0e 0x41c35b40a1881a) (w 0x1a1206cc4c90142 0x36606c86970066 0x1d443ad814d0d65 0x21c06c86910e9a)) (q (w 0x24fc42b80a5013e 0x1340814087805a 0x1d8442b81310f22 0xb404387b50422) (w 0x21e1f28177127e 0x21c23b808d0d31 0xf40008017005a 0xa442a80050056)))))) (q (q (q (q (q (w 0x30404d81948003 0x29435d402b8446 0x297c2e487db0526 0x1aea016c205092e) (w 0x222c13f82a100f6 0xac34d802d02b6 0x88c11d87a107ca 0x1d5410a8727040a)) (q (w 0x5943d5402b927e 0x4ca015c7930056 0xac1ec8537014e 0x27742be87548057) (w 0x28b43c980df00c2 0xac00b8727011e 0x215401488570f42 0xb60008015000a))) (q (q (w 0x277401ec93f0ea9 0xac00b872700f7 0x43d0802910aa 0x2a1a043c015000a) (w 0x1f9c35d808d8516 0x1443c98535020a 0xb434d80870f56 0x1e84014802b002e)) (q (w 0x540008727000a 0x130c00b402b90aa 0x41435d402d840a 0x1d5434d8123010f) (w 0x96c028879304be 0xa2c043408f84c6 0x1443c9808f005a 0x5c3aa89dd0f56)))) (q (q (q (w 0xac131825b04be 0xa400087a10e4e 0x60028855002a 0x1602c813b0179) (w 0x56146870f0b61 0x2014c8190f89 0x9cc3c0400192fe 0xb614b88d08057)) (q (w 0x1ae2028c57103dd 0x289c39940598852 0x1efc05086c0810f 0x1c72047c4bb0f86) (w 0x3c2814087810e 0x1bfc0f7409f8026 0x109404f40a18b0e 0xef404f40a7882a))) (q (q (w 0xa3400e822e817b 0x15ac26a856c803b 0x99c00b40c18af6 0x36e244897281b3) (w 0x1c9a07dc1230cc9 0x105401241039402 0x14b439240258a7a 0x1c9400081b4820b)) (q (w 0x4be1328016820f 0x274a068c00101a1 0x216a099c0a7055a 0x5a09ac3f10732) (w 0xfec0e141459216 0x53637483fc8293 0xf644b388170c2d 0xf9c017895a82cb))))) (q (q (q (q (w 0x2604414831302ca 0x59632a83d91246 0x1514043828d0411 0x28bc4d340878e3a) (w 0x5ae1b080010af2 0x269a0b9ca0d0ed9 0x20c435741778002 0x5dc18989d3084e)) (q (w 0xaec0c8417b86c2 0x5f649f871d05d2 0x21dc391833502c9 0x10340be85f90c56) (w 0x5c05289c90d5e 0x5cc346813102f6 0x1ccc0b58731010e 0x1cac082893f0e3a))) (q (q (w 0x10c06e40a58002 0x2fe21880be8087 0xaa0b5c28d1035 0x76c21684310382) (w 0xbbc49586d301e2 0x17cc31285a505d2 0xa3420688cf0b42 0x10fc1bc80f28057)) (q (w 0x233c2d086250b4a 0x1abc206812b0056 0x1c7c40480870132 0x24fc38e87330e5a) (w 0xac0b987248057 0xafc08081828057 0x255c17780f10402 0x18942d287310b52)))) (q (q (q (w 0x233c2d089f10be6 0x157420183f9134e 0x28c4ef86af0856 0x33c4e48617002e) (w 0x4396871f00fe 0xf6438e8131086e 0x2484366893f010e 0x1ccc01580a50d1a)) (q (w 0x5a015c3d907e6 0xac083407f915e 0xe9c26788728057 0x2962028864810f) (w 0xa92079c57913d5 0x5b400b410785be 0x5ce12d801682db 0x5a054c22b0151))) (q (q (w 0x26c00b4095812a 0x5ee11c80168137 0x5a0bec223002d 0x8ac0ba416f82de) (w 0x5e6115817882eb 0x5a0bfc88b002d 0x8ac4f641838322 0x64612b8016830b)) (q (w 0x5a0cac22b0695 0x257c00b419b854e 0x6961158656833f 0x5a0d9ca6b002d) (w 0x8ac11e417182e2 0x4461158110836b 0x5a0e1c663002d 0x3dc00b41d98422))))))))) (q (q (q (q (q (q (q (q (w 0x32c063864c802f 0x76e17188c681ef 0x77e20b8427013d 0x2f20f1c83d1229) (w 0x102404340bd8766 0x12fc1d2851a810f 0x7964a583d91232 0x103c1ec8923013d)) (q (w 0x27e1c181e50832 0x118a0f2c1390e19 0x7a618a84db0956 0xa3414580590f3d) (w 0x78c4f8879c80b3 0xc64088872500b2 0x16441c4111895a 0x26c41be84d683df))) (q (q (w 0xbca0fdc28d0a9a 0xd72106c581041e 0x1932107c4ab1322 0x4ec0278989013a) (w 0x202c3c1404f80ae 0x255c28b405784de 0x1b5c095843b085e 0x19dc04c804f0d72)) (q (w 0x116c155850702ce 0x17ec31986450c56 0x197c32c865b0cba 0x1d9c4b9854f0616) (w 0x1324146848b04de 0x1d4c07a879d0752 0x1e4c02b88450f2a 0x13e00087970b5a)))) (q (q (q (w 0x103402bc0990d71 0x13e2d68793009e 0x13e02781510f3d 0x26c00b80b71021) (w 0x15f4137804f02fa 0x264a00bc26f0a6a 0x28bc3c1404f83b6 0x124458879c8137)) (q (w 0x293417187250f2a 0x1f402b4049802e 0x1e0c3ce83a9040a 0x1241318a4f1386) (w 0x16b43c98a4d0f3e 0x5e0f080170e4a 0x5c024c04f0ea5 0x15e02c8752802f))) (q (q (w 0x233a04ec1f71491 0x13640c940b7852e 0x159a07ac42b1546 0x93a09dc5130a32) (w 0x4ec20881a10332 0x2a402f81a50106 0xed407a83ff003e 0xd541c083c70796)) (q (w 0x12ac527831906b2 0x11ac28c85308107 0xc6400f802306ba 0x8e0d3835b0956) (w 0x157426c85850a39 0xd041a983990706 0x20c011800114fa 0x293c0da84ab0632))))) (q (q (q (q (w 0xf7403880a88047 0xc6401183e70a4a 0x3a011c4ab149e 0xc140f480551432) (w 0x24c29283db030a 0xc640d383e70146 0x71a02ac0230956 0x2012038c00f076a)) (q (w 0xf2c28c805f0342 0xd641aa885108c6 0x69c0498303060e 0x109c20b8071149e) (w 0xc64255802300aa 0x17c00f820e80bf 0xc640118055082e 0x3d2011c209003f))) (q (q (w 0xc141aa83e7078e 0x69c181836306ce 0xc6400f80950956 0xefc4a840238046) (w 0x7cc18c802300e2 0x11aa011c4ab003e 0x14c429b851902f6 0x7cc011836d12a2)) (q (w 0x12ac00f8095034e 0x1c4c1ac401f8632 0xe601c803a8047 0x146a01dc28d03c5) (w 0x7e00f81f3012a 0x111202ac1730335 0x15fc4f5405f8afe 0x53426f838a80e3)))) (q (q (q (w 0x96012832c8107 0x1ffc3748165066a 0x4ce09a813281eb 0x15c408486610972) (w 0x20e1ec80010106 0x20e04183d901e9 0x26dc3f882430181 0xac393809f0206)) (q (w 0x439581050106 0x20e05e84448057 0x28c429884a901bd 0xe8428340bd8b0a) (w 0xe4414681488183 0x3f4068808281eb 0x7c2041c13d0af6 0x82434240d18002))) (q (q (w 0x90c3ec83f281fb 0x13fa081c57b136e 0x26dc08182430586 0x1e3413e41038002) (w 0x1bfc27c41058dfe 0x1343ca87170d72 0x12a40cb84b30f06 0x4143c980170d32)) (q (w 0x1c5c35c84290fd6 0x65c2598783009a 0x12a43ca81050f26 0x14e2082c0170d32) (w 0x4143bc413b808a 0x414425802a820b 0x9fc41c41058092 0x4443ca81ef0fd6)))))) (q (q (q (q (q (w 0xac082879d0f06 0x1f92088c9310ea6 0x22405d84c70806 0x4441d4870909d6) (w 0x81400087970922 0x4c4082879d0056 0x24c43a980170d32 0x28cc0b985710a76)) (q (w 0x28620d80a08113 0xbdc044c0890f26 0x16443a40bb8ae2 0x5c34c8793120a) (w 0xb7413a80a10806 0x1bfc36b811913e6 0x4143ce80170d32 0x2ec3c185710a76))) (q (q (w 0x106c13a405983a6 0x27cc2b886ff05c2 0x562050c53b00b2 0x100c050879300ae) (w 0x1644f982e104ea 0x5c34c86ff05c6 0x15c429d81050f3a 0x15e0e980bb0f06)) (q (w 0x15e02b89310ea5 0x15c402b80d90a69 0x31c3eb40578112 0x1660c1807f0a36) (w 0xaa03fc16f0055 0x6e417c4089940a 0x1df42aa40a18afa 0x36628880d08177)))) (q (q (q (w 0x41614b840d0a9d 0x92088c25d0121 0x9619a83d9142e 0x4f6206812510cd) (w 0x1a7c066852d0d31 0x64431c82528293 0x43c0be82df0292 0x1a1c08980fc8293)) (q (w 0xd207ec1e10292 0xb7c085819100de 0x5f407d86a90cfe 0x3f40918119021e) (w 0x25ac3c940358412 0x33429686b880df 0xd410486bf0d52 0x407e81190246))) (q (q (w 0x1b6408c869a806b 0x47c35440fb90b2 0x2a3434d40fd8256 0x168c28d410b8c7e) (w 0x72c20c805e8227 0x146c04f81130646 0x44e42580de80bf 0x73c015850d0901)) (q (w 0x54c02e81b3108e 0x44c31683090de2 0xc0418f86190a36 0x17c32683130c36) (w 0x172c0a085828227 0x44c17186230f82 0x55c0d6838506fe 0x44e02f830102aa))))) (q (q (q (q (w 0x44c19189f10a35 0x1154296805a8227 0x17c32683010226 0x17e423851a80b7) (w 0x224437881530469 0x11740b186370ffa 0x146c02f802b032e 0x186402d86950612)) (q (w 0x228418080010ca2 0x17202dc64d0602 0x193402d868b0222 0x429f405b8602) (w 0x193202dc05b00bb 0x174c02d405f80ba 0x28c406f405b8a36 0x16c234851b0c9a))) (q (q (w 0x146a06fc62d04b2 0x37e06f862d1096 0x242088c1970055 0xbf405e409181be) (w 0x18b428d80910c9a 0xdb429680d08123 0x2f606f836306ce 0x4441f384290151)) (q (w 0x161429884a9096a 0x37c18280910ca6 0x16c04086950a36 0x20605e864d0c5a) (w 0x3da048c00114e1 0x4fc1a440bd819a 0x37e168820c81a3 0x13c207bc827044d)))) (q (q (q (w 0x12ec1b54111897a 0x276248809c8227 0x1fa208cc1470891 0x133c00d411f84da) (w 0x4fe41387688037 0xaa0a0c4b50055 0x5b401541478426 0x536105802a8293)) (q (w 0xaa0a8c2190055 0x12dc0154153895e 0x55e130802a82ab 0xaa0acc26b0055) (w 0x6040154165833a 0xae0d1802a82cf 0x5d20b6c18b0311 0x62c0bc416f8316))) (q (q (w 0x5e60c5821e82eb 0x146a0c0c18b0971 0x1fc23341858952 0x163c00e862080ff) (w 0x1fc29880810a36 0x119c0ad8463098e 0x760c2805b060e 0x740b7817b0a6d)) (q (w 0xc1c231846703a2 0x5ba00ec18500b6 0x1fe231846703a2 0x298a0bdca4f0ea1) (w 0x151402d82631406 0x22041b68363060a 0x616040851b01a6 0x9e20c4c4a900fd))))))) (q (q (q (q (q (q (w 0x62e28d81418282 0x18820c8c2790a35 0x186c02682b70ffa 0x18640b181910966) (w 0x8dc34a818b0312 0x16c28d80810152 0xf640c28653060e 0x1a5202fc05f00b7)) (q (w 0x146c0b98a03032e 0x17402f81850ca6 0x1d6200ec01d0316 0x176000869f148e) (w 0x11aa02fc3a30545 0x302040c4db063e 0x22c00e40a989da 0x59c06782508117))) (q (q (w 0x384411808a8183 0x5b2045c647018a 0x33e1a7824d05ba 0xd6a070c1591325) (w 0x62638181858146 0x25aa0c5c12f1325 0xf6409941918002 0x64e0aa80748267)) (q (w 0x666149812311e1 0x720cdc3250c39 0x14da0ceca7f1336 0x6860ab815582aa) (w 0x33a0d1c52500fd 0x72064c2290192 0x1fd43f9822902ce 0x69e14f8234819f)))) (q (q (q (w 0x12b418c81a307cd 0x3dc01b816c8347 0x54448f821709ce 0xde16682f301be) (w 0x28da013c02702dd 0x15b41cc80df9416 0x7207bc3d90c3a 0x26009800f0012)) (q (w 0xd7a007c1910f25 0xa9400440139542 0x3da038c57f00e2 0x724015415185a6) (w 0x7b40b6402b8492 0x14a401c856f04a6 0xe606289bb07ee 0x18720b7c2850a99))) (q (q (w 0x72012c3e5004a 0x1e0088007001a 0x1c05180931025 0x461468542801b) (w 0x3f435981150da1 0x45600383fc81fb 0x6462018007076d 0x1fc2028c00700a1)) (q (w 0x2b402141a5834a 0x18ac1e9861512da 0x16a42fa85f90b66 0x6a021c131051a) (w 0x1f2c19480a90bfa 0x191417782010026 0x189c31485fb0c12 0x10c21e82bd0c5e))))) (q (q (q (q (w 0x6e24783a9051a 0x4c26885a7072d 0x10c21a82bf057a 0x4e24783a90036) (w 0x37200dc1530a65 0x26434f404382d6 0x98c04540998d7e 0x9c231408b818a)) (q (w 0x9e4dc851f1422 0x2a61ec89df0349 0x161425484d9004d 0x2b607687a2804f) (w 0x2e000800b0191 0x3261dd83c50011 0x452076c4e90ad1 0x3d421f41158852))) (q (q (w 0x1f442fc862f0872 0x3d62d885b70b72 0xb120b5c83506dd 0x1c44141a5800e) (w 0x6d600382a8835b 0x79a0dcc0071039 0x1c16a41c7800e 0x15600380548393)) (q (w 0x16ea0b8c00702e1 0x1c05041cb800e 0xde00380368143 0x6720c2c0070309) (w 0x1c015419d800e 0x2ec09a80a6800f 0x1f7c29080388057 0x69417a403985be)))) (q (q (q (w 0x10ec21784d0814f 0xeb44de805f013a 0x276248811d040e 0x6b409b8147014d) (w 0x5642be801a814f 0x2ee0a985308037 0xae29d83d90055 0x22ca05dc5710176)) (q (w 0x55c044411d830a 0x191426980ec8113 0xa1414a86310fa2 0x21dc34486250c52) (w 0x1d5c08e84c90752 0x1d343ac87610f92 0x24ec30540ed8002 0x38407681310752))) (q (q (w 0x3b605d81910112 0x1d7c09880f512b1 0x3b43bd87c701c2 0x42a076c1910176) (w 0x263a09ac437030a 0x13240708691039a 0x2ec35380890d3a 0x3b60c880ed0d4a)) (q (w 0x16d40a5819b111d 0x4ce2b88132826f 0x19820a3c0010212 0x52e00081470302) (w 0x13409b89370fe1 0x37407a81a8826f 0x54207ac77b009a 0x4c4371875f0afa)))))) (q (q (q (q (q (w 0x1f1a0a8c0010236 0x52c09b815101ea 0x1a4407d803a81eb 0x1fc4352893f019a) (w 0x3d40a586a7086e 0x10aa066c19101da 0x18140dd830f06e2 0x7e42ee81570182)) (q (w 0x16a417781c50576 0x197c4e985fb1122 0xb6c2a7830902d2 0x2243c3888901b6) (w 0x1d44098828d055e 0x1e2c34b843701c2 0x1e3c00081090f12 0x3340c880bb0f22))) (q (q (w 0x752060c14b0177 0x24fc3a88131051a 0x3043c8878f0d2e 0x2ee0c880cd0176) (w 0x4242b881330055 0x15740bb40c18002 0x26da054c1890152 0x30405480cd82ae)) (q (w 0x40c07b40c18176 0x52c05440db8af6 0x36a054c0bb0182 0x2a651e80a90002) (w 0x1a0c36381430115 0x2ee0d080a88117 0x77c0dd861f12a1 0x36e12f87608183)))) (q (q (q (w 0x3863da89310ead 0x28e418c84ad0181 0x3b610e87588183 0x1a6a07ac0010f46) (w 0x2c454a40f7813e 0x1ee43c080650b2a 0x145a032c1f703fa 0x131c2878509074e)) (q (w 0x12440ad815d08d6 0x38c03288370163 0x1b4c07880e501ce 0x189432085a500be) (w 0x1b4405b85a10b62 0x30449086b30022 0x1d34256811d0632 0x2443f4857d0eb6))) (q (q (w 0x18a02fc1a904f6 0x1ce41ec80111232 0x17c49f87570ec2 0x1a9a02fc1a9004a) (w 0x24fc3484065804a 0x3ee04f803c81c7 0x2c202fc0e300be 0x3c411a80e501ce)) (q (w 0x17dc16788190c8a 0x1b9408f82050be6 0x1ef43e3877f0d8e 0x2532058c6f70002) (w 0x35421d85ab008a 0x49c07f8101089a 0x15dc36980f1051e 0x16dc2d2862b0be6))))) (q (q (q (q (w 0x168446786c50dc6 0x248437b80b103c6 0x15c425683190182 0x17c098827b0b16) (w 0x23403186c6808b 0x5aa031c7c70f6a 0x7fa046c28d02c6 0x1ecc04686c5001a)) (q (w 0x9448c80630076 0x17c022813107b2 0x1ea403d87a0801b 0x3040854045813e) (w 0x1ea4030828d03c6 0x17c13d822d0ae2 0x1140304063801a 0x36031800d004a))) (q (q (w 0x86c146813503c5 0x1a9413d8571095a 0x192022c05f001a 0x1a94022869d13ba) (w 0x3407b805f001a 0x3605481910176 0x116523834302f5 0x291c3f4802b0ec1)) (q (w 0x2740a186708057 0x19040b7854f0022 0x34c0a787210c4a 0x196c26481630922) (w 0x1b443aa80850c6a 0x98c01c8053136e 0x17402287570056 0x291c06980010352)))) (q (q (q (w 0x293c00640118326 0x943de402b8152 0x43dd87ad13ba 0x14a40eb813e8073) (w 0x5e42718919098e 0x50c1d6817500b6 0x1bdc045809701f2 0x58c41c827f0516)) (q (w 0x28cc087803b0f6a 0x31413180530016 0x64c0088039148e 0x1162d687a08073) (w 0x1144ee8a4d00c1 0xe600881930072 0x98c51989f90f8d 0x1ecc0c981630022))) (q (q (w 0x2a4006802b0072 0x1fec554400d8322 0x14d42a989ea8023 0x41ec80df0af2) (w 0x1c5c35f402b801a 0xaa01cc7ad015a 0xe3a006c00d13e2 0x61a015c06b09ca)) (q (w 0x2cc27b4045809a 0xb7c0f2807080a7 0x4c4021405b8afe 0x29c0a681b48087) (w 0x7d4089405f835a 0xbbc37a860d0a96 0x17ec44887d112ae 0x18e146862f0c4a)))))))) (q (q (q (q (q (q (w 0x18ec37a860d03f5 0x17cc2ef88190fa2 0x102403181b7017e 0xa3421980a510ca) (w 0x19633c83b880c7 0x3a035c52d0f75 0xea409e4071801a 0x24e436e407b852e)) (q (w 0x15c00081950242 0xea42968571001a 0x4035800d00ae 0x1b9a045c00d00ae) (w 0x22c4cb408d8002 0x28b400680570002 0x22e006800f0ae2 0x5c34c807b0f3d))) (q (q (w 0x21da03dc00d0f3a 0x43de840d005a 0x14b43fd402d8a5a 0x1aa016c001005a) (w 0x1ec01680978002 0x29040a9402d8116 0x10fc3d6862f00ea 0xa5c206812b0066)) (q (w 0x34c00087bd00ba 0x1ec016852d0752 0x403d806b0116 0x23435c402d8116) (w 0xb43754033801a 0x265a016c001001a 0x343c1807b8002 0x682016c071005a)))) (q (q (q (w 0x49414b804903c6 0x5c02b86990f3e 0x22e016800d0f3a 0x1d82046c1610275) (w 0x1d5a04ec6a7148e 0x1ed2053c69d148e 0xcca054c6a7149e 0x2d405784c50b2a)) (q (w 0x14b402e40ad8816 0x1a7c52787ac815f 0x1d8406d89928163 0x3840298944816b) (w 0x6843f4874f04f6 0x28ac05640b5816a 0x8d406e818f122e 0x20642d986450c56))) (q (q (w 0x17cc2fa85f70bf2 0x234102891508f2 0x14c40f40ad8516 0x1f1c44f827b0f66) (w 0x405a80ad0342 0x28cc04e40538342 0x28b43fb40b5837a 0xd0c05485710cc2)) (q (w 0xbc444f8a8e8153 0x68402980b50152 0x1a44002867080a7 0x274498800581fa) (w 0x14c092812b0252 0x552029c08b005a 0x1d6c0d7409d8fc6 0x35c05581b10e9a))))) (q (q (q (q (w 0x68405b85b10c4a 0x2b40d040a98352 0x70400c843100ce 0x10e401086d300e6) (w 0x18942d280e901ba 0x2dc2d085f30b62 0xa5c1a180010152 0x17940824019881a)) (q (w 0x20ec05384c9010a 0x6a402e81bd013a 0x14b405840218032 0x1ac00081a113ba) (w 0xb400080190042 0x28200cc0530116 0x4a40de8005059a 0x6408781250256))) (q (q (w 0x340078033005a 0x6610e8752800b 0x44624021801a 0x14010821d005b) (w 0x5e00b86988043 0x14b43ce40538a5a 0x55c29a405d8f76 0x48c145857b03c6)) (q (w 0x3404b879c80cf 0x34033805c80d7 0x8601080050002 0x14b400085ad0d3d) (w 0x84002800d002e 0x15c3cf40058066 0x1ef421480508043 0x84002852d0002)))) (q (q (q (w 0x43774033801a 0x28c0d140518042 0x3bc000809880af 0x1ce296800500cf) (w 0x238c0da816505e5 0x20cc2b6852311da 0x142be8533059a 0x216006875303b6)) (q (w 0x143c0ee81bf0221 0x18a43e886450b36 0x10f444c82d70c4a 0x2cc219811b0752) (w 0x1b7424387890992 0x17c29981550f5a 0x1d6404881590036 0xcc29680010f46))) (q (q (w 0x33a00dc085000a 0x55c36b80a3017a 0x216006800500bf 0x1d9c042842f0025) (w 0x1f4c00087970f32 0xcc146800d0f06 0x17a042c01b0262 0x1f4c04280a50026)) (q (w 0x1d9c3cc87970f06 0xcc14680050002 0x4e006801b0262 0x1b740ab80a3019d) (w 0x446f80ab0166 0xa340988013000a 0x4c29680330036 0x4006806f0342)))))) (q (q (q (q (w 0x4e000800d00ba 0xea00dc00d009d 0x3400d87530262 0x97c0e3401b8066) (w 0xea405c86dd0122 0x1e2400280010eb2 0xfc1c6403b8002 0xec1468131114e)) (q (w 0xcc0008789009a 0xd7c2d980c28077 0x4c448a80870bea 0x14b401d403f851a) (w 0x1d6201dc0130036 0xfc027c001127e 0x1edc3b9842d0862 0x100c02b403f8002))) (q (q (w 0x8144ee879b0f5a 0xfc027828d0262 0x6c01d852d0002 0x1c40098033000a) (w 0x14b4033401380d6 0x4c03980168037 0xee0668013801a 0x63201fc00101d9)) (q (w 0x4643688671022e 0xcac10e857b021a 0xfe01f841d009a 0x6401f821d0ea1) (w 0x1e9c0098005001a 0x4b200cc0010076 0x15ec08c8677107a 0x4c002841d001a)))) (q (q (q (w 0xfe0198019051a 0x1e40e4852f0061 0x113c034802b00fe 0x32400482ad0a4a) (w 0x34403680eb01b2 0x4e4065804b0cfa 0x28c022801d0dba 0x24c20e87890f5a)) (q (w 0xa340008013000a 0xec019801913ba 0x6601f852d007e 0x3400c801b002d) (w 0x140098083000a 0x16000800d00ba 0x3402440138282 0x1e0c0268042802f))) (q (q (w 0x4c0028579145e 0x660068021002e 0x19410183cd0ced 0x142c68021051a) (w 0x7ac35c401b801a 0x1e540b1804d0036 0x163400b85310952 0x3400280190f26)) (w 0x1e4c2c6809b0026 0x5e00680050032 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,231),(1,49183545467200383874201322732220628996),(2,1966133),(3,57733181584610906826932264),(4,14631420108),(5,118209849221161),(6,1761333),(7,15034138720),(8,38218469311079104284405557556465180697),(9,434216),(10,10367633174907889033257),(11,5771796505),(14,9798992004),(15,125907571359796),(17,8560257634635324358791),(18,139104328802505),(19,76473450452714095794102313),(20,1878069768050090020),(22,12885614656),(26,4362502177),(27,9445818459706277462200),(28,42041500885438293429381609814940131336),(30,15033172032),(32,532348372884477288111176679449),(35,37783101264007120459997213),(40,16913186940),(41,14362140696),(42,2072628),(44,8855401030164648329268),(45,132506251944093),(48,16912449632),(49,1393949039022783080082935678998334118507577375),(58,1900697),(59,14905446628855839596585),(61,13422485576),(62,4612122911576070422557),(64,1085495068914720932),(68,1876008),(70,2213848002167532888069),(71,623994321104874625787826085913),(72,17247813696),(74,1204276),(75,16107044951),(79,15101255881),(87,5838995480),(92,29319661219451688064376857),(121,16174932158),(122,6845890624),(125,118210989654080),(131,17181663391),(138,16980517021),(151,12953526324),(162,846777896961876020),(163,1139542662489759944),(164,95118829191208),(171,1515560),(175,2398355979149364109334),(179,11208286248),(182,1035923583015108649),(184,125907034955828),(185,1515572),(190,1466420),(191,103366442385460),(192,8855486620552901754921),(193,12751790132),(197,1581108),(203,8412152194057900466201),(204,37783101282017119312257049),(206,968375086900985988),(207,2097204),(211,2213847999418284032008),(212,16107044928),(213,1135012671898640540),(215,479164098140114835557433659434000066019353),(217,1843252),(220,1564844),(225,1900596),(229,9445818439364708130973),(236,138546787024920),(240,1253428),(249,1089588),(260,1286196),(287,16980517069),(308,1013419877589385268),(345,1445711009750097961),(347,37782510824070576615923720),(348,16175112385),(352,10330568516987066195975),(373,2535581005434108737882547498123296),(502,16980517093),(683,132506788348004),(685,84628017435291377369079833),(716,1823994134176776196),(721,16175112417),(729,3449113),(739,3578961113414436593686),(743,15101075640),(745,1974501),(789,3514721),(792,3416421),(903,1878056573977665577),(907,30527775260712291088408584),(1018,101167016435862),(1030,131951663906868),(1053,15369576632),(1074,4612122919274463854624),(1112,1974425),(1149,1153060608666992797),(1150,9298059818841827450941),(1162,11806425149670160670752),(1177,13135216812939207835715),(1183,193),(1191,138551283908638),(1272,1974473),(1302,2097305),(1324,11806353092076257017881),(1334,31133418915280303409061913),(1365,3209972179399069605907)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743023 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x2cc36e81cb0021 0x163c009801701a6 0x1415c87ad04be 0xad401340118002) (w 0x13642c2842911f6 0x58c0d34019800a 0x4401b87ad04fe 0x1d64048825f0572)) (q (w 0x4c02680050002 0x3d2008c0170a5a 0x4600b80110a5a 0x4449f89f10ea1) (w 0x56c15b4011800a 0x2411f80810f7a 0x4416f80f3020e 0x1eb400285570af2))) (q (q (w 0x18c3de40098002 0x2cc2e386bf0032 0x14043d680090dba 0x4c0268017000a) (w 0x1edc3b980110262 0xa403b40098002 0xc17785990b92 0x5404682b30582)) (q (w 0x1afc08a87bd051a 0x58c24c87171556 0x43b987b70012 0x4c0268017000a) (w 0x5c29680110262 0x1c3c2d8855a8007 0xa3435f805b0dba 0xe43d680610e2e)))) (q (q (q (w 0x1400087a30b46 0x4c0268011002e 0xe00b852d0006 0x2600089f10f11) (w 0x5c00280030a5a 0x3600680530007 0xc0008a2d0d3d 0xe00680050af2)) (q (w 0xc104400583c2 0xcd42568022801b 0x460018319003e 0x4c42e980410f8d) (w 0x18400286a70ec2 0x1ef400887910926 0x1b1a009c0890002 0x1f1c02081250412))) (q (q (w 0x18400286a70572 0x1ef400887910926 0x5600180890002 0x4a005c00b0339) (w 0x440a34013802a 0x46028801307da 0x44009c00300a9 0x5600181f28023)) (q (w 0x6ba00bc0030129 0x11c3424019824a 0x2c3c1401b8d4a 0x7e001817302fa) (w 0x2a010c1830039 0x2e001817302fa 0x2c3ce80470d71 0x20ec00f8011001a))))) (q (q (q (q (w 0x5cc0f980890ba6 0x62c3a9401f8006 0x7c0f980890016 0x18ac00c401f8006) (w 0x24542fa85f90b66 0x1e3c3c588fd0d6e 0x662a286970ec6 0xb7c3fa80c70041)) (q (w 0x86001817302fa 0x8e3dd8a6d0dc5 0xea405c807d0d51 0x6c0108023040a) (w 0x7cc000800d0032 0x174c41d801f0112 0x4401a800502e6 0x20ec03d40118006))) (q (q (w 0x1b4200cc00302e6 0x43ac8a6d0042 0x6c0b880588037 0xfa40088019015e) (w 0x7cc00285d3003e 0x3a008c0030112 0x22400580110366 0x4ba005c00303e6)) (q (w 0xc0be400f8006 0x66001880c8023 0x65a00dc00302fd 0xc0c1401f8006) (w 0x8e00181448043 0x6ca013c003033d 0xc13440298006 0xc600181c28057)))) (q (q (q (w 0x5ca019c00303b1 0xc01a40378006 0xe0018148806b 0x5b2015c02b0d2d) (w 0x8c00e40398356 0x5400e4023802e 0xe40114015802e 0x4400080210496)) (q (w 0x1c00d4017806e 0x92c01781b90006 0x4400a8167049e 0x22c43c7400382ae) (w 0x6435240078d2e 0xdc29b80070966 0xc005801e800f 0x564f887a88023))) (q (q (w 0x664f880130f8d 0xb7c371843310c9 0x1b1400b840d0526 0x4c400f89f1001a) (w 0x642a2800705c6 0x6a200cc00b0006 0x6400a401b93e2 0x14b400f40158036)) (q (w 0x1e3c0048785000e 0xa40058003002a 0x262bc8026800f 0x1a9403a80010301) (w 0x561a180030016 0x1ea400a8097003d 0x2c00180070012 0x60429840078052)))))) (q (q (q (q (w 0xc00580010af6 0x124400087ac8013 0x560058003092e 0xaec206829305d5) (w 0x1a6c00680170d0a 0x4c01980050d3a 0xc01a820505c6 0x14a00cc0070016)) (q (w 0x6600c802b013e 0x6400280010d3d 0x1e4c01287aa8033 0xc005801f0f0a) (w 0x253c059815e8037 0x3436380170576 0x140400d820505c6 0x4c0018019000e))) (q (q (w 0x18ac49981ae8027 0x17d42fc86310b66 0x5c15d8a590be6 0x140400f800d011e) (w 0x6410282e3002a 0xd400380130a8a 0x1aea00ac00b0006 0x543d0800d0332)) (q (w 0xc00380130032 0xc2006c0290016 0x1c28080010302 0x2c001800d0686) (w 0x24fc00286908003 0x3ec00440058002 0x14043a980110eaa 0x1e0028001000e)))) (q (w 0x14000801f0079 0x3c2e7800b0006 0x40164003800e 0x93f0006) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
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
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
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
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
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
  have good : Claims4 f s2743023 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1197,(R Z2325 u111 111),Z3635⟩,⟨(R u74 (R u65 Z437 65) 74),Z1501,(R Z2644 u123 123),Z3914⟩,⟨Z740,(R u101 (R u65 Z1692 65) 101),Z2859,Z3999⟩,⟨(R u91 Z970 91),(R u101 Z1933 101),(R u127 Z3299 127),Z4100⟩⟩,⟨⟨(R u65 Z65 65),Z1234,Z2370,Z3756⟩,⟨(R u74 Z502 74),Z1532,(R u124 Z2678 124),Z3934⟩,⟨Z788,(R u106 Z1758 106),(R u121 Z2940 121),Z4021⟩,⟨Z1029,Z2017,Z3333,Z4133⟩⟩,⟨⟨Z149,(R u91 Z1372 91),Z2475,Z3827⟩,⟨(R u91 Z546 91),(R (R Z1579 u27 27) u63 63),(R u101 (R u85 Z2742 85) 101),Z3955⟩,⟨Z813,Z1817,(R u127 (R u121 Z3143 121) 127),Z4042⟩,⟨(R u21 Z1079 21),Z2050,Z3491,Z4155⟩⟩,⟨⟨Z191,(R u124 (R u91 Z1429 91) 124),Z2580,Z3881⟩,⟨(R Z616 u108 108),(R u127 Z1599 127),Z2796,Z3976⟩,⟨Z897,(R u101 Z1889 101),(R u127 Z3241 127),Z4077⟩,⟨(R u21 Z1144 21),(R u121 Z2106 121),Z3563,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1202,Z2343,Z3654⟩,⟨(R u65 Z447 65),Z1511,Z2648,Z3920⟩,⟨(R Z774 u111 111),Z1712,(R Z2881 u64 64),Z4003⟩,⟨Z985,(R u101 Z1938 101),(R u124 Z3303 124),Z4107⟩⟩,⟨⟨Z88,(R u121 (R u91 Z1277 91) 121),(R u106 Z2374 106),Z3761⟩,⟨(R u74 Z506 74),Z1540,(R u124 Z2684 124),Z3940⟩,⟨Z792,Z1771,(R u121 Z2944 121),Z4026⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2028,Z3341,Z4137⟩⟩,⟨⟨Z158,(R u91 Z1384 91),(R (R Z2484 u108 108) u111 111),Z3831⟩,⟨(R u91 Z554 91),(R u91 Z1584 91),Z2764,Z3961⟩,⟨Z822,(R Z1842 u44 44),(R (R (R Z3179 u58 58) u61 61) u64 64),Z4046⟩,⟨(R u85 Z1104 85),Z2055,Z3509,(R u85 Z1104 85)⟩⟩,⟨⟨Z288,(R u124 Z1436 124),(R Z2592 u122 122),Z3898⟩,⟨Z645,(R (R Z1629 u28 28) u64 64),Z2803,Z3982⟩,⟨Z903,(R u101 Z1895 101),(R u127 (R Z3259 u123 123) 127),Z4084⟩,⟨(R u85 Z1166 85),Z2170,Z3569,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1218,Z2358,Z3661⟩,⟨(R u74 Z491 74),Z1515,Z2654,Z3925⟩,⟨Z778,(R Z1737 u42 42),Z2886,Z4008⟩,⟨(R Z1011 u28 28),(R u37 Z1960 37),(R u124 Z3309 124),Z4112⟩⟩,⟨⟨(R u65 Z117 65),(R (R (R (R Z1311 u10 10) u25 25) u28 28) u58 58),Z2387,Z3776⟩,⟨Z517,Z1544,Z2689,Z3944⟩,⟨Z796,Z1798,(R u124 (R (R (R Z3099 u108 108) u122 122) u123 123) 124),Z4030⟩,⟨(R u85 Z1064 85),Z2034,Z3433,Z4143⟩⟩,⟨⟨Z174,(R (R u91 Z1392 91) u123 123),(R u121 Z2516 121),Z3866⟩,⟨Z560,(R u127 Z1588 127),Z2768,Z3966⟩,⟨(R u21 (R u1 Z842 1) 21),Z1850,(R (R Z3184 u58 58) u64 64),Z4067⟩,⟨(R u85 Z1109 85),Z2060,Z3515,(R u85 Z1109 85)⟩⟩,⟨⟨(R Z352 u69 69),Z1447,Z2623,Z3903⟩,⟨(R Z694 u10 10),Z1644,(R Z2832 u63 63),Z3988⟩,⟨Z927,Z1905,(R u127 (R u124 Z3291 124) 127),Z4088⟩,⟨Z1180,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3614,Z1180⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1226,(R u106 Z2366 106),Z3670⟩,⟨(R u106 (R u74 Z498 74) 106),Z1520,Z2663,Z3930⟩,⟨Z783,(R u106 Z1752 106),Z2899,Z4014⟩,⟨Z1018,(R u101 Z1996 101),Z3325,Z4127⟩⟩,⟨⟨(R u65 Z129 65),(R u74 Z1328 74),(R (R Z2458 u44 44) u64 64),Z3810⟩,⟨Z542,Z1550,Z2696,Z3951⟩,⟨Z807,Z1808,(R u124 (R (R Z3103 u108 108) u123 123) 124),Z4037⟩,⟨(R u85 Z1069 85),Z2045,Z3439,Z4149⟩⟩,⟨⟨Z185,(R u91 Z1423 91),(R (R Z2562 u49 49) u58 58),Z3876⟩,⟨(R (R (R Z589 u10 10) u28 28) u44 44),(R u127 Z1595 127),Z2790,Z3972⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z1868 u108 108),(R Z3207 u122 122),Z4072⟩,⟨(R u21 Z1130 21),(R u121 (R u106 Z2093 106) 121),Z3522,(R u21 Z1130 21)⟩⟩,⟨⟨Z401,(R u85 Z1482 85),Z2636,Z3909⟩,⟨(R u74 Z708 74),Z1658,(R u127 Z2841 127),Z3993⟩,⟨Z933,(R u37 Z1909 37),(R u127 (R u124 Z3295 124) 127),Z4094⟩,⟨Z1191,Z2276,Z3618,Z1191⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1199,Z2329,Z3639⟩,⟨(R u74 (R u65 Z440 65) 74),Z1504,(R Z2645 u123 123),Z3916⟩,⟨Z743,(R u101 (R u65 Z1698 65) 101),Z2872,Z4000⟩,⟨(R u91 Z971 91),(R u101 Z1934 101),(R u127 Z3300 127),Z4104⟩⟩,⟨⟨(R u74 (R u65 Z69 65) 74),(R u121 (R u91 Z1265 91) 121),Z2371,Z3758⟩,⟨(R u106 (R u74 Z503 74) 106),Z1533,(R u124 Z2681 124),Z3935⟩,⟨Z789,Z1761,(R u121 Z2941 121),Z4022⟩,⟨Z1036,Z2019,Z3335,Z4134⟩⟩,⟨⟨Z150,(R u91 Z1373 91),Z2476,Z3828⟩,⟨Z547,(R u91 Z1580 91),(R u101 (R u85 Z2745 85) 101),Z3956⟩,⟨Z814,Z1818,(R u127 (R u121 Z3144 121) 127),Z4043⟩,⟨(R u21 Z1080 21),Z2051,Z3500,Z4158⟩⟩,⟨⟨Z247,(R u124 (R u91 Z1430 91) 124),(R Z2588 u122 122),Z3895⟩,⟨Z619,Z1606,Z2797,Z3977⟩,⟨Z898,(R u101 Z1890 101),(R u127 Z3246 127),Z4079⟩,⟨(R u85 Z1157 85),(R u121 Z2109 121),Z3564,(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1213,Z2344,Z3656⟩,⟨(R u74 Z486 74),Z1512,Z2650,Z3921⟩,⟨(R Z775 u111 111),Z1724,(R Z2883 u64 64),Z4004⟩,⟨Z989,(R u101 Z1939 101),Z3304,Z4108⟩⟩,⟨⟨(R u1 Z91 1),Z1288,Z2379,Z3762⟩,⟨Z512,Z1541,Z2685,Z3941⟩,⟨Z793,Z1773,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4027⟩,⟨(R u85 Z1060 85),Z2030,Z3372,Z4139⟩⟩,⟨⟨Z159,(R (R u91 Z1389 91) u123 123),(R Z2485 u111 111),Z3832⟩,⟨(R u91 Z555 91),(R u91 Z1585 91),Z2765,Z3962⟩,⟨Z829,(R Z1843 u44 44),(R (R (R Z3180 u58 58) u61 61) u64 64),Z4048⟩,⟨(R u85 Z1106 85),Z2056,Z3510,(R u85 Z1106 85)⟩⟩,⟨⟨Z293,(R u124 Z1438 124),(R Z2593 u122 122),Z3899⟩,⟨Z648,(R Z1630 u64 64),Z2806,Z3983⟩,⟨Z904,(R u101 Z1896 101),(R u127 (R (R Z3260 u111 111) u123 123) 127),Z4085⟩,⟨(R u85 Z1167 85),Z2188,Z3570,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1219,Z2359,Z3663⟩,⟨(R u106 (R u74 Z492 74) 106),Z1516,Z2657,Z3926⟩,⟨Z780,(R u106 Z1749 106),Z2888,Z4009⟩,⟨(R Z1013 u28 28),(R u101 Z1985 101),Z3319,Z4124⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R (R Z1312 u10 10) u25 25) u28 28) u58 58),Z2389,Z3778⟩,⟨Z519,Z1545,(R u124 Z2690 124),Z3946⟩,⟨Z797,Z1799,(R u124 (R (R Z3100 u122 122) u123 123) 124),Z4032⟩,⟨(R u85 Z1065 85),Z2042,Z3434,Z4144⟩⟩,⟨⟨Z176,(R (R u91 Z1393 91) u123 123),Z2537,Z3868⟩,⟨Z565,(R u127 Z1589 127),Z2770,Z3968⟩,⟨(R u85 (R u65 Z862 65) 85),Z1851,Z3187,Z4069⟩,⟨(R u85 Z1111 85),Z2061,Z3517,(R u85 Z1111 85)⟩⟩,⟨⟨Z365,(R u21 Z1461 21),Z2626,Z3905⟩,⟨(R Z697 u10 10),Z1654,(R u127 Z2837 127),Z3990⟩,⟨Z929,(R u37 Z1906 37),(R u127 Z3292 127),Z4089⟩,⟨Z1182,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3615,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1230,(R u106 Z2367 106),Z3694⟩,⟨(R u74 Z499 74),Z1527,Z2666,Z3931⟩,⟨Z784,(R u106 Z1753 106),Z2902,Z4017⟩,⟨Z1019,(R u101 Z1997 101),Z3327,Z4128⟩⟩,⟨⟨(R u65 Z130 65),(R Z1336 u122 122),(R Z2459 u64 64),Z3816⟩,⟨Z543,Z1553,(R u37 (R u21 Z2710 21) 37),Z3952⟩,⟨Z808,Z1811,(R u127 (R u121 Z3132 121) 127),Z4038⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2046,Z3452,Z4150⟩⟩,⟨⟨Z186,(R u124 (R u91 Z1424 91) 124),(R (R Z2563 u49 49) u58 58),Z3877⟩,⟨(R (R Z590 u28 28) u44 44),(R u91 Z1596 91),Z2791,Z3973⟩,⟨Z883,(R Z1869 u108 108),(R Z3209 u122 122),Z4073⟩,⟨(R u21 Z1131 21),(R u121 (R u106 Z2096 106) 121),Z3524,(R u21 Z1131 21)⟩⟩,⟨⟨Z402,(R u85 Z1484 85),Z2639,Z3910⟩,⟨(R u74 Z709 74),Z1659,(R u127 Z2849 127),Z3994⟩,⟨Z936,(R u37 Z1910 37),(R u127 (R u124 Z3296 124) 127),Z4095⟩,⟨Z1193,(R u37 Z2278 37),Z3619,Z1193⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1200,Z2332,Z3641⟩,⟨(R u74 (R u65 Z441 65) 74),Z1507,(R Z2646 u123 123),Z3918⟩,⟨(R Z772 u111 111),(R u101 (R u65 Z1703 65) 101),Z2875,Z4001⟩,⟨(R u91 Z980 91),(R u101 Z1936 101),(R u124 Z3301 124),Z4105⟩⟩,⟨⟨(R u74 (R u65 Z70 65) 74),(R u121 Z1268 121),(R u106 Z2372 106),Z3759⟩,⟨(R u106 (R u74 Z504 74) 106),Z1536,(R u124 Z2682 124),Z3936⟩,⟨Z790,Z1765,(R u121 Z2942 121),Z4024⟩,⟨Z1037,Z2022,Z3337,Z4135⟩⟩,⟨⟨Z155,(R u91 Z1375 91),(R (R Z2482 u108 108) u111 111),Z3829⟩,⟨(R u91 Z548 91),Z1582,(R u101 (R u85 Z2746 85) 101),Z3957⟩,⟨Z817,Z1819,Z3158,Z4044⟩,⟨Z1102,Z2052,Z3501,Z4159⟩⟩,⟨⟨Z265,(R u124 Z1433 124),(R Z2589 u122 122),Z3896⟩,⟨Z621,(R Z1627 u28 28),Z2798,Z3979⟩,⟨Z899,(R u101 Z1891 101),(R u127 Z3252 127),Z4080⟩,⟨(R u85 Z1158 85),(R u106 (R u74 Z2152 74) 106),Z3566,(R u85 Z1158 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1216,Z2345,Z3658⟩,⟨(R u74 Z488 74),Z1513,Z2651,Z3922⟩,⟨(R Z776 u111 111),Z1728,(R Z2884 u64 64),Z4006⟩,⟨Z1001,(R u101 Z1941 101),(R u124 Z3307 124),Z4109⟩⟩,⟨⟨(R u1 Z104 1),(R (R (R Z1309 u10 10) u25 25) u28 28),Z2383,Z3763⟩,⟨Z513,Z1542,(R u124 Z2687 124),Z3942⟩,⟨Z794,Z1796,(R u59 (R u57 Z3013 57) 59),Z4028⟩,⟨(R u85 Z1061 85),Z2031,Z3380,Z4141⟩⟩,⟨⟨Z161,(R (R u91 Z1390 91) u123 123),(R (R Z2486 u108 108) u111 111),Z3854⟩,⟨(R u91 Z557 91),(R u127 (R u91 Z1586 91) 127),Z2766,Z3963⟩,⟨Z830,(R Z1844 u44 44),(R (R (R Z3181 u58 58) u61 61) u64 64),Z4065⟩,⟨(R u85 Z1107 85),Z2057,Z3512,(R u85 Z1107 85)⟩⟩,⟨⟨Z331,(R u124 Z1439 124),Z2594,Z3900⟩,⟨(R Z665 u69 69),(R (R Z1631 u28 28) u64 64),Z2812,Z3984⟩,⟨Z920,(R u101 Z1898 101),(R u127 (R (R Z3262 u111 111) u123 123) 127),Z4086⟩,⟨(R u85 Z1168 85),(R (R Z2192 u41 41) u44 44),Z3610,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1222,(R u106 Z2361 106),Z3665⟩,⟨(R u106 (R u74 Z495 74) 106),Z1518,Z2659,Z3927⟩,⟨Z781,Z1750,Z2891,Z4010⟩,⟨(R Z1014 u28 28),(R u101 Z1987 101),Z3321,Z4125⟩⟩,⟨⟨(R u65 Z126 65),(R (R (R Z1314 u10 10) u28 28) u58 58),Z2391,Z3780⟩,⟨Z521,Z1546,(R u124 Z2691 124),Z3948⟩,⟨Z805,Z1800,(R u124 (R (R (R Z3101 u108 108) u122 122) u123 123) 124),Z4035⟩,⟨(R u85 Z1066 85),Z2043,Z3436,Z4146⟩⟩,⟨⟨Z177,(R u91 Z1421 91),Z2541,Z3874⟩,⟨(R (R Z586 u10 10) u28 28),(R u91 Z1591 91),Z2771,Z3969⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1865 u108 108),(R Z3205 u122 122),Z4070⟩,⟨(R u85 Z1112 85),Z2062,Z3519,(R u85 Z1112 85)⟩⟩,⟨⟨Z372,(R u85 Z1475 85),Z2627,Z3906⟩,⟨(R u74 Z698 74),Z1655,Z2839,Z3991⟩,⟨Z930,(R u37 Z1907 37),(R u127 Z3293 127),Z4090⟩,⟨Z1187,(R (R Z2220 u108 108) u123 123),Z3616,Z1187⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1232,(R u106 Z2368 106),Z3696⟩,⟨(R u106 (R u74 Z500 74) 106),Z1529,Z2674,Z3932⟩,⟨Z786,Z1754,Z2906,Z4019⟩,⟨Z1022,Z2011,Z3328,Z4129⟩⟩,⟨⟨Z139,(R u91 Z1368 91),(R (R Z2460 u44 44) u64 64),Z3823⟩,⟨(R u91 Z544 91),Z1556,(R u37 (R u21 Z2716 21) 37),Z3953⟩,⟨Z811,Z1813,(R u121 Z3137 121),Z4040⟩,⟨Z1076,Z2048,Z3456,Z4152⟩⟩,⟨⟨Z187,(R u91 Z1426 91),(R (R Z2565 u49 49) u58 58),Z3878⟩,⟨(R (R (R Z591 u10 10) u28 28) u44 44),(R u127 (R u91 Z1597 91) 127),Z2793,Z3974⟩,⟨Z894,(R Z1870 u108 108),(R Z3210 u122 122),Z4074⟩,⟨(R u21 Z1133 21),(R u121 (R u106 Z2100 106) 121),Z3525,(R u21 Z1133 21)⟩⟩,⟨⟨Z405,(R u85 Z1488 85),(R Z2641 u123 123),Z3911⟩,⟨(R u74 Z710 74),(R u37 (R u1 Z1666 1) 37),(R u127 Z2850 127),Z3997⟩,⟨(R Z962 u27 27),(R u37 Z1913 37),(R u127 (R u124 Z3297 124) 127),Z4096⟩,⟨Z1195,(R u101 Z2307 101),Z3620,Z1195⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1201,Z2333,Z3653⟩,⟨(R u65 Z443 65),Z1510,Z2647,Z3919⟩,⟨(R Z773 u111 111),(R u101 (R u65 Z1704 65) 101),(R Z2880 u64 64),Z4002⟩,⟨(R u91 Z982 91),(R u101 Z1937 101),(R u124 Z3302 124),Z4106⟩⟩,⟨⟨(R u65 Z71 65),(R u121 (R u91 Z1274 91) 121),(R u106 Z2373 106),Z3760⟩,⟨(R u106 (R u74 Z505 74) 106),Z1537,Z2683,Z3938⟩,⟨Z791,Z1770,(R u121 Z2943 121),Z4025⟩,⟨Z1039,Z2025,Z3339,Z4136⟩⟩,⟨⟨Z156,(R u91 Z1378 91),(R (R Z2483 u108 108) u111 111),Z3830⟩,⟨(R u91 Z550 91),(R u127 Z1583 127),Z2753,Z3959⟩,⟨Z818,(R Z1839 u44 44),Z3178,Z4045⟩,⟨(R u85 Z1103 85),Z2054,Z3505,Z4163⟩⟩,⟨⟨(R Z270 u5 5),(R u124 Z1435 124),(R Z2591 u122 122),Z3897⟩,⟨Z622,(R (R Z1628 u28 28) u64 64),Z2802,Z3981⟩,⟨Z901,(R u101 Z1894 101),(R u127 (R (R Z3258 u111 111) u123 123) 127),Z4083⟩,⟨(R u85 Z1159 85),(R (R (R u106 Z2164 106) u108 108) u122 122),Z3568,(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1217,(R u106 Z2356 106),Z3660⟩,⟨(R u106 (R u74 Z489 74) 106),Z1514,Z2653,Z3923⟩,⟨Z777,(R Z1734 u42 42),(R Z2885 u64 64),Z4007⟩,⟨Z1005,Z1957,(R u124 Z3308 124),Z4110⟩⟩,⟨⟨(R u65 Z116 65),(R (R (R Z1310 u25 25) u28 28) u58 58),Z2386,Z3764⟩,⟨Z516,Z1543,(R u124 Z2688 124),Z3943⟩,⟨Z795,Z1797,(R u124 Z3096 124),Z4029⟩,⟨(R u85 Z1062 85),Z2033,Z3432,Z4142⟩⟩,⟨⟨Z172,(R (R u91 Z1391 91) u123 123),(R Z2487 u108 108),Z3861⟩,⟨(R u91 Z558 91),Z1587,Z2767,Z3964⟩,⟨(R u21 (R u1 Z836 1) 21),Z1845,(R (R Z3182 u61 61) u64 64),Z4066⟩,⟨(R u85 Z1108 85),Z2058,Z3514,(R u85 Z1108 85)⟩⟩,⟨⟨Z334,(R u124 Z1440 124),Z2613,Z3901⟩,⟨Z671,(R (R Z1632 u28 28) u64 64),Z2813,Z3987⟩,⟨Z924,(R u101 (R Z1904 u69 69) 101),(R u127 (R (R Z3263 u111 111) u123 123) 127),Z4087⟩,⟨(R u85 Z1170 85),Z2211,Z3613,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨Z35,Z1223,(R u106 Z2362 106),Z3668⟩,⟨(R u74 Z496 74),Z1519,Z2660,Z3928⟩,⟨Z782,Z1751,Z2896,Z4013⟩,⟨(R Z1015 u28 28),(R u101 Z1988 101),Z3322,Z4126⟩⟩,⟨⟨(R u65 Z128 65),(R u74 Z1326 74),Z2435,Z3783⟩,⟨(R u91 Z541 91),Z1547,(R u124 Z2693 124),Z3949⟩,⟨Z806,Z1801,(R u124 (R (R (R Z3102 u108 108) u122 122) u123 123) 124),Z4036⟩,⟨(R u85 Z1068 85),Z2044,Z3437,Z4148⟩⟩,⟨⟨Z184,(R u91 Z1422 91),Z2560,Z3875⟩,⟨(R (R (R Z588 u10 10) u28 28) u44 44),(R u127 (R u91 Z1592 91) 127),Z2776,Z3971⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1866 u108 108),(R Z3206 u122 122),Z4071⟩,⟨Z1128,Z2063,Z3521,Z1128⟩⟩,⟨⟨Z400,(R u85 Z1481 85),Z2630,Z3908⟩,⟨(R u74 Z703 74),Z1657,(R u127 Z2840 127),Z3992⟩,⟨Z932,(R u37 Z1908 37),(R u127 Z3294 127),Z4093⟩,⟨Z1189,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3617,Z1189⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z1233,Z2369,Z3716⟩,⟨(R u106 (R u74 Z501 74) 106),Z1530,(R u124 Z2675 124),Z3933⟩,⟨Z787,(R u106 Z1755 106),(R u121 Z2939 121),Z4020⟩,⟨Z1023,Z2016,Z3331,Z4131⟩⟩,⟨⟨Z141,(R u91 Z1369 91),(R (R Z2461 u44 44) u64 64),Z3825⟩,⟨Z545,Z1561,(R u101 (R u85 Z2736 85) 101),Z3954⟩,⟨Z812,Z1814,(R u121 Z3138 121),Z4041⟩,⟨(R u21 Z1078 21),Z2049,Z3458,Z4154⟩⟩,⟨⟨Z188,(R u124 (R u91 Z1427 91) 124),Z2579,Z3879⟩,⟨(R u74 Z603 74),(R u127 (R u91 Z1598 91) 127),Z2794,Z3975⟩,⟨Z896,(R u37 (R Z1888 u5 5) 37),(R u127 Z3239 127),Z4075⟩,⟨(R u21 Z1140 21),(R u121 Z2102 121),Z3534,(R u21 Z1140 21)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z1500,(R Z2642 u123 123),Z3913⟩,⟨Z736,(R u37 (R u1 Z1672 1) 37),Z2855,Z3998⟩,⟨(R u91 Z967 91),(R u101 Z1932 101),(R u127 Z3298 127),Z4099⟩,⟨Z1196,(R u101 Z2310 101),Z3632,Z1196⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
